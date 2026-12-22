//! JIT cache: the piece that realizes "if a high-level transformation is
//! found to be equivalent to a low-level sequence of operations on the
//! target machine, use that for future invocations."
//!
//! For a given term hash we only ever pay the compile cost once:
//!
//! 1. First call: try to compile the term into the target-machine
//!    fragment (`compile::compile_specialised`, which specialises `h`
//!    first, then compiles with `try_compile`, expanding the `Rec`s of a base that
//!    declines; its claim, by checked traces (βv, distribute, fold and η steps) and not kernel-checked, is
//!    stated there). If that fails, the term simply isn't in the
//!    compilable fragment — fall back to the interpreter and remember not
//!    to try again.
//! 2. If it compiles, don't trust it blindly. Three things must hold before
//!    it is installed: it is simply typed as `Int -> ... -> Int`
//!    (`typing::well_typed`: compiled code can't tell an `Int` from a
//!    closure, see `docs/related-work/` §38), it agrees with the interpreter
//!    (the reference semantics) on a battery of sample inputs, *and*
//!    the gate accepted the emitted code (`prove_install`: a kernel-checked
//!    theorem covering every input). A term that passes only the samples, or
//!    that the gate does not cover, is cached as `NoUniversalProof` and served by
//!    the interpreter forever after -- see `compile_verify_and_apply` for why
//!    per-sample certificates don't substitute.
//! 3. Every later call for that same hash — content-addressed, so any
//!    structurally identical term anywhere hits the same entry — skips
//!    straight to the compiled, native-speed path.
//!
//! If verification ever fails (a compiler bug, in principle), the term is
//! blacklisted and permanently served by the interpreter instead, rather
//! than risking a silently wrong "optimization".
//!
//! Installation takes two checks, and neither is redundant.
//! The sample battery runs the WAT wasmtime actually runs; the gate's theorem
//! (`gate::Verdict::Accepted`) is the only check that says anything about
//! inputs outside the battery: the kernel checks that the emitted instruction
//! list, run on `tatic_wasm`'s machine at n = 64, simulates the term
//! (`gate`). `Accepted` is the one way in; a term the gate rejects is a
//! compiler bug (`FailedVerification`), and one it does not cover (a shape its
//! reading does not take, or a run over its work budget) runs interpreted
//! (`NoUniversalProof`). Neither half says anything about types, which is what
//! the typing check is for.

pub mod compile;
pub(crate) mod ir;
pub(crate) mod lower_wat;
#[cfg(test)]
mod op_table_tests;
#[cfg(test)]
mod over_application_tests;
pub(crate) mod shape;
pub mod specialise;
#[cfg(test)]
mod stack_tests;

use hashbrown::HashMap;
use wasmtime::{Engine, Instance, Module, Store, Val};

use crate::lang::eval::{self, EvalError};
use crate::gate;
use crate::lang::term::{Hash, TermStore};

// The largest is 12, not 20: `verify` interprets every sample, and `fib(20)`
// alone was 4.6 of a 15.5 ms cold-call total (docs/related-work/ §71).
const SAMPLE_ARGS: &[i64] = &[0, 1, 2, 3, 5, -1, -3, 7, 12];

pub(crate) enum CacheEntry {
    Compiled {
        func: wasmtime::Func,
        arity: usize,
        // Kept alive only so the module backing `func` isn't dropped.
        _module: Module,
        /// The exported `"hp"` global (`compile::CompiledFragment`'s
        /// `needs_hp_reset` docs), for a fragment with at least one
        /// capturing closure -- `invoke` resets it to `0` before every
        /// call, since this same compiled instance is reused across many
        /// separate calls (that's the whole point of this cache), and
        /// the bump allocator itself never reclaims anything. `None` for
        /// a fragment with no capturing closures at all.
        hp_global: Option<wasmtime::Global>,
    },
    NotCompilable,
    /// Compiled, but not simply typed as `Int -> ... -> Int`
    /// (`typing::well_typed`). Compiled code can't tell an `Int` from a
    /// closure, so it is never installed; see `compile_verify_and_apply`.
    IllTyped,
    FailedVerification,
    /// Compiled cleanly and agreed with the interpreter on every sample,
    /// but the gate does not cover it (`Verdict::NotCovered`) -- so it is
    /// deliberately *not* installed, and this term is served by the
    /// interpreter from here on.
    NoUniversalProof,
}

#[derive(Default, Debug, Clone, Copy)]
pub struct Stats {
    pub compiled: u64,
    pub cache_hits: u64,
    pub interpreted: u64,
    pub verification_failures: u64,
    /// Terms that compiled and passed `verify()` but were declined
    /// installation because the gate does not cover them (see
    /// `compile_verify_and_apply`). These are served by the interpreter,
    /// so they also count toward `interpreted` on every call.
    pub declined_no_universal_proof: u64,
    /// Terms that compiled but were declined because they aren't simply
    /// typed (`typing::well_typed`). Served by the interpreter, so they
    /// also count toward `interpreted` on every call.
    pub declined_ill_typed: u64,
    /// Of `compiled`, how many were compiled from a certificate-checked
    /// rewrite of the term (see `compile::compile_specialised`) rather than
    /// from the term itself.
    pub specialised: u64,
}

pub struct JitEngine {
    engine: Engine,
    rt: Store<()>,
    /// The engine's `max_wasm_stack` (see `new`); `apply` refuses a call from a thread with less room.
    wasm_stack: usize,
    cache: HashMap<Hash, CacheEntry>,
    pub stats: Stats,
}

/// Stack `has_wasm_room` wants beyond the engine's limit: wasmtime counts the limit from where wasm is entered, and the
/// host frames of the call itself sit above that.
const WASM_STACK_MARGIN: usize = 256 * 1024;
const MIN_WASM_STACK: usize = 512 * 1024;

impl JitEngine {
    /// An engine whose Wasm stack limit is half the building thread's remaining stack (at least wasmtime's 512 KiB
    /// default), so a compiled recursion reaches a depth that follows that thread. An engine built with little room
    /// keeps wasmtime's default limit and no thread is refused. A `Trap` is no answer; `Ok(v)` agrees with `eval`.
    /// `apply` from a thread with less room than the limit traps (`has_wasm_room`).
    pub fn new() -> Self {
        let wasm_stack = stacker::remaining_stack().map_or(MIN_WASM_STACK, |room| MIN_WASM_STACK.max(room / 2));
        let mut config = wasmtime::Config::new();
        // wasmtime rejects `max_wasm_stack` above `async_stack_size` (default 2 MiB; sync calls never use that stack).
        config.max_wasm_stack(wasm_stack).async_stack_size(wasm_stack + 2 * 1024 * 1024);
        let engine = Engine::new(&config).expect("a nonzero max_wasm_stack below async_stack_size is a valid config");
        let rt = Store::new(&engine, ());
        JitEngine {
            engine,
            rt,
            wasm_stack,
            cache: HashMap::new(),
            stats: Stats::default(),
        }
    }

    /// Whether this thread has room for the engine's Wasm stack limit (a limit above the real room would abort the
    /// process on overflow, not trap). An engine at the floor limit reads no room: it behaves as wasmtime's default.
    fn has_wasm_room(&self) -> bool {
        self.wasm_stack == MIN_WASM_STACK
            || stacker::remaining_stack().is_none_or(|room| room >= self.wasm_stack + WASM_STACK_MARGIN)
    }

    /// Apply the term `h` (a function of `args.len()` integer arguments) to
    /// `args`, transparently using a JIT-compiled implementation once one
    /// has been compiled and verified for this exact term. `Ok(v)` agrees with
    /// `eval`; `Err(Trap)` is no answer (the depth a recursion reaches follows
    /// the stack of the thread that built the engine, see `new`). A call from a
    /// thread with less room than the engine's limit answers `Err(Trap)` before
    /// anything is cached or run.
    pub fn apply(&mut self, terms: &TermStore, h: Hash, args: &[i64]) -> Result<i64, EvalError> {
        if !self.has_wasm_room() {
            return Err(EvalError::Trap);
        }
        match self.cache.get(&h) {
            Some(CacheEntry::Compiled { arity, .. }) if *arity == args.len() => {
                self.stats.cache_hits += 1;
                self.call_compiled(h, args)
            }
            Some(CacheEntry::Compiled { .. }) => {
                // This call's arg count doesn't match the arity `h` was
                // actually compiled for. `eval::apply_term` is fully
                // generic over arg count (applies one at a time), so a
                // mismatched call here is a legitimate shape this cache
                // entry just can't serve -- fall back rather than
                // feeding the compiled function's fixed Wasm signature
                // the wrong number of arguments (a debug-build panic via
                // `call_compiled`'s own assertion, or a spurious `Trap`
                // in release).
                self.stats.interpreted += 1;
                eval::apply_term(terms, h, args)
            }
            Some(CacheEntry::NotCompilable)
            | Some(CacheEntry::IllTyped)
            | Some(CacheEntry::FailedVerification)
            | Some(CacheEntry::NoUniversalProof) => {
                self.stats.interpreted += 1;
                eval::apply_term(terms, h, args)
            }
            None => self.compile_verify_and_apply(terms, h, args),
        }
    }

    fn compile_verify_and_apply(
        &mut self,
        terms: &TermStore,
        h: Hash,
        args: &[i64],
    ) -> Result<i64, EvalError> {
        match self.try_install(terms, h, args.len()) {
            Ok(()) => {
                self.stats.cache_hits += 1;
                self.call_compiled(h, args)
            }
            Err(declined) => {
                if let Some(entry) = declined {
                    match entry {
                        CacheEntry::IllTyped => self.stats.declined_ill_typed += 1,
                        CacheEntry::NoUniversalProof => self.stats.declined_no_universal_proof += 1,
                        CacheEntry::FailedVerification => self.stats.verification_failures += 1,
                        _ => {}
                    }
                    self.cache.insert(h, entry);
                }
                self.stats.interpreted += 1;
                eval::apply_term(terms, h, args)
            }
        }
    }

    /// Compiles, checks and installs `h` for calls of `nargs` arguments, or the entry that caches why not (`None`: this
    /// call's argument count is not `h`'s arity, which says nothing about `h`).
    fn try_install(&mut self, terms: &TermStore, h: Hash, nargs: usize) -> Result<(), Option<CacheEntry>> {
        let Some(crate::jit::compile::Compiled { frag, specialised }) = crate::jit::compile::compile_specialised(terms, h) else {
            return Err(Some(CacheEntry::NotCompilable));
        };

        if frag.arity != nargs {
            // Don't cache this as `NotCompilable` -- that would conflate
            // "is `h` compilable at all" (a property of `h` alone) with
            // "did this one call's arg count match `h`'s own arity" (a
            // property of this call), permanently defeating compilation
            // for `h` even once a later, correctly-sized call comes in.
            // Just interpret this one call and leave the cache untouched.
            return Err(None);
        }

        // Compiled code is untyped: an `Int` and a closure are the same
        // `i64`. Code that confuses them returns garbage where `eval` fails,
        // and neither half of the gate below sees it unless a sample reaches
        // that code (the kernel theorem is over postulated symbols with no
        // types). So only a simply typed term is installed; see `typing.rs`
        // and `docs/related-work/` §38. The check is on `h`: the compiled
        // term is equivalent to it by checked steps (see `compile::compile_specialised`),
        // and βv, distribute, fold and η steps preserve types (`docs/proven.md`, "An expanded term is typable whenever its base is",
        // "A distributed term is typable whenever its source is" and "A folded term is typable whenever its source is"). An expanded
        // term is typable whenever its base is: the `Rec` expansion of an under-application or a bare `Rec`
        // eta-expands one occurrence of R and never copies it (`docs/proven.md`, same section,
        // `specialise::tests::expand_recs_output_is_typed_whenever_its_base_is`), and an expansion specialised after
        // (`compile::compile_expanded`) moves by βv, distribute and fold steps alone.
        let Some(typed) = crate::verify::typing::well_typed(terms, h, frag.arity) else {
            return Err(Some(CacheEntry::IllTyped));
        };

        let Some((module, func, hp_global)) = self.instantiate(&frag.wat()) else {
            return Err(Some(CacheEntry::NotCompilable));
        };
        debug_assert_eq!(hp_global.is_some(), frag.needs_hp_reset, "compile.rs's export and needs_hp_reset flag should always agree");

        if !self.verify(terms, h, func, hp_global, frag.arity) {
            return Err(Some(CacheEntry::FailedVerification));
        }
        // The kernel theorems are about the term that was compiled, so for
        // a rewritten fragment they are proved about that term; its
        // equivalence to `h` is certificate-checked, not kernel-checked (see
        // `compile::compile_specialised`).
        let (proof_store, proof_term) = specialised.as_ref().map_or((terms, h), |(s, t)| (s, *t));
        // The installation gate. `verify()` agreeing on the sample
        // battery is necessary but not sufficient: it is a finite
        // probe of an `i64` domain, and a compiled form installed on
        // that alone goes on to serve arbitrary arguments no evidence
        // ever covered, so only a theorem covering every input earns
        // installation (`prove_install`).
        Self::prove_install(proof_store, proof_term, &frag, typed).map_err(Some)?;
        self.cache.insert(
            h,
            CacheEntry::Compiled {
                func,
                arity: frag.arity,
                _module: module,
                hp_global,
            },
        );
        self.stats.compiled += 1;
        if specialised.is_some() {
            self.stats.specialised += 1;
        }
        Ok(())
    }

    /// Whether the gate proves `h` equal to its compiled form for every
    /// input, on top of (not instead of) the sample-based `verify()` above.
    /// `Ok` is `Verdict::Accepted`; the gate reads the fragment's records, the
    /// instruction lists that run, so a wrong body is refused even where a
    /// theorem about `h` would hold. The entry to cache otherwise:
    /// `FailedVerification` for `Rejected` (a compiler bug, counted),
    /// `NoUniversalProof` for `NotCovered`. `_typed` says `h`, or the term it
    /// was specialised from, passed `well_typed`, which the gate's verdict
    /// assumes (`typing::WellTyped`).
    pub(crate) fn prove_install(terms: &TermStore, h: Hash, frag: &compile::CompiledFragment, _typed: crate::verify::typing::WellTyped) -> Result<(), CacheEntry> {
        match gate::gate(tatic_wasm::wasm::table(), terms, h, frag) {
            gate::Verdict::Accepted => Ok(()),
            gate::Verdict::Rejected(..) => Err(CacheEntry::FailedVerification),
            gate::Verdict::NotCovered(_) => Err(CacheEntry::NoUniversalProof),
        }
    }

    /// Run the compiled candidate against the interpreter (reference
    /// semantics) on a battery of sample inputs and confirm they agree.
    /// This is the "found to be equivalent" check.
    fn verify(&mut self, terms: &TermStore, h: Hash, func: wasmtime::Func, hp_global: Option<wasmtime::Global>, arity: usize) -> bool {
        for sample in sample_arg_vectors(arity) {
            let interpreted = eval::apply_term(terms, h, &sample);
            let compiled = self.invoke(func, hp_global, &sample);
            let agree = match (interpreted, compiled) {
                (Ok(a), Ok(b)) => a == b,
                (Err(_), Err(_)) => true, // both error/trap: agree they're undefined here
                _ => false,
            };
            if !agree {
                return false;
            }
        }
        true
    }

    /// Whether `h` is installed: compiled, and carrying a kernel-checked
    /// equivalence theorem covering *every* input (the gate's `Accepted`).
    /// `false` for anything not yet compiled, not compilable, or declined.
    pub fn is_kernel_verified(&self, h: Hash) -> bool {
        matches!(self.cache.get(&h), Some(CacheEntry::Compiled { .. }))
    }

    fn call_compiled(&mut self, h: Hash, args: &[i64]) -> Result<i64, EvalError> {
        let Some(CacheEntry::Compiled { func, arity, hp_global, .. }) = self.cache.get(&h) else {
            unreachable!("call_compiled invoked without a compiled cache entry");
        };
        debug_assert_eq!(*arity, args.len());
        let (func, hp_global) = (*func, *hp_global);
        self.invoke(func, hp_global, args)
    }

    /// Calls `func`, first resetting `hp_global` to `0` if present (see
    /// `CacheEntry::Compiled::hp_global`'s docs) -- every call site goes
    /// through here (both `verify`'s own sample calls and every real,
    /// cached call `call_compiled` makes), so every actual invocation of
    /// a compiled function gets a fresh bump allocator regardless of how
    /// many times this same instance has been called before.
    fn invoke(&mut self, func: wasmtime::Func, hp_global: Option<wasmtime::Global>, args: &[i64]) -> Result<i64, EvalError> {
        if let Some(hp) = hp_global {
            hp.set(&mut self.rt, Val::I32(0)).expect("hp is always a mutable i32 global when exported");
        }
        // `Val` is `Copy`, so the common case (every combinator arity this
        // project's own demo/bench/test corpus ever reaches is well under
        // this) needs no heap allocation at all -- only an arity this rare
        // falls back to a per-call `Vec`.
        const STACK_ARGS: usize = 8;
        let mut stack_buf = [Val::I64(0); STACK_ARGS];
        let heap_buf;
        let wargs: &[Val] = if args.len() <= STACK_ARGS {
            for (slot, &a) in stack_buf.iter_mut().zip(args) {
                *slot = Val::I64(a);
            }
            &stack_buf[..args.len()]
        } else {
            heap_buf = args.iter().map(|&a| Val::I64(a)).collect::<Vec<_>>();
            &heap_buf
        };
        let mut results = [Val::I64(0)];
        func.call(&mut self.rt, wargs, &mut results)
            .map_err(|_| EvalError::Trap)?;
        match results[0] {
            Val::I64(n) => Ok(n),
            _ => Err(EvalError::TypeError),
        }
    }

    fn instantiate(&mut self, wat: &str) -> Option<(Module, wasmtime::Func, Option<wasmtime::Global>)> {
        let bytes = wat::parse_str(wat).ok()?;
        let module = Module::new(&self.engine, &bytes).ok()?;
        let instance = Instance::new(&mut self.rt, &module, &[]).ok()?;
        let func = instance.get_func(&mut self.rt, "f")?;
        let hp_global = instance.get_global(&mut self.rt, "hp");
        Some((module, func, hp_global))
    }
}

impl Default for JitEngine {
    fn default() -> Self {
        Self::new()
    }
}

fn sample_arg_vectors(arity: usize) -> Vec<Vec<i64>> {
    // Small cartesian-ish sample set, capped so verification stays cheap
    // even for higher-arity functions.
    let mut out = Vec::new();
    match arity {
        0 => {
            // Exactly one possible 0-argument call -- `vec![a; 0]` is `[]`
            // regardless of `a`, so falling through to the `_` arm below
            // would push the same empty sample `SAMPLE_ARGS[..6].len()`
            // times over, repeating the same check (`docs/related-work/` §9).
            out.push(vec![]);
        }
        1 => {
            for &a in SAMPLE_ARGS {
                out.push(vec![a]);
            }
        }
        2 => {
            for &a in &SAMPLE_ARGS[..6] {
                for &b in &SAMPLE_ARGS[..6] {
                    out.push(vec![a, b]);
                }
            }
        }
        _ => {
            // Higher-arity: probe two diagonals rather than a full
            // cartesian product -- all-equal (every position gets the
            // same sampled value) and several rotations of an
            // all-small-distinct assignment (every position gets a
            // different one). The all-equal diagonal alone is
            // structurally blind to a compiled-code bug that swaps or
            // misindexes two argument positions, since swapping equal
            // values changes nothing observable -- this was a real,
            // previously-unfuzzed verification-coverage gap for every
            // arity->=3 term (see docs/related-work/ §17).
            for &a in &SAMPLE_ARGS[..6] {
                out.push(vec![a; arity]);
            }
            for offset in 0..SAMPLE_ARGS.len().min(6) {
                out.push((0..arity).map(|i| SAMPLE_ARGS[(i + offset) % SAMPLE_ARGS.len()]).collect());
            }
        }
    }
    out
}

#[cfg(test)]
mod tests;
