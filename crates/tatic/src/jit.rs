//! JIT cache: the piece that realizes "if a high-level transformation is
//! found to be equivalent to a low-level sequence of operations on the
//! target machine, use that for future invocations."
//!
//! For a given term hash and call count we only ever pay the compile cost once:
//!
//! 1. First call: try to compile the call (`compile::compile_specialised`, which builds `applied(h, n)`, the
//!    term `h` closed over the call's `n` arguments (`verify/spec_check.rs`), specialises it, then compiles with
//!    `try_compile`, expanding the `Rec`s of a base that declines; its claim, by checked traces (βv, distribute, fold
//!    and η steps) and not kernel-checked, is stated there). If that fails, the term at this count simply isn't in the
//!    compilable fragment — fall back to the interpreter and remember not to try again, at this count.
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
//! 3. Every later call for that same hash at the same count — content-addressed, so any
//!    structurally identical term anywhere hits the same entry — skips
//!    straight to the compiled, native-speed path (or, for a decline, the interpreter).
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
#[cfg(test)]
mod memory_cap_tests;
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

/// A module instantiated in a store of its own: dropping it frees the instance, so a refused candidate leaves nothing
/// behind and an engine's entries are not counted against one store's limits (10000 instances, tables and memories).
pub(crate) struct Installed {
    /// Owns the instance, and through it the module behind `func`.
    store: Store<()>,
    func: wasmtime::Func,
    /// The exported `"hp"` global (`compile::CompiledFragment`'s
    /// `needs_hp_reset` docs), for a fragment with at least one
    /// capturing closure -- `invoke` resets it to `0` before every
    /// call, since this same compiled instance is reused across many
    /// separate calls (that's the whole point of this cache), and
    /// the bump allocator itself never reclaims anything. `None` for
    /// a fragment with no capturing closures at all.
    hp_global: Option<wasmtime::Global>,
}

pub(crate) enum CacheEntry {
    Compiled(Installed),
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
    /// Calls `eval` answered: a decline entry's, and any call from a thread without room for the Wasm stack limit.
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
}

pub struct JitEngine {
    engine: Engine,
    /// The engine's `max_wasm_stack` (see `new`); `apply` interprets a call from a thread with less room.
    wasm_stack: usize,
    /// Every outcome is a fact about a term at a call count (`compile::compile_specialised`), so the key is both.
    cache: HashMap<(Hash, usize), CacheEntry>,
    pub stats: Stats,
}

/// Stack `has_wasm_room` wants beyond the engine's limit: wasmtime counts the limit from where wasm is entered, and the
/// host frames of the call itself sit above that.
const WASM_STACK_MARGIN: usize = 256 * 1024;
const MIN_WASM_STACK: usize = 512 * 1024;

impl JitEngine {
    /// An engine whose Wasm stack limit is half the building thread's remaining stack (at least wasmtime's 512 KiB
    /// default), so a compiled recursion reaches a depth that follows that thread. An engine built with little room
    /// keeps wasmtime's default limit and every thread enters Wasm. A `Trap` is no answer; `Ok(v)` agrees with `eval`.
    /// `apply` from a thread with less room than the limit is the interpreter's (`has_wasm_room`).
    pub fn new() -> Self {
        let wasm_stack = stacker::remaining_stack().map_or(MIN_WASM_STACK, |room| MIN_WASM_STACK.max(room / 2));
        let mut config = wasmtime::Config::new();
        // wasmtime rejects `max_wasm_stack` above `async_stack_size` (default 2 MiB; sync calls never use that stack).
        config.max_wasm_stack(wasm_stack).async_stack_size(wasm_stack + 2 * 1024 * 1024);
        // A trap is `EvalError::Trap` and nothing reads its backtrace; capturing one cost a diverging call over a
        // second and about 1 GB (`docs/tier-cycle/`, "The applied entry (2026-12-21)").
        config.wasm_backtrace(false);
        let engine = Engine::new(&config).expect("a nonzero max_wasm_stack below async_stack_size is a valid config");
        JitEngine {
            engine,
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
    /// has been compiled and verified for this exact term at this count. `Ok(v)` agrees with
    /// `eval`; `Err(Trap)` is no answer (the depth a recursion reaches follows
    /// the stack of the thread that built the engine, see `new`). A call from a
    /// thread with less room than the engine's limit is interpreted, whatever the
    /// cache holds, and caches nothing: no Wasm is entered there, the samples of
    /// `verify` included. An engine at the floor limit counts every thread as
    /// having room (`has_wasm_room`), as wasmtime's default does.
    pub fn apply(&mut self, terms: &TermStore, h: Hash, args: &[i64]) -> Result<i64, EvalError> {
        if !self.has_wasm_room() {
            self.stats.interpreted += 1;
            return eval::apply_term(terms, h, args);
        }
        let key = (h, args.len());
        match self.cache.get(&key) {
            Some(CacheEntry::Compiled(_)) => {
                self.stats.cache_hits += 1;
                self.call_compiled(key, args)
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
        let key = (h, args.len());
        match self.try_install(terms, h, args.len()) {
            Ok(()) => {
                self.stats.cache_hits += 1;
                self.call_compiled(key, args)
            }
            Err(entry) => {
                match entry {
                    CacheEntry::IllTyped => self.stats.declined_ill_typed += 1,
                    CacheEntry::NoUniversalProof => self.stats.declined_no_universal_proof += 1,
                    CacheEntry::FailedVerification => self.stats.verification_failures += 1,
                    _ => {}
                }
                self.cache.insert(key, entry);
                self.stats.interpreted += 1;
                eval::apply_term(terms, h, args)
            }
        }
    }

    /// Compiles, checks and installs `h` for calls of `nargs` arguments, or the entry that caches why not at this count.
    fn try_install(&mut self, terms: &TermStore, h: Hash, nargs: usize) -> Result<(), CacheEntry> {
        let Some(crate::jit::compile::Compiled { frag, term }) = crate::jit::compile::compile_specialised(terms, h, nargs) else {
            return Err(CacheEntry::NotCompilable);
        };

        // The call passes `nargs` arguments; a module of another arity (a chain called short, or past, its binders)
        // cannot serve it.
        if frag.arity != nargs {
            return Err(CacheEntry::NotCompilable);
        }

        // Compiled code is untyped: an `Int` and a closure are the same
        // `i64`. Code that confuses them returns garbage where `eval` fails,
        // and neither half of the gate below sees it unless a sample reaches
        // that code (the kernel theorem is over postulated symbols with no
        // types). So only a simply typed term is installed; see `typing.rs`
        // and `docs/related-work/` §38. The check is on `h` at the call's count: the compiled
        // term has the same type there (`docs/proven.md`, "The applied term of a typed entry is typed"), `applied(h, n)` being
        // `h` applied to `n` binders and the rewrites after it
        // (see `compile::compile_specialised`) βv, distribute, fold and η steps, which preserve types (`docs/proven.md`, "An expanded term is typable whenever its base is",
        // "A distributed term is typable whenever its source is" and "A folded term is typable whenever its source is"). An expanded
        // term is typable whenever its base is: the `Rec` expansion of an under-application or a bare `Rec`
        // eta-expands one occurrence of R and never copies it (`docs/proven.md`, same section,
        // `specialise::tests::expand_recs_output_is_typed_whenever_its_base_is`).
        let Some(typed) = crate::verify::typing::well_typed(terms, h, nargs) else {
            return Err(CacheEntry::IllTyped);
        };

        // A module the engine refuses is a compiler bug like a `Rejected` one, and counted with it: the gate's shape
        // check has no `i32` kind, so it can accept a module that is not valid wasm (`PARKED.md`), and this is where that shows.
        let Some(mut installed) = self.instantiate(&frag.wat()) else {
            return Err(CacheEntry::FailedVerification);
        };
        debug_assert_eq!(installed.hp_global.is_some(), frag.needs_hp_reset, "compile.rs's export and needs_hp_reset flag should always agree");

        if !Self::verify(terms, h, &mut installed, nargs) {
            return Err(CacheEntry::FailedVerification);
        }
        // The kernel theorems are about the term that was compiled, `term`: `applied(h, n)` or a rewrite of it, whose
        // equivalence to `h` at `n` arguments is certificate-checked, not kernel-checked (see
        // `compile::compile_specialised`).
        let (proof_store, proof_term) = (&term.0, term.1);
        // The installation gate. `verify()` agreeing on the sample
        // battery is necessary but not sufficient: it is a finite
        // probe of an `i64` domain, and a compiled form installed on
        // that alone goes on to serve arbitrary arguments no evidence
        // ever covered, so only a theorem covering every input earns
        // installation (`prove_install`).
        Self::prove_install(proof_store, proof_term, &frag, typed)?;
        self.cache.insert((h, nargs), CacheEntry::Compiled(installed));
        self.stats.compiled += 1;
        Ok(())
    }

    /// Whether the gate proves `h` equal to its compiled form for every
    /// input, on top of (not instead of) the sample-based `verify()` above.
    /// `Ok` is `Verdict::Accepted`; the gate reads the fragment's records, the
    /// instruction lists that run, so a wrong body is refused even where a
    /// theorem about `h` would hold. The entry to cache otherwise:
    /// `FailedVerification` for `Rejected` (a compiler bug, counted),
    /// `NoUniversalProof` for `NotCovered`. `_typed` says the entry `h` passed
    /// `well_typed` at the call's count, which the gate's verdict assumes (`typing::WellTyped`); `h` here is the
    /// compiled term, `Compiled::term`.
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
    fn verify(terms: &TermStore, h: Hash, installed: &mut Installed, arity: usize) -> bool {
        for sample in sample_arg_vectors(arity) {
            let interpreted = eval::apply_term(terms, h, &sample);
            let compiled = installed.invoke(&sample);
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

    /// Whether `h` is installed for calls of `n` arguments: compiled, and carrying a kernel-checked
    /// equivalence theorem covering *every* input (the gate's `Accepted`).
    /// `false` for anything not yet compiled, not compilable, or declined, at that count.
    pub fn is_kernel_verified(&self, h: Hash, n: usize) -> bool {
        matches!(self.cache.get(&(h, n)), Some(CacheEntry::Compiled(_)))
    }

    fn call_compiled(&mut self, key: (Hash, usize), args: &[i64]) -> Result<i64, EvalError> {
        let Some(CacheEntry::Compiled(installed)) = self.cache.get_mut(&key) else {
            unreachable!("call_compiled invoked without a compiled cache entry");
        };
        installed.invoke(args)
    }

    fn instantiate(&self, wat: &str) -> Option<Installed> {
        let bytes = wat::parse_str(wat).ok()?;
        let module = Module::new(&self.engine, &bytes).ok()?;
        let mut store = Store::new(&self.engine, ());
        let instance = Instance::new(&mut store, &module, &[]).ok()?;
        let func = instance.get_func(&mut store, "f")?;
        let hp_global = instance.get_global(&mut store, "hp");
        Some(Installed { store, func, hp_global })
    }
}

impl Installed {
    /// Calls `func`, first resetting `hp_global` to `0` if present (see
    /// `Installed::hp_global`'s docs) -- every call site goes
    /// through here (both `verify`'s own sample calls and every real,
    /// cached call `call_compiled` makes), so every actual invocation of
    /// a compiled function gets a fresh bump allocator regardless of how
    /// many times this same instance has been called before.
    fn invoke(&mut self, args: &[i64]) -> Result<i64, EvalError> {
        if let Some(hp) = self.hp_global {
            hp.set(&mut self.store, Val::I32(0)).expect("hp is always a mutable i32 global when exported");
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
        self.func.call(&mut self.store, wargs, &mut results)
            .map_err(|_| EvalError::Trap)?;
        match results[0] {
            Val::I64(n) => Ok(n),
            _ => Err(EvalError::TypeError),
        }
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
