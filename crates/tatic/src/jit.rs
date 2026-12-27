//! JIT cache: the piece that realizes "if a high-level transformation is
//! found to be equivalent to a low-level sequence of operations on the
//! target machine, use that for future invocations."
//!
//! For a given term hash and call count we only ever pay the compile cost once:
//!
//! 1. First call: try to compile the call (`compile::compile_specialised`, which builds `applied(h, n)`, the
//!    term `h` closed over the call's `n` arguments (`verify/spec_check.rs`), specialises it, then compiles with
//!    `try_compile`, expanding the `Rec`s of a base that declines; its claim, by checked traces (βv, distribute, fold,
//!    table and η steps) and not kernel-checked, is stated there). If that fails, the term at this count simply isn't in the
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
mod hd_corpus_tests;
#[cfg(test)]
mod op_table_tests;
#[cfg(test)]
mod table_step_tests;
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
use crate::verify::spec_check::Laws;

// The largest is 12, not 20: `verify` interprets every sample, and `fib(20)`
// alone was 4.6 of a 15.5 ms cold-call total (docs/related-work/ §71).
const SAMPLE_ARGS: &[i64] = &[0, 1, 2, 3, 5, -1, -3, 7, 12];

/// A module instantiated in a store of its own: dropping it frees the instance, so a refused candidate leaves nothing
/// behind and an engine's entries are not counted against one store's limits (10000 instances, tables and memories).
pub(crate) struct Installed {
    /// The instance on the engine with the large limit: a thread with room for it calls this one directly, and any
    /// other call that needs the large limit runs it on wasmtime's fiber (`Room`).
    large: Inst,
    /// The same module on the engine at the floor limit, for a thread with room for that limit only.
    small: Small,
}

/// The second instance of an `Installed`, made at the first call that wants it (each costs a compile and a store).
enum Small {
    Unbuilt { engine: Engine, bytes: Vec<u8> },
    Built(Inst),
    /// There is none: the engine has one limit, or the build failed (final for the entry). Such a call runs on the fiber.
    Absent,
}

impl Small {
    fn get(&mut self) -> Option<&mut Inst> {
        if let Small::Unbuilt { engine, bytes } = self {
            *self = Inst::new(engine, bytes).map_or(Small::Absent, Small::Built);
        }
        match self {
            Small::Built(inst) => Some(inst),
            _ => None,
        }
    }
}

/// How a thread may enter Wasm, by its remaining stack (`JitEngine::room`): directly at the engine's limit; directly
/// at the floor limit, run again on the fiber if that overflows; or on the fiber alone.
#[derive(Clone, Copy)]
enum Room {
    Large,
    Small,
    Fiber,
}

/// One instance in a store of its own.
struct Inst {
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
    /// Calls `eval` answered: a decline entry's.
    pub interpreted: u64,
    /// Calls through `apply` that overflowed the floor limit and were run again on the fiber at the engine's limit
    /// (`Room::Small`); a sample of `verify` that does is not counted.
    pub reruns: u64,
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
    /// An engine at the floor limit, `MIN_WASM_STACK`, when `engine`'s limit is larger: a thread with room for the
    /// floor limit but not for `wasm_stack` enters Wasm through it (`Room::Small`).
    small: Option<Engine>,
    /// The engine's `max_wasm_stack` (see `new`).
    wasm_stack: usize,
    /// Every outcome is a fact about a term at a call count (`compile::compile_specialised`), so the key is both.
    cache: HashMap<(Hash, usize), CacheEntry>,
    /// The laws the specialiser may take a table step by (`with_laws`); none by default.
    laws: Laws,
    pub stats: Stats,
}

/// Stack `room` wants beyond a limit: wasmtime counts the limit from where wasm is entered, and the
/// host frames of the call itself sit above that.
const WASM_STACK_MARGIN: usize = 256 * 1024;
const MIN_WASM_STACK: usize = 512 * 1024;

impl JitEngine {
    /// An engine whose Wasm stack limit is half the building thread's remaining stack (at least wasmtime's 512 KiB
    /// default), so a compiled recursion reaches a depth that follows that thread, from whatever thread it is called
    /// (`room`). An engine built with little room keeps wasmtime's default limit. A `Trap` is no answer; `Ok(v)` agrees
    /// with `eval`.
    pub fn new() -> Self {
        let wasm_stack = stacker::remaining_stack().map_or(MIN_WASM_STACK, |room| MIN_WASM_STACK.max(room / 2));
        let engine = Self::engine_at(wasm_stack);
        let small = (wasm_stack > MIN_WASM_STACK).then(|| Self::engine_at(MIN_WASM_STACK));
        JitEngine {
            engine,
            small,
            wasm_stack,
            cache: HashMap::new(),
            laws: Laws::default(),
            stats: Stats::default(),
        }
    }

    /// `new`, with the laws its specialiser may take a table step by. The `Laws` is built by the gate
    /// (`gate/law.rs#prove_law`), which adds a pair only once the kernel has checked it.
    pub fn with_laws(laws: Laws) -> Self {
        JitEngine { laws, ..Self::new() }
    }

    /// The laws this engine specialises under.
    pub fn laws(&self) -> &Laws {
        &self.laws
    }

    fn engine_at(limit: usize) -> Engine {
        let mut config = wasmtime::Config::new();
        // wasmtime rejects `max_wasm_stack` above `async_stack_size` (default 2 MiB), the size of the fiber's stack.
        config.max_wasm_stack(limit).async_stack_size(limit + 2 * 1024 * 1024);
        // A trap is `EvalError::Trap` and nothing reads its backtrace; capturing one cost a diverging call over a
        // second and about 1 GB (`docs/tier-cycle/`, "The applied entry (2026-12-21)").
        config.wasm_backtrace(false);
        Engine::new(&config).expect("a nonzero max_wasm_stack below async_stack_size is a valid config")
    }

    /// How this thread may enter Wasm: the largest of the two limits its remaining stack holds is called directly (a
    /// limit above the real room would abort the process on overflow, not trap), and a thread that holds neither
    /// calls on wasmtime's fiber, a stack of its own at the engine's limit. A platform that reports no room calls
    /// directly, as wasmtime's default does.
    fn room(&self) -> Room {
        let room = stacker::remaining_stack();
        let fits = |limit: usize| room.is_none_or(|r| r >= limit + WASM_STACK_MARGIN);
        if fits(self.wasm_stack) {
            Room::Large
        } else if fits(MIN_WASM_STACK) {
            Room::Small
        } else {
            Room::Fiber
        }
    }

    /// Apply the term `h` (a function of `args.len()` integer arguments) to
    /// `args`, transparently using a JIT-compiled implementation once one
    /// has been compiled and verified for this exact term at this count. `Ok(v)` agrees with
    /// `eval`; `Err(Trap)` is no answer (the depth a recursion reaches follows
    /// the stack of the thread that built the engine, see `new`). Every thread
    /// runs the compiled form, the samples of `verify` included; how it enters
    /// Wasm follows its remaining stack (`room`), and the first call of a term
    /// compiles, checks and installs it on the calling thread, with a checking
    /// thread's room (`gate::with_check_room`).
    pub fn apply(&mut self, terms: &TermStore, h: Hash, args: &[i64]) -> Result<i64, EvalError> {
        let room = self.room();
        let key = (h, args.len());
        match self.cache.get(&key) {
            Some(CacheEntry::Compiled(_)) => {
                self.stats.cache_hits += 1;
                self.call_compiled(key, args, room)
            }
            Some(CacheEntry::NotCompilable)
            | Some(CacheEntry::IllTyped)
            | Some(CacheEntry::FailedVerification)
            | Some(CacheEntry::NoUniversalProof) => {
                self.stats.interpreted += 1;
                eval::apply_term(terms, h, args)
            }
            None => self.compile_verify_and_apply(terms, h, args, room),
        }
    }

    fn compile_verify_and_apply(
        &mut self,
        terms: &TermStore,
        h: Hash,
        args: &[i64],
        room: Room,
    ) -> Result<i64, EvalError> {
        let key = (h, args.len());
        match gate::with_check_room(|| self.try_install(terms, h, args.len())) {
            Ok(()) => {
                self.stats.cache_hits += 1;
                self.call_compiled(key, args, room)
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
        let Some(crate::jit::compile::Compiled { frag, term }) = crate::jit::compile::compile_specialised(terms, h, nargs, &self.laws) else {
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
        // (see `compile::compile_specialised`) βv, distribute, fold, table and η steps, which preserve types (`docs/proven.md`, "An expanded term is typable whenever its base is",
        // "A distributed term is typable whenever its source is", "A folded term is typable whenever its source is" and
        // "A table-stepped term is typable whenever its source is"). A table step is sound only for a typed term
        // (`spec_check.rs`'s header), and this check is what makes it so: nothing below runs for an untyped `h`. An expanded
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
        debug_assert_eq!(installed.large.hp_global.is_some(), frag.needs_hp_reset, "compile.rs's export and needs_hp_reset flag should always agree");

        // The samples enter Wasm by the room of the stack the install runs on (`compile_verify_and_apply`).
        if !Self::verify(terms, h, &mut installed, nargs, self.room()) {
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
    fn verify(terms: &TermStore, h: Hash, installed: &mut Installed, arity: usize, room: Room) -> bool {
        for sample in sample_arg_vectors(arity) {
            let interpreted = eval::apply_term(terms, h, &sample);
            let compiled = installed.invoke(&sample, room, &mut 0);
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

    fn call_compiled(&mut self, key: (Hash, usize), args: &[i64], room: Room) -> Result<i64, EvalError> {
        let Some(CacheEntry::Compiled(installed)) = self.cache.get_mut(&key) else {
            unreachable!("call_compiled invoked without a compiled cache entry");
        };
        installed.invoke(args, room, &mut self.stats.reruns)
    }

    fn instantiate(&self, wat: &str) -> Option<Installed> {
        let bytes = wat::parse_str(wat).ok()?;
        let large = Inst::new(&self.engine, &bytes)?;
        let small = self.small.clone().map_or(Small::Absent, |engine| Small::Unbuilt { engine, bytes });
        Some(Installed { large, small })
    }
}

impl Inst {
    fn new(engine: &Engine, bytes: &[u8]) -> Option<Inst> {
        let module = Module::new(engine, bytes).ok()?;
        let mut store = Store::new(engine, ());
        let instance = Instance::new(&mut store, &module, &[]).ok()?;
        let func = instance.get_func(&mut store, "f")?;
        let hp_global = instance.get_global(&mut store, "hp");
        Some(Inst { store, func, hp_global })
    }

    /// Calls `func` on this thread's stack, or with `fiber` on a stack of wasmtime's own at the engine's limit,
    /// first resetting `hp_global` to `0` if present (see its docs): every call of a compiled function goes through
    /// here, so each gets a fresh bump allocator however often the instance has been called.
    fn call(&mut self, wargs: &[Val], results: &mut [Val], fiber: bool) -> wasmtime::Result<()> {
        if let Some(hp) = self.hp_global {
            hp.set(&mut self.store, Val::I32(0)).expect("hp is always a mutable i32 global when exported");
        }
        if !fiber {
            return self.func.call(&mut self.store, wargs, results);
        }
        let mut call = std::pin::pin!(self.func.call_async(&mut self.store, wargs, results));
        match std::future::Future::poll(call.as_mut(), &mut std::task::Context::from_waker(std::task::Waker::noop())) {
            std::task::Poll::Ready(called) => called,
            std::task::Poll::Pending => unreachable!("a module without imports has nothing to wait for"),
        }
    }
}

impl Installed {
    /// Calls the compiled function the way `room` says (both `verify`'s sample calls and every cached call
    /// `call_compiled` makes come through here). A call that overflows the floor limit has done nothing a caller can
    /// see, so it is run again on the fiber at the engine's limit and counted in `reruns`.
    fn invoke(&mut self, args: &[i64], room: Room, reruns: &mut u64) -> Result<i64, EvalError> {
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
        let called = match room {
            Room::Large => self.large.call(wargs, &mut results, false),
            Room::Fiber => self.large.call(wargs, &mut results, true),
            Room::Small => match self.small.get() {
                None => self.large.call(wargs, &mut results, true),
                Some(small) => match small.call(wargs, &mut results, false) {
                    Err(e) if e.downcast_ref::<wasmtime::Trap>() == Some(&wasmtime::Trap::StackOverflow) => {
                        *reruns += 1;
                        self.large.call(wargs, &mut results, true)
                    }
                    called => called,
                },
            },
        };
        called.map_err(|_| EvalError::Trap)?;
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
