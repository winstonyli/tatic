# Design notes

- **Why hash-consing, not just a tree**: two independently-built terms that
  are structurally identical hash to the same value, so the JIT cache and
  the kernel's proof cache are keyed by *content*, not by which piece of
  code happened to construct the term.
- **`kernel::Expr`'s recursive fields were `Rc`, not `Box`** (history: `Expr` is now a
  `Copy` handle to an interned node, `docs/tier-cycle/`, "Kernel scaling and the id arena"):
  `Expr` was built once and then threaded through many `.clone()` calls as it was composed into
  larger proof terms (the model prover's pre-stage-4 `Anchored` reshifting
  pattern especially, `docs/related-work/` §72, but also plain composition
  like `cong_n`'s per-argument accumulation) —
  with `Box`, every one of those clones was a full deep copy, cost scaling
  with however large the accumulated term had grown by that point, not with
  what actually changed. With `Rc`, `#[derive(Clone)]` clones each field by
  bumping a refcount, so cloning an `Expr` of any size was O(1) and its
  children were genuinely shared. This was deliberately *not* full
  hash-consing — there was no intern table, so two independently-built but
  equal subterms still got distinct allocations — but it removed the real
  cost this crate was paying, worth ~2x on `fib`'s cold-compile time (see
  Benchmarks). On its own it didn't fix branching-leaf instance proofs
  being slow — that cost turned out to live in `shift` (see the next
  entry), not cloning.
- **No `shift` cache**: `tatic-kernel` once had a thread-local cache scoped
  around instance proofs (`with_shift_cache`), engaged from a dry run of
  how many nodes an instance visits. It won ~2x on `fib(8)` by recovering
  reshifts that eager substitution caused. Once `subst_top` shifted its
  argument only where used (`docs/related-work/` §53), the cache cost more
  to fill and drop than it saved on every term measured, so it was
  removed (§54), along with its hidden state in the kernel.
- **Why a predicative kernel with exactly these four primitives**: see
  `tatic-kernel`'s module docs. `Pi`/`Sort`/`Id`/`Sigma` and their
  eliminators are the whole former set; there is no primitive inductive
  type former. Base types like `Int` and `Bool` are postulated, the same
  approach real kernels take, and Church encodings of Bool/Nat compute by
  `def_eq` (`crates/tatic-kernel/tests/church_encoding.rs`). A
  `W`/`Sup`/`WRec` former was once the fifth primitive (it derived `Empty`
  with no postulate and gave recursors that computed by `refl`), and was
  removed because nothing in the pipeline built a W term; its rationale is
  in the history indexed by `docs/tier-cycle/README.md`. `Sigma` is primitive
  because a Church/impredicative encoding of a dependent sum from `Pi`
  alone does not reduce by `refl`.
- **Why sample verification never goes away**: it is the only check in
  the system that touches the WAT wasmtime actually executes. Every
  kernel proof is stated over the gate's reading of the emitted
  instruction list (`gate.rs`) and the machine's model of wasm
  (`tatic_wasm`), so a theorem covering every input still rests on that model
  being faithful to wasmtime (`docs/proven.md` lists what it trusts). Sample
  verification is simple, total, and always applicable, so it stays the
  first half of the installation gate regardless of how far proof
  coverage grows — the proof is what extends coverage beyond the
  battery, not what replaces it. (Until the model provers were deleted,
  in the commit `proof: delete the model provers`, the proofs were instead stated over a `denote` that modelled
  the compiler rather than reading its output, which left WAT emission itself unchecked.)
- **Division by zero (and `MIN / -1`) is outside the theorems' claim**: they treat `/` and
  `%` as opaque postulated operators with no computation rule, so a
  theorem holds for every total reading of `x / 0` and of `MIN / -1`, and a term that
  divides by zero can still be kernel-verified. There the Wasm traps and
  `eval` returns `DivisionError`, which `verify()` counts as agreement, so no
  wrong value is reachable. (The deleted per-instance prover picked branches with
  `eval` itself and declined an execution that
  divides by zero; until 2026-10-27 (cleanup plan CU1) a private evaluator
  of its own took `x / 0 = 0`.)
- **`Anchored`, and a staleness bug it doesn't automatically prevent**
  (history; the type is gone as of stage 4, `docs/related-work/` §72): back
  when a postulate's `Expr` reference was a `Var` index, only valid
  relative to the postulate context's length *at the moment it's
  resolved*, `Anchored` reshifted one held across further pushes, but
  nothing stopped code from resolving a plain `Expr` and holding it
  unwrapped instead. That exact mistake caused two real bugs in this
  project (the model provers' `Ev`-witness builder, then `denote_closure`), each only
  surfacing as an opaque kernel type-mismatch far from the actual cause.
  Stage 3 made the whole class structurally impossible — `Postulates::get`
  now returns a `Const`, which no push shifts (§69) — so `Anchored` had
  nothing left to do and was deleted. `denote.rs` had a
  `debug_assert_has_type` (debug-only) at the return point of every
  function that composed an `Expr` from more than one recursive sub-call,
  to turn an instance of this bug class into an immediate,
  precisely-located panic; both went with the model provers (deleted in the commit `proof: delete the model provers`).

