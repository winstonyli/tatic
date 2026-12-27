---
status: active
---

# Class table step Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** milestone v0.17 of `ROADMAP.md`: the specialiser rewrites a word subterm to a smaller one by a law the kernel
accepted at width 64, the checker replays that step by instantiation, and the 25 routines of
`docs/corpora/hd-own/cases.txt` are installed with and without it and their instruction counts recorded.

**Architecture:** a law is a closed pattern pair held in a `Laws` (in `crates/tatic/src/verify/spec_check.rs`); the
gate (a new law.rs in `crates/tatic/src/gate/`) states each law from the pair alone and has the kernel check an
untrusted prover's proof before the one adder runs; the checker replays `Kind::Table` with its own `beta`, and the
specialiser finds instances by a matcher of its own. church-bv is a dev-dependency: a test-side proposer turns its class
table into laws, and nothing outside tests builds a non-empty `Laws`.

**Spec (binding):** `docs/superpowers/specs/2026-12-26-class-table-step-design.md`. A step below says "per spec section
N, plus:" and then lists only what the spec leaves to the plan. Probes: `docs/runs/2026-12-26/v17_table_steps_by_width.tsv`,
`docs/runs/2026-12-26/v17_row_statement_spikes.txt`, `docs/runs/2026-12-26/v17_pattern_law_by_beta.txt` and the three
`v17_*.patch` files in `docs/runs/2026-12-26/patches/` (working code for the three).

## Global Constraints

- Work in `C:/Users/Winston Li/Documents/GitHub/tatic/.claude/worktrees/next-f` (branch `dec-fast`). Before the first
  build: C: has at least 5 GB free, no orphan `cargo`, `rustc` or `python` of ours, no live exclusive CPU lease.
- Every cargo run goes through the wrapper, called from bash, with this plan's one target dir and `-j 6`. Written below
  as `run <kind> <name> '<cargo args>'`, it means:
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind <kind> -Name <name> -Affinity CFF -Command 'set "CARGO_TARGET_DIR=%LOCALAPPDATA%\cargo-targets\tatic-v17" && cargo <cargo args>'`.
  A step passes only when `out.log` has `test <full name> ... ok` for each test it names (a filter that matches
  nothing also exits 0). A run expected over two minutes (the first build in the new target dir: about 10 minutes) is
  `-Detach`ed with a watcher.
- **The suites** (spec, "Stages"), at each stage's end: `run gate v17-<stage>-suites 'test -p tatic -p tatic-wasm -p church-bv -j 6'`.
- Every task's last steps run `bash scripts/check/all.sh` (expect `all: ok`; over 2 minutes) before its commit, and
  `bash scripts/check/tour_check.sh` when the task edits `docs/TOUR.md`.
- Endings: run `git ls-files --eol <file>` before editing a file and keep its endings (the work tree mixes CRLF and
  LF, `Cargo.lock` is CRLF); new files are LF. Never `sed -i`; never `cargo fmt`. Python never reads stdin (write a
  script file, run `python -P f.py < /dev/null`).
- Sizes (`size_check.sh`, `test_placement_check.sh`): `crates/tatic/src/jit/tests.rs` (983) and
  `crates/tatic/src/jit/compile/tests.rs` (944) gain no lines: their callers change in place. Check `wc -l` on
  `crates/tatic/src/verify/spec_check/tests.rs` after Task 2.
- Docs: a cite of a `docs/proven.md` section or a findings section quotes the exact title. A doc comment outside
  `crates/tatic/src/gate/` and test code must not name the adder (the guard of Task 1 reads comments). Docs change in
  the commit that makes them false; a commit that touches a module, a stage of a flow or a glossary term updates
  `docs/TOUR.md`.
- `MAX_LAW_WORK` is provisionally `1 << 22` and is fixed in Task 4 from its measurement. Laws are stated and checked at
  width 64 only. No `catch_unwind` is added (`within_work` is the one unwind, `scripts/check/catch_unwind_allowlist.txt` unchanged).
- One form each of `check`, `replay`, `specialise`, `compile_specialised`, `compile_specialised_why`,
  `compile_candidate`: the parameter is added and every caller edited once, passing `&Laws::default()` where it has no
  laws. No compatibility shims.
- Commits: `git status --short`, `git add` with explicit pathspecs (and `docs/runs.md` for the wrapper's rows),
  `git diff --cached --stat`, a message ending with the session's attribution line. Never push, tag or bump.
- A failure no step names, or a measurement outside what a step expects, is a **STOP**: report the output in full and
  leave the tree uncommitted. Nothing is raised or re-pinned to get past one.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| `Laws`, `TableArgs`, `Laws::law_shape`, `Laws::add_checked_law`, `Kind::Table`, `check`'s `&Laws`, the header's contract | `crates/tatic/src/verify/spec_check.rs`, tests in `crates/tatic/src/verify/spec_check/tests.rs` | nothing | nothing |
| `replay`'s `&Laws` and `Table` arm; the finder `find_table`, matcher `instance`, `table_contract`, `specialise`'s `&Laws` | `crates/tatic/src/jit/specialise.rs`, tests in `crates/tatic/src/jit/specialise/tests.rs` | nothing | nothing |
| `&Laws` on the compile entries; `JitEngine::with_laws`, `JitEngine::laws`; the engine under a hand law | `crates/tatic/src/jit/compile.rs`, `crates/tatic/src/jit.rs`; table_step_tests.rs (new) in `crates/tatic/src/jit/` | nothing (`new` calls `with_laws(Laws::default())`) | nothing |
| The statement builder, totality test, lemma replay, `MAX_LAW_WORK`, the adder's one caller | law.rs (new) in `crates/tatic/src/gate/`, tests in law/tests.rs there | nothing | nothing |
| `representative`, `prove_at_64`; `Setup::empty`; `Lemmas::keep_proofs` | class_laws.rs (new) in `crates/church-bv/src/` (`pub mod class_laws;` in `crates/church-bv/src/lib.rs`); `crates/church-bv/src/job.rs` | the `cfg(test)` on `Lemmas::proofs` | nothing |
| The dev-dependency `church-bv = { path = "../church-bv" }` | `crates/tatic/Cargo.toml` | nothing | the "no crate edge" note of `crates/tatic/src/testing/hd_corpus.rs` |
| `prefix_over`: church text to prefix text over k binders, shifts ignoring their second operand (a `lenient` flag of the file's `Reader`, set only by it) | `crates/tatic/src/testing/hd_corpus.rs` | nothing (`to_prefix` and its test unchanged) | nothing |
| `laws_of`, the one hand-built-`Laws` helper | `crates/tatic/src/testing/test_corpus.rs` (shared test terms; 190 lines) | nothing | nothing |
| The proposer; the two-arm measurement | law_proposer.rs (new) in `crates/tatic/src/testing/`; `crates/tatic/src/jit/hd_corpus_tests.rs` | nothing | nothing |
| The adder guard, its test, a line in `CLAUDE.md` | law_adder_check.sh and law_adder_check_check.sh (new) in `scripts/check/` | nothing | nothing |
| Docs: `docs/proven.md`, `docs/TOUR.md`, `README.md`, `ROADMAP.md`, `PARKED.md`, `docs/learned-vs-fixed.md`, `docs/tier-cycle/README.md` and a new findings section; run records under `docs/runs/` and rows in `docs/runs.md` | each in the commit that makes it false | nothing | nothing |

Nothing is superseded: `Table` is a fifth kind beside four. Code that matches every `Kind` gains the arm
(`crates/tatic/src/jit/specialise.rs#replay`, `kinds` in `crates/tatic/src/jit/specialise/tests.rs`).

## Review Focus

1. **Binder order, repeated or crossed arguments.** Slot 0 is the outermost binder, `Var(k-1)` in the body. Pinned by
   `accepts_a_table_step_at_each_probed_site` and `rejects_a_table_step_off_its_law` (Task 2).
2. **Open arguments under binders.** `accepts_a_table_step_at_each_probed_site` (the probe's four depths) and
   `table_steps_reach_their_hand_built_forms` (its `TB` row, under a lambda).
3. **A dropped compound operand.** `rejects_a_table_step_off_its_law` (its compound-argument row, Task 2) and
   `table_steps_reach_their_hand_built_forms` (its compound-argument row: the matcher offers none, Task 5).
4. **The statement's spelling** (literals, -1, `var(k + i)`, a dropped binder, a false pair with a true pair's proof).
   `the_stage_b_laws_are_accepted_under_the_cap` and `the_gate_refuses_what_the_church_prover_cannot_back` (Task 4).
5. **The typing contract** (a `Var` holding a closure; the install type-checks first).
   `table_stepped_forms_are_typed_whenever_their_sources_are` (Task 2) and `a_table_step_never_installs_an_ill_typed_term`
   (Task 5).

## Interfaces decided here

```rust
// crates/tatic/src/verify/spec_check.rs
/// Laws a gate accepted: closed pairs `(lam (x1 .. xk) l, lam (x1 .. xk) r)` in a store of their own, in insertion order.
#[derive(Default)]
pub struct Laws { store: TermStore, rules: Vec<(Hash, Hash)> } // linear scans: a few dozen laws
impl Laws {
    /// `k` when the pair has the shape of a law, else why not. Pure; the adder calls it.
    pub fn law_shape(store: &TermStore, lhs: Hash, rhs: Hash) -> Result<usize, &'static str>;
    /// Copies the pair in after `law_shape`; Ok and nothing added when the same pair is held already.
    pub fn add_checked_law(&mut self, store: &TermStore, lhs: Hash, rhs: Hash) -> Result<(), &'static str>;
    pub fn iter(&self) -> impl Iterator<Item = (Hash, Hash)> + '_; // insertion order
    pub fn store(&self) -> &TermStore;
}
/// A table step's arguments, outermost binder first: one to three, the unused slots a fixed filler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableArgs { len: u8, slots: [Hash; 3] }
impl TableArgs { pub fn new(args: &[Hash]) -> Option<TableArgs>; pub fn as_slice(&self) -> &[Hash]; }
pub enum Kind { BetaV, Eta, Dist, Fold, Table { lhs: Hash, args: TableArgs } }
pub fn check(store: &TermStore, h: Hash, trace: &[Step], claimed: Hash, laws: &Laws) -> Result<(), CheckError>;

// crates/tatic/src/jit/specialise.rs (the laws parameter goes last everywhere)
pub fn specialise(store: &TermStore, h: Hash, laws: &Laws) -> Specialised;
#[cfg(test)] pub(crate) fn replay(store: &TermStore, h: Hash, trace: &[Step], laws: &Laws) -> Option<(TermStore, Hash)>;
// crates/tatic/src/jit/compile.rs
pub fn compile_specialised(store: &TermStore, h: Hash, n: usize, laws: &Laws) -> Option<Compiled>;
pub fn compile_specialised_why(store: &TermStore, h: Hash, n: usize, laws: &Laws) -> Result<Compiled, Decline>;
fn compile_candidate(store: TermStore, h: Hash, sp: Specialised, laws: &Laws) -> Result<Compiled, Decline>;
// crates/tatic/src/jit.rs
impl JitEngine { pub fn with_laws(laws: Laws) -> Self; pub fn laws(&self) -> &Laws; } // `new()` = `with_laws(Laws::default())`

// law.rs in crates/tatic/src/gate/ (`pub mod law;` in gate.rs)
pub const MAX_LAW_WORK: u64 = 1 << 22; // provisional; Task 4 fixes it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LawRefusal { Shape(&'static str), Partial(&'static str), NoProof, Kernel(String) /* a lemma's: "lemma i: why" */, OverWork }
/// The prover returns a closed proof of the statement and its lemma table in order (each a statement with its proof,
/// `None`: none given): the tuple church-bv returns. Ok: the kernel work of the capped checks.
pub fn prove_law(laws: &mut Laws, store: &TermStore, lhs: Hash, rhs: Hash,
                 prover: impl FnOnce(&Expr) -> Option<(Expr, Vec<(Expr, Option<Expr>)>)>) -> Result<u64, LawRefusal>;
pub fn prove_law_within(budget: u64, /* the same arguments */) -> Result<u64, LawRefusal>;

// crates/church-bv/src/class_laws.rs (`pub mod class_laws;`); crates/church-bv/src/job.rs
pub fn representative(term: &str) -> Option<String>;
pub fn prove_at_64(lhs: &str, rhs: &str) -> Option<(Expr, Vec<(Expr, Option<Expr>)>)>;
impl Setup { pub fn empty() -> Arc<Setup>; }      // Setup::from_env(Env::default()): no LEMMA_CACHE, no switches
pub struct Lemmas { /* .. */ pub keep_proofs: bool, pub proofs: Vec<Option<PExpr>> /* no longer cfg(test) */ }

// crates/tatic/src/testing/: test_corpus.rs, hd_corpus.rs, law_proposer.rs (all pub(crate))
pub(crate) fn laws_of(pairs: &[(&str, &str)]) -> Laws; // prefix text per side, through `source` and the adder; unwraps
pub(crate) fn prefix_over(term: &str, k: usize) -> Result<String, String>;
pub(crate) struct Offer { pub lhs: String, pub rhs: String, pub table: (String, String), pub answer: Result<u64, LawRefusal> }
pub(crate) fn propose(routines: &[(TermStore, Hash, usize)], rep: &dyn Fn(&str) -> Option<String>) -> (Laws, Vec<Offer>);
```

- Plan call: `TableArgs` (private fields, built only by `new`) keeps `Kind` and `Step` `Copy + Eq` with one canonical
  value per argument list; the filler is `Hash::from([0u8; 32])`. An `[Option<Hash>; 3]` would admit gaps.
- Plan call: the adder's error is `&'static str`, like `CheckError::reason`; its doc says `k = 0` is refused (see the
  open points). The checker's own `rhs` lookup is a private scan; `replay` finds a law's rhs by `Laws::iter`.
- Plan call: `Lemmas` keeps proofs when `cfg!(test) || self.keep_proofs`; `class_laws` sets `keep_proofs` on its fresh
  job. The miner pays nothing, and every church-bv test keeps its `replay`.
- Plan call: `prove_at_64` proves through `Classes::get().step(job, 64, k, &lhs)` and `law_proof`, and answers `None`
  unless the step's representative is `rhs`; `k` is `1 + lhs.max_var()`.
- Plan call: stage A changes only `check` and `replay` (callers pass the default; `compile_candidate` passes
  `&Laws::default()` until Task 5); `specialise` and the compile entries gain theirs in Task 5.

---

## Stage A

### Task 1: `Laws`, its adder and the adder's guard

**Files:** Modify `crates/tatic/src/verify/spec_check.rs`, `crates/tatic/src/verify/spec_check/tests.rs`, `CLAUDE.md`,
`docs/TOUR.md` (the glossary's "Laws" entry, `crates/tatic/src/verify/spec_check.rs#Laws`);
Create law_adder_check.sh and law_adder_check_check.sh in `scripts/check/` (modelled on `scripts/check/one_prover_check.sh`
and its `_check_check.sh`, with `scripts/check/lib.sh`'s `not_test_code`, `repo`, `want`, `finish`); front matter of the
spec and this plan.

- [ ] **Step 1: Front matter.** With the Edit tool set `status: active` in the spec and in this plan.
- [ ] **Step 2: Write the failing tests.**
  - `the_adder_refuses_what_is_not_a_law` (source text through `crate::support::samples::source`):

  ```rust
  let rows: [(&str, &str, Result<(), &str>); 11] = [
      ("(lam (x y) (xor (xor x y) y))", "(lam (x y) x)", Ok(())),
      ("(lam (x y z) (or (and x y) (and x z)))", "(lam (x y z) (and x (or y z)))", Ok(())),
      ("(lam (x) x)", "(lam (x) (add x 0))", Err("the lhs body is not an operator")),
      ("(lam (x) 5)", "(lam (x) 5)", Err("the lhs body is not an operator")),
      ("(lam (x y) (add x 1))", "(lam (x y) x)", Err("a binder does not occur in the lhs body")),
      ("(lam (q) (add q ((lam (x) x) 1)))", "(lam (q) q)", Err("a body holds a binder, an application or an if")),
      ("(lam (x) (add x 0))", "(lam (x y) x)", Err("the two sides bind different numbers of variables")),
      ("(lam (x) (add x (lam (z) z)))", "(lam (x) x)", Err("a body holds a binder, an application or an if")),
      ("(lam (x) (add x (if x 1 2)))", "(lam (x) x)", Err("a body holds a binder, an application or an if")),
      ("(add 2 3)", "5", Err("a law binds one to three variables")),
      ("(lam (a b c d) (add (add a b) (add c d)))", "(lam (a b c d) a)", Err("a law binds one to three variables")),
  ];
  ```
  plus a variable no binder binds (built by hand: `Abs(Prim(add, Var(0), Var(1)))` against `Abs(Var(0))`, reason
  `"a body has a variable no binder binds"`), a second rhs for a held lhs (`"the lhs is held with another rhs"`), and
  the same pair twice (`Ok`, one pair in `iter()`). Assert each `Laws::default().add_checked_law(&s, l, r)`, and that a
  refused pair leaves `iter()` empty.
  - law_adder_check_check.sh (throwaway repo via `repo law_adder_check.sh`): a clean tree passes; `add_checked_law` in
    the throwaway repo's `crates/tatic/src/verify/spec_check.rs`, a file law.rs in its `crates/tatic/src/gate/`,
    `crates/tatic/src/jit/specialise/tests.rs` and a file x.rs in its `crates/tatic/src/testing/` passes; in
    `crates/tatic/src/jit/specialise.rs`, `crates/tatic/src/jit.rs` and `crates/church-bv/src/lib.rs` each fails naming
    `<file>:1:`; `add_checked_laws` (another word) passes; an untracked file is not read.
- [ ] **Step 3: Run them** — `run probe v17-t1s3 'test -p tatic -j 6 --lib -- verify::spec_check::tests::the_adder'`
  and `bash scripts/check/law_adder_check_check.sh`. Expected: FAIL (no `Laws`; no guard).
- [ ] **Step 4: Implement.** `law_shape` peels the leading `Abs` of each side (a `Rec` is not peeled) and tests, in this
  order: the lhs count is 1 to 3; the counts are equal; the lhs body is a `Prim`; each body holds only `Prim`, `Var`,
  `Lit`; every `Var` index is below `k`; every binder occurs in the lhs body. It walks with the file's own `children`
  (never `subterms`: `the_checker_imports_nothing_but_term` must pass). `add_checked_law` then refuses a held lhs with
  another rhs and copies both sides with `copy`. The guard: `git ls-files 'crates/*.rs'`, minus
  `^crates/tatic/src/(verify/spec_check\.rs$|gate/)`, through `not_test_code`, `xargs -r grep -nw add_checked_law
  /dev/null`; any hit prints the rule and exits 1, else `law_adder_check: ok`; header: path carve-outs only, no
  allowlist. `CLAUDE.md`, after the one-prover line: "A `Laws` is filled by the gate only:
  `bash scripts/check/law_adder_check.sh` fails on `add_checked_law` in a tracked `crates/` `.rs` file outside
  `crates/tatic/src/verify/spec_check.rs`, `crates/tatic/src/gate/` and test code (no allowlist;
  `law_adder_check_check.sh` tests it)."
- [ ] **Step 5: Run** — Step 3's commands plus `the_checker_imports_nothing_but_term` (expect PASS), then
  `bash scripts/check/tour_check.sh` and `bash scripts/check/all.sh` (expect `all: ok`).
- [ ] **Step 6: Commit** — `git status --short`; `git add` the two `spec_check` files, `CLAUDE.md`, `docs/TOUR.md`,
  law_adder_check.sh and law_adder_check_check.sh in `scripts/check/`, `docs/runs.md`, the spec and this plan (the plan
  is new to git); message
  "spec_check: Laws, closed pattern pairs, their one adder and its guard (v0.17 stage A)".

### Task 2: The table step in the checker

**Files:** Modify `crates/tatic/src/verify/spec_check.rs`, `crates/tatic/src/jit/specialise.rs` (`replay`),
`crates/tatic/src/jit/compile.rs` (the two `check` calls), `crates/tatic/src/testing/test_corpus.rs` (`laws_of`),
every other caller of `check` and `replay` (the compiler lists them: `crates/tatic/src/verify/spec_check/tests.rs`,
`crates/tatic/src/jit/specialise/tests.rs`, `crates/tatic/src/gate/tests/` and `crates/tatic/tests/`); Test `crates/tatic/src/verify/spec_check/tests.rs`,
`crates/tatic/src/jit/specialise/tests.rs` (`kinds`: `Kind::Table { .. } => 'T'`); Docs `docs/proven.md`, `docs/TOUR.md`.

- [ ] **Step 1: Write the failing tests** (laws through `laws_of`, written in `test_corpus.rs`: prefix text per side,
  through `source` and the adder, unwrapping).
  - `accepts_a_table_step_at_each_probed_site`: the law `(lam (x y) (xor (xor x y) y))` → `(lam (x y) x)`, at the four
    sites of `docs/runs/2026-12-26/v17_pattern_law_by_beta.txt` (same order at depth 2: leaves `v1, v0`; crossed at
    depth 3: `v0, v2`; a literal at depth 1: `v0, 7`; one variable twice at depth 1: `v0, v0`). Each source is
    `depth` lambdas over `App(Abs(site), site)` (the same hash once under one more binder); one step
    `Step { kind: Kind::Table { lhs: L, args: TableArgs::new(&[a, b]).unwrap() }, redex: site }`; the claim is `depth`
    lambdas over `App(Abs(a), a)`. Assert `check(.., &laws) == Ok(())` and that `replay(.., &laws)` reaches the same hash.
  - `accepts_a_three_variable_law`: `(lam (x y z) (or (and x y) (and x z)))` → `(lam (x y z) (and x (or y z)))` at
    `(lam (a b c) (or (and c a) (and c b)))` with args `[v0, v2, v1]`, claim `(lam (a b c) (and c (or a b)))`.
  - `rejects_a_table_step_off_its_law`, asserting `(err.step, err.reason)` on the xor law's site
    `(lam (a b) (xor (xor a b) b))`:

    | case | step | reason |
    |---|---|---|
    | `lhs` the `Laws` does not hold | the sub law's lhs | `"the laws hold no such lhs"` |
    | one argument, and three | `[v1]`, `[v1, v0, v1]` | `"argument count differs from the law's binders"` |
    | a compound argument | site `(xor (xor a (add b 1)) (add b 1))`, args `[v1, (add v0 1)]` | `"a table argument is not a value"` |
    | an argument the redex does not hold, a hash the replay store does not hold either: refused, never a panic | `[v1, Lit 9]` | `"a table argument does not occur in the redex"` |
    | crossed arguments | `[v0, v1]` | `"the law's lhs at these arguments is not the redex"` |

    and `TableArgs::new` of four hashes and of none is `None`.
  - `table_stepped_forms_are_typed_whenever_their_sources_are`: for each row, `check` with a hand trace is `Ok`,
    and `crate::verify::typing::well_typed` is `Some` on the source and on the claim at the arity given:
    `(lam (z) (xor (xor z 7) 7))` → `(lam (z) z)` (1); `(lam (z) (if (lt 1 0) (z 5) (xor (xor z 3) 3)))` →
    `(lam (z) (if (lt 1 0) (z 5) z))` (1, a dead ill-typed arm); `(lam (a b) (sub (add b a) a))` →
    `(lam (a b) b)` under `(lam (x y) (sub (add x y) y))` → `(lam (x y) x)` with args `[v0, v1]` (2, crossed).
- [ ] **Step 2: Run it** — `run probe v17-t2s2 'test -p tatic -j 6 --lib -- verify::spec_check'`. Expected: FAIL to
  compile (no `TableArgs`, `check` takes four arguments, no `laws_of`).
- [ ] **Step 3: Implement**, per spec section 3, plus: `check(store, h, trace, claimed, laws)`; the `Table` arm in the
  spec's order; for each argument, `occurs(&s, redex, a)` first (it compares hashes), and only then the value test
  factored out of `beta_v` (`fn is_value(s, t) -> bool`: `Var`, `Lit`, `Abs`, `Rec`), which resolves `a`:
  `TermStore::resolve` panics on a hash its store does not hold, and a trace is untrusted, so the checker refuses
  and never panics on one. Then `copy` both sides into the replay store and peel one `Abs` per argument with `beta`,
  outermost first. `replay(store, h, trace, laws)` gains the same arm with the
  specialiser's own `import` and `instantiate`, and its doc names table steps. Callers pass `&Laws::default()`, except
  the spec_check tests. The header (lines 1-46): the kinds are βv, η, distribution, folding and table steps; a
  paragraph for the table step (the four steps; why arguments are values; it holds where its arguments are `Int`s, not
  in every context, and the install path discharges that: `typing::well_typed` before anything runs); the `Kind`
  docs. Docs in this commit: `docs/proven.md` gains "### A table-stepped term is typable whenever its source is"
  after the folded section (an operator node replaced by an operator node, a variable or a literal over the same
  `Int` arguments; every argument sits under an operator of the lhs body; the test above), and its `h ≡ h'` bullet
  names the table step, the replay by instantiation and that it rests on the laws' kernel checks; `docs/TOUR.md`'s
  glossary gains "Table step", the eta entry's "three steps
  that are not a beta-v contraction" becomes four, and "Specialisation trace" lists table steps.
- [ ] **Step 4: Run** — `run probe v17-t2s4 'test -p tatic -j 6 --lib -- verify::spec_check jit::specialise'`; then
  `run probe v17-t2s4b 'test -p tatic -j 6 --no-run'` (every target builds, `crates/tatic/tests/` included, which
  `--lib` does not compile) and the stage's suites (`run gate v17-A-suites ..`); then
  `bash scripts/check/tour_check.sh` and `bash scripts/check/all.sh` (expect `all: ok`). Expected: PASS; every
  existing trace checks unchanged. The commit waits for all of them.
- [ ] **Step 5: Commit** — `git status --short`; `git add` the files named under Files that changed, the callers the
  compiler listed, `docs/proven.md`, `docs/TOUR.md` and `docs/runs.md`; message "spec_check: the table
  step, replayed by instantiation with the checker's own beta (v0.17 stage A)".

**Stage A done when:** the spec's Stage A holds: the adder's refusals (Task 1), the checker's refusals and the
typing test (Task 2), every existing trace unchanged, the suites (Task 2 Step 4) and `all: ok`.

---

## Stage B

### Task 3: The law gate, refusals first

**Files:** Create law.rs and law/tests.rs in `crates/tatic/src/gate/`; Modify `crates/tatic/src/gate.rs`
(`pub mod law;`), `docs/proven.md`, `docs/TOUR.md`.

- [ ] **Step 1: Write the failing tests** in law/tests.rs, on `crate::testing::on_big_thread`, each asserting the
  `Laws` stays empty (`iter().count() == 0`); no church-bv prover exists yet, so the prover is a closure:
  - `a_pair_of_no_shape_is_refused`: `(lam (x) x)` / `(lam (x) x)` is `Err(LawRefusal::Shape("the lhs body is not an operator"))`.
  - `a_partial_operator_is_refused_before_the_prover_runs`: `(lam (x y) (sub (div x y) (div x y)))` / `(lam (x y) 0)`
    is `Err(LawRefusal::Partial("div"))`, and a prover that sets a flag is never called.
  - `no_proof_is_refused`: a prover answering `None` on the xor pair is `Err(LawRefusal::NoProof)`.
  - `a_bogus_proof_is_refused`: a closed kernel term the test builds by hand that is no proof of the xor statement is
    `Err(LawRefusal::Kernel(_))`.
  - `a_lemma_with_no_proof_is_refused`: the bogus proof with one lemma `(statement, None)` is
    `Err(LawRefusal::Kernel(why))` with `why` starting `lemma 0:`.

  The over-cap refusal needs a real proof, so Task 4's adder identity at `prove_law_within(1 << 16, ..)` is its test.
- [ ] **Step 2: Run it** — `run probe v17-t3s2 'test -p tatic -j 6 --lib -- gate::law'`. Expected: FAIL to compile.
- [ ] **Step 3: Implement** law.rs per spec section 2, plus: a header naming what it trusts (spec, "What is trusted":
  the statement builder and its totality test, that every `Int` is a good word). `prove_law` is
  `prove_law_within(MAX_LAW_WORK, ..)`, and returns only what escapes as is (`impl Escape for LawRefusal`, as
  `Verdict` has). `prove_law_within`, in the spec's order: `Laws::law_shape` (`Shape`); then in one `scoped` (the
  prover runs inside it and outside `within_work`, so its terms live until the checks): every `Prim` of both bodies
  must be total, `def_eq(&constant_n(row.dom.circuit, 64), &constant_n(dom_true, 64))` (`Partial(row.name)`), before
  the prover is called, so a pair with `div` never reaches it; the statement
  `Pi x1 .. xk : Bv_64. GoodBv x1 -> .. -> GoodBv xk -> Id(Bv_64, [lhs], [rhs])`, built as `law_proof` builds it
  (`crates/church-bv/src/rewrite/laws.rs#law_proof`: each premise `app(good_bv(64), var(k - 1))`), with a body
  `Var(i)` read as `var(k + i)`, a `Lit(v)` as `lit(64, v as u64 as u128)` and `Prim(op, a, b)` as
  `app2((op.row().meaning)(&mut Cx::default(), &Machine { n: 64, fw: 0, table }, 0), [a], [b])`; the prover
  (`NoProof`); then `within_work(budget, ..)`: each lemma into a fresh `Postulates` by `prove` in order (`Kernel` with
  the prefix `lemma i: `, and `"no proof"` for `None`), then `table.check(&proof, &statement)` (`Kernel(why)`), the
  work taken as the difference of `tatic_kernel::work()`; `OverWork` past the budget; only then `add_checked_law`.
  Docs: `docs/proven.md`'s "There is one prover: the gate" paragraph names the second thing the gate proves, a law (its
  statement built from the pair, its proof and lemma table checked under `MAX_LAW_WORK`), with the kernel still called
  from `crates/tatic/src/gate.rs` and `crates/tatic/src/gate/` only; `docs/TOUR.md`'s gate bullet gains law.rs
  (`prove_law`, `MAX_LAW_WORK`).
- [ ] **Step 4: Run** — Step 2's command (expect PASS), `bash scripts/check/tour_check.sh`, `bash scripts/check/all.sh`
  (expect `all: ok`).
- [ ] **Step 5: Commit** — `git status --short`; `git add` law.rs and law/tests.rs in `crates/tatic/src/gate/`,
  `crates/tatic/src/gate.rs`, `docs/proven.md`, `docs/TOUR.md`, `docs/runs.md`; message "The law gate refuses what its
  prover cannot back (v0.17 stage B)".

### Task 4: church-bv's prover, the accepted laws, and the cap

**Files:** Create class_laws.rs in `crates/church-bv/src/` (inline tests), and the run file v17_law_costs.txt in the
run's date folder under `docs/runs/`; Modify `crates/church-bv/src/lib.rs` (`pub mod class_laws;`),
`crates/church-bv/src/job.rs`, `crates/tatic/Cargo.toml`, `Cargo.lock`, `crates/tatic/src/testing/hd_corpus.rs`,
law/tests.rs in `crates/tatic/src/gate/`, law.rs there (the cap), `docs/TOUR.md`, `PARKED.md`.

- [ ] **Step 1: Write the failing tests** (each church-bv test inside `tatic_kernel::scoped` on a thread of
  `tatic_kernel::CHECK_STACK`).
  - In class_laws.rs: `a_table_pair_proves_and_its_lemmas_replay` (`prove_at_64("add(xor(x, y), shl1(and(x, y), 0))",
    "add(x, y)")` is `Some`; every lemma has `Some` proof; proving the lemmas in order into `Postulates::new()`
    succeeds and `table.infer(&proof)` is `Ok`), `a_false_pair_has_no_proof` (`prove_at_64("xor(xor(x, y), y)", "y")`
    is `None`: this pins the representative guard; the kernel's refusal of a false pair is Step 5's row),
    `the_representative_is_the_tables` (`representative("xor(xor(x, y), y)") == Some("x".into())`,
    `representative("x") == None`).
  - In hd_corpus.rs: `prefix_over_closes_over_k_binders`: `prefix_over("x", 2) == Ok("(lam (x y) x)")`,
    `prefix_over("shl1(x, 1)", 1) == Ok("(lam (x) (shl x 1))")`, `prefix_over("0", 1) == Ok("(lam (x) 0)")`.
  - In law/tests.rs, `#[ignore]` `law_costs_at_64`: for each row below, `prove_law_within(1 << 26, ..)` (a bound on an
    unprobed row's run time; `OverWork` there prints as the row's result) with the
    prover's own kernel work and wall time taken around its call, and the lemma list replayed alone a second time into
    a fresh `Postulates` (its work is the replay's share of the gate's); it prints one tab-separated line per row:
    `COST`, the prefix pair, `k`, lemma count, prover build work (a fresh job's), prover ms, lemma replay work, the
    gate's work (the `Ok`: replay and check together) or the refusal, gate ms. First it prints the class table's build
    time (`representative("x")` timed). The rows are one list in law/tests.rs, which Step 5's tests read too. A row
    gives a left side only: its church right side is `representative(church left)` at run time, its prefix right side
    `prefix_over(that, k)`, and the prover is `prove_at_64(church left, that)`. Rows (prefix left / church left):

    | row | prefix left side | church left side |
    |---|---|---|
    | adder identity | `(lam (x y) (add (xor x y) (shl (and x y) 1)))` | `add(xor(x, y), shl1(and(x, y), 0))` |
    | literals 1, -1 | `(lam (x) (add x 1))` | `add(x, xor(-1, shl1(-1, 0)))` |
    | literals 0, -1, 1 | `(lam (x) (add (xor x -1) 1))` | `add(xor(x, -1), xor(-1, shl1(-1, 0)))` |
    | and | `(lam (x y) (and x (xor y -1)))` | `and(x, xor(y, -1))` |
    | or, three variables | `(lam (x y z) (or (and x y) (and x z)))` | `or(and(x, y), and(x, z))` |
    | xor, drops a binder | `(lam (x y) (xor (xor x y) y))` | `xor(xor(x, y), y)` |
    | one variable | `(lam (x) (sub -1 x))` | `sub(-1, x)` |
    | lt_u | the first of `lt(x, x)`, `lt(x, 0)`, `and(lt(x, y), lt(y, x))` whose `representative` exists, by `prefix_over` with `lt` read as `lt_u` | that term |
    | shr_u of a result | `(lam (x y) (add (shr_u (xor x y) 1) 0))` | `add(shr1(xor(x, y), 0), 0)` |
    | shr_u of a bare variable | `(lam (x) (add (shr_u x 1) 0))` | `add(shr1(x, 0), 0)` |

    The first eight rows are the **must-accept set**; the last two are separate tests (Step 5), their cost lines costs
    only. Rows 1 to 7 are each the `n` = 64 line of `docs/runs/2026-12-26/v17_table_steps_by_width.tsv` whose `step`
    begins with that church left side (that line's right side is the answer to expect, not an input); rows 8 to 10
    have none (no line holds `lt` or a shift of a result).
- [ ] **Step 2: Run it** — `run probe v17-t4s2 'test -p church-bv -j 6 --lib -- class_laws'` and
  `run probe v17-t4s2b 'test -p tatic -j 6 --lib -- testing::hd_corpus gate::law'` (detached: the first build of the
  new dependency). Expected: the church-bv command matches 0 tests and exits 0 (`class_laws` is not declared in
  `lib.rs` until Step 3); the tatic command FAILs to compile (no `prefix_over`, no dev-dependency).
- [ ] **Step 3: Implement.**
  - `crates/church-bv/src/job.rs`: `Setup::empty()`; `Lemmas::keep_proofs` and `proofs` without `cfg(test)`, pushed
    in `prove` and `postulate` when `cfg!(test) || self.keep_proofs`. class_laws.rs: `representative` is
    `Classes::get().rep(&parse_term(term)).map(|r| r.show())`; `prove_at_64` builds `Job::new(Setup::empty())`, sets
    `keep_proofs`, takes `step`, requires its representative to be `parse_term(rhs)`, calls `law_proof(job, 64, k, ..)`
    and returns the proof with `(table.globals[i].get(), proofs[i].map(|p| p.get()))` for each entry in order. It names
    no operator constant (`scripts/check/op_site_check.sh`).
  - `crates/tatic/Cargo.toml`: the dev-dependency (one user, so no workspace line). `crates/tatic/src/testing/hd_corpus.rs`:
    the file's `Reader` gains a `lenient: bool` (a shift's second operand is then ignored); `prefix_over(term, k)`
    binds the first `k` of `x y z`, sets `lenient`, and refuses a variable beyond them; `to_prefix`'s one struct
    literal gains `lenient: false` and nothing else of it or its test changes; the module doc's "no crate edge" note goes.
- [ ] **Step 4: Run, measure, fix the cap** — the Step 2 commands (expect PASS), then
  `run bench v17-law-costs 'test -p tatic -j 6 --lib -- --ignored --nocapture gate::law::tests::law_costs_at_64'`
  (`-Detach`, a watcher; about a minute after the build). Expected (from the probes, which checked against a
  rows-spelled statement in a job shared by all 19): the adder identity accepted near 1,954,979 gate work (0.76 s)
  against 1,115 for `sub(add(x, y), y) -> x`, the table's 1 against the literal about 1.2k, the bare-variable shift
  refused (`Kernel`); prover builds were 47k to 272k work there, and a fresh job's is what this run measures. Write
  v17_law_costs.txt: a header line naming the run id and commit, the `COST` lines, then one line fixing the cap.
  **The rule:** `MAX_LAW_WORK` is the larger of `1 << 22` and the smallest power of two that is at least twice the
  largest gate work among the must-accept set. **STOP** and report to the owner if that exceeds `1 << 24`, if a
  must-accept left side has no representative (for lt_u: none of its three candidates has one) or the kernel refuses
  it, or if church-bv panics on any row (`catch_unwind` is barred). Set the constant and its doc (the rule, the run id,
  the largest row).
- [ ] **Step 5: Tests that rest on the run**, in law/tests.rs, written after Step 4 and run as in Step 2:
  - `the_stage_b_laws_are_accepted_under_the_cap`: each of the eight must-accept rows `prove_law` is `Ok(w)` with
    `w <= MAX_LAW_WORK`, and the `Laws` ends holding all eight (`iter().count() == 8`).
  - `a_shift_of_a_result_is_as_recorded`: the shr_u-of-a-result row under `prove_law`, so under the fixed cap. Its first
    version prints the outcome and asserts nothing: run it with `-- --nocapture`, append the outcome to the run file
    (accepted with its work, refused with the refusal, or no representative), then assert that outcome's variant only
    (`Ok(w)` with `w <= MAX_LAW_WORK`, the `LawRefusal` variant, or `representative` is `None`), never a work number.
  - `the_gate_refuses_what_the_church_prover_cannot_back`, each asserting the `Laws` stays empty: a false pair
    `(lam (x y) (xor (xor x y) y))` / `(lam (x y) y)` offered `prove_at_64("xor(xor(x, y), y)", "x")` is
    `Err(LawRefusal::Kernel(_))`; the bare-variable shift is `Err(LawRefusal::Kernel(_))`; the adder identity at
    `prove_law_within(1 << 16, ..)` is `Err(LawRefusal::OverWork)` (the over-cap test of Task 3's list); the adder identity
    with `prove_at_64`'s own tuple but its first lemma's proof set to `None` is `Err(LawRefusal::Kernel(why))`, `why`
    starting `lemma 0:` (a true pair, one lemma's proof removed; if that tuple has no lemma, the first row that has).
- [ ] **Step 6: Docs** (this commit makes them false). `docs/TOUR.md`: the church-bv list gains `class_laws` and the
  dev-dependency, and the opening paragraph says tatic's tests call church-bv. `PARKED.md`: a new entry "A shared laws
  crate, and the table step outside tests" (what: a laws crate holding the statement and a prover that returns errors
  where church-bv panics, and a production `Laws`; why parked: the step is not yet known to pay; trigger: the stage C
  measurement shows a gain worth shipping, else the step is deleted; evidence: the spec and run `v17-law-costs`;
  status: parked) in "Proof shapes and compiled evaluation"; "A prover that knows what `shr1` means" gains the
  trigger of the η bridge (tatic-wasm's `eta_lemma`, once per bit: a law that shifts a bare variable is refused by the
  law gate, run `v17-law-costs`); "Compile hot transformations, with learned compilations" loses "still has no
  church-bv dependency" and its trigger notes the class table as the first consumer of a width-64 rule (v0.17). Grep
  `PARKED.md`, `docs/TOUR.md`, `docs/proven.md`, `CLAUDE.md` for "no crate edge" and "no church-bv dependency"; fix
  every hit.
- [ ] **Step 7: Run** — `bash scripts/check/tour_check.sh`, `bash scripts/check/all.sh` (expect `all: ok`), then the
  suites (`run gate v17-B-suites ..`).
- [ ] **Step 8: Commit** — `git status --short`; `git add` class_laws.rs in `crates/church-bv/src/`,
  `crates/church-bv/src/lib.rs`, `crates/church-bv/src/job.rs`, `crates/tatic/Cargo.toml`, `Cargo.lock`,
  `crates/tatic/src/testing/hd_corpus.rs`, law.rs and law/tests.rs in `crates/tatic/src/gate/`, `docs/TOUR.md`,
  `PARKED.md`, `docs/runs.md` and the run file; message "church-bv's prover over term text; the laws the gate accepts,
  measured at width 64 (v0.17 stage B)", naming the cap and its basis.

**Stage B done when:** the spec's Stage B holds, the guard being Task 1's: accepted under the cap (Task 4 Step 5), the
shr_u row recorded under the fixed cap, the refusals of Tasks 3 and 4 (a false pair, a true pair with one lemma's proof removed, `div`, a
bare-variable shift, a lowered cap), `a_false_pair_has_no_proof`, `MAX_LAW_WORK` fixed from the run, the parked entry,
the suites and `all: ok`.

---

## Stage C

### Task 5: The specialiser takes a shrinking law, and the engine holds laws

**Files:** Modify `crates/tatic/src/jit/specialise.rs`, `crates/tatic/src/jit/compile.rs`, `crates/tatic/src/jit.rs`
(`mod table_step_tests;` under `cfg(test)`), every caller of `specialise` and the compile entries (the compiler lists
them, `crates/tatic/tests/compile_fuzz.rs` and `crates/tatic/src/verify/spec_check/tests.rs` among them); Test
`crates/tatic/src/jit/specialise/tests.rs`, table_step_tests.rs (new) in `crates/tatic/src/jit/`; Docs `docs/TOUR.md`,
`README.md`.

- [ ] **Step 1: Write the failing tests.** In `crates/tatic/src/jit/specialise/tests.rs`, `specialise_checked` takes
  `&Laws` and checks with it. `table_rows()` as `(laws, source, its specialised form, kinds)`, laws through `laws_of`:

  | laws | source | form | kinds |
  |---|---|---|---|
  | xor | `(lam (z) (xor (xor z 7) 7))` | `(lam (z) z)` | `T` |
  | `(lam (x) (add x (sub 0 -1)))` → `(lam (x) (sub x -1))` | `(lam (z) (add z (sub 0 -1)))` | `(lam (z) (add z 1))` | `F` (fold first) |
  | xor | `(lam (a b) (xor (xor (xor (xor a b) b) b) b))` | `(lam (a b) a)` | `TT` (innermost first) |
  | `(lam (x y) (and x (xor y -1)))` → `(lam (x y) (and x (xor x y)))` (5 nodes to 5) | `(lam (a b) (and a (xor b -1)))` | the source | `` (not smaller) |
  | xor | `(lam (a b) (xor (xor a (add b 1)) (add b 1)))` | the source | `` (a compound argument) |
  | xor | `(lam (a) ((lam (b) (xor (xor a b) b)) 5))` | `(lam (a) a)` | `TB` (under a lambda, before its βv) |
  | sub-add | `(lam (a b) (sub (add b a) a))` | `(lam (a b) b)` | `T` (crossed) |

  Tests: `table_steps_reach_their_hand_built_forms` (form and kinds), `a_table_stepped_term_evaluates_as_its_source_does`
  (`apply_term` at `[3, -2]` and `[3, -2, 7]` by arity); the existing trace tests run with `&Laws::default()` and
  cover the empty case. In table_step_tests.rs: `an_engine_under_a_law_installs_the_stepped_form`
  (`JitEngine::with_laws(xor)` on `(lam (a b) (xor (xor a b) b))`: `apply` at `(3, 5)` is `Ok(3)`,
  `is_kernel_verified(h, 2)`, and the entry under the law has fewer `Ins` by `visit_ins` than under the default) and
  `a_table_step_never_installs_an_ill_typed_term` (`(lam (f y) (add (f 1) (xor (xor f y) y)))` under xor, whose
  stepped form `(add (f 1) f)` uses `f` as a closure and a number; the source is ill typed with or without the law, so
  this pins only that the term is not installed with the law, as without it: `well_typed(&s, h, 2)` is `None`,
  `stats.compiled == 0`, `is_kernel_verified(h, 2)` is false, `apply` at `(3, 5)` equals `apply_term`; the decline may
  be `NotCompilable` or `IllTyped`, never an install).
- [ ] **Step 2: Run it** — `run probe v17-t5s2 'test -p tatic -j 6 --lib -- jit::specialise jit::table_step_tests'`.
  Expected: FAIL to compile (`specialise` takes two arguments, no `with_laws`).
- [ ] **Step 3: Implement**, per spec section 4, plus: `specialise(store, h, laws)` imports each law into its store at
  the start and keeps those whose rhs body has a smaller `compile::tree_size` than the lhs body (`struct Law { lhs,
  body, k, rhs }`, counted once); in the loop, after the fold block and before `find_spine`: `find_table(&s, cur,
  &shrinking)`, a post-order walk visiting each node once (under binders, both arms), the first node that
  `instance(s, law.body, law.k, node)` matches in law order; `instance` maps body `Var(i)` to slot `k - 1 - i`,
  demands the same leaf at every use, an equal literal and operator, and a `Var` or `Lit` at each slot; then the
  `MAX_STEPS` test, `table_contract` (rhs peeled with `instantiate`, outermost first), `replace`, the `MAX_NODES` test
  as for βv, `Step { kind: Kind::Table { lhs, args }, redex }`, `continue`. The compile entries take `laws` and pass it
  to `specialise` and `check`; `compile_expanded` passes `&Laws::default()` (its trace is η only). `JitEngine` gains
  `laws: Laws`, `with_laws`, `laws()`, and `try_install` passes `&self.laws`.
  **Stale wording:** `grep -n -i "distribut"` over `crates/tatic/src/jit/specialise.rs`,
  `crates/tatic/src/jit/compile.rs`, `crates/tatic/src/jit.rs`, `crates/tatic/src/verify/spec_check.rs`,
  `docs/TOUR.md` and `README.md`; fix every hit that lists the step kinds (`specialise.rs`'s header and `replay`'s doc,
  `Compiled::term`, `compile_specialised`'s claim, `jit.rs`'s header and `try_install`'s comment, which cites the new
  `docs/proven.md` section by its exact title, `docs/TOUR.md` flow step 5 and "Specialisation trace", `README.md`'s
  list). None of those comments names the adder.
- [ ] **Step 4: Run** — Step 2's command, `run probe v17-t5s4b 'test -p tatic -j 6 --no-run'` (the callers under
  `crates/tatic/tests/` build), `bash scripts/check/tour_check.sh`, `bash scripts/check/all.sh` (expect
  `all: ok`), then the suites (`run gate v17-t5-suites ..`). Expected: PASS; no existing trace or golden changes
  (every caller passes the empty `Laws`).
- [ ] **Step 5: Commit** — `git status --short`; `git add` the files named under Files that changed, the callers the
  compiler listed, table_step_tests.rs, `docs/TOUR.md`, `README.md`, `docs/runs.md`; message "The specialiser takes a
  law that shrinks the term, and the engine is built with its laws (v0.17 stage C)".

### Task 6: The proposer

**Files:** Create law_proposer.rs in `crates/tatic/src/testing/` (inline tests); Modify `crates/tatic/src/testing.rs`
(`pub(crate) mod law_proposer;`), `docs/TOUR.md` (the testing bullet).

- [ ] **Step 1: Write the failing tests** (on `on_big_thread`, over the 25 routines, each `(store, h, arity)` from
  `source` and `crate::jit::shape::peel`):
  - `a_lying_table_yields_no_law`: `propose(&routines, &|_| Some("0".into()))` returns an empty `Laws`, at least one
    `Offer`, and every `answer` an `Err`; the first routine under the returned `Laws` installs with the entry
    instruction count it has under `Laws::default()`.
  - `the_proposer_offers_only_smaller_true_pairs`: with `representative`, every accepted `Offer` has a smaller rhs
    body (`tree_size`), its church rhs equal to `representative` of its church lhs, and the `Laws` holds exactly the
    accepted count; print the count. If the two tests take over 30 s together, mark both `#[ignore]`; Step 4 then runs
    `run probe v17-t6s4 'test -p tatic -j 6 --lib -- --ignored testing::law_proposer'` (expect `ok` for both). The
    run time goes in the commit message.
- [ ] **Step 2: Run it** — `run probe v17-t6s2 'test -p tatic -j 6 --lib -- testing::law_proposer'`. Expected: FAIL
  to compile.
- [ ] **Step 3: Implement** `propose`, per spec section 5, plus: repeat over all routines until a pass offers no new
  pair: specialise `applied(store, h, arity)` under the laws so far; walk the result's distinct operator subterms
  post-order; take one whose operators are `add sub and or xor lt_u`, or `shl`/`shr_u` with the literal 1 second, and
  whose leaves are `Var`s and `Lit`s; spell it in church text, abstracting leaves other than 0, -1 and 1 into `x y z`
  by first occurrence (more than three, or none: skip), 1 as `xor(-1, shl1(-1, 0))`, `(shl a 1)` as `shl1(a, 0)`,
  `lt_u` as `lt`; ask `rep`; read the answer back with `prefix_over(answer, k)` and `source`; skip unless its body's
  `tree_size` is smaller than the subterm's. The lhs is built in the same store from the subterm itself, each
  abstracted leaf replaced by its binder's `Var` (slot `j` is `Var(k - 1 - j)`) under `k` lambdas, so its literals stay
  `Lit`s (the church spelling of 1 is never read back into it). Offer each pair once to `prove_law` with the prover
  `|_| prove_at_64(lhs, rhs)`; `Offer::lhs` and `rhs` are `crate::lang::syntax::print` of the two sides.
- [ ] **Step 4: Run** — Step 2's command, `bash scripts/check/tour_check.sh`, `bash scripts/check/all.sh` (expect
  `all: ok`). Expected: PASS.
- [ ] **Step 5: Commit** — `git status --short`; `git add` law_proposer.rs in `crates/tatic/src/testing/`,
  `crates/tatic/src/testing.rs`, `docs/TOUR.md`, `docs/runs.md`; message "A test-side proposer turns the class table
  into laws for the gate".

### Task 7: The two-arm measurement and its finding

**Files:** Test `crates/tatic/src/jit/hd_corpus_tests.rs`; Create v17_class_table_step.tsv in the run's date folder
under `docs/runs/`, and the findings section 49-the-class-table-step.md in the 15-the-jit-and-the-target-machine
folder of the findings doc; Modify `docs/tier-cycle/README.md`, `ROADMAP.md`, `PARKED.md`, `docs/learned-vs-fixed.md`;
front matter of the spec and this plan (`status: done`).

- [ ] **Step 1: Write the test** `#[ignore]` `the_hd_routines_with_and_without_the_table_step` (on `on_big_thread`):
  the proposer's `Laws`, then two arms, `off` (`Laws::default()`) and `on`, one engine each
  (`JitEngine::with_laws`); per routine: every tuple of `EDGES` through `apply` against `apply_term`,
  `is_kernel_verified(h, arity)`, the entry's `Ins` count (`visit_ins` on `compile_specialised(.., jit.laws())`'s
  `frag.entry().code`), and the `Kind::Table` steps of `specialise` on the applied routine. It prints
  `ROUTINE<TAB>arm<TAB>name<TAB>installed<TAB>entry ins<TAB>laws taken` (each `Table` step's lhs through
  `crate::lang::syntax::print`, `;`-joined) and, per offer,
  `LAW<TAB>lhs<TAB>rhs<TAB>church lhs<TAB>church rhs<TAB>gate work or refusal`, then the two arms' instruction totals;
  it asserts every routine installs on `Accepted` and agrees with `eval` in both arms.
- [ ] **Step 2: Run it** — `run bench v17-measure 'test -p tatic -j 6 --lib -- --ignored --nocapture
  jit::hd_corpus_tests::the_hd_routines_with_and_without_the_table_step'` (`-Detach`, a watcher; a few minutes; not
  `-Timed`: the counts are deterministic). Expected: PASS. A routine not installed in either arm: **STOP** with its row.
- [ ] **Step 3: Record.** Copy the `ROUTINE` and `LAW` rows, under a header line naming the run id and commit, to
  v17_class_table_step.tsv. Write the findings section "The class table step (<date>)": what was measured, the laws
  accepted and their gate work, the totals and every routine that changed, `MAX_LAW_WORK`'s basis (run
  `v17-law-costs`), the verdict (a gain or its absence, with the fold-first and literal-1 caveats of the spec's
  "Costs and risks"), and what it means for the parked entry. Index it in `docs/tier-cycle/README.md` after entry 48
  (`bash scripts/check/doc_index_check.sh`). `ROADMAP.md` v0.17: the evidence sub-bullet names the probes of
  2026-12-26 (the three files of the spec's header), and a new sub-bullet cites the finding (the tier-cycle cite form:
  the folder path, then the exact section title in quotes). `PARKED.md` "A shared laws crate, and the table step
  outside tests": evidence gains run `v17-measure` and the finding. `docs/learned-vs-fixed.md`: the class table row's
  evidence cell gains the JIT measurement. Set `status: done` in the spec and in this plan.
- [ ] **Step 4: Run** — `bash scripts/check/cite_check.sh`, `bash scripts/check/front_matter_check.sh`,
  `bash scripts/check/all.sh` (expect `all: ok`), then the suites (`run gate v17-C-suites ..`).
- [ ] **Step 5: Commit** — `git status --short`; `git add` `crates/tatic/src/jit/hd_corpus_tests.rs`, the run file, the
  findings section, `docs/tier-cycle/README.md`, `ROADMAP.md`, `PARKED.md`, `docs/learned-vs-fixed.md`,
  `docs/runs.md`, the spec and this plan; message "The class table step on the 25 routines: <the finding in one
  clause> (v0.17 stage C)". Delete `%LOCALAPPDATA%\cargo-targets\tatic-v17`; check `Get-Process python, cargo, rustc`
  for leftovers.

**Stage C done when:** the spec's Stage C holds: each of the 25 installs on `Accepted` with the step on (Task 7's
assertion); a lying table yields no law and a routine installs as without the step (Task 6; stage B's refusals cover a
prover that lies); both arms' counts are recorded (the run file, the finding indexed, the ROADMAP note); the suites and `all: ok`.

## Open points for the owner

- `prove_at_64` refuses any pair whose rhs is not the table's representative, though the spec says "a proof of a pair,
  or none"; the proposer offers only representatives, so the gate's refusal tests exercise a prover that lies.
- The adder refuses a law of no variables (`k = 0`): a plan call beyond the spec's three shape rules, since a closed
  operator term is fold's work.
