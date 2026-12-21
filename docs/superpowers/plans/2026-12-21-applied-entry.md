---
status: draft
---

# The applied entry: implementation plan

**Goal:** The engine compiles a term for calls of `n` arguments from the call itself, `applied(h, n)`, wherever `h`
writes another count, so an entry that answers a function installs with no new step kind.

**Architecture:** A trusted constructor `spec_check::applied` builds `\w1 .. wn. h w1 .. wn`; the one pipeline driver
(`compile_specialised_why`) takes the count and starts from `h` or from that term; the engine caches every outcome at
`(h, n)`. z1's second attempt and e3's skip are deleted once a rerun shows no verdict class moves.

**Spec:** `docs/superpowers/specs/2026-12-21-applied-entry-design.md` (binding; this plan adds no design). Measurement
is at the level of the family's `outcome` (compile, typing, gate), as the spec says: the engine cannot run the family,
whose terms may loop on `verify`'s samples.

## Global Constraints

- Precondition: the spec, the i3 records (`docs/runs/2026-12-21/`, their `docs/runs.md` rows, the i3 bullet of
  `47-the-fold-step.md`, the `PARKED.md` edit) and this plan are committed before Task 1 starts.
- Cargo: `CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-grouping"`, `-j 6`, no other cargo on that dir at once.
- Runs over a minute go through `~/.claude/runs/run.ps1` per RUNS.md (`-Detach`, plus a watcher on `run.json`): the
  pinned family takes five to eight minutes, the whole suite about nine with a cold build.
- `bash scripts/check/all.sh` prints `all: ok` before each commit; explicit pathspecs, attribution per the harness's
  reminder; never push, tag or merge.
- Size facts that place files: `jit/tests.rs` has 953 lines and `jit/compile/tests.rs` 920 (limit 1000);
  `47-the-fold-step.md` has 1975 (limit 2000). `crates/` `.rs`, `PARKED.md` and `docs/proven.md` are CRLF,
  `docs/TOUR.md` and `README.md` LF: edits keep each file's endings.

## Review Focus

Input classes no other step exercises; each is pinned by the named test.

1. A call of zero arguments to a term of positive count: `applied(h, 0)` is `h`; the decline is cached at `(h, 0)`
   only (Task 1 `applied_at_zero_is_the_term_and_an_open_term_has_none`; Task 3
   `a_call_at_another_count_is_declined_at_that_count_only`).
2. An open term at a count it does not write: `applied` is `None`, the driver compiles `h`, declines, no `BadTrace`
   (Task 1, same test; Task 2 `an_open_term_is_compiled_as_itself_at_any_count`).
3. A root `Rec` at its own count, which is its inner term's `Abs` count, not `peel_abs` of the `Rec` (0): the source is
   `h` (Task 2 `the_source_is_h_at_its_own_count_and_the_call_otherwise`, row 2).
4. A call with fewer arguments than `h` writes: the compile succeeds at `h`'s count, never `n`; the engine caches
   `NotCompilable` at `(h, n)` and never calls the Wasm function with the wrong signature (Task 2 row 5; Task 3
   `a_call_with_fewer_arguments_than_h_writes_is_cached_at_its_count`, a positive count below `h`'s).
5. An applied source the specialiser leaves as it stands (head a `Rec`, no step): the unreduced fallback still returns
   `specialised: Some` with the applied term, so the gate never proves `h` there (Task 2
   `an_applied_source_with_no_step_returns_itself_as_the_term_compiled`).

## End-state fit

| Change | Target location | Replaces | Deletes |
|---|---|---|---|
| `applied`, its header paragraph | `verify/spec_check.rs`; tests in `verify/spec_check/tests.rs` | nothing | nothing |
| the count, `own_count`, the choice of source, the claim's doc | `jit/compile.rs`; tests in `jit/compile/tests.rs` | starting from `h` always | nothing |
| βv typing lemma | `docs/proven.md`; test in `jit/specialise/tests.rs` | nothing | nothing |
| the family's outcome at its least typed count; the b2 table | `gate/tests/typed_family.rs`, its golden, `docs/runs/2026-12-21/b2_applied.tsv` | the own-count outcome | the "not typed at its count" branch |
| cache key `(h, n)`, `try_install -> Result<(), CacheEntry>`, `is_kernel_verified(h, n)` | `jit.rs`; tests in `jit/tests.rs` | the mismatch branch and its test | `CacheEntry::Compiled::arity`, `apply`'s arity guard, `call_compiled`'s `debug_assert`, the `Option` in the error |
| z1's second attempt, e3's skip | `compile.rs#compile_expanded` | nothing | its second half and doc; its test is rewritten |
| flow steps 2, 3, 4, 5, 7, glossary "Installation gate"; the compile step and cache key lines | `docs/TOUR.md`; `README.md` | the count-mismatch, source and second-attempt sentences | nothing |
| both parked entries | `PARKED.md` | one `decided against` line for eta at the entry | both |
| the findings | new `docs/tier-cycle/15-the-jit-and-the-target-machine/48-the-applied-entry.md`, indexed in `docs/tier-cycle/README.md` | nothing | nothing |

Tests go into the existing test files; each stays under 1000 lines after its task's own deletions (`jit/tests.rs`: 953
less a 33-line test plus about 45; `jit/compile/tests.rs`: 920 plus about 45), so no new test file; `wc -l` confirms,
and a `*_tests.rs` sibling is the fallback only if `size_check` fails.

Order: the constructor before its one caller; the compiler and the golden before the engine, which consumes the count;
the deletion after the golden and the b2 table, so its rerun checks that nothing moves; the closing docs last.

### Task 1: `spec_check::applied`, the trusted constructor

**Files:** Modify `crates/tatic/src/verify/spec_check.rs`, `verify/spec_check/tests.rs`, the spec's and this plan's
front matter (`status: active`). **Produces** `pub fn applied(store: &TermStore, h: Hash, n: usize) -> Option<(TermStore, Hash)>`.

- [ ] Tests, appended to `spec_check/tests.rs`:

```rust
/// `applied(h, n)` is `\w1 .. wn. h w1 .. wn` in a store of its own and answers what `h` answers at `n` arguments,
/// a failure included: a lambda called short, an entry answering a function, a root `Rec`, a division.
#[test]
fn applied_is_the_call_closed_over_its_arguments() {
    use crate::lang::eval::apply_term;
    use crate::support::samples::source;
    let rec = "((rec f (a b) (if (le a 0) b (f (sub a 1) (add b a)))) x)";
    for (src, n) in [
        ("(lam (a b) (sub a b))".to_string(), 2),
        ("(lam (a b) (sub a b))".to_string(), 1),
        (format!("(lam (x) {rec})"), 2),
        ("(rec f (a) (if (le a 0) 0 (f (sub a 1))))".to_string(), 1),
        ("(lam (x) (div 1 x))".to_string(), 1),
    ] {
        let mut s = TermStore::new();
        let h = source(&mut s, &src);
        let (st, a) = applied(&s, h, n).expect("a closed term");
        let w: Vec<String> = (1..=n).map(|i| format!("w{i}")).collect();
        let want = source(&mut TermStore::new(), &format!("(lam ({}) ({src} {}))", w.join(" "), w.join(" ")));
        assert_eq!(a, want, "{src} at {n}");
        for args in [[0, 0], [3, -1], [-2, 5]] {
            assert_eq!(apply_term(&st, a, &args[..n]), apply_term(&s, h, &args[..n]), "{src} at {args:?}");
        }
    }
}

/// At zero arguments the call is the term; an open term has no applied form (the new binders would capture it).
#[test]
fn applied_at_zero_is_the_term_and_an_open_term_has_none() {
    let mut s = TermStore::new();
    let h = crate::support::samples::source(&mut s, "(lam (x) (add x 1))");
    assert_eq!(applied(&s, h, 0).map(|(_, a)| a), Some(h));
    let v1 = s.var(1);
    let open = s.abs(v1);
    for n in 0..3 {
        assert!(applied(&s, open, n).is_none(), "n = {n}");
    }
}
```

- [ ] Implement after `check` (trusted code, in full):

```rust
/// `\w1 .. wn. h w1 .. wn` in a store of its own, the source the pipeline compiles for calls of `h` at `n` arguments
/// (the header's argument). `None` when `h` is open: the new binders would capture its free variables, which `check`
/// cannot see. A closed `h` goes under the binders unshifted.
pub fn applied(store: &TermStore, h: Hash, n: usize) -> Option<(TermStore, Hash)> {
    if has_free_var(store, h, 0, &mut HashMap::new()) {
        return None;
    }
    let mut s = TermStore::new();
    let mut t = copy(store, &mut s, h, &mut HashMap::new());
    // The outermost application takes the first argument, `Var(n - 1)`.
    for i in (0..n).rev() {
        let w = s.var(u32::try_from(i).ok()?);
        t = s.app(t, w);
    }
    for _ in 0..n {
        t = s.abs(t);
    }
    Some((s, t))
}
```

- [ ] Header paragraph, after the η paragraph (before "The source must be closed"): an install at `n` arguments
  claims that for every `a1 .. an` the code answers what `eval::apply_term(h, [a1 .. an])` answers. For a closed `h`,
  `apply_term(applied(h, n), a)` and `apply_term(h, a)` are the same `Result` for every `a` of length `n`: the first
  binds the `wi`, then evaluates `h` and applies it to each in order, which is what `apply_term` does with `h`. The
  two are not equal in every context (`applied(h, 1)` is a closure where `h` may fail or loop): `applied` is a proof
  device, never evaluated, and its claim holds at `n` arguments only.
- [ ] Run `cargo test -p tatic -j 6 --lib spec_check` (`run.ps1`). Expected: `0 failed`, the two new tests and the
  independence test (`spec_check.rs` imports only `lang::term`) among them.
- [ ] `all.sh`; commit the four files: `spec_check: applied, the call closed over its arguments`.

### Task 2: The compiler takes the count; the family at its least typed count

**Files:** Modify `jit/compile.rs` (`own_count`, both drivers, the docs of `Compiled::specialised` and
`compile_specialised`), `jit.rs` (`try_install`'s one call: `compile_specialised(terms, h, compile::own_count(terms, h))`, today's
behaviour, since the cache is keyed by `h` until Task 3),
`jit/compile/tests.rs` and `jit/specialise/tests.rs` (append), `gate/tests/typed_family.rs`,
`tests/golden/typed_family.txt`, `docs/proven.md`, `docs/TOUR.md` step 5, `README.md` (the compile-step paragraph),
`docs/tier-cycle/README.md` (after 47: `- [15-the-jit-and-the-target-machine/48-the-applied-entry.md](15-the-jit-and-the-target-machine/48-the-applied-entry.md): The applied entry (2026-12-21)`).
Create `docs/runs/2026-12-21/b2_applied.tsv` and `docs/tier-cycle/15-the-jit-and-the-target-machine/48-the-applied-entry.md`
(heading `### The applied entry (2026-12-21)`). Migrate every caller of `compile_specialised(_why)`:
`gate/tests/{baseline,gate,gate_mutants,held_out,replay,typed_family}.rs`, `jit/compile/tests.rs`, `jit/tests.rs`,
`jit/specialise/tests.rs`, `verify/decompile/tests.rs`, `tests/compile_fuzz.rs`, `tests/golden_wat.rs`.

**Produces** `pub fn own_count(store: &TermStore, h: Hash) -> usize`,
`pub fn compile_specialised(store, h, n: usize) -> Option<Compiled>`,
`pub fn compile_specialised_why(store, h, n: usize) -> Result<Compiled, Decline>`; `compile_candidate` is unchanged.

- [ ] `own_count` is the plan's choice: the driver needs the count `h` writes, and the corpus loops of the integration
  tests have no per-term count and cannot reach `shape::peel` (`pub(crate)`). It is `peel(store, h).map_or(0, |p| p.0)`
  (a root `Rec` with no inner `Abs` is 0); add `peel` to `compile.rs`'s `shape::{.., peel_at}` import. The driver
  (trusted, as it is to call `check`):

```rust
pub fn compile_specialised_why(store: &TermStore, h: Hash, n: usize) -> Result<Compiled, Decline> {
    if own_count(store, h) != n {
        if let Some((s, a)) = crate::verify::spec_check::applied(store, h, n) {
            let c = compile_candidate(&s, a, crate::jit::specialise::specialise(&s, a))?;
            return Ok(Compiled { specialised: Some(c.specialised.unwrap_or((s, a))), frag: c.frag });
        }
    }
    compile_candidate(store, h, crate::jit::specialise::specialise(store, h))
}
```

  `compile_specialised` is `compile_specialised_why(..).ok()`. `Compiled::specialised`'s doc: `Some((store, t))` when
  the fragment was compiled from a term other than `h` (`applied(h, n)` or a checked rewrite of it or of `h`), `None`
  only when from `h`. The claim in `compile_specialised`'s doc gains its first link: the source is `h` or `applied(h,
  n)`, which answers what `h` answers at `n` arguments (`spec_check.rs`'s header; not kernel-checked).
- [ ] Migrate callers: a call that names one term passes a literal count (the arity the test asserts, or its `apply`'s
  argument count); only loops over a corpus (the census replay, the fuzzers, a golden loop, the helpers
  `jit/tests.rs#compiled_nested`, `#compiled_from_the_expansion` and `jit/compile/tests.rs#compile_pipeline`) pass
  `own_count(s, h)`. `an_entry_that_returns_a_rec_called_short_on_values_takes_the_binders_left` passes 1 (Task 4
  rewrites it).
- [ ] Tests, appended to `jit/compile/tests.rs` (grep first that the names are free):

```rust
const SHORT_X: &str = "(lam (x) ((rec f (a b) (if (le a 0) b (f (sub a 1) (add b a)))) x))";
const SHORT_CALL: &str = "(lam (x) ((rec f (a b) (if (le a 0) b (f (sub a 1) (add b a)))) (add x 1)))";
/// A root `Rec` of one binder answering one of two lambdas: called at two, its applied term has no redex.
const NO_STEP: &str = "(rec f (a) (if (le a 0) (lam (b) (add b 1)) (lam (b) (add b 2))))";

/// The source is `h` where `h` writes the call's count (a root `Rec`'s own count is its inner term's), else the call.
#[test]
fn the_source_is_h_at_its_own_count_and_the_call_otherwise() {
    // (source, count, own count, compiled arity)
    let rows = [
        ("(lam (x) (add x 1))", 1, 1, 1),
        ("(rec f (a) (if (le a 0) 0 (f (sub a 1))))", 1, 1, 1),
        (SHORT_X, 2, 1, 2),
        (SHORT_CALL, 2, 1, 2),
        ("(lam (x y) (add x y))", 1, 2, 2),
    ];
    for (src, n, own, arity) in rows {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        assert_eq!(own_count(&s, h), own, "{src}");
        let c = compile_specialised_why(&s, h, n).unwrap_or_else(|d| panic!("{src} at {n}: {d:?}"));
        assert_eq!(c.frag.arity, arity, "{src} at {n}");
        if own == n {
            assert!(c.specialised.is_none(), "{src}");
            assert_eq!(c.frag.wat(), try_compile(&s, h).expect("compiles as written").wat(), "{src}");
        } else {
            // `t == h` is expected when `h` writes more binders than the call passes (`\w. (\x y. M) w` contracts
            // back to `h`), and only then.
            let (_, t) = c.specialised.as_ref().expect("compiled from the applied term");
            assert_eq!(*t == h, own > n, "{src}");
        }
    }
}

/// An applied source the specialiser leaves as it stands still returns the term compiled. That `NO_STEP` compiles
/// at arity 2 is an inference (`shape.rs#classify` makes a `Rec` head with enough arguments a `CombinatorCall`), not
/// measured: run this row first. If it declines, assert the decline here and pin the fallback on the first other row
/// above whose applied term has an empty trace.
#[test]
fn an_applied_source_with_no_step_returns_itself_as_the_term_compiled() {
    let mut s = TermStore::new();
    let h = source(&mut s, NO_STEP);
    let (st, a) = crate::verify::spec_check::applied(&s, h, 2).expect("closed");
    assert!(crate::jit::specialise::specialise(&st, a).trace.is_empty());
    let c = compile_specialised_why(&s, h, 2).expect("compiles");
    assert_eq!(c.specialised.map(|(_, t)| t), Some(a));
}

/// An open term has no applied form: compiled as written at any count and declined, with no `BadTrace`.
#[test]
fn an_open_term_is_compiled_as_itself_at_any_count() {
    let mut s = TermStore::new();
    let v1 = s.var(1);
    let open = s.abs(v1);
    for n in 0..3 {
        assert!(compile_specialised_why(&s, open, n).is_err(), "n = {n}");
    }
}
```

  and in `jit/specialise/tests.rs`:

```rust
/// βv keeps the applied term of an entry typed whenever the entry is (`docs/proven.md`, "The applied term is typed at
/// its count whenever its entry is"): typed at its count before and after `specialise`.
#[test]
fn the_applied_term_of_an_entry_is_typed_whenever_the_entry_is() {
    use crate::verify::typing::well_typed;
    let rec = "(rec f (a b) (if (le a 0) b (f (sub a 1) (add b a))))";
    for src in [format!("(lam (x) ({rec} x))"), format!("(lam (x) ({rec} (add x 1)))")] {
        let mut s = TermStore::new();
        let h = crate::support::samples::source(&mut s, &src);
        let (st, a) = crate::verify::spec_check::applied(&s, h, 2).unwrap();
        let sp = specialise(&st, a);
        assert!(well_typed(&s, h, 2).is_some() && well_typed(&st, a, 2).is_some(), "{src}");
        assert!(!sp.trace.is_empty() && well_typed(&sp.store, sp.term, 2).is_some(), "{src}");
    }
}
```

- [ ] `typed_family.rs#outcome(src)`: `n` is the least of `0..=6` with `well_typed(&s, h, n)` `Some` (none: the answer is
  `untyped`; the family test asserts it never occurs, beside its `declined Bug` assert: the family is typed by
  construction, d2). Then `compile_specialised_why(&s, h, n)`: `Err` is `declined {why:?}`; a fragment of arity other
  than `n` is `compiled at another count`; else the gate's verdict as today. The "not typed at its count" branch goes;
  the doc says the answer is what the engine would install for a call of that count, before instantiation and samples.
  The b2 probe is a temporary edit, never committed (as `docs/runs/2026-12-21/scripts/i3_ed.py` is; its script is
  recorded beside it as `b2a_ed.py`, with a header, and reverted with git after each use): an ignored test
  `the_b2_templates_are_answered` that prints `B2<TAB>name<TAB>outcome(source)` for each of the 86 rows of
  `docs/runs/2026-12-21/b2_templates.tsv` (the 30 templates z1 took and the 56 it left as they were; name in column
  1, source in the last).
- [ ] In one `run.sh` (`run.ps1 -Kind gate`, the probe applied for it): `UPDATE_GOLDEN=1 cargo test -p tatic -j 6 --lib -- --ignored
  the_typed_family_is_answered_as_pinned`; `cargo test -p tatic -j 6 --lib -- --ignored --nocapture
  the_b2_templates_are_answered`; `cargo test -p tatic -j 6`. Expected: the suite `0 failed`, no other golden moved (a
  test whose term is called at a count it does not write may now install where it was interpreted: that is the
  design's effect, so update its assertion and name it in the commit message; fewer installs, or another golden moved:
  stop and report); and `git diff crates/tatic/tests/golden/typed_family.txt` is exactly (i3's tally under the same
  source; the old golden has 1390 `Accepted`):

```
1918 distinct of 2000 draws
1737	Accepted
3	NotCovered: over the work budget of N
25	declined Outside(CmpValue)
138	declined Outside(OwnName)
15	declined Outside(ShortRec)
```

  Any other line, a `compiled at another count` included, is a finding: `git checkout -- crates/tatic/tests/golden/typed_family.txt`,
  stop and report. Save the b2 rows as `docs/runs/2026-12-21/b2_applied.tsv` (`grep -a '^B2' <raw>/out.log | cut -f2-`).
- [ ] `docs/proven.md`: section `### The applied term is typed at its count whenever its entry is` before "An expanded
  term ...": `applied(h, n)` has type `Int^n -> Int` whenever `h` has; βv keeps it because a copied value keeps the
  constraints the source's value met, a dropped value drops its constraints (a subset), and a condition made constant
  types the taken arm only (a subset, as for the fold step); the converse is not needed (the gate types `h` at `n`).
  Cite the specialise test. In "What's actually proven", the `h ≡ h'` line gains "or `applied(h, n)` at `n` arguments
  (`spec_check.rs`'s header)".
- [ ] `docs/TOUR.md` step 5: `compile_specialised` takes the call's count and starts from `h` when `h` writes that many
  binders (or is open), else from `crates/tatic/src/verify/spec_check.rs#applied`, the call closed over its arguments;
  the rest as it stands. `README.md`'s compile-step paragraph: the same in one clause.
- [ ] The findings section with its index line: the golden's move (1390 to 1737 and the tally above), the b2 table by
  outcome, run ids, Task 4's stop rule.
- [ ] `all.sh`; commit all files above and `docs/runs.md`:
  `compile: the pipeline takes the call's count and starts from the applied term where h writes another`.

### Task 3: The engine keys its cache by term and count

**Files:** Modify `jit.rs` (module doc steps 1 and 3, `CacheEntry`, `Stats::specialised`'s doc, `JitEngine::cache`,
`apply`, `compile_verify_and_apply`, `try_install`, `prove_install`'s doc, `is_kernel_verified`, `call_compiled`),
`jit/tests.rs` (delete `a_mismatched_arg_count_does_not_poison_the_cache_and_is_served_by_the_interpreter`; add the
tests below), `docs/TOUR.md` (step 2's "the JIT cache key", steps 3, 4, 7, glossary "Installation gate"), `README.md`
(the "one cache key" line), `docs/proven.md` (the `is_kernel_verified` lines). Migrate every caller of
`is_kernel_verified` (`bin/demo.rs`, `bin/repl.rs`, `jit/tests.rs`, `jit/compile/tests.rs`, `jit/specialise/tests.rs`,
`lang/syntax/tests.rs`, `tests/compile_fuzz.rs`): each passes the argument count of the `apply` call before it (the
repl and its tests pass 0).

**Produces** `cache: HashMap<(Hash, usize), CacheEntry>`,
`fn try_install(&mut self, terms: &TermStore, h: Hash, n: usize) -> Result<(), CacheEntry>`,
`pub fn is_kernel_verified(&self, h: Hash, n: usize) -> bool`; `CacheEntry::Compiled` without `arity`.

- [ ] Tests, appended to `jit/tests.rs` (`use super::*` reaches the private cache; `source` and `factorial` are imported):

```rust
/// A call at a count `h` is not installed at is cached as a decline at that count only.
#[test]
fn a_call_at_another_count_is_declined_at_that_count_only() {
    let mut s = TermStore::new();
    let fact = factorial(&mut s);
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, fact, &[]), eval::apply_term(&s, fact, &[]));
    assert!(matches!(jit.cache.get(&(fact, 0)), Some(CacheEntry::NotCompilable)));
    assert_eq!(jit.apply(&s, fact, &[5]), Ok(120));
    assert!(jit.is_kernel_verified(fact, 1) && !jit.is_kernel_verified(fact, 0));
    assert_eq!(jit.apply(&s, fact, &[]), eval::apply_term(&s, fact, &[]));
    assert_eq!(jit.stats.compiled, 1);
}

/// Fewer arguments than `h` writes: it compiles at `h`'s count, never `n`, so `(h, n)` is `NotCompilable` and the
/// Wasm function is never called with the wrong signature.
#[test]
fn a_call_with_fewer_arguments_than_h_writes_is_cached_at_its_count() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (x y) (add x y))");
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, h, &[3]), eval::apply_term(&s, h, &[3]));
    assert!(matches!(jit.cache.get(&(h, 1)), Some(CacheEntry::NotCompilable)));
    assert_eq!(jit.apply(&s, h, &[3, 4]), Ok(7));
    assert!(jit.is_kernel_verified(h, 2) && !jit.is_kernel_verified(h, 1));
}

/// An entry that answers a function installs at its call's count, from the applied term, and agrees with `eval`.
#[test]
fn an_entry_that_answers_a_function_installs_at_its_calls_count() {
    let mut s = TermStore::new();
    let h = source(&mut s, "(lam (x) ((rec f (a b) (if (le a 0) b (f (sub a 1) (add b a)))) (add x 1)))");
    let mut jit = JitEngine::new();
    for args in [[3, 4], [0, 5], [-2, 1]] {
        assert_eq!(jit.apply(&s, h, &args), eval::apply_term(&s, h, &args), "{args:?}");
    }
    assert!(jit.is_kernel_verified(h, 2));
    assert_eq!((jit.stats.compiled, jit.stats.specialised), (1, 1));
    assert!(!jit.is_kernel_verified(h, 1));
}
```

- [ ] Implement. `apply` looks up `(h, args.len())`: `Compiled` calls, a decline interprets, a miss goes to
  `compile_verify_and_apply`, which caches the `Err` entry at that key after counting it in `stats` as today.
  `try_install(terms, h, n)`: `compile_specialised(terms, h, n)`, the call's count now (`None` is `NotCompilable`); `frag.arity != n` is
  `NotCompilable`; then `well_typed(terms, h, n)`, instantiate, `verify(.., n)`, `prove_install` on
  `specialised.map_or((terms, h), ..)`, insert `Compiled` at `(h, n)`. `call_compiled` looks up `(h, args.len())`; its
  `debug_assert` goes. Update every comment that names the arity or the old source (`try_install`'s typing paragraph:
  the check is on `h` at the call's count, the compiled term being `h` or `applied(h, n)`, the same type at `n` by
  `docs/proven.md`).
- [ ] Docs: TOUR step 2 reads "the term's identity, and with the call's count the JIT cache key"; steps 3, 4, 7 and the
  glossary line describe the `(h, n)` key, a decline cached at its count, and the arity and type check at that count;
  `README.md` says identical terms share one cache entry per call count; `docs/proven.md` names `is_kernel_verified(h, n)`.
- [ ] Run the whole suite (`run.ps1 -Kind gate -Name applied-t3-suite`). Expected: `0 failed` on every line.
- [ ] `all.sh`; commit: `jit: the cache is keyed by term and count, and every outcome of try_install is cached`.

### Task 4: Delete z1's second attempt and e3's skip

**Files:** Modify `jit/compile.rs` (`compile_expanded`, its doc, the docs of `compile_candidate` and
`compile_specialised` where they name a third trace), `jit.rs` (the typing comment's clause on an expansion specialised
after), `jit/compile/tests.rs` (rewrite `an_entry_that_returns_a_rec_called_short_on_values_takes_the_binders_left`;
the comment in `an_expanded_term_still_over_the_tree_size_is_declined` loses "and the second attempt declines too"),
`docs/TOUR.md` step 5 ("and compiled once more; an expansion that does not compile, ... and compiled:" becomes "and
compiled once more:"), `48-the-applied-entry.md`. `compile_expanded`'s signature is unchanged.

- [ ] Rewrite the test first, as `an_entry_that_returns_a_rec_called_short_compiles_at_its_calls_count`:

```rust
/// An entry whose result is a `Rec` called short declines at the count it writes and compiles at the count it is
/// called with, from the applied term, whatever the argument: a value or a call.
#[test]
fn an_entry_that_returns_a_rec_called_short_compiles_at_its_calls_count() {
    let rec = "(rec f (a b) (if (le a 0) b (f (sub a 1) (add b a))))";
    for arg in ["x", "3", "(add x 1)"] {
        let mut s = TermStore::new();
        let h = source(&mut s, &format!("(lam (x) ({rec} {arg}))"));
        assert!(matches!(compile_specialised_why(&s, h, 1), Err(Decline::Outside(Why::ShortRec))), "{arg}");
        let c = compile_specialised_why(&s, h, 2).unwrap_or_else(|d| panic!("{arg}: {d:?}"));
        assert_eq!(c.frag.arity, 2, "{arg}");
        assert!(c.specialised.is_some(), "{arg}");
    }
}
```

- [ ] Run `cargo test -p tatic -j 6 --lib called_short_compiles_at_its_calls_count` (`run.ps1`). Expected: fails on the `x` and `3` rows at count 1
  (the second attempt compiles them at arity 2).
- [ ] Delete from `compile_expanded` everything after the first `try_compile_why`: it returns
  `Some(try_compile_why(&c.store, c.term).map(|frag| Compiled { frag, specialised: Some((c.store, c.term)) }))`; its doc
  drops "That contraction is tried second ...". `compile_specialised`'s claim is at most two checked traces
  (`s -> sp.term`, then `e -> sp.term` or `e -> s`).
- [ ] In one `run.sh` (`run.ps1 -Kind gate`): the whole suite; the pinned family with no `UPDATE_GOLDEN`; the b2 probe as
  in Task 2. Expected: `0 failed`, the family passes with Task 2's golden, and the b2 rows equal
  `docs/runs/2026-12-21/b2_applied.tsv` row by row in verdict class (the outcome's first word: `Accepted`,
  `NotCovered`, `declined`, `untyped`; a differing decline cause does not count). Stop rule: a moved golden, a failing
  pinned test or any row whose class differs is a verdict the second attempt alone took; `git checkout -- crates/tatic/src/jit/compile.rs
  crates/tatic/src/jit/compile/tests.rs crates/tatic/src/jit.rs docs/TOUR.md`, report the rows and stop (the spec is
  amended by the user).
- [ ] Bullet in `48-the-applied-entry.md`: run id; the family and the 86 b2 rows unchanged by class; b3 and g4 sized the
  cost removed (15% of the pipeline's instructions over the family, 330 attempts).
- [ ] `all.sh`; commit: `compile: delete z1's second attempt and e3's skip, which the applied source makes idle`.

### Task 5: Close the docs

**Files:** Modify `PARKED.md`, `48-the-applied-entry.md`, the spec's and this plan's front matter (`status: done`).

- [ ] `PARKED.md`: replace both entries, "An entry that answers a function is compiled at its own count" and "A term
  that answers a function is not compiled at the count it is called with" (f3), by one line: `- **Eta at the entry as a
  checked step** — what: a spec_check step that eta-expands an entry answering a function, valid only at the root.
  Why: decided against 2026-12-21: the install's claim is about the call, and `spec_check::applied` makes the call the
  source with no positional side condition (`docs/superpowers/specs/2026-12-21-applied-entry-design.md`). Evidence:
  `docs/tier-cycle/`, "The applied entry (2026-12-21)". Status: decided against.` Grep `PARKED.md`, `ROADMAP.md`,
  `README.md`, `docs/TOUR.md`, `docs/proven.md` and the specs for both old titles, "second attempt" and "cache key";
  the dated bullets of `47-the-fold-step.md` stay as history.
- [ ] Close `48-the-applied-entry.md` with what is left: the golden's last four lines (the first at the self-reference
  design, `docs/superpowers/specs/2026-12-19-self-ref-design.md`, unbuilt), and that "One source" (spec, "Approaches")
  can follow by deleting the binder test.
- [ ] `all.sh`; commit: `Applied entry: close the parked entries, the findings and the spec`.

## Open questions for the user

None.
