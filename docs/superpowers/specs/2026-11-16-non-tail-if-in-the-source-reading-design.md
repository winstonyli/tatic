---
status: active
---

# A non-tail `If` in the source reading

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. At v0.12.0, 34 of 40 census rows are `Accepted`, 6
`NotCovered` and none `Rejected` (`proof/tests/baseline.rs#VERDICTS`). One of the six,
`calls_a_capturing_closure_picked_by_if` (row A), is blocked only because `proof/gate.rs#parse` reads an `If` in tail
position alone (`docs/tier-cycle/`, "What blocks the last NotCovered rows"; `PARKED.md`, "A non-tail `If` in the source
reading (decision g1, 2026-11-15)"). This spec lets `parse` read an `If` in any position. Row A moves to `Accepted`, so
`VERDICTS` reads 35 / 5 / 0.

Correctness needs no join continuation (only linear cost would): the CPS step copies the continuation into both arms,
and the machine copies the rest of its code into both arms the same way (`machine/prog.rs`, `Ins::If` in `seq_step`),
so the walk pairs them arm by arm.

## What is already there (surveyed 2026-11-16, at `01874f1`)

- `tatic-wasm/src/machine/source.rs#cps`, the machine, the lowering and the walk all take an `If` in any position.
  Only `parse` refuses one: its arm `Shape::If(c, t, e) if tail` falls through to `None` when `tail` is false, and
  every operand, argument and condition is read with `tail = false`.
- Of the 40 census rows, only row A and `inconsistent_arity_runtime_chosen_instance` (row B) have a non-tail `If`, in
  both the argument of a combinator call at the entry (runs `2026-11-16-s1-rows-probe` to `-probe3`; probe code not kept). Row B also
  needs the curried reading.

## The spike

Variant J0 drops the guard (plus a throwaway sweep test). Work is `tatic_kernel::work()`, build plus check (untimed
counts; run `2026-11-16-s1-sweep-j0b`). Patch: `docs/superpowers/spikes/2026-11-16-s1-non-tail-if-spike-j0.patch`,
applying to `01874f1`. The other variants weighed (J, a walk memo, a real join) and the corpus count are in the new
section 40 (Docs).

| term | J0 total | fraction of the cap |
|---|---|---|
| row A as the census gates it (specialised) | 62,398 | 0.030 |
| k `If`s summed as operands, k = 10 | 1,900,943 | 0.906 |
| the same, k = 11 | 3,791,719 | 1.81 (`NotCovered`, over the work budget) |
| k `If`s as call arguments, k = 10 | 1,778,650 | 0.848 |
| k `If`s nested in an arm, k = 10 | 43,268 | 0.021 |

- Nested `If`s stay linear, since an arm's rest is its parent's continuation.
- Under J0, `\a b. if (if a < b then a else b) < 1 then 1 else 0` (an `If` inside the condition's comparison) is
  `Accepted` (run `2026-11-16-s1-cond-probe`; probe code not kept, the new positive test pins it).
- The J0 suite fails exactly the four flips under Checks (run `2026-11-16-s1-j0-suite-nff`).

## Design

### D1. Delete the `tail` flag (J0)

`proof/gate.rs#parse` loses its `tail: bool` parameter: the closure `sub` becomes `|h| parse(rd, h)`, and `all` and
`source_fn` stop passing `false` and `true`. The `If` arm loses its `if tail` guard.

**Decided (D1, the continuation at a non-tail `If`; decision g1, 2026-11-16): copy it into both arms (J0).** Delete
the flag and add nothing. Sequential `If`s cost about 2^k, so in the sweep's term shape 11 or more in one function are
`NotCovered`; no term in the repo comes near that (section 40). J, a walk memo and a real join (a3) were weighed and
not taken (section 40).

The PARKED entry "A non-tail `If` in the source reading (decision g1, 2026-11-15)" is replaced by "A join continuation
at a non-tail `If`" (trigger: a census row or hot JIT term with about 8 or more sequential non-tail `If`s in one
function, or one that comes back `NotCovered` over the work budget; evidence: section 40).

### D2. The tail-calls decision (n1, option k1, a `ReturnCall` constructor)

**Decided (decision e1, 2026-11-16): this spec keeps k2; k1 is revisited in its own spec (PARKED, "A proved tail
call").** Under k2 the printer's rule (`print.rs`, `tail_at`) fails safe: an `If` passes tail position to its arms only
when it is itself last, so a call in a non-tail `If`'s arm prints `call`. The print test under Checks pins that.

## Checks

- Tests that flip to the new truth:
  - `proof/tests/baseline.rs#verdicts_match`: row A moves to `Accepted` in `VERDICTS`, so `census_gate_work` adds row
    A's line to `crates/tatic/tests/golden/gate_work_census.txt` (34 lines to 35, regenerated with `UPDATE_GOLDEN=1`;
    no other line moves). `BASELINE` is unchanged.
  - `proof/tests/baseline.rs#the_capturing_if_row_is_refused_at_its_non_tail_if` becomes "is read", and its doc comment
    loses "`parse` takes an `If` only in tail position": its term has no unread position.
  - `proof/tests/gate.rs#what_cps_cannot_take_is_not_covered` loses its "an If in an operand" and "an If in a
    condition" cases. Its other cases and its `applies_like_eval` half stay.
  - `jit/tests.rs#an_operand_if_installs_through_the_chain` asserts `Accepted` and is renamed. It is the positive test
    for an operand `If`.
- New positive test in `proof/tests/gate.rs`: the condition term above and `rec f n = 1 + (if n <= 0 then 0 else f
  (n - 1))` (a call in a non-tail `If`'s arm; not yet run, so the builder reports its verdict if not `Accepted`) are
  `Accepted`, and the JIT agrees with eval on them.
- The print test (D2), in `jit/tail_rule_tests.rs` (beside `tail_rule_prints_both_forms_in_one_body`, using
  `try_compile(..).wat()` the same way): the `rec f` term's text has no `return_call`, and its `call $f` sits between
  the `if` and its `end`.
- The cliff, in `proof/tests/gate.rs`, on the J0 patch's `seq(k)` term (k `If`s such as `if a < b then a + i else b - i`,
  `a` and `b` swapping places every other `If`, joined by `+`; copy it from the patch, with the file's big-stack helper): k = 11 is `NotCovered("over the work budget
  …")`, and k = 9 (0.46 of the cap) is `Accepted`.
- Mutants of row A's specialised entry (`census_subject`, not `uncompiled` of the source text), in
  `proof/tests/gate_mutants.rs`. The entry is `0 < x; if (result i64) <alloc, store x, pack position 1> else <alloc,
  store x, pack position 2> end; return_call $c0`. Each mutant must be `Rejected` (expected layer Walk; the builder
  pins what the gate says and reports any mutant that is `Accepted`):
  1. the arms swapped;
  2. the comparison changed (`lt` to `le`);
  3. one arm's stored `x` replaced by a constant;
  4. the call after `end` dropped (layer Walk or Shape), or aimed at another position of the same arity (read
     from the printed module).
- The guards and the full suite, through the run wrapper.

## Docs

- `PARKED.md`: the entry replacement under D1, and a new entry "A proved tail call" (n1's k1, by decision e1 of
  2026-11-16; trigger: s1 landed; evidence: section 40). It is the one home of the k1b spike's open points: a `ret = k`
  field could replace `MeaningEnv.restart`, which is `\fr mu. env fr mu k` (`machine/statement.rs`); a tail
  `ReturnCall` turned into `Call` is still `Accepted`; the two work goldens move by up to about 4%, and the call-site
  mutant helpers must cover `ReturnCall`.
- `docs/tier-cycle/15-the-jit-and-the-target-machine/`: a new section 40, "A non-tail If in the source reading: a
  spike" (cited by that name), with its line in `docs/tier-cycle/README.md`. It holds, each with its runs and its patch
  under `docs/superpowers/spikes/2026-11-16-s1-*`:
  - J0's table above, and J (J0 plus `cps`'s `If` arm lifting `k` once with `SEnv::kont`): k = 10 and 11 summed cost
    1,768,515 and 3,540,801, so the doubling stays, and both work goldens move (runs `2026-11-16-s1-sweep-j`, `-j-suite`);
  - the corpus count, whose output only the scratch report holds, so the section carries the figures: 5079 compiled
    terms, 151 IR-fuzz terms, 1900 gate calls; sequential non-tail `If`s per function 0:2301, 1:1805, 2:660, 3:203,
    4:78, 5:15, 6:13, 7:4, 8 or more: 0; hand-written at most 1; generated terms whose copies multiply to 384 to 432
    (about k = 8.6) are `NotCovered` for other reasons, so their `If` cost is unmeasured; an early refusal in `parse`
    was weighed and not taken, and a corpus guard on the trigger is open (runs `2026-11-16-s1d-corpus-suite3-2`,
    `2026-11-16-s1d-corpus-j0-suite2`);
  - the walk memo plus build memo (about k², by shape recognition with a silent fallback; runs `2026-11-16-wm-*`);
  - a3, the real join (no cliff to k = 32, but check work about ×3.5 per doubling, cause not found, and a `tail` copy
    branch kept in the trusted `seq_step` and `cps`; runs `2026-11-16-a3-sweep4`, `-final`);
  - a3k, a3 lifting the join only when the continuation is not atomic (no `tail` flag, but a rest-emptiness test in
    `seq_step` and a probe-shape test in `cps` that must agree; about 60 net trusted lines). The quadratic check was the
    applied proof's inferred type carrying the remaining chain; a typed apply in the walk makes seq and args about ×2 per
    doubling to k = 64, but nested `If`s become about ×3 to ×3.5 (the join relation is proved once per path, 2080 walks
    at k = 64), where J0 keeps them linear (runs `2026-11-16-a3k-diag1`, `-final1`, `-suite1`);
  - k1b, the proved `ReturnCall` (the walk unchanged, every census row `Accepted`, a non-tail `ReturnCall` `Rejected`
    at the Walk layer on 3 of 3 terms, the printer's tail rule deleted; runs `2026-11-16-k1b-*`); its open points
    link to the PARKED entry.
- Doc 36 ("What blocks the last NotCovered rows"):
  - row A's line leaves the blockers table, as the `over_application` rows did;
  - the IF legend entry is marked resolved by the new section;
  - the sentence ending "`VERDICTS` reads 34 / 6 / 0" keeps its date, and a new sentence gives 35 / 5 / 0 as of
    the new section;
  - IF is dropped from row B's table line, from the paragraph saying row B "needs C and IF besides L" (with its clause about an `If` in argument position), and from the
    mechanism table's "(+2; `runtime_chosen` also needs IF)";
  - the mechanism row "a non-tail `If` through a join continuation" becomes a pointer to the new section.
- Doc 33: its sentence that row B "also needs the curried reading and a non-tail `If`" loses the `If`.
- `proof/gate.rs`: `parse`'s doc comment loses "only a tail position admits an `If`".
  `tatic-wasm/src/machine/source.rs`: `Src`'s doc comment loses "in tail position".
- `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`: n1's "Revisit k1" line: trigger met (this spec); k1 is
  revisited as its own spec, linking the PARKED entry.

## End-state fit

- `proof/gate.rs#parse` reads by shape alone, like `cps`, the machine, the lowering and the gate's callee walks. That
  replaces the tail rule and deletes the flag and its plumbing.
- No new module, type or seam is added.
