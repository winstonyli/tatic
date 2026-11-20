### What blocks the last NotCovered rows (2026-11-15)

The question: after v0.11 (31 of 40 census rows `Accepted`, 9 `NotCovered`, none `Rejected`;
`proof/tests/baseline.rs#VERDICTS`), what does each remaining row need, and which mechanism moves the most rows? This
updates "What blocks the NotCovered rows: a census", whose columns had no place for an env read in a `Params(k)` record,
a non-tail `If` or curried dispatch. Method: a throwaway test on `33c4d00` (not kept) printed each row's gate message
and the `Raw` lines of each record; a read-only survey (three investigators and a synthesis, on `a9438a6`) then traced
each row through `proof/gate.rs#parse` and `proof/gate.rs#build`, and the load-bearing line cites below were re-read.

Blockers:

- **H** heap: `call $alloc`, `i64.store`, `i64.load`.
- **L** scratch locals: `$envtmp`, `$papenv`, `local.tee`.
- **Ev** a `local.get $env` in a `Pointer` record. It is `Raw`, so the module is not fast.
- **S** the source reading of a captured variable, a capturing closure value or an open direct callee: `parse` takes a
  variable only below the arity, and a combinator call or closure value only when closed.
- **IF** an `If` outside tail position. Resolved: `parse` reads an `If` in any position (s1; "A non-tail If in the
  source reading: a spike").
- **C** curried dispatch: `fast` requires `!frag.curried`, and the stage chains are text, not records. Resolved with M
  for the curried rows (s2, 2026-11-18): curried dispatch is deleted and the rows are curried in the source ("The
  curried rows read as unary (s2, 2026-11-18)").
- **P** the partial-application wrapper: text with no record or source, which makes a direct `call` into a `Pointer`
  record; an under-applied recursive value is not read.
- **M** mixed arity: the `Pointer` records and closure calls take more than one arity.
- **N** linked records: one record's cell holds another record's pointer.

Both `over_application` rows left the table at v0.12 step 3 (`Accepted`; measured work in "An over-application row's heap under the work cap: a spike"); `VERDICTS` reads 34 / 6 / 0. `calls_a_capturing_closure_picked_by_if` left it with s1 (`Accepted`; "A non-tail If in the source reading: a spike"), so `VERDICTS` reads 35 / 5 / 0. Both `inconsistent_arity_*_instance` rows left it with s2 (`Accepted`; "The curried
rows read as unary (s2, 2026-11-18)"), so `VERDICTS` reads 37 / 3 / 0.
Both `a_pap_of_a_*` rows left it with s3 (`Accepted`; "Partial applications as closures (s3, 2026-11-19)"), so `VERDICTS` reads 39 / 1 / 0, and blockers P, M and N below are history: s3 deleted the wrapper, so no PAP reaches the gate.

| row | blockers |
|---|---|
| `inconsistent_arity_runtime_chosen_instance` | L, C, H (in the stage chains), M; resolved by s2 |
| `inconsistent_arity_capturing_instance` | H, L, Ev, S, C, M; resolved by s2 |
| `a_pap_of_a_self_recursive_combinator` | P, M (H, L, Ev only in the wrapper's text; refreshed 2026-11-18) |
| `a_pap_of_a_capturing_self_recursive_combinator` | P, M, N (H, L, Ev only in the wrapper's text; S gone; refreshed 2026-11-18) |
| `open_redex_probe` | no fragment, by design |

- The PAP rows (history, resolved by s3), refreshed 2026-11-18 by the s3 survey (read from the code at `2eb0753`, not run). `specialise`
  leaves both alone (the argument `R 3` is an `App`) and they compile as they are, so the curry never runs. Since
  v0.12 the heap, scratch locals and env reads of the entry and both combinators are modelled table rows; they remain
  only in the wrapper (`jit/lower_wat/templates.rs#emit_pap_wrapper`), the one text function, which is P. The first
  refusal is at position 0: `\g. g 1` holds a closure call, read only when `fast`, and `fast` is false twice over,
  since the wrapper has no record and the widths are {2, 3} (the `rec`'s `Pointer` record against `g 1`), which is M.
  Past that, `parse` has no arm for an under-applied `CombinatorCall` (P), and, inferred, `pairing` would reject the
  entry, since the source names the root as its callee while only the wrapper calls it. The capturing row's PAP
  record holds in cell 0 a pointer to the record of `z` (N); its S is gone (v0.12 reads the captures).
- `open_redex_probe` has a free variable, which the compiler declines to read (`jit/specialise.rs`, then
  `jit/compile.rs#build_read`); `jit/tests.rs` pins that, so it is not a coverage gap.
- `oversized_source_with_a_shrinking_step` is not over a budget: the tree budget went with the work cap (j1), and
  its tree of 8196 nodes is reported, not checked. What refused it was S at position 0.
  Its closed record alone, `\y. sum(0..4096)` gated as a term (2026-11-15, decision j1's measurement; throwaway test
  `j1_big_body_work` in `docs/superpowers/spikes/2026-11-15-j1-big-body-spike.patch`, applies to `b566c7f`; run
  `2026-11-15-j1-big-body`), costs build 949,078 + check 689,524 = 1,638,602, 0.78 of the
  work cap, and is `Accepted`; the code is not folded (the module grows with the sum). The cost is linear, about
  200 per tree node: 210,198, 414,290 and 822,414 at 512, 1024 and 2048 literals (0.10, 0.20, 0.39). That is an upper
  bound for the row, not its share: the entry calls only `$c0` and makes no `call_indirect`, and the statement and
  proof are built from an entry's callees (`proof/gate.rs#pairing`, `callees`), so BIG's record is probably never
  built and the row costs about its entry and `$c0` (inference from the code, found by the v0.12 spec's review; the
  first build step that reads the row measures it). Were it built, about 0.22 of the cap would be left for the rest.
  Measured at v0.12 step 1 (run `2026-11-16-v012-step1-oversized`): build 22,261 + check 6,661 = 28,922, 0.014 of the
  cap, so the inference held: BIG's record is never built. The row is `Accepted` and installs (`VERDICTS` 32 / 8).
  `doubling(12)`, the old anchor, is 1,584,094 by the same count.
- L appeared in 7 of the 9 rows at v0.11, not the 5 the older census gave; it is in all 4 rows left besides
  `open_redex_probe`. `inconsistent_arity_runtime_chosen_instance` needs C besides L.
- Both curried rows also need M (found 2026-11-17 by the s2 survey): `proof/gate.rs#build` sets `fast` only when
  `arities` has one width, and `nested` holds only when every `Pointer` record has width 2, while these rows call a
  closure at widths 2 and 3; so lifting C alone leaves `fast` false. Their H, L and Ev are in the stage chains' text
  only, and the capturing row's S is probably gone since v0.12 reads captures (inference, not run).
- `inconsistent_arity_capturing_instance` is ill-typed but not out of scope: the gate takes ill-typed terms
  (`inconsistent_arity_under_applying_instance` is `Accepted`; `PARKED.md`, "Mixed arity").
- No smaller step moves a row on its own: every row with H or L also has S, C or P, and the source reading refuses
  first.

Mechanisms, ranked by rows moved:

| mechanism | rows it moves |
|---|---|
| the closure environment as a modelled value (v0.12 steps 1 to 3, done), plus a non-tail `If` (done by s1: "A non-tail If in the source reading: a spike") | `picked_by_if` (+1, done) |
| the partial-application wrapper as a record, mixed arity for its roots, linked records | both PAP rows (+2, done by s3: "Partial applications as closures (s3, 2026-11-19)"; a specialiser that erases a once-used syntactic PAP also moves them, spike in "A rec's self as a value, and a PAP as a value: two spikes"); decision x1 (2026-11-18) took neither: an eta step expands every PAP into a closure and the PAP machinery was deleted (s3) |
| the curried reading (stage chains as records, or the module made unary: "The curried rows read as unary: a spike") | both curried rows (+2, done by s2: "The curried rows read as unary (s2, 2026-11-18)") |

The closure environment as a modelled value moved the two `over_application` rows (steps 1 to 3); the other rows each need it underneath. Decision z1 (2026-11-15) took it as the next goal-1
milestone; it landed as v0.12 (`git tag -n99 v0.12.0`).
