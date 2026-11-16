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
- **Ep** a `local.get $e0` in a `Params(k)` record, `k > 0`; `shape_check` refused the record (gone at v0.12 step 1:
  env words are leading frame slots and `EnvAccess` is `Direct | Pointer`).
- **Ev** a `local.get $env` in a `Pointer` record. It is `Raw`, so the module is not fast.
- **S** the source reading of a captured variable, a capturing closure value or an open direct callee: `parse` takes a
  variable only below the arity, and a combinator call or closure value only when closed.
- **IF** an `If` outside tail position: `parse` takes `If` only in tail position, since the CPS step copies the
  continuation into both arms.
- **C** curried dispatch: `fast` requires `!frag.curried`, and the stage chains are text, not records.
- **P** the partial-application wrapper: text with no record or source, which makes a direct `call` into a `Pointer`
  record; an under-applied recursive value is not read.
- **M** mixed arity: the `Pointer` records and closure calls take more than one arity.
- **N** linked records: one record's cell holds another record's pointer.

| row | blockers |
|---|---|
| `over_application_if_between_closures` | H, L, Ev, S |
| `over_application_if_between_closures_of_params` | H, L, Ev, S |
| `calls_a_capturing_closure_picked_by_if` | H, L, Ev, S, IF |
| `inconsistent_arity_runtime_chosen_instance` | L, C, IF, H (in the stage chains) |
| `inconsistent_arity_capturing_instance` | H, L, Ev, S, C |
| `a_pap_of_a_self_recursive_combinator` | H, L, Ev, P, M |
| `a_pap_of_a_capturing_self_recursive_combinator` | H, L, Ev, P, M, S, N |
| `open_redex_probe` | no fragment, by design |

- `open_redex_probe` has a free variable, which the compiler declines to read (`jit/specialise.rs`, then
  `jit/compile.rs#build_read`); `jit/tests.rs` pins that, so it is not a coverage gap.
- `oversized_source_with_a_shrinking_step` is not over a budget: the tree budget went with the work cap (j1), and
  its tree of 8196 nodes is reported, not checked. What refuses it is S at position 0 and, behind it, Ep.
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
- L appears in 7 rows, not 5. `inconsistent_arity_runtime_chosen_instance` needs C and IF besides L: its closures are
  chosen by an `If` in argument position.
- `inconsistent_arity_capturing_instance` is ill-typed but not out of scope: the gate takes ill-typed terms
  (`inconsistent_arity_under_applying_instance` is `Accepted`; `PARKED.md`, "Mixed arity").
- No smaller step moves a row on its own: every row with H or L also has S, C or P, and the source reading refuses
  first.

Mechanisms, ranked by rows moved:

| mechanism | rows it moves |
|---|---|
| env words as leading parameters, and the open-callee reading | `oversized` (1; done at v0.12 step 1) |
| the above, plus the heap on the frame and allocation in the source reading, with L | both `over_application` rows (+2) |
| the above, plus a non-tail `If` through a join continuation | `picked_by_if` (+1) |
| the partial-application wrapper as a record, mixed arity for its roots, linked records | both PAP rows (+2) |
| the curried reading (stage chains as records) | both curried rows (+2; `runtime_chosen` also needs IF) |

The first three are one mechanism, the closure environment as a modelled value, and the first is an additive step of
it. The last two each need it underneath. Decision z1 (2026-11-15) takes it as the next goal-1 milestone; its design
questions and the cost measurement are tracked in `ROADMAP.md`.
