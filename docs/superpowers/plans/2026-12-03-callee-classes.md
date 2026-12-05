---
status: active
---

# Callee classes through the gate (stages 1 and 2) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: use superpowers:subagent-driven-development (recommended) or
> superpowers:executing-plans to implement this plan task by task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** a closure call dispatches over the callees its site can reach, computed by the gate's own reading, so the 746
terms the call cycle declines today can reach the statement, and `Accepted` keeps meaning "every input".

**Tech stack:** Rust (`tatic`, `tatic-wasm`), wasm text through `wat` and `wasmtime`, the kernel's work cap.

**Spec:** `docs/superpowers/specs/2026-12-03-callee-certificate-design.md` (option f with c, decided 2026-12-03; its
"Measured facts" hold stage 0's counts). Stage 3 (deleting the model provers, `jit.rs#kernel_verify` and the kernel's
scope API, RC1 and RC2 of `docs/superpowers/plans/2026-12-02-cleanup.md`) is its own later plan.

## Global Constraints

- No compatibility shims: replaced code is deleted in the task that supersedes it, with every caller fixed there.
- Tripwire (CLAUDE.md's size and test-placement checks): `crates/tatic/src/proof/tests/gate.rs` is at 935, so new gate
  tests go in `proof/tests/gate_reach.rs`, never there.
- Edit loop: the targeted test named in each step (seconds to a minute; name a module, never a bare `--lib`). Anything
  over about a minute (`-p tatic-wasm`, whole-module or whole-lib runs) and the stage end (Task 5) go through
  `~/.claude/runs/run.ps1 -Affinity CFF` from bash, default 12 GB cap; suites use `--no-fail-fast`. Full suite 7.5 min,
  a replay 30 to 79 min (run rows `merge-gatecov-suite`, `freach-r21b`, `freach-r23`); arm a watcher on each.
- `bash scripts/check/all.sh` passes before every commit; `docs/TOUR.md` changes in the commit that moves a module,
  a stage of the data flow or a glossary term (`bash scripts/check/tour_check.sh`).
- Python: write a script file and run `python -P f.py < /dev/null`; never let python read stdin.
- Tracked text files are CRLF in the working tree: edit with the Edit tool, never `sed -i`.
- Never run `cargo fmt`. Never push, tag, merge or rebase. Commit with explicit pathspecs after `git diff --stat`.
- New names avoid `Table`, `Class` and `Classes` (taken by `tatic_wasm::machine::Table`, `machine::Class`, church-bv's
  `Classes::build` in `crates/church-bv/src/classes.rs`): the table list is `Dispatch`, `&[Dispatch]`.

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| Table list `Dispatch { width, members }`, `Ins::CallIndirect(table)` | `crates/tatic-wasm/src/machine.rs` | the width operand; `dynamic_sets` (Task 2), `dynamic_set` (Task 3); the `dynamic` argument of `callees`, `MeaningEnv`, `SEnv`, `Ctxt` | `machine.rs#dynamic_sets`, `#dynamic_set` (the test-only `testing/width_reach.rs` keeps the width rule for classless IR) |
| Tables printed (`(table $tK n funcref)`, `(elem ...)`, `call_indirect $tK (param i32) (param i64).. (result i64)` from `tables[t].width`), carried in `CompiledFragment::tables` | `crates/tatic-wasm/src/print.rs`, `jit/compile.rs` | the header `Item::Text` table, `elem` and `(type $tyW ..)` lines and the `used_widths` loop in `jit/lower_wat.rs#lower` (untyped text the gate never read) | those lines |
| Per-site pairing; static-call half from `Reach::calls` | `crates/tatic/src/proof/gate.rs#pairing` | the per-owner union `from_source` / `from_code` | `gate.rs#callee_heads`, `Closures::calls`, `Closures::call_widths` (Task 3) |
| One position per lambda occurrence, numbered by the gate's one walk (`Positions`), which `compile.rs` reads, with its known-call position sets (Task 3) | `gate/reach.rs#closures` (`Positions::pos`, `Reach::calls`), `compile.rs#Combinators` (no dedup) | sharing by hash; the compiler's own global counter; `pos_of: Hash -> position` everywhere | every `sources.iter().position(..)` `pos_of` closure (gate, `baseline.rs`, tests) |
| Per-site classes by fixpoint | `crates/tatic/src/proof/gate/reach.rs` (renamed from `widths.rs`, Task 3) | `Slots::any_args`, `Slots::any_ret`, the one-class-for-all-unknown-calls rule | `any_args`, `any_ret`, `closure_width` (gate and `lower_wat.rs`) |
| `compile.rs#build` calls the gate's reading | `compile.rs#build` | `ir::Module::flow_widths_agree`, `Module::unary` in `build` | `ir::Flow`, `FnSlots`, `unary`, `flow_widths_agree`, its agreement test, `flow_probe_tests.rs` (Task 3) |

`statement.rs#call_cycle` stays as the invariant (edges follow table members); Task 2b makes `machine.rs#named_tables` the one list of the tables a code names (`callees`, `widen`, the arm), deleting their walks and the arm's loop over every table.

## Decisions (2026-12-04)

Searched: a class id (a table index is enough), an occurrence table in the fragment (the gate counts occurrences in its
one walk), a site id in the IR (`lower_wat` counts its own `call_indirect`s), a separate stage-1 pairing, `Module::unary`
for tests (`Reach::nest`), a second tree walk for positions (folded into `closures`), the compiler's own position counter
(spec D3: the gate's walk numbers), the `(type $tyW ..)` header (an inline type use on each `call_indirect`), an ordered
static-callee comparison (a set per owner). Removed: all nine. Kept: `Dispatch`'s `width` (a classless `by_width` table can
be empty, so no member gives it; deriving it from `members[0]` would make an empty table `Rejected(Shape)` and recheck
the handler's loop); `Reach::values` (`gate.rs` reads it for the `Pointer` record check). One active `elem` segment per member
at its offset (alternative: one per table with `(ref.null func)` entries).

- h1 l1 m1 p1: decided 2026-12-04, text in the spec (D1 and "Measured facts" for h1, the empty table; D4 for l1, the rename;
  D3 for m1, `Rejected(Pairing)`; D1a for p1, the handler per piece, k1 (one loop over every table) rejected as measured quadratic: `docs/tier-cycle/`, "What gate work is made of once lambdas are unshared (g4, 2026-12-04)") and in Tasks 2b and 3.
- i1 Classless IR (random-IR fuzz, hand-built fixtures) lowers through test-only `testing/width_reach.rs#by_width(m)`,
  which builds `Vec<Vec<Dispatch>>` from the width rule (`dynamic_set`'s, moved here, deleted from `machine.rs` in Task 3):
  about 30 lines, since with no records yet it re-derives which combinators are `Pointer` and each owner's `call_indirect`
  widths in emission order.
- j1 Sites are numbered in emission (post-) order: a call's head, each argument, then its `call_indirect` (a nested hop `j`
  right after argument `j`, an argument's own calls first). The reading records `Hop(site, j)` after walking argument `j`
  and `Done(site)` after the last, keeping the hops when `nest`; `parse` draws each hop's `Dispatch` from a per-owner
  counter right after parsing that argument.

---

## Stage 1: tables, no narrowing

### Task 1: Start (docs only)

**Files:** the spec (`docs/superpowers/specs/2026-12-03-callee-certificate-design.md`), `PARKED.md`, this plan.

- [ ] Spec front matter `status: draft` to `status: active`; this plan to `status: active`; the spec's D1-D3, stage 1
      (its table-cost pass condition is Task 2's verdicts step) and stage 2 text already match Tasks 2 and 3 (each fact
      once, in the spec; re-read at the start).
- [ ] `PARKED.md`, section "Proof shapes and compiled evaluation", four entries (the spec's "Parks" and the spike's
      findings; what, why parked, trigger, evidence by section name, status): real recursion stays cyclic under every class (trigger: a
      census term declined for a cycle whose source is a `rec`); the conditional second build (trigger: unsharing exceeds
      Task 5's bound on the 1058); option b, a containment lemma per site (trigger: `well_typed` proved); option e, class
      checked by running (trigger: terms f's unification cannot separate, counted at Task 5: 0).
- [ ] `bash scripts/check/all.sh` prints `all: ok`. Commit `docs: callee classes plan active; parks from the spec`.

### Task 2: The table list in the machine, printer and fragment

**Files:** `crates/tatic-wasm/src/machine.rs`, `machine/prog.rs`, `machine/statement.rs`, `machine/sim.rs`,
`machine/source.rs`, `print.rs`, `crates/tatic/src/jit/lower_wat.rs`, `jit/compile.rs` (`:81`, `:435`), `proof/gate.rs`
(pass-through only, then `gate_within` in the replay commit below, with `proof/tests/replay.rs`), `testing/ins_mutate.rs`, and every test or fixture that builds `CallIndirect` or calls a changed
signature (`rg 'CallIndirect|print_func|print_body|out_stack|shape_check|callees\(|statement\(|Ctxt::new|sim::prove' crates`,
not a cite list; `jit/tests.rs:496`'s `!contains("call_indirect (type $ty3)")` would go vacuous: rewrite it to the table
form, as every test with a literal `CallIndirect(n)` operand, now a table index (`gate_widths.rs:101`'s `swapped >= 2`
guard, `gate.rs:745,765,834,848`, `gate_mutants.rs:453,464,513,596-597`, `compile/tests.rs:687-740`): restate it and
keep a hit count above zero asserted; `proof/tests/toy_table.rs:44` is a `CompiledFragment` literal; `proof/tests/modules.rs:164` builds
`CompiledFragment { .., ..*frag }`, which needs `Copy`: its `dup` clones `tables`; `sim/tests.rs`, the `MeaningEnv` literals).

**Interfaces:**
- Produces `#[derive(Clone, Debug, PartialEq, Eq)] pub struct Dispatch { pub width: usize, pub members: Vec<usize> }` in
  `tatic_wasm::machine` (`Src` needs `Clone` and `Debug`); `Ins::CallIndirect(usize)` now names an index into `&[Dispatch]`.
  `Ctxt::new` (which builds `dynamic` from `dynamic_sets` today) takes `tables`; the sites that read the operand as a
  width read `tables[t].width`: `prog.rs#seq` (`below(m+1)` and `unpack_indirect`, `:353-357`), the `call_indirect` arm's
  loop (`:574-613`) and `statement.rs#widen` (so `seq`, `seq_step` and `widen` take `tables` too); the printed
  `(table $tK N funcref)` has `N` = the highest member + 1 (1 if empty).
- Changes `callees(k, code, tables: &[Dispatch])`, `call_cycle(records, tables)`, `shape_check(table, records, tables)`
  (and with it `shape`, `out_stack` and `well_formed`, which read `tables[t].width` for a `CallIndirect(t)`; an index past
  the list is `Rejected(Shape)`, so the machine never sees one), `statement(m, module, entry, tables)`,
  `sim::prove(m, module, entry, tables)`, `MeaningEnv::dynamic` and `SEnv::dynamic` to `&[Dispatch]`; `print_func`/
  `print_body` take `tables`. A `CallIndirect(t)`'s meaning loops over the tables, testing the operand against the table
  index (k1; Task 2b prunes it); `SEnv::call_dyn` takes the table whose `width` is `args.len()` (stage 1 has one table per called width).
- Tables are numbered in lowering order (entry first, then positions 0..n), by the first `call_indirect` emitted for
  each width; Task 3 keeps this order. Produces `CompiledFragment::tables: Vec<Dispatch>`, which `wat()` prints.
- Deletes `machine.rs#dynamic_sets`; `dynamic_set` stays until Task 3 (the width rule moves to `testing/width_reach.rs`).

- [ ] Write the printer test first: one `print.rs` test, `a_table_prints_its_segments_and_call_indirect_its_table`, over
      `[Dispatch{width:2,..}, Dispatch{width:3,..}]`: the text has `(table $t1 N funcref)`, per member `P` an `(elem
      (table $t1) (i32.const P) func $cP)`, and `"  call_indirect $t1 (param i32) (param i64) (param i64) (result i64)\n"`
      for `CallIndirect(1)` (an inline type use; the `(type $tyW ..)` header is gone); it replaces
      `call_indirect_prints_its_width_type` (validity: `jit::compile`'s `wat` and wasmtime runs below).
      `cargo test -p tatic-wasm -j 4 print` fails to compile, then passes.
- [ ] Machine and statement take `&[Dispatch]`; `sim/tests.rs` dynamic-call tests build their tables explicitly.
- [ ] `lower_wat.rs#lower`: one `Dispatch` per called width, numbered as above, members `dynamic_set(records, width)`; the
      `CallUnknown` lowering emits the table index; the header's `(table ..)`, `(elem ..)` and `(type $tyW ..)` lines and
      the `used_widths` loop are deleted; the module docs naming the shared table and `call_indirect (type $ty{w})`
      (`:18-69`, `:124`) follow.
- [ ] `gate.rs#build` passes `&frag.tables` through (pairing per owner: the union of the tables' members
      against the source's, and each `tables[t].members == dynamic_set(records, tables[t].width)`; the second check goes
      with `dynamic_set` in Task 3, and so does stage 1's refusal of two tables of one width, added in review: classes
      give a width several tables, so `call_dyn` must take its site's class first). Test, in `gate_widths.rs`: `a_dropped_table_member_is_rejected` (for `TWO_WIDTHS` and
      `RETURNED_AT_ITS_WIDTH`: drop one member of a non-empty `frag.tables[t]`, swap members between two tables, and
      separately add a `Pointer` record of another width: `gate_big` gives `Rejected(Layer::Pairing, _)`); Task 3 extends it.
- [ ] `cargo test -p tatic -j 4 --lib jit::compile` and `--lib proof::tests::gate_widths` pass; `UPDATE_GOLDEN=1 cargo
      test -p tatic -j 4 --test golden_wat`: only `(table`, `(elem` and `call_indirect $tK` lines change, and the `(type $tyW ..)` header lines go (check with `git diff -U0
      crates/tatic/tests/golden | rg '^[+-] ' | rg -v 'table|elem|call_indirect|\(type \$ty'` printing nothing).
      `gate_work_shape`/`gate_work_census` are regenerated by the lib tests `proof::tests::gate::gate_work_by_shape` and
      `proof::tests::baseline::census_gate_work` under `UPDATE_GOLDEN=1`; read the diff: work only.
- [ ] Verdicts and table cost (the spec's stage 1 pass): `run.ps1 ... cargo test -p tatic -p tatic-wasm -j 4 --no-fail-fast`
      passes with `verdicts_match` (`baseline.rs#VERDICTS`) unchanged. Table cost: the sum of `wat::parse_str(..).len()`
      over the `golden_wat.rs` fixtures at base and now (an uncommitted `println!`), recorded in the spec's stage 1 result.
- [ ] TOUR.md: `machine.rs` bullet, step 6 of the data flow, glossary "Dynamic call / dynamic set" renamed "Dynamic
      call / dispatch table". Commit `machine: closure calls name a table of the module's table list`.
- [ ] Replay tool, own commit `gate: census replay tool` (Task 5's base arm is a detached worktree at it; stage 1's
      verdicts equal main's, so the bound isolates unsharing): `proof/gate.rs` gains `gate_within(budget, ..)` (the body
      of `gate()`, build and `holds` under one `within_work`; `gate()` calls it with `MAX_GATE_WORK`).
      `proof/tests/replay.rs#census_replay` (`#[ignore]`, `mod replay;`): reads `TATIC_REPLAY_IN` (census tsv: hash
      first, printed term last); parses each term and asserts it hashes to the row's hash; `try_compile` then
      `gate_within` on `CHECK_STACK` threads; writes `hash\tverdict\treason\twork\twasm_bytes` to `TATIC_REPLAY_OUT`
      (`wasm_bytes` is `wat::parse_str(frag.wat()).len()`); budget from `TATIC_REPLAY_BUDGET` (default `MAX_GATE_WORK`).

## Stage 2: classes and unshared positions

### Task 2b: The `call_indirect` handler over a piece's own tables (p1)

**Files:** `crates/tatic-wasm/src/machine.rs` (`named_tables`, `callees`), `machine/prog.rs` (`MeaningEnv`, `interp`),
`machine/statement.rs` (`G::bm`, `widen`), `machine/sim/tests.rs`, `machine/loop_tests.rs`, the `MeaningEnv` literal in
`machine.rs`'s test module (`:509`), `proof/tests/gate_widths.rs`, the two work goldens, `PARKED.md`, `docs/TOUR.md`.

**Interfaces:**
- `pub fn named_tables<'a>(code: &[Ins], tables: &'a [Dispatch]) -> Vec<(usize, &'a Dispatch)>` in `machine.rs`, by one
  `visit_ins` (the `If` arms and dead code after a `Br` included): the tables `code`'s `CallIndirect(t)` name, ascending,
  distinct, a `t` past `tables` skipped (`shape_check` has refused it). `callees` takes its dynamic edges from it and `widen`
  its widest closure call, each dropping its own walk; `MeaningEnv::tables: &[Dispatch]` becomes `named: &[(usize,
  &Dispatch)]`, which `interp`'s arm folds `(op == t) chain_t` over (an empty table still skipped). `G::bm` is the one
  production constructor: it computes `named_tables(code, tables)` from the `code` it gives `prog` (spec D1a). Nothing else changes:
  `statement`, `prove`, `shape_check`, `call_cycle` and `pairing` keep the whole list.

- [ ] Tests first. (1) Red first, `sim/tests.rs#an_unnamed_table_does_not_reach_a_piece`: for each entry of `dyn_records()`,
      `statement(w, module, e, tb)` is the same `Expr` as over `tb` plus one non-empty table no code names (red: the longer
      list adds a test to every arm). (2) `loop_tests.rs#the_pruned_arm_is_the_full_arm_on_a_named_operand`: the program
      `[.., CallIndirect(1)]` through `meaning` with `named` the one table 1, then all three tables, `def_eq` at the index
      word's literals; and with `named` lacking table 1 the call `def_eq` its `z` (the unreachable case, pinned). (3) The
      spike's break attempts, `proof/tests/gate_widths.rs#call_indirect_mutants_keep_their_layers`: the source strings of
      `f_reach_break.rs` on `spike-f-reach5` (cad3ea5; its class bits become table indices), those that compile here, at least six
      asserted; per record in turn, each `CallIndirect` retargeted to every other table and to one past the list (a callee alone
      included, `tail-into-indirect-callee`: the caller names no table), each `Call` to every other position, all `CallIndirect`s at
      once to table 0, add to sub, constant plus one, `if` arms swapped. Expected: the unmutated module `Accepted`; one past the list
      `Rejected(Shape)`; every other mutant not `Accepted` unless the edit is a no-op (listed, with why), at the layer the pre-change
      build gave, recorded as a per-fixture histogram `[Accepted, Shape, Pairing, Walk, NotCovered]` from a run before the change and
      asserted unchanged after; each family's hit count above zero. (1) goes red then green; (2) and (3) are green before and after.
      Task 3 reruns (3).
- [ ] Implement as the interfaces say; `cargo test -p tatic-wasm -j 4 machine::`, `-p tatic -j 4 --lib proof::tests::gate_widths`
      pass. `rg 'MeaningEnv \{' crates` finds `G::bm` and test code only (no guard script: test code shares files with it).
- [ ] Goldens: `UPDATE_GOLDEN=1` for `gate_work_by_shape` and `census_gate_work`; the diff is work columns only and no first work
      count rises; verdicts equal (`verdicts_match`, run as in Task 2). Pass: the first-count sum over the 60 rows falls; record
      both sums in the spec's D1a (the spike's 0.86 on the 1058 predicts small rows move least). The census replays are Task 5's.
- [ ] `PARKED.md`: delete "A `call_indirect` handler over a piece's own tables" and point "One position per lambda and class" at
      p1; TOUR.md: `machine.rs` bullet (`named_tables`) and the glossary "Dynamic call / dispatch table" (a piece's arm enters
      only the tables its code names). `all.sh`. Commit `machine: the call_indirect handler is per piece (p1)`.

### Task 3: Unshared positions, the class reading, and the tables from it

**Files:** `compile.rs#Combinators` and `build_unchecked`; `proof/gate/widths.rs` renamed `proof/gate/reach.rs` and
`proof/tests/gate_widths.rs` merged into `gate_reach.rs` (`git mv`, l1); `proof/gate.rs`
(`pairing`, `parse`, `source_fn`); `machine/source.rs`, `machine/statement.rs`; `jit/compile.rs#build`; `jit/lower_wat.rs`;
`crates/tatic-wasm/src/machine.rs` (`dynamic_set` deleted); new `testing/width_reach.rs` (i1; `mod width_reach;` in
`testing.rs`); `proof/tests/baseline.rs` (`unread_positions`, and `:394-398`, which builds `pos_of` and calls `closures`);
`proof/tests/modules.rs#swapped_registry_entries_are_refused`, `#swapped_call_indices_are_rejected`, `#call_site_mutants_are_rejected`;
the files of the D4 deletion step below; every `build(` caller (`rg 'compile::build\(|build\(&' crates/tatic/src`; among them the 2-tuple
destructures at `flow_probe_tests.rs:66` and `compile/tests.rs:769`) and
every `lower(` caller (`ir_fuzz.rs:28`, `lower_wat.rs` fixtures, `proof/tests/gate.rs:811`, `compile.rs:435`); doc cites of the old path.

**Interfaces:**
- `Combinators::register(owner, ordinal)` no longer dedups by hash: each lambda occurrence is its own position, the one
  `Positions::pos(owner, ordinal)` the gate's walk numbers (spec D3: no compiler counter; `build` runs the walk first, and
  the two must agree per owner, a call's root before its arguments). `build_unchecked` takes `&Positions`; `pending`
  carries `(hash, position)`; `register`, and `build_unchecked` on a sparse registration, are `None` (never `expect`) when
  the hash it meets differs from `terms[position]` or the ordinal is past the owner's count. This also ends
  `gate.rs#callee_heads` (a hash set, wrong once equal subterms are unshared).
- Each seed carries `(arity, position)`. The per-site class is a `Dispatch` (sorted `members`), per owner position in
  emission order (j1); `Closures` becomes `pub(crate) struct Reach { nest: bool, values: BTreeSet<usize>, sites:
  Vec<Vec<Dispatch>>, positions: Positions, calls: Vec<BTreeSet<usize>> }` with `pub(crate) struct Positions { first: Vec<usize>,
  terms: Vec<Option<Hash>> }`: an owner's occurrences are consecutive (the walk does not enter a nested lambda before its
  turn), so `Positions::pos(owner, ordinal) = first[owner] + ordinal`, and `terms` is the registry's hash list (the entry
  last). `Reach::calls[owner]` is the set of positions of its `CombinatorCall` occurrences. `positions(store, entry) ->
  Option<Positions>` runs phase 1 alone, for the classless fixtures `build_unchecked` serves (the `by_width`
  tests; not `twice` or `CYCLE`, which go through `build`). `values` stays: `gate.rs#build` checks that each is a `Pointer` record
  (a `Direct` one in a table would trap in wasm); `a_closure_value_whose_record_is_not_a_pointer_record_is_rejected` moves with the file.
- `closures(store, entry) -> Option<Reach>`, in three phases: the walk (the entry first, then 0, 1, ..., one node a step
  against `WALK_STEPS`), where `Slots::lambda` gives each occurrence, value or known-call root, the next position from a
  running counter and records its hash in `Positions::terms`; then `nest` from the seeds (all arity 1), which
  the hops need; then the fixpoint. The walk never reads the registry, so a hostile one cannot steer it; `gate.rs#build`
  checks `reach.positions.terms == frag.sources()` right after `closures`, before `width_check` and `source_fn`, and a
  difference is `Rejected(Pairing)` (m1; checked after `source_fn`, a callee-calling-callee swap meets a site-count
  mismatch first and is `NotCovered`). `None` is `NotCovered`. The fixpoint: an unknown call unions its arguments with the parameters, and its value with the return, of
  each lambda seeded in its head's class, repeated until no class changes (passes bounded by the seed count, each charged its sites);
  a later hop of a nested call reads its head from the previous hop's result (one result slot per hop, `Src::apply`
  folding one `Apply` per argument when `nest`). A head whose class holds no lambda (the first hop's `Int` result heading
  hop 2 included) is an empty table of the call's width, not a decline (h1; spec D1). It is `None` when a lambda in a
  class has an arity other than the call's (flat) or than 1 (nested), when a class holds two widths, or past
  `WALK_STEPS`. Deletes `Slots::any_args`, `Slots::any_ret`, `Closures::calls`,
  `call_widths`, both `closure_width`s and every `pos_of` closure. The `Reading` counts sites and ordinals in a `Cell`.
- `Src::Apply { head, args, class: Dispatch, shr_u, wrap }`; `SEnv::call_dyn` dispatches over `class.members`; `SEnv::dynamic`
  is deleted. `parse` parses a call's arguments one at a time and draws each hop's `Dispatch` from a per-owner counter
  right after its argument (flat: after the last; a nested call's hop `j` after argument `j`), then `Src::apply` takes the
  drawn `Vec<Dispatch>`, one per hop; `parse`, `closure_word` and `source_fn` read positions from `Positions::pos`; a count that
  disagrees with `sites[p].len()` is `NotCovered`.
- `pairing` (the sources already equal `reach.positions.terms`): code side, per position `p`, `machine.rs#visit_ins` over
  `records[p].code`, each `Ins::CallIndirect(t)` giving `frag.tables[t]` in visit order (the machine's table list, never
  the printed `$tyW` header); source side `sites[p]`; equal length and `==` at each ordinal, else `Rejected(Pairing, "position
  {p}, call {k}: table {..} against class {..}")` (after `call_cycle`: a forged cyclic table is `NotCovered`, never
  `Accepted`; no test); static half: `Reach::calls[p]` as a set against the `Ins::Call` targets
  of `records[p].code` (collected in `pairing`; an exchange of two targets still reaches `Rejected(Walk)`, as
  `swapped_call_indices_are_rejected` has it), a self call treated as `callee_heads` treats it.
- `build(store, h) -> Option<(ir::Module, Vec<Option<Hash>>, Reach)>`: `reach::closures` from `h` first, then
  `build_unchecked(store, h, &reach.positions)`; `None` when either declines; the returned list is `reach.positions.terms`
  without the entry's slot (as the combinators' list was); `nest` decides `nest_calls`.
- `lower(m, sites: &[Vec<Dispatch>]) -> Option<CompiledFragment>`: one table per distinct `Dispatch`, numbered as in Task 2;
  the `CallUnknown` lowering counts its own `call_indirect`s per function and looks up `sites[p][k]`. Classless callers use
  `testing::width_reach::by_width(m)` (i1); `lowered_with` takes a closure returning the module, hashes and sites.

- [ ] Tests first, in `gate_reach.rs`: `a_registry_with_two_occurrences_exchanged_is_not_accepted` (a term
      with one lambda literal at two occurrences, each holding a nested lambda: the unmutated module is `Accepted` and its
      `entry_pos` is one larger than with sharing; exchanging the two positions with their code changes which positions the code calls: `Rejected(Pairing)`;
      for leaf lambdas the exchange is a no-op and `Accepted` is right);
      `swapped_registry_entries_are_refused` asserts `Rejected(Pairing)` for every `m2_terms()` row, the
      callee-calling-callee one included (red first: with the check in `pairing` it is `NotCovered`);
      `modules.rs#swapped_call_indices_are_rejected` stays at `Walk`, `#call_site_mutants_are_rejected` is rerun for its layers; the existing
      `a_doubling_term_exhausts_the_checks_walk_budget_instead_of_running_exponentially` moves with the file, term rechecked;
      `the_cycle_control_merges_two_lambdas_and_the_gate_declines_it` on
      `CYCLE = (lam (x) (let (apply (lam (f y) (f y))) (let (inc (lam (a) (add a 1))) (apply (lam (b) (apply inc b)) x))))`:
      the class of `apply`'s site is exactly `{inc, the (lam (b) ..)}` (if the builder inlines `apply`, pick a term whose
      reading merges and report it as a deviation), then `lowered_with(CYCLE, build)` and `gate_big` give `NotCovered(m)` with
      `m` naming the cycle; `a_nested_call_with_a_call_in_its_second_argument_is_paired` (a nested call `(f (g x) (h y))`
      whose second argument holds a closure call: hop and site ordinals agree with the lowering, `Accepted`);
      `a_class_that_holds_its_own_owner_is_paired` (a closure that calls itself through a parameter, `Accepted`; a mutant
      dropping the self position from its table is `Rejected(Pairing)`; if the builder cannot form one, say so);
      `a_dropped_table_member_is_rejected` gains per-site and two-member cases and the stage-2 control (spec): a mutant that
      empties or drops a member of a non-empty table is `Rejected(Pairing)`; `twice` (empty class) stays `Accepted`,
      `an_argument_into_an_empty_set_is_unobserved` pins what that leaves unobserved;
      `a_closure_inside_a_closure_is_acyclic_by_its_class` replaces `proof/tests/gate.rs#a_closure_cycle_is_not_covered`
      (same term, now `Accepted`; `proof/tests/gate.rs` loses the test, `gate_reach.rs` gains it);
      `a_closure_call_beside_a_text_slot_is_not_covered` (gate.rs:712, on `twice`) becomes
      `a_text_slot_beside_a_closure_call_is_rejected` in `gate_reach.rs`, still on `twice`: the shifted registry no longer
      equals `reach.positions.terms`, so `Rejected(Pairing)`; `build`'s `fast` clause `records[..entry_pos].all(is_some)`
      is then dead and goes, `fast` being `closures.is_some()`.
- [ ] In the reading commit (its answers need the reading): `SHAPES` (38) moves from `jit/flow_probe_tests.rs` to
      `gate_reach.rs` as `(name, src, Expect)`, `Expect` one of `Flat`, `Nested`, `Declined`, with
      `every_shape_has_its_answer` asserting `closures` per shape. The answers come from the new reading: first print old
      and new per shape from `the_term_level_check_agrees_with_the_irs_flow_rule`, decide each shape where they differ by
      hand with a one-line reason in the test, then delete that agreement test here.
- [ ] Fixtures: `golden_wat.rs` goldens' position numbers move (the gate's breadth-first numbering differs from the old
      LIFO `pending` order for sibling lambdas that hold lambdas; review that renumbering diff, no verdict moves);
      `gate_work_census` golden regenerated; `ir_fuzz` and the machine-level (`build_unchecked`) fixtures that never reach
      the gate use `by_width` (i1); `closures.rs` prove model
      terms, not the gate, and stay. `twice`, `iterate`, `inconsistent_arity_*` and the mutant fixtures built on `twice`
      keep their terms (h1), their verdicts with two exceptions: `gate_mutants.rs#a_twice_with_one_closure_call_is_rejected`
      (:461) moves `Walk` to `Rejected(Pairing)` (one `call_indirect` left against `sites[entry]`'s two): `build` now
      refuses the mutant, so its `forged_rejected` half (which unwraps `build`, :51-59) would panic; the test becomes
      one `check_frag(.., Layer::Pairing)` call (which tolerates the refusal; its only other `forged_rejected` use), and `gate.rs`'s text-slot test, above. Audited, the rest keep their layers:
      `an_argument_into_an_empty_set_is_unobserved` (`Accepted`), `modules.rs#call_site_mutants_are_rejected` (static
      `Call` sites only), `a_call_with_its_width_swapped..` (any `Rejected`/`NotCovered`), `gate.rs#a_dropped_closure_call_is_rejected_by_pairing`
      (already `Pairing`). One fixture changes for
      h1's consequence: `capturing.rs#record_and_push_closure_env_store_captures_in_one_order` has `g` as an entry
      parameter, so its two records sit in no table and the mutated store order would be `Accepted` as dead code; wrap the
      call so `g`'s class holds a lambda that calls its parameter (the records in a table, two stores in one `Pointer`
      record), never `by_width`. `gate.rs#an_ill_typed_unary_site_is_accepted_by_the_gate_and_declined_by_the_jit` is
      unchanged (hop 2's empty table answers `z` on both sides; `well_typed` declines it in the JIT).
- [ ] `run.ps1 ... cargo test -p tatic -j 4 --lib --no-fail-fast` passes with `verdicts_match` unchanged (a row that
      moves is a finding to report, not an edit to `VERDICTS`).
      `census_gate_work`'s quarter-of-the-cap assertion still holds.
- [ ] The independence test `the_width_check_shares_no_code_with_the_builder` moves to `gate_reach.rs` with its path
      `../gate/reach.rs`; its forbidden list keeps `compile`, `lower_wat`, `ir`, `used_as_bare_value` (the deleted
      `Flow`, `flow_widths_agree`, `unary` leave it: no tombstones) and its allowed list drops `closure_width` (deleted);
      `reach.rs` exports `Dispatch` from `tatic_wasm::machine`, which is not forbidden.
- [ ] `lower` returns `None` (never a panic) when `sites` has fewer entries than an owner's `call_indirect`s; the classless
      callers unwrap. Reading commit `compile: unshared positions, the gate's classes printed as the tables; gate:
      per-site classes by unification`, after `bash scripts/check/all.sh` (`--test compile_fuzz` may be red until Task 4);
      TOUR.md is edited in it (registry numbering, `Reach`, the cites at lines 37, 41, 108 and 145), `tour_check.sh` passing.
- [ ] Deletion commit (D4), once `build` reads `Reach::nest`: `jit/ir.rs` (`Flow`, `FnSlots`, `flow_widths_agree`,
      `unary`, its flow test `closures_of_two_widths_that_never_meet_are_accepted_and_ones_that_meet_are_declined`),
      `jit/flow_probe_tests.rs` (with its ignored printer), `jit.rs` (`mod flow_probe_tests`), `compile/tests.rs:776-786`,
      `specialise/tests.rs:279`, `jit/tests.rs:40,870`, comments in `compile.rs:16`, `lower_wat.rs:58,129` (its module docs on the shared table and `$ty{w}` went in Task 2); users of
      `.unary()` read `Reach::nest`. Docs naming a deleted symbol, in this commit: `docs/TOUR.md:83`
      (`ir.rs#Module::flow_widths_agree`), `docs/proven.md:289` (`CallIndirect`'s operand is a
      table), `PARKED.md`, "Closures of more than one arity in one module", items 1 to 4 and the "e1" text (their
      differential tests are gone and `any_args` is deleted). No guard: the drift removed is a second callee-flow
      implementation, which no grep can find (a name check would only be a tombstone); the closing report says so.
      `rg 'flow_widths_agree|widths\.rs|gate_widths|dynamic_set|closure_width|flow_probe'` over `docs`, `PARKED.md` and
      `crates` then prints only history (`docs/tier-cycle`, `docs/runs.md`, earlier specs and plans, this plan, the spec).
      `bash scripts/check/all.sh`. Commit `jit: delete the compiler's flow pass`.

### Task 4: Rewrite the `compile_fuzz.rs` guard

**Files:** `crates/tatic/tests/compile_fuzz.rs` (1136, allowlisted), `scripts/check/size_allowlist.txt` (max lowered).

- [ ] Run `a_branch_that_goes_wrong_off_the_samples_is_never_installed` printing the tally per host and kind; kind 3's
      counts (`(\g. (g a)+(g b)) (\x.\y. body)`: under f `build` declines a lambda reached at another arity, so these may
      be `not compiled`; the 133 installs came from the prototype) go in the doc comment as the spec's count of installs.
      If the tally shows installs, park a fuzz guard asserting installs above zero per host (trigger: a count that
      falls to zero), in `PARKED.md`, in this commit.
- [ ] Rewrite the outcome-class loop and its doc comment in place to assert agreement only (the old outcome was the cycle
      check declining a sound term), then lower the allowlist max (`size_check.sh`); it adds no lines, so no split.
- [ ] `cargo test -p tatic -j 4 --test compile_fuzz` passes, the over-application fuzz included (`kernel_verified_count > 0`,
      `universal_proof_count > 0` unchanged until stage 3). Commit `tests: the fuzz guard counts the outcomes of wrong-arity terms`.

### Task 5: Stage-2 end

- [ ] Full suite: `run.ps1 -Kind gate -Name cc-s2-suite -Affinity CFF -Command "cargo test -p tatic -p tatic-wasm -p church-bv
      -j 4 --no-fail-fast -- --test-threads 4"`; headline `0 failed` (the over-application fuzz states its bound, not
      `compiled_count == SEEDS`: each uncompiled seed is `Decline::TableCap`, at most 4 of 300; s1, 2026-12-05); `all.sh`.
- [ ] Replays over `2026-12-03-gatecov-census-fr/tests.tsv`, one after another, names `cc-base21` (the default, 2^21) and
      `cc-s2-replay23` (`TATIC_REPLAY_BUDGET=8388608`; no base at 2^23, so that line is absolute). The stage-2 verdict
      at 2^21 is derived from the 2^23 row: its verdict where `work` is at most 2^21, else `NotCovered` (inferred, so also
      run the census's first 20 rows at 2^21 once and compare them to the census verdicts: the tool is checked with it). Each is
      `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind bench -Name <name> -Affinity CFF -Command "cargo test -p tatic -j 4 --lib census_replay -- --ignored --test-threads 1"`
      with `TATIC_REPLAY_IN`/`TATIC_REPLAY_OUT` in the launching shell (paths with spaces: environment, never
      arguments). The base arm: a detached worktree at Task 2's replay commit outside `cargo-targets`, with
      `CARGO_TARGET_DIR` at `%LOCALAPPDATA%\cargo-targets\tatic-cc-base`, both deleted after. Compare per hash by `(hash, verdict, reason)`, work and bytes with
      `docs/runs/<date>/scripts/cc_compare.py` (header comment; the base replay, not the census, is the reference: 2
      census hashes carry both `Accepted` and `Rejected` rows from mutant tests). Pass: the 1058 keep `Accepted`, no
      exception; none of the 746 `call cycle` or `Rejected`; `Accepted` at 2^21 and 2^23 at least stage 0's 435 and 643 (p1's spike: all 746 at 2^23);
      the 1058's median wasm bytes and gate work at 2^21 within 1.2 times the base (p1's spike: 0.9; the spec's guess, set
      here; a miss is put to the user as a Decide). Any shortfall is listed by hash with its reason (the plan declines a
      lambda reached at another arity, which the spike's `solve` skipped) and goes to the user as a Decide before the docs
      commit. Count the terms f's unification cannot separate (still `call cycle`) for the option-e trigger.
- [ ] Docs (outcome only; the symbol-naming docs went with Task 3): the cleanup plan's RC1 gets the outcome (counts, run
      ids) and RC2 its hold line rechecked; the spec's "Measured facts" points at the new runs; spec front matter stays
      `active` until stage 3's plan exists. Commit `docs: stage 2 of callee classes, outcome`.
