---
status: active
---

# Capturing closures through the gate: env words as parameters, and the memory mirrored in the source

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. After v0.11, 31 of 40 census rows are `Accepted` and 9
`NotCovered` (`proof/tests/baseline.rs#VERDICTS`). Every row v0.12 moves captures a variable, and the gate models no
closure environment: an env word read in a `Params(k)` record is refused by `machine.rs#shape_check`, a `Pointer`
record's `$env` read, the heap and the scratch locals are `Ins::Raw` lines, and the source reading takes no captured
variable (`docs/tier-cycle/`, "What blocks the last NotCovered rows"). This spec is v0.12 (decision z1): one mechanism,
the closure environment as a modelled value, in two parts that share it (the build order, steps 0 to 4, is under
"Left to the builder"):

- env words are leading parameters of the record that reads them, on both sides;
- a record that is allocated is allocated, stored and read by modelled instructions on both sides, the source
  threading the same abstract memory as the machine (decisions d1, s1).

When step 3 closes, the three rows below move from `NotCovered` to `Accepted` and the census reads 34 `Accepted`, 6
`NotCovered`, none `Rejected` (33 / 7 if `oversized` measures at or over the cap, a stop for the user, D8). The two
`over_application` rows install today through the `kernel_verify` fallback (`jit.rs#prove_install`); they then install
on the gate's proof. Their `Accepted` is proved over an arbitrary abstract memory, `Mem` with `al`, `nx`, `ld`, `st`
as uninterpreted operators and no law tying a load to an earlier store (D3), so the proof never uses the concrete heap.
That the source's loads answer the captured values, as the term does, is the layout argument (Trusted base): it holds
in wasm's instance, where a load reads the last store to its cell. `jit.rs#verify`'s samples still run first on every
install. Step 4 lifts the last refusal of
a direct call into a `Pointer` record (y2); no census row needs it.

## Which rows, checked against their code

| row | term | its code, as the proof walks it after step 2 | what refuses it today |
|---|---|---|---|
| `oversized_source_with_a_shrinking_step` | `\n. (\x. n) BIG`, BIG a closed lambda over a balanced sum of `MAX_NODES` literals (`testing/test_corpus.rs`) | `$c0` is `\x. n`, `Direct` of width 2: body `local.get 0` (today `Params(1)`, `local.get $e0`). The entry pushes `n`, then BIG's packed word (empty env), then `call $c0`. BIG's record is a `Pointer` record no one calls | the env parameter `$e0`; the source reading of an open callee |
| `over_application_if_between_closures` | `(\a b. if 0 < a then (\c. a + b + c) else (\c. a - b + c)) 10 3 100` (`support/samples.rs`) | `$c0` (two parameters) allocates 16 bytes in each arm into a scratch slot, stores `b` at +0 and `a` at +8, answers the packed word of `$c1` or `$c2`; `$c1`, `$c2` (`Pointer`, width 2) load +8 and +0 through slot 0; the entry calls `$c0` once, `local.set S`, then the env half, `100` and `wrap(S)` into `call_indirect (type $ty2)` over {c1, c2}. Today's golden (`crates/tatic/tests/golden/over_application_if_between_closures.wat`) calls `$c0` twice and dispatches through `$ty1`; it changes at step 1 (x1) and step 2 (D6) | the heap, the scratch locals, the `$env` read (all `Raw`); the source reading of a capturing closure value |
| `over_application_if_between_closures_of_params` | `\p q r. (...) p q r` | the same records; the entry passes its parameters, so the `If` on `0 < p` stays a choice | as the row above |

`oversized` needs no memory: its env word is a parameter of a direct call. It is the additive first row; its cost is in
D8. The two `over_application` rows need everything: the memory rows, scratch slots, `$env` as a slot, and the source
reading of a capturing closure value.

## Goals, non-goals, anti-goals

- Goal: the three rows `Accepted`, and every other row keeps its verdict kind (`verdicts_match` pins kinds only). A
  `NotCovered` row's message may move as `Raw` lines go and its first refusal shifts, e.g.
  `calls_a_capturing_closure_picked_by_if` to its non-tail `If` (pinned, Checks) and the two PAP rows (inference: to
  the wrapper or mixed arity); each step lists the messages that moved.
- Goal: one reading of a captured variable for both env kinds (a leading parameter, or a load through the leading
  `$env` parameter), and one copy of the memory semantics and of the source reading, used by the machine, the source
  and the tests (u1).
- Goal: no `Ins::Raw` for env reads, scratch locals, allocation, stores or loads in the lowering's instruction lists
  (`jit/lower_wat.rs`), gated or not. The fixed functions in `jit/lower_wat/templates.rs` (the allocator, the
  partial-application wrapper, the curried stage chains) stay text by decision.
- Goal (step 4, y2): a direct call into a `Pointer` record is read by the source, its env word a leading argument.
- Non-goal: a non-tail `If` (decision g1; `PARKED.md`, "A non-tail `If` in the source reading"). This keeps
  `calls_a_capturing_closure_picked_by_if` `NotCovered`.
- Non-goal: the partial-application wrapper, mixed arity, linked records, the curried reading (the PAP and curried
  rows). Their scratch locals do become rows, since the slot allocator is shared, but the rows stay `NotCovered`: the
  source reading refuses them first.
- Non-goal: an allocation pointer in the model (s1). The theorem holds from any allocation state; the host's reset
  (`jit.rs#invoke`, `hp.set(0)`) is a resource device, outside the proof.
- Anti-goal: a memory relation between two different memories (cell hypotheses, footprints, frames). The source shares
  the machine's memory, so no relation is needed (D5).
- Anti-goal: per-row or per-kind branches in the walk. Both kinds of record become plain records with a leading prefix.

## Design

### D1. A record's env words are its leading frame slots (f1, x1, y3)

Searched: `Entry.arity` kept as the source's count beside a `slots()` accessor for the width (about nine trusted
readers, `Ctxt::new`, `Ctxt::g`, `widen`, `shape_check`, `proof_open`, `closed`, the call rule, `print_func`, and two test
helpers, would move to `slots()`, and a record would carry three numbers: rejected); the width as `arity` with a
`lead()` and the dynamic sets keyed by closure arity (f1's first reading: five trusted places re-encode "the env word
leads a closure call", and `arity - lead()` underflows on a malformed `Pointer` record of width 0: replaced by x1);
`Params(k)`'s `k` kept (y3, verified below: removed); dropping `EnvAccess` (dispatch needs the `Pointer` flag and the
printer needs slot 0's `i32` type: kept as `Direct | Pointer`); slot 0 as an `i64` with an all-`i64` `$ty{w}` family,
dropping the `Pointer` flag from dispatch (wasm's type check is then no longer what keeps a `Direct` record out of
`call_indirect`, so every same-width `Direct` record, `$c0` among them, joins every dynamic set and adds its law to
every closure-calling record's proof: rejected); `$env` in a slot past the parameters (a3's change; it broke
two `sim` tests on the padding rule and matches neither wasm's local numbering nor `call_indirect`'s stack order:
rejected); `$env` as a separate machine argument (one more binder per law and a second source parameter kind:
rejected); a `Call` that drops the env word (y1's parked fix: superseded, the word is no longer dropped); keeping y1's
`shape_check` refusal (its reason, "`Call` pops one word too few", is gone once the width counts the env word: removed);
a unary closure call's width 2 as a constant shared by the gate and the lowering (the gate shares no code with the
lowering; one count-to-width function per side names the fact without the literal: rejected); a width-0 refusal in
`shape_check` (the pairing already refuses such a record, below: not added).
Removed: the env special case in `call_indirect`'s unpack, `Params(k)`'s `k` and its `shape_check` refusal, y1's
refusal, `PARKED.md`, "Dead env pushes before a loop-form `br`", and at step 4 `parse`'s refusal and `PARKED.md`,
"Direct calls into `Pointer` records".

y3's check: after step 1 no reader needs `k`. The lowering builds a record in `lower_wat.rs#Lowering::function` from an
`ir::Func`, whose `env_len` (`captures.len()`) is the env count; `FnCx` carries that count (`env_len` for a direct
record, 1 for a `Pointer` one), read at three sites: `SelfCall`'s env pushes (today the `Params(env_len)` loop),
`read`'s env reads (slot k, or a load through slot 0), and `read`'s parameter reads (`Read::Param(li)` at slot
env + li, today li). `function` sets `Entry.arity` and `loop_form`'s `rev_slots` to the width, `f.arity` + the count.
`print_func` reads only whether the record is `Pointer` (slot 0's type, D7); `shape_check`'s `Params(k >= 1)` refusal
goes; the gate (`nested`, `build`'s arities) tests only `== Pointer`. Every `Params(` site, from a grep of `crates/` on
2026-11-15, and what step 1 does with it:

- production: `machine.rs#EnvAccess` (the variant) and `#shape_check` (the refusal, deleted); `print.rs#print_func`'s
  `$e{i}` loop (deleted); `lower_wat.rs`'s entry (`Params(0)`), `function`'s choice (`Params(f.env_len)`), the
  `SelfCall` loop and `read`'s `Params(_)` arm (all to `Direct` and the count in `FnCx`);
- 16 `Params(0)` in tests (`machine/sim/tests.rs` 11, `machine/loop_tests.rs` 1, `jit/tail_rule_tests.rs` 2,
  `proof/tests/loop_form.rs` 1, `proof/tests/toy_table.rs` 1): renamed `Direct`;
- three `Params(1)` in tests, each kept with a new subject rather than deleted, since its subject (a record with an env
  parameter) still exists as a `Direct` record of greater width: `proof/tests/gate.rs#a_record_with_an_env_parameter_is_rejected_by_the_shape_check`
  becomes an acceptance test (Checks), `print.rs#call_prints_by_the_tail_rule`'s entry becomes `Direct` of width 3,
  and `lower_wat.rs#a_directly_called_capturing_combinator_takes_its_captures_as_parameters` asserts `Direct`, width 2.

  The step-1 commit ends with `grep -rn "Params(" crates/` empty.

The design. Below, *width* is a record's word count, the field `Entry.arity` (renamed `width` by O2, step 1's first commit; this spec uses the old name),
and *a* or *arity* alone is the source's parameter count.

- `Entry.arity` is the record's width, the words it pops: its env words, then the source's a parameters (f1).
  `EnvAccess` is `Direct | Pointer`. A record's env-word count is not stated on it: the registry pairing checks the
  width against the term, `a + |free_vars|` for a `Direct` record and `a + 1` for a `Pointer` one
  (`proof/gate.rs#pairing`, replacing its `peel` arity check). A `Pointer` record's `$env` is slot 0.
- Frame slot i is wasm local i. Source functions take width parameters, env words first, so `G.m` and the
  call rule's `mc` stay `entry.arity`, and the width readers (`statement.rs`'s `Ctxt::new`, `Ctxt::g`, `widen`;
  `shape_check`'s `arities`; `sim.rs`'s `proof_open`, `closed` and call rule; `testing/ins_mutate.rs`,
  `proof/tests/loop_form.rs#call_form`) do not change.
- `CallIndirect(w)`'s operand is the width (x1): the env word plus the arguments. It pops the index, then w words into
  slots 0..w, the env word deepest as wasm's stack has it. `dynamic_set` keys on `e.arity == w` for a `Pointer` record,
  so `dynamic_set`, `dynamic_sets` (its `widest` is the widest record, which is now the right bound), `callees`,
  `SEnv::call_dyn` (`dynamic.get(args.len())`, the env word among the arguments), `widen` (the operand is the callee
  frame's width) and `prog.rs#interp`'s dispatch lookup do not change. The trusted machine has no `lead()` and computes
  no difference, so it has no underflow to guard: a width-0 `Pointer` record with a source fails `pairing`'s width
  check (a + 1 >= 1), one without a source is `NotCovered`, and a `CallIndirect(0)` pops only the index and reaches
  only width-0 records. No refusal is added for either. What changes in it: `shape` pops w + 1 (today a + 2), `prog.rs#seq`'s
  `CallIndirect` arm types w + 1 words, and `unpack_indirect`'s env drop goes: it splits off the index and runs
  `unpack` at w.
- The conversion from argument count to width lives outside the trusted machine, in one function on each side (no
  literal 2 anywhere; today's literal 1 sits at the same three gate and lowering sites). The lowering: one helper,
  argument count + 1, used by both emits (`CallIndirect` in `CallUnknown` at `args.len()`, in `dynamic_apply` at its one
  argument). The gate: one `fn` in `proof/gate.rs`, used by `closure_call_arities` at its two insert sites (`VarCall`
  and over-application), by `call_arities`' nested case (the width of a one-argument call) and by `nested`'s comparison
  of `Pointer` records; `build`'s arity set needs no change (until step 2 deletes it, `nested`'s `MAX_NEST` clause
  compares the width against `MAX_NEST` through the same `fn`). The gate shares no code with the lowering, so a drift
  between the two functions is a refusal or `NotCovered` (a wrong lowering operand pops other words than were pushed; a
  wrong gate width un-nests the module or splits its width set), not an `Accepted`. The type family is named by width in `lower_wat.rs`'s scaffold (`$ty{w}` declares `(param i32)`, then a
  `(param i64)` for each of `1..w`, with no subtraction), so `print.rs` prints `call_indirect (type $ty{w})` unchanged. The
  step-1 commit greps `ty1`, `tyK` and `$ty{` and fixes every doc that reads the family by closure arity (known:
  `lower_wat.rs`'s module doc on the curried fallback and the scaffold's comment, `templates.rs`'s stage-chain doc,
  `machine.rs`'s `CallIndirect` and `dynamic_set` docs, `print.rs`'s `call_indirect` test doc).
- The `Pointer` flag stays trusted dispatch semantics. A `Direct` record of one capture and one parameter has width 2,
  like a `Pointer` record of closure arity 1, but its wasm type is `(i64, i64)`, not `$ty2 (i32, i64)`, so a
  `call_indirect` into it traps. `dynamic_set` keeps it out.
- `call` pops the callee's width.
- `shape_check`'s y1 refusal of a direct `Call` into a `Pointer` record goes (step 1): that `Call` now pops the env word
  with the rest. Who refuses what (`build` runs the source reading before the shape check):

  | case | today | after step 1 | after step 4 |
  |---|---|---|---|
  | direct call, closed `Pointer` callee | `shape_check` refuses (y1, `Rejected`; `prove_install` installs nothing) | `parse` refuses (`NotCovered`; `kernel_verify` may install it) | read (D4) |
  | direct call, capturing `Pointer` callee | `parse` refuses (not closed) | `parse`, as today | read (D4) |
  | non-tail self call of a `Pointer` record | `shape_check` refuses (y1) | machine layer only: it passes its env word; no term reaches it, since `parse` reads no `Rec` closure value (`Shape::Combinator { is_rec: false }`), so its test is a hand-built record (Checks) | as step 1 |

  The move from `Rejected(Shape)` to `NotCovered` changes installs: a term with a correct closed `Pointer` callee now
  falls back to `kernel_verify`. No `VERDICTS` row is `Rejected` today; the sweep lists any `BASELINE` `installs` flip.
  A lowering drift that marks a record `Pointer` wrongly is then a `NotCovered` fallback rather than a loud `Rejected`.
- A self call, tail or not, passes its env words as ordinary leading arguments (`SelfCall` already pushes them), and the
  loop form sets all width slots: `loop_form` takes a slot list, and the lowering passes `rev_slots` of the width (today
  of `f.arity`). The env pushes before `br` stop being dead. The cost is one `local.set` per env word per iteration in a
  capturing loop.
- Env reads become `local.get` rows (operand k in a `Direct` record, 0 for `$env`) in `lower_wat.rs#read` and
  `SelfCall`, and a parameter read `Read::Param(li)` becomes slot `env + li` (today slot li). So every `Pointer`
  record's body moves, not only capturing records'.

### D2. Scratch slots past the parameters (e1, v1)

Searched: `Entry.scratch` as a field (a second statement of what the code says, read only by the bound, `widen`, the
printer and the induction, all of which can derive it: removed); dropping the `gets` bound (a body naming a huge slot
would widen every frame before the work cap stops the build: kept, rebased); a constant bound (a second limit beside
`MAX_GATE_WORK`: rejected); zeroing every scratch slot before a `br` in `loop_form` (a proof-motivated duty on the
lowering and per-iteration rows in the walk: v1's fallback, below); the law quantifying every scratch slot (a4: one
binder per slot in every law of a closure-calling record, in the trusted statement: not taken, v1 is the
proof-internal form and a4 could replace it later); v1's pads on every record with scratch slots, as decided (only a
`Br` reaches a self call with a dirty frame: pads only where the code holds a `Br`, the refinement
O3 took); a model whose `Br` clears scratch plus def-before-use in
`shape_check` (a dataflow rule in the trusted check and a model change); `NotCovered` for a record with scratch slots
and a `Br` (a stopgap that turns six `Accepted` loops `NotCovered`: removed); `local.tee` as its own row (it is `set`
then `get`: removed); a typed pool of `i32` and `i64` slots (a slot-type enum and typed free lists to save one `extend`
and n `wrap`s per record of n captures: removed). Removed: the four unconditional locals, `$envtmp`, `$papenv` and
`local.tee` as text in `lower_wat.rs`, the walk's padding-zero check, `PARKED.md`, "Scratch locals (`local.set` past
the parameters)".

Scratch locals are frame slots past the width (decision e1), each an `i64`. `Entry` gains `locals()`, derived
from its code: the max of the width and 1 + the largest slot a `local.get` or `local.set` row names. No field states it.
So every scratch access must be a row: a slot named only in a `Raw` line would be missed by `locals()`, left out of the
header (wasm then rejects the module) and out of v1's pads.

- One allocator in the lowering's function context hands out slots with stack discipline (take, use, release). Every
  current scratch user in `lower_wat.rs` goes through it: `push_closure_env`'s `$envtmp`, `pap_env`'s `$papenv`,
  `dynamic_apply`'s `local.tee` and `$envtmp`, `emit_wrapping_div`'s `$diva` and `$divb`, and the head slot of D6. The
  curried stage chains (`templates.rs#emit_curried_stages`) declare their own `$envtmp` in their own text and do not
  change. A `local.tee` becomes `local.set` then `local.get`. The `i32` values `$envtmp` holds today are kept extended:
  a record's address is `extend`ed once, right after `call $alloc`, before its `local.set`; each store `wrap`s it for
  its address; and the record's value is the slot itself, the `i64` word (D4's `Record`). So `pack` and `pap_env` lose
  their `extend`, an empty env is `i64.const 0`, and a direct call into a `Pointer` callee adds a `wrap` for its `i32`
  slot 0. `dynamic_apply` keeps the raw word and wraps it at the read. `emit_wrapping_div` takes the function context
  for the allocator, and all five of its slot accesses become rows: `local.set` (for `$divb`), the `local.tee` (for
  `$diva`) as `local.set` then `local.get`, the condition's `local.get` of `$divb`, and the else arm's two
  `local.get`s. Div's arithmetic (`i64.eq`, `i32.and`, `i64.div_s`) stays `Raw` (`PARKED.md`, "Div as a partial row"),
  so a record that divides stays `NotCovered` by the fast guard; its slots still count in `locals()` and the header.
- The header declares slots `width .. locals()` as locals (D7). The four locals `print_func` declares unconditionally go.
- `shape_check`'s `gets` bound moves from the width to the width plus the body's instruction count (at any depth): every
  allocator slot is set by an instruction, so a lowered body never names a slot past it, and the frame width, hence the
  statement's size, stays linear in the code. `widen` is the max over records of `locals()` and over `CallIndirect(w)`
  of w.
- A restart passes the scratch slots to the induction hypothesis (v1), in untrusted `sim.rs`: the motive, `hz` and the
  step of `proof_open` nest a telescope of p `V` binders inside `g.binders`' callbacks, the motive's frame is
  `frame(ya ++ pad)`, and `gn` is applied at the zeros, so the law the statement states (`frame(a..)`, zero past the
  parameters) is unchanged. The rule, stated once, is O3's answer: v1 as decided sets p = `locals()` - width on every
  record; this spec's refinement, taken in O3, sets it only where the record's code
  holds a `Br` (at any depth, `visit_ins`), else 0. The refinement's reason: only a `Br` continues with the current
  frame (`restart`), so only there can a scratch slot be nonzero at a self call; a non-tail self call and every callee
  call get their frame from `prog.rs#unpack`, which zero-pads. Under it a loopless record keeps wasm's zero scratch and
  pays nothing for v1, `$c0` included; under the literal rule every record with scratch slots (every closure-calling
  record, through D6's head slot) gets pads, and step 0's spike measures that extra on the `$c0`-shaped record (one
  scratch slot, no `Br`). The steps, Risks and D8 hold under either answer; where a sentence differs it names O3.
  `CallRule`
  gains a pad count (p for the entry's own rule, 0 for a callee) and the rule applies the law to `slots[mc..mc + pad]`
  after the arguments, at zeros except at a `Br`; one rule with a parameter, not a branch. The call rule's padding-zero
  check goes: with p = 0 every frame it would check comes from `unpack`, and in a looping record the slots at or past
  `locals()` are never written, so the check is always true, and the kernel's conversion at the law application is the
  judge either way. In a padded record the proof no longer assumes a scratch slot is 0 at entry: a body that reads one
  before writing it reads a pad binder, which the source side never has, so the walk rejects it. In a record without
  pads such a read is wasm's 0. `proof/tests/modules.rs#a_padding_slot_read_is_rejected` (a loopless callee reading
  `local.get 1`) moves from `Layer::Shape` to the walk, where the machine's `0 + 1` meets the source's `x + 1`.
- Without v1 (or its fallback) the walk would reject every `Accepted` loop whose body makes a closure call, since under
  D6 that call's head slot holds the head at the `br`: `iterate`, `closure_typed_loop_carried_parameter_loop`,
  `inconsistent_arity_loop_carried_parameter_loop` and `tail_recursive_loop_with_if_between_closures_self_call_arg`
  (goldens), and, from their terms, `inconsistent_arity_iterate` and `iterate_creating_a_closure_over_g` (inference: no
  golden). The other loop goldens make no closure call in a looping function or gate their specialised form;
  `VERDICTS` pins every loop row, so the list is checked.
- Fallback (v1): if step 0's spike shows the pad binders over the cap or the kernel rejecting the motive, `loop_form`
  sets every slot `width .. locals()` of the rewritten code to 0 (`const 0`, `local.set`) before each `br`, and the
  padding-zero check stays. It is additive: the zeroing is deleted if v1 lands later. If the spike passes but step 2's
  full v1 puts one of the six loops over the cap or is refused by the kernel, step 2 stops and brings the fallback to
  the user; it is not taken silently.

Sites beyond the above: `print_func`'s header; the hand-written headers in `jit/tail_rule_tests.rs` and
`print.rs#call_prints_by_the_tail_rule`; `testing/ins_mutate.rs#arg_ranges`. It takes each argument as the shortest
suffix that leaves one more word and assumes every instruction pushes one (`need += pops - 1`). Once `local.set` (and
at step 3 `store`) rows sit inside an argument, the shortest suffix ends inside it: for D6's
`node(callee); local.set S; local.get S; ..; call_indirect` it stops after the `local.set`, and for a `Record` at its
final `local.get S`, so a mutant would cut the argument in the middle. From step 2 an argument is the whole sequence
that evaluates it: scanning back from where argument i + 1 starts (from the call, for the last), argument i is the shortest suffix
whose net push is one word, extended back over a zero-push row (`local.set`, `store`) just before it together with the words that feed
it, so a zero-push row joins the argument that follows it, as the lowering emits it; each instruction counts pushes minus pops (the
earlier wording, "the earliest point from which the stack never again holds fewer than b + i words", split
`a; b; add; c` wrongly, found by the plan's review). Its test is in Checks (step 2).

### D3. The memory: one abstract carrier (s1, w1)

Searched: an allocation pointer `hp` beside a heap (withdrawn c1's form, decided against by s1: it needed the
`(hp, heap)` pair, an adder on an open `hp`, a fixed-`hp` path in `G::binders`, a `sim.rs#prove` wrapper, a
`needs_hp_reset` tie in `build`, and an entry-versus-callee split with its own guard, none built); `al` and `nx` merged
into one `Mem -> V -> V x Mem` binder (an opaque pair: the walk meets `sigrec` stuck on it, with different
continuations on each side, and `sim_step` has no rule for a stuck eliminator: kept split); a concrete `V -> V` heap with
a word select (a select circuit and address equality in the trusted meanings, for a read-after-write no row's walk
uses: rejected); a3's CPS heap (comparing continuations stuck on a bound heap needs function extensionality, which the
kernel lacks: rejected); the allocation pointer as a reserved cell (an adder on an open loaded word and an address
convention the model asserts nothing about: rejected); three memory classes, one per row (alloc and load then differ
only in their operator, as `add` and `sub` do: removed by w1); `Unary` folded into `Mem11` (same stack effect; `wrap`
and `extend` as memory rows whose operator ignores `Mem`, one class and one constructor fewer, `ctor_list` 10: deferred,
since every `wrap` and `extend` site, every closure value and call, would gain a pair and five mark applications,
unmeasured; re-tested against step 0's measurement); one `Class::Mem` with a tag (a constructor fixes one
stack effect: rejected); `Class::takes_operand`, per class or per row (derived from the line instead: removed by w1); a
fused `mkrec n` row (moves offsets and store order into a trusted template: rejected); the offset added to the address
(address arithmetic in the trusted model: removed); the operand as a cell index the row scales by 8 (a stride written
twice in the trusted table, in the line and the meaning, that the walk cannot check, since both sides apply the same
row: removed, the operand is the byte offset); a memory-only builder beside per-class row application on each
side (the `Word` guard written in `cps`'s `Prim`, its `Apply` and `interp`'s `binop`, and a class switch in `cps`'s
`Op`: removed, one builder for every class). Removed: today's opaque CPS `Mem`, `Class::takes_operand`, the inline
guards.

The statement quantifies one abstract carrier and four operations, after `N gn R z` in `statement.rs#head_tys`:

- `Mem : Sort0`; `al : Mem -> V -> V`, the address of a fresh block of a size; `nx : Mem -> V -> Mem`, the memory after
  that allocation; `ld : Mem -> V -> V -> V` (memory, address, offset); `st : Mem -> V -> V -> V -> Mem` (memory,
  address, offset, value).
- `Machine::mem` stops building the CPS type `V -> (V -> R) -> R` and reads the `Mem` mark, held beside `r` in
  `statement.rs#Ctxt`, `MeaningEnv` and the walker (`sim.rs`'s `Sim`); every `w.mem` site passes it (9 in
  `statement.rs`, 7 in `prog.rs`, 1 in `sim.rs#cont_rel_walk`, and the tests in `machine.rs`, `machine/loop_tests.rs`
  and `machine/sim/tests.rs` that build a memory). Every telescope that states the head moves with `head_tys`:
  `statement.rs#statement_in`'s `!quantify_fuel` branch builds `R z` itself and gains the five binders after `z`, and
  `machine.rs`'s test telescope (`w.mem(c, x[1])`) is rebuilt. The step-0 grep for `.mem(`, `head_tys` and `x[4..]`
  is the authority; this list is what it found on 2026-11-15.
- The types that change with it: through `Machine::mem`, every type built with it keeps its shape and reads the mark
  (`G::ret_m`, `G::hm`, `G::tm`, `G::rel_ty`, `Machine::g`); the source side gains the memory (`G::ret_s`, `G::hs`,
  `G::ts`, `G::bs`, D5's table); `head_tys` gains the five binders. The constructor types do not take the mark: a memory
  row's meaning is closed over the memory (`\Mem al nx ld st. ..`, the table below), so its constructor's operator
  argument is `Pi Mem:Sort0. (Mem -> V -> V) -> (Mem -> V -> Mem) -> (Mem -> V -> V -> V) -> (Mem -> V -> V -> V -> Mem)
  -> V^p -> Mem -> V^q x Mem`, in `Sort1` as `operand_ty`'s `Pi R:Sort0` already is, under `ctor_ty`'s `Pi A:Sort2`
  (the kernel's `Pi` takes the max of its sorts, `crates/tatic-kernel/src/check.rs`). So `ctor_ty`, `prog_ty` and `code_ty`
  stay closed, `ctor_list`'s 9 existing constructor types do not change and 2 join, and interp applies the meaning to
  the marks. `machine.rs#call_constructor_types_with_sort_binders` infers a program over the whole constructor
  telescope at `Cx::default()`, so it is the step-0 kernel typing check of the two new constructor types, before any
  law or walk uses them.

Reasons: the walk never decides an address (both sides build the same `al`, `nx`, `ld`, `st` terms in the same order,
D5, so every comparison is syntactic); the statement holds for every carrier and operations, so wasm's memory with
`$alloc` is an instance from any allocation state; no circuit joins the trusted meanings; and `nx mu n` is an atom, so
an allocation under an open memory builds no adder. No target row needs read-after-write in the walk: after every call
`cont_rel_walk` binds a fresh memory, `$c0` only stores, and `$c1`, `$c2` only load from their input memory. Other
records may build an `ld` over an `st` term (step 3's store-order test does on purpose: its second capture's load reads
the memory after the first store); that is sound and still syntactic, since `ld` and `st` are opaque binders that both
sides apply to the same terms in the same order, and the walk never reduces one through the other.

Three rows join the table (`ops.rs`, `wasm.rs#table`), in two classes keyed by (stack effect, operator type) (w1):

| row | class | line | pops | pushes | operand | meaning, under `\Mem al nx ld st` |
|---|---|---|---|---|---|---|
| `alloc` | `Mem11` | `call $alloc` | size | address | none | `\n mu. (al mu n, nx mu n)` |
| `load` | `Mem11` | `i64.load offset=k` | address | word | k, bytes | `\a mu. (ld mu a k, mu)` |
| `store` | `Mem20` | `i64.store offset=k` | address, value | nothing | k, bytes | `\a v mu. st mu a k v` |

- One operator type, `V^p -> Mem -> V^q x Mem` (just `Mem` when q = 0). One row-application builder in `machine/` is
  the only place a row is applied to popped words: parametrised by the class's pops and push, it applies the operator
  to the words (and, for a memory class, first to the `Mem`, `al`, `nx`, `ld`, `st` marks, which `MeaningEnv` gains,
  and last to the memory), and for a `Word` row wraps the result in the domain guard `choose(dom x y, k(op x y), z)`,
  written once; a `Bit` row's result is the bit `If` chooses on (`Class::push` is `K::B`). `prog.rs#interp`'s `binop`,
  `cmp` and `un` bodies and the memory constructors call it, and so does the source's `cps`, in its one `Op` arm, which
  also builds an `If`'s condition (D4). It lands right after the u1 move as its own commit for the existing classes
  (the source's `Prim` guard, `If`'s comparator and `Apply`'s `shr_u` guard go through it; term construction order may
  change, so its gate-work delta is reported), and step 0 adds the memory classes to it. `ctor_list` goes from 9 to 11 constructors
  (`Ctor::Leaf(Class)`, one per class), each typed by its operator as `Unary`'s is; `ctor_ty`, `interp` and
  `Class::pops`/`push` gain the two classes. The meaning returns a constructor pair, so its projections reduce; only an
  opaque pair binder would leave them stuck.
- Offsets are row operands in bytes, as `local.get`'s slot is an operand, so the printed line is the lowering's line,
  and the meaning passes k to `ld`/`st` unscaled as its own literal word. The table knows no cell size: the lowering
  (`slot * WORD_BYTES`) and the source reading (`8j`, D4) each supply capture j's offset, and the walk compares them as
  terms, so a layout constant that differs between the two sides is a different `ld`/`st` term and `Rejected`. `i32.const` (already a row) replaces the `Raw` size literal before
  `call $alloc`.
- The operand rule moves off the class (w1): `shape_check` refuses a nonzero operand on a row whose `line(k) == line(0)`
  (`add`, `alloc`), and `Class::takes_operand` goes. It lands in step 0, its own commit, before the memory classes
  exist (`takes_operand` cannot answer for `Mem11`, whose `load` takes an operand and `alloc` does not). On the 17
  current rows the two rules agree: the four rows whose line reads the operand (`const`, `local.get`, `local.set`,
  `i32.const`) are exactly the `Const` and `Set` rows, and every other row's line is fixed text (`ops.rs`'s row macros).
  A table test pins that set at step 0 and checks the rule against each row's meaning, at a frame width of at least 2
  (so `local.get 1` does not assert); step 3 adds `load` and `store` (take one) and `alloc` (refused). The rule is
  hygiene (one spelling per behaviour), not soundness. On the memory rows: `load`'s and `store`'s operand is the byte offset, and any offset
  passes the shape check (an offset no capture sits at is a different `ld`/`st` term from the source's, so the walk
  rejects it); `alloc` has no operand, and a nonzero one is refused by the rule (step 3's mutant).
- Con (w1): `load`'s meaning returns the memory, so its type no longer limits it to reading; a wrong `load` meaning
  could write memory and the type check would not object. The table is trusted text either way.

### D4. The source reading of captures, records and closure values (d1, u1, y2)

Searched: captures read as values passed alongside (the source would not see the memory, and relating `ld mu env 8j` to
a value is the open "heap relation for callees", `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`: rejected by
d1); a separate `Src::Closure` node (it is `Op`s, `Record` and a literal: removed); `Unary`, `Load` and `Store` nodes
beside `Prim` (one `Op` covers them: removed); a separate capture node per env kind (`Param(j)` and a load are existing
shapes: removed); the test copy of `Src`/`cps` kept and given the memory (a third place the store order must agree:
removed by u1); `parse` moved into `tatic-wasm` too (it needs `classify`, `peel`, `free_vars` and the term store:
rejected); `source_fn`'s row list extended by the new rows (a second statement of which rows a reading needs: removed);
`Record` answering the address `wrap`ped, with `extend` in the closure value and `pap_env` (an `extend(wrap(..))` per
closure made under a law: removed, D2); `pairing` checking `Params(k)`'s `k` against the capture count (`k` is gone, y3;
the width check covers it); `Reading` computing the width itself (a second statement of `pairing`'s formula: removed,
`Reading` takes the record's width once `pairing`'s width check has passed, below); all of `pairing` moved before the
`source_fn` loop (its callee comparison would then fire before `shape_check`, moving the wrong-callee-index mutants from
`Layer::Shape` to `Layer::Pairing`: rejected, only the width check moves); `If` keeping its own comparator (a row name
and two operands: a second row-application arm in `cps` and a second row lookup in `parse`: removed, its condition is
an `Op` of a `Bit` row); a general `Let` node subsuming `Record`
and `Apply`'s head-once (stores produce no value, so `Let` also needs a sequence node and a variable node, more
concepts than the one `Record` it removes: rejected); a `Pointer` callee's direct call kept refused (y2 lifts it at
step 4); y2 folded into step 3 (`parse`'s refusal and its step-1 test rewrite live through steps 1 and 2 either way,
since `Record` exists only from step 3, so folding removes only step 3's own interim state: kept as step 4).

One reader (u1): `Src`, `cps`, `cps_args`, `row_term`, `apply` and a constructor `(Machine, Src) -> Box<SrcFn>` move
verbatim to a new trusted module `tatic-wasm`'s `machine/source.rs`, beside `SEnv`; `parse`, `Reading` and `source_fn`
stay in `proof/gate.rs`. `Src` derives `Clone` and `Debug` (the tests clone it). `machine/sim/tests.rs` then builds the
real `Src` and loses its copy (`Src`, `cps`, `cps_list`, `site`, `apply`, `Dispatch`, and the six wrapper closures);
its `SelfCall` and `Callee` become `Call(None, ..)` and `Call(Some(p), ..)`, and `ApplyOnce` and `ApplyStatic` become
machine-side mutants. Until D4's `Op` lands, the hand-written mutant sources (`unary_source`, `unary_plain`,
`unary_guarded`, `wrong_guard`) stay `SrcFn` closures.

Captures: a record's captures are `jit::shape::free_vars` of its body (a sorted `Vec<u32>`, as `compile.rs#build_env`
lays them out), called from the gate rather than restated. Each element is a variable of the defining scope
(`free_vars` subtracts the capture base: the arity, or arity + 1 under `Rec`). The contract, as `compile.rs#build_read`
has it:

- inside the record, `Var(v)` with v at or past the capture base is capture j, where j is the rank of `v - base` in
  `free_vars`;
- where the record is called directly or its closure is made, capture j's value is the caller's `read_var(fv_j)`.

Example with a gap: in `\p q r. (\x. x + p + r) 1` the lambda's body sees r as `Var(1)` and p as `Var(3)`; `free_vars`
is `[0, 2]`, so capture 0 is r (the caller's `Var(0)`), capture 1 is p (the caller's `Var(2)`), and q is skipped.
`free_vars` order is the one source of slot order on both sides (the lowering's env list is `build_env(free_vars)`); a
drift between them is a false `Rejected` at the walk, not an `Accepted`, and step 3's store-order test pins it.

Source nodes: `Op(row, operand, args)` replaces `Prim` and covers every row application. `cps` has one `Op` arm, which
evaluates the arguments left to right and hands them, with the memory, to D3's builder; the builder, not `cps`, knows
that a `Word` row is guarded and a memory row threads the memory. Every `Op` is built through one fallible constructor that looks
its row up and checks its class, as `parse`'s `Prim` and `If` sites do today; `Apply` checks `shr_u` and `wrap` the same
way. A missing row is `None`, so `NotCovered` (how a row is held, and whether `Src` becomes opaque, is O1). `If` becomes
`If(cond, then, else)`, its condition an `Op` whose constructor requires a `Bit` row (today's check in `parse`), so its
`&'static str` field goes and the one `Op` arm builds every row application. `Src` gains `Record(caps)`,
read in `push_closure_env`'s order: `alloc` of `Lit(8|caps|)` bytes and `extend`, the word S that D2's slot holds, then for
each capture j in slot order `wrap(S)` as the address, the capture read against the memory as it stands, and `store`
at byte offset 8j, threading the memory; it answers S. The 8 of the size and of the offsets is one named constant of
the reading (Trusted base). A capture that is itself a load (a `Pointer` caller's capture) thus reads the
memory after the earlier stores, as the machine does. The size is a source `Lit`: the machine's `i32.const` row hands
its continuation the reduced literal (`ops.rs#i32_const_row` through `Machine::handing`), so both sides apply `al` to
the one term `lit(n, 8|caps|)`, as the closure value's `Lit 32` already meets `i64.const 32`. `Record([])` is `Lit 0`,
as the lowering's `i64.const 0`. `Param`, `Lit`, `Call` and `Apply` stay.

Changes to `parse`, `Reading` and `cps`:

- `Reading` borrows the module's records and reads a position's `EnvAccess` and width there, never its code.
  `pairing` splits in two trusted passes in `proof/gate.rs`: its per-position width check (`a + |free_vars|` or
  `a + 1`, stated only there, over the positions holding both a source and a record) runs first in `build`, before the
  `source_fn` loop, so the width `parse` uses is checked against the term and a capture or parameter index never leaves
  `e.params`; its source-without-record check and its callee comparison stay where `pairing` runs today, after
  `call_cycle`. So a wrong width is `Rejected(Pairing)` before `parse` sees it, while every other refusal keeps its
  order: a record without a source term is still `NotCovered` from the loop, and the wrong-callee-index mutants of
  `proof/tests/modules.rs#call_site_mutants_are_rejected` and `#case_13_controls_are_rejected` stay `Layer::Shape`.
  On lowered code the early check passes by construction (the lowering's env list is `build_env(free_vars)`, above),
  so it fires only on hand-built or mutated records: no `NotCovered` row's reason changes through it, the six that stay
  `NotCovered` included (their messages may still move as `Raw` lines go, Goals). Its check is the sweep's "none goes
  `Rejected`" over every lowered term.
- `read_var` replaces `parse`'s `Var` rule and also reads a `VarCall`'s head, so a captured closure is called as a
  parameter is. With capture base b (a, or a + 1 under `Rec`, whose self binder is `Var(a)`): `Var(v)` with v < a is
  `Param(width - 1 - v)`; v ≥ b is capture j, `Param(j)` in a `Direct` record and `Op(load, 8j, [Param 0])` in a
  `Pointer` record; the self binder stays refused as a value (a self call is `SelfCall`).
- A self call passes slots `0 .. width - a` as its leading arguments, then its own.
- `CombinatorCall` drops its closed-only condition for a `Direct` callee (step 1): `Call(Some pos, caps ++ args)`, caps
  read with `read_var`. A `Pointer` callee is refused (step 1, D1's table) until step 4, which reads it as
  `Call(Some pos, [Op(wrap, [Record caps])] ++ args)`, the lowering's `push_closure_env` and D2's `wrap` (y2). The
  branch on the callee's env kind is the lowering's own (`direct.contains(f)`).
- A closure value is `Op(or, [Op(shl, [Record caps, Lit 32]), Lit pos])`; the closed case is `Record([])` under the
  same rule. `extend` occurs once per record on each side, right after `alloc`.
- `Apply` passes the env half `wrap(shr_u(head, 32))`, with `shr_u`'s guard, to `SEnv::call_dyn` as the first argument
  (step 1; today it is computed and dropped), and from step 2 evaluates the head once, in D6's order: the head, as a
  mark; its env half; the arguments left to right; then `wrap(head)`, the index.
- `source_fn`'s row-name list (`shl`, `shr_u`, `or`, `wrap`) goes: the constructor refuses a missing row where it is
  needed, and `fast` keeps only its structural meaning.

### D5. The statement and the callee law, with a source memory (s1)

Searched: an entry law at `hp = 0` with callee laws general in `hp` (c1, withdrawn by s1; there is no `hp`); callee laws
specialised to any allocation state (wrong: a callee runs after earlier allocations, and nothing needs it); a memory
mark only at calls (that is what the Rust-level mark is); a second source memory related to the machine's (anti-goal).
Removed: the memory-free source; nothing else (c1's pieces were never built).

The source reading threads memory exactly as the machine does, and the telescope keeps its one memory binder `mu`:

- `Hs = V^m -> Mem -> (V -> Mem -> R) -> R`; the source continuation `ret_s` is `V -> Mem -> R`; and
  `rel = Pi a mu. km a mu = ks a mu`.
- Every law, the entry's and each callee's alike, and the induction's motive:
  `Pi d a.. mu km ks rel. N H tm Bm (frame a..) mu km = N Hs ts Bs a.. mu ks`. There is no entry-versus-callee split.
- Inside `cps` the memory is a Rust-level mark, like a word: `SrcFn` takes the memory and its continuation takes
  `(value, memory)`, every node passes the memory on (a memory row through D3's builder), and `Call`, `Apply` and the
  final `ks` take it as an argument. Only calls and the final `ks` gain kernel binders.
- Walk rules (`sim.rs#sim_step`): return compares the value and the memory, and builds `rel a mu` from them; a call
  checks the source's memory at the call (before `ks`) against the machine's, as it checks frame slots against
  arguments; after a call `cont_rel_walk` binds a fresh `a, mu` for both sides, so the memories agree by construction.

Every length and index constant that moves, and the step that moves it (`m` is `G.m`):

| site | today | after | step |
|---|---|---|---|
| `statement.rs#head_tys`; `sim.rs#proof_open`'s callee hypotheses; `Ctxt::new`'s marks | `N gn R z`; `x[4..]`; `x[0], x[2], x[3]` | `N gn R z Mem al nx ld st`; `x[9..]`; also `x[4..9]` | 0 |
| `G::ret_s`, `G::hs`, `G::ts`, `Clauses.relate`'s body (`relate_fixed`) | `V -> R`; `V^m -> (V -> R) -> R`; `\x.. k. z`; `Id(R, km a mu, ks a)` | `V -> Mem -> R`; `V^m -> Mem -> (V -> Mem -> R) -> R`; `\x.. mu k. z`; `Id(R, km a mu, ks a mu)` | 0 |
| `G::bs`; `proof_open`'s motive and step | `\g x.. ks`; source side `.. ya, kss` | `\g x.. mu ks`; `.. ya, mu, kss` | 0 |
| `sim_step` return | `ma.len() == 2`, `sa.len() == 1` | `sa.len() == 2`, both parts compared | 0 |
| `sim_step` call | `sa.len() == 3 + mc + 1` | `3 + mc + 2`, source memory at `sa[3 + mc]` checked against `ma[4]` | 0 |
| `cont_rel_walk` | `ks2 a` | `ks2 a mu` | 0 |
| the law telescope: `G::binders`, `rel_ty`, `Ctxt::law` | `d, a.., mu, km, ks, rel`; `mu`'s type and `rel_ty`'s inner `Pi mu` built by `w.mem(c, r)` | the same binders; each takes the `Mem` mark as an added argument (where it passes `r` today) for its `w.mem` sites, and `Ctxt::law` passes its own; `al nx ld st` reach none of them (only `MeaningEnv`, D3) | 0 |
| `relate`'s signature | `(r, km, ks, a, mu)` | unchanged (its body is row 2) | |
| `G.m`, `mc`, `arities`; `dynamic_set`, `call_dyn`, `callees` | `entry.arity`; closure arity | unchanged in code: `entry.arity` is now the width, and so is `CallIndirect`'s operand (D1) | |
| `CallRule` | `head, g, bm, bs, law` | gains the pad count (D2) | 2 |
| `widen` | max of `entry.arity` and each `CallIndirect`'s operand | also `locals()` (D2) | 2 |

Step 0's check is that every count stays as it is: 31 `Accepted`, 9 `NotCovered`; and that
`machine/sim/tests.rs#the_probe_built_statement_is_the_inline_one` (v0.11's check that the proof's inferred type is the
statement; `docs/tier-cycle/`, "Unary closure calls nested") and `baseline.rs#census_gate_work` still pass.

### D6. A closure call's head lowered once (decision i1)

Searched: lowering twice (keeps `MAX_NEST` and its PARKED entry, allocates twice: decided against by i1); the per-module
`$app1` helper named in the `MAX_NEST` PARKED entry (a new function kind with no source reading: rejected); a
`local.tee` (set then get, D2); `Read` heads read twice (a second rule for no fewer concepts, and not i1's wording; it
would not spare the loops either, since `tail_recursive_loop_with_if_between_closures_self_call_arg`'s head is
`call $c0`: rejected). Removed: as listed below.

Every `Fast` closure call's callee, a `Read` head included, is lowered once: `node(callee); local.set S; local.get S;
i64.const 32; i64.shr_u; i32.wrap_i64; args..; local.get S; i32.wrap_i64; call_indirect`, S a scratch slot (D2). The
slot is taken before the arguments and released after the last `local.get`, so an argument's own lowering takes other
slots (the hazard `pap_env`'s comment names). The source's `Apply` evaluates the head once and in the same order (D4).

- It allocates once, which is what the term means.
- A `Read` head goes through the slot too: one rule, at the cost of one `local.set` and one slot per call; every
  closure-call golden moves once.
- It deletes the 2^k - 1 doubling: `ir.rs#MAX_NEST`, `compile.rs#widest_call`, the `MAX_NEST` clause of
  `proof/gate.rs#nested`, the `CallUnknown` comment on lowering twice, the cap's mentions in `jit/lower_wat.rs`'s module
  doc, `ir.rs#Dispatch`'s doc and `nested`'s doc, the test `jit/compile/tests.rs#a_closure_call_past_max_nest_stays_flat`
  (replaced, below), and `PARKED.md`, "Nested closure calls double per argument" (status "held for v0.12" under i1).
  `proof/tests/gate.rs#a_unary_closure_call_past_max_nest_is_not_covered` inverts: its four-argument call nests and is
  expected `Accepted`. That is unmeasured: step 2 measures it and step 3 again with the memory. If its work crosses the
  cap, the test pins `NotCovered` by the budget and `MAX_NEST` still goes: without the doubling, the cap is what bounds
  the call.
- Every `MAX_NEST` use, from a grep: `ir.rs` (the constant, `Dispatch`'s doc), `compile.rs#build` (the `widest_call`
  clause) and `#widest_call`, `proof/gate.rs` (the import, `nested`'s clause and doc), `lower_wat.rs`'s module doc,
  `jit/compile/tests.rs` and `proof/tests/gate.rs` (the two tests above). Nesting itself stays, now for every unary
  module, so `compile.rs#nest_calls`, `proof/gate.rs#nested` and `source_fn`'s `nest` parameter stay.
- The deletion is not local to the target rows: `compile::build` now nests every unary module's closure calls past 3
  arguments too, and such a module that needed generic dispatch (`needs_generic_dispatch`) stays `Fast` instead of
  going `Curried`. Step 2's sweep lists every term whose `Dispatch` moves from `Curried` to `Fast`, and a test replaces
  `a_closure_call_past_max_nest_stays_flat`: a unary module with `needs_generic_dispatch` and a four-argument call nests
  and stays `Fast`.
- In a loop the head slot still holds the head at the `br`; the induction hypothesis takes it as a pad argument (v1,
  D2).
- It needs no memory: the walk already matches machine calls to source calls one to one. So
  `machine/sim/tests.rs#a_closure_call_with_its_head_evaluated_once_is_rejected` inverts on the same rule: a
  twice-lowered machine against a once-read source makes a machine call with no source call.
- h2 measured the head lowered once at 0.58 and 0.53 of the twice-lowered machine work, with callees inlined. Under the
  law-based walk the second evaluation is one more law application, so the ratio may not transfer.

### D7. The fast guard, the printer, and the `Raw` lines that go (t1)

Searched: names from `Entry` passed to `print_body` (a second naming table beside `print_func`'s: rejected); every slot
named `$p{i}` (the spec's earlier choice; it keeps a name-to-index format in three places and prints scratch slots as
parameters: superseded by t1, kept only for step 1's commit); numeric operands with names kept in the header (the names
then disagree with the bodies: rejected); the numeric rename before step 1 (before D1 a printed index counts parameters
only, while wasm counts `$env` and `$e{k}` first, so 14 goldens would read the wrong local: infeasible); dropping `Raw`
from the fast guard (div's arithmetic still emits it: kept). Removed: `print_func`'s env naming branch and its `$p{i}`
names, the `$p{i}` format in `ops.rs#local_get_row` and `#local_set_row`, the wrapper's local names in
`templates.rs#emit_pap_wrapper`.

`build`'s fast guard keeps its clauses (not curried, every slot below the entry a record, no `Ins::Raw`, one width among
`Pointer` records and closure calls). What changes is that the target rows emit no `Raw`:

| line today | becomes |
|---|---|
| `local.get $e{k}` (env read, and a self call's env push) | `local.get` row, operand k |
| `local.get $env` | `local.get` row, operand 0 |
| `i64.load offset=8k` | `load` row, operand 8k (bytes, D3) |
| `i32.const n`, `call $alloc` | `i32.const` row, `alloc` row |
| `local.set $envtmp`, `local.get $envtmp` | `local.set`/`local.get` on a scratch slot |
| `i64.store offset=8k` | `store` row, operand 8k |
| `$papenv`, `local.tee` (`pap_env`, `dynamic_apply`; the curried stage chains in `templates.rs` are untouched) | scratch slots |
| `$diva`, `$divb` | scratch slots; div's arithmetic stays `Raw` |

Printed locals are numeric operands with an unnamed header (t1). It lands in three commits so each golden diff is
mechanical. The middle (wrapper) commit is this spec's sequencing, not part of t1, which decided the end state and the
other two commits: the printer regex cannot renumber the wrapper, whose `$p{i}` is local i + 1.

- in step 1, D1 with `$p{i}` names for every frame slot (env words first): 16 goldens change, the union of those holding `$e`/`$env` and those holding `$ty`: names renumber
  predictably (`$e{k}` to `$p{k}`, `$env` to `$p0`, `$p{j}` to `$p{j + env}`) and `$ty{a}` becomes `$ty{a + 1}` (x1)
  (the earlier split, 14 plus `iterate` and `twice`, miscounted; found by the plan's review);
- then a wrapper commit: the partial-application wrapper that `templates.rs#emit_pap_wrapper` emits in five goldens
  (`a_pap_capturing`, `a_pap_non_capturing`, `over_application_pap_producing_root`, `partial_application_loop`,
  `tail_recursive_loop_with_pap_producing_root_self_call_arg`) is restyled to numeric locals with an unnamed header
  (`$env` as 0, `$p{i}` as i + 1), so every printed body in a golden reads one way; its names were cosmetic, and only
  those five goldens move, in the wrapper only (no gate-work golden);
- then the printer commit (no gate or lowering change): `local.get`/`local.set` print `local.get i`, and the header
  prints `(param i64)` per slot, `(param i32)` for slot 0 of a `Pointer` record (`EnvAccess` picks that one type, so
  `$ty{w}` stays `(i32, i64..)`). In all 29 non-`REJECTED` goldens the regex `local.(get|set) \$p(\d+)` to
  `local.\1 \2` and `(param \$p\d+ (i32|i64))` to `(param \1)` predicts the whole diff (the wrapper no longer holds a
  `$p` name); the five `rejects_*` goldens do not move.

The curried stage chains (`templates.rs#emit_curried_stages`, in no golden) keep their names. Scratch slots are
declared `(local i64)` from step 2.

`print_func` keeps one type branch on `EnvAccess` for slot 0. Every use of that slot is already `i32` in wasm (a load's
address, a self call's env argument, the loop form's `local.set 0`), so no conversion is printed; the machine has one
word type and does not see this, and wasmtime validates it (every printed module goes through `wat::parse_str` and
`Module::new` in `JitEngine::instantiate` and the differential tests). The header's link to the body is positional and
fails closed under wasm validation. Con: a golden's reader tells an env slot, a parameter and a scratch slot apart only
by the header. The fixed functions in `templates.rs` stay text; only the wrapper's local names change (above). The named
scratch locals `lower_wat.rs` still emits until step 2 are legal beside unnamed parameters.

### D8. Cost

`MAX_GATE_WORK` is 2^21 = 2,097,152 (build + check, `tatic_kernel::work()`).

Every figure below is from before the memory binders. Step 0 lands the binders and measures every `Accepted` row with
them; each target row's gate work is measured as it goes `Accepted` (steps 1 and 3) and lands in
`gate_work_census.txt`, which `census_gate_work` writes for every `Accepted` row.

| row | measured (pre-memory) | with what | unmeasured |
|---|---|---|---|
| `over_application..` literal | 0.26 of the cap twice, 0.15 once | machine side only, callees inlined, a3's concrete CPS heap at literal addresses (a3, h2) | both sides, law-based, abstract memory |
| `.._of_params` | 0.56 twice, 0.28 once | same (h2) | both sides, law-based, abstract memory |
| `oversized` | 0.78, BIG's record gated alone (j1) | an upper bound | the row (step 1) |
| all 31 `Accepted` rows | `gate_work_census.txt`, `gate_work_shape.txt` | today's opaque `Mem` | the `Mem al nx ld st` binders, the source memory on every call and return, and the two memory constructors every program binds (step 0) |
| a `$c0`-shaped law under the abstract memory | none | | step 0's spike, without pads and with the literal v1 rule's pad (O3) |
| v1's pad binders, on the records O3's answer pads | none | | step 0's spike on a toy loop; the six loops at step 2 |

j1 (`docs/tier-cycle/`, "What blocks the last NotCovered rows") gated `oversized`'s closed record BIG alone at 0.78 of
the cap. That bounds the row from above: the entry makes no `call_indirect`, and the statement and proof build only an
entry's `callees`, so BIG's record is probably never built. Step 1 measures the row; at or over the cap is a stop, and
the milestone would read 33 / 7.

The a3 and h2 numbers are for another proof shape: they inlined each callee's machine meaning against a closed-form
meaning with literal stores on a concrete CPS heap, so they decided addresses, and they say nothing about the abstract
memory. The law-based walk applies callee laws and decides none. So `_of_params` should cost about what the literal row
costs (inference): its `If` sits in `$c0`'s law, proved once in either row.

Each closure call also gains costs of its own: the env word becomes a live argument (`wrap(shr_u(word, 32))` flows into
the callee frame), one more frame slot, D6's head slot, and in a padded record the pad binders and arguments of v1
(one per scratch slot of that record; which records are padded is O3). Each step measures its own
through the gate-work goldens.

Expectation (inference, not measured): each target row costs a few per-record proofs of the size of today's census rows
(the largest today is `gcd_with_two_base_cases`, build 5,534 + check 58,839 = 64,373, 0.031 of the cap, in
`gate_work_census.txt`), far under the cap.

The binding risk is the all-row overhead on `doubling_12`: the cap's anchor, required `Accepted` by
`proof/tests/gate.rs#gate_accepts_the_fragment_table`, at 0.755 of the cap in `gate_work_shape.txt` (1.32 times
headroom). Under s1 the memory adds five head binders but no binder per law (`mu` was already one), which is the safer
side (inference). `gate_work_shape.txt`'s work is uncapped: its `self_calls_16_tail_1920` row is over the cap by design
(`a_term_over_the_budget_is_not_covered`), and `self_calls_8_tail_3000` is over it too; neither is a verdict row. Step 0
measures `doubling_12` with the memory binders before anything else lands.

## Checks

- `proof/tests/baseline.rs#VERDICTS`: the three rows `Accepted`; 34 / 6 / 0. Checked at every step's end, unchanged
  but for the rows the step moves (so the six `Accepted` loops of D2 stay `Accepted` through step 2).
  `verdicts_match`'s message "a `Raw` or heap line is `NotCovered`" becomes "a `Raw` line is `NotCovered`" in step 3.
  New in step 3: a pin that `calls_a_capturing_closure_picked_by_if` is refused at its non-tail `If` (g1): `source_fn`
  is `None` on the refused position's term, and `Some` on the same term with the argument-position `If` replaced by its
  `then` arm.
- `proof/tests/baseline.rs#BASELINE` has no verdict column (`installs`, `compiled`, `specialised`, `tree`). Step 1
  re-measures `oversized`'s row with `print_baseline_rows` and edits it to what it is, no flip assumed: it is
  `installs: false, compiled: 0` today, and `measure` counts an install through `JitEngine::apply`, whose typing and
  sample checks come before the gate, so it may stay so. It is not in `HELD_OUT`, which stays as it is. The two
  `over_application` rows already install (through `kernel_verify`), so their rows should not move in step 3; if they
  do, stop. The gate-work census gains the three rows.
- The sweep, after each of steps 0 to 4 and the u1, builder and t1 commits: the gate runs over every term the JIT suite
  (`jit/tests.rs`) installs, before and after. Every term `Accepted` before stays `Accepted` and still installs, none
  goes `Rejected`, and `BASELINE`'s `installs`, `compiled` and `specialised` do not move but for the step's target rows
  and the moves the step's own list names (step 2: each term whose `Dispatch` moves from `Curried` to `Fast`), each
  listed with its before and after; an unlisted move is a stop.
  A term outside `VERDICTS` may move `NotCovered` to `Accepted`, and the step lists each such move; step 1 also lists
  every `Rejected(Shape)` to `NotCovered` move and install flip (D1's table). An `Accepted` row pushed over the cap goes
  `NotCovered`, and `jit.rs#prove_install`'s `kernel_verify` declines any term that `calls_a_parameter`, so this is a
  lost install even with no `Rejected`. The step reports each `Accepted` row's work delta against
  `gate_work_census.txt`, and `doubling_12`'s against `gate_work_shape.txt` as the margin. Step 2's sweep also names
  the terms whose code or install changes through the nesting, and every term whose `Dispatch` moves from `Curried` to
  `Fast` (D6). The lowering's differential tests (`testing/ir_fuzz.rs`) run after steps 1 to 3 too.
- Stale coverage claims: steps 1, 3 and 4 grep `crates/` for `NotCovered`, "not covered" and "Raw or heap line" in
  tests and comments, and fix each claim the step falsifies in its own commit, e.g.
  `lower_wat.rs#env_word_loops_run_and_match_eval`'s "These terms are `NotCovered`" (its direct `Params(1)` loop is
  coverable from step 1, its `Pointer` loop from step 3).
- `proof/tests/gate.rs` (935 lines, near `size_check`'s 1000; new gate tests go in a new `proof/tests/capturing.rs`
  from step 1):
  - step 1: `a_record_with_an_env_parameter_is_rejected_by_the_shape_check` becomes an acceptance test of a `Direct`
    record of width 2 that reads its capture; `a_direct_call_into_a_pointer_record_is_refused` is rewritten on a
    closed `CombinatorCall` callee moved by hand to the `Pointer` layout (flag, width a + 1, parameter reads at +1, the
    caller pushing `i64.const 0` and `wrap` before the arguments), so it passes `pairing` and is expected `NotCovered`
    from `parse` (the old fixture, factorial's self call under a `Pointer` flag, and a bare flag flip both fail the
    width check first, now `Rejected(Pairing)`, D4); `a_pointer_record_passes_the_shape_check`
    moves its `get(0)` to `get(1)` and its width to 2; the three tests that assert a `Pointer` record's arity 1
    (`a_pointer_record_calling_its_own_arity_pairs`, `a_closure_call_at_another_arity_is_not_covered`,
    `a_unary_closure_call_past_max_nest_is_not_covered`) assert the width 2, and the `CallIndirect` operands in this
    file and `proof/tests/gate_mutants.rs` gain 1 (x1). New: factorial's code moved by hand to the `Pointer` layout (env
    word in slot 0, the self call passing it) is `Accepted` (machine layer only, D1's table); a `Direct` record whose
    width disagrees with `a + |free_vars|` is `Rejected(Pairing)` before `parse` (y3, the early width check). Unchanged,
    and the early check's guard: `proof/tests/modules.rs#call_site_mutants_are_rejected` (its wrong-callee-index
    mutants) and `#case_13_controls_are_rejected` still expect `Layer::Shape`, since only the width check moves (D4).
    Reviewed, expected unchanged: the three `Entry.arity` reads in `proof/tests/modules.rs` (`site_mutants`' applies
    filter, `#a_padding_slot_read_is_rejected`'s two asserts, `#a_callee_loop_form_is_accepted_and_its_mutants_rejected`'s
    assert) are on closed records, whose width is their parameter count; in `site_mutants` the width also counts a
    capturing callee's env words, which are arguments a swap or drop may hit, as intended;
  - step 2: `proof/tests/modules.rs#a_padding_slot_read_is_rejected` expects the walk's rejection, not `Layer::Shape`;
    `#a_callee_loop_form_is_accepted_and_its_mutants_rejected`'s "Set 2 past the arity" mutant moves from
    `Layer::Shape` to `Layer::Walk` (slot 2 is now a scratch slot; the loop leaves slot 1 unset, as loop-form mutant (d)
    below) and its `local.set 2` message assert goes; new beside them, a `local.get` at the width plus the body's
    instruction count is `Rejected(Shape)`;
    `a_unary_closure_call_past_max_nest_is_not_covered` inverts (D6);
  - step 3: `what_cps_cannot_take_is_not_covered` loses its capturing-closure case (`\x g. g (\y. x + y)`), which
    becomes an `Accepted` test (an entry that allocates, so it compares memories holding `st` terms); the non-tail `If`
    cases stay;
  - step 4: the step-1 fixture of `a_direct_call_into_a_pointer_record_is_refused` is expected `Accepted` (its caller
    pushes what `parse` then reads, `wrap(Record [])`) and the test is renamed for it; new: a lowered term that calls a
    capturing combinator directly and also uses it as a value, so its record is `Pointer`, expected `Accepted`.
- `machine/sim/tests.rs`:
  - u1 commit: the copy of `Src`/`cps` goes; `ApplyOnce` becomes a machine-side mutant that lowers the head once
    into parameter slot 0, dead after the head's call (no scratch slot exists before step 2's `locals()` widens the
    frame), against the shipped `Apply`, which still reads the head twice until step 2, so the
    refusal's sides swap ("the machine calls a function but the source .." becomes the reverse); `ApplyStatic` becomes a
    machine-side static-call mutant, its "branches" and "calls" halves swapped likewise;
    `the_probe_built_statement_is_the_inline_one` must still pass;
  - step 1: the `Pointer` fixtures (`dyn_records`, `a_dynamic_cycle_is_found`, `prove_refuses_a_dynamic_cycle`) move
    their parameter read from `get(0)` to `get(1)`, their `arity` fields to the width, and their `CallIndirect`
    operands up by 1. New: a `Pointer` record with the env word and one parameter is found by `call_dyn`; a closure
    call wider than every record, with an empty dynamic set (`widen`'s clause);
  - step 2: `a_closure_call_with_its_head_evaluated_once_is_rejected` inverts (D6), its once-lowered code now on a
    scratch slot, and the u1 once-mutant flips with it (machine twice against source once).
- Test helpers: `testing/ins_mutate.rs#arg_ranges`'s `CallIndirect(a) => a + 2` becomes w + 1 (step 1), and at step 2
  it takes an argument as the whole sequence that evaluates it, counting pops minus pushes (D2). Its new test (step 2):
  a call whose argument is a D6 closure call (head `local.set` then `local.get`) has that whole argument as one range,
  and at step 3 the same for an argument holding a `Record` (its `local.set` and `store`s); the mutant contract then
  covers effectful arguments. `proof/tests/loop_form.rs`: its 54 mutants stay 54;
  mutants (d) (`loop_form(c, o, &[2, 0])` at arity 2) and (d3) (`loop_form(c, o, &[1])` on the `tail_pap` row) are
  `Layer::Shape` today only because `gets` bounds operands by the width, and move to `Layer::Walk` at step 2 (an
  unset parameter slot). Each step is not done until its helpers' tests pass.
- Printer tests: step 1, `print.rs#call_prints_by_the_tail_rule`'s `Params(1)` entry of arity 2 becomes `Direct` of
  width 3 and its pinned header `$p0 $p1 $p2` (step 1 changes this print, t1 changes it again), and
  `lower_wat.rs#a_directly_called_capturing_combinator_takes_its_captures_as_parameters` asserts on the `Entry`
  (`Direct`, width 2) rather than on text, since uniform names cannot tell captures from parameters; the type-name
  asserts move with x1 (`jit/compile/tests.rs`'s `$ty1` asserts become `$ty2`, `jit/tests.rs`'s `$ty2` becomes
  `$ty3`, and `print.rs`'s `call_indirect` test). t1 printer commit: `print.rs#print_body_shapes` and
  `call_prints_by_the_tail_rule` print numeric operands. Step 2: `call_prints_by_the_tail_rule` loses the four locals;
  `baseline.rs#every_function_header_declares_the_scratch_locals` becomes "the header declares exactly `locals()` -
  width `(local i64)` lines"; `jit/tail_rule_tests.rs` takes `print_func`'s header instead of writing it by hand.
- The table and its classes, by step:
  - step 0 (the classes and constructors, no rows): every exhaustive match on `Class` gains the two arms so the commit
    compiles: `Class::pops` and `Class::push`, `prog.rs#ctor_ty` and `interp`'s constructor list, and
    `wasm.rs#wasm_rows_are_closed_and_typed`'s `want` match, whose arm is the closed memory operator type (D3), typed
    there though no row reaches it until step 3; `machine.rs#call_constructor_types_with_sort_binders` passes over the
    11 constructors (D3's typing check). The derived operand rule's commit (D3) replaces
    `machine.rs#well_formed_rejects_unknown_rows_and_operands_on_binary_rows`'s reliance on `takes_operand` (its
    `add 7` case stays refused) and adds the table test pinning the four operand-taking rows of 17;
  - step 3 (the rows): `wasm_rows_are_closed_and_typed`'s name-list assert gains `alloc`, `load`, `store` and its
    cases list types them; the derived-rule table test gains them; the rows take `Dom::TOTAL`, so the loops in
    `jit/op_table_tests.rs` over `t.names()` (the domain-circuit check and `with_mod_dom`) pass unchanged (its `agree`
    loop runs over `PrimOp::ALL`, which has no memory row), and `proof/tests/gate_mutants.rs`' row filter keeps only
    `Word` and `Bit` rows.
- `jit/op_table_tests.rs` gains a wasmtime check of the memory rows on the real `$alloc`: `alloc` answers the pointer
  and bumps it by the size; a `store` then a `load` at the same address and offset answers the word; stores at different
  offsets of one record do not interfere. It checks the instance the layout argument uses, not a kernel-visible axiom.
- New in step 3: the source's `Record` and the lowering's `push_closure_env` store captures in one order, on a `Pointer`
  record that makes a closure of two of its own captures, so the second capture's load reads the memory after the first
  store (D4).
- Mutants, each expected `Rejected` by the shape check, the pairing, the walk or the kernel, never `NotCovered`
  (`proof/tests/gate_mutants.rs`, and `proof/tests/loop_form.rs` for the loop form):
  - step 1: the env word in the wrong slot; a `Direct` capture read one slot off; a `CallIndirect` operand one short;
  - step 2: a scratch slot read before its write in a loop, on `tail_recursive_loop_with_if_between_closures_self_call_arg`
    (walk, v1; under the fallback: a loop form that skips the zeroing); the head lowered twice against a source read
    once; a scratch slot that collides with a parameter;
  - step 3: a wrong store offset; a dropped store; a store of another capture's value; a wrong load offset; an `alloc`
    size too small; an `alloc` with an operand (shape, by the derived rule); the pack's shift changed;
  - step 4: the callee's env word dropped from a direct call into a `Pointer` record.
- Goldens that move, by commit (no commit of step 0 moves a `.wat` golden): the u1 move, none (its gate-work goldens
  bit-identical); the builder commit, `gate_work_census.txt` and `gate_work_shape.txt` may move (term construction
  order), each row's delta reported, a stop only as the step's cap rule says; the operand-rule commit, none; the
  binders commit, both gate-work goldens; step 1, 16 `.wat` goldens (D7) and the gate-work goldens; the t1 wrapper
  commit, the five PAP goldens in their wrapper only; the t1 printer commit, all 29 non-`REJECTED` `.wat` goldens,
  exactly as the regex predicts (D7); neither t1 commit moves a gate-work golden; step 2, all 29 (the four locals go;
  the head slot; the allocating records' `extend` after `call $alloc`) and the gate-work goldens: an unpadded record
  moves by its head slot and wider frame only, a padded one also by its pads (which records are padded is O3); step 3, no `.wat` golden
  (the new rows print the lines the `Raw` lines printed; the six goldens that allocate, `a_pap_capturing`,
  `a_pap_non_capturing`, `over_application_if_between_closures`, `over_application_pap_producing_root`,
  `partial_application_loop`, `tail_recursive_loop_with_pap_producing_root_self_call_arg`, are where a difference
  would show), and in the gate-work goldens only the census gaining the two `over_application` rows (inference: no
  other `Accepted` row's gated fragment allocates or loads; the PAP rows in the census are `specialised: 1` in
  `BASELINE`); step 4, none (it changes the reading only). Any other golden movement fires the step's stop rule.
- Guards for the drift removed: `layout`, `size` and `test_placement` run at every step (`lower_wat.rs` is 773 lines
  and `machine/prog.rs` 570, and steps 2 and 3 add to both). New: a check under `scripts/check/`, failing on a
  `raw(` call in `crates/tatic/src/jit/lower_wat.rs` outside `emit_wrapping_div` (whose arithmetic stays `Raw`,
  `PARKED.md`, "Div as a partial row"); its `_check_check.sh` holds one call inside that function and one outside. It
  lands in step 3, when the last other `raw(` call goes. No allowlist; `templates.rs` is text by decision and out of
  its scope.
- `docs/TOUR.md`: the `machine.rs` entry ("an opaque memory that no row reads" goes stale at step 0), the `Entry`,
  `EnvAccess` and class glossary terms, the dynamic call (width-keyed, x1) and the source reading's new home gain the
  width, `locals()`, the memory and `machine/source.rs`; `bash scripts/check/tour_check.sh` before each such commit.
- Docs check, with `bash scripts/check/cite_check.sh` and `tour_check.sh` after each step's doc edits:
  - u1 commit: `docs/proven.md`'s trust list cites `Source::cps`, which never existed; it names the new module.
    `docs/TOUR.md`'s source-reading and dynamic-call entries (`Src::Apply`) point to it;
  - step 0: its numbers go in a new section file of chapter 15, the next number (38), indexed in
    `docs/tier-cycle/README.md`; the closing conclusion of "An over-application row's heap under the work cap: a
    spike" (rely on the host's reset, plan no symbolic allocation pointer) gains a line that s1 superseded it (ROADMAP's
    v0.12 block) and points to section 38;
  - step 1: `oversized`'s build + check goes into the j1 paragraph of "What blocks the last NotCovered rows", which
    changes nowhere else unless the number contradicts its upper-bound wording; that doc's blocker and mechanism tables
    lose `oversized`'s row and the first mechanism's; `PARKED.md`, "Dead env pushes before a loop-form `br`" goes and
    "Direct calls into `Pointer` records" shrinks to `parse`'s refusal, with step 4 as its trigger; "Closures of more
    than one arity in one module" stays parked (x1 changes the key, not the reason: a `Fast` call still traps on a
    closure of another width) and is reworded from arity to width (one width among `Pointer` records and closure
    calls; a unary module's calls at width 2), its evidence test names rechecked;
  - step 1 also: the claims that parameter li is local `$p{li}` and capture k is `$e{k}` go stale when slot i prints
    `$p{i}` env words first, so step 1 rewords them by slot (parameter li is slot env + li), with no name, and t1 need
    not touch them again: `ir.rs`'s `Read` doc and its `twice` fixture's comment, `verify/decompile.rs`'s local-naming
    comment, `machine.rs`'s `EnvAccess` and `shape_check` docs; and the `$ty1`/`$tyK` docs of D1's grep;
  - t1 commits: `templates.rs`'s wrapper doc (wrapper commit); the `$p{i}` format claims (printer commit) in
    `ops.rs`'s `local_get_row`/`local_set_row` docs and `docs/proven.md`'s header and bound rationale;
  - step 2: grep `MAX_NEST`, "MAX_NEST is 3" and the nest-doubling wording across the findings (index
    `docs/tier-cycle/README.md`), `docs/TOUR.md` and `PARKED.md`, and fix or annotate every hit (known: "Unary closure
    calls nested"'s "The cap" bullet; `PARKED.md`, "Nested closure calls double per argument", which goes);
    `PARKED.md`, "Scratch locals (`local.set` past the parameters)" goes; if v1's fallback was taken, a PARKED entry for
    v1 with its trigger lands in the same commit;
  - step 3: the blocker and mechanism tables lose the two `over_application` rows; `PARKED.md`, "The heap relation on
    the frame (after v0.8)" goes and "Allocator bounds and the 32-bit allocation pointer" is added (Trusted base);
    "An over-application row's heap under the work cap: a spike" gains a line pointing to the rows' measured work;
  - step 4: `PARKED.md`, "Direct calls into `Pointer` records" goes.

## Trusted base

Added:

- The meanings of `alloc`, `load` and `store` over the abstract memory, and that wasm's memory with `$alloc` is one
  instance of `Mem al nx ld st` (`al` the bump pointer, `nx` the memory after the bump, `ld`/`st` the `i64` cell at
  wasm's own unwrapped effective address `a + off`). The wasmtime check covers that instance's bump and read-after-write.
- The source reading's layout: captures in `free_vars` order, capture j at byte offset 8j of a block of 8 times the
  capture count, records allocated where the lowering allocates them. The cell size 8 is one constant of the reading,
  at least an `i64`'s width so cells are disjoint inside their block; the table holds none (D3), and the lowering's
  `WORD_BYTES` is checked against it by the walk. The
  source's answer depends on loads, so its faithfulness to the term rests on a semantic argument the kernel does not
  check: in an instance where each allocation is fresh and a load reads the last store to its cell (wasm's, with a bump
  allocator, from any allocation state), each record's cells hold its captures when they are read. A record's
  `EnvAccess` is read from the untrusted records (D4), but only picks the layout the reading predicts, which the walk
  checks against the machine's, so a wrong value yields `Rejected` or `NotCovered`, never `Accepted`.
- The `Pointer` flag as dispatch semantics, and `CallIndirect`'s operand as the callee's width (D1).
- The registry pairing's width check, `a + |free_vars|` or `a + 1` (y3), in place of its parameter-count check.
- The derived operand rule in `shape_check` (D3), in place of `Class::takes_operand`; and `load`'s type no longer
  confining it to reading (w1's con).
- Out of memory is outside the proof. `$alloc` drops `memory.grow`'s result, so a refused grow goes unnoticed and the
  next store past the memory traps; wasm's pointer is an `i32` and wraps only past 2^32, after that trap (inference). A
  trap is no answer, not a wrong one. A PARKED entry, "Allocator bounds and the 32-bit allocation pointer", with the
  trigger "a row that allocates near the memory limit, or an allocator change", lands in step 3's commit.
- The statement's new shape (`statement.rs`, trusted): `Mem`, `al`, `nx`, `ld`, `st` in `head_tys`; the memory in `Hs`,
  the source continuation and `rel`; `Entry.arity` as a record's width; the law's frame zero past the parameters, as
  today (v1 is in untrusted `sim.rs`).
- The source reading's new home (u1) moves trusted code between crates without changing it; the sim tests then
  exercise the shipped reading.

Not added: the host's reset of the allocation pointer (s1: the theorem holds from any allocation state). Unchanged: the
CPS reading of the term, `CH`, the table's other rows.

## End-state fit

| change | where | replaces | deletes |
|---|---|---|---|
| one source reader (u1) | `tatic-wasm`'s `machine/source.rs` (`Src`, `cps`, `cps_args`, `row_term`, `apply`, the `SrcFn` constructor); `proof/gate.rs` keeps `parse`, `Reading`, `source_fn` | the test copy in `machine/sim/tests.rs` | that copy's `Src`, `cps`, `cps_list`, `site`, `apply`, `Dispatch`, its six wrapper closures |
| `Entry.arity` as the width, env words as leading slots, `EnvAccess` `Direct \| Pointer` (f1, y3) | `machine.rs#Entry`, `#EnvAccess`, `#shape_check`; `proof/gate.rs` (`pairing`, its width check split out and run first in `build`; `Reading` takes the checked width); `jit/lower_wat.rs` (`FnCx`, `read`, `SelfCall`, `function`) | the `Params(k)` and y1 refusals in `shape_check`, `pairing`'s parameter-count check | `Params(k)`'s `k`; PARKED "Dead env pushes before a loop-form `br`" |
| `CallIndirect`'s operand as the width (x1) | `machine.rs#shape`, `machine/prog.rs` (`seq`, `unpack_indirect`); the lowering's emits (through one count-to-width helper) and type family; one count-to-width `fn` in `proof/gate.rs`, used by `closure_call_arities`, `call_arities` and `nested` | the closure-arity key | `unpack_indirect`'s env drop; the literal 1 at the three unary sites |
| empty env as `i64.const 0`, a record's value as its `i64` slot | `jit/lower_wat.rs` (`push_closure_env`, `pack`, `pap_env`) | the `extend` in `pack` and `pap_env` | that `extend` |
| numeric printed locals (t1) | `print.rs#print_func`, `ops.rs` (`local_get_row`, `local_set_row`), `templates.rs#emit_pap_wrapper` | `$e{i}`, `$env`, `$p{i}` names | the env naming branch, the name formats |
| scratch slots and one allocator (e1) | `machine.rs#Entry` (`locals()`); the lowering's function context; `print.rs#print_func`; `shape_check`'s `gets` bound | `$envtmp`, `$papenv`, `local.tee`, `$diva`/`$divb` as text; the width bound | the four unconditional locals; PARKED "Scratch locals (`local.set` past the parameters)" |
| a restart's scratch slots passed to the induction hypothesis (v1) | `machine/sim.rs` (`proof_open`, `CallRule`, `sim_step`) | the restart's padding-zero obligation | the call rule's padding-zero check |
| head once (i1) | `jit/lower_wat.rs` (`CallUnknown`), `machine/source.rs` (`Apply`) | the twice lowering | `MAX_NEST`, `widest_call`, the nest clause, the cap's doc mentions, one test, PARKED "Nested closure calls double per argument" |
| memory: `Mem al nx ld st` (s1) | `machine/prog.rs#mem`, `machine/statement.rs` (`head_tys`, `Ctxt`, `ret_s`, `hs`, `relate`) | the opaque CPS `Mem` | the opaque `Mem` |
| rows `alloc`, `load`, `store`, classes `Mem11`, `Mem20` (w1); one row-application builder for every class | `ops.rs`, `wasm.rs#table`, `machine.rs#Class`; `machine/prog.rs` (`ctor_list`, `ctor_ty`, `interp`, `MeaningEnv`), used by `machine/source.rs#cps` | `Raw` lines; `Class::takes_operand`; per-class application in `interp` and `cps` | `takes_operand`; the inline `Word` guards in `cps`'s `Prim` and `Apply`; PARKED "The heap relation on the frame (after v0.8)" |
| source memory | `machine/statement.rs` (`SEnv`, `SrcFn`, `G::bs`), `machine/sim.rs` (`sim_step`, `cont_rel_walk`, `proof_open`) | the memory-free source | nothing |
| capture reading, `Op`, `Record` | `machine/source.rs` (`Src`, `cps`); `proof/gate.rs` (`Reading`, `parse`, `source_fn`) | `Prim`, `If`'s comparator, the closed-only rules | the refusal for these shapes; `source_fn`'s row-name list; `If`'s row-name field |
| direct calls into `Pointer` records read (y2) | `proof/gate.rs#parse` (`CombinatorCall`) | `parse`'s `Pointer`-callee refusal | that refusal; PARKED "Direct calls into `Pointer` records" |
| allocator bounds | `PARKED.md` | an unstated gap | nothing (PARKED entry added) |
| guard: no `raw(` in `lower_wat.rs` outside `emit_wrapping_div` | `scripts/check/` (new check and its `_check_check.sh`) | nothing | nothing |

## Left to the builder

The order. Each step is committed and ends green: `VERDICTS` (34 / 6 / 0 from step 3; before it, today's verdicts but
for the rows the step moves) and the sweep as in Checks. Each step reports the gate-work goldens' diff per row (build +
check, deterministic counts) and stops if any `Accepted` row, `doubling_12` included, crosses the cap, or a target row
it moves measures over the cap. It also stops on the other side: any `VERDICTS` row other than the step's targets
changing kind (one of the 31 `Accepted` rows leaving `Accepted` among them), a target row the step should move that
does not, or a golden moving outside the step's expected list (Checks). A stop is reported with the number; no row is
shrunk to fit.

0. A throwaway spike (the Docs check's ROADMAP edit landed with this spec) in a scratch
   worktree (as a3 was), not committed: the least of D3 and D5 that gates one
   record under the abstract memory (the `Mem al nx ld st` binders, the two memory classes and their constructors, the
   three rows, the source's memory continuation), and a hand-built `$c0`-shaped record (two parameters, allocate 16
   bytes, store both, answer the packed word) paired with a hand-built `Src` (no `parse`). That is the law both
   `over_application` rows share, without pads (O3's refinement: it holds no `Br`); it measures the law's build + check and `doubling_12` with the binders. The same spike builds v1 (D2) on a hand-built
   loop record with one scratch slot written before its `br` (with `gets` relaxed), and checks that the kernel accepts
   the motive and what the pad binders cost, and the literal v1 rule's extra pad on the `$c0`-shaped record (O3). At or
   over the cap on the memory, stop and ask before anything lands. The v1 spike has two outcomes: the kernel accepts the
   motive under the cap, and step 2 builds v1; or it is over the cap or refused, and step 2 builds D2's fallback,
   reported. A spike that cannot be built to either outcome is a stop for the user, not a default.
   Then the u1 move, its own commit: verbatim (keep `row_term`'s `Cx::default()` form), `gate_work_census.txt` and
   `gate_work_shape.txt` bit-identical, the test changes of Checks, the doc fixes of the Docs check. Then D3's
   row-application builder for the existing classes, its own commit, with its work delta reported (it can reorder term
   construction). Then the derived operand rule, its own commit, `Class::takes_operand` deleted (D3; no verdict or work
   change). Then the memory binders and the two memory classes and constructors, unused (with the `Class` match arms
   of Checks), threaded through the laws, the walk and `cps`'s continuation (D5's table, the law telescope's `Mem`
   mark included); no rows, no verdict change (31 / 9). It measures
   `doubling_12`, the census total and every `Accepted` row against today. Stop: if `doubling_12` crosses the cap, the
   user decides between the cap and the design, since the cap is anchored to `doubling(12)`
   (`proof/gate.rs#MAX_GATE_WORK`, v0.11's decisions b1 and e1, not v0.12's e1); the commit is then reverted.
1. First (O2) a mechanical commit renaming `Entry.arity` to `width`, so steps 1 to 4 read
   against the new name. Then f1, x1, y3 and the open direct call: `Entry.arity` as the width, `EnvAccess` as
   `Direct | Pointer` (D1's site list), `CallIndirect`'s operand as the width with its conversion sites and the type
   family by width, env and parameter reads as rows at their slots (`gets` bounded by the width until step 2 rebases
   it), `$p{i}` naming for every slot, `read_var` for `Direct` captures and `Reading` taking the record's width,
   `pairing`'s width check split out and run before the `source_fn` loop (D4), `CombinatorCall` with free
   variables for `Direct` callees and its `Pointer`-callee refusal, the removal of `shape_check`'s `Params(k >= 1)` and
   y1 refusals, `Apply` passing the env word (without it and the width-keyed sets every `Fast` closure row fails the
   call rule once slot 0 holds the env word), with the test changes of Checks. This moves `oversized`; first check, its
   build + check (D8). Then the t1 wrapper commit and the t1 printer commit (D7).
2. Scratch slots, the head once and v1 (D2, D6): `locals()`, the allocator, the rebased `gets` bound, `CallRule`'s pad
   count and the pad binders in `proof_open` (or D2's fallback), the deletion of the padding-zero check, `arg_ranges`'
   whole-argument ranges (D2), and the cap's deletion. Emitted code changes for every function and closure call, and for unary modules
   with a call wider than 3 the nesting too; no census verdict changes (the six loops of D2 stay `Accepted`; one over
   the cap under v1 is a stop, and the fallback is the answer to bring). Under O3's rule a unit test on `sim.rs`'s pad count shows a loopless record with scratch
   slots (every closure-calling record has D6's head slot) gains no pad binder, since the gate-work goldens hold only
   build + check; the step also reports one such row's work delta.
3. The memory rows: `alloc`, `load`, `store` in the table (their classes and constructors landed in step 0), `$env`
   loads, `Record` and `Op`, in one change, O1's answer, and the `raw(` guard (Checks). This moves both `over_application` rows; each one's build
   + check is recorded, and over the cap is a stop. If a comparison is not syntactic (D3's "the walk never decides an
   address" fails), stop: the repair to bring is hypotheses over `al`, `nx`, `ld`, `st` that wasm satisfies (e.g.
   `ld (nx m n) = ld m`) as statement binders, not a concrete heap.
4. y2: `CombinatorCall` reads a `Pointer` callee with its env word as a leading `wrap(Record caps)` argument (D4);
   `parse`'s refusal and its PARKED entry go. No census verdict is expected to move (the PAP rows' direct calls come
   from the wrapper, which is text; inference); the sweep lists the terms that do.

Each step's test changes are listed by step in Checks. Also left to the builder: the names of the row-application
builder and of the `Ctor`/`Class` variants beyond `Mem11` and `Mem20`.

## Risks

- The memory binders push `doubling_12` (0.755 of the cap) over the cap. Mitigation: s1 adds no binder per law, and the
  Rust-level mark (D5); step 0 measures it first, in a commit that reverts cleanly.
- Steps 1 and 2 widen frames and add per-call work (D8), and v1 adds pad binders to the records O3's answer pads: every
  record with scratch slots under the literal rule, only those that also hold a `Br` under the refinement. Mitigation: each step's measured counts and its stop; v1's
  fallback.
- A comparison that is not syntactic: if the two sides build their memory terms through different paths (an `extend`
  or `wrap` on one side only), def_eq has to reduce through `st` on an abstract memory and fails. Mitigation: one
  builder (D3) and one source reader (u1); otherwise step 3 stops for a decision.
- Known incompletenesses (equivalent code still `Rejected`): stores of one record in another order; the head lowered
  once against a source read twice, or the reverse; and, under s1, a load moved across an allocation or an allocation
  across a store (`ld (nx mu n) a o` and `ld mu a o` are different terms). Each is a lowering change that would have to
  move the source with it; the repair, if one bites, is the hypotheses of step 3's stop. In a record that holds a `Br`,
  a scratch slot read before it is written (zero in wasm) is also `Rejected` under v1; the lowering never emits one.
- Run-time cost in hot loops: D1's env sets, D6's head slot and the `extend`/`wrap`s add instructions per iteration,
  and so does D2's fallback zeroing if taken, unless wasmtime drops dead stores (inference from Cranelift's DCE and SSA
  construction, unchecked); v0.9's value was loop speed (ROADMAP, `pfl-bench-b1`). Steps 1 and 2 each record an untimed
  instruction-count A/B (ICOUNT.md) of that closure loop, before and after; a rise is reported, not a stop.
- The trusted semantic argument for the source's loads (Trusted base) is new and unchecked by the kernel. A source and
  lowering that allocate wrongly together are caught only by `jit.rs#verify`'s sample battery against the evaluator,
  which every install runs first (`BASELINE`'s `installs` pins the three rows). A second reading that passes captures as
  values (D4's rejected option) would check it universally, at the cost of the heap relation the decision doc leaves
  open. This follows from d1 and does not depend on the memory's representation.

## Decisions

The decisions live in `ROADMAP.md`'s v0.12 block; each D section cites the ones it applies by letter. y2 and y3
(2026-11-15) are in that block, and its f1 clause is in the width form, both with this spec's commit. Letters repeat
across milestones: a bare letter here is v0.12's, and an older one is cited with its milestone (v0.11's b1, e1, t2).

## Open questions

All three were answered on 2026-11-15 with the recommended option; the alternatives stay as the record.

- **O1 How `Src` holds its rows at step 3** (decided 2026-11-15: row handles, the recommended option; u1's sub-choice). u1's move is unaffected by
  the answer: it moves today's `Src`, whose rows are `&'static str` names, verbatim, with no lifetime and no new
  derive beyond `Clone`/`Debug`; the answer's changes land in step 3. The survey behind u1 put the opaque form (second
  bullet) to the user as its recommendation; this spec recommends the row handle instead, because it has one concept fewer (no private node type).
  - (recommended) `Op` holds a row handle (`&'t Row`) resolved from the table once, by the one fallible constructor,
    and `Apply` holds its `shr_u` and `wrap` handles; `Src` stays an open enum. A missing row is then unrepresentable
    without a private node type: the name lookups in `cps`, their `.expect`s and `source_fn`'s row-name list go. The
    constructor also checks the class and argument count. Step 3 adds the lifetime (`Src<'t>`) and a `Debug` for `Row`,
    which derives none today (a manual impl printing `name`, so `Src`'s derive keeps working). Con: `Src` carries the
    table's lifetime; a hand-built `Op` with the wrong argument count is still a precondition, met by one assert in
    D3's builder (only tests build `Src` by hand).
  - `Src` becomes a newtype over a private node type with smart constructors that take the table and return `Option`.
    Pro: the argument count is an invariant of the type too. Con: one more concept (the private node type), and the sim
    tests build sources only through the constructors; with row handles it buys only the count.
  - `Src` stays an open enum over row names. Con: anyone can write an `Op` of a missing row, so the contract stays a
    precondition that `cps` panics on.
- **O2 The name `Entry.arity`** (decided 2026-11-15: renamed `width`; step 1's first commit is the rename).
  - (recommended) Rename it `width`: it now counts env words, while `ir::Func.arity` and `CompiledFragment.arity` count
    the source's parameters, and one word would mean two numbers. Con: about 70 mechanical edits.
  - Keep `arity`. Pro: `Ins::Call`'s doc ("pops the callee's
    arity") stay literal.
- **O3 Which records v1 pads** (decided 2026-11-15: only records whose code holds a `Br`; this spec's refinement of v1).
  - (recommended) Only records whose code holds a `Br`: p = `locals()` - width there, else 0 (D2). Only a `Br`
    continues with a dirty frame, so a loopless record, every non-looping closure caller included, gains no binder.
    Con: one derived predicate (`visit_ins` for `Br`) in untrusted `sim.rs`.
  - Every record with scratch slots, as v1 reads. Pro: no predicate. Con: every closure-calling record gains a pad
    binder per scratch slot in its law (D6's head slot at least), for no slot that can be nonzero; step 0's spike
    measures the extra on the `$c0`-shaped record.
