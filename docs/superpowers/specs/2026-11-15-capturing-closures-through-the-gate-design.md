---
status: draft
---

# Capturing closures through the gate: env words as parameters, and the heap mirrored in the source

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. After v0.11, 31 of 40 census rows are `Accepted` and 9
`NotCovered` (`proof/tests/baseline.rs#VERDICTS`). Every row v0.12 moves captures a variable, and the gate models no
closure environment: an env word read in a `Params(k)` record is refused by `machine.rs#shape_check`, a `Pointer`
record's `$env` read, the heap and the scratch locals are `Ins::Raw` lines, and the source reading takes no captured
variable (`docs/tier-cycle/`, "What blocks the last NotCovered rows"). This spec is v0.12 (decision z1): one mechanism,
the closure environment as a modelled value, in two parts that share it (the build order, steps 0 to 3, is under
"Left to the builder"):

- env words are leading parameters of the record that reads them, on both sides;
- a record that is allocated is allocated, stored and read by modelled instructions on both sides, the source
  threading the same memory as the machine (decision d1).

When it closes, the three rows below move from `NotCovered` to `Accepted` and the census reads 34 `Accepted`, 6
`NotCovered`, none `Rejected` (33 / 7 if `oversized` measures at or over the cap, a stop for the user, D8). The two
`over_application` rows install today through the `kernel_verify` fallback (`jit.rs#prove_install`); they then install
on the gate's proof. Their `Accepted` means equivalence under the abstract memory model (D3), resting on the source's
layout argument (Trusted base); `jit.rs#verify`'s samples still run first on every install.

## Which rows, checked against their code

| row | term | what its code does | blockers today |
|---|---|---|---|
| `oversized_source_with_a_shrinking_step` | `\n. (\x. n) BIG`, BIG a closed lambda over a balanced sum of `MAX_NODES` literals (`testing/test_corpus.rs`) | `$c0` is `\x. n`, direct-only, `Params(1)`: body `local.get $e0`. The entry pushes `n`, then BIG's packed word (empty env, `i32.const 0`), then `call $c0`. BIG's record is a `Pointer` record no one calls | Ep, S |
| `over_application_if_between_closures` | `(\a b. if 0 < a then (\c. a + b + c) else (\c. a - b + c)) 10 3 100` (`support/samples.rs`) | golden `crates/tatic/tests/golden/over_application_if_between_closures.wat`: `$c0 (p0, p1)` allocates 16 bytes in each arm into `$envtmp`, stores `b` at +0 and `a` at +8, returns the packed word of `$c1` or `$c2`; `$c1`, `$c2` (`Pointer`, arity 1) load +8 and +0 through `$env`; the entry calls `$c0` twice (env half, then index) and dispatches with `call_indirect (type $ty1)` | H, L, Ev, S |
| `over_application_if_between_closures_of_params` | `\p q r. (...) p q r` | the same records; the entry passes its parameters, so the `If` on `0 < p` stays a choice | H, L, Ev, S |

`oversized` needs no heap: its env word is a parameter of a direct call. It is the additive first row; its cost is in
D8.

The two `over_application` rows need everything: the heap rows, scratch slots, `$env` as a slot, and the source
reading of a capturing closure value.

## Goals, non-goals, anti-goals

- Goal: the three rows `Accepted`, and every other row keeps its verdict kind (`verdicts_match` pins kinds only). A
  `NotCovered` row's message may move as `Raw` lines go and its first refusal shifts, e.g.
  `calls_a_capturing_closure_picked_by_if` to its non-tail `If` (pinned, Checks) and the two PAP rows (inference: to
  the wrapper or mixed arity); each step lists the messages that moved.
- Goal: one reading of a captured variable for both env kinds (a leading parameter, or a load through the leading
  `$env` parameter), and one copy of the memory semantics and of the source reading, used by the machine, the source
  and the tests.
- Goal: no `Ins::Raw` for env reads, scratch locals, allocation, stores or loads in the lowering's instruction lists
  (`jit/lower_wat.rs`), gated or not. The fixed functions in `jit/lower_wat/templates.rs` (the allocator, the
  partial-application wrapper, the curried stage chains) stay text by decision.
- Non-goal: a non-tail `If` (decision g1; `PARKED.md`, "A non-tail `If` in the source reading"). This keeps
  `calls_a_capturing_closure_picked_by_if` `NotCovered`.
- Non-goal: the partial-application wrapper, mixed arity, linked records, the curried reading (the PAP and curried
  rows), and direct calls into `Pointer` records (D1). Their scratch locals do become rows, since the slot allocator is
  shared, but the rows stay `NotCovered`: the source reading refuses them first.
- Non-goal: a symbolic allocation pointer in the entry statement (decision c1). Under the abstract heap (O1) the
  premise `hp = 0` carries no soundness weight (the proof is general in `hp`, D5); it keeps addresses literal in an
  entry that allocates, a cost device (D5 names the test that exercises it). Under O1's concrete option it decides
  addresses, and there a3 measured a symbolic `hp0`'s machine side at 2.9 times the cap (`docs/tier-cycle/`, "An
  over-application row's heap under the work cap: a spike").
- Anti-goal: a heap relation between two different memories (cell hypotheses, footprints, frames). The source shares
  the machine's memory, so no relation is needed (D5).
- Anti-goal: per-row or per-kind branches in the walk. Both kinds of record become plain records with a leading prefix.

## Design

### D1. A record's env words are its leading frame slots

`Entry.arity` becomes the record's width, the words it pops: lead + a, where a is the source's parameter count and
`Entry` gains `lead()` (k for `Params(k)`, 1 for `Pointer`). This is decision f1's "record of arity k + a to the
machine" read literally (open question O8). A `Pointer` record's `$env` is slot 0.

- Frame slot i is wasm local i. Source functions take the same `arity` parameters, env words first, so `G.m` and the
  call rule's `mc` stay `entry.arity`.
- The machine reads the width where it reads `arity` today, so `statement.rs` (`Ctxt::new`, `Ctxt::g`, `widen`),
  `shape_check`'s `arities`, `sim.rs` (`proof_open`, `closed`, the call rule) and the test helpers that take
  `Entry.arity` as a call's width (`testing/ins_mutate.rs`, `proof/tests/loop_form.rs#call_form`) do not change for
  f1. Two trusted sites learn the lead: `machine.rs#dynamic_set` compares a `Pointer` record's closure arity,
  `arity - lead()`, so `CallIndirect(a)`, `callees` and wasm's `$ty{a}` keep one key; and `statement.rs#SEnv::call_dyn`
  picks the set by `args.len() - 1`, since the env word leads the arguments.
- The source-side readers subtract the lead: `proof/gate.rs#pairing` (`peel`'s arity against `arity - lead()`),
  `#nested` and `build`'s `arities` (a `Pointer` record's closure arity). `#call_arities` counts a call's arguments and
  does not change. The lowering sets `arity` to lead + a.
- The `Pointer` flag stays trusted dispatch semantics. A `Params(1)` record of one parameter has width 2, like a
  `Pointer` record of closure arity 1, but its wasm type is `(i64, i64)`, not `$ty1 (i32, i64)`, so a `call_indirect`
  into it traps. `dynamic_set` keeps it out.
- `call` pops `arity` words. `call_indirect a` pops the index, then a + 1 words into slots 0..a, the env word deepest
  as wasm's stack has it. `prog.rs#unpack_indirect` goes: a closure call splits off the index, then runs the plain call
  unpack at a + 1 words.
- `shape_check`'s `Params(k >= 1)` refusal goes (step 1). So does its y1 refusal of a direct `Call` into a `Pointer`
  record (O7): with the env word counted in the width, that `Call` pops it with the rest, which was y1's whole reason
  ("`Call` pops one word too few"). No target row makes such a call (each entry calls only `Params` records). Who
  refuses what (`build` runs the source reading before the shape check):

  | case | today | after step 1 |
  |---|---|---|
  | direct call, closed `Pointer` callee | `parse` takes it, `shape_check` refuses (y1, `Rejected`) | `parse` refuses a `Pointer` callee (`NotCovered`, D4) |
  | direct call, capturing `Pointer` callee | `parse` refuses (not closed) | `parse`, as today |
  | non-tail self call of a `Pointer` record | `shape_check` refuses (y1) | covered by the machine layer only: it passes its env word (below); no term reaches it, since `parse` reads no `Rec` closure value (`Shape::Combinator { is_rec: false }`), so its test is a hand-built record (Checks) and counts toward nothing |

  Step 1 shrinks `PARKED.md`, "Direct calls into `Pointer` records" to `parse`'s refusal, whose fix is the callee's env
  word as a leading `Record` argument (D4); its trigger stands.
- A self call, tail or not, passes its env words as ordinary leading arguments (`lower_wat.rs`'s `SelfCall` already
  pushes them), and the loop form sets all `arity` slots (`loop_form(&code, pos, &rev_slots(arity))`, as today). The
  env pushes before `br` stop being dead, so `PARKED.md`, "Dead env pushes before a loop-form `br`" goes. The cost is
  lead extra `local.set`s per iteration in a capturing loop.
- Env reads become `local.get` rows (operand k, or 0 for `$env`) in `lower_wat.rs#read` and `SelfCall`, and a
  parameter read `Read::Param(li)` becomes slot `lead() + li` (today slot li). So every `Pointer` record's body moves,
  not only capturing records'.

Searched: `Entry.arity` kept as the source's count beside a `slots()` accessor for the width (`slots()` would be read
at about nine trusted-machine sites, `Ctxt::new`, `Ctxt::g`, `widen`, `shape_check`, `proof_open`, `closed` and the
call rule, and in three test helpers, against two trusted and three gate sites here, and it is a third number:
rejected; the cost here is the `Pointer` fixtures' `arity` fields and three gate tests that assert a `Pointer` record's
arity, Checks); the dynamic sets keyed by width (`call_dyn` keeps `args.len()`, but `callees`, `CallIndirect`'s lookup
and `pairing` each add 1, and the key parts from wasm's `$ty{a}`: rejected); dropping `EnvAccess` (dispatch needs the
`Pointer` flag and the printer needs slot 0's type: it stays); `$env` in a slot past the parameters (a3's change; it
broke two `sim` tests on the padding rule and matches neither wasm's local numbering nor `call_indirect`'s stack order:
rejected, O2); a `Call` that drops the env word (y1's parked fix: superseded, the word is no longer dropped); `$env` as
a separate machine argument (one more binder per law and a second source parameter kind: rejected); keeping y1's
`shape_check` refusal (it would refuse only a correct non-tail self call and a closed callee `parse` can refuse:
removed, O7); lifting y1 now, a `Pointer` callee's env word read as a leading argument (beyond the three rows: parked).
Removed: the env special case in `call` and `call_indirect`, `unpack_indirect`, the `Params(k)` and y1 refusals in
`shape_check`, one PARKED entry.

### D2. Scratch slots past the parameters

Scratch locals are frame slots past the width `arity` (decision e1), each an `i64`. `Entry` gains `locals()`, derived
from its code: the max of `arity` and 1 + the largest slot a `local.get` or `local.set` row names. No field states it.

- One allocator in the lowering's function context hands out slots with stack discipline (take, use, release). Every
  current scratch user in `lower_wat.rs` goes through it: `push_closure_env`'s `$envtmp`, `pap_env`'s `$papenv`,
  `dynamic_apply`'s `local.tee` and `$envtmp`, `emit_wrapping_div`'s `$diva` and `$divb`, and the head slot of D6. The
  curried stage chains (`templates.rs#emit_curried_stages`) declare their own `$envtmp` in their own text and do not
  change. A `local.tee` becomes `local.set` then `local.get`. The `i32` values `$envtmp` holds today are kept extended:
  a record's address is `extend`ed once, right after `call $alloc`, before its `local.set`; each store `wrap`s it for
  its address; and the record's value is the slot itself, the `i64` word (D4's `Record`). So `pack` and `pap_env` lose
  their `extend`, an empty env is `i64.const 0`, and only a direct call into a `Pointer` callee (lowered, never gated,
  D1) adds a `wrap` for its `i32` slot 0. `dynamic_apply` keeps the raw word and wraps it at the read. Div's arithmetic
  (`i64.eq`, `i32.and`, `i64.div_s`) stays `Raw` (`PARKED.md`, "Div as a partial row").
- The header declares slots `arity .. locals()`, `(local $p{i} i64)` each (D7). The four locals `print_func` declares
  unconditionally go.
- `shape_check`'s `gets` bound moves from the arity to `arity` plus the body's instruction count (at any depth): every
  allocator slot is set by an instruction, so a lowered body never names a slot past it, and the frame width, hence the
  statement's size, stays linear in the code. `widen` is the max over records of `locals()` and over `CallIndirect(a)`
  of a + 1 (the callee frame holds the env word and a arguments even when no record of that width exists, as with an
  empty dynamic set).
- At entry a scratch slot is 0, like a padding slot: wasm zero-initialises locals, and `prog.rs#frame` already
  zero-pads. The call rule's "padding slot i is not 0" check covers scratch slots at entry. A read of a slot the body
  never writes reads a declared zero local on both sides, so `proof/tests/modules.rs#a_padding_slot_read_is_rejected`
  moves from `Layer::Shape` to the walk (its callee answers 1 against its source's x + 1).
- A `Br` restart builds the frame a call builds (open question O5): `lower_wat.rs#loop_form` sets the `arity` slots
  from the arguments, then every slot `arity .. locals()` of the rewritten code to 0 (`const 0`, `local.set`), so
  the walk's restart padding check holds as it is. Without it the walk would reject every `Accepted` loop whose body
  makes a closure call, since under D6 that call's head slot holds the head at the `br`: `iterate`,
  `closure_typed_loop_carried_parameter_loop`, `inconsistent_arity_loop_carried_parameter_loop` and
  `tail_recursive_loop_with_if_between_closures_self_call_arg` (goldens), and, from their terms,
  `inconsistent_arity_iterate` and `iterate_creating_a_closure_over_g` (inference). The other loop goldens make no
  closure call in a looping function (`capturing_closure_loop`, `gcd`, `gcd_with_two_base_cases`, the `_specialised`
  ones; `partial_application_loop`'s `call_indirect` is in `$c0`) or gate their specialised form
  (`partial_application_loop`, `tail_recursive_loop_with_pap_producing_root_self_call_arg`: `BASELINE`
  `specialised: 1`); the zeroing is general and
  applies to them too. `VERDICTS` pins every loop row, so the list is checked, not only inspected. The allocator's
  stack discipline means no scratch value is live across a `br`, so the zeroing loses nothing.

Sites beyond the above: `loop_form` takes the record's `arity` (for `rev_slots`, as today, and the start of the
zeroing) and reads the end from the code; `print_func`'s header; the hand-written headers in `jit/tail_rule_tests.rs` and
`print.rs#call_prints_by_the_tail_rule`.

Searched: `Entry.scratch` as a field (a second statement of what the code says, read only by the bound, `widen`, the
printer and `loop_form`, all of which can derive it; it would change every `Entry` literal in the tests: removed);
dropping the `gets` bound (a body naming a huge slot would widen every frame before the work cap stops the build:
kept, rebased); a constant bound (a second limit beside `MAX_GATE_WORK`: rejected); scratch values as machine-only law
arguments (O5d); refusing a record with scratch slots and a `Br` as `NotCovered` (a stopgap: it turns the loops above
`NotCovered`, removed); the frame widened per record to the module maximum (`widen` already takes a max: nothing new);
`local.tee` as its own row (it is `set` then `get`: removed); a typed pool of `i32` and `i64` slots (a slot-type enum,
free lists keyed by type, a typed restart zeroing and its own validation test, to save one `extend` and n `wrap`s per
record of n captures: removed). Removed: the four unconditional locals, `$envtmp`, `$papenv` and `local.tee` as
text in `lower_wat.rs`.

### D3. The memory: allocation pointer and heap

`Mem` becomes the pair of an allocation pointer `hp : V` and a heap `heap : Hp`. Three rows join the table (`ops.rs`,
`wasm.rs#table`), each its own `Class`, since a class fixes both the stack shape and whether the operand is read:

| row | class | line | pops | pushes | operand | meaning |
|---|---|---|---|---|---|---|
| `alloc` | memory 1-to-1 | `call $alloc` | size | address | none (0) | pushes `hp`; the memory becomes `(hp + size, heap)` |
| `load` | memory 1-to-1, offset | `i64.load offset=8k` | address | word | k | `ld heap address 8k` |
| `store` | memory 2-to-0, offset | `i64.store offset=8k` | address, value | nothing | k | the heap becomes `st heap address 8k value` |

Offsets are row operands, as `local.get`'s slot is, so the printed line is the lowering's line, and the meaning passes
the offset to `ld`/`st` as its own literal word: no addition is built on an address, so a load or store at an open
address (a callee's `hp`) builds no adder; only `alloc`'s `hp + size` does. `i32.const` (already a row) replaces the
`Raw` size literal before `call $alloc`. `Class::takes_operand` is true for `load` and `store` (the cell index k) and
false for `alloc` (its size is popped); its one reader is `shape_check`'s operand check, and a row's meaning and line
already take the operand (`Row::meaning(c, m, operand)`, `Row::line(operand)`), so nothing else reads it.

`prog.rs#ctor_list` keys its leaf constructors by class (`Ctor::Leaf(Class)`, one per class, 9 constructors today), and
the three memory meanings have three types (`alloc`: `V -> Mem -> V x Mem`; `load`: `V -> Mem -> V`; `store`:
`V -> V -> Mem -> Mem`, each under the leading `\Hp ld st`), so the recommendation (open question O6) is three
classes and three constructors, ctor_list 9 to 12. `interp` reaches the heap through `MeaningEnv`, which gains the
`Hp`, `ld` and `st` marks: a memory constructor's meaning applies the row's closed meaning to them, then to the popped
words and the memory. `Machine::mem` builds `Mem = V x Hp` from the `Hp` mark, which it takes where it takes the `R`
mark today (`mem(c, r)` becomes `mem(c, hp)`). The mark is held beside `r` in `statement.rs#Ctxt`, `MeaningEnv` and the
walker (`sim.rs`'s `Sim`, for `cont_rel_walk`), and every `w.mem` site passes it: `prog.rs` (`g` and the interpreter's
call shapes), `statement.rs`, `sim.rs#cont_rel_walk`, and the tests in `machine/loop_tests.rs` and
`machine/sim/tests.rs`.

The recommended heap (open question O1) is abstract: the statement quantifies a carrier `Hp : Sort0` with
`ld : Hp -> V -> V -> V` (heap, address, offset) and `st : Hp -> V -> V -> V -> Hp` (heap, address, offset, value),
beside `R` in `statement.rs#head_tys`. `Hp` is a `Sort0` binder
like `R`, so the statement's universe does not move (inference; step 0's kernel check of every row confirms it).
Reasons:

- The walk never has to decide an address. Both sides build the same `st` and `ld` terms in the same order (D5), so
  every comparison is syntactic.
- The statement holds for every carrier and every `ld`/`st`, so wasm's memory is an instance.
- No word-select circuit and no address-equality bit join the trusted meanings.

One copy of the semantics: each memory row's meaning is closed over the heap, taken as leading lambdas
(`\Hp ld st. ...`), so the table test can type it like any row. One builder in `machine/` applies a memory row's meaning
to the statement's binders, the memory parts and the popped words. `prog.rs#interp` and the source's `cps` (D4) both
call it. `prog.rs#ctor_list`, `ctor_ty` and `interp` gain the three constructors, in step 0 with no row using them
(D8); `Class::pops`, `push` and `takes_operand` gain the three classes.

Memory parts are bound separately (`hp` and `heap` binders in each law and in `sim.rs#cont_rel_walk`), so the pair
stays a constructor application and its projections reduce.

Searched: `Mem` fully opaque with opaque operations (c1's premise `hp = 0` could not be stated: rejected); the carrier
`V` instead of a quantified `Hp` (no new sort, but V cannot hold a wasm memory, so "wasm is an instance" would rest on
the proof's uniformity, an unchecked argument: rejected); a concrete direct-style heap `V -> V` with a word select
(works, and is what a row that reads back its own store in one body needs; it adds a bitwise select circuit, since `CH`
cannot select V values); a CPS heap `V -> (V -> R) -> R`, as in a3 (comparing two continuations stuck on a bound heap
needs function extensionality, which the kernel lacks: rejected); two classes, `alloc` and `load` sharing one (then
`alloc` would accept an operand: rejected); one `Class::Mem` with a tag (one constructor fixes one stack shape, and
`store` and `load` differ: rejected); `alloc` and `load` sharing one constructor through a class-to-constructor map
(`load` would return the memory unchanged to match `alloc`'s type; one binder fewer per program, a second key beside
`Ctor::Leaf(Class)`: O6's fallback); an operand rule per row (a field on every row of the table for three rows:
rejected); the offset added to the address, `ld heap (address + 8k)` (an adder on every load and store at an open
address, and address arithmetic in the trusted model: removed); a fused `mkrec n` row, `call $mk{n}`, a per-arity
template that allocates and stores n words (deletes `store`, its class and the store order rule, but moves offsets and
order out of the walk into trusted template text, so the wrong-offset and dropped-store mutants would test a trusted
function: rejected); the a3 address lemmas (nothing is decided: removed). Removed: the opaque `Mem` of today,
replaced, not layered.

### D4. The source reading of captures, records and closure values

`proof/gate.rs` grows the same reading for both env kinds. A record's captures are `jit::shape::free_vars` of its body
(a sorted `Vec<u32>`, as `compile.rs#build_env` lays them out), called from the gate rather than restated. Each element
is already a variable of the defining scope (`free_vars` subtracts the capture base: the arity, or arity + 1 under
`Rec`). The contract, as `compile.rs#build_read` has it:

- inside the record, `Var(v)` with v at or past the capture base is capture j, where j is the rank of `v - base` in
  `free_vars`;
- where the record is called directly or its closure is made, capture j's value is the caller's `read_var(fv_j)`, fv_j
  the j-th element (a parameter, a capture or a load of the caller).

Example with a gap: in `\p q r. (\x. x + p + r) 1` the lambda's body sees r as `Var(1)` and p as `Var(3)`; `free_vars`
is `[0, 2]`, so capture 0 is r (the caller's `Var(0)`), capture 1 is p (the caller's `Var(2)`), and q is skipped.

`free_vars` order is the one source of slot order on both sides: the lowering's IR env list is `build_env(free_vars)`,
which `push_closure_env` stores slot by slot, and the source's `Record(caps)` and `read_var` take the same list. A drift
between them is a false `Rejected` at the walk, not an `Accepted`, and step 3's store-order test pins it; no separate
check.

One reader (open question O4): `Src` and `cps` are term-free (they use `Machine`, `SEnv` and the table), so they move
to a `source` module in `tatic-wasm`'s `machine/`, beside `SEnv`, and `parse` and `source_fn` stay in `proof/gate.rs`.
`machine/sim/tests.rs` then builds the real `Src` and loses its copy (`Src`, `cps`, `cps_list`, `site`, `apply`,
`Dispatch`); its source-only variants (`ApplyOnce`, `ApplyStatic`) become machine-side mutants of the same mismatch.

Source nodes: `Op(row, operand, args)` replaces `Prim` and covers every row application. The row's class picks the
`cps` step: a `Word` row carries its domain guard, as `Prim` does today; a memory row goes through D3's builder; a
`Unary` row (`wrap`, `extend`) is applied. Every `Op` is built through one fallible constructor that looks its row up
and checks its class, as `parse`'s `Prim` and `If` sites do today; `Apply` checks `shr_u` and `wrap` the same way. A
missing row is `None`, so `NotCovered`. `Src` gains `Record(caps)`, read in `push_closure_env`'s order: `alloc` of 8
|caps| bytes and `extend`, the word S that D2's slot holds, then for each capture in slot order `wrap(S)` as the
address, the capture read against the memory as it stands, and `store`, threading the heap; it answers S. A capture
that is itself a load (a `Pointer` caller's capture) thus reads the heap after the earlier stores, as the machine does;
reading all captures first would build other heap terms and a false `Rejected`. `Record([])` is `Lit 0`, as the
lowering's `i64.const 0`. `Param`, `Lit`, `If`, `Call` and `Apply` stay.

Changes to `parse`, `Reading` and `cps`:

- `read_var` replaces `parse`'s `Var` rule (today only below the arity) and also reads a `VarCall`'s head, so a
  captured closure is called as a parameter is. In a body of arity a, with capture base b (a, or a + 1 under `Rec`,
  whose self binder is `Var(a)`): `Var(v)` with v < a is `Param(arity - 1 - v)`, `arity` the width; v ≥ b is capture
  j, `Param(j)` in a `Params` record and `Op("load", j, [Param 0])` in a `Pointer` record; the self binder stays
  refused as a value, as today (a self call is `SelfCall`).
- `Reading` borrows the module's records and reads a position's `EnvAccess` there, never its code (the env kind
  changes the layout, not the source's answer, and the walk checks the layout). `CombinatorCall` drops its closed-only
  condition for a `Params` callee (step 1): `Call(Some pos, caps ++ args)`. It refuses a `Pointer` callee, closed or
  capturing, which replaces `shape_check`'s y1 refusal (D1, O7).
- In a `Params(k)` record `read_var` refuses a capture rank at or past k, so `cps` never indexes `e.params` out of range.
  Any other drift between k and the capture count changes a call's width, which the shape check's stack analysis or
  the call rule's spine length rejects.
- A self call prepends the lead parameters (D1).
- A closure value is `or(shl(Record caps, 32), pos)`; the closed case's `or(shl(Lit 0, Lit 32), Lit pos)` is
  `Record([])` under the same rule. `extend` occurs once per record on each side, right after `alloc`.
- `Apply` evaluates in D6's order: the head once, as a mark; its env half `wrap(shr_u(head, 32))`, with `shr_u`'s
  guard; the arguments left to right; then `wrap(head)`, the index. It passes the env half to `SEnv::call_dyn` as the
  first argument (D1; today the value is computed and dropped).
- `source_fn`'s row-name list (`shl`, `shr_u`, `or`, `wrap`) goes: the constructor above refuses a missing row where it
  is needed, and `fast` keeps only its structural meaning.

Searched: captures read as values passed alongside (the source would not see the heap, and relating `ld heap (env +
8j)` to a value is the open "heap relation for callees", `docs/decisions/2026-11-10-v08-shape-and-any-backend.md`:
rejected by d1); a `pairing` check that k is the capture count (redundant with the width checks above: removed); a
separate `Src::Closure` node (it is `Op`s, `Record` and a literal: removed); `Unary` and `Load` nodes
beside `Prim` (one `Op` covers them: removed); a separate capture node per env kind (`Param(j)` and a load are existing
shapes: removed); the test copy of `Src`/`cps` kept and given the memory (a third place the store order must agree,
kept only for a crate boundary the move removes: removed by O4); `source_fn`'s row list extended by the five new rows
(a second statement of which rows a reading needs: removed); `Record` answering the address `wrap`ped, with `extend`
in the closure value and `pap_env` (an `extend(wrap(..))` that does not reduce on a callee's open `hp`, so two
unreduced circuits per closure made under a law: removed, D2).

### D5. The statement and the callee law, with a source memory

The source reading threads memory exactly as the machine does:

- `Hs = V^m -> Mem -> (V -> Mem -> R) -> R`, and `rel = Pi a hp heap. km a (hp, heap) = ks a (hp, heap)`.
- Callee law: `Pi d a.. hp heap km ks rel. N H tm Bm (frame a..) (hp, heap) km = N Hs ts Bs a.. (hp, heap) ks`.
- Entry statement: the same law at `hp = 0` (decision c1); `heap` stays bound. `G::binders` takes an optional fixed
  `hp`: given the literal, it builds no `hp` binder and hands the body a mark of the literal at `hp`'s index, so every
  index below holds for both forms. `statement_in` builds the entry's law with the literal; callee laws and the
  induction hypothesis stay general in `hp`, since a callee or a restart runs after earlier allocations.
  `sim.rs#closed` stays general, since it also discharges each callee's law; `sim.rs#prove` wraps `closed(entry)` the
  way `closed` discharges a callee, `\N gn R z Hp ld st. binders(fixed 0, \y. closed(entry) N .. st y)`, with the
  literal at `hp`. The guard is decision t2's syntactic check that the proof's inferred type is the statement:
  `machine/sim/tests.rs#the_probe_built_statement_is_the_inline_one` on its toy entries and
  `baseline.rs#census_gate_work` on every `Accepted` row, both from step 0, so a specialisation in the wrong place
  fails there.
- `head_tys` gains the `Hp`, `ld` and `st` binders after `N gn R z`.

Every length and index constant that moves, and the step that moves it (`m` is `G.m`):

| site | today | after | step |
|---|---|---|---|
| `statement.rs#head_tys`; `sim.rs#proof_open`'s callee hypotheses; `Ctxt::new`'s marks | `N gn R z`; `x[4..]`; `x[0], x[2], x[3]` | `N gn R z Hp ld st`; `x[7..]`; also `x[4..7]` | 0 |
| `G::binders`; its `rel_ty` call | `d, a.., mu, km, ks, rel`; `x[m + 2], x[m + 3]` | `d, a.., hp, heap, km, ks, rel`; `x[m + 3], x[m + 4]` | 0 |
| `Ctxt::law` | `mu, km, ks` at `x[1 + m]`, `x[2 + m]`, `x[3 + m]` | `hp, heap, km, ks` at `x[1 + m]` .. `x[4 + m]` | 0 |
| `G::rel_ty`, `Clauses.relate` | `Pi a mu`; `(r, km, ks, a, mu)` | `Pi a hp heap`; `(r, km, ks, a, hp, heap)` | 0 |
| `sim.rs#sim_step` return | `ma.len() == 2`, `sa.len() == 1`; `rel a mu` | `ma.len() == 2`, `sa.len() == 2`; `rel a hp' heap'` | 0 |
| `sim_step` call | `sa.len() == 3 + mc + 1`; law applied to `d, args, mu, k, ks, rel` | `3 + mc + 2`, source memory at `sa[3 + mc]`; `d, args, hp, heap, k, ks, rel` | 0 |
| `sim_step` `CH` and call (`ma.len() == 4`, `sa.len() == 4`; `ma.len() == 6`) | | unchanged | |
| `G.m` (`Ctxt::g`, `G::fixed` in `proof_open` and `closed`), `mc`; `Ctxt::new`'s and `proof_open`'s `arities` | `entry.arity` | unchanged: `arity` is the width (D1) | |
| `widen` | max of `entry.arity` | also `locals()` and each `CallIndirect(a)`'s a + 1 (D2) | 2 |
| `SEnv::call_dyn`'s set; `dynamic_set`'s key | `dynamic.get(args.len())`; `e.arity` | `args.len() - 1`; `e.arity - e.lead()` | 1 |

Step 0's check is that every count stays as it is: 31 `Accepted`, 9 `NotCovered`.
- Walk rules (`sim.rs#sim_step`):
  - return: the source's `ks` now takes the value and the memory pair; the rule compares the value and both memory
    parts, and builds `rel a hp' heap'` from the pair's parts;
  - call checks the source's memory at the call (before `ks`) against the machine's, as it checks frame slots against
    arguments;
  - after a call `cont_rel_walk` binds a fresh `a, hp, heap` for both sides, so the memories agree again by
    construction.
- Inside `cps` the memory is a Rust-level mark, like a word: the continuation takes `(value, memory)`, every node
  passes the memory on (a memory row through D3's builder), and `Call`, `Apply` and the final `ks` take it as an
  argument. Only calls and the final `ks` gain kernel binders, which keeps the cost of rows with no memory traffic
  close to today's.

`hp = 0` and `needs_hp_reset`: c1 is settled. A build whose entry law cannot be applied at the literal 0 is a failed
step, not an alternative. The host resets the pointer before every call of a fragment with `needs_hp_reset`
(`jit.rs#invoke`, `hp.set(0)`; `jit.rs` debug-asserts the `hp` export exists exactly then). `build` checks the tie
beside `shape_check`, after the source reading: a reachable record with an `alloc` row in a fragment whose
`needs_hp_reset` is false is `Rejected(Layer::Shape)`, a fact of the records and the fragment. `lower_wat.rs`'s
`needs_alloc` holds whenever a capturing closure or a partial application is made (inference from its clauses), so the
tie fires only on lowering drift; it guards only that the statement's premise is true of the host. Under the abstract
heap the premise carries no soundness weight: the proof is general in `hp`, and the faithfulness argument (Trusted
base) holds from any start, since bump allocations never overlap, a refused grow traps before the pointer wraps, and
wasm's loads and stores need no alignment. What it buys is cost: in an entry that allocates, `alloc` at the literal
gives literal addresses and a literal next `hp`, where an open `hp` builds an adder per allocation. No target row's
entry allocates (`$c0` allocates under its law, general in `hp`); step 3's `\x g. g (\y. x + y)` test does, and is
the one that exercises it. It would carry weight under O1's concrete heap, which decides addresses only with `hp` the
literal 0 (a3).

Searched: callee laws specialised to `hp = 0` (wrong: a callee runs after earlier allocations); `needs_alloc` derived
from the emitted `alloc` rows (the curried stage chains are text and still allocate, so a second clause stays; the
check in `build` is one line: chosen); a memory mark only at calls (that is what the Rust-level mark is); without c1,
an `hp`-free carrier (O1's last option). Removed: nothing beyond the opaque `Mem`.

### D6. A closure call's head lowered once (decision i1)

Every `Fast` closure call's callee, a `Read` head included, is lowered once: `node(callee); local.set S; local.get S;
i64.const 32; i64.shr_u; i32.wrap_i64; args..; local.get S; i32.wrap_i64; call_indirect`, S a scratch slot (D2). The
slot is taken before the arguments and released after the last `local.get`, so an argument's own lowering takes other
slots (the hazard `pap_env`'s comment names). The source's `Apply` evaluates the head once and in the same order
(D4): the head, its env half with `shr_u`'s guard, the arguments left to right, the index.

- It allocates once, which is what the term means.
- A `Read` head goes through the slot too: one rule, at the cost of one `local.set` and one slot per call; every
  closure-call golden moves once.
- It deletes the 2^k - 1 doubling: `ir.rs#MAX_NEST`, `compile.rs#widest_call`, the `MAX_NEST` clause of
  `proof/gate.rs#nested`, the `CallUnknown` comment on lowering twice, the cap's mentions in `jit/lower_wat.rs`'s module
  doc, `ir.rs#Dispatch`'s doc and `nested`'s doc, the test `jit/compile/tests.rs#a_closure_call_past_max_nest_stays_flat`
  (replaced, below), and `PARKED.md`, "Nested closure calls double per argument" (status "held for v0.12" under i1).
  `proof/tests/gate.rs#a_unary_closure_call_past_max_nest_is_not_covered` inverts: its four-argument call nests
  (`nested` true) and is expected `Accepted`. That is unmeasured: step 2
  measures it and step 3 again with the memory. If its work crosses the cap, the test pins `NotCovered` by the budget
  and `MAX_NEST` still goes: without the doubling, the cap is what bounds the call.
- Every `MAX_NEST` use, from a grep: `ir.rs` (the constant, `Dispatch`'s doc), `compile.rs#build` (the `widest_call`
  clause) and `#widest_call`, `proof/gate.rs` (the import, `nested`'s clause and doc), `lower_wat.rs`'s module doc,
  `jit/compile/tests.rs` and `proof/tests/gate.rs` (the two tests above). Nesting itself stays, now for every unary
  module, so `compile.rs#nest_calls`, `proof/gate.rs#nested` and `source_fn`'s `nest` parameter stay.
- The deletion is not local to the target rows: `compile::build` now nests every unary module's closure calls past 3
  arguments too, and such a module that needed generic dispatch (`needs_generic_dispatch`) stays `Fast` instead of
  going `Curried`. That is today's branch for calls of at most 3 arguments, now taken at any width. Emitted code, and
  possibly installs, change outside the census: step 2's sweep lists every term whose `Dispatch` moves from `Curried`
  to `Fast`, and a test replaces `a_closure_call_past_max_nest_stays_flat`: a unary module with
  `needs_generic_dispatch` and a four-argument call nests and stays `Fast`.
- In a loop the head slot still holds the head at the `br`; D2's restart zeroing clears it.
- It needs no memory: the walk already matches machine calls to source calls one to one. So
  `machine/sim/tests.rs#a_closure_call_with_its_head_evaluated_once_is_rejected` inverts on the same rule: a
  twice-lowered machine against a once-read source makes a machine call with no source call.
- h2 measured the head lowered once at 0.58 and 0.53 of the twice-lowered machine work, with callees inlined. Under the
  law-based walk the second evaluation is one more law application, so the ratio may not transfer.

Searched: lowering twice (keeps `MAX_NEST` and its PARKED entry, allocates twice: decided against by i1); the per-module
`$app1` helper named in the `MAX_NEST` PARKED entry (a new function kind with no source reading: rejected); a
`local.tee` (set then get, D2); `Read` heads read twice (a second rule for no fewer concepts, and not i1's wording; it
would not spare the loops either, since `tail_recursive_loop_with_if_between_closures_self_call_arg`'s head is
`call $c0`: rejected). Removed: as listed above.

### D7. The fast guard and the `Raw` lines that go

`build`'s fast guard keeps its clauses (not curried, every slot below the entry a record, no `Ins::Raw`, one arity among
`Pointer` records and closure calls). What changes is that the target rows emit no `Raw`:

| line today | becomes |
|---|---|
| `local.get $e{k}` (env read, and a self call's env push) | `local.get` row, operand k |
| `local.get $env` | `local.get` row, operand 0 |
| `i64.load offset=8k` | `load` row, operand k |
| `i32.const n`, `call $alloc` | `i32.const` row, `alloc` row |
| `local.set $envtmp`, `local.get $envtmp` | `local.set`/`local.get` on a scratch slot |
| `i64.store offset=8k` | `store` row, operand k |
| `$papenv`, `local.tee` (`pap_env`, `dynamic_apply`; the curried stage chains in `templates.rs` are untouched) | scratch slots |
| `$diva`, `$divb` | scratch slots; div's arithmetic stays `Raw` |

Printer naming (open question O3, pending, needed before step 1): `print_body` names an operand with `row.line(operand)`,
which prints `$p{i}` from the operand alone. Once env reads are rows at slot k, a `Params(k)` record's parameter j
prints `$p{k+j}`, which `print_func` does not declare, and slot 0 prints `$p0`, which today names the first parameter.
The recommended O3c names every frame slot `$p{i}`: env words first, parameters, then scratch. `print_body` is
unchanged and `print_func` loses its `$e{i}`/`$env` naming. It declares `arity` parameters, `i64` each but slot 0 of
a `Pointer` record, `(param $p0 i32)`: `EnvAccess` picks that one type, so `$ty{a}` stays `(i32, i64..)`. Every use of
that slot is already `i32` in wasm (a load's address, a self call's env argument, the loop form's `local.set 0` from
that argument), so no conversion is printed. The machine has one word type and does not see this; wasmtime does, since
the JIT suite and the lowering's differential tests compile every printed module, which validates it. The fixed
functions in `templates.rs` keep their own text and names (`$env`, `$arg`); they are not printed through `print_func`.

Searched: dropping `Raw` from the fast guard (div's arithmetic still emits it: kept); names from `Entry` passed to
`print_body` (a second naming table beside `print_func`'s: O3's option, not recommended); numeric `local.get i`
operands (every golden moves and the headers stop matching the bodies: not recommended). Removed: `print_func`'s env
naming branch.

### D8. Cost

`MAX_GATE_WORK` is 2^21 = 2,097,152 (build + check, `tatic_kernel::work()`).

Every figure below is from before the memory binders. Step 0 lands the binders and measures every `Accepted` row with
them; each target row's gate work is measured as it goes `Accepted` (steps 1 and 3) and lands in
`gate_work_census.txt`, which `census_gate_work` writes for every `Accepted` row.

| row | measured (pre-heap) | with what | unmeasured |
|---|---|---|---|
| `over_application..` literal | 0.26 of the cap twice, 0.15 once | machine side only, callees inlined, literal addresses (a3, h2) | both sides, law-based |
| `.._of_params` | 0.56 twice, 0.28 once | same (h2) | both sides, law-based |
| `oversized` | 0.78, BIG's record gated alone (j1, below) | an upper bound | the row (step 1) |
| all 31 `Accepted` rows | `gate_work_census.txt`, `gate_work_shape.txt` | today's opaque `Mem` | the memory binders on every call and return, and the three memory constructors every program binds (both land in step 0, the constructors unused, so step 0 measures their cost) |
| a `$c0`-shaped law at symbolic `hp` | none (a3 measured only a concrete heap) | | its `alloc`'s adder on an open word (step 0's spike) |

j1 (`docs/tier-cycle/`, "What blocks the last NotCovered rows") gated `oversized`'s closed record BIG alone at 0.78 of
the cap. That bounds the row from above: the entry makes no `call_indirect`, and the statement and proof build only an
entry's `callees`, so BIG's record is probably never built. Step 1 measures the row and records it; at or over the cap
is a stop, and the milestone would read 33 / 7.

The a3 and h2 numbers are upper references for a different proof shape: they inlined each callee's machine meaning
against a closed-form meaning with literal stores, so they decided addresses. The law-based walk applies callee laws and
decides none. So `_of_params` should cost about what the literal row costs (inference): its `If` sits in `$c0`'s law,
proved once in either row, and its entry only calls `$c0` and dispatches on the word; h2's 0.56 came from inlining
`$c0` into the entry, where the `If` stays a choice.

Each closure call also gains costs of its own: the env word becomes a live argument (`wrap(shr_u(word, 32))` flows into
the callee frame), one more frame slot, the lead slot in the callee's law, and D6's head slot (in a loop, two more rows
per restart for its zeroing). Each step measures its own through the gate-work goldens.

Expectation (inference, not measured): each target row costs a few per-record proofs of the size of today's census rows
(the largest today is `gcd_with_two_base_cases`, build 5,534 + check 58,839 = 64,373, 0.031 of the cap, in
`gate_work_census.txt`: no memory binders, before steps 1 and 2), far under the cap. Step 0's spike measures the
`$c0` law both `over_application` rows share; the rows themselves are first measured at step 3, and either one at or
over the cap stops it.

The binding risk is the all-row overhead on `doubling_12`: the cap's anchor, required `Accepted` by
`proof/tests/gate.rs#gate_accepts_the_fragment_table`, at 0.755 of the cap in `gate_work_shape.txt` (1.32 times
headroom). `gate_work_shape.txt`'s work is uncapped: its `self_calls_16_tail_1920` row is over the cap by design
(`a_term_over_the_budget_is_not_covered`), and `self_calls_8_tail_3000` is over it too; neither is a verdict row. Step 0
measures `doubling_12` with the memory binders before anything else lands.

## Checks

- `proof/tests/baseline.rs#VERDICTS`: the three rows `Accepted`; 34 / 6 / 0. Checked at every step's end, unchanged
  but for the rows the step moves (so the six `Accepted` loops of D2 stay `Accepted` through step 2).
  `verdicts_match`'s message "a `Raw` or heap line is `NotCovered`" becomes "a `Raw` line is `NotCovered`" in step 3,
  which models the heap. New in step 3: a pin that `calls_a_capturing_closure_picked_by_if` is refused at its non-tail
  `If`, since g1 makes that refusal a decision. The gate's reason is the generic "outside what the source reading
  takes", so the pin is a source-reading test: `source_fn` is `None` on the refused position's term, and `Some` on the
  same term with the argument-position `If` replaced by its `then` arm.
- `proof/tests/baseline.rs#BASELINE` has no verdict column (`installs`, `compiled`, `specialised`, `tree`). Step 1
  re-measures `oversized`'s row with `print_baseline_rows` and edits it to what it is, no flip assumed: it is
  `installs: false, compiled: 0` today, and `measure` counts an install through `JitEngine::apply`, whose typing and
  sample checks come before the gate, so it may stay so. It is not in `HELD_OUT`, which stays as it is. The two
  `over_application` rows already install (through `kernel_verify`), so their rows should not move in step 3; if they
  do, stop. The gate-work census gains the three rows.
- The sweep, after each of steps 0 to 3 (each changes the statement, emitted code or what the source reading takes):
  the gate runs over every term the JIT suite (`jit/tests.rs`) installs, before and after the step. It requires that
  every term `Accepted` before stays `Accepted` and still installs, that none goes `Rejected`, and that `BASELINE`'s
  `installs`, `compiled` and `specialised` do not move but for the step's target rows. Only `VERDICTS` rows are pinned:
  a term outside it may move `NotCovered` to `Accepted` (D1, D2 and D7 make more shapes coverable), and the step lists
  each such move. An `Accepted` row
  pushed over the cap goes `NotCovered`, and `jit.rs#prove_install`'s `kernel_verify` declines any term that
  `calls_a_parameter`, so this is a lost install even with no `Rejected`. The step reports each `Accepted` row's work
  delta against `gate_work_census.txt`, and `doubling_12`'s against `gate_work_shape.txt` as the margin. Step 2's sweep
  also names the terms whose code or install changes through the nesting, and every term whose `Dispatch` moves from
  `Curried` to `Fast` (D6). The lowering's differential tests
  (`testing/ir_fuzz.rs`) run after steps 1 to 3 too.
- Stale coverage claims: steps 1 and 3 grep `crates/` for `NotCovered`, "not covered" and "Raw or heap line" in tests
  and comments, and fix each claim the step falsifies in its own commit, e.g.
  `lower_wat.rs#env_word_loops_run_and_match_eval`'s "These terms are `NotCovered`" (its direct `Params(1)` loop is
  coverable from step 1, its `Pointer` loop from step 3).
- `proof/tests/gate.rs` (935 lines, near `size_check`'s 1000; new gate tests go in a new `proof/tests/capturing.rs`
  from step 1):
  - step 1: `a_record_with_an_env_parameter_is_rejected_by_the_shape_check` becomes an acceptance test of a `Params(1)`
    record that reads its capture; `a_direct_call_into_a_pointer_record_is_refused` (factorial's non-tail self call
    under a `Pointer` flag) becomes a source-reading test: a direct call into a closed `Pointer` callee is
    `NotCovered` (D1's table); `a_pointer_record_passes_the_shape_check` still passes, but its `get(0)` now reads the
    env slot, so it moves to `get(1)` and its `arity` to 2; the three tests that assert a `Pointer` record's arity 1
    (`a_pointer_record_calling_its_own_arity_pairs`, `a_closure_call_at_another_arity_is_not_covered`,
    `a_unary_closure_call_past_max_nest_is_not_covered`) assert the width 2. a3's spike
    broke two `sim` tests on the padding rule by putting `$env` past the parameters, which D1 rejects, and slot 0 does
    not touch that rule. New: factorial's code moved by hand to the `Pointer` layout (env word in slot 0, the self call
    passing it) is `Accepted` (O7; machine layer only, D1's table);
  - step 2: `proof/tests/modules.rs#a_padding_slot_read_is_rejected` expects the walk's rejection, not `Layer::Shape`
    (D2); new beside it, a `local.get` at `arity` plus the body's instruction count is `Rejected(Shape)`;
    `a_unary_closure_call_past_max_nest_is_not_covered` inverts (D6);
  - step 3: `what_cps_cannot_take_is_not_covered` loses its capturing-closure case (`\x g. g (\y. x + y)`), which
    becomes an `Accepted` test; the non-tail `If` cases stay.
- `machine/sim/tests.rs`:
  - step 0: the copy of `Src`/`cps` goes (D4, O4); `ApplyOnce` and `ApplyStatic` become machine-side mutants;
    `the_probe_built_statement_is_the_inline_one` must still pass;
  - step 1: the `Pointer` fixtures (`dyn_records`, `a_dynamic_cycle_is_found`, `prove_refuses_a_dynamic_cycle`) read
    their parameter with `get(0)`, which becomes the env slot; they move to `get(1)`, and their `arity` fields gain the
    env slot. New: a `Pointer` record with the
    env word and one parameter is found by `call_dyn` (D1); a closure call wider than every record, with an empty
    dynamic set (D2's `widen` clause);
  - step 2: `a_closure_call_with_its_head_evaluated_once_is_rejected` inverts (D6).
- Test helpers that encode the call shape: `testing/ins_mutate.rs` and `proof/tests/loop_form.rs#call_form` read the
  width as `arity` already, so f1 moves neither (D1); step 2 adds the zeroing run to `call_form`'s suffix (D2). Each
  step is not done until its helpers' tests pass.
- Printer tests: step 1, `print.rs#call_prints_by_the_tail_rule`'s `$e0` and
  `lower_wat.rs#a_directly_called_capturing_combinator_takes_its_captures_as_parameters`' `(param $e0 i64)` become
  `$p{i}` names (`print_body_shapes` does not move under O3c); step 2, `call_prints_by_the_tail_rule` loses the four
  locals, `baseline.rs#every_function_header_declares_the_scratch_locals` becomes "the header declares exactly slots
  `arity .. locals()`", and `jit/tail_rule_tests.rs` takes `print_func`'s header instead of writing the four locals
  by hand.
- `wasm.rs#wasm_rows_are_closed_and_typed` types the three memory rows at their closed-over-heap type (D3).
- `jit/op_table_tests.rs` gains a wasmtime check of the memory rows on the real `$alloc`: `alloc` answers `hp` and bumps
  it by the size; a `store` then a `load` at the same address and offset answers the word; stores at different offsets
  of one record do not interfere.
- New in step 3: `build` answers `Rejected(Layer::Shape)` on an allocating record when `needs_hp_reset` is false (the
  `\x g. g (\y. x + y)` fragment with the flag cleared, D5); the source's `Record` and the
  lowering's `push_closure_env` store captures in one order, on a `Pointer` record that makes a closure of two of its
  own captures, so the second capture's load reads the heap after the first store (D4).
- Mutants, each expected `Rejected` by the shape check, the walk or the kernel, never `NotCovered`
  (`proof/tests/gate_mutants.rs`, and `proof/tests/loop_form.rs` for the loop form):
  - step 1: the env word in the wrong slot; a `Params` capture read one slot off;
  - step 2: a loop form that skips the zeroing, on `tail_recursive_loop_with_if_between_closures_self_call_arg`, whose
    head slot holds the head at its `br` (D2); the head lowered twice against a source read once; a scratch slot that
    collides with a parameter;
  - step 3: a wrong store offset; a dropped store; a store of another capture's value; a wrong load offset; an `alloc`
    size too small; an `alloc` with an operand (shape); the pack's shift changed.
- Goldens that move, by step: step 0, the two gate-work goldens (memory binders); step 1, every `.wat` golden with a
  `Pointer` record (O3c renames `$env` to `$p0` and shifts the parameters) or a capturing record, and the gate-work
  goldens (one more frame slot and a live env argument per closure call); step 2, every `.wat` golden (the four locals
  go; the head slot), with the restart zeroing in the four loop goldens of D2 (`iterate`,
  `closure_typed_loop_carried_parameter_loop`, `inconsistent_arity_loop_carried_parameter_loop`,
  `tail_recursive_loop_with_if_between_closures_self_call_arg`), and the gate-work goldens again; step 3, the gate-work
  goldens and the goldens whose records allocate.
- Guards for the drift removed: `layout`, `size` and `test_placement` run at every step (`lower_wat.rs` is 773
  lines and `machine/prog.rs` 570, and steps 2 and 3 add to both). New: a check under `scripts/check/` with its
  `_check_check.sh`, failing on a `raw(...)` call in `crates/tatic/src/jit/lower_wat.rs` whose first text argument,
  a literal or a `format!` string, begins `local.`; its `_check_check.sh` holds both forms. It lands in step 2, when
  the last such line goes. Step 3 widens it to `call $alloc`, `i64.load`, `i64.store` and `i32.const`. No allowlist;
  `templates.rs` is text by decision and out of its scope.
- `docs/TOUR.md`: the `machine.rs` entry, the `Entry` and `EnvAccess` glossary terms, the dynamic call and the source
  reading's new home gain the width and `lead()`, `locals()`, the memory and the `source` module (O4's move, step 0);
  `bash scripts/check/tour_check.sh` before each such commit.
- Docs check, with `bash scripts/check/cite_check.sh` and `tour_check.sh` after each step's doc edits:
  - step 0: its numbers go in a new section file of chapter 15, the next number, indexed in
    `docs/tier-cycle/README.md`;
  - step 1: `oversized`'s build + check goes into the j1 paragraph of "What blocks the last NotCovered rows", which
    changes nowhere else unless the number contradicts its upper-bound wording; that doc's blocker and mechanism tables
    lose `oversized`'s row and the first mechanism's; `PARKED.md`, "Dead env pushes before a loop-form `br`" goes and
    "Direct calls into `Pointer` records" shrinks (D1);
  - step 2: grep `MAX_NEST`, "MAX_NEST is 3" and the nest-doubling wording across the findings (index
    `docs/tier-cycle/README.md`), `docs/TOUR.md` and `PARKED.md`, and fix or annotate every hit (known: "Unary closure
    calls nested"'s "The cap" bullet; `PARKED.md`, "Nested closure calls double per argument", which goes);
    `PARKED.md`, "Scratch locals (`local.set` past the parameters)" goes (D2);
  - step 3: the blocker and mechanism tables lose the two `over_application` rows; `PARKED.md`, "The heap relation on
    the frame (after v0.8)" goes and "Allocator bounds and the 32-bit allocation pointer" is added (Trusted base);
    "An over-application row's heap under the work cap: a spike" gains a line pointing to the rows' measured work.

## Trusted base

Added:

- The meanings of `alloc`, `load` and `store`, as a bump allocator and a heap of 8-byte cells, and that wasm's memory
  is one instance of the abstract heap (or, under O1's concrete option, the select circuit). The wasmtime check covers
  the bump and read-after-write.
- The source reading's layout: captures in `free_vars` order, records allocated where the lowering allocates them. The
  source's answer depends on loads, so its faithfulness to the term rests on a semantic argument the kernel does not
  check: with a bump allocator, from any start, each record is fresh and its cells hold the captures when they are
  read. A record's `EnvAccess` is read from the untrusted records (D4), but only picks the layout the reading predicts,
  which the walk checks against the machine's, so a wrong value yields `Rejected` or `NotCovered`, never `Accepted`.
- The host's reset (`jit.rs#invoke`), now tied to the gate by `build`'s check.
- The `Pointer` flag as dispatch semantics (D1).
- Out of memory is outside the proof. `$alloc` drops `memory.grow`'s result, so a refused grow goes unnoticed and the
  next store past the memory traps; `hp` is an `i32` in wasm and a word in the model, and they part only past 2^32, after
  that trap (inference). A trap is no answer, not a wrong one. A PARKED entry, "Allocator bounds and the 32-bit
  allocation pointer", with the trigger "a row that allocates near the memory limit, or an allocator change", lands in
  step 3's commit.
- The word-cell model: an address is a word and an offset a separate literal (D3), so the model's only address
  arithmetic is `alloc`'s `hp + size`; wasm's instance of `ld heap a off` is the cell at wasm's own unwrapped
  effective address `a + off`. `hp + size` matches wasm's `i32` pointer below 2^32 (the trap above). The premise
  `hp = 0` carries no weight here under the abstract heap (D5).
- The statement's new shape (`statement.rs`, trusted): `Hp`, `ld` and `st` binders in `head_tys`; `hp` and `heap` in
  every law and in `rel`; the memory argument in `Hs`; `Entry.arity` as a record's width (lead + the source's count) and
  the dynamic sets keyed by closure arity (D1), scratch slots 0 at a call and at a
  restart; the entry's law stated at `hp = 0` while callee laws and the induction hypothesis stay general in `hp`.
- The source reading's new home (O4) moves trusted code between crates without changing it.

Unchanged: the CPS reading of the term, `CH`, the table's other rows.

## End-state fit

| change | where | replaces | deletes |
|---|---|---|---|
| one source reader (O4) | `tatic-wasm` `machine/`, a `source` module beside `SEnv` (`Src`, `cps`); `proof/gate.rs` keeps `parse`, `source_fn` | the test copy in `machine/sim/tests.rs` | that copy's `Src`, `cps`, `cps_list`, `site`, `apply`, `Dispatch` |
| `Entry.arity` as the width, `lead()`, env words as leading slots (O8) | `machine.rs#Entry`, `#shape_check`, `#dynamic_set`; `machine/statement.rs#SEnv::call_dyn`; `machine/prog.rs` (closure call unpack); `proof/gate.rs` (`pairing`, `nested`, `build`'s arities); the source reader's `cps` (`Apply` passes the env word) | the env special case, the `Params(k>=1)` and y1 refusals in `shape_check` (y1's moves to `parse`, O7) | `unpack_indirect`; PARKED "Direct calls into `Pointer` records" shrunk to `parse`'s refusal, not deleted |
| env reads as rows, self call passes env words | `jit/lower_wat.rs` (`read`, `SelfCall`, `arity` set to lead + a) | `Raw` env reads, the dead pushes | PARKED "Dead env pushes before a loop-form `br`" |
| an empty env as `i64.const 0`, a record's value as its `i64` slot | `jit/lower_wat.rs` (`push_closure_env`, `pack`, `pap_env`) | the `extend` in `pack` and `pap_env` | that `extend` |
| printer naming (O3c) | `print.rs#print_func` | `$e{i}`, `$env` names | the env naming branch |
| scratch slots and one allocator | `machine.rs#Entry` (`locals()`, derived from the code); the lowering's function context; `print.rs#print_func`; `shape_check`'s `gets` bound | `$envtmp`, `$papenv`, `local.tee`, `$diva`/`$divb` as text in `lower_wat.rs`; the arity bound | the four unconditional locals; PARKED "Scratch locals (`local.set` past the parameters)" |
| a restart zeroes the scratch slots | `jit/lower_wat.rs#loop_form` | nothing | nothing |
| head once (i1) | `jit/lower_wat.rs` (`CallUnknown`), the source reader's `cps` (`Apply`) | the twice lowering | `MAX_NEST`, `widest_call`, the nest clause, the cap's doc mentions, one test, PARKED "Nested closure calls double per argument" |
| memory: `hp`, `Hp`, `ld`/`st` binders | `machine/prog.rs#mem`, `machine/statement.rs` (`head_tys`, laws) | opaque `Mem` | the opaque `Mem` |
| rows `alloc`, `load`, `store`, three classes and constructors (O6), one builder | `ops.rs`, `wasm.rs#table`, `machine.rs#Class`; `machine/prog.rs` (`ctor_list`, `ctor_ty`, `interp`, `MeaningEnv`) | `Raw` lines | PARKED "The heap relation on the frame (after v0.8)" |
| source memory, laws with memory | `machine/statement.rs` (`SEnv`, `SrcFn`, `G`, `Clauses`), `machine/sim.rs` (`sim_step`, `cont_rel_walk`, `prove`) | the memory-free source | nothing |
| capture reading, `Op`, `Record` | the source reader (`Src`, `cps`); `proof/gate.rs` (`Reading`, `parse`, `source_fn`) | `Prim`, the closed-only rules | the "outside what the source reading takes" refusal for these shapes; `source_fn`'s row-name list |
| premise tie (fires only on lowering drift) | `proof/gate.rs#build` | the reset as an unchecked fact | nothing |
| allocator bounds | `PARKED.md` | an unstated gap | nothing (PARKED entry added) |
| guard against `Raw` scratch and memory lines | `scripts/check/` (new check and its `_check_check.sh`) | nothing | nothing |

## Left to the builder

The order. Each step is committed and ends green: `VERDICTS` (34 / 6 / 0 only after step 3; before it, today's
verdicts but for the rows the step moves) and the sweep as in Checks. Each step reports the gate-work goldens' diff per
row (build + check, deterministic counts) and stops if any `Accepted` row, `doubling_12` included, crosses the cap, or
a target row it moves measures over the cap. A stop is reported with the number; no row is shrunk to fit.

0. First a throwaway spike in a scratch worktree (as a3 was), not committed: the least of D3 and D5 that gates one
   record under the abstract heap with `hp` a binder (the `Mem` pair, the `Hp`, `ld` and `st` binders, the three rows
   and their constructors, the source's memory continuation), and a hand-built `$c0`-shaped record (two parameters,
   allocate 16 bytes, store both, answer the packed word) paired with a hand-built `Src` (no
   `parse`). That is the law both `over_application` rows share (their `$c0` is the same record); it measures the
   law's build + check, beside a3's, and `doubling_12` with the binders. At or over the cap, stop and ask before
   anything lands. Then the source reader's move (O4), its own commit, then the memory binders and the three memory
   classes and constructors, unused, threaded through the laws, the walk and `cps`'s continuation (D5); no rows, no
   verdict change (31 / 9). It measures `doubling_12`, the census total and every `Accepted` row against today
   (Checks, "Docs check", for where the numbers go). Stop: if `doubling_12` crosses the cap, the user decides between
   the cap and the design, since the cap is anchored to `doubling(12)` (`proof/gate.rs#MAX_GATE_WORK`, decisions b1
   and e1); the commit is then reverted.
1. f1 and the open direct call: `arity` as the width and `lead()`, env and parameter reads as rows at their slots
   (`gets` bounded by `arity` until step 2 rebases it), O3's naming, `read_var` for `Params` captures with its bound,
   `CombinatorCall` with free variables for `Params` callees and its `Pointer`-callee refusal, the removal of
   `shape_check`'s `Params(k >= 1)` and y1 refusals, the y1 PARKED entry shrunk (D1), `Apply` passing the env word,
   and `dynamic_set` keyed by closure arity with `call_dyn` indexed by `args.len() - 1` (without the last two every
   `Fast` closure row fails the call rule once slot 0 holds the env word), with the test changes of Checks. This moves
   `oversized`; first check, its build + check (D8).
2. Scratch slots and the head once (D2, D6): `locals()`, the allocator, the rebased `gets` bound, the restart zeroing
   with its mutant on a real loop, and the cap's deletion. Emitted code changes for every function and closure call,
   and for unary modules with a call wider than 3 the nesting too; no census verdict changes (the six loops of D2 stay
   `Accepted`).
3. The memory rows: `alloc`, `load`, `store` in the table (their classes and constructors landed in step 0), `$env`
   loads, `Record` and `Op`, in one change. This moves both `over_application` rows; each one's build + check is
   recorded, and over the cap is a stop. If a comparison is not syntactic (D3's "the walk never has to decide an
   address" fails), stop: O1's concrete heap, which decides
   addresses by computation only with `hp` the literal 0 (a3), comes back to the user as a decision, with the cap.

Each step's test changes are listed by step in Checks.

Also left to the builder: the names of the new `Class` variants, of the memory builder and of the source module.

## Risks

- The memory binders push `doubling_12` (0.755 of the cap) over the cap. Mitigation: the Rust-level mark (D5); step 0
  measures it first, in a commit that reverts cleanly.
- Steps 1 and 2 widen frames and add per-call work (D8) on top of the binders. Mitigation: each step's measured counts
  and its stop.
- A comparison that is not syntactic: if the two sides build their memory terms through different paths (an `extend`
  or `wrap` applied on one side only), def_eq has to reduce through `st` on an abstract heap and fails. Mitigation: one
  builder (D3) and one source reader (O4); otherwise step 3 stops for a decision.
- Known incompletenesses (equivalent code still `Rejected`): stores of one record in another order; the head lowered
  once against a source read twice, or the reverse. Both are lowering changes that would have to move the source with
  them.
- Run-time cost in hot loops: D1's env sets, D2's restart zeroing, D6's head slot and the `extend`/`wrap`s add
  instructions per iteration, unless wasmtime drops dead stores (unchecked); v0.9's value was loop speed (ROADMAP,
  `pfl-bench-b1`). Steps 1 and 2 each record an untimed instruction-count A/B (ICOUNT.md) of that closure loop, before
  and after; a rise is reported, not a stop.
- The trusted semantic argument for the source's loads (D5, trusted base) is new and unchecked by the kernel. A source
  and lowering that allocate wrongly together are caught only by `jit.rs#verify`'s sample battery against the
  evaluator, which every install runs first (`BASELINE`'s `installs` pins the three rows). A second reading that passes
  captures as values (D4's rejected option) would check it universally, at the cost of the heap relation the decision
  doc leaves open.

## Decisions

The user's decisions c1, d1, e1, f1, g1 and i1 are recorded in `ROADMAP.md`'s v0.12 block; each D section cites the
ones it applies.

## Open questions

- **O1 The heap's representation** (open, needed before step 0).
  - (recommended) An abstract heap: a quantified carrier `Hp` with `ld`/`st` as statement binders. It decides nothing,
    the statement holds for every memory model, and it adds no circuit to the trusted base. Con: a row that reads back
    its own store needs the concrete form.
  - A concrete `V -> V` with a bitwise word select. Pro: reads back stores. Con: a select circuit and an address bit in
    the trusted meanings; addresses decided only with `hp` literal (a3).
  - The a3 CPS heap. Rejected: it needs function extensionality under the walk.
  - (not offered, c1 binds) An `hp`-free carrier: `Mem` one abstract sort with `al` (address and bump), `ld` and `st`.
    Pro: no `hp` binder in any law, no adder on an open `hp`, no fixed-`hp` path in `G::binders`, no `sim.rs#prove`
    wrapper and no `needs_hp_reset` tie. Con: c1's premise cannot be stated. Under the recommended option c1 costs those
    four pieces and is exercised by one step-3 test (D5).
- **O2 Where `$env` lives** (recommended and applied in D1, which rejects the alternative; needed before step 1).
  - (recommended) Slot 0, as D1. It matches wasm's numbering and stack order, and deletes the dead pushes.
  - A slot past the parameters, as in a3. Rejected: the padding rule changes and the local numbering diverges.
- **O3 Printer naming** (open, needed before step 1).
  - (recommended) O3c: every frame slot is `$p{i}`, env words first. `print_body` and `ops.rs#local_get_row` are
    unchanged, `print_func` loses its env naming branch, and there is one naming rule. Con: the readable `$e0`/`$env`
    names go, beyond f1's "the printer's naming"; capturing records' goldens move.
  - Numeric `local.get i`. Con: every `.wat` golden moves, and the headers' names no longer match the bodies.
  - A naming context from `Entry` passed to `print_body`. Pro: readable names. Con: a second naming table beside
    `print_func`'s.
- **O4 Where the source reader lives** (open, needed before step 0; it moves a module boundary).
  - (recommended) `Src` and `cps` move to a `source` module in `tatic-wasm`'s `machine/`, `parse` and `source_fn` stay
    in `proof/gate.rs` (D4). Pro: one reader for the gate and the sim tests, so the store order and the memory
    threading are written once. Con: the sim tests' source-only variants become machine-side mutants.
  - Keep the copy in `machine/sim/tests.rs` and give it the memory too. Con: a third place `Record`'s store order must
    agree, kept only for the crate boundary.
- **O5 Scratch slots across `Br`** (open, needed before step 2: six `Accepted` loops hold a head slot at their `br`, D2).
  - (recommended) The loop form zeroes the record's scratch slots before `br`, so a restart builds the frame a call
    builds and the padding rule stays one rule (D2). Pro: no proof change; a lowering-only line in `loop_form`. Con: two
    instructions per scratch slot per iteration, unless wasmtime drops them as dead stores (unchecked; Risks).
  - O5d: the law quantifies every scratch slot as a machine-only argument; the call rule passes the callee frame's
    zeros, a restart passes what the body left, and a stale read fails the walk by itself. Pro: no run-time cost, and
    the statement says scratch is dead at entry. Con: a new kind of law argument in the trusted statement, and one
    binder per scratch slot in every law of a closure-calling record (all of them after D6), on every such row's work.
  - `NotCovered` for a record with scratch slots and a `Br` (a stopgap). Rejected: it turns the six loops
    `NotCovered`, against the milestone's 34 / 6 / 0.
  - Read heads lowered twice, a slot only for other heads. Rejected: not i1's wording, and
    `tail_recursive_loop_with_if_between_closures_self_call_arg`'s head is `call $c0`, so it still holds a slot.
  - `shape_check` proves def-before-use for scratch slots and the restart skips their padding check. Con: a dataflow
    check in the trusted shape check.
- **O6 The memory rows' classes and constructors** (open, needed before step 0, which lands them; trusted core, D3).
  - (recommended) Three classes, one leaf constructor each (`Ctor::Leaf(Class)` as today, ctor_list 9 to 12), each
    constructor typed by its row's meaning; `MeaningEnv` gains the `Hp`, `ld` and `st` marks. Pro: keeps "one leaf
    constructor per class", and each meaning keeps its own type. Con: three more binders in every program (measured at
    step 0).
  - Three classes, two constructors: `alloc` and `load` share one through a class-to-constructor map, `load` returning
    the memory unchanged. Pro: one binder fewer per program, the fallback if step 0's overhead is tight. Con: a second
    key beside `Ctor::Leaf(Class)`.
  - One `Class::Mem` with a tag. Rejected: a constructor fixes one stack shape, and `load` and `store` differ.
- **O7 Where a direct call into a `Pointer` record is refused** (recommended and applied in D1; needed before step 1).
  - (recommended) In `parse` only: `CombinatorCall` refuses a `Pointer` callee (`NotCovered`), and `shape_check`'s y1
    refusal goes. Pro: one refusal, in the layer that cannot read the callee's env word; a non-tail self call of a
    `Pointer` record, which passes its env word, becomes covered. Con: terms outside `VERDICTS` may move (the sweep
    lists them).
  - Keep y1 in `shape_check` beside `parse`'s refusal. Con: two layers refuse one case, and the shape-level one refuses
    the correct self call; its reason ("`Call` pops one word too few") is gone once the width counts the env word.
- **O8 What `Entry.arity` counts** (recommended and applied in D1; needed before step 1; it reads f1 and changes an
  interface).
  - (recommended) The width, lead + a, with `lead()`; the source-side readers subtract the lead. Pro: the trusted
    machine and the test helpers read the field they read today, and two trusted sites (`dynamic_set`, `call_dyn`)
    learn the lead. Con: the gate's `pairing`, `nested` and `build` subtract it, and the `Pointer` fixtures and three
    gate tests change their arities.
  - The source's count a, beside `slots()` for the width. Pro: the gate's readers do not change. Con: about nine
    trusted sites and three test helpers move to `slots()`, and a record has three numbers.
