---
status: active
---

# A let as a frame slot (design)

Design for the v0.20 milestone in `ROADMAP.md`.

## Intent

An applied lambda that the specialiser leaves in a term compiles today to a second function and a call. A word that
is computed once and read several times needs a frame slot, not a function. After this work a lambda that meets "The new shape" is read
inline: its values are computed where the source binds them, held in scratch slots of the enclosing function and read
at each use, and the gate proves that code against the source term. There is then one rule for a bound word: the rule
that substitutes an operator argument used once and reached first (v0.18) goes.

## What there is today (read 2026-12-30, at 1fa981d8)

- The language has no `let` term: `(let (x v) b)` is `App(Abs b, v)` (`docs/syntax.md`).
- `crates/tatic/src/jit/shape.rs#classify` gives an application whose head is a literal lambda or `rec`
  `Shape::CombinatorCall`. Four readers dispatch on it: the flow walk (`crates/tatic/src/gate/reach.rs`), the use scan
  (`crates/tatic/src/gate/reach/scan.rs`, whose match ends in a wildcard), the builder
  (`crates/tatic/src/jit/compile.rs#build_node`) and the gate's source reading (`crates/tatic/src/gate.rs#parse`,
  which answers `Src::Call`). The lambda is a module position; the builder emits `Node::CallKnown`. A test oracle,
  `crates/tatic/src/testing/closure_trace.rs`, has its own reading of an applied lambda and indexes the same
  positions.
- A de Bruijn index is decoded (parameter if below the arity, then the self binder, then a capture by rank) in three
  copies with three result types: `reach.rs#var`, `gate.rs#read_var`, `compile.rs#build_read`. `scan.rs#binder` and
  `crates/tatic/src/verify/decompile.rs` have their own readings; the second is separate by rule.
- The specialiser (`crates/tatic/src/jit/specialise.rs#reducible`) takes a spine's arguments all or none. A step is
  `Step { kind, redex }`; the checker (`crates/tatic/src/verify/spec_check.rs`, `Kind::BetaV`) and
  `specialise.rs#replay` recompute the contraction from the redex alone, substituting every argument, outermost
  binder first.
- The machine's source form (`crates/tatic-wasm/src/machine/source.rs#Src`) has no binder; `cps_args` already
  evaluates a list of arguments in order and marks each.

## Probes

- The first probe: `PARKED.md`, "A `let` as a frame slot" (the slot must be set where the source binds the value).
- Runs `2026-12-30-v20pos-let3` and `-let4` (`docs/runs/2026-12-30/patches/v20_position_probe.patch`, 13 source
  lines): a one-value `Src::Let` read by position, at widths 8 and 64. Proved: a held word, sibling lets (one slot
  reused, and two), nested lets, a let in each arm of an `if` with more source after it, values that are an `if`, a
  `mod`, a `load`, an `alloc` and a call, and a slot set and read in each turn of a loop. Refused: every wrong-slot
  control, a stale slot passed on in a loop (`-let4`), and every recomputation except a `load` with no store between.
- Not probed: the chain form below (several values, a let inside a later value), and everything in `crates/tatic`,
  which is designed here from reading the code.

## Decisions (the user's, 2026-12-30)

Searched: for each part, what would have to be true for it not to exist. Removed: a `let` term (the applied lambda
is it); an analysis of kinds; a second variant and an id map in the machine's source form; a new checker kind; the
v0.18 rule and what only it used. Not removed: a new shape in four readers (three of them first share one index decoding), and a read
kind for a bound word in the IR.

1. **Which applied lambdas**: the rule is "a saturated applied lambda that is not a `rec` is read inline", built in
   v0.20 for the terms "The new shape" names; every other applied lambda keeps today's second function, and widening
   later is deleting a condition there. Rejected: every value at once (unprobed in `crates/tatic`); word values
   chosen by the reading's kinds (solved after lambdas are numbered: two passes, and both paths stay for good); a
   syntactic rule as the end state. A compiler-pass inline, the usual shape elsewhere, would be a second proof beside
   the gate's; reading the lambda inline in the gate's own source form is this repo's.
2. **The v0.18 substitution rule**: deleted. Rejected: keeping both; the prover treating a repeated pure term as one
   site.
3. **The bound word in the machine's source form**: read by position. Rejected: ids in a mutable map.
4. **The other arguments of a spine**: the value arguments the occurrence rule allows are substituted, in one masked step. Rejected: a slot for every
   argument; reducing only a prefix; reading a value argument as an alias.

## Design

### The specialiser and its checker

- `Kind::BetaV` carries a mask, one bit per argument (a `u64`; `reducible` makes no step of a spine of more than 64 arguments, accepted). The
  checker accepts a step whose masked arguments are all values (`is_value`: a variable, a literal, a lambda, a `rec`)
  and whose mask is not empty and names no argument past the spine's. A full mask over a spine of values is today's step.
- The contraction: for a spine `(λx1 .. xn. b) a1 .. an`, each masked `xi` is replaced in `b` by `ai` lifted over
  every binder of the chain that remains, the masked binders and arguments are dropped, and the rest keep their
  order. Each `ai` is outside every binder of the chain (`docs/syntax.md`). It is one statement coded twice, since the
  checker shares no substitution with the specialiser by rule; a differential test compares the two on random masks.
- Sound under call-by-value with errors by the checker header's own argument for a value: evaluating one has no
  effect and cannot trap or diverge, so moving it past another argument changes no order of errors. A kept argument
  is not moved, and is still evaluated when its binder is unused.
- `reducible` chooses the mask: a variable or literal always, a lambda or `rec` under today's occurrence rule (which
  stops a capturing closure being written at every use), so a closure that rule keeps stays bound, and its spine a
  call. A spine with an empty mask is no step.

### One decoding of a variable

First, as its own change with no change of behaviour: one function in `shape.rs` decodes a de Bruijn index in a scope
(arity, whether a `rec`, a let depth) into parameter, self binder, capture by relative index, or bound word by level.
`reach.rs#var`, `gate.rs#read_var` and `compile.rs#build_read` map its answer to their own results, and `classify`
takes the scope in place of its arity and self index.

### The new shape

`classify` gains `Shape::Let { values, body }` for an application where all of these hold; anything else keeps
`Shape::CombinatorCall`, the whole spine:

- the head is a literal `Abs` chain, not a `rec`, with exactly as many arguments as binders;
- every argument is a `Term::Prim`, whatever its operands (a variable or literal left at a step cap declines; so does
  a call or an `if`, whose kind is not known from the term);
- the body holds no lambda and no `rec`. So it creates no closure and holds no further let: a let's body is at let
  depth n, the chain's length, and everything else at 0. No capture list sees a let depth.

The third condition is a fact of the term, computed once per term hash; the plan picks its home (the store, or a
memo the readers share).

A let is no module position and draws no occurrence. Every reader takes the values in chain order, each in the scope
outside the chain, and then the body, where the binders are levels 0 to n-1, outermost first. Call sites in the
values and the body are the enclosing function's, in that order. A call whose head is a bound word declines in every
reader (`Why::Kind`): a word is no closure.

- A let's result is its body's: the flow walk gives the body the let's own `scan` hint and the use scan its `ctx`, as
  each does for an `if` arm; a value is walked as a number.
- Flow walk: a fresh flow slot per binder, joined to its value's.
- Use scan: an arm that pushes one non-parameter binder per value, in place of the wildcard, so a missing arm cannot
  compile.
- Builder: `Node::Let { values, body }` and `Read::Bound(level)` in `crates/tatic/src/jit/ir.rs`. A parameter read
  lowers to a fixed offset; a bound word's slot is whichever was free, so it is its own read kind. `ir::check` carries the let depth, and
  `Node::children` lists the values, then the body.
- Gate: `parse` answers `Src::Let` and reads a bound word as `Src::Param(width + level)`, the width counting env
  words.
- Decompile: `Node::Let` reads back as the applied lambda, the same term hash; its own reading gains the depth
  (parameter, env and self indices shift by it in a body), and its "a body has no binders" rule is rewritten.
- `closure_trace.rs`: values then body, with no lambda entry.

### The lowering

`crates/tatic/src/jit/lower_wat.rs` already has the discipline (`FnCx::take` and `release`, as a closure call holds
its head): for each value in order, lower it, take a slot, `local.set`; when the chain is done, enter its slots in the
table that a bound read indexes by level; lower the body; release in reverse. `release` emits no code, so a let in tail position leaves its body's last
instruction in tail position. Which slot a level gets is the lowering's own business: the prover compares values at
reads.

### The machine's source form

`Src::Let(values, body)`: `cps` evaluates the values with `cps_args` in the outer environment, then runs the body
under a copy of the environment with their marks appended to `params`, from the memory after the last value, with the
same continuation. `SEnv` gains `#[derive(Clone)]` and `bind`; the arm marks the memory after the last value itself. `Src::Param` is unchanged. So `params.len()` is the width
plus the let depth wherever a `Param` is read. The probe's cases become permanent sim tests, with two more: a chain
of two values, and a let inside the second. The machine form is more general than v0.20's shape (it nests); the
shape is what limits v0.20.

## Measure of done

Beyond `ROADMAP.md`'s "Done when":

- First, with a throwaway patch of the mask: over the 800 compositions that keep a callee, count those whose every
  spine meets "The new shape", and separately the spines lost to each condition. Fewer than all 800 widens the shape
  or amends the "Done when" before the build.
- The census and the typed family are replayed twice against today: with the mask and the v0.18 rule, then with the
  mask and without it. Each replay reports installs, functions, and steps by kind. A term that installs today and no
  longer does blocks the change that lost it, as does a distribute or fold step that disappears, and as does a term
  whose function count rises once the v0.18 rule is gone (an operator argument used once in a body that holds a
  lambda is substituted today and would become a call). That last case goes back to the user: keep the rule for it
  (and with it what "End-state fit" deletes), or widen the shape to a body whose closures capture no chain binder. The mask alone changes spines that are no
  lets (a callee loses its value parameters), which the first replay shows. Trace lengths are read against
  `MAX_STEPS` and `MAX_NODES`. The `_specialised.wat` goldens are regenerated and their diffs read.
- `hd_corpus_tests.rs#the_compositions_with_a_first_used_argument_substituted` is renamed and pins 1,075
  compositions and, given the first count, 1,075 one-function modules; its instruction totals are a record, not a
  check.
- Gate work on the compositions and on the census rows is reported before and after.
- The compile fuzz's floor on operator-argument steps is replaced by measured floors on steps that keep an argument
  and on specialised modules that hold a `Node::Let`; `testing/ir_fuzz.rs` draws `Node::Let` and `Read::Bound`; the decompile arm passes
  `testing/independence.rs`.
- `spine_steps` has rows for a mask around a kept argument, with kept binders outside and inside the masked one and a
  value that is a free variable (accepted), a masked non-value (refused) and an empty mask (refused); the mutation
  test gains a flipped mask bit and still kills every mutant.
- Tests pin a closure call in a value and in the body of one let (the readers' order), a let around a tail self
  call (the loop form), and a let in a function with env words of each kind (`Direct` and `Pointer`).

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| A mask of value arguments | `specialise.rs`, `spec_check.rs` | the all-or-none spine step | the operator-argument rule and everything only it used: the tree and first-use walkers in both files, their memos, the totality flag (`PrimOp::total`, `Dom`'s field) and their tests; enumerated by the plan |
| One variable decoding | `shape.rs` | three copies | the bodies of `reach.rs#var`, `gate.rs#read_var`, `compile.rs#build_read` |
| `Shape::Let` | `shape.rs#classify`, its four readers and `closure_trace.rs` | `CombinatorCall` for the terms it takes | the use scan's wildcard arm |
| `Node::Let`, `Read::Bound` | `ir.rs`, `lower_wat.rs`, `decompile.rs` | `Node::CallKnown` for those terms | |
| `Src::Let`, `SEnv::bind` | tatic-wasm `source.rs`, `statement.rs` | | |
| Docs | `docs/TOUR.md`, `README.md`, `docs/proven.md`, `PARKED.md` | the βv, tree and first-use text, also in the headers of `spec_check.rs` and `specialise.rs` and the typability claim at `jit.rs`; the `Src` paragraph and the trusted reading gain the let | "Substituting where the first-use rule refuses"; "A `let` as a frame slot", replaced by one entry per condition of "The new shape", each with a trigger |
