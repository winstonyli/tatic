---
status: active
---

# The class table step: a law the kernel accepted, replayed

The design for milestone v0.17 of `ROADMAP.md` ("Class table step"). Its measurements are in
`docs/runs/2026-12-26/v17_table_steps_by_width.tsv` and `docs/runs/2026-12-26/v17_row_statement_spikes.txt`; only the
numbers a choice rests on are repeated here.

## The problem

church-bv's class table (`crates/church-bv/src/classes.rs`) groups word terms that compute the same function and names
each group's least member, its representative. On the 25 routines of `docs/corpora/hd-own/cases.txt` the table makes
19 distinct replacements; 12 shrink the term, 6 keep its size and 1 grows it. The JIT cannot use any of them:

1. **The specialiser's steps are replayed, not proved.** `crates/tatic/src/verify/spec_check.rs` accepts a βv, η,
   distribute or fold step because it can recompute the contraction. It cannot recompute "these two word terms are
   equal for every input".
2. **The gate does not see the step.** It proves the emitted code equal to the specialised term, so an equation
   between two source terms never reaches the kernel.
3. **The table is a screen, not a proof.** A class is "same values on 469 sampled inputs at widths 8, 4 and 3". A
   replacement is proved by church-bv's provers, which had been run on table steps at width 4 only.

A probe closed the third: all 19 replacements prove and check in the kernel at width 64, each for 47k to 272k kernel
work to build the proof (26 to 155 ms; one job shared by all 19) and 0.5k to 1.2k to check it against church-bv's
own statement.

## The design

### 1. A law is a pair of closed word functions

A **law** is a pair `(lhs, rhs)` of closed source terms with the same `k` leading binders, over bodies built only
from operators, the `k` bound variables and literals. It claims the two bodies are equal whatever words the variables
hold: a pattern, proved once and used at every site that is an instance of it. Three shape rules:

- the `lhs` body is an operator node;
- every one of the `k` variables occurs in the `lhs` body;
- every operator in either body is total (`div` and `mod` have a domain, and their circuits are total where `eval`
  fails: the kernel would accept `(sub (div x y) (div x y)) = 0`).

A law holds no proof. `spec_check.rs` gains the type `Laws`: a term store and a map from `lhs` to `rhs`, its fields
private, with one adder that checks the first two rules and that nothing but operators, bound variables and literals
occurs in a body. The default `Laws` is empty.

### 2. The gate states a law and the kernel checks it

A new file `law.rs` in `crates/tatic/src/gate/` holds the one caller of that adder. Given a pair and a prover, it:

1. refuses a pair with a partial operator: a row is total when its domain circuit converts to the constant-true one
   at width 64 (a new check, by conversion);
2. builds the statement itself, from the pair alone: with `x1 .. xk` the binders, outermost first,
   `Pi x1 .. xk : Bv_64. GoodBv x1 -> .. -> GoodBv xk -> Id(Bv_64, [lhs], [rhs])`, where `[t]` reads an operator as
   its row's circuit (the row `PrimOp::row` names, which the gate's source reading also takes), a literal as
   `lit(64, v)` and a variable as its `x`;
3. hands the statement to the untrusted **prover** (a caller-supplied function, run on the same thread, outside
   the cap) for a closed proof of it and a lemma table: an ordered list of statements, each with its proof;
4. inside a `scoped` and `within_work` of its own, proves each lemma into a fresh table in that order
   (`Postulates::prove`, never `push`), then checks the law's proof against its own statement under that table;
5. adds the pair only if every one of those checks passed.

Nothing the prover returns is trusted: a lemma with no proof, a proof of another statement or a run past the cap
adds nothing. The cap is the gate's own, `MAX_LAW_WORK`, apart from `MAX_GATE_WORK` because one law's checks can pass
that: provisionally `1 << 22`, fixed from stage B's measurement, and a parameter of an inner form as
`gate_within`'s is. The kernel sees a law once; a site costs it nothing.

There is no rule for any particular operator. church-bv builds six of the table's eight operators with the functions
the rows use (`add`, `sub`, `lt_word` for `lt_u`, and `bitwise` for `and`, `or`, `xor`), so its statement and the
gate's should be one term; the probe confirmed it for a law over `add` and `sub`, and stage B confirms the other
four. The two shifts differ (church-bv rewires bits, the rows are a barrel shifter) and the kernel has no η rule, so:

- a law that shifts a bare variable does not check, and gives no step;
- a left shift of an operator's result checks by conversion, at a cost: the adder identity
  `(add (xor x y) (shl (and x y) 1)) = (add x y)` took 1.95 M kernel work (0.76 s), against 1,115 for the shift-free
  law probed the same way. A right shift of a result is unprobed.

### 3. The checker replays a table step by instantiation

`Kind` gains `Table`, which carries the law's `lhs` and the step's arguments, one per binder and at most three (the
class table's own bound on variables). `check` takes a `&Laws`, and for a table step with redex `u` it:

1. refuses unless the `Laws` holds that `lhs`, and there is one argument per binder;
2. refuses unless every argument occurs in `u` and is a value by βv's own test;
3. instantiates `lhs` (copied into the replay's store, as `rhs` is) at the arguments, outermost binder first, with
   the `beta` that replays βv, and refuses unless the result is `u`;
4. contracts `u` to `rhs` instantiated the same way.

The checker has no matcher: finding the arguments is the specialiser's work, and a wrong guess fails step 3. A probe
ran steps 3 and 4 with the checker's own `beta` and `replace_all` (not `check` itself) on one two-variable law at
four sites (three binder depths, crossed arguments, a literal, one variable twice); the results are in
`docs/runs/2026-12-26/v17_pattern_law_by_beta.txt`.

**Why arguments are values.** Laws drop and reorder operands (`(xor (xor x y) y) = x` drops `y`). A compound operand
can fail or diverge, and dropping it would drop the failure.

**The step's contract is typed.** A variable may hold a closure: `(xor (xor x y) y)` then answers `TypeError` where
`x` answers the closure. So a table step keeps a term's answers only where its arguments hold `Int`s (the kernel's
law covers every good 64-bit word, and an `Int` is one). The other four kinds hold in every context; this one holds
for a term `typing::well_typed` accepts, which never reaches `TypeError` on `Int` arguments: every argument sits
under an operator of the `lhs` body, so one that held a closure would be that error. The install path already
discharges it: nothing is installed, sampled or sent to the gate before the type check passes, and a term that
compiled and then fails it is dropped. `spec_check.rs`'s header states the contract, and `docs/proven.md` gains "A
table-stepped term is typable whenever its source is" beside the three entries of that shape, with a test like
theirs (a dead ill-typed arm included).

### 4. The specialiser takes a law only when it shrinks the term

`specialise` takes the same `&Laws`. It considers only the laws whose `rhs` body has fewer nodes than the `lhs` body
(counted once per law: arguments are leaves). Once per turn, after the fold and before the spine, it looks
innermost-first for a node that is an instance of such an `lhs` at `Var` and `Lit` arguments, by a matcher of its
own, and takes the first. Fold stays first, so `(sub 0 -1)` is the literal 1 before any law sees it. A table step
lowers the term's size as a tree; the distinct-node test (`MAX_NODES`) follows it as it follows βv, and `MAX_STEPS`
bounds the trace as today.

`check`, `specialise`, the test oracle `specialise.rs#replay` and the compile entries above them
(`compile_specialised`, `compile_specialised_why`, `compile_candidate`) each have one form, with the parameter; their
callers, nearly all tests, are edited once and pass the default where they have no laws
(`compile_expanded`'s reverse trace is η only).

### 5. The prover is church-bv, in tests only

`tatic` takes `church-bv` as a dev-dependency. church-bv gains one public module of two functions over term text (the
form `rules.rs#parse_term` reads and `Term::show` prints), so no church-bv type crosses the edge (kernel terms do):

- the representative of a term, if the table has one;
- a width-64 proof of a pair, or none, with its lemma table as an ordered list of statement and proof. It runs a
  fresh job per pair, so the table is that proof's alone and replays in the same positions, on a setup built from
  an empty environment (a new public constructor: no lemma cache); church-bv's `Lemmas` keeps each entry's proof
  when its job asks (today under `cfg(test)` only).

church-bv's statement has the gate's shape (the variables, then their premises, then the equation), so its proof is
handed over as it is and the kernel converts the two spellings (the table's 1 against the literal, a shift's two
circuits). The prover the proposer gives `law.rs` respells the pair for church-bv.

A test-side **proposer** (in `crates/tatic/src/testing/`) turns a table into laws. It reads the term the specialiser
produced from the applied routine, not the source. For each operator subterm whose operators the table has (`shl` and
`shr_u` by the literal 1 only) and whose leaves are variables and literals, it abstracts the leaves other than 0, -1
and 1 into at most three variables in order of first occurrence, asks for the representative (1 spelled the table's
way, `(shl a 1)` as `shl1(a, 0)`), reads it back (`shl1(t, w)` as `(shl t 1)`: the table's shifts ignore their
second operand; `shr_u` and `shr1` likewise), and, if it is smaller, hands the pair to `law.rs`. It then specialises
again under the laws so far and repeats, over all the routines, until no new law appears, so a parent is looked up
with its children as the specialiser leaves them. The representative function is a parameter. The proposer calls
`specialise` directly; an engine is built once per arm, with the final `Laws`.

`JitEngine` is built with a `Laws` (the default is empty) and never changes it, so its cache needs no new key; an
install under laws runs the same type check, sample battery and gate as any other. Nothing outside tests builds a
non-empty one: the shipped JIT takes no table step until the measurement says to keep it (`PARKED.md`, entry added
in stage B: "A shared laws crate, and the table step outside tests").

### 6. The measurement

One test, launched as a recorded run, installs the 25 routines twice, with the empty `Laws` and with the proposer's,
and writes one row per routine: the install's outcome, the instructions of the emitted entry (every `Ins` at any
depth, through `visit_ins`) and the laws taken; and one row per law: the gate's work to accept it. The finding, a
gain or its absence, is written as a section of the findings doc and indexed in `docs/tier-cycle/README.md`.

### What is trusted

New, and unproved:

- **The statement builder** (`law.rs`), with its totality test: that `[t]` means what `eval` computes for `t` on
  `Int`s. It rests, as fold does, on "the operator table" of `docs/proven.md` (`jit/op_table_tests.rs`, on samples).
- **The table rule** (`spec_check.rs`): the four steps of section 3 and the adder's shape rules, with the
  type-safety claim of `verify/typing.rs` behind them (fuzzed, not proved, as today), and the install path's order:
  a caller that compiled under laws and ran the code without the type check would have no such claim.
- **That every `Int` is a good word.** The law has `GoodBv` premises and nothing in the kernel ties an `i64` to
  them; `lit(64, v)` is good by construction for every `v`.
- **That only `law.rs` adds to a `Laws`.** The type lives in `spec_check.rs`, which may not name the gate, so the
  language cannot enforce it. A guard does (below).

`docs/proven.md`'s "There is one prover: the gate" stays true: the kernel is called from `gate.rs` and
`crates/tatic/src/gate/` only, and `scripts/check/one_prover_check.sh` is unchanged. The sentence gains the second
thing the gate proves (a law), and the `h ≡ h'` bullet gains the table step.

## Costs and risks

- **A law that shifts a bare variable never checks.** None of the 19 does. The bridge is known and unbuilt
  (tatic-wasm's `eta_lemma`, once per bit); its trigger joins the existing entry (`PARKED.md`, "A prover that knows
  what `shr1` means").
- **Unmeasured, and first in stage B:** a law stated with the literals 0, -1 and 1 (the probe checked the table's
  spelling of 1 against the literal alone, 1.2k work); a law over `and`, `or`, `xor` or `lt_u`, or with `shr_u` of
  a result; a proof at one or two variables (every probe had three); a fresh job's build work, and the cost of
  replaying its lemmas in the gate.
- **The routines are small** (1 to 5 operators, 80 in all). Fold runs first and three of the 19 replacements exist
  only to spell the literal 1, so fewer than the 12 shrinking ones can fire. A small or zero gain is a result.

## Approaches

Each choice was put as options and picked on 2026-12-26. Searched: the deletion pass removed the checker's matcher
(the step carries its arguments), a substitution of its own (it reuses βv's), the trust in the prover's lemma table
(the gate re-proves it), a rule for shifts (the kernel decides), a second spelling of `check` and `specialise`, a
type-check witness (below), and a second new parked entry (folded into an existing one).

- **Where a step is checked.** Chosen: a kernel law, replayed by the checker. Against: deciding the equation by
  computation inside the checker (novel; a second prover in trusted code); rewriting at lowering and having the gate
  bridge the two terms (its statement would need word premises throughout); proving offline and shipping the pairs
  (a wrong entry is rejected in tests, not at install).
- **How tatic reaches the table.** Chosen: a dev-dependency, with the measurement first (novel). Against: a shared
  laws crate now (a few thousand lines moved before the step is known to pay; it is the end state if the step stays,
  and parked as such); a production dependency on church-bv as it stands (it reads the environment, prints and
  panics, and each fix would be thrown away by the crate); an injected oracle (the check would happen outside the
  gate).
- **Who states the law.** Chosen: the gate. Against: church-bv stating and checking (a second prover the guard
  cannot see). Lean's `bv_decide` has the chosen shape (the trusted side states, an untrusted prover certifies);
  Alive2 and Crocus trust the solver. No surveyed system proves a pair on demand and keeps it.
- **Which replacements.** Chosen: only a smaller result. Against: always the representative (7 of the 19 save
  nothing and each costs a proof); extraction by cost as in egg (needs a table ordered by wasm cost). No novel
  option survived: these three cover the choices over a fixed table.
- **Shifts.** Chosen: no rule, the kernel decides. Against: the η bridge now (no routine needs it); one shared
  definition of a shift by 1 (novel; moves church-bv's proofs and the miner's recorded work counts); shifts as opaque
  leaves (loses the adder identity for nothing); spelling a left shift as an add (a source term's own shift would
  still need the bridge).
- **A law's shape.** Chosen: a pattern, instantiated by the checker's existing `beta`. Against: one site's own
  terms, looked up by hash (fewest trusted lines, but a proof and a lemma replay per site and per binder depth);
  that with the gate remembering accepted statements (novel; a second concept beside the per-site map); a pattern
  the checker matches (a matcher in trusted code beside the specialiser's).
- **The typing contract.** Chosen: stated by the checker, discharged where the JIT installs. Against: a rule that
  makes the step hold untyped, the right side keeping every variable under an operator (novel; no law could
  simplify to a bare variable); the type check moved before the compile with its witness passed along (the witness
  names no term, and terms that neither type nor compile change their recorded outcome).

## End-state fit

| Change | Lives in | Replaces | Deletes |
|---|---|---|---|
| `Laws` and its adder, `Kind::Table`, the `&Laws` parameter of `check` | `tatic`: `verify/spec_check.rs` | nothing | nothing |
| The statement builder, the totality test, the lemma replay, the adder's one caller | `tatic`: a new `law.rs` in `gate/` | nothing | nothing |
| The law finder and its matcher, the `&Laws` parameter of `specialise`; `Laws` threaded from `JitEngine` | `tatic`: `jit/specialise.rs`, `jit/compile.rs`, `jit.rs` | nothing | nothing |
| Two public functions over term text; a setup from an empty environment; `Lemmas` keeping proofs on request | `church-bv`: a new public module beside `entry`; `job.rs` | the `cfg(test)` on `Lemmas::proofs` | nothing |
| The dev-dependency, the proposer and the two-arm measurement | `tatic`: its manifest, `testing/`, `jit/hd_corpus_tests.rs` | nothing | the "no crate edge" note of `testing/hd_corpus.rs` |
| A guard: `Laws`' adder is named in `spec_check.rs`, `gate/` and test code only | `scripts/check/`, with its `*_check_check.sh` test and a line in `CLAUDE.md` | nothing | nothing |

Nothing is superseded: the step is a new kind beside four. Code that matches every `Kind` gains the arm
(`specialise.rs#replay` and a test in `jit/specialise/tests.rs`).

Docs, in the commit that makes each false:

- `docs/proven.md`: the "one prover" sentence, the `h ≡ h'` bullet, the new typing entry.
- Every list of the step kinds in a header or comment: `spec_check.rs` ("βv, η, distribution and folding, and nothing
  more", and "holds in every context"), `specialise.rs` (its header and `replay`'s doc), `jit.rs`, `jit/compile.rs`.
- `docs/TOUR.md`: each list of step kinds and the glossary's count of steps that are not βv (`tour_check.sh` must
  pass). `README.md`: its list of the specialiser's steps.
- `ROADMAP.md`: the v0.17 note on the nearest evidence (now the probes of 2026-12-26).
- `PARKED.md`: the new entry, with all five fields (what: the laws crate with a prover that returns errors, and a
  production `Laws`; why parked: the step is not yet known to pay; trigger: the measurement shows a gain worth
  shipping, else the step is deleted; evidence: this spec and the run; status: parked); the η bridge's trigger added
  to "A prover that knows what `shr1` means"; "Compile hot transformations, with learned compilations" reworded (its
  "no church-bv dependency" and its trigger).

## Stages

Each stage's suites are `cargo test -p tatic -p tatic-wasm -p church-bv` and `bash scripts/check/all.sh`.

- **A. The checker's table step.** `Laws`, `Kind::Table`, the parameter, the callers, with laws written by hand in
  its tests, one of three variables. Done when: the suites pass; refused are a step naming an `lhs` the `Laws` does
  not hold, a wrong argument count, a compound argument, one the redex does not hold, and arguments that do not give
  the redex (crossed ones included); the adder refuses an `lhs` body that is a variable or a literal, a binder no
  `lhs` body uses, a variable no binder binds, unequal binder counts, and a body holding a binder, an application or
  an `if`; the typing test passes; every existing trace checks unchanged.
- **B. The gate states a law.** `law.rs`, church-bv's module, the dev-dependency, the guard, the parked entry. First
  the unmeasured costs, which fix `MAX_LAW_WORK`. Done when: accepted under the cap are the adder identity, a law
  with the literal 1, one law each over `and`, `or`, `xor` and `lt_u`, and laws of one and of two variables; a law
  with `shr_u` of a result is recorded as accepted or refused; refused are a false pair offered with a true pair's
  proof, a true pair with one lemma's proof removed, a pair with `div`, a law that shifts a bare variable, and a law
  past a lowered cap; church-bv returns no proof for a false pair.
- **C. The specialiser and the measurement.** The finder, `JitEngine`'s `Laws`, the proposer, the two-arm run. Done
  when: the milestone's "Done when" holds (`ROADMAP.md`): with the step on, each of the 25 installs on `Accepted`; a
  wrong table entry is rejected (the proposer given a table that lies yields no law, and a routine then installs as
  without the step; stage B's refusals cover a prover that lies); the instruction counts of both arms are recorded.
