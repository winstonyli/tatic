### The class table step (2026-12-27)

The question (milestone v0.17 of `ROADMAP.md`; design `docs/superpowers/specs/2026-12-26-class-table-step-design.md`):
does the learned class table of church-bv, put to work in the JIT as a checked step of the specialiser, make the
code the JIT installs smaller on the 25 Hacker's Delight routines of `docs/corpora/hd-own/cases.txt`? The step
before this one is in "The applied entry (2026-12-21)".

What was built. A **law** is a closed pair of word functions of one to three variables. The gate states it as a
kernel statement at width 64 from the operators' own machine rows, takes a proof from an untrusted prover, re-proves
the prover's lemmas and checks the proof under a work cap, and only then adds the pair to a `Laws`
(`crates/tatic/src/gate/law.rs`). The specialiser takes a law at an instance over variables and literals when its
right side is smaller, after the fold and before the spine, and the independent checker replays the step by
instantiation (`crates/tatic/src/verify/spec_check.rs`, the table step). The prover is church-bv, a dev-dependency:
only tests build an engine with laws (`PARKED.md`, "A shared laws crate, and the table step outside tests").

- **What a law costs the gate** (run `2026-12-27-v17-law-costs`, `docs/runs/2026-12-27/v17_law_costs.txt`). Eight
  laws chosen to cover the unmeasured cases of the design (the literals 0, -1 and 1; `and`, `or`, `xor` and `lt_u`;
  one, two and three variables; a dropped binder) are all accepted. A bitwise law checks in 4,043 to 5,263 kernel work
  with one lemma; a law with `add`, `sub` or `lt_u` replays seven or eight lemmas (12.7k to 20.2k work) and checks in 13.4k to
  2.0 M. The largest is the adder identity, `(add (xor x y) (shl (and x y) 1)) = (add x y)`, at 1,975,608; the
  literal 1 against the table's spelling of it costs 623k (`(add x 1) = (sub x -1)`) to 1.0 M
  (`(add (xor x -1) 1) = (sub 0 x)`). The cap `MAX_LAW_WORK` is `1 << 22`: the rule is the larger of that floor and
  the smallest power of two at least twice the largest of the eight. The prover's own work, outside the cap, is 54k
  to 143k per law in a fresh job. A right shift of an operator's result is accepted (825,602); a shift of a bare
  variable is refused, a kernel type mismatch (`PARKED.md`, "A prover that knows what `shr1` means").
- **The measurement** (run `2026-12-27-v17-measure`, `docs/runs/2026-12-27/v17_class_table_step.tsv`; the test is
  `the_hd_routines_with_and_without_the_table_step` of `crates/tatic/src/jit/hd_corpus_tests.rs`). A test-side
  proposer (`crates/tatic/src/testing/law_proposer.rs`) reads what the specialiser leaves of each routine, asks the
  table for each operator subterm's representative and offers the gate each smaller pair. It made 13 offers and the
  gate accepted all 13, for 3,118,769 kernel work in all, of which the adder identity and the negation law
  (`(add (xor x -1) 1) = (sub 0 x)`) are 96%; the other eleven cost 4,043 to 23,356 each. The 25 routines were then
  installed twice, with no laws and with the 13. In both arms every routine installs on the gate's `Accepted` and
  answers as the interpreter does on every tuple of edge words.
- **The result: the entries' instructions fall from 177 to 133 (25% fewer), on 10 of the 25 routines.**

  | routine | without | with | law taken (left side) |
  |---|---|---|---|
  | add via xor/and | 9 | 3 | `(add (xor x y) (shl (and x y) 1))` |
  | add via or/and | 7 | 3 | `(add (or x y) (and x y))` |
  | sub via and/not | 11 | 3 | `(sub (and x (xor y -1)) (and (xor x -1) y))` |
  | xor via or-and | 7 | 3 | `(sub (or x y) (and x y))` |
  | and via add-or | 7 | 3 | `(sub (add x y) (or x y))` |
  | negate via not+1 | 5 | 3 | `(add (xor x -1) 1)` |
  | or via add | 7 | 3 | `(add x (and (xor x -1) y))` |
  | or via de Morgan | 9 | 3 | `(and (xor x -1) (xor y -1))`, then `(xor (xor -1 (or x y)) -1)` |
  | majority | 11 | 9 | `(or (and x y) (and x z))` |
  | swap-xor leftover | 5 | 1 | `(xor (xor x y) y)` |

  The other 15 are unchanged: no subterm of theirs that the proposer can spell (the table's operators, at most three
  leaves) has a smaller representative (the eight lowest-bit
  routines, the two averages, the two `lt` masks, `not via sub`, `bit select`, `3-way add`). Two accepted laws are
  never taken on these routines (the whole de Morgan `or` and the whole majority): the search is innermost first, so
  a law on an inner node fires first and the outer instance is gone (read off the rows and `find_table`, not logged).
  The count is of the entry function alone, recompiled by the call the install makes; the test asserts each routine's
  module has no other function.
- **What the number is and is not.** It counts instructions of the emitted entry, not time. Eight of the ten
  routines that shrink are an operator spelled the long way (`add`, `sub`, `xor`, `and`, `or`, negation), which is
  what the table's representatives are: the gain shows the table recognises a textbook identity whole, not that
  code the JIT meets otherwise shrinks by a quarter. The corpus is small (80 operators). The design's two caveats
  held less than feared: the fold runs first, and the one law that needs the table's spelling of the literal 1
  (negation; the adder identity's 1 is a shift amount, which the table spells as `shl1`) still fired, at 1.0 M gate
  work.

The verdict: a gain. The class table, the one learned part that had measured a gain inside church-bv, also shrinks
the JIT's installed code on this workload, through a step whose every law the kernel checked at width 64 for
about 3.1 M work in total, with no routine lost. Whether that is worth a shipped `Laws` (a laws crate, a prover that
returns errors where church-bv panics) is the parked entry's question and the owner's decision; nothing outside
tests takes the step today.

Left open: time, not instructions; a workload not made of identities; laws that shift a bare variable; and what the
innermost-first search costs on larger terms (it walks the whole term each turn), which matters only if laws ship.
