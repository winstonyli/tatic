### An operator argument used once and first is substituted, and the table step is deleted (2026-12-28)

"What the table step adds on compositions, apart from substitution (2026-12-28)" found that on compositions of the 25
Hacker's Delight routines most of what could be won was substitution with no law, and that substituting an operator
argument was a change to the checker. This section records that change, built on the plan
`docs/superpowers/plans/2026-12-28-substitute-first-use.md`, and the deletion that went with it.

**What was deleted, and why.** The class table step of "The class table step (2026-12-27)" and everything only it
used: the checker's table kind and its `Laws`, the gate's law proof, the proposer, church-bv's law source and the guard
on the laws' adder, and with them `tatic`'s test dependency on church-bv. Three findings stand behind it. The step ran
in tests only. On compositions it fired across the seam on 13 of 1,075 as the engine specialised ("The table step on
compositions of the routines (2026-12-28)"). And under the routines' own laws substitution paid only where the
parameter is used once, which needs no law (the section named above). The step was also the one kind of the checker
that held only for a typed term; with it gone every kind holds in every context.

**The plain widening is unsound.** A first spike let the checker's βv step take any operator tree with no `div` or
`mod` as an argument (`docs/runs/2026-12-28/patches/v18_substitute_spike.patch`). The existing fuzz refuted it on an
untyped term, at seed 450 of `crates/tatic/tests/compile_fuzz.rs` (run `2026-12-28-m1-spike-suite2`): the source
answers `TypeError` and the rewritten term 21. The term was not printed; the cause is read from the rule (an
inference): a tree can hold a variable bound to a closure, and dropping the tree, or moving it into an arm that is not
taken, drops its `TypeError`. That widening would need the typing premise the table step had.

**The rule that was built.** A βv step is now a spine step, and an argument may be an operator tree whose parameter
the body reaches first. The rule and the reason it holds in every context, with no typing premise, are in the header
of `crates/tatic/src/verify/spec_check.rs`, their one home. The specialiser (untrusted) substitutes such an argument
only when its parameter is used exactly once: "What the table step adds on compositions, apart from substitution
(2026-12-28)" measured the substituted form larger on 734 of the 800 compositions whose parameter is used twice or more.
An operator's totality is a field of its row (`Dom::total`), held to the row's value function on samples (the eight
edge words and two shift counts past the width) by `crates/tatic/src/jit/op_table_tests.rs`.

**The compositions.** `crates/tatic/src/jit/hd_corpus_tests.rs` (its ignored test
`the_compositions_with_a_first_used_argument_substituted`) takes all 1,075 compositions through the engine; rows in
`docs/runs/2026-12-28/v18_first_use_compositions.tsv` (run `2026-12-28-v18-compositions`, 7.6 s). The before column is the
spike's (`docs/runs/2026-12-28/v18_first_use_spike.tsv`, run `2026-12-28-m1-spike-c`), on the same terms.

| | before | after |
|---|---|---|
| compositions whose module is one function | 0 | 275 |
| functions of those 275 | 550 | 275 |
| module instructions of those 275 | 4,247 | 3,347 |
| module instructions of all 1,075 | 17,861 | 16,961 |
| installed on the gate's `Accepted`, equal to `eval` on the 512 tuples of edge words | not run on all | 1,075 of 1,075 |

The other 800 compositions keep their `let` and their second function. The fall is 21% of the instructions of the 275
and 5% of all.

**The census and the tests.** Three rows of `crates/tatic/tests/golden/gate_work_census.txt` move, each a term that
loses a callee: gate build work 84,758 to 40,028 and check work 25,303 to 18,010 over the three, and one golden `.wat`
loses its second function. One step per spine, for a spine of values too, moved one pinned trace length (4 steps to 3)
and no other golden. The specialisation fuzz met 46 steps with an operator argument in its 1,000 seeds, and all seven
tests of that file pass; the mutation test's 19 changed spines are all refused. Five gate tests that need a module with
a callee, and two that shared a fixture with one of them, now take sibling fixtures whose bound parameter is used
twice; no assertion changed. Suites of `tatic`, `tatic-wasm` and `church-bv`: 772 passed, none failed (run
`2026-12-28-v18-t6-suites`; the fuzz and mutation counts are run `2026-12-28-v18-t4-second`'s).

**What the rule leaves.** A parameter that is unused, or first used inside an arm of an `if`, under a lambda, or after
a call or a `div`, is not reached first, and its argument stays a `let`: substituting there needs the term to be typed.
None of the 275 needs one of these. A parameter used twice keeps its `let`, which compiles to a second function and a
call. Holding it in a frame slot instead is not free: a probe gave the machine model's prover (the simulator's
`prove`, not the whole gate) the code that computes a sum once into a scratch slot and reads it twice, against the
source that writes the sum twice, and it refused ("the machine returns but the source branches"), at widths 8 and 64,
while accepting the code that computes the sum twice (`docs/runs/2026-12-28/patches/v18_held_local_probe.patch`, run
`2026-12-28-n1-held-local`). A deliberately wrong control got the same message, so the message does not say why: that
the cause is the source reading having no binder is an inference, not shown. Both are parked (`PARKED.md`,
"Substituting where the first-use rule refuses" and "A `let` as a frame slot").

**Not measured.** Time, and the machine code wasmtime makes of either form: every count here is of wasm instructions
and of the gate's work.
