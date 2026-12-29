### The class table step (2026-12-27)

The question (milestone v0.17 of `ROADMAP.md`; design `docs/superpowers/specs/2026-12-26-class-table-step-design.md`):
does the learned class table of church-bv, put to work in the JIT as a checked step of the specialiser, make the
code the JIT installs smaller on the 25 Hacker's Delight routines of `docs/corpora/hd-own/cases.txt`? The step
before this one is in "The applied entry (2026-12-21)".

What was built. A **law** is a closed pair of word functions of one to three variables. The gate states it as a
kernel statement at width 64 from the operators' own machine rows, takes a proof from an untrusted prover, re-proves
the prover's lemmas and checks the proof under a work cap, and only then adds the pair to a `Laws`
(`crates/tatic/src/gate/law.rs` (deleted in v0.18)). The specialiser takes a law at an instance over variables and literals when its
right side is smaller, after the fold and before the spine, and the independent checker replays the step by
instantiation (`crates/tatic/src/verify/spec_check.rs`, the table step). The prover is church-bv, a dev-dependency:
only tests build an engine with laws (`PARKED.md`, "A shared laws crate, and the table step outside tests").

- **What a law costs the gate** (run `2026-12-27-v17-law-costs`, `docs/runs/2026-12-27/v17_law_costs.txt`). Eight
  laws chosen to cover the unmeasured cases of the design (the literals 0, -1 and 1; `and`, `or`, `xor` and `lt_u`;
  one, two and three variables; a dropped binder) are all accepted. A bitwise law checks in 4,043 to 5,263 kernel work
  with one lemma; a law with `add`, `sub` or `lt_u` replays seven or eight lemmas (12.7k to 20.2k work) and checks in 13.4k to
  2.0 M. The largest is the adder identity, `(add (xor x y) (shl (and x y) 1)) = (add x y)`, at 1,975,608; the
  literal 1 against the table's spelling of it costs 623k (`(add x 1) = (sub x -1)`) to 1.0 M
  (`(add (xor x -1) 1) = (sub 0 x)`). The cap `MAX_LAW_WORK` was `1 << 22`: the rule was the larger of that floor and
  the smallest power of two at least twice the largest of the eight (the twelfth follow-up below drops the floor). The prover's own work, outside the cap, is 54k
  to 143k per law in a fresh job. A right shift of an operator's result is accepted (825,602); a shift of a bare
  variable is refused, a kernel type mismatch. (These are the costs before two of the follow-ups below: with
  church-bv's bridge of a shift's two spellings the adder identity checks in 27,695 and a shift of a bare variable
  is accepted, and with a closed term rewritten to its literal the two literal laws check in 21,010 and 21,365.)
- **The measurement** (run `2026-12-27-v17-measure`, `docs/runs/2026-12-27/v17_class_table_step.tsv`; the test is
  `the_hd_routines_with_and_without_the_table_step` of `crates/tatic/src/jit/hd_corpus_tests.rs`). A test-side
  proposer (`crates/tatic/src/testing/law_proposer.rs` (deleted in v0.18)) reads what the specialiser leaves of each routine, asks the
  table for each operator subterm's representative and offers the gate each smaller pair. It made 13 offers and the
  gate accepted all 13, for 3,118,769 kernel work in all, of which the adder identity and the negation law
  (`(add (xor x -1) 1) = (sub 0 x)`) are 96%; the other eleven cost 4,043 to 23,356 each (1,180,197 in all since
  the shift bridge, the negation law 86% of it, and 182,731 since a closed term is rewritten to its literal;
  both are follow-ups below). The 25 routines were then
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

Thirteen follow-ups, eleven on 2026-12-27 and the last two on 2026-12-28, the ninth, tenth and twelfth built, the thirteenth a probe with a fix in the test-side proposer, and the others each a probe, reverted after its run (the patches are
`docs/runs/2026-12-27/patches/v17_call_cost_probe.patch`, `docs/runs/2026-12-27/patches/v17_loop_probe.patch`,
`docs/runs/2026-12-27/patches/v17_census_probe.patch`, `docs/runs/2026-12-27/patches/v17_shift_bridge_spike.patch`,
`docs/runs/2026-12-27/patches/v17_eta_long_spike.patch`,
`docs/runs/2026-12-27/patches/v17_one_shift_spike.patch`,
`docs/runs/2026-12-27/patches/v17_prover_cost_split_probe.patch` and, for the eleventh,
`docs/runs/2026-12-27/patches/v17_ripple_probe.patch`). The first six are in the test harness alone, and
the first three load the 13 laws from the rows above without proving them again; the seventh changes church-bv,
the eighth adds counters and a recorder to church-bv and the kernel on top of the seventh, with no change to
what the kernel accepts, and the eleventh adds one test module to church-bv.

- **The machine code falls from 502 to 472 bytes (6%), on 5 routines; on the other 5 whose wasm shrinks the compiler
  had the gain already** (run `2026-12-27-n1-native`, `docs/runs/2026-12-27/v17_native_bytes.tsv`; Cranelift in
  wasmtime 42.0.1 at its default settings, which differ from the engine's only in stack limits and backtraces; each
  routine's one function, prologue and return included; the bytes are this CPU's). Of the ten routines whose wasm
  shrinks, four compile to the same bytes with and without the laws (`add via or/and`, `and via add-or`, `negate via
  not+1`, `swap-xor leftover`) and `majority` to different code of the same size, 27 bytes: 16 of the 44 wasm
  instructions saved. The five that shrink: `add via xor/and` 22 to 13, `sub via and/not` 22 to 15, `xor via
  or-and` 21 to 15, `or via add` 18 to 15, `or via de Morgan` 20 to 15. The other 15 routines' bytes are identical
  in both arms.
- **Through the engine the step is not measurable: a run of calls costs about 2,000 retired instructions a call,
  and the two arms differ by no more than their own spread** (`docs/runs/2026-12-27/v17_call_counts.txt`; the exe of
  run `2026-12-27-n1-build-c`, each of the 25 routines called a million times through `JitEngine::apply`, four runs
  an arm on one CPU, the machine near 100% loaded by other work; the count is the whole process, its 25 installs
  included, so 2,000 is an upper bound; the second arm's count timed out and was taken from its kept trace, since
  deleted). Without laws 50,242 M instructions at best and 50,288 M at the median; with the 13 laws 50,220 M and
  50,255 M. The arms differ by 0.04% (best) to 0.07% (median), about one instruction a call, where four runs of one
  arm spread 0.10% and 0.24% by max over best, 0.07% and 0.09% by median over best. A body of three to nine wasm
  instructions is under half a percent of a call; where the rest goes (the cache lookup, wasmtime's call) was not
  measured. No timed run was made: a count that cannot separate the arms leaves nothing for a time to confirm.
- **Inside a compiled loop the step shows as time: six routines take 29% to 52% less time an iteration (1.4 to 2.1
  times as fast)** (run `2026-12-27-loop-probe`, `docs/runs/2026-12-27/v17_loop_probe.tsv`; this probe is a time,
  not a count). Each routine `R` is inlined in `(rec f (n acc) (if (le n 0) acc (f (sub n 1) (R ..))))`, applied to
  `acc`, then `n`, then 7 as its arity needs, and run for 100 million iterations, best of five, the two arms taking
  turns in one process (without laws first each round). All 50 loops install on `Accepted` (the 13 laws themselves
  were proved in the run above, not again here), each answers as the interpreter does at 1,000 iterations, and the
  arms agree at 100 million. The step is taken in the loop body of the same ten routines. The five whose machine code
  shrank alone shrink here too: `add via xor/and` 0.539 to 0.273 ns an iteration, `sub via and/not` 0.562 to 0.305,
  `xor via or-and` 0.562 to 0.269, `or via add` 0.465 to 0.250, `or via de Morgan` 0.502 to 0.315; and `majority`,
  the same size alone, is 99 to 93 bytes in the loop and 0.744 to 0.528 ns. The 15 routines that take no step, the
  control, move by at most 9.4% ((with - without) / without); the four others that take a step, whose bytes are the
  same in both arms, by -11% to +6%, of which `add via or/and` (-10.8%) is just outside the control and unexplained.
  The six effects are three to five and a half times the control spread. An iteration includes the loop's own
  decrement, test and branch (about 0.25 ns, the fastest loops), so the routine's own share falls further than these
  figures. The loop carries `acc` from one iteration to the next, so this is the latency of the chain, on one
  starting word, on a machine 91% loaded by other work, launched without the timing lease: the control spread is
  the tolerance. No instruction count was taken.
- **The census terms take no step (before the bridge of the ninth follow-up; one does since)** (run `2026-12-27-n2-census`, `docs/runs/2026-12-27/v17_census_probe.txt`): the
  proposer on the 40 closed census terms (the gate's baseline fixture: factorial, fib, gcd, the closure and arity
  cases). One built term, a balanced sum of 4,096 literals, holds 4,095 of the 4,193 operator nodes the specialiser
  leaves; the other 39 hold 98, of which the proposer can spell 47 (operators the table has, at least one variable
  or other literal leaf, at most three). Four pairs have a smaller tree and, in this run, none becomes a law, so no
  term takes a step and every tree is unchanged. Three of the four are a chain of `x + x` against shifts
  (`(add (add x x) (add x x)) = (shl (shl x 1) 1)`), from `doubling_d4` by its row: the kernel refuses each with a
  type mismatch that opens as the refusal of a right shift of a bare variable does (the probe keeps 50 characters
  of the message), here on a left shift. For that term the candidates exist and the gate cannot check them. The
  fourth, `(add (add 0 1) (add x y))`, ran over the work cap; by its shape it is a subterm of the balanced sum. The
  other 38 terms draw no offer: no spelled node of theirs has a representative with a smaller tree.

- **Why a law that shifts a bare variable is refused, and a bridge on the prover's side that gets it accepted**
  (runs `2026-12-27-br1`, `2026-12-27-br2`, `2026-12-27-br3`, `docs/runs/2026-12-27/v17_shift_bridge_spike.txt`).
  The cause, read off the two normal forms at width 4: the row's barrel shifter builds each output bit as a chain
  of muxes, one a stage, which at a literal amount reduces to the eta-expansion of the source bit,
  `\C t f. x_i C t f`, where church-bv's `shl1` and `shr1` pass the bit `x_i` through; the kernel has no eta, so the
  two spellings do not convert. The shifted-in zero agrees, and a shift of an operator's result converts (tested on
  `xor` at width 4; inferred for the others, whose bits are lambdas already). So only a bare variable is refused,
  and, on the six laws below, only where the shifted bit reaches the law's output with no operator applied to it:
  `(sub (shl x 1) x) = x` and `(sub (shl (shl x 1) 1) x) = (add x (shl x 1))` are accepted with no bridge. The
  bridge is one lemma a shift,
  `Pi a. GoodBv a -> Id(church's shift of a, the row's shift of a by 1)`, by elimination of the witness and
  tatic-wasm's `eta_lemma` on each shifted bit: 42,245 kernel work to check for `shl` at width 64 and 38,411 for
  `shr_u`. A prover that wraps church-bv's proof in it, each side rewritten from the gate's spelling to church-bv's,
  gets the unchanged gate to accept all six laws tried, at 59k to 80k work each, the bridge lemmas' replay
  included: `(add x x) = (shl x 1)`, `(add (shr_u x 1) 0) = (shr_u x 1)`, one of the census's three,
  `(add (add x x) (add x x)) = (shl (shl x 1) 1)`, and three with a shift under an operator, one of them over two
  variables. Those three cost less bridged than plain: 61,001 against 1,377,638, 80,376 against 2,915,536, and 72,174
  where the plain proof ran past the probe's budget of 2^26 (the gate's cap was 2^22); the next follow-up says where
  the plain cost goes. Not covered: a shift by a literal other than 1 or by a variable, which church-bv cannot
  spell, and three variables, not run for this bridge. Built since, inside church-bv: the ninth follow-up.
- **A bridge with no lemma a shift is accepted on five of the six laws but is no cheaper than no bridge: the low
  cost seems to come from the rewrite at each shift** (runs `2026-12-27-el1` to `2026-12-27-el4`, `docs/runs/2026-12-27/v17_eta_long_spike.txt`). The
  shape tried: two lemmas a width, `Pi x. GoodBv x -> Id(x, eta-long x)`, where the eta-long word has every bit
  eta-expanded (36,615 work to check at width 64), and `Pi x. GoodBv x -> GoodBv (eta-long x)` (3,036); the wrapper
  instantiates church-bv's theorem at eta-long words and moves back along the first lemma once a variable, so it
  names no operator and inspects no subterm (it substitutes into the statement once a variable). At an eta-long word
  the two spellings of a shift do convert, and the unchanged gate accepts the three laws it refuses plain for their
  type and the two it accepts plain; the sixth, over two variables, runs past 2^26 as plain does. But conversion
  then does the work the rewrite did. Against the bridge a shift: `(add x x) = (shl x 1)` 63,774 against 59,041, the doubling law
  87,558 against 75,753, `(add (shr_u x 1) 0) = (shr_u x 1)` 705,269 against 60,801, `(sub (shl x 1) x) = x`
  1,700,980 against 61,001, `(sub (shl (shl x 1) 1) x) = (add x (shl x 1))` 3,513,555 against 80,376 (the cap is
  4,194,304), and `(sub (add (shl x 1) y) x) = (add x y)` past 2^26, as plain. Where a law is accepted plain, the
  eta-long proof costs more than plain (1,700,980 against 1,377,638; 3,513,555 against 2,915,537 in this run). The cost is the
  conversion of the left side's two spellings: for `(sub (shl x 1) x)` it takes 1,361,129 of the plain law's
  1,377,638, and 1,646,203 at eta-long words; for the two-variable law it passes 2^25 either way. The reading
  (inferred from these counts, the conversion not instrumented): the two shifts convert but are not the same term,
  so the comparison cannot stop at the shift and walks the operator above it (left sides convert at plain words
  too: only a bare shifted bit at the output does not), where the bridge a shift rewrites
  the shift to the row's own spelling and leaves both sides one term. Wrapped around the 13 accepted laws it is
  accepted every time and adds about 40k each, the two lemmas' replay (4,043 becomes 44,226), and 155k and 716k on
  the two that hold a shift. Three laws of three variables with a bare-variable shift under `add` and `sub` ran
  past 2^24 both ways; none was found that it fixes. Decided against as the bridge.
- **With church-bv's shift spelt as the row's own, no bridge is needed: the gate accepts all six laws under its
  cap, and the cost moves to the prover** (runs `2026-12-27-t2c` to `2026-12-27-t2i`,
  `docs/runs/2026-12-27/v17_one_shift_spike.txt`). The change: church-bv's `SHL1` and `SHR1` operators become the
  row's `shl` and `shr_u` applied to the literal 1, in place of a rewiring of bare bits, with the goodness witnesses,
  the positional law's bit and the tree proof's eta condition following (74 lines added to church-bv, 14 removed).
  The row's shift is taken modulo a power-of-two width, so at widths 1 and 3, which church-bv's own suite builds
  beside 2, 4, 8 and 64 (a trace, run `2026-12-27-t2i`, its print not in the patch), the probe keeps today's
  rewiring: a second definition remains there. church-bv's library suite passes (222 tests; the arm is an
  environment variable the run's record does not hold); its ignored tests, among them the held-out replacements,
  its integration test and a mine were not run. The table's representative of each of the 19 laws below is the same
  text in every arm. Through the unchanged gate, the proof handed over plain, against the bridge a shift:
  `(add x x) = (shl x 1)` 16,463 against 59,041; `(add (shr_u x 1) 0) = (shr_u x 1)` 19,052 against 60,801; the
  doubling law 32,161 against 75,753; `(sub (shl x 1) x) = x` 52,957 against 61,001;
  `(sub (shl (shl x 1) 1) x) = (add x (shl x 1))` 104,214 against 80,376; and the two-variable
  `(sub (add (shl x 1) y) x) = (add x y)` 2,863,407 against 72,174, under the cap of 4,194,304 where plain runs past
  2^26. Of the 13 accepted laws the adder identity, the one with a shift of an operator's result, falls from
  1,975,933 to 112,806; the negation law, whose shift is of a literal, stays (1,009,498 to 1,034,520); the other 11
  are unchanged to the unit. What the prover pays, as the kernel work of building the proof: unchanged on the 11,
  9% to 12% more on the three laws refused plain for their type (96,719 to 108,659 the largest), and far more where a shift sits
  under arithmetic: 104,785 to 1,465,715, 203,131 to 3,078,611, 143,288 to 2,087,831 for the adder identity,
  127,378 to 1,115,557 for the negation law, and 175,464 to 80,544,055 (85 s) for the two-variable law. Where that
  work goes inside church-bv was not split. A second arm, the rewiring kept with each passed bit eta-expanded, has
  no width condition and passes the same suite, but its spelling only converts to the row's: the gate accepts the
  three laws refused plain (21,044; 634,171 for the `shr_u` law; 45,792) and is within 9% above plain on the rest
  (1,468,875; 3,170,948; the adder identity 2,143,025; the two-variable law past 2^26), as with the eta-long
  wrapper. Not
  built: what the first arm costs a mine, where shifts are proved at every width, is not measured.
- **The prover's extra work under the row spelling is one conversion a law, of an arithmetic chain whose two
  spellings differ at the shifted bits: about quadratic in the width for one chain, a little worse than cubic for
  two** (runs
  `2026-12-27-w2b`, `2026-12-27-w2c`, `2026-12-27-w2f`, `2026-12-27-w2g`,
  `docs/runs/2026-12-27/v17_prover_cost_split.txt`). For the five laws of the follow-up before this one with a shift under
  arithmetic (the arm is in each printed line, not in the run's record), finding the plan costs no kernel work and
  building the proof terms costs the same in both spellings (18,208 for `(sub (shl x 1) x)`); of the seven to nine
  lemmas a law builds, each once and none from a cache, all but the
  law's own top lemma cost the same too. The whole difference is the check of that lemma, and in it one conversion:
  the type the kernel infers for church-bv's machine proof, whose shifted bits are positional and eta-expanded
  (read from the probe's code, not from a printed term), against the lemma's statement, whose shift is the row's. It is paid once: 1,364,106 of the law's 1,465,715 for `(sub (shl x 1) x)`
  and 80,379,483 of 80,544,055 for the two-variable law, against 3,892 and 11,608 with today's spelling, where both
  the work is almost all substitution (inferred: the sides are one term after a beta step). Split by the equation's sides, all of it is where the shift is (the left
  side, 1,365,843, against 196 for the right). The shift's own two spellings convert for 6,927 at width 64: the cost
  is the consumer. Standing alone, on symbolic bits at widths 8, 16, 32 and 64, `sub` of the shifted word and the
  word converts between the two spellings for 16,776, 76,163, 333,062 and 1,424,441 (4.3 to 4.5 times a doubling),
  `xor` in its place for 1,744 to 16,465 (near linear), and `sub` of an `add` of it for 90,593, 952,492, 9,276,431
  and 84,784,194 (9 to 10.5 times a doubling); the same laws' dear conversion scales alike (the two-variable law: 85,969,
  901,685, 8,780,232, 80,379,483). Most of the cost does not need the barrel: the rewiring with eta-expanded bits
  against the rewiring with bare bits costs 1,031,991 and 53,764,710 at width 64 in the same two shapes, 72% and
  63% of the row's against the eta-expanded. So all three pairs of spellings tried cost this much under a ripple
  chain. That matches what the gate pays with no bridge (the row's against bare bits is 1,367,111 here, against
  1,361,129 inside the plain law's 1,377,638; for the other law 80,383,343 here and past 2^26 there), and, by
  inference, what the eta-long wrapper pays and the bridge a shift avoids. Inferred, not built: under the row
  spelling church-bv could prove the shift lemma once a width and rewrite with it under the consumer, as the bridge
  does from outside, for about 160k on the first law and 230k on the two-variable one (today's 104,785 and 175,464
  plus the lemma's 52,802 to build and check; the rewrite itself, about 11k in the bridge spike, not counted); that
  is the bridge's mechanism
  moved inside the prover, not a way round it.
- **The bridge, built in church-bv: every shift law tried is accepted at 18k to 40k gate work, the adder identity
  falls from 1,975,608 to 27,695, and one census term takes steps** (runs
  `2026-12-27-x1d`, `2026-12-27-x1e`, `2026-12-27-x1-census-b`; `docs/runs/2026-12-27/v17_law_costs_bridged.txt`,
  `docs/runs/2026-12-27/v17_census_bridged.txt`). `crates/church-bv/src/class_laws.rs#prove_at_64` (deleted in v0.18) now proves the
  rows' statement: at every shift of the two sides, bare operand or not, it rewrites church-bv's spelling to the
  row's by one lemma a shift operator (`crates/church-bv/src/class_laws.rs#shift_bridge` (deleted in v0.18), the spike's, over all 64
  bits, with the bit each position reads taken from the operator's word function), an entry of the job's table
  like any other lemma, and joins the rewrites to the law by transitivity; a pair with no shift gets the proof it
  got before. Which row a shift is, is a field of its `OP_INFO` row. The gate is unchanged. Its work on the six laws
  that shift a bare variable, lemma replay included: `(add (shr_u x 1) 0) = (shr_u x 1)` 21,358, `(add x x) = (shl x 1)`
  18,505, the doubling law 35,802, `(sub (shl x 1) x) = x` 20,096, the two-variable law 31,719 and
  `(sub (shl (shl x 1) 1) x)` 40,373, against 59,041 to 80,376 through the spike's wrapper (which cited its own
  goodness lemmas) and a refusal, 1.4 M, 2.9 M or a run past the cap with none. Laws with a shift of a result
  fall too, since the check no longer converts across the shift: the adder identity 1,975,608 to 27,695 and
  `(add (shr_u (xor x y) 1) 0)` 825,602 to 26,396. The prover's work rises by the lemma, about 54k a law with a
  shift (the adder identity 143,287 to 197,330). The two laws that spell the literal 1 as a shift of -1 pay
  the lemma for nothing, since a closed word converts either way: 623,386 to 632,660 and 1,009,487 to 1,018,831 at
  the gate, the second then the largest of the must-accept set (the next follow-up removes that cost), so the cap's rule still gave its floor, `1 << 22`.
  The five laws with no shift are unchanged at the gate (4,043 to 14,974; the prover's work on three of them is 64
  to 128 higher, 64 a literal leaf: inferred, the walk that looks for a shift builds each literal's witness again). Both suites pass (church-bv 223, tatic 464), and the
  proposer on the 25 routines still has 13 offers, all accepted, the entries' instructions 177 to 133 as before,
  for 1,180,197 kernel work in all where it was 3,118,769. On the census (the census probe's patch applied to the
  bridged tree for the run, then reverted) the three doubling candidates are
  now laws (35,802, 52,899 and 74,249) and, with them, three further pairs over the shifts they leave (46,497,
  67,691 and 63,961): 7 offers and 6 laws where there were 4 and 0, and `doubling_d4` takes three table steps, its
  tree 32 to 10. The other 39 terms are as before, and the fourth earlier candidate still runs over the cap.
- **A closed term rewritten to its literal: the two laws with the literal 1 check in 21,010 and 21,365, and the 13
  laws cost 182,731 in all** (runs `2026-12-27-z3e`, `2026-12-27-z3f`;
  `docs/runs/2026-12-27/v17_law_costs_closed.txt`). church-bv has leaves for 0 and -1 alone, so the proposer spells
  the literal 1 as `xor(-1, shl1(-1, 0))` while the gate's statement holds the literal; the check computed the one
  from the other under the adder that consumes it, for 0.6 M and 1.0 M (by inference the conversion under a ripple
  chain of the next follow-up: the dear part was not taken apart for these two laws).
  `crates/church-bv/src/class_laws.rs#spelt` (deleted in v0.18) now gives an operator term with no variable the literal of its value
  as its rows' spelling, the proof the literal's reflexivity, and congruence carries that equation under the
  consumer as it carries a shift's. At the gate `(add x 1) = (sub x -1)` falls from 632,660 to 21,010 and
  `(add (xor x -1) 1) = (sub 0 x)` from 1,018,831 to 21,365 (21,362 among the 13 laws); the prover's work on the two
  falls as well, 177,640 to 124,149 and 180,948 to 127,457, and each cites seven lemmas where it cited eight, the
  shift bridge no longer among them. The other thirteen rows of the cost run are unchanged, at the gate and in the
  prover. With a lemma `Id(term, literal)` of the term's own in place of the bare reflexivity the two laws checked
  in 22,542 and 22,897 (run `2026-12-27-z3c`, nine lemmas a law), so the lemma was
  cut. The largest law the stage must accept is the adder identity again, 27,695, so the cap's rule gives its
  floor, `1 << 22`, about 150 times that. The suites pass (church-bv 224, tatic 465, the kernel 98); the proposer
  still has 13 offers, all accepted, and the entries' instructions go 177 to 133.
- **Why a ripple chain converts for quadratic work: its normal form is that large, and the carry's form sets the
  order** (run `2026-12-27-z4b`, `docs/runs/2026-12-27/v17_ripple_probe.txt`,
  `docs/runs/2026-12-27/patches/v17_ripple_probe.patch`). The kernel's comparison
  (`crates/tatic-kernel/src/reduce.rs#conv`) reduces both sides to weak head normal form and descends, remembering
  the node pairs it has shown equal, so where two spellings differ it walks both normal forms once. On symbolic bits
  the normal form of `add` of a word shifted left by one and the word has 391, 1,767, 7,591 and 31,527 distinct nodes
  at widths 8, 16, 32 and 64 (4.2 to 4.5 times a doubling); normalising it costs 4,109 to 310,429 work, and the
  conversion between an operand of bare bits and one of eta-expanded bits 8,161 to 643,649. `sub` of an `add` has
  2,704 to 2,819,224 nodes (8.9 to 11.8 times a doubling) and converts for 70,342 to 53,764,710. These are the
  conversions of the follow-up on the row spelling above, and in every row of the probe the conversion is 13 to 32
  work a node of the normal form. The size comes from the carry, `or(and(a, b), and(c, x))`
  (`crates/tatic-wasm/src/encoding/gates.rs#ripple_carry`). A Church boolean is applied to two continuations, and
  this carry hands the carry below it a continuation that holds `x` applied to the caller's, so each sum bit applies
  the whole chain below it to continuations of its own and shares none of it with the next bit (read from the terms;
  the node count is the measurement). A carry that selects, `x ? c : a` (a borrow `x ? b : c`), computes the same
  words (checked on seven pairs at width 8 against the literals) and hands the carry below it the caller's two
  continuations unchanged. Its normal form has 202, 426, 874 and 1,770 nodes (2.0 to 2.1 times a doubling) and
  converts for 2,933 to 27,573 (`add`), 23 times less than the stock carry at width 64 (40 times for `sub`, 25,938 against
  1,031,991). Under a second chain it has 1,208 to 95,232 nodes (4.1 to 4.5 times a doubling; inferred, the second
  chain's continuations differ from bit to bit) and converts for 1,428,861 against 53,764,710, 38 times less. So the
  cost is not a gap in the comparison's memo, and a selecting carry lowers it by one power of the width: to linear
  for one chain, to quadratic for a chain of chains. Not built: the carry is the circuit `add`, `sub`, `lt_u` and
  the dividers are made of, and every lemma about them is proved over it (`PARKED.md`, "A carry that selects"). The
  probe's first run (`2026-12-27-z4a`) stopped on an overflow in `crates/tatic-kernel/src/check.rs#term_sizes`,
  whose tree count now saturates.
- **The cap is `1 << 17`, its rule with no floor and checked by a test** (run `2026-12-28-a3a`, 2026-12-28). With
  every law of the cost run under 41k the floor `1 << 22` was about 100 times the largest, so a law could cost
  that much more than any measured and still be accepted. The rule is now the smallest power of two at least twice the
  largest work among the fifteen laws the gate's tests require accepted (the cost run's rows: the eight, the shift of
  a result and the six shifts of a bare variable): two shifts under `sub` at 40,373 (run `2026-12-27-z3f`) gives 131,072. The test
  `the_cap_follows_its_rule` (`crates/tatic/src/gate/law/tests.rs` (deleted in v0.18)) measures the fifteen and fails when the constant
  is not the rule's value, that is once the largest leaves 32,769 to 65,536. tatic's library tests
  pass under it (466), the proposer's 13 offers all accepted (the largest 27,695 in run `2026-12-27-z3f`). The census under the new cap
  (run `2026-12-28-b3-census`, `docs/runs/2026-12-28/v17_census_cap17.txt`) is line for line as with the bridge: 7
  offers, 6 laws at the same costs (35,802 to 74,249) and the same three steps. The seventh offer,
  `(add (add 0 1) (add v0 v1)) = (add v0 (sub v1 -1))`, is refused for its work as before; with the cap raised to
  2^26 for one run (`2026-12-28-b3-census-cap26`) it checks in 24,467,981, so it was over the old cap as well and
  the lower cap refuses no law the old one accepted on the census.
- **Why that offer costs 24 M: the source spells a closed part as an operator term and the prover spells it as a
  literal; the proposer no longer offers such a pair** (runs `2026-12-28-c3a-sum`, `2026-12-28-c3b-closed`, `docs/runs/2026-12-28/v17_closed_spelling.txt`; a
  probe, `docs/runs/2026-12-28/patches/v17_closed_spelling_probe.patch`, reverted). It is not the regrouping of the
  sum. Checked by church-bv alone, against the statement its own proof has, the law costs 34,234 (eight lemmas
  replayed for 29,145, the largest 26,071; the proof's check 5,089), and the plain regroupings beside it cost the same
  order (`add(add(x, y), z) = add(x, add(y, z))` 42,020: replay 41,682, check 338). The 24 M is the gate converting its statement
  to the proof's: the source has `(add 0 1)`, which the rows spell as the adder at the literals 0 and 1, and the
  prover, which since the tenth follow-up rewrites every operator term with no variable to the literal of its value,
  states the literal 1. The two convert, but under the outer adder over two variables. The same church term put to the gate
  four ways: the source `(add 1 (add x y))` checks in 30,254; `(add (add 0 1) (add x y))` in 24,468,380 (24,467,981 in the census run, after other laws);
  `(add (xor -1 (shl -1 1)) (add x y))`, the proposer's own spelling of 1 written out in the source, in 24,465,309;
  and `(add (add 0 -1) (add x y))`, whose closed part church-bv has leaves for, in 49,177,882. The prover cannot tell
  the cases apart: church-bv's text has leaves for 0 and -1 only, the proposer spells 1 as an operator term, and
  a closed operator term of the source arrives as the same kind of text. The rewrite is right when the closed term
  stands for a literal of the source and wrong when the source holds the operator term; no law of the 25 routines
  or of the gate's tests is of the second kind. The specialiser folds an operator on two literals before each
  table step (`crates/tatic/src/jit/specialise.rs`), so a law over such a subterm can match only where that fold
  did not reach. Here it did not run at all: the offer comes from `oversized_source_with_a_shrinking_step`, a
  balanced sum of the literals 0 to 4,095 (its lowest corner is `(add (add 0 1) (add 2 3))`, the 2 and 3 taken as
  leaves), and the specialiser returns a source over `MAX_NODES` untouched (read from
  `crates/tatic/src/testing/test_corpus.rs` and the specialiser, and the census row, which spelt 2,048 of the term's
  4,095 operator nodes). Fixed in the proposer, by the owner's decision of 2026-12-28: it spells no operator on two
  literals (`crates/tatic/src/testing/law_proposer.rs` (deleted in v0.18), its test `an_operator_on_two_literals_is_not_spelt`), so a
  closed operator term of church-bv's text is always a literal of the source and the prover's rewrite holds by
  construction. tatic's library tests pass (467, run `2026-12-28-d1a`), the proposer's 13 offers on the 25 routines
  all accepted as before. On the census (run `2026-12-28-d1b-census`,
  `docs/runs/2026-12-28/v17_census_no_fold_redex.txt`, the probe's patch refreshed as
  `docs/runs/2026-12-28/patches/v17_census_probe.patch`) the refused offer is gone: 6 offers, 6 laws, the same three
  steps; the oversized term spells none of its nodes (47 spelled in all where there were 2,095, 29 with a shorter
  representative where there were 30), and five of the six laws read 374 more work each (53,273 to 74,623; the first, 35,802, is unchanged; inferred,
  the refused offer was the first made and its check no longer runs before theirs in the same region).

The verdict: a gain in wasm instructions on a corpus of identities, on half of whose shrinking routines the compiler
behind the wasm already emits the same or no larger code, and a step on one of the 40 census terms, itself a
chain of doublings. The class table
recognises a textbook identity whole, through a step whose every law the kernel checked at width 64 for about 0.18 M
work in total (3.1 M before the shift bridge, 1.2 M before a closed term was rewritten to its literal), with no routine lost. Called once through the engine a routine is not measurably cheaper; inlined in
a compiled loop, the six routines whose machine code shrinks there take 29% to 52% less time an iteration. Whether
that is
worth a shipped `Laws` is the parked entry's question (`PARKED.md`, "A shared laws crate, and the table step outside
tests"); the step stays in tests, by the owner's decision of 2026-12-27.

Left open: a program whose hot loop holds such an identity and was not written as one (the loops above are the
identities themselves, and the one census term that moves is a chain of doublings); and what the
innermost-first search costs on larger terms (it walks the whole term each turn), which matters only if laws ship.
