### A shift in the source language, a spike (h3, 2026-11-26)

The question: if the JIT's `PrimOp` gained a shift with a variable count, would the gate's cost stop it? `Mul` dominates
the gate's costs ("The gate's costs, and the rules they triggered"). The spike patch is
`docs/runs/2026-11-26/patches/shlspike-worktree.patch`, applied on a22df4d and then reverted. It adds:

- `PrimOp::Shl`, named for the wasm table's existing `shl` row (`i64.shl`);
- `<<` at the precedence of `+`, a placeholder, since the spelling waits on the source syntax decision;
- an ignored test, `spike_shl_gate_costs`, that runs the gate on four shapes per operator and reports build and check
  ms, the verdict, and the kernel's work count.

Run `2026-11-26-shl-spike`: release, one untimed run, the machine 7% busy at its start. The work counts are
deterministic, and the times are a single run each.

| Shape | `Mul` build / check ms | `Shl` build / check ms | `Mul` work | `Shl` work |
|---|---|---|---|---|
| `a op b` | 2.96 / 7.99 | 0.40 / 0.64 | 28714 | 7112 |
| in an `If` arm | 2.37 / 8.23 | 0.50 / 1.46 | 30938 | 9343 |
| a square shared | 2.22 / 7.01 | 0.43 / 0.66 | 30010 | 8408 |
| a chain of 8 | 2.25 / 7.33 | 0.53 / 0.83 | 32371 | 10769 |

Every shape is `Accepted`. `Shl` costs 25-33% of `Mul`'s work, so cost does not block it. With the operator added, the
suite fails in four places:

- **`op_table_agrees_at_n8_exhaustive`** fails with "shl at n = 8: (0x1, 0x8): circuit is not 0x0". This is a limit of
  the check, not a fault in the gate. The n-bit circuit takes the count mod n, which is wasm's rule at n = 64. The
  narrow check compares against the 64-bit value masked to n bits, which takes the count mod 64. A shift does not
  commute with narrowing. `op_table_agrees_at_n64_on_all_edges` passes. Since 2026-11-27 (l1) a row's
  `value` takes the width, and the narrow check holds every row's circuit to its value at n, so a shift checks narrow
  as it is (`op_table_tests.rs#agree_catches_a_shift_value_that_ignores_the_width`).
- **`crates/tatic/src/gate/tests/gate_mutants.rs`** fails with "shl has a PrimOp now: give it a carrier". This is the
  guard working as intended: a real `Shl` needs an operator-swap carrier.
- **`crates/tatic/src/proof/tests/basics.rs`** (deleted in the commit `proof: delete the model provers`) fails because the prelude has 11 globals, not 10; the count moves with
  `PrimOp`.
- **`a_trace_the_checker_rejects_falls_back_to_h_and_is_counted_in_release`** fails on main as well (9911d55), so the
  spike did not cause it. Since 698d0ab (s2) the fallback for a term `try_compile` declines is its curry, so the test
  expected no specialisation where the curry is one; fixed 2026-11-27 (k1; the release lib suite passes, run
  `2026-11-27-k1-release-lib`).

Reading: building `Shl` for real takes a carrier and a spelling (the narrow check for shifts is on main since
l1). Neither is blocked, and the spelling is settled since the prefix text of 2026-12-02 (`docs/syntax.md`: an operator
is named by its machine row, so a shift reads `(shl x y)`; the `<<` above was this spike's placeholder). It is half of the first condition in the trigger of `PARKED.md`, "Compile hot transformations, with learned
compilations (lowering rules mined by target cost)". The other half is the bitwise operators. That trigger also needs a
workload with arithmetic depth, so the operator alone does not meet it.
