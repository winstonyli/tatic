---
status: active
---
# Lagged machine, first cut: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: use superpowers:executing-plans (inline) to implement this plan task by task. Steps use checkbox (`- [ ]`) syntax.

**Goal:** `add_tree_law` proves equations with `shr1` at every width by reading a right shift as a one-step lag of the
carry machine. The 3 band-11 `shr1` laws that nothing proves today then count as MACHINE instead of NOT PROVED.

**Architecture:** a pair-level parse, `Pair::parse(t1, t2, k)`, in the new `crates/church-bv/src/machine/lag.rs`.
- With no `shr1` on either side, it returns today's two `Machine::parse` machines at lag 0.
- With a `shr1`, it builds both sides with lags. They get one extra input `f` (`Term::v(k)`) and a latch.
- The latch is an existing `lt` node over a `Term::ZERO` leaf and `f`: its next state is `f | state` and it outputs the
  stored state.
- A valid chain of `shl1` delays gives each lag its window. Masks use the existing `and` gate, and the root is padded to
  the pair lag L and gated.
- `tree_encoding` and `tree_proof` take machines from `Pair::parse`. `tree_proof` runs one loop with a push window.

`Machine::parse`, `Machine::step` and `Machine::key` are unchanged: no node kind is added.

**Tech stack:** Rust, `church-bv`. The kernel (`tatic-kernel`) is unchanged and is still the trusted base.

**Spec:** none as a file. The sources are:
- the w1 prototype, `docs/superpowers/spikes/2026-11-25-lagged-machine-spike.patch`;
- its critiques and result, in `docs/tier-cycle/`, "What the floor is made of" (the v3 and w1 entries);
- the decisions w1, z1 and a1, in PARKED "A prover that knows what `shr1` means".

## Global Constraints

- **Lag 0 is unchanged.** Machines without `shr1` stay bit-identical: `tree_proof_terms_are_pinned` (sizes and
  lemma-key digests) passes unchanged.
- **No kernel change.** There is no new gate, and nothing changes in `tatic-kernel` or `tatic-wasm`.
- **`Machine::parse` keeps refusing `shr1`.** So its other callers are untouched: the `classes.rs` representative choice,
  the `miner/laws.rs` carry-cap skip, the `rewrite/laws.rs` mask and the `search.rs` print. `classes.rs#verdict` calls
  `tree_encoding` on atomized terms, which have no `shr1`, so it is unchanged too.
- **CHECK_FAST needs no change.** `rewrite/join.rs#machine_fallback` skips its width-4 screen when `Machine::parse`
  fails, so it already runs `tree_encoding` on every `shr1` pair, in both modes.
- **Out of scope:**
  - deleting `shr_mask_eq` and `routed_rule`'s `shr1` branch (T2's ablation arm measures it);
  - `verdict` dropping `atomize`.
- **Checks.** `size_check.sh` and `test_placement_check.sh` pass.
- **Build and run.** Build in `%LOCALAPPDATA%\cargo-targets\tatic-lag` with `-j 8`. A test or run over a minute goes
  through `run.ps1 -Affinity CFF`. Python never reads stdin.
- **Status.** Set this plan's front matter to `status: active` at T1's first commit.

## Review Focus

- **Rules with a non-root `shr1`.** These used to fall to `every_input_law` (up to 12 input bits) in
  `rules.rs#routed_rule`. They now get a tree proof first. That changes their proof route and cost, and admits ones
  over 12 bits. T2's loop counts show the change.
- **A bare variable as a lagged output.** A pair whose side is `shr1(y)`, or a bare `x` against a `shr1` side, gives
  outputs like `and(true, y)`. These do not convert to `y` (there is no eta), so `tree_encoding` refuses such a pair.
  Tested in T1.
- **`Term::v(k)` past `VARS`.** `show` has no name for a variable at index 8 or more. `Pair::parse` returns `None` when
  `k + 1 > VARS.len()`. Tested in T1.

## End-state fit

| Change | Where | Replaces | Deletes |
|---|---|---|---|
| Pair-level parse with lags | `machine/lag.rs#Pair` | the per-term `Machine::parse` calls in `tree_encoding` and `tree_proof` | nothing |
| One push-window loop | `machine.rs#tree_proof` | the `0..n + last` loop and its `!last \|\| i == n` test | nothing |

The spike patch stays as history. Its worktree was removed on 2026-11-25, after its diff was checked equal to the patch.

## Tasks

### T1: `Pair::parse` and the lagged proof

**Files:**
- create `crates/church-bv/src/machine/lag.rs`, and add `mod lag; pub use lag::Pair;` in `machine.rs`;
- modify `machine.rs#tree_encoding` and `machine.rs#tree_proof`;
- modify `docs/TOUR.md` (the module, and the glossary terms "lag" and "valid chain").

**Produces:**
- `pub struct Pair { pub sides: [Machine; 2], pub lag: usize, pub inputs: usize }`;
  - `lag` is 0 iff neither term has a `shr1`;
  - `inputs` is `k`, or `k + 1` when `lag > 0`;
- `Pair::parse(t1: &Term, t2: &Term, k: usize) -> Option<Pair>`;
- `Pair::bare_root(&self) -> bool`.

**Build rule.** Port the prototype's `B` from the spike patch's `lagged.rs`, with one change: its `LATCH` cell becomes
`lt(Leaf(ZERO), Leaf(f))`. That node's output at step p is `[f true at some step < p]`, so `tree_proof` and the tests
feed `f = [p >= n - 1]`. Then `V_0 = xor(latch, Ones)` reads `[p < n]`, and `V_l = Delay^l(V_0)`.
- `shr1(e)` has lag(e) + 1 and outputs `and(and(V_{l+1}, V_l), e)`.
- `shl1(e)` is a delay at e's lag.
- Every other node takes the max of its operands' lags and delays the lower one through shared delays.
- Each root is delayed to the pair lag L and becomes `and(V_L, root)`.
- `Pair::parse` refuses a `shr1` pair with an `lt` anywhere, as the prototype does.
- `bare_root` is true when `lag > 0` and either term, with its outer `shl1` and `shr1` layers stripped, is a variable
  (at lag 0 a bare leaf proves today, `machine.rs` test "bare leaf"). When `lag > 0`, `Pair::parse` also refuses
  a term with a variable at index `k` or more (`max_var() >= k`; k is at least 1 here), so `f` cannot collide with one.
  `tree_encoding` returns `None` for such a pair, since no proof of it converts. The simulation test still runs on it.

**Steps:**
- [ ] Write the failing tests inline in `lag.rs`, in `#[cfg(test)] mod tests`, kept under 299 lines.
  - **`lagged_laws_are_proved`.**
    - At n = 1, 2 and 4 with k = 3, `add_tree_law` proves L1, L2 and L3, and `job.lemmas.ck` accepts each proof, as in
      `shifts_inside_sums_are_machines_and_their_laws_check`.
    - Also proved, one per shape the three laws miss: `or(y, shr1(shl1(x, 0), 0))` against `or(y, and(x, shr1(-1, 0)))`,
      and `shr1(add(x, y), 0)` against `shr1(add(y, x), 0)`.
    - These controls get `None`: C2, C3, and law 2 with `shr1(-1)` replaced by `z`.
    - The law strings are the spike census's, parsed with `rules.rs#parse_term`. It takes only the two-argument
      form (`shr1(x, 0)`), which every term here uses.
  - **`lagged_refusals`.** Each of these gets `None`:
    - from `add_tree_law`, true laws refused only by `bare_root`: `shr1(x, 0)` against `shr1(or(x, x), 0)`, and `x`
      against `or(x, and(x, shr1(-1, 0)))`;
    - from `Pair::parse`: `lt(shr1(x), y)` against `lt(x, y)`, and any `shr1` pair at k = 8;
    - from `add_tree_law`, without a panic: a pair of six nested `shr1` under `add`s, over the carry cap.

    Also, `Pair::parse(t, t, k)` for a shr1-free `t` has lag 0 and the same `key()` as `Machine::parse(t)`.
  - **`lagged_matches_interp`.** The spike's simulation, not ignored. Run it with `f = [p >= n - 1]` on every
    `Pair::parse` success, bare roots included, and count the skipped `lt` refusals. Expect 0 mismatches. Use
    `Term::max_var` in place of the spike's local `max_var`.
- [ ] Run `cargo test -p church-bv --lib machine::lag`. Expected: a compile failure (`Pair` is not defined).
- [ ] Implement `Pair` and its parse.
- [ ] In `tree_encoding`, call `Pair::parse(t1, t2, k)?`, refuse `bare_root`, keep the carry-cap and zero-carry screens
  on `sides`, and call `moore_encoding(.., pair.inputs)`.
- [ ] In `tree_proof`, take the machines from `Pair::parse(...).expect("a machine")`. Pass `pair.inputs` to
  `StepProof::new` and use it in the lemma key; at lag 0 it equals `k`, so the key is unchanged. Write `core` as one
  loop:
  - Steps run `i in 0..n + lag + last`.
  - The operand Gbs are as today, zero past `n`. When `inputs > k`, append `Gb { e: bit(i + 1 >= n), g: good_bit(i + 1 >= n) }`.
  - Push `eq(0)` when `i >= first`, where `first` is `n` for a root `lt` and `lag` otherwise.
  - Break right after the last push.
  - Keep the `lt` padding after the loop.
- [ ] Go/no-go, a throwaway check with `bare_root` stubbed off: `add_tree_law` plus `job.lemmas.ck` on L2 at n = 2
  (the first kernel check of any lagged proof), then on `shr1(y, 0)` against `shr1(or(y, y), 0)`. If L2 fails, stop and
  report. If the second passes, drop `bare_root` and move its refusal cases into `lagged_laws_are_proved`, and report it
  (z1 assumed a bare output fails: `and(true, y)` beta-reduces inside a gate, but at top level stays an eta-expansion
  of `y`).
- [ ] Run `cargo test -p church-bv --lib machine::`. Expected: everything passes, the new tests and
  `tree_proof_terms_are_pinned` included. The new tests should take seconds: nv is at most 12 for L1-L3 (L3: 8 carries and 4 inputs). If they take
  over a minute, rerun them through `run.ps1`.
- [ ] Run `size_check.sh`, `test_placement_check.sh` and `tour_check.sh`. Expected: all exit 0. If `machine.rs` passes
  1000 lines, move its tests to `machine/tests.rs` first, as a commit of their own.
- [ ] Commit: `church-bv: shr1 as a one-step lag (Pair::parse); add_tree_law proves the 3 band-11 shr1 laws`.

### T2: A/B against main, and the docs

- [ ] Build the `church-bv` test exe and binary for the branch and for main (the merge base), in
  `%LOCALAPPDATA%\cargo-targets\tatic-lag`. `streams_ab.sh` also needs `tools/runs/target/release/runs.exe`.
- [ ] Write `docs/runs/2026-11-25/scripts/lag_ab.sh`, with a header. It runs three things. It takes the arms' exes as
  arguments, copied out of `target` into the run's folder (`table11.sh` hard-codes its own exe folder).
  - **(a) The held-out check.** CHECK_FAST=1 and no rules, on `crates/church-bv/data/held_{11,13,15,17}.txt`. Arms: main, the branch, and
    the branch with `ABLATE=shrmask`, run with the test exe as `docs/runs/2026-11-24/scripts/table11.sh` does. Per band,
    print missed, and NOT PROVED from the `CHECKED` line, since main has no NOTPROVED print.
  - **(b) The kernel check.** Band 11, CHECK_FAST=0, on the branch only. The kernel must accept every proof.
  - **(c) The loops.** `scripts/gate/streams_ab.sh`, main against the branch, at salts 1, 2 and 3, with `JOBS=2` and
    `ARM_MB=20480`. This measures the cost and the loops' M, which move by design.
- [ ] Launch it with `run.ps1 -Kind gate -Name lag-ab -Affinity CFF -MaxMemGB 45 -Detach`, and arm a watcher on
  `run.json`. Expected, as hypotheses:
  - In (a), band 11's NOT PROVED falls by up to 3, with missed about unchanged, since MACHINE counts as missed.
  - The shrmask arm shows whether any law needs `shr_mask_eq`.
  - In (c), job CPU moves less than the arms' noise; report it if not.
- [ ] Write up the result:
  - a doc 11 entry under "What the floor is made of", with the run id and counts;
  - the PARKED entry "A prover that knows what `shr1` means": the first cut landed, and the deletions are decided from
    the shrmask arm; its "(a) `shr1` as a one-step lag in `Machine::parse`" becomes "in `Pair::parse`";
  - this plan's front matter to `status: done`;
  - then run `cite_check.sh` and `tour_check.sh`. Expected: both exit 0.
