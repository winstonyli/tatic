---
status: done
---
# l3 (guarded case-tree lemmas) and reachable-only Moore classes: implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: use superpowers:executing-plans (inline) to implement this plan task by task. Steps use checkbox (`- [ ]`) syntax.

**Goal:** `tree_proof`'s per-(side, j) case-tree lemmas split only over carry vectors the machine can reach (l3, x1), and
the Moore search then merges classes over reachable vectors only, lowering m (x2). Same laws proved; less kernel work.

**Architecture:** R, the carry vectors a side reaches from all-false over every input bit (the lag's `f` too), is computed
per side in `moore_encoding` and kept on `Encoding` as `reach` (x2 needs it there; this overrides PARKED's "built in
`StepProof::new`, not on `Encoding`", whose reason was an unchanged Moore search). Where a side's R is not every vector
(t1), its lemma j states `Id(I(c), true) -> Id(F_j, G_j)` (I = `table_body(R)`), its case tree splits carries first, and
a node with no reachable completion closes by one shared `absurd` lemma where F_j and G_j reduce to lambdas (the kernel
has no eta, so a bare carry output, as at an `lt` or `shl1` root, splits on to its literal leaves, where they always
reduce). A preservation lemma, the same family's slot j = m + 1 with (F, G) = (I(next c), true) and keyed on the machine
and inputs alone (u1), carries the hypothesis from position to position in `tree_proof`, from `refl(true)`. One case-tree
core, `lemma_tree`, with a lead and a cut parameter; today's `lemma_n` is a wrapper over it (v1). x2 restricts the
refinement and `try_encoding`'s rows to R, which the guard makes sound.

**Spec:** PARKED's "Cheaper case-tree lemmas for `tree_proof`" (q1; t1 u1 v1) and the s1 probe
(`docs/runs/2026-11-25/patches/l3-probe.patch`; `docs/tier-cycle/`, "What the floor is made of").

## End-state fit

- `crates/church-bv/src/machine/tests.rs` (new): machine.rs's 13 top-level tests, moved unchanged (room under the limit).
- `crates/tatic-wasm/src/encoding/tables.rs`: `lemma_tree(k, lead, body, leaf, cut)` holds `lemma_n`'s old body;
  `lemma_n` is a one-line wrapper (lead 0, no cut), so its other callers are unchanged.
- `crates/church-bv/src/machine.rs`: `reachable`; `Encoding.reach`; `absurd()`; `StepProof` gains the I bodies, a
  guarded `lemma` (slot m + 1 is preservation) and `inst`; `eq` takes each side's extra arguments; `tree_proof` threads the
  hypothesis. Deletes the stale "Shared by `tree_proof` and the width-free fold" (no fold uses `StepProof`).
- x2 in `moore_encoding`/`try_encoding` (same file).
- Docs: `docs/TOUR.md`'s `Encoding` and `StepProof` entries (and the same stale fold wording there); doc 11's "What the
  floor is made of" gets the result; PARKED's l3 sentences are deleted from the entry, k1/k3 stay.

---

### Task 1: move machine.rs's tests — done (57d3c70)

### Task 2: `lemma_tree`, `lemma_n` its wrapper — done (07477fe)

- [x] `pub fn lemma_tree(k, lead: usize, body, leaf, cut: Option<&dyn Fn(&[Option<bool>], &[Expr]) -> Option<Expr>>)
  -> Expr` in `tables.rs`: splits bits `lead..k` then `0..lead`, first open one first; where `cut` is given it gets each
  node's values and its bits as the proof's context sees them (literals, or `var(2k-1-m)` for an open `v_m`) and a `Some`
  proves the node outright. `lemma_n` = `(lemma_tree(k, 0, body, leaf, None), lemma_n_ty(k, body))`.
- [x] Run `tree_proof_terms_are_pinned` and the tatic-wasm suite — Expected: pass (same terms). Commit.

### Task 3: R on `Encoding`, guarded lemmas, preservation, threading (x1) — done (2d796b0)

- [x] Failing tests first, in `machine/lag.rs`'s tests: `a_side_with_unreachable_carries_is_guarded` — L1 at n = 4, k = 3
  (positions past n included): some side's `reach` is not all true, `add_tree_law` binds a key ending `|keeps`, and the
  proof checks (`job.lemmas.ck`); and the same for an `lt` root and a `shl1` root with a dead carry prefix shorter than c
  (candidates `lt(sub(x, 0), y) = lt(x, y)`, `shl1(sub(x, 0), 0) = shl1(x, 0)`; whichever `tree_encoding` accepts).
  Expected RED: no `reach` field.
- [x] `fn reachable(raw: &[Vec<bool>], c: usize, k: usize) -> Vec<bool>` (search from 0 over `raw`); `moore_encoding`
  fills `Encoding { phi, g, reach }`.
- [x] `fn absurd() -> (Expr, Expr)`: the probe's `l3_absurd`, bound by `shared_lemma(job, "tree|absurd")` only when some
  side is guarded, so a pair with both R full binds today's lemma set (the pinned test hashes it).
- [x] `StepProof::new` builds `guard[side]: Option<Expr>` (`table_body(reach)` when not all true). `lemma(side, j,
  absurd: Option<Expr>)`: unguarded as today; guarded: `(a, b)` is today's for j <= m and `(I(next c), true)` for
  j = m + 1, body `arrow(Id(I(c), t), Id(a, b))`, leaf `lam(hyp, refl(a))`, lead = operand count, cut at a node whose
  carry prefix has no reachable completion and where `whnf(a)` and `whnf(b)` are lambdas: `lam(hyp, absurd a↑ b↑ var0)`.
  Slot m + 1's key is `tree|{machine key}|{inputs}|{nv}|keeps` (u1).
- [x] `inst(lem, ug, st, extra)` (today's closure in `eq`); `eq` takes `extra: [&[Expr]; 2]`, empty for an unguarded
  side. `tree_proof` keeps `hp[side]: Vec<Expr>` (`[refl(t)]` on a guarded side) and, in the `for side` loop before
  `st[side]` is reassigned, sets it to `[inst(keeps, ug, st, hp)]`.
- [x] TOUR entries; run the new tests (GREEN), the lag tests, `tree_proof_terms_are_pinned`, the church-bv and tatic-wasm
  suites, `tour_check.sh`, `size_check.sh` — Expected: all pass. Commit.

### Task 4: reachable-only Moore classes (x2) — done (cb93428)

- [x] Step 0: print m before and after on the lag tests' laws; the first whose m falls is the fixture (else one of the
  16 lagged rules from the s1 count, added to the lag tests).
- [x] Failing test: `reachable_classes_lower_m` asserts that fixture's new m and that its proof checks.
- [x] `moore_encoding` refines and numbers vectors in R only (others class 0); `try_encoding` skips rows at vectors
  outside R. A pair whose sides both have full R is unchanged.
- [x] Run the new test, the lag tests, `tree_proof_terms_are_pinned`, the suites. Commit.

### Task 5: gate

- [x] Build A (d0dd636), B (Task 3), C (Task 4) at `--profile sweep`; icount A B C A B C of one salt-1 sweep at 2 lanes on
  CPU 4 (`docs/runs/2026-11-25/scripts/l3_ab.sh`, after `m1_ab.sh`); the accepted rules of all six sweeps identical. Then
  one timed A C A C (`run.ps1 -Timed`) to confirm the direction in wall time.
- [x] Record: runs rows, doc 11 paragraph (B/A for x1, C/B for x2), PARKED. Final whole-branch review (Sonnet). Commit.
