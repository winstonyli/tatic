### The curried rows read as unary: a spike (2026-11-17)

The two curried census rows (`inconsistent_arity_runtime_chosen_instance`, `inconsistent_arity_capturing_instance`;
"What blocks the last NotCovered rows", blockers C and M) are `NotCovered` because a module whose closures are called at
more than one arity compiles with `Dispatch::Curried`: its stage chains are text with no record or source, and
`proof/gate.rs#build` sets `fast` only for a module that is not curried and whose closure calls have one width. Two
ways out were weighed for s2: E, the stage chains as records with a new gate-side source kind, and B, currying in the IR
so the module becomes unary and the nested reading ("Unary closure calls nested") proves it. B looked blocked:
`jit/shape.rs#peel` strips every leading binder, so `\a.\b. e` is the same term as `\a b. e` and peels at arity 2.

**The rewrite.** Patch `docs/superpowers/spikes/2026-11-17-s2-b-curry-spike.patch` (on `320c237`; throwaway). Every
multi-binder lambda below the entry's own binders, `\a1 .. ak. e`, becomes `\a1. I (\a2. I (.. (\ak. e)))` with
`I = \z. z`. `peel` stops at the application, so every closure value has arity 1, the module is unary, `f 1 2` is
nested as `(f 1) 2`, and dispatch stays `Fast`. No index shifts: the inner lambda is `I`'s argument, not under its
binder. `I` is only called directly. The spike retries a curried compile on the rewritten term and keeps it when it is
no longer curried; it changes nothing in `proof/`, `jit/shape.rs` or `tatic-wasm`'s machine.

**Results** (runs `2026-11-17-s2b-rows`, `-s2b-full`, `-verify-s2b`):

| row | verdict | build | check |
|---|---|---|---|
| `inconsistent_arity_runtime_chosen_instance` | `Accepted` | 89,972 | 30,737 |
| `inconsistent_arity_capturing_instance` | `Accepted` | 68,002 | 25,578 |

- Both install and run compiled, and agree with `eval` on five arguments each.
- A saturating `f 1 2` is two `call_indirect`s at the unary width; each partial application of a capturing stage
  allocates 8 bytes. No stage chain and no `dynamic_apply` are emitted.
- The full suite fails only 5 pins of the old refusal (two `jit/tests.rs` declines, the baseline fixture and
  verdicts, and `a_curried_closure_call_is_not_covered`, which finds no curried census row left).
- The link from the source `h` to the rewritten `h'` was not checked in the pipeline. `verify/spec_check.rs` replays
  contractions forward from its source, and the rewrite is an expansion, so the forward check cannot certify it; the
  reverse one can: a trace of 2 contractions from `h'` to `h` checked `Ok` on the runtime-chosen row (run
  `-verify-s2b`; one row only; the trace caps of 256 steps and 4096 nodes bound how many binders it covers).

**Not covered.** A `rec` chain is left flat, so a module with a multi-arity `rec` closure value stays curried (the
verifier's probe: still curried, interpreted, agreeing with `eval`). Deleting `Dispatch::Curried`, the stage chains and
`dynamic_apply` needs an encoding for those or a decision to leave them to the interpreter. No timing was taken; the
1.56x of `docs/related-work/` §9 compares curried with
ordinary dispatch, not this rewrite with the stage chains.

**A rec value, and how many modules stay curried** (p1 and p2, patch
`docs/superpowers/spikes/2026-11-17-s2-p1p2-rec-curry-spike.patch`, on `83a9a9d`, the first patch included; runs
`2026-11-17-s2-p1-*`, `-p2-*`, `-p2s-*`, and a second agent's reruns `-verify-s2-*`). Six hand-written terms use a
multi-arity `rec` as a closure value at two arities (2 and 3 parameters, tail and non-tail self calls, a capture, an
`if` choosing between two recs); all compile curried.

- *Nested,* `rec g a. I (\b. body)`: `try_compile` declines all six, since the inner closure captures the rec's own
  self-reference (`jit/compile.rs#build_read`). Its reverse trace checks, because it contracts to the flat rec.
- *Wrapped,* the flat rec called directly under a unary wrapper `\x1. I (\x2. (rec g a b = body) x1 x2)` (free
  variables lifted): all six compile unary, are `Accepted` (build 119,641 to 287,853, check 32,871 to 78,150), agree
  with `eval`, and keep the rec's `loop $top`; a saturating call adds one 8-byte allocation and two `call_indirect`s at
  the wrapper. Its reverse trace fails on all six ("replay does not end at the claimed term"): contracting the `I`s
  leaves `\x. \y. R x y`, not `R`, an eta step `spec_check` does not have (the reason is an inference).
- *Corpus:* across the non-ignored suite, 3 distinct terms end curried in `compile_specialised` without the retry and
  0 with it, the rec extension changing nothing (no suite term is a curried rec value). Of the 3, two run in the
  interpreter today and one, the bench pair `(rec v0 v1 v2 v3 = ..) 150 (\v0. \v1. v0+v1) 0`, installs through the
  fallback prover. 5 further terms are curried only in tests that call `try_compile` directly. The 15 ignored tests
  were not run.
- *The link is unchecked in both patches:* `jit/compile.rs#curry_retry` returns the rewritten term as `specialised`,
  and `try_install` proves it with nothing checking `h` against `h'`, so every retried install above rests on a
  certificate that is not run (the second agent's finding). Building B means running the reverse trace before the
  retry is kept, and an eta step, or no wrapped recs, for a rec value.
