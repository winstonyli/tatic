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
1.56x of `docs/related-work/09-the-arity-polymorphism-investigation-compile-rs-findings.md` compares curried with
ordinary dispatch, not this rewrite with the stage chains.
