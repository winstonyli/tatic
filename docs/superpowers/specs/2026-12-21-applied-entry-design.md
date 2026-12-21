---
status: draft
---

# The applied entry: a term is compiled as its call

Design only; nothing is built. It replaces the parked step of `PARKED.md`, "An entry that answers a function is
compiled at its own count". The measurements it rests on are in `docs/tier-cycle/`, "The fold step (2026-12-11)"
(d3, e2 and g3, 2026-12-21), and are not repeated here.

## The problem

The engine installs a term `h` for calls of `n` arguments (`crates/tatic/src/jit.rs#try_install`), but asks the
compiler about `h` alone, and the fragment's arity is the number of binders `h`'s reading has. An entry that writes
fewer parameters than its call passes, because it answers a function, declines or compiles at the wrong count: most
of the typed family's declined terms (d3). The parked step took these with a new trusted rewrite, eta at the entry,
whose equivalence holds only under full application.

## The design

An install at `n` arguments claims one thing: for every `a1 .. an`, the code answers what
`eval::apply_term(h, [a1 .. an])` answers. That is a claim about `h` applied to `n` numbers, not about `h` in every
context. So the term the pipeline starts from is the call, closed over its arguments:

    applied(h, n) = \w1 .. wn. h w1 .. wn        (h closed, so unshifted)

For a closed `h`, `apply_term(applied(h, n), a)` and `apply_term(h, a)` are the same `Result` for every `a` of
length `n`: the first binds the `wi`, then evaluates `h` and applies it to each in order, which is what `apply_term`
does with `h`. The two terms are not equal in every context (`applied(h, 1)` is a closure where `h` may fail or
loop), and nothing here says they are. `applied(h, n)` is a proof device: it is never evaluated.

The compiler then contracts the entry's own spine, giving the **entry form**, and today's pipeline runs on the entry
form exactly as it runs on `h` now:

βv steps while the head is a lambda and arguments remain (a bound `Var` is a value); or, when `h` is a `Rec` of
exactly `n` binders, the one `Eta` step; otherwise nothing. The builder stops at `MAX_STEPS` and `MAX_NODES` as the
specialiser does, and declines. So a lambda chain or a `Rec` of `n` binders has `h` itself as its entry form, node
for node, and everything after is today's; so has any `h` when `n` is 0. An
`h` with fewer binders leaves its body applied to the remaining `wi`, which the specialiser contracts, distributes
or folds, and where `expand_recs` wraps a short `Rec`: the case e2 measured, by writing the wrapper in the source.

The entry-form trace is one more checked trace in front of today's (`applied(h, n)` to the entry form, by
`spec_check::check`). No step kind is added, and the spine steps are emitted by the compiler, untrusted.

### What is trusted

- `spec_check::applied(store, h, n)`, new, in the trusted file: `None` unless `h` is closed (its own
  `has_free_var`; `check` cannot see this, since the new binders would capture a free index) and the result is
  within `MAX_NODES`; else `n` applications to `Var(n-1) .. Var(0)`
  under `n` binders, in a store of its own, as `check` copies. About fifteen lines, no substitution.
- The statement above, as a paragraph of the `spec_check.rs` header beside the step arguments.
- Typing: `well_typed` is asked of `h` at `n`, before the compile, so a call at a count `h` is not typed at (more
  binders than arguments, say) is `IllTyped` there. If `h` has type `Int^n -> Int` so has `applied(h, n)` (the
  application rule), and the steps keep it; `docs/proven.md` gains the βv case, which `jit.rs`'s comment names and
  the file lacks.

`verify`'s sample battery compares the code with `apply_term(h, sample)`, the same claim, independently.

### The interface

- `compile::compile_specialised(store, h, n)` and `compile_specialised_why` take the count. `Compiled::specialised`
  is always the term compiled; the `None` arm and `try_install`'s `map_or((terms, h), ..)` go.
- The fragment's arity is `n` when every step keeps the type, and the call is typed by then. `try_install` keeps
  the test as a builder bug (a new `BuilderBug` variant): it replaces the mismatch branch and its comment.
- Every outcome, a decline included, is now a fact about `h` at a count. Proposed: the cache is keyed by `(h, n)`,
  so `CacheEntry::Compiled`'s `arity`, `apply`'s arity guard and the "leave the cache untouched" case go,
  `is_kernel_verified` takes the count, and a term typed at several counts is installed at each it is called with
  (open decision 1).

## What it does not do

- The causes that stop a wrapped term stay: a call cycle, a comparison as a value, a short call of an own name
  (g3).
- An entry `Rec` that uses its own name as a value is not taken: its entry form is the `Rec`. Keeping the wrapper
  where that declines is the entry half of the own-name design
  (`docs/superpowers/specs/2026-12-19-self-ref-design.md`, unbuilt), and needs nothing trusted beyond this.
- Whether z1's second attempt is still needed once the pipeline starts here is not decided here.

## Costs and risks

- Every install checks one more trace of at most `n` steps, and `Stats::specialised` no longer tells an install
  that was rewritten from one that was not: it is redefined as a trace beyond the entry form's, or removed.
- 43 calls of `compile_specialised` in 12 test files pass a count, the `specialised.is_some()` assertions of
  `compile/tests.rs` lose their meaning, and the pinned family's `outcome`, which reads the count from the fragment,
  takes the least count the term is typed at.
- e2 measured the gate's verdict on a wrapper written in the source, for the 464 terms typed at exactly one count,
  above their written parameters: not an install, and not compared with `eval`. A plan's first task is the whole family
  through `try_install`, with its golden moving only by the terms taken.

## Approaches

Searched: for each piece of the parked step, what would have to be true for it not to exist. The step kind goes if
the claim is the call's. A second entry point to the checker (from `h`, and from the applied form) goes because the
entry form of a full lambda chain is `h`. A search for the typed count goes because the caller's count is the count.
A forward eta in the specialiser, and an order between a contracted and a kept wrapper, go once the entry form is
defined by the spine alone. Asking the program to write the wrapper, and justifying the expansion by an analysis of
uses (GHC's call arity), were dropped: the engine's one use is the call it installs for. Nothing found removes
`applied` itself: a check that a compiler-built term is `h` applied to `n` binders is no smaller than building it.

The one rival with a mechanism is the parked design, eta at the entry as a checked step: valid only at the root,
since `\x. h x` and `h` differ under a context, so a positional side condition in the checker that serves only the
entry. This design is not one any surveyed project states: the install claim is the call's.

## Open decisions

1. The cache key `(h, n)` against keeping `h` and caching nothing that was reached at a count: the first is one
   rule and installs each count; the second keeps the cache's shape and retypes a mistyped call each time.

## End-state fit

| Change | Where | Replaces | Deletes |
|---|---|---|---|
| `applied` and its paragraph | `crates/tatic/src/verify/spec_check.rs` | nothing | nothing |
| the count, the entry-form builder (new), the claim comment (four traces for three) | `crates/tatic/src/jit/compile.rs`, `compile_specialised` and `compile_candidate` | starting from `h` | `specialised: None` |
| typing first, the arity bug check, the cache key | `crates/tatic/src/jit.rs` | the mismatch branch | `CacheEntry::Compiled::arity`, `apply`'s arity guard, `map_or((terms, h), ..)` |
| the βv typing lemma | `docs/proven.md` | nothing | nothing |
| steps 4 and 5, the installation gate's glossary line | `docs/TOUR.md` | the sentences on a count mismatch and on what is compiled | nothing |
| the parked entry | `PARKED.md` | nothing | the entry; a new one asks whether z1's attempt is still needed |
| tests | `jit/compile/tests.rs` (a row per kind of entry, `applied` on an open term), `gate/tests/typed_family.rs` and its golden, the callers | nothing | nothing |
