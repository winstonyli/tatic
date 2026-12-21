---
status: draft
---

# The applied entry: a term is compiled as its call

Design only; nothing is built. It replaces two parked entries of `PARKED.md`: "An entry that answers a function is
compiled at its own count" and "A term that answers a function is not compiled at the count it is called with". The measurements it rests on are in `docs/tier-cycle/`, "The fold step (2026-12-11)"
(d3, e2, g3 and i3, 2026-12-21), and are not repeated here.

## The problem

The engine installs a term `h` for calls of `n` arguments (`crates/tatic/src/jit.rs#try_install`), but asks the
compiler about `h` alone, and the fragment's arity is the number of binders `h`'s reading has. An entry that writes
fewer parameters than its call passes, because it answers a function, declines or compiles at the wrong count: most
of the typed family's declined terms (d3).

## The design

An install at `n` arguments claims one thing: for every `a1 .. an`, the code answers what
`eval::apply_term(h, [a1 .. an])` answers. That is a claim about `h` applied to `n` numbers, not about `h` in every
context. So the call, closed over its arguments, is as good a source for the pipeline as `h`:

    applied(h, n) = \w1 .. wn. h w1 .. wn        (h closed, so unshifted)

For a closed `h`, `apply_term(applied(h, n), a)` and `apply_term(h, a)` are the same `Result` for every `a` of
length `n`: the first binds the `wi`, then evaluates `h` and applies it to each in order, which is what `apply_term`
does with `h`. The two terms are not equal in every context (`applied(h, 1)` is a closure where `h` may fail or
loop), and nothing here says they are. `applied(h, n)` is a proof device: it is never evaluated.

The compiler picks the source: `h` itself when `h` writes exactly `n` binders (its leading `Abs` count, or a root
`Rec`'s own count) or is open, and `applied(h, n)` otherwise. From there the pipeline is today's: under a lambda
chain or an `if` the specialiser contracts the applied spine (a bound `Var` is a value) and distributes or folds
what is left, and any other head (a short `Rec`, an application) is tried as the applied term stands. No step
kind is added and no trace is new.

### What is trusted

- `spec_check::applied(store, h, n)`, new, in the trusted file: `None` when `h` is open (its own `has_free_var`;
  `check` cannot see this, since the new binders would capture a free index); else `n` applications to
  `Var(n-1) .. Var(0)` under `n` binders, in a store of its own, as `check` copies. About fifteen lines, no
  substitution. The statement above goes in the `spec_check.rs` header beside the step arguments.
- The driver that calls it (`compile.rs`), as it is trusted today to call `check`.
- Typing stays where it is, after the compile, asked of `h` at `n`. If `h` has type `Int^n -> Int` so has
  `applied(h, n)`, and the steps keep it; `docs/proven.md` gains the βv case, which it lacks.

`verify`'s sample battery compares the code with `apply_term(h, sample)`, the same claim, independently.

### The interface

- `compile::compile_specialised(store, h, n)` and `compile_specialised_why` take the count.
  `Compiled::specialised` is `None` only when the term compiled is `h`: from the applied source every return,
  the unreduced fallback of `compile_candidate` included, carries the term compiled, so the gate's proof term is
  never `h` there.
- A fragment whose arity is not `n` is `NotCompilable`, as any decline.
  `try_install` returns `Result<(), CacheEntry>`: the "cache nothing" case goes.
- Every outcome is now a fact about `h` at a count, so the cache is keyed by `(h, n)` (decided 2026-12-21, over
  keeping `h` and caching nothing reached at a count): `CacheEntry::Compiled`'s `arity` and the two tests on it
  (`apply`, `call_compiled`) go, `is_kernel_verified` takes the count (the repl and the demo pass their call's), and a term typed at several
  counts is installed at each it is called with.
- z1's second attempt (the half of `compile_expanded` after an expansion declines) and e3's skip go: with the
  call as the source it moves no verdict of the typed family (i3: the family only, a wrapper in the source).

Before the second attempt is deleted the plan runs the typed family and the templates z1 took (b2) from the built
source, with and without it, at the level of the family's `outcome` (compile, typing, gate: the engine cannot run
the family, whose terms may loop on its samples). A verdict the second attempt alone takes keeps it, and this spec
is amended.

## Costs and risks

- 43 calls of `compile_specialised` and `compile_specialised_why` in 12 files and 59 of `is_kernel_verified` in 8
  (`demo` and `repl` among them) pass a count. The pinned family's `outcome` takes the least count from 0 to 6 the
  term is typed at, so its golden moves by the terms taken and its "not typed at its count" branch goes.
- A wrong-count call is now cached as a decline at that count: `jit/tests.rs`'s mismatched-count test changes its
  premise.
- The causes that stop an applied term stay: a call cycle, a comparison as a value, an own name, a short `Rec`
  (g3, i3).

## Approaches

Searched: for each piece of the parked step and of this spec's drafts, what would have to be true for it not to
exist. The step kind goes if the claim is the call's. A search for the typed count goes because the caller's count
is the count. A builder that contracted the applied spine itself, with a trace of its own, goes once `h` is a source
in its own right. Moving the typing before the compile goes with the arity test read as a decline. Nothing found
removes `applied` itself: a check that a compiler-built term is `h` applied to `n` binders is no smaller than
building it.

- **Two sources** (this spec; no surveyed design states the install claim this way): `h` when it writes its `n`
  binders, the applied term otherwise. Modules and proof terms of today's installs are untouched.
- **One source**: always the applied term. One path and no `Option` in `Compiled`, and a root `Rec` becomes a
  nested one, so the entry needs no rule of its own in the own-name design
  (`docs/superpowers/specs/2026-12-19-self-ref-design.md`, unbuilt). Every install then checks a trace, every root
  `Rec`'s module changes, and a term past the checker's `MAX_NODES` that compiles unspecialised today declines. It
  moves no verdict of the family (i3); what it changes is measured in `docs/tier-cycle/`, "The applied entry
  (2026-12-21)". It is this spec with the binder test deleted, so it can follow.
- **Eta at the entry as a checked step** (the parked design): valid only at the root, so a positional side
  condition in the checker that serves only the entry.

## End-state fit

| Change | Where | Replaces | Deletes |
|---|---|---|---|
| `applied` and its paragraph | `crates/tatic/src/verify/spec_check.rs` | nothing | nothing |
| the count, the choice of source, the doc comments on the attempts | `crates/tatic/src/jit/compile.rs` | starting from `h` always | the second half of `compile_expanded` (z1's attempt, e3's skip) |
| the cache key, `is_kernel_verified(h, n)`, the comments on arity and on the second attempt | `crates/tatic/src/jit.rs` | the mismatch branch | `CacheEntry::Compiled::arity`, `apply`'s arity guard, the `Option` in `try_install`'s error |
| the βv typing lemma | `docs/proven.md` | nothing | nothing |
| flow steps 3, 4, 5 and 7, the installation gate's glossary line | `docs/TOUR.md` | the sentences on a count mismatch, on what is compiled and on the second attempt | nothing |
| the two parked entries | `PARKED.md` | both, by one `decided against` line for eta at the entry | both |
| tests and callers | per Costs; the compile tests gain a row per kind of entry and `applied` on an open term | nothing | the second attempt's tests |
