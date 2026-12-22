---
status: active
---

# The applied entry: a term is compiled as its call

Design only; nothing is built. It replaces two parked entries of `PARKED.md`: "An entry that answers a function is
compiled at its own count" and "A term that answers a function is not compiled at the count it is called with". Its
measurements are in `docs/tier-cycle/`, "The fold step (2026-12-11)" (d3, e2, g3, i3) and "The applied entry
(2026-12-21)" (the j and k surveys), and are not repeated here.

## The problem

The engine installs a term `h` for calls of `n` arguments (`crates/tatic/src/jit.rs#try_install`), but asks the
compiler about `h` alone, and the fragment's arity is the number of binders `h`'s reading has. An entry that writes
fewer parameters than its call passes, because it answers a function, declines or compiles at the wrong count: most
of the typed family's declined terms (d3).

## The design

An install at `n` arguments claims one thing: for every `a1 .. an`, the code answers what
`eval::apply_term(h, [a1 .. an])` answers. That is a claim about `h` applied to `n` numbers, not about `h` in every
context. So the compiler's source is the call, closed over its arguments, and never `h`:

    applied(h, n) = \w1 .. wn. h w1 .. wn        (h closed, so unshifted)

For a closed `h`, `apply_term(applied(h, n), a)` and `apply_term(h, a)` are the same `Result` for every `a` of
length `n`: the first binds the `wi`, then evaluates `h` and applies it to each in order, which is what `apply_term`
does with `h`. The two terms are not equal in every context (`applied(h, 1)` is a closure where `h` may fail or
loop). `applied(h, n)` is a proof device: it is never evaluated.

From there the pipeline is today's. Under a lambda chain or an `if` the specialiser contracts the applied spine (a
bound `Var` is a value) and distributes or folds what is left: a chain called at the count it writes compiles to the
module it has today (measured on the typed family). Any other head is tried as the applied term stands: a root `Rec` becomes a nested one under the
`n` binders, so the engine no longer installs a module whose entry is a `Rec`. An open `h`
has no applied term and the driver declines it (`Outside(Open)`; today it reaches the same cause or an earlier one).

### What is trusted

- `spec_check::applied(store, h, n) -> Option<(TermStore, Hash)>`, new, in the trusted file: `None` when `h` is open (its own `has_free_var`;
  `check` cannot see this, since the new binders would capture a free index); else `n` applications to
  `Var(n-1) .. Var(0)` under `n` binders, in a store of its own, as `check` copies. About fifteen lines, no
  substitution. The statement above goes in the `spec_check.rs` header beside the step arguments.
- The driver that calls it (`compile.rs`), as it is trusted today to call `check`.
- Typing stays where it is, after the compile, asked of `h` at `n`. If `h` has type `Int^n -> Int` so has
  `applied(h, n)`, and the steps keep it; `docs/proven.md` gains the βv case, which it lacks.

### The interface

- `compile::compile_specialised(store, h, n)` and `compile_specialised_why` take the count.
- `Compiled::specialised`, an `Option`, becomes `Compiled::term`, the store and term compiled: the applied term or
  a checked rewrite of it, always the gate's proof term. `Stats::specialised` goes: it would equal `compiled`.
- A fragment whose arity is not `n` is `NotCompilable`, as any decline.
  `try_install` returns `Result<(), CacheEntry>`: the "cache nothing" case goes.
- Every outcome is now a fact about `h` at a count, so the cache is keyed by `(h, n)`: `CacheEntry::Compiled`'s
  `arity` and the two tests on it (`apply`, `call_compiled`) go, and `is_kernel_verified` takes the count (the repl
  and the demo pass their call's).
- z1's second attempt (the half of `compile_expanded` after an expansion declines) and e3's skip go: with the
  call as the source it moves no verdict of the typed family (i3) or of the 86 recorded templates (j survey).
  If the plan's rerun from the built source finds a verdict only the second attempt takes, it stays and this spec
  is amended.

## Costs and risks

- Measured (j survey): the compile stage takes 1.06 times today's instructions over the family, 347 more terms
  compiled and the second attempt still in place; every compiled root `Rec`'s module is larger (1.15 times at the
  median) and its gate work 1.37 times (4.3 at most; the family's largest is a third of the budget); no verdict
  moves. A root `Rec` is entered through one more direct call, 7 to 12 instructions (q3).
- The applied term has `3n` more nodes, and under a root `Rec` they stay. Within `3n` of the compiler's tree limit
  such a term declines; within `3n` of the checker's node limit a term is compiled unspecialised. No corpus term is
  in either band (j survey; the fuzzers' and the unit tests' terms were not sized). The one census term over the
  node limit gains a function, compiled unspecialised from its applied form by the module's look, and stays `Accepted` (spike).
- Every caller passes a count (44 calls of the two drivers, 42 of `is_kernel_verified`); a test with no call in
  hand passes the count the term writes (`shape::peel`). The pinned family's `outcome` takes the least count from 0
  to 6 the term is typed at, so its golden moves and its "not typed at its count" branch goes.
- The goldens and tests that pin a root `Rec`'s module, or a term compiled as written, move; the plan lists them.
  Decided 2026-12-21 (r1): the tests that edit a root `Rec`'s entry code follow the engine's module, addressing
  the function that holds the loop through one shared helper; the support for an entry that is a `Rec` stays, since
  nested `Rec`s use it (`PARKED.md`, "An entry that is a `Rec` is no longer installed").

## Approaches

Searched: removed the step kind (the claim is the call's), the search for a typed count (the caller's is the
count), a builder that contracts the applied spine (the specialiser does), and the binder test with the `Option`
and the statistic it fed (no corpus term is declined by the applied term's size). Nothing found removes `applied`:
a check that a compiler-built term is `h` applied to `n` binders is no smaller than building it.

- **One source** (this spec; no surveyed design states the install claim this way): always the applied term. The
  own-name design (`docs/superpowers/specs/2026-12-19-self-ref-design.md`, unbuilt) then needs no rule for the
  entry beyond the reading's one test (`Slots::var` declines the entry's own name as `OwnName`).
- **Two sources**: `h` when it writes its `n` binders, the applied term otherwise. Cheaper and the same verdicts
  (j survey), at the price of a binder test and, with own names, of a retry or a source test to pick the applied
  term for a root `Rec`. A root-kind test in place of the binder test has one source's costs and keeps a test.
- **The claim as the checker's start state**: the checker starts from `h` applied to `n` fresh variables and no
  term is built. Not tried: it moves the trusted boundary into the trace format.
- **Eta at the entry as a checked step** (the parked design): valid only at the root, so a positional side
  condition in the checker that serves only the entry.

## End-state fit

| Change | Where | Replaces | Deletes |
|---|---|---|---|
| `applied` and its paragraph | `crates/tatic/src/verify/spec_check.rs` | nothing | nothing |
| the count, the applied source, `Compiled::term`, the claim's doc (`t` answers what `applied(h, n)` does) | `crates/tatic/src/jit/compile.rs` | starting from `h` | `Compiled::specialised`, the second half of `compile_expanded` (z1's attempt, e3's skip) |
| the cache key, `is_kernel_verified(h, n)`, the comments on arity and on the second attempt | `crates/tatic/src/jit.rs` | the mismatch branch | `CacheEntry::Compiled::arity`, `apply`'s arity guard, the `Option` in `try_install`'s error, `Stats::specialised` |
| the βv typing lemma | `docs/proven.md` | nothing | nothing |
| flow steps 2, 3, 4, 5 and 7, the glossary lines on the installation gate and `CacheEntry`; the cache-key sentence of `README.md` | `docs/TOUR.md`, `README.md` | the sentences on a count mismatch, on what is compiled and on the second attempt | nothing |
| the two parked entries | `PARKED.md` | both, by one `decided against` line for eta at the entry | both |
| tests, goldens and callers | per Costs; the compile tests gain a row per kind of entry and `applied` on an open term | the tests of a term compiled as written | the second attempt's tests |
