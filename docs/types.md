# The closures fragment's type system

`compile.rs`, `shape.rs` and the `proof` module (`proof.rs` and the files
under `proof/`, called `proof.rs` below) together implement a small, informal type
system for the "first-order arithmetic with self-recursion and closures"
fragment described in `compile.rs`'s own module docs. It has never been
written down as one thing — it's assembled from several independently-
computed pieces, spread across those modules, that happen to agree with each
other by construction rather than by being checked against a single
specification. This document states it as one system: its grammar, its
types, its typing judgment, where each rule is actually implemented, and
— the main finding of writing it down — a real gap between what the
system's types claim and what the kernel actually checks.

It formalizes what's *already implemented*. See the very last section for
what a more principled version could look like, and why that's a
materially bigger, separate piece of work.

## 1. The fragment's grammar

Every rule below is over `term.rs`'s `Term` enum, restricted to the
"compilable fragment" `compile.rs`'s own module docs define: closed
expressions built from `Var`/`Lit`/`Prim`/`If`, fully-saturated self-calls
(optionally `Rec`-wrapped), applications of a variable or a literal
lambda ("combinator"), an under- or over-applied literal lambda, and a
literal lambda used as a bare value. A term outside this fragment simply
has no typing derivation below — `None`, propagated with `?` throughout
those modules, not a stuck or ill-typed judgment.

## 2. Types

Two types, in the sense that every subterm in scope denotes as one or the
other:

```
τ ::= Int | Clo
```

`Int` is the kernel's postulated `Int : Sort(0)` (`ArithPostulates::new`).
`Clo` is really a **family of kernel types, `Clo_k := Int -> .. -> Int`
(`k` copies)** — the literal curried arrow type, *not* a postulate, one
per distinct arity `k` actually used (`ClosurePostulates::clo_ty`; sections 6.2 and 7;
`docs/related-work/` section 11). `Clo_k` and `Clo_j` are already structurally distinct Pi
types whenever `k ≠ j`, so `kernel::check` itself rejects a `Clo_j` value
supplied where `Clo_k` is expected, for free, from ordinary Pi-formation —
arity agreement is a genuine kernel-checked property, not Rust-asserted,
with no reliance on remembering "which arity was already postulated" the
way the opaque-tag scheme needed. Rust-level code (`Option<usize>`, `None`
meaning `Int` and `Some(k)` meaning "a closure always called with exactly
`k` arguments") still decides *which* `k` to ask `clo_ty`/etc. for at each
call site — the type system's rules (section 4) are unchanged in shape,
each one keyed by whatever `k` its own `Γ`/`param_types`/
`combinator_return_type` already carries — but the kernel-level type that
choice produces is not a single blind `Clo`, and calling a `Clo_k`
value is ordinary function application (section 4.4).

## 3. Contexts

A context `Γ` is a finite map from a de Bruijn `Var` index (`0..arity`,
one combinator's own declared parameters) to `Option<usize>` — `Γ(i) =
Some(k)` reads as `Γ ⊢ i : Clo_k`, `Γ(i) = None` as `Γ ⊢ i : Int`. In code
this is `param_types: Vec<Option<usize>>` (or `ctx.closure_arities` on
`compile.rs`'s side, computed by the identical algorithm — see below).

`Γ` is computed once per combinator, *before* any typing derivation over
its body runs, by a separate inference pass — not part of the typing
judgment in section 4, but its precondition.

### 3.1 Inferring `Γ`: `infer_closure_arities` / `scan_for_closure_calls`

(`shape.rs`, used identically by `compile.rs`'s own `build_function` and by
`proof/closures.rs`'s `param_types_for`.)

This is a **use-site scan**, not unification: walk a combinator's body
once (nested lambdas included), and for every `Var(i)` (a parameter or a capture) that's ever the callee of an
application, record the argument count `k` at that call site. Two rules, and a third
at saturated calls:

- **Consistency.** Every call site for the same `i` must agree on `k`, or
  `i`'s own classification becomes `ArityUse::Inconsistent` rather than
  `ArityUse::Consistent(k)` (the scan itself no longer aborts on finding
  one — every other `Var`'s own classification in the same body is still
  reported; see `shape::ArityUse`'s own docs). For `Γ`'s own purposes
  (this section, and everything built on it in sections 4-7) the two
  outcomes are equivalent: `param_types_for` maps *both* "absent" and
  `Inconsistent` to `Γ(i) = None`, exactly the "default" rule below —
  there is still no way to assign `i` a single `Γ(i)` correct at two
  different arities, and this type system still has no notion of arity
  polymorphism to reconcile them (see section 6.3). What changed is only
  on `compile.rs`'s own side, entirely outside this type system: an
  `Inconsistent` entry compiles in a unary module (every closure value
  of one argument, calls nested), and a term that would otherwise
  decline is then curried in the source, its reverse trace checked
  (s2, 2026-11-18; until then a curried dispatch mechanism in the
  lowering did this). This started as a purely operational
  fallback with no kernel-checked proof counterpart; `proof::
  prove_closure_expr_instance`/`eval_dyn` (§6.3) now cover a real slice
  of it too, but *not* by extending `Γ` or this section's own typing
  judgment — they're a genuinely different, per-*instance* judgment
  (substituting a concretely-known argument in, rather than assigning
  `Γ(i)` a type valid at every occurrence), built specifically because
  there is no way to widen `Γ` itself to cover this case honestly.
- **Default.** `Γ(i) = None` (`Int`) for any `i` never used as a callee —
  including `i` never mentioned at all, and `i` read only as a plain
  value. There is no dedicated "closure value, never called" type; an
  unapplied closure-typed parameter is classified `Int` by this pass and
  only escapes that at actual use sites that denote it directly as `Γ(i)`
  regardless (see the `Var` rule in section 4 — the *typing judgment*
  trusts `Γ` as ground truth once computed, it doesn't re-derive it).
- **What flows in.** At a saturated call (`LitLambda-Sat`, §4.5), a
  parameter that only flows out — every occurrence is the body itself or
  a branch of an `If` in such a position, as in `(lam (k) k)` — takes its
  argument's type instead (`param_types_at`). Its value reaches nothing
  but the result, so the identity is an ordinary combinator: `((lam (k) k) f)`
  has `f`'s type. A parameter read anywhere else (an operand, an
  argument, a capture) keeps the default, so `((lam (x) (add x 1)) (lam (z) z))` stays
  out of scope. When an instantiated closure type then leaves the call's
  type undetermined (`(lam (c k) (if (lt c 0) k 3))` at `(lam (z) z)`), the call
  declines: reading undetermined as `Int` is sound only while every
  parameter keeps its default.

The scan recurses into `If` branches, a self-call's own arguments, an
ordinary application's own arguments, and the lambdas and nested `Rec`s it
meets (as a value or as a call's root), with a binder depth: a call
`Var(j) a1 .. ak` with `j >= depth` is a call of outer variable `j - depth`
at arity `k`, so a parameter called only through a capture is seen at its
real arity. It skips the enclosing `rec`'s own self-reference at depth > 0,
and memoises on (hash, depth). It builds and denotes no nested body, so
"a capture that's itself a capture" still never arises (with `shape::peel`'s
own folding, section 3.2): the walk only reads call sites, and a capture is
typed in its capturing scope's `Γ`. A callee position it does not recognize (`Shape::OtherCall`, for example a `Rec` that does not peel to a
function) fails the whole scan: `infer_closure_arities` returns `None` and the term is declined.

### 3.2 `shape::peel`

Not itself part of the type system, but a precondition every rule below
assumes: `peel(h)` strips a leading `Rec` (if any) and then every
*consecutive* `Abs` layer, giving `(arity, body, is_rec)`. Consecutive
layers are always folded into **one** combinator — `(lam (a b) (lam (c) e))` and
`(lam (a b c) e)` are the same term after peeling, arity 3. This is why a
"returns a further closure" shape (the entire premise of over-application,
section 4.5) can only ever arise when `body`, once peeled, is something
other than a bare `Abs` — an `If` between two literal lambdas, most
commonly, since a bare nested `Abs` would already have been folded in.

## 4. The typing judgment

Written `Γ ⊢ e : τ`, read "with parameters (and, where noted, captures)
typed by `Γ`, `e` denotes a value of type `τ`". This is the judgment
`denote_closure` (`proof/denote.rs`) implements — one walker read three
ways through its `SelfCalls` argument (a whole function body; a self-call
argument; a leaf's own expression with self-call occurrences replaced by
induction placeholders), so the rules are the *same* in each by
construction. The return value's `Denoted::Int(_)` vs.
`Denoted::Clo(_)` tag *is* the derived `τ`; there's no separate "type"
value anywhere, the tag on the elaborated kernel `Expr` doubles as it.

`compile.rs` has **no corresponding judgment**. It compiles by term
*shape* (is this node an `If`, an `App`, an `Abs`?), consulting `Γ` (its
own `ctx.closure_arities`) only to decide a call's *calling convention* —
`call_indirect` through a variable vs. a static `call` to a registered
combinator, and which `apply_k` arity to use. It never asks "does this
subterm denote `Int` or `Clo`" the way `proof.rs` must, because every
value is a plain `i64` at the compiled level regardless of type — `Int`
and `Clo` (a packed env-pointer/table-index pair) are laid out
identically, 8 bytes, indistinguishable at the machine level. `compile.rs`
is untyped by construction, not incidentally; see section 6.1.

### 4.1 Base cases

```
Γ ⊢ n : Int                                         (Lit)

Γ(i) = τ
─────────                                           (Var)
Γ ⊢ i : τ
```

`Var` covers both a combinator's own parameter (`i < arity`) and a
captured free variable (`i ≥ arity`, resolved against the *capturing*
scope's own `Γ`, not the combinator's — see section 5): both read the
same way (`Combinators`'s own docs: "either resolves the same way").

### 4.2 Arithmetic and branching

```
Γ ⊢ a : Int   Γ ⊢ b : Int
──────────────────────────                          (Prim)
Γ ⊢ a ⊕ b : Int

Γ ⊢ c : Int   Γ ⊢ t : τ   Γ ⊢ e : τ
────────────────────────────────────                (If)
Γ ⊢ (if c then t else e) : τ
```

`If`'s condition is always `Int` (`build_node`'s `If` arm additionally requires it
be a *direct comparison* — `Lt`/`Le`/`Eq` — wherever the branch is used to
gate recursion structure, a stricter requirement than typing alone, see
`compile.rs`'s/`proof.rs`'s own docs). The two branches must derive the
*same* `τ` — both `Int` (`ite_ref : Int -> Int -> Int -> Int`, eager,
`ArithPostulates::new`) or both `Clo` (`ite_clo_ref : Int -> Clo -> Clo ->
Clo`, lazily postulated, primed once per `prove_tail_recursive_universal` call so its
first use is never inside a truncating `params_and_close_typed` scope —
see `proof.rs`'s own docs on that staleness class). One of each is
rejected (`an_if_mismatching_int_and_clo_branches_is_out_of_scope`) — this
system has no sum/union type to reconcile them, only these two
uniformly-typed constructors.

### 4.3 A literal lambda as a value

```
h a literal lambda (or self-recursive value), own arity k > 0
m = combinator_return_type(h) as Clo_m, else 0   (§4.6)
───────────────────────────────────────────────────────────── (Abs/Rec-value)
Γ ⊢ h : Clo_{k+m}
```

`Int^k -> Clo_m` is `Clo_{k+m}`, arrow for arrow (`value_arity`; the
curry's `(lam (y) ((lam (k) k) (lam (z) (add y z))))` is a `Clo_2`). Otherwise accepted
regardless of what `h`'s own body does (`register`/
`mk_clo_ref`/`combinator_value` never denote it) — a call *through* this
value is what's actually typed, at whichever later use-site applies it,
by the rules below. Every site that types a value from its root
(`return_type_of`, `register`, `eval_dyn`) uses `value_arity`, so they
cannot disagree.

### 4.4 Calling a variable

```
Γ(x) = Clo_k   Γ ⊢ a_1 : Int  ...  Γ ⊢ a_k : Int
──────────────────────────────────────────────────  (Var-App)
Γ ⊢ x(a_1,...,a_k) : Int
```

Every argument, and the result, is `Int` — `Clo_k` itself *is*
`Int -> .. -> Int` (`k` copies), so this rule is nothing more than the
kernel's own ordinary Pi-application rule, unconditionally, regardless of
what `x`'s own real parameter types are (no axiom
mediates the call; section 7). This is a
genuine loss of precision lower_wat.rs's own `call_indirect` dispatch
already has (`proof.rs`'s docs: "per lower_wat.rs's `call_indirect`
dispatch, arguments are always `Int` regardless of the callee's own
signature") — a closure
that actually expects a `Clo`-typed argument, called through a variable,
is outside this fragment's own expressiveness entirely, not merely
unverified; that loss of precision is a property of `Clo_k`'s own chosen
shape (uniformly `Int`-typed parameters), not of how it's postulated. A
self-call (`x = Var(self_idx)`, `k = arity`, tail or not) follows the
identical shape but is a direct recursive reference, never a `Clo_k`-typed
value at all — its result is `Int` by this whole fragment's own founding
convention (every provable recursive function computes an `Int`), not
because anything computes it as such.

### 4.5 Calling a literal lambda: exact, under-, and over-application

```
h peels to (n, body, _)   Γ ⊢ a_1 : T_1  ...  Γ ⊢ a_n : T_n
(T_i from param_types_at(h, a), h's own i-th parameter's type, §3.1)
ρ = return_type_at(h, T)   (§4.6; None defaults to Int)
──────────────────────────────────────────────────────────── (LitLambda-Sat)
Γ ⊢ h(a_1,...,a_n) : ρ
```

`call_ref(h, T)`'s own postulated type is `T_1 -> .. -> T_n -> R` (`R = Clo`
iff `return_type_at(h, T)` says so, `Int` otherwise), one postulate per
`(h, T)`: `(lam (k) k)` called on an `Int` and on a `Clo_1` is two monomorphic
constants.

There is no `LitLambda-Under` rule: a literal lambda applied to fewer arguments than its arity
(`0 < k < n`) is outside the fragment. `jit/specialise.rs#curry` rewrites every such partial
application into nested one-argument lambdas before the prover or the lowering sees the term, so
`AppShape` returns `None` for an under-application and the prover declines a raw one; the curried
form is a lambda whose body returns a closure, typed by `value_arity`, which counts arrows: the
binders of its own lambda chain plus the arity of the closure its body returns (§4.6), so a curried
`(lam (x) (I (lam (y) e)))` is a `Clo_2` like `(lam (x y) e)`, not a `Clo_1`.

```
h peels to (n, body, _)   m > 0
Γ ⊢ h(a_1,...,a_n) : Clo_k, m <= k     (LitLambda-Sat, §4.5, must derive Clo)
Γ ⊢ a_{n+1} : Int  ...  Γ ⊢ a_{n+m} : Int
──────────────────────────────────────────  (LitLambda-Over)
Γ ⊢ h(a_1,...,a_{n+m}) : Clo_{k-m}   (Int when m = k)
```

Over-application: `h`'s own saturated call is typed first (exactly the
rule above), and only when it derives `Clo` is the result called directly
on the extra `m` arguments — the *same* rule as `Var-App`, just with the
callee freshly computed rather than read from
`Γ`. The saturated result is `Clo_k`, a flat `Int -> .. -> Int` chain, so each
extra argument peels one arrow and `m ≤ k` is required: the result is `Clo_{k-m}`,
or `Int` at `m = k` (`return_type_of`, `denote_closure`). A saturated call that derives `Int` makes `LitLambda-Over` simply
not apply — `h(a_1,...,a_{n+m})` has no derivation, the term is outside
the fragment (`compile.rs` itself has no such check at all, see 6.1).

### 4.6 `combinator_return_type`: a second, smaller judgment

`LitLambda-Sat`'s `ρ` isn't looked up in `Γ` (there is no `Γ` for a
combinator's own *result*, only for its parameters) — it's *derived*, by
a structurally separate judgment, `combinator_return_type`/
`return_type_of` (`proof/closures.rs`), over `h`'s own peeled body, in `h`'s own
freshly-computed `Γ_h = param_types_for(h)` (or `param_types_at` at a call, §3.1):

```
Γ_h ⊢ n : Int                                            (Lit)
Γ_h(i) = τ  (i < h's own arity)                           (Var, in range)
i out of range for Γ_h                 ⟹  undetermined    (Var, capture/self)
Γ_h ⊢ a : Int, Γ_h ⊢ b : Int           ⟹  Int             (Prim)
Γ_h ⊢ t = Γ_h ⊢ e = τ                  ⟹  τ               (If)
a self-call, any arity                 ⟹  Int             (Self-App)
calling a Var (parameter or capture)   ⟹  Int             (Var-App)
h' a literal lambda, exactly saturated ⟹  return_type_at(h', param_types_at(h', a))
h' a literal lambda, under-applied     ⟹  undetermined    (curry removes these)
h' a literal lambda, over-applied      ⟹  the saturated Clo_m less the extras (Int at zero;
                                          none for an Int result or more extras than arrows)
h' bare, as a value (Abs/Rec)          ⟹  Clo_{value_arity(h')}
```

This mirrors section 4's own rules almost exactly (deliberately — it's
"what would `denote_closure` return here, without building any `Expr`"),
with one simplification: a captured free variable's *own* type is never
needed, because calling *any* closure value — parameter, capture, or
(recursively) another combinator's own saturated result — is `Int` either
way (`Var-App`/the recursive case both collapse to the same answer
regardless of which it is). This is also what makes the recursion
well-founded without memoization: a self-call is `Int` by convention
(never needs `h`'s own answer to compute `h`'s own answer), and calling a
*different* literal lambda `h'` recurses into a distinct, already-built
term — hash-consing means a term can only reference an *already-existing*
sub-hash, so the "which combinator calls which" relation is a strict
partial order matching construction order and can't cycle back to `h`.

`None` (undetermined — the shape isn't recognized) is `call_ref`'s own
historical, always-sound fallback: `R` in `LitLambda-Sat` above defaults
to `Int`. A genuinely `Clo`-returning body this judgment fails to
recognize just misses the widening, the same "sound, not complete"
tradeoff the rest of this fragment already makes everywhere.

## 5. Captures

A captured free variable's type is **not** looked up against the
combinator that captures it — it's looked up against the *capturing*
scope's own `Γ` (`capture_sig(captures, Γ)`, `proof/closures.rs`), since a
captured index is always relative to "the one flat ambient scope
currently being denoted" (its own module docs) — never, transitively, to
that scope's *own* captures (the scan denotes no nested body, section 3.1).
`γ_i = Γ(captures[i])`, and the environment type `Env_γ` (with
constructor `mk_env_γ : T_1 -> .. -> T_n -> Env_γ`, `T_i = Clo` iff `γ_i`)
is postulated once per distinct signature `γ` — not per combinator, not
per arity alone; two combinators with the same *typed* capture shape
share one `Env`.

## 6. What this formalization actually finds

### 6.1 `compile.rs` is untyped; `proof.rs`'s typing is the real trust boundary — for structure

`compile.rs`'s own soundness doesn't rest on any rule in section 4 at
all: it rests entirely on `jit.rs`'s external, sample-based verification
against the interpreter. Nothing above is checked while compiling — an
over-application of a plain `Int`-returning function, for instance, still
compiles (into a `call_indirect` on a garbage table index that traps or,
astronomically unlikely, lands on some unrelated entry), exactly as
`lower_wat.rs`'s "Over-application" docs describe; `LitLambda-Over`'s
precondition is enforced *only* on `proof.rs`'s side, because only
`proof.rs` needs a `τ` to build a well-typed kernel `Expr` with. This
asymmetry — one side type-erased and externally verified, the other
type-directed and internally checked — is why `proof.rs` needed an actual
(if scattered) type system and `compile.rs` never did.

### 6.2 Arity is a kernel-checked property

`Clo_j` and `Clo_k` are distinct kernel types for `j ≠ k`, being different
curried arrow chains (`proof/tests/basics.rs#a_curried_int_arrow_can_stand_in_for_clo_k_with_zero_new_postulates`).
A `Clo_j` supplied where `Clo_k` is expected is therefore a domain mismatch,
like any `Int`/`Clo` confusion. With one arity-blind `Clo`, an `If` choosing
between literal lambdas of different arity would typecheck (both sides the
same type) and be unsound, since a later call commits to one arity.

Every site that names a `Clo_k` takes its `k` from Rust, not from the
kernel: `Γ`, `param_types_for`, `capture_sig`, `return_type_of` and
`combinator_return_type`. The kernel does not infer `k`; it makes a wrong
pick a type error. That is the whole gain.
`proof/tests/closures.rs#a_literal_lambda_picking_between_two_different_arity_closures_is_out_of_scope`
pins the shape: `return_type_of` finds no single arity for an `If` whose
branches differ, so `prove_closure_expr` returns `None`.

### 6.3 Every "still out of scope" case traces to a specific missing rule

- **A variable applied with inconsistent arities**: no rule in section
  3.1 can assign one `Γ(i)` correct at two different arities; this type
  system has no arity polymorphism, and that's still true — the gap this
  bullet describes is specifically a gap in what can be proved
  *universally*, i.e. by one theorem covering every input, not (any
  longer) in what can be *compiled* (see section 3.1's own note) or even
  *kernel-proved at all*: `proof::prove_closure_expr_instance`/`eval_dyn`
  cover a real slice of this shape now, per instance rather than
  universally -- an entirely separate judgment from `Γ ⊢ e : τ`
  (substituting a concretely-known argument's value in and following one
  concrete execution trace, mirroring `classify_step`'s own discipline
  for tail recursion, extended to closures), specifically because there
  is no honest way to widen `Γ` itself to cover it. `jit.rs`'s own
  `kernel_verify` tries it, at arity 0 only, once the universal strategies
  (`prove_closure_expr`, `prove_tail_recursive_universal`) decline. A recursive (`Rec`-wrapped) use of this capability is covered
  too now, for *tail*-recursive shapes (`eval_dyn_tail_recursive`,
  reusing `classify_step` to follow the loop's own concrete self-calls) —
  still per instance, never universal, for the same reason as above (the
  loop-carried parameter still has no honest static type across
  iterations). A closure argument arriving via a further call -- not a
  bare literal value, but the result of a *separate* saturated call whose
  own return type is `Clo` -- is covered too: `eval_dyn_direct_call`
  inlines that call as well now, needing no new mechanism beyond widening
  when its existing inlining already fires. A *non*-tail recursive use
  of this capability -- including a branching one, e.g. naive Fibonacci's
  `f(n-1) + f(n-2)` -- is covered too now: `eval_dyn` recognizes a
  self-call embedded inside a larger leaf (via a new `self_ctx`
  parameter naming the enclosing `Rec`'s own body/arity) and recurses
  back into `eval_dyn_tail_recursive` for it, mutually; each embedded
  self-call is handled independently, so branching falls out for free.
  This is the first place in `proof.rs` where following one concrete
  trace genuinely recurses through the native Rust stack rather than a
  flat loop, so it is bounded by its own, separately-tuned
  `DynBudget::recursion_depth` (see `eval_dyn_direct_call`'s and
  `eval_dyn_tail_recursive`'s own docs in `proof.rs`, and `docs/related-work/`
  §9 for how that bound was found empirically).
- **A capture of a capture**: not a missing rule at all (section 3.1,
  section 5) — the shape can't arise given how `Γ` is scoped and how
  `peel` folds consecutive `Abs`.

**No longer on this list**: a genuinely higher-order top-level result. As
originally written, this section noted `prove_closure_expr`'s own entry
point hardcoded the top-level judgment as `Γ ⊢ body : Int` (`.int()?` at
its own call site), with no rule permitting `Γ ⊢ body : Clo`. That
restriction is gone — `prove_closure_expr` now accepts either
`Denoted::Int` or `Denoted::Clo` for `body` itself, picking `Int`'s
postulate or the specific `Clo_k` (re-derived via `return_type_of`
applied to `body` at the top level) as the resulting `EquivalenceProof`'s
own `result_ty` accordingly. This was a comparatively easy widening once
section 7's arity-indexing landed: with `Clo` arity-blind, a top-level
`Clo` result could still have kernel-typechecked, but with the *wrong*
arity silently accepted; with `Clo_k`, the same `result_ty` construction
already used throughout section 4 just needed to run once more, at the
one place that used to skip it. See `proof.rs`'s
`a_whole_functions_result_being_a_closure_now_gets_a_closure_proof` and
`a_bare_closure_typed_parameter_read_gets_a_closure_proof`.

### 6.4 A curried term is typable whenever its base is

The HM gate (`jit.rs#compile_verify_and_apply`) checks the base `h`, not the term the module was compiled from, which
is its curry (`jit/specialise.rs#curry`). The two agree because each rewrite replaces a typed subterm by one of the
same type:

- an inserted `I = (lam (z) z)` wraps one lambda and takes that lambda's type (`infer` memoises only ground types, so the one
  shared `I` can take several);
- an expansion of a `Rec` under-application `R e1 .. ek` (D1 of the s3 spec) eta-expands one occurrence of R, applied
  or bare: `((lam (x1 .. xk) (I (lam (y1 ..) (R↑ x1 .. xk y1 .. ym)))) e1 .. ek)`. It replaces R and never copies it, so R is typed
  once, at the type it had; the new lambdas are R's own arrows, and the `ei` keep their types.

`jit/specialise/tests.rs#curry_output_is_typed_whenever_its_base_is` runs `well_typed` on a `Rec` partial application,
a bare `Rec` under a base `I` (entry arity 1), and a bare `Rec` as a lambda's body, each on the base and on its curry.

## 7. Arity-indexed `Clo`

`Clo_k` is not postulated: `ClosurePostulates::clo_ty` builds the curried
`Int -> .. -> Int` (`k` copies) from `Int`, so calling a `Clo_k` value is
ordinary Pi-application and no axiom mediates it. What stays postulated,
because the kernel cannot derive it:

- `ite_clo_ref(k) : Int -> Clo_k -> Clo_k -> Clo_k`, once per arity. Its
  condition is `Int`, which has no recursor here, so it cannot come from
  `bool_rec`.
- `Env_sig : Sort(0)` per capture signature (`env_ty`) with constructor
  `mk_env_ref(sig)`, where `sig` records per slot `Int` or `Clo_k`
  (`capture_sig`), so a captured closure's arity is part of the signature.
- per combinator, `combinator_value` and `call_ref`, and for a capturing
  one `mk_clo_ref : Env_sig -> Clo_k`; the combinator's body is never
  unfolded.

Arity-indexing does not give arity polymorphism: a variable called at two
arities still has no `Γ(i)` (section 6.3). Pi-type inequality also cannot
tell `(lam (x y) e)` (`Clo_2`) from a closure that takes one argument and
returns a `Clo_1`, since both are `Int -> Int -> Int`, while compiled code
calls them differently. The provers decline such a mismatch because they
choose `Clo_k` from how many arguments each call site passes
(`docs/related-work/` §40, §46). The earlier design, an opaque `Clo` with
an `apply_ref(k)` axiom, is deleted: `git show 62cdcc4:docs/types.md`.
