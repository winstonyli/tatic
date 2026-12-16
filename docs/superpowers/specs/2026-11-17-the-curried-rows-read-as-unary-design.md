---
status: "superseded-by: 2026-12-12-binder-grouping-in-the-reading-design.md"
---

# The curried rows read as unary

Superseded 2026-12-16 in its curry half: the identity `I`, the unary reading of a curried module and the `BetaV` half
of the trace are deleted (S3 of the superseding spec). D1, the expansion of a `Rec` under-application, is what is left
of it: `jit/specialise.rs#expand_recs`.

## Intent

Goal 1 (`ROADMAP.md`, "Goals") is a JIT on proved equivalence. After s1, 35 of 40 census rows are `Accepted`, 5 are
`NotCovered` and none are `Rejected` (`proof/tests/baseline.rs#VERDICTS`).

Two of the five, `inconsistent_arity_runtime_chosen_instance` and `inconsistent_arity_capturing_instance` (the curried
rows), are blocked by curried dispatch:

- A module whose closures are called at more than one arity compiles with `Dispatch::Curried`.
- Its stage chains are text, with no record and no source reading.
- `proof/gate.rs#build` sets `fast` only for a module that is not curried and whose closure calls have one width.

See `docs/tier-cycle/`, "What blocks the last NotCovered rows", blockers C and M.

This spec makes such a module unary in the source instead, so the gate's existing nested reading proves it, and it
deletes curried dispatch. Both rows move to `Accepted`, so `VERDICTS` reads 37 / 3 / 0 (decision q1, 2026-11-17). It
also makes the claim in `jit.rs` true: the step from `h` to the term actually proved is certificate-checked
(decision r1).

Non-goals:

- A `rec` used as a closure value at more than one arity. Such a module stays non-unary, declines, and runs in the
  interpreter (D3).
- A non-unary module whose closure calls differ in width only across functions. It compiles `Fast` today and is
  unchanged (parked, Docs).
- The PAP rows. They are s3.

## What is already there (surveyed 2026-11-17, at `8cc6ed6`)

- **The spike** (`docs/tier-cycle/`, "The curried rows read as unary: a spike"). It rewrites every multi-binder
  lambda below the entry's own binders, `\a1 .. ak. e`, as `\a1. I (\a2. I (.. (\ak. e)))` with `I = \z. z`.
  - `jit/shape.rs#peel` stops at the application, so the module is `ir::Module::unary`.
  - `compile.rs#nest_calls` nests `f 1 2` as `(f 1) 2`.
  - The gate's nested reading proves both rows. The work counts are in that section.
  - Its `curry_retry` kept the rewritten term without checking it against `h`. r1 closes that gap.
- **The certificate.** `verify/spec_check.rs#check(store, h, trace, claimed)` replays `Step::BetaV { redex }`
  contractions forward from `h`, and accepts only when the replay ends at `claimed`.
  - βv is an equivalence, so a trace from the rewritten term back to its base proves the rewrite.
  - Each step contracts every occurrence of the redex's hash at once (`replace_all`).
  - Its caps are `MAX_STEPS` and `MAX_NODES` (distinct nodes), and it requires a closed source.
- **The pipeline.** `jit/compile.rs#compile_candidate` checks a non-empty specialisation trace and compiles
  `sp.term`, falling back to `try_compile(store, h)`.
  - A rejected trace counts `BuilderBug::BadTrace`, which panics in debug and test builds.
  - `Compiled.specialised = Some((store, term))` tells `jit.rs#try_install` to prove that term instead of `h`.
- **Dispatch.** `compile.rs#build` keeps `Fast` when `module.unary()` holds. It sets `Curried` when some function
  calls a parameter at two arities: `shape.rs#ArityUse::Inconsistent`, recorded in the registry's
  `needs_generic_dispatch`.
- **Rec values and the corpus** (same doc, "A rec value, and how many modules stay curried"):
  - why a multi-arity `rec` value is left out: its reverse trace needs an eta step;
  - which suite terms end curried today. One of them, the bench pair `(rec f n g x = ..) 150 (\y z. y+z) 0`, installs
    today through `kernel_verify`.

## Design

### D1. The rewrite emits its own reverse trace

Placement: `jit/specialise.rs`, beside `specialise`. It is the same kind of untrusted, certificate-carrying rewrite,
and `verify/` stays independent of it.

`specialise::curry(from: &TermStore, base: Hash) -> Option<Specialised>` builds `h''` and a trace from `h''` to
`base`. It reuses `Specialised { store, term, trace }` with the direction reversed: `check(&c.store, c.term, &c.trace,
base)`.

The rewrite set is the spike's:

- every `Abs` chain of k ≥ 2 binders below the entry's own binders becomes `\a1. I (\a2. I (.. \ak. e))`;
- the entry's chain and every `Rec` chain stay flat, though a `Rec`'s body is rewritten;
- `I` is one shared node, `\z. z`;
- as in the spike, the memo is keyed by (hash, is-entry), and the entry's and each `Rec`'s chain are peeled by a loop,
  not memoised, so a plain lambda equal to a `Rec` body is still rewritten;
- a smaller set, only the chains that block `unary()`, is parked (Docs).

No de Bruijn shift is needed: each inner lambda is `I`'s argument, not under its binder.

The trace has one `BetaV` step per distinct inserted redex `App(I, Abs ..)`.

- Steps are ordered parents before children over the DAG (reverse post-order from the root), because contracting a
  node changes only its ancestors' hashes.
- Duplicates are dropped, because `replace_all` contracts every occurrence at once.

`curry` first counts `base`'s distinct nodes and checks closedness, iteratively. Then it builds `h''`. It returns
`None`, a decline rather than a bug, when:

- it inserted nothing;
- `base` is open;
- `h''` or its trace would exceed `check`'s caps;
- `base` already holds an application of `I` (any `App(I, _)` node).

The last rule makes every `App(I, _)` in `h''` an inserted one. Without it, a source's own `I x` can become, once `x`
is rewritten, a node equal to an inserted redex. `replace_all` then contracts both, and the replay does not end at
`base`. Review found such a case: `(\z. z) (\a b. a + b)` beside a chain `\p a b. a + b`.

With these filtered, a trace that `check` rejects is a builder bug.

Searched:

- Dropping the trace and searching for one with a replay. Rejected: a search can miss, and it costs more than emitting.
- A separate result type. Dropped: `Specialised` is reused.
- The minimal rewrite set. Not taken, for two reasons:
  - the rewrite runs only on modules that would otherwise decline, so a saturated head's extra closure call is paid
    only where compiled code is new;
  - a second classification of chains would duplicate `shape.rs#classify`.

### D2. One pipeline step, checked before it is kept

Placement: `jit/compile.rs#compile_candidate`.

For each base in turn (`sp.term` when the specialisation trace checked, then `h`):

1. If `try_compile(base)` is `Some`, keep it.
2. Otherwise, if `curry(store_of(base), base)` is `Some(c)`, run `spec_check::check(&c.store, c.term, &c.trace,
   base)`.
   - On `Err`, count `BuilderBug::BadTrace`.
   - On `Ok`, try `try_compile(&c.store, c.term)` and keep the result as `specialised: Some((c.store, c.term))`.

The trigger is any decline of `base`, so `compile_candidate` carries no reason flag.

- A module that compiles today never reaches the rewrite. Its code and cost are unchanged.
- A term declined today for another reason (size, an unsupported shape) is rewritten and tried once more. That is a
  second compile attempt per term; the cache remembers the outcome. If the second attempt compiles, install counts
  change. The full suite and the fuzzers check that (Checks 3).
- The order must be specialise, then curry. `specialise.rs#reducible` would contract every inserted `I` redex,
  undoing the rewrite.

The install claim becomes: the installed module decompiles to `t`, and `t ≡ h` by at most two checked βv traces. They
are `h → sp.term` and `t → sp.term`, or `t → h` alone when no specialisation applied.

- The claim is stated once, on `compile_specialised`.
- It is cited from:
  - the `jit.rs` module header;
  - the comment at the proof step in `jit.rs#try_install`;
  - the `Stats.specialised` doc;
  - the `Compiled.specialised` doc.
- `BadTrace`'s doc widens to "a specialiser or curry bug".

Typing: `try_install` keeps checking `well_typed` on `h`. `h''` is typable whenever `base` is:

- each `I` takes the type of the lambda it wraps;
- `verify/typing.rs#infer` memoises only ground types, so the shared `I` can take two types.

The comment states that argument, and Checks 1 tests it.

Searched:

- One combined forward trace. Impossible: `Step` is forward βv only, and the curry is an expansion.
- A retry flag carried out of `try_compile`. Removed: any decline triggers the retry.
- A `Stats.curried` counter. Removed: `specialised` counts every install proved on a rewritten term.
- The trigger "the module is not unary". Rejected: it would also rewrite non-unary modules that install today, and
  their saturated calls would become nested, unmeasured.

### D3. Curried dispatch is deleted

The decline lives in `compile.rs#build`, where `Curried` was set. When `!module.unary()` and some function calls a
parameter at two arities, `build` returns `None`.

- On `base`, the decline sends the term to `curry`.
- On `h''`, it declines whatever the rewrite leaves non-unary: a multi-binder `Rec` value, or a `Pap` of a `Rec`, in
  a module that has a mixed-arity call.
  - Today these compile `Curried`.
  - No suite term is one of these (doc 41's corpus count).
- The decline cannot be `ir::check`'s one-arity rule. `try_compile` counts an `ir::check` failure as
  `BuilderBug::IllFormed`, which panics in debug builds.
- The registry flag stays, renamed from `needs_generic_dispatch` to `mixed_arity`.

Deleted or rewritten:

- **Production code:**
  - `ir::Dispatch` and `Module.dispatch`. The one-arity rule in `ir.rs#check_node` loses its `Fast` condition.
  - The arity-0 rule's stage-chain justification. The rule itself stays.
  - `CompiledFragment.curried`, and `!frag.curried` in `proof/gate.rs#build`. The gate's `arities.len() <= 1` guard
    stays.
  - In `lower_wat.rs`:
    - the stage0 / `stage_wat` loop and `Lowering.stage0`;
    - `stage_needs_alloc`;
    - the `$s{idx}_{i}` table entries, and the table offset in `table_value`;
    - `dynamic_apply`, and the `Curried` arm of `CallUnknown`;
    - the `env_len(m, idx)` helper. `Func.env_len` stays.
  - `lower_wat/templates.rs#emit_curried_stages` (the only user of `$envtmp`), its two tests, and their `unpack`
    helper.
  - These stay: the allocator, `push_closure_env`, `pap_env`, `closure_width`, `comb_arity`, `direct_only`,
    `emit_pap_wrapper` and `ArityUse::Inconsistent`.
  - Comments on curried dispatch are rewritten:
    - in `compile.rs`: the module doc, `CompiledFragment`, the registry, and translation validation;
    - in `lower_wat.rs`: the header and "Generic closure dispatch";
    - in `jit.rs`;
    - in `proof/per_instance.rs`, `proof/tests/closures.rs`, `verify/typing.rs`, `tests/compile_fuzz.rs` and
      `jit/compile/tests.rs` (the `$envtmp` history comment and the `needs_generic_dispatch` doc);
    - in `support/samples.rs` and `benches/execution.rs` (`two_argument_closure_loop`).
- **Tests:**
  - Every read, literal or assignment of the fields `dispatch` and `curried`, and every `Dispatch::` path, goes.
    Examples: `proof/tests/toy_table.rs`'s `curried: false`, and the `(m.dispatch, widest_unknown_call(&m))` asserts
    in `jit/compile/tests.rs`, which keep the width half.
  - In `jit/compile/tests.rs`:
    - the "now compiles via curried dispatch" test and the "no stage chain" test are deleted;
    - of the four "via the curried fallback" agreement tests:
      - the under-applying one is unary and stays as it is;
      - the capturing and runtime-chosen ones go through `compile_specialised`;
      - the saturating one keeps only its agreement with `eval`, through `compile_specialised`. Its specialisation
        removes the closure, and its `call_indirect (type $ty2)` assertion goes.
  - `ir.rs#fast_dispatch_needs_one_arity_per_callee` keeps its rejection half.
  - `proof/tests/gate.rs#forced_fast` becomes a plain build and lower. Its terms call each parameter at one width, so
    `build` still answers.
  - `jit/tests.rs#the_curried_dispatch_bench_pair_is_curried_and_fast` becomes the pin of Checks 4.
  - `tests/compile_fuzz.rs#inconsistently_called_parameters_still_agree_with_the_interpreter` keeps its pin. Its
    modules have no closure value, so they are vacuously unary, `build` does not decline them, and they still reach
    the typing gate. Only its comment changes.
  - `testing/ir_fuzz.rs` runs in one mode:
    - the `dispatch` parameter, the second loop and the random choice go;
    - the tests drop "under both dispatch modes" from their names.
- **Benches:** the group `curried_dispatch_loop` in `benches/execution.rs` is deleted, along with its flat baseline
  `samples::two_argument_closure_loop`, which exists only for that comparison and its test. The sample
  `curried_dispatch_loop` is renamed for what it is, a multi-arity pair, and kept as the Checks 4 pin.

**Commit order.**

1. `curry` and its D2 wiring. This changes only terms that decline today for a reason other than mixed arity. The full
   suite and the fuzzers run on it.
2. The `build` decline, the deletions and every pin, in one commit. The bench pair is measured on its working tree
   before it is committed (Checks 4).

Searched:

- `Dispatch` kept with one variant. Removed.
- Arities recomputed in `build` to drop the flag. Rejected: `build_function` already has them.

## Checks

The quickest check that can fail each claim:

1. **`curry` unit tests**, in `specialise.rs`'s tests. Terms: the two curried rows, the bench pair (an `App`-headed
   entry), a hand-made term with a shared multi-binder lambda, and two that share a chain with another: a plain
   lambda equal to a link of another chain, and a `Rec` body equal to a plain lambda (an entry link cannot recur: it
   would be a subterm of itself) (the entry's arity and the `Rec`'s `peel`
   are unchanged).
   - `check(&c.store, c.term, &c.trace, base)` is `Ok`.
   - `compile::build(&c.store, c.term)` is unary.
   - `typing::well_typed` gives the same answer on `c.term` as on `base`.
   - Over every `samples::corpus()` term and every census term, `curry` gives `None`, or a trace `check` accepts,
     whether or not the term compiles. This exercises the construction beyond the terms that reach it in the
     pipeline.
   - A term with no non-entry multi-binder chain gives `None`.
   - The collision term, `(\z. z) (\a b. a + b)` beside `\p a b. a + b`, gives `None`.
2. **The pins flip** (second commit).
   - These two `jit::tests` become install tests (compiled 1, specialised 1, agree with `eval`) and are renamed:
     - `a_captured_value_through_an_inconsistently_called_parameter_is_declined_for_want_of_a_universal_proof`
     - `a_runtime_chosen_literals_own_instance_is_declined_for_want_of_a_universal_proof`
   - In `proof/tests/baseline.rs`, the two rows' `BaseRow`s flip (installs, compiled 1, specialised 1, and `tree`
     measured on the rewritten term), and so do their `VERDICTS` (`Accepted`, 37 / 3 / 0).
   - `crates/tatic/tests/golden/gate_work_census.txt` gains their rows.
   - `proof/tests/gate.rs#a_curried_closure_call_is_not_covered` is deleted.
3. **Every rewrite checks.**
   - `BadTrace`, `IllFormed` and `Untranslated` panic in debug, and `tests/compile_fuzz.rs` asserts that all three
     stay 0. So the full
     suite and the fuzzers are the check, on both commits.
   - The census headroom assertion covers the two new `Accepted` rows.
4. **The terms that leave curried dispatch are pinned at their measured outcome.**
   - One of p1's six terms (a 2- and 3-arity `rec` value picked by an `if`) is pinned as compiled 0, interpreted, and
     agreeing with `eval`.
   - The bench pair is pinned on whether it installs, `specialised`, and its prover (gate or `kernel_verify`).
     - If it no longer installs, that regression is reported before the second commit lands, and recorded in
       `PARKED.md`.
5. **Deletion is complete.**
   - `grep -w` finds no `Dispatch`, `dynamic_apply`, `emit_curried_stages`, `needs_generic_dispatch` or `$envtmp`
     under `crates/`, and no `curried` field (`\.curried\b`, `curried:`).
   - `proof/closures.rs#curried_int_ty` is unrelated and stays.
   - The `scripts/check/` guards pass. A file on `size_allowlist.txt` that shrinks has its max lowered. If the
     `curry` tests take `specialise.rs`'s inline test block to 300 lines, they move to `jit/specialise/tests.rs`.

## Docs

- `docs/TOUR.md`:
  - drop "curried stages" (the `lower_wat/templates.rs` line and the data flow);
  - drop the `CompiledFragment::curried` clause and "curried dispatch still prints `Raw` lines";
  - drop the glossary's "Dispatch";
  - add the curry rewrite to the specialise stage.
- `PARKED.md`:
  - The "Closures of more than one arity" entry and g1 are reworded: curried dispatch is gone.
  - New entry: a multi-arity `rec` closure value. Trigger: an eta step in `spec_check`.
  - New entry: cross-function mixed widths under `Fast`.
    - Witness: `proof/tests/gate.rs#a_closure_call_at_another_arity_is_not_covered`. It is well typed, its flat call
      traps where `eval` answers, and the gate leaves it `NotCovered`.
    - The rewrite would make it unary.
    - Trigger: a decision to rewrite every non-unary module, or a timing of nested calls on modules that install today.
  - New entry: the minimal rewrite set. Trigger: a timing that shows a rewritten module's saturated calls matter.
- The old counts and every mention of curried dispatch are fixed after a grep of `ROADMAP.md`, doc 36, `README.md`,
  `docs/proven.md` and `docs/types.md`.
- A short finding section in `docs/tier-cycle/15-the-jit-and-the-target-machine/` records, with run ids:
  - the landed work counts;
  - the bench pair's outcome;
  - the corpus count after the change.
