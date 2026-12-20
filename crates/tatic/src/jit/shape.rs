//! Term-shape analysis shared by the IR builder (`compile.rs`), the IR
//! (`ir.rs`) and the gate (`gate*`): peeling a term into
//! `(arity, body, is_rec)`, `classify` (one level of a body's shape),
//! self-call matching and `free_indices` (what a lambda captures, memoized: the gate's reading owns it, `Positions::caps`). None of it
//! emits IR or WAT, so the gate depends on this file, not on the code
//! generator.

use std::collections::BTreeSet;
use std::rc::Rc;

use hashbrown::HashMap;
use tatic_wasm::machine::Class;

use crate::lang::term::{Hash, PrimOp, Term, TermStore};

#[cfg(test)]
thread_local! {
    // The binders `peel_abs` has looked at on this thread (a test counts what a reading costs in them).
    pub(crate) static PEEL_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Peel a term into `(arity, body, is_recursive)`:
/// - `Rec(Abs(Abs(...body)))` -> `(k, body, true)`, self bound at `Var(k)`,
///   `k > 0` (a 0-ary self-recursive definition would have no base case
///   reachable via any argument -- out of scope, not just unlikely).
/// - `Abs(Abs(...body))` (no `Rec`) -> `(k, body, false)`, `k` possibly
///   `0` (a closed expression with no top-level `Abs` at all, e.g. a
///   fully-saturated application of a couple of combinators -- evaluated
///   once, not called with arguments).
pub(crate) fn peel(store: &TermStore, h: Hash) -> Option<(usize, Hash, bool)> {
    match store.resolve(h) {
        Term::Rec(inner) => {
            let (k, body) = peel_abs(store, *inner);
            (k > 0).then_some((k, body, true))
        }
        _ => {
            let (k, body) = peel_abs(store, h);
            Some((k, body, false))
        }
    }
}

/// `peel` for a term whose binder count the caller already has: `(count, body, is_recursive)` below `h`'s first `count`
/// binders (a lambda's chain may be longer: its body is then a lambda). A `Rec` takes its whole chain, so `count` must
/// be it. `None` where the chain is shorter than `count`.
pub(crate) fn peel_at(store: &TermStore, h: Hash, count: usize) -> Option<(usize, Hash, bool)> {
    if matches!(store.resolve(h), Term::Rec(_)) {
        let (k, body, is_rec) = peel(store, h)?;
        return (count == k).then_some((k, body, is_rec));
    }
    // a lambda takes its first `count` binders, however long its chain is: `peel` would count the whole of it at every
    // level of a lambda that returns a lambda, `d^2 / 2` steps for d levels
    let mut b = h;
    for _ in 0..count {
        let Term::Abs(inner) = store.resolve(b) else { return None };
        b = *inner;
    }
    Some((count, b, false))
}

/// `h`'s leading `Abs` binders counted, and the term below them (a `Rec` does not count).
pub(crate) fn peel_abs(store: &TermStore, mut h: Hash) -> (usize, Hash) {
    let mut k = 0usize;
    loop {
        #[cfg(test)]
        PEEL_STEPS.set(PEEL_STEPS.get() + 1);
        match store.resolve(h) {
            Term::Abs(body) => {
                k += 1;
                h = *body;
            }
            _ => return (k, h),
        }
    }
}

pub(crate) fn local_index(var: u32, arity: usize) -> Option<u32> {
    // `then_some` takes its argument by value, not lazily -- `a - 1 - var`
    // would underflow-panic for an out-of-range `var` before `then_some`
    // ever got to check the condition, so this needs an actual branch.
    let a = arity as u32;
    if var < a { Some(a - 1 - var) } else { None }
}

/// If `h` is a fully-saturated self-application (`self a1 a2 .. a_arity`),
/// return the argument hashes in application order.
pub(crate) fn match_self_call(
    store: &TermStore,
    h: Hash,
    arity: usize,
    self_idx: Option<u32>,
) -> Option<Vec<Hash>> {
    let self_idx = self_idx?;
    let mut args_rev = Vec::with_capacity(arity);
    let mut cur = h;
    for _ in 0..arity {
        match store.resolve(cur) {
            Term::App(f, a) => {
                args_rev.push(*a);
                cur = *f;
            }
            _ => return None,
        }
    }
    match store.resolve(cur) {
        Term::Var(i) if *i == self_idx => {
            args_rev.reverse();
            Some(args_rev)
        }
        _ => None,
    }
}

/// Unwinds a chain of `App` nodes into `(root, args)` -- `root` is the
/// first non-`App` node reached, `args` its arguments in application
/// order. `root == h` with `args` empty if `h` isn't an `App` at all.
pub(crate) fn unwind_app_spine(store: &TermStore, mut h: Hash) -> (Hash, Vec<Hash>) {
    let mut args = Vec::new();
    while let Term::App(f, a) = store.resolve(h) {
        args.push(*a);
        h = *f;
    }
    args.reverse();
    (h, args)
}

/// What shape one node of a function body is -- the case analysis
/// `build_node` and every walker in the gate that models it share, so
/// that the compiler and the gate cannot disagree about which case a
/// term falls into (`docs/related-work/` 33). Each consumer still decides
/// for itself which shapes it supports and what they mean; only the
/// classification is common.
///
/// The one precedence rule: a saturated self-call is recognized before
/// any other application. Every other variant is a distinct `Term`
/// constructor.
pub(crate) enum Shape {
    If(Hash, Hash, Hash),
    /// `self a1 .. a_arity`, per [`match_self_call`]; arguments in
    /// application order.
    SelfCall(Vec<Hash>),
    /// An application headed by a variable (the `Var` node itself) -- a
    /// parameter or a captured free variable, whichever it resolves to.
    VarCall { var: u32, args: Vec<Hash> },
    /// An application headed by a literal lambda or `Rec` combinator, which
    /// takes `arity > 0` of the arguments: a lambda as many parameters as it
    /// has arguments, up to its chain (what is left of the chain is the
    /// lambda its body returns), a `Rec` its whole chain. `args.len()` is
    /// `arity` or more: the rest are applied to the call's result.
    CombinatorCall { root: Hash, arity: usize, args: Vec<Hash> },
    /// An application headed by anything else (a literal, a primitive, an
    /// `If`, a combinator that doesn't peel to a function, a `Rec` given
    /// fewer arguments than its chain): outside every
    /// fragment. The specialiser distributes an `If`-headed call's arguments
    /// into its arms (`verify/spec_check.rs`, `Kind::Dist`), so such a call
    /// reaches a reader only when no checked specialisation removed it (a
    /// limit cut the trace, or the specialiser left the source alone: over
    /// `MAX_NODES` or open). It says which of the three it is.
    OtherCall(Why),
    Var(u32),
    Lit(i64),
    Prim(PrimOp, Hash, Hash),
    /// A literal lambda or `Rec` combinator used as a value. Consumers
    /// peel it themselves: they differ on whether they accept a `Rec`.
    Combinator,
}

/// Why a reader does not take a term: the one vocabulary of the gate's reading (`gate/reach.rs`), of its source reading
/// (`gate.rs#source_fn`, which alone gives `Row`) and of the IR builder (`compile.rs`), which runs the reading first and
/// adds the two shapes only it refuses. It lives here because this is the one module the readings share with the builder. A cause names the first refusal the reader met in its own walk
/// order, not every one the term holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// A `Rec` with no parameter (`peel`).
    NoChain,
    /// An application headed by no variable, lambda or `Rec`: a literal, a primitive or an `If`.
    Head,
    /// A `Rec` given fewer arguments than its chain.
    ShortRec,
    /// A `Rec`'s own name used as a value: anywhere but the head of a call with its whole chain, at its own level.
    OwnName,
    /// A variable bound outside the entry.
    Open,
    /// A comparison used as a value, where only an `If`'s condition may hold one.
    CmpValue,
    /// An `If` whose condition is no comparison.
    Cond,
    /// A closure call that may reach a closure of another width (`reach.rs#sites_agree`).
    Width,
    /// A value that may be a number or a closure (`reach.rs#kinds_agree`).
    Kind,
    /// Past the reading's step budget (`reach.rs#WALK_STEPS`).
    Steps,
    /// A position, count or slot the reader's own tables do not hold. No term is known to give it: the reader declines
    /// where it would otherwise index out of range.
    Misfit,
    /// An operator, or a row the reading of a closure needs, that the target's table lacks or holds in another class. The
    /// gate's source reading alone gives it: the term is fine, the table is not the one it was compiled for.
    Row,
}

/// `Why::Misfit` unless `ok`: the reading's numbering holds what its reader met.
pub(crate) fn fits(ok: bool) -> Result<(), Why> {
    ok.then_some(()).ok_or(Why::Misfit)
}

impl std::fmt::Display for Why {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Why::NoChain => "a `Rec` with no parameter",
            Why::Head => "a call whose head is no variable, lambda or `Rec`",
            Why::ShortRec => "a `Rec` given fewer arguments than its chain",
            Why::OwnName => "a `Rec`'s own name used as a value",
            Why::Open => "a variable bound outside the entry",
            Why::CmpValue => "a comparison used as a value",
            Why::Cond => "an `If` whose condition is no comparison",
            Why::Width => "a closure call that may reach a closure of another width",
            Why::Kind => "a value that may be a number or a closure",
            Why::Steps => "past the reading's step budget",
            Why::Misfit => "a position the reader's tables do not hold",
            Why::Row => "a row the target's table lacks or holds in another class",
        })
    }
}

/// Classifies `h` within a function of `arity` parameters whose own
/// self-reference, if it is recursive, is `Var(self_idx)`. See [`Shape`].
pub(crate) fn classify(store: &TermStore, h: Hash, arity: usize, self_idx: Option<u32>) -> Shape {
    if let Some(args) = match_self_call(store, h, arity, self_idx) {
        return Shape::SelfCall(args);
    }
    match store.resolve(h) {
        Term::If(c, t, e) => Shape::If(*c, *t, *e),
        Term::App(..) => {
            let (root, args) = unwind_app_spine(store, h);
            match store.resolve(root) {
                Term::Var(i) => Shape::VarCall { var: *i, args },
                Term::Abs(_) | Term::Rec(_) => match peel(store, root) {
                    Some((chain, _, false)) if chain > 0 => Shape::CombinatorCall { root, arity: chain.min(args.len()), args },
                    Some((chain, _, true)) if chain > 0 && args.len() >= chain => Shape::CombinatorCall { root, arity: chain, args },
                    Some(_) => Shape::OtherCall(Why::ShortRec),
                    None => Shape::OtherCall(Why::NoChain),
                },
                _ => Shape::OtherCall(Why::Head),
            }
        }
        Term::Var(i) => Shape::Var(*i),
        Term::Lit(n) => Shape::Lit(*n),
        Term::Prim(op, a, b) => Shape::Prim(*op, *a, *b),
        Term::Abs(_) | Term::Rec(_) => Shape::Combinator,
    }
}

/// Whether `op` is one `build_node`'s `If` arm accepts as a condition --
/// and so one that only ever evaluates to `0` or `1`, which the
/// gate's reading of `If` relies on for soundness. Defined by the table itself, as a
/// source op whose row (`PrimOp::name`) is bit-valued, so the two cannot drift.
pub(crate) fn is_comparison(op: PrimOp) -> bool {
    op.row().class == Class::Bit
}

/// Test oracle (the reading's captures, `reach::Positions::caps`, are asserted equal to it, and no other code calls it):
/// finds what a lambda literal (peeled to `own_arity`/`body`/`is_rec`,
/// same shape `peel` returns) captures from its enclosing scope: every
/// `Var` in `body` that isn't bound within `body` itself, expressed as
/// how far *beyond* `own_arity` it reaches (`0` = the nearest enclosing
/// binding, `1` = the next one out, ...), deduped and sorted ascending --
/// this becomes the closure's environment slot layout (slot `j` holds
/// whatever denoted relative depth `result[j]` at the point the closure
/// was created). Follows into a lambda nested inside `body` and used
/// there as a plain value too (not just `body`'s own top level), since a
/// closure nested inside another one still captures from the very same
/// enclosing scope this one does.
///
/// A self-recursive value's own self-reference (`Var(own_arity)`, exactly
/// where `Rec`'s binder sits, whenever `is_rec`) is deliberately excluded
/// here, at every depth it's found, not just `body`'s own top level --
/// it's resolved separately by `match_self_call`/an ordinary recursive
/// `call`, and (like before this function existed at all) still can't be
/// read as a plain value; without this exclusion *every* self-recursive
/// function would show up as having an uncapturable "capture" the moment
/// it made its own recursive call.
#[cfg(test)]
pub(crate) fn free_vars(store: &TermStore, body: Hash, own_arity: usize, is_rec: bool) -> Vec<u32> {
    let mut found = std::collections::BTreeSet::new();
    collect_free_vars(store, body, own_arity as u32, is_rec, 0, &mut found);
    found.into_iter().collect()
}

#[cfg(test)]
fn collect_free_vars(
    store: &TermStore,
    h: Hash,
    own_arity: u32,
    is_rec: bool,
    depth: u32,
    found: &mut std::collections::BTreeSet<u32>,
) {
    match store.resolve(h) {
        Term::Var(i) => {
            let i = *i;
            if i < depth {
                return; // bound by a binder nested inside `body` itself
            }
            let rel = i - depth;
            if rel < own_arity {
                return; // bound by this lambda's own parameters
            }
            if is_rec && rel == own_arity {
                return; // the self-reference `Rec` binds, not a capture
            }
            let capture_base = if is_rec { own_arity + 1 } else { own_arity };
            found.insert(rel - capture_base);
        }
        u => {
            for (c, n) in u.subterms() {
                collect_free_vars(store, c, own_arity, is_rec, depth + n, found);
            }
        }
    }
}

/// The indices free in `h` (de Bruijn, those not bound inside it), ascending, memoized by hash in `memo`: a node is merged
/// once however many lambdas contain it, where `free_vars` walks it once per lambda (a chain of d nested lambdas is
/// `1.5 d^2` node visits, and a shared node is walked once per path to it). The caller's walk has paid for the node, so a
/// merge is charged to `steps` only for the elements its children's sets hold beyond one each (a lambda that captures
/// nothing, or one variable, costs nothing more); `None` past `limit`. It recurses on the native stack, as `free_vars`
/// does, so a caller of a deep term runs on a thread with `tatic_kernel::CHECK_STACK`.
pub(crate) fn free_indices(
    store: &TermStore,
    memo: &mut HashMap<Hash, Rc<[u32]>>,
    steps: &mut usize,
    limit: usize,
    h: Hash,
) -> Option<Rc<[u32]>> {
    if let Some(set) = memo.get(&h) {
        return Some(set.clone());
    }
    let set: Rc<[u32]> = match store.resolve(h) {
        Term::Var(i) => Rc::from([*i]),
        t => {
            let mut set = BTreeSet::new();
            for (c, n) in t.subterms() {
                let sub = free_indices(store, memo, steps, limit, c)?;
                *steps += sub.len().saturating_sub(1);
                set.extend(sub.iter().filter(|&&i| i >= n).map(|&i| i - n));
            }
            set.into_iter().collect()
        }
    };
    (*steps <= limit).then_some(())?;
    memo.insert(h, set.clone());
    Some(set)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `peel_at` from `peel`'s whole count of the chain (the oracle of `peel_at_takes_the_first_binders`).
    fn peel_at_by_the_whole_chain(store: &TermStore, h: Hash, count: usize) -> Option<(usize, Hash, bool)> {
        let (k, body, is_rec) = peel(store, h)?;
        if is_rec || count >= k {
            return (count == k).then_some((k, body, is_rec));
        }
        let mut b = h;
        for _ in 0..count {
            let Term::Abs(inner) = store.resolve(b) else { return None };
            b = *inner;
        }
        Some((count, b, false))
    }

    /// `peel_at` takes the first `count` binders without counting the chain, and answers what the count did, for a lambda
    /// of every chain length (and a `Rec`'s whole chain) at every count.
    #[test]
    fn peel_at_takes_the_first_binders() {
        let mut s = TermStore::new();
        for body in [s.lit(7), s.var(0)] {
            let mut chain = body;
            for k in 0..=4 {
                for h in [chain, s.rec(chain)] {
                    for count in 0..=6 {
                        assert_eq!(peel_at(&s, h, count), peel_at_by_the_whole_chain(&s, h, count), "chain {k}, count {count}");
                    }
                }
                chain = s.abs(chain);
            }
        }
    }

    /// `free_indices` is `free_vars` for every body, arity and `Rec`ness (`free_vars` reads a lambda's captures off the
    /// indices free in its body), and a node met twice is merged once: a doubling term of depth 40 is a tree of 2^40
    /// nodes that `free_vars` could not walk, and `free_indices` merges its 41 nodes; past the limit it says `None`.
    #[test]
    fn free_indices_are_the_captures_of_free_vars_and_merge_each_node_once() {
        let mut s = TermStore::new();
        let (v0, v1, v3, one) = (s.var(0), s.var(1), s.var(3), s.lit(1));
        let inner = s.abs(v3);
        let (sum, test) = (s.prim(PrimOp::Add, v1, inner), s.prim(PrimOp::Lt, v0, v3));
        let bodies = [one, v0, v3, sum, s.if_(test, sum, v1), s.app2(v1, v0, inner), s.abs(sum), s.rec(inner)];
        for body in bodies {
            let fi = free_indices(&s, &mut HashMap::new(), &mut 0, usize::MAX, body).unwrap();
            for arity in 0..4usize {
                for is_rec in [false, true] {
                    let base = (arity + usize::from(is_rec)) as u32;
                    let caps: Vec<u32> = fi.iter().filter(|&&i| i >= base).map(|&i| i - base).collect();
                    assert_eq!(caps, free_vars(&s, body, arity, is_rec), "arity {arity}, rec {is_rec}");
                }
            }
        }
        let mut t = s.var(2);
        for _ in 0..40 {
            t = s.prim(PrimOp::Add, t, t);
        }
        let (mut memo, mut steps) = (HashMap::new(), 0);
        let fi = free_indices(&s, &mut memo, &mut steps, usize::MAX, t).unwrap();
        assert_eq!((&*fi, memo.len(), steps), (&[2][..], 41, 0));
        // a child that holds two indices costs its parent one step, and a limit under that is `None`
        let (v2, v5) = (s.var(2), s.var(5));
        let pair = s.prim(PrimOp::Add, v2, v5);
        let parent = s.prim(PrimOp::Add, pair, one);
        let mut steps = 0;
        assert!(free_indices(&s, &mut HashMap::new(), &mut steps, 1, parent).is_some_and(|f| *f == [2, 5]));
        assert_eq!(steps, 1);
        assert!(free_indices(&s, &mut HashMap::new(), &mut 0, 0, parent).is_none());
    }

    /// `classify` is the one place both `build_node` and every
    /// gate walker learn which case a node is, so its two
    /// non-obvious rules are pinned here: a saturated self-call wins over
    /// a plain variable call (and only when saturated), and a `Rec` that
    /// doesn't peel to a function is no callee at all.
    #[test]
    fn classify_recognizes_only_a_saturated_self_call_and_only_a_peelable_callee() {
        let mut s = TermStore::new();
        // Hand-built: classify takes an open body (f, a, b free); the parser accepts only closed terms.
        // Inside `rec f a b = ..`: `a` is Var(1), `b` Var(0), `f` Var(2).
        let (a, b, f) = (s.var(1), s.var(0), s.var(2));
        let saturated = s.app2(f, a, b);
        let partial = s.app(f, a);
        let over = s.app(saturated, b);
        let (arity, self_idx) = (2, Some(2));

        assert!(matches!(classify(&s, saturated, arity, self_idx), Shape::SelfCall(ref args) if *args == vec![a, b]));
        assert!(matches!(classify(&s, partial, arity, self_idx), Shape::VarCall { var: 2, ref args, .. } if args.len() == 1));
        assert!(matches!(classify(&s, over, arity, self_idx), Shape::VarCall { var: 2, ref args, .. } if args.len() == 3));
        // Outside a recursive function the same term is just a variable call.
        assert!(matches!(classify(&s, saturated, arity, None), Shape::VarCall { var: 2, .. }));

        let five = s.lit(5);
        let not_a_function = s.rec(five);
        let bad_call = s.app(not_a_function, a);
        assert!(matches!(classify(&s, bad_call, arity, None), Shape::OtherCall(Why::NoChain)));
        let id_body = s.var(0);
        let id = s.abs(id_body);
        let good_call = s.app(id, a);
        assert!(matches!(classify(&s, good_call, arity, None), Shape::CombinatorCall { arity: 1, .. }));
    }

    /// `peel` counts the whole leading `Abs` chain, and a `Rec` is a function
    /// only with a binder under it: `Rec` with no `Abs` (a zero-binder `Rec`,
    /// or `Rec` over `Rec`) peels to nothing, never to arity 0. Hand-built
    /// terms, so a fault in the counting or the guard fails here, not only
    /// through a compiler that shares it.
    #[test]
    fn peel_counts_the_whole_abs_chain_and_a_rec_needs_a_binder() {
        let mut s = TermStore::new();
        let x = s.var(0);
        let a1 = s.abs(x);
        let a2 = s.abs(a1);
        let a3 = s.abs(a2);
        let a4 = s.abs(a3);
        assert!(peel(&s, x) == Some((0, x, false)));
        assert!(peel(&s, a1) == Some((1, x, false)));
        assert!(peel(&s, a3) == Some((3, x, false)));
        assert!(peel(&s, a4) == Some((4, x, false)));
        assert!(peel_abs(&s, a4) == (4, x));

        // `Rec` takes its whole chain, self bound outside it.
        let r1 = s.rec(a1);
        let r3 = s.rec(a3);
        let r4 = s.rec(a4);
        assert!(peel(&s, r1) == Some((1, x, true)));
        assert!(peel(&s, r3) == Some((3, x, true)));
        assert!(peel(&s, r4) == Some((4, x, true)));

        // No binder under the `Rec`: not a function.
        let five = s.lit(5);
        let rec_lit = s.rec(five);
        let rec_var = s.rec(x);
        let rec_rec = s.rec(r3);
        assert!(peel(&s, rec_lit).is_none());
        assert!(peel(&s, rec_var).is_none());
        assert!(peel(&s, rec_rec).is_none());

        // An `Abs` over a `Rec` has a chain of one, the `Rec` as its body (peel_abs
        // stops at any non-`Abs`), and a `Rec` over `Abs` over `Rec` likewise.
        let abs_rec = s.abs(r3);
        let rec_abs_rec = s.rec(abs_rec);
        assert!(peel(&s, abs_rec) == Some((1, r3, false)));
        assert!(peel(&s, rec_abs_rec) == Some((1, r3, true)));
        assert!(peel_abs(&s, r3) == (0, r3));
    }

    /// `match_self_call` takes exactly a saturated call whose head is the self
    /// binder: not a partial or an over-application, not another variable, not
    /// without a self binder; its arguments come in application order, and a
    /// self call may sit among them.
    #[test]
    fn match_self_call_takes_only_the_exactly_saturated_call_of_the_self_binder() {
        let mut s = TermStore::new();
        // As in `rec f a b ..`: `a` is Var(1), `b` Var(0), `f` Var(2).
        let (a, b, f, g) = (s.var(1), s.var(0), s.var(2), s.var(3));
        let exact = s.app2(f, a, b);
        let swapped = s.app2(f, b, a);
        let partial = s.app(f, a);
        let over = s.app(exact, b);
        let other_head = s.app2(g, a, b);
        let param_head = s.app2(a, a, b);
        let lam = s.abs(a);
        let lam_head = s.app2(lam, a, b);
        let nested = s.app2(f, exact, b);

        assert!(match_self_call(&s, exact, 2, Some(2)) == Some(vec![a, b]));
        assert!(match_self_call(&s, swapped, 2, Some(2)) == Some(vec![b, a]));
        assert!(match_self_call(&s, nested, 2, Some(2)) == Some(vec![exact, b]));
        assert!(match_self_call(&s, partial, 2, Some(2)).is_none());
        assert!(match_self_call(&s, over, 2, Some(2)).is_none());
        assert!(match_self_call(&s, f, 2, Some(2)).is_none());
        assert!(match_self_call(&s, other_head, 2, Some(2)).is_none());
        assert!(match_self_call(&s, param_head, 2, Some(2)).is_none());
        assert!(match_self_call(&s, lam_head, 2, Some(2)).is_none());
        // The same term with another binder as self, or with none.
        assert!(match_self_call(&s, exact, 2, Some(0)).is_none());
        assert!(match_self_call(&s, exact, 2, Some(3)).is_none());
        assert!(match_self_call(&s, exact, 2, None).is_none());
        // Saturation is against the arity given: arity 1 sees `f a b` as over, 3 as partial.
        assert!(match_self_call(&s, exact, 1, Some(2)).is_none());
        assert!(match_self_call(&s, exact, 3, Some(2)).is_none());
        // Arity 0: the bare self variable is its own saturated call.
        assert!(match_self_call(&s, f, 0, Some(2)) == Some(vec![]));
        assert!(match_self_call(&s, a, 0, Some(2)).is_none());
    }

    /// A call headed by a literal takes the head's count from `classify`: a lambda as many parameters as it has
    /// arguments, up to its chain (what is left of the chain is the lambda its body returns); a `Rec` its whole chain,
    /// and an under-applied `Rec` is no call any reader takes.
    #[test]
    fn classify_takes_the_head_count_and_refuses_an_under_applied_rec() {
        let head = |src: &str| {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, src).unwrap();
            match classify(&s, h, 0, None) {
                Shape::CombinatorCall { arity, args, .. } => Some((arity, args.len())),
                Shape::OtherCall(why) => {
                    assert_eq!(why, Why::ShortRec, "{src}");
                    None
                }
                _ => panic!("{src}: not a call of a literal head"),
            }
        };
        assert_eq!(head("((lam (a b c) (add a (add b c))) 1 2)"), Some((2, 2)));
        assert_eq!(head("((lam (a b c) (add a (add b c))) 1 2 3)"), Some((3, 3)));
        // the body is an `if`, so the chain ends at three binders and the fourth argument goes to the result
        assert_eq!(head("((lam (a b c) (if (lt a b) (lam (d) (add c d)) (lam (d) d))) 1 2 3 4)"), Some((3, 4)));
        assert_eq!(head("((rec f (a b) (add a b)) 1)"), None);
        assert_eq!(head("((rec f (a b) (add a b)) 1 2)"), Some((2, 2)));
        assert_eq!(head("((rec f (a b) (if (lt a b) (lam (c) (add a c)) (lam (c) c))) 1 2 3)"), Some((2, 3)));
    }
}
