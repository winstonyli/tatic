//! The untrusted half of closure specialisation. It rewrites a term by βv
//! steps that inline known closures and write an operator argument in place of a parameter used once and first, and distribute steps that push a call's
//! arguments into the arms of the `if` at its head, and fold steps that replace
//! an operator on two literals by its value and an `if` on a literal by its
//! taken arm, looked for before each spine, and records each step so
//! `spec_check::check` can replay it. Nothing here has to be right for the
//! result to be sound: a wrong step is rejected by the checker, which uses
//! its own substitution. It only has to be right for the result to be
//! fast. The βv policy is in the spec's "Specialiser policy"
//! (`docs/superpowers/specs/2026-09-24-closure-specialisation-design.md`) and, for an operator argument, in
//! `reducible`'s comment below, the
//! distribute walk in `docs/superpowers/specs/2026-12-11-distribute-step-design.md`, the fold step in
//! `docs/superpowers/specs/2026-12-11-fold-step-design.md`.

use crate::verify::spec_check::{Kind, MAX_NODES, MAX_STEPS, Step};
use crate::jit::shape::{peel_abs, unwind_app_spine as unwind};
use crate::lang::term::{Hash, Term, TermStore};
use hashbrown::{HashMap, HashSet};

pub struct Specialised {
    /// Holds `term` and everything it reaches. Hashes are content hashes,
    /// so `h`'s own subterms keep their hashes here.
    pub store: TermStore,
    pub term: Hash,
    pub trace: Vec<Step>,
}

/// Reduces, innermost first, every application spine the policy allows, and
/// distributes every spine headed by an `if` into its arms (`distribute`), and
/// folds every operator on two literals and every `if` on a literal (`find_fold`), before each spine,
/// until none is left or a limit (`MAX_STEPS`, `MAX_NODES`) is reached.
///
/// `spec_check::check` rejects a source with more than `MAX_NODES` nodes or
/// with a free variable, whatever the trace, so for such a source this
/// returns the empty trace at once. For any other source, every prefix of
/// a valid trace is itself valid, so stopping early at a limit is safe.
/// The early size test also bounds the work below: every pass rescans the
/// whole term.
pub fn specialise(store: &TermStore, h: Hash) -> Specialised {
    let mut s = TermStore::new();
    // `size` stops counting past MAX_NODES, so this test is cheap even for
    // a huge source. The import is still needed, because `Specialised`
    // owns a store holding `term`; it is linear, unlike the passes.
    let reducible_source = size(store, h) <= MAX_NODES && !has_free(store, h, 0, &mut HashMap::new());
    let mut cur = import(store, &mut s, h, &mut HashMap::new());
    let mut trace = Vec::new();
    if !reducible_source {
        return Specialised { store: s, term: cur, trace };
    }
    'spines: loop {
        // A fold is looked for once per turn, before the spine, as distribution is. It adds no node it does not
        // remove, so it needs no `MAX_NODES` test.
        if let Some(redex) = find_fold(&s, cur) {
            if trace.len() == MAX_STEPS {
                break;
            }
            let contracted = fold_contract(&mut s, redex);
            cur = replace(&mut s, cur, redex, contracted, &mut HashMap::new());
            trace.push(Step { kind: Kind::Fold, redex });
            continue;
        }
        let Some(spine) = find_spine(&s, cur) else { break };
        let (head, args) = unwind(&s, spine);
        if matches!(s.resolve(head), Term::If(..)) {
            match distribute(&mut s, cur, head, &args, &mut trace) {
                Ok(next) => {
                    cur = next;
                    continue;
                }
                Err(next) => {
                    cur = next;
                    break 'spines;
                }
            }
        }
        // One step for the spine's first `k` arguments: the checker's redex is the whole spine (`spec_check.rs`).
        let k = count_abs(&s, head).min(args.len());
        if trace.len() == MAX_STEPS {
            break;
        }
        let redex = args[..k].iter().fold(head, |f, &a| s.app(f, a));
        let contracted = spine_contract(&mut s, head, &args[..k]);
        let next = replace(&mut s, cur, redex, contracted, &mut HashMap::new());
        if size(&s, next) > MAX_NODES {
            break;
        }
        trace.push(Step { kind: Kind::BetaV, redex });
        cur = next;
    }
    Specialised { store: s, term: cur, trace }
}

fn import(from: &TermStore, to: &mut TermStore, h: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash {
    if let Some(&c) = memo.get(&h) {
        return c;
    }
    let t = from.resolve(h).clone().map_subterms(|c, _| import(from, to, c, memo));
    let c = to.intern(t);
    memo.insert(h, c);
    c
}

/// A spine's contraction: `head`, a lambda of at least `args.len()` binders, with each argument substituted for its
/// binder, outermost first.
fn spine_contract(s: &mut TermStore, head: Hash, args: &[Hash]) -> Hash {
    args.iter().fold(head, |f, &a| {
        let &Term::Abs(body) = s.resolve(f) else { unreachable!("a reducible spine's head has a lambda for each argument") };
        instantiate(s, body, a)
    })
}

/// How many `Abs` binders `t` starts with (a `Rec` does not count).
fn count_abs(s: &TermStore, t: Hash) -> usize {
    peel_abs(s, t).0
}

/// `t` with its first `k` `Abs` binders removed.
fn peel(s: &TermStore, mut t: Hash, k: usize) -> Hash {
    for _ in 0..k {
        let &Term::Abs(b) = s.resolve(t) else { unreachable!("peel past the leading lambdas") };
        t = b;
    }
    t
}

/// Whether the spine's head is an `If`: a call `distribute` pushes into the arms.
fn if_headed(s: &TermStore, spine: Hash) -> bool {
    matches!(s.resolve(unwind(s, spine).0), Term::If(..))
}

/// `App(If(c, t, e), a)` as `If(c, App(t, a), App(e, a))`, built with this file's own constructors.
fn dist_contract(s: &mut TermStore, redex: Hash) -> Hash {
    let &Term::App(f, a) = s.resolve(redex) else { unreachable!("a distribute redex is an application") };
    let &Term::If(c, t, e) = s.resolve(f) else { unreachable!("a distribute redex is headed by an if") };
    let (ta, ea) = (s.app(t, a), s.app(e, a));
    s.if_(c, ta, ea)
}

/// `t` is `Prim(op, Lit x, Lit y)` and the operator has a value on them (`PrimOp::value`).
fn prim_value(s: &TermStore, t: Hash) -> Option<i64> {
    let &Term::Prim(op, a, b) = s.resolve(t) else { return None };
    let (&Term::Lit(x), &Term::Lit(y)) = (s.resolve(a), s.resolve(b)) else { return None };
    op.value(x, y)
}

/// A fold redex's contraction: the literal of `prim_value`, or an `If(Lit k, t, e)`'s taken arm.
fn fold_contract(s: &mut TermStore, redex: Hash) -> Hash {
    if let Some(v) = prim_value(s, redex) {
        return s.lit(v);
    }
    let &Term::If(c, t, e) = s.resolve(redex) else { unreachable!("a fold redex is an operator or an if") };
    let &Term::Lit(k) = s.resolve(c) else { unreachable!("a fold redex's condition is a literal") };
    if k != 0 { t } else { e }
}

/// The first fold redex of `t`: an `if` on a literal before anything under it (so a dead arm's redexes get no step);
/// otherwise the children in order, under binders and in both arms (so a condition is folded before its `if` is
/// judged); otherwise an operator on two literals with a value. Each node is visited once.
fn find_fold(s: &TermStore, t: Hash) -> Option<Hash> {
    fn go(s: &TermStore, t: Hash, seen: &mut HashSet<Hash>) -> Option<Hash> {
        if !seen.insert(t) {
            return None;
        }
        if matches!(*s.resolve(t), Term::If(c, ..) if matches!(s.resolve(c), Term::Lit(_))) {
            return Some(t);
        }
        s.resolve(t).subterms().find_map(|(c, _)| go(s, c, seen)).or_else(|| prim_value(s, t).map(|_| t))
    }
    go(s, t, &mut HashSet::new())
}

/// The first node, in pre-order from `t` (the then-arm before the else-arm) and descending only through `if` arms,
/// that is an `App(F, a)` with `F` an `if`. Each node is visited once.
fn next_dist(s: &TermStore, t: Hash, a: Hash, seen: &mut HashSet<Hash>) -> Option<Hash> {
    if !seen.insert(t) {
        return None;
    }
    match *s.resolve(t) {
        Term::App(f, x) if x == a && matches!(s.resolve(f), Term::If(..)) => Some(t),
        Term::If(_, th, el) => next_dist(s, th, a, seen).or_else(|| next_dist(s, el, a, seen)),
        _ => None,
    }
}

/// Distributes the arguments of the `if`-headed spine `App^n(head, args)` of `cur` into its arms, one argument at a
/// time, one `Kind::Dist` step per `if` under that argument, outermost first. For argument `i` the walk starts at
/// `t = App(head, args[i])` and always reads the next redex off the current `t`: a step rewrites every occurrence of
/// its redex, in `cur`, in `t` and in the arguments still to come. `Ok` is the term with every argument through, `Err`
/// the term after the last step a limit (`MAX_STEPS`, `MAX_NODES`) allowed; the trace so far is a valid prefix.
fn distribute(s: &mut TermStore, mut cur: Hash, mut head: Hash, args: &[Hash], trace: &mut Vec<Step>) -> Result<Hash, Hash> {
    let mut args = args.to_vec();
    for i in 0..args.len() {
        let mut t = s.app(head, args[i]);
        while let Some(redex) = next_dist(s, t, args[i], &mut HashSet::new()) {
            if trace.len() == MAX_STEPS {
                return Err(cur);
            }
            let contracted = dist_contract(s, redex);
            let next = replace(s, cur, redex, contracted, &mut HashMap::new());
            if size(s, next) > MAX_NODES {
                return Err(cur);
            }
            trace.push(Step { kind: Kind::Dist, redex });
            cur = next;
            let mut memo = HashMap::new();
            t = replace(s, t, redex, contracted, &mut memo);
            for a in &mut args[i + 1..] {
                *a = replace(s, *a, redex, contracted, &mut memo);
            }
        }
        head = t;
    }
    Ok(cur)
}

/// The first maximal spine that is reducible or headed by an `if`, visiting
/// arguments before the spine that takes them. So when a spine is judged, its
/// arguments have already been reduced as far as they can be.
fn find_spine(s: &TermStore, t: Hash) -> Option<Hash> {
    // `seen` skips a `(hash, in_fn_pos)` already visited. That is right only
    // because hashes are content hashes: an equal hash is an equal
    // subterm, whose first visit already returned `None` (a `Some` would
    // have ended the search). `memos` is shared by every `reducible` call
    // in this pass for the same reason: `s` doesn't change during it.
    fn go(s: &TermStore, t: Hash, in_fn_pos: bool, seen: &mut HashSet<(Hash, bool)>, memos: &mut Memos) -> Option<Hash> {
        if !seen.insert((t, in_fn_pos)) {
            return None;
        }
        match *s.resolve(t) {
            Term::App(f, a) => go(s, a, false, seen, memos)
                .or_else(|| go(s, f, true, seen, memos))
                .or_else(|| (!in_fn_pos && (reducible(s, t, memos) || if_headed(s, t))).then_some(t)),
            ref u => u.subterms().find_map(|(c, _)| go(s, c, false, seen, memos)),
        }
    }
    go(s, t, false, &mut HashSet::new(), &mut Memos::default())
}

/// `occurrences`, `has_free`, `tree` and `reached_first` memos. Each is a pure function of its
/// memo key, so one set serves every argument of every spine in a pass.
#[derive(Default)]
struct Memos {
    occurrences: HashMap<(Hash, u32, bool), (usize, bool)>,
    has_free: HashMap<(Hash, u32), bool>,
    tree: HashMap<Hash, bool>,
    reached_first: HashMap<(Hash, u32), bool>,
}

/// The spine policy. Reduce `App(…App(Abs^m b, a₁)…, a_n)`'s first
/// `k = min(m, n)` arguments only if every one of them:
/// - is a `Var` or `Lit`: always cheap; or
/// - is a closed `Abs`/`Rec`: it captures nothing, so a copy repeats no
///   computation (each copy is its own module position, `gate/reach.rs`;
///   nothing merges equal ones); or
/// - binds a parameter used at most once in `b`, and not under a lambda
///   left unapplied. Otherwise a capturing closure created once would be
///   created at every use, or on every iteration of a loop inside `b`
///   (GHC's "OnceInLam"); or
/// - is an operator tree (`tree`) that binds a parameter used exactly once, not under
///   such a lambda, and reached first in `b` (`reached_first`): the checker
///   accepts a tree argument only there, and a tree written twice is computed
///   twice.
fn reducible(s: &TermStore, spine: Hash, memos: &mut Memos) -> bool {
    let (head, args) = unwind(s, spine);
    let k = count_abs(s, head).min(args.len());
    if k == 0 {
        return false;
    }
    let body = peel(s, head, k);
    args[..k].iter().enumerate().all(|(i, &a)| match s.resolve(a) {
        Term::Var(_) | Term::Lit(_) => true,
        Term::Abs(_) | Term::Rec(_) => {
            // a₁ binds the outermost of the k lambdas: Var(k-1) in `b`.
            let param = (k - 1 - i) as u32;
            let (n, under) = occurrences(s, body, param, false, &mut memos.occurrences);
            !has_free(s, a, 0, &mut memos.has_free) || n == 0 || (n == 1 && !under)
        }
        Term::Prim(..) => {
            let param = (k - 1 - i) as u32;
            tree(s, a, &mut memos.tree)
                && occurrences(s, body, param, false, &mut memos.occurrences) == (1, false)
                && reached_first(s, body, param, memos)
        }
        _ => false,
    })
}

/// A variable, a literal, or a total operator on two of these: the checker's tree, by this file's own walk.
fn tree(s: &TermStore, t: Hash, memo: &mut HashMap<Hash, bool>) -> bool {
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let r = match *s.resolve(t) {
        Term::Var(_) | Term::Lit(_) => true,
        Term::Prim(op, a, b) => op.total() && tree(s, a, memo) && tree(s, b, memo),
        _ => false,
    };
    memo.insert(t, r);
    r
}

/// Whether `t` evaluates `Var(d)` on every path, with only values and trees before it: the checker's test for a tree
/// argument, by this file's own walk. No case goes under a binder.
fn reached_first(s: &TermStore, t: Hash, d: u32, memos: &mut Memos) -> bool {
    if let Some(&r) = memos.reached_first.get(&(t, d)) {
        return r;
    }
    let r = match *s.resolve(t) {
        Term::Var(i) => i == d,
        Term::Prim(_, l, r) | Term::App(l, r) => {
            reached_first(s, l, d, memos)
                || ((matches!(s.resolve(l), Term::Abs(_) | Term::Rec(_)) || tree(s, l, &mut memos.tree)) && reached_first(s, r, d, memos))
        }
        Term::If(c, ..) => reached_first(s, c, d, memos),
        Term::Lit(_) | Term::Abs(_) | Term::Rec(_) => false,
    };
    memos.reached_first.insert((t, d), r);
    r
}

fn has_free(s: &TermStore, t: Hash, depth: u32, memo: &mut HashMap<(Hash, u32), bool>) -> bool {
    if let Some(&r) = memo.get(&(t, depth)) {
        return r;
    }
    let r = match *s.resolve(t) {
        Term::Var(i) => i >= depth,
        ref u => u.subterms().any(|(c, n)| has_free(s, c, depth + n, memo)),
    };
    memo.insert((t, depth), r);
    r
}

/// Returns `(how many times Var(idx) occurs in t, capped at 2, whether any
/// occurrence is under a lambda or Rec that is not applied right where it
/// stands)`. The cap is because only 0, 1 and "more" matter, and the tree
/// count through a shared DAG can pass `usize` (`t + t`, 65 times). `under`
/// says whether `t` itself already is.
fn occurrences(s: &TermStore, t: Hash, idx: u32, under: bool, memo: &mut HashMap<(Hash, u32, bool), (usize, bool)>) -> (usize, bool) {
    if let Some(&r) = memo.get(&(t, idx, under)) {
        return r;
    }
    let add = |(a, x): (usize, bool), (b, y): (usize, bool)| ((a + b).min(2), x || y);
    let r = match *s.resolve(t) {
        Term::Var(i) => if i == idx { (1, under) } else { (0, false) },
        // Entering a binder puts every occurrence under a lambda.
        Term::Lit(_) | Term::Prim(..) | Term::If(..) | Term::Abs(_) | Term::Rec(_) => {
            s.resolve(t).subterms().fold((0, false), |acc, (c, n)| add(acc, occurrences(s, c, idx + n, under || n > 0, memo)))
        }
        Term::App(..) => {
            let (head, args) = unwind(s, t);
            let mut acc = (0, false);
            for &a in &args {
                acc = add(acc, occurrences(s, a, idx, under, memo));
            }
            // A literal-lambda head's first min(m, n) lambdas are applied
            // right here, so entering them does not count as going under a
            // lambda.
            let applied = count_abs(s, head).min(args.len());
            let inner = peel(s, head, applied);
            add(acc, occurrences(s, inner, idx + applied as u32, under, memo))
        }
    };
    memo.insert((t, idx, under), r);
    r
}

/// `body[0 := v]` for a `body` under one binder, in a single pass. At depth
/// `d`, `Var(d)` becomes `v` with its free variables raised by `d`, deeper
/// free variables drop by one, and bound ones stay.
fn instantiate(s: &mut TermStore, body: Hash, v: Hash) -> Hash {
    fn go(s: &mut TermStore, t: Hash, d: u32, v: Hash, memo: &mut HashMap<(Hash, u32), Hash>) -> Hash {
        if let Some(&r) = memo.get(&(t, d)) {
            return r;
        }
        let r = match s.resolve(t).clone() {
            Term::Var(i) if i == d => lift(s, v, d, 0, &mut HashMap::new()),
            Term::Var(i) if i > d => s.var(i - 1),
            Term::Var(_) | Term::Lit(_) => t,
            u => {
                let u = u.map_subterms(|c, n| go(s, c, d + n, v, memo));
                s.intern(u)
            }
        };
        memo.insert((t, d), r);
        r
    }
    go(s, body, 0, v, &mut HashMap::new())
}

/// `t` with every variable free at `depth` (index `>= depth`) raised by `by`.
fn lift(s: &mut TermStore, t: Hash, by: u32, depth: u32, memo: &mut HashMap<(Hash, u32), Hash>) -> Hash {
    if by == 0 {
        return t;
    }
    if let Some(&r) = memo.get(&(t, depth)) {
        return r;
    }
    let r = match s.resolve(t).clone() {
        Term::Var(i) if i >= depth => s.var(i + by),
        Term::Var(_) | Term::Lit(_) => t,
        u => {
            let u = u.map_subterms(|c, n| lift(s, c, by, depth + n, memo));
            s.intern(u)
        }
    };
    memo.insert((t, depth), r);
    r
}

/// `t` with every occurrence of `target` replaced by `with`, in one pass.
fn replace(s: &mut TermStore, t: Hash, target: Hash, with: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash {
    if t == target {
        return with;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let r = match s.resolve(t).clone() {
        Term::Var(_) | Term::Lit(_) => t,
        u => {
            let u = u.map_subterms(|c, _| replace(s, c, target, with, memo));
            s.intern(u)
        }
    };
    memo.insert(t, r);
    r
}

fn size(s: &TermStore, t: Hash) -> usize {
    let mut seen = HashSet::new();
    let mut stack = vec![t];
    while let Some(u) = stack.pop() {
        if !seen.insert(u) || seen.len() > MAX_NODES {
            continue;
        }
        stack.extend(s.resolve(u).subterms().map(|(c, _)| c));
    }
    seen.len()
}

/// The `Rec` expansion, the second untrusted rewrite beside `specialise`. A `Rec` of n ≥ 2 binders under-applied to
/// k < n arguments, or standing bare (k = 0, never the entry and never the body of another `Rec`), is eta-expanded:
/// `R e1 .. ek` becomes `(\x1 .. xn. R↑ x1 .. xn) e1 .. ek`, `R↑` = R rewritten and lifted past the n new binders, so
/// every call of the `Rec` is exact and the value the module passes is a lambda the gate's reading counts. A `Rec` in
/// head position with n or more arguments is left as it is, and no lambda is rewritten for itself: one whose body is a
/// bare `Rec` takes the expansion's binders into its chain, the entry's included.
///
/// The returned trace runs the other way from `specialise`'s: from the rewritten `term` back to `base`, one `Eta` per
/// distinct expansion, each redex `\x1 .. xn. R x1 .. xn` recorded when `expand` built it, a redex before any redex it
/// holds, so `check(&c.store, c.term, &c.trace, base)` certifies it. There is no replay here: the checker is the
/// replay. `None` when the base is over `MAX_NODES` or open (the checker would reject it whatever the trace), when the
/// base holds an expansion's eta redex of its own (the checker would contract it too and miss the base), when nothing
/// is expanded, or when the result needs more than `MAX_STEPS` steps or is over `MAX_NODES`.
pub(crate) fn expand_recs(from: &TermStore, base: Hash) -> Option<Specialised> {
    // `specialise`'s own entry test; it also bounds the recursion below at `MAX_NODES` deep.
    if size(from, base) > MAX_NODES || has_free(from, base, 0, &mut HashMap::new()) {
        return None;
    }
    /// What the rebuild carries: the rewritten term's store, `go`'s memo, and the eta redexes of the expansions, in
    /// the order they were built.
    struct Cx {
        to: TermStore,
        memo: HashMap<Hash, Hash>,
        etas: Vec<Hash>,
    }
    let mut cx = Cx { to: TermStore::new(), memo: HashMap::new(), etas: Vec::new() };
    fn rec_binders(s: &TermStore, t: Hash) -> Option<usize> {
        match *s.resolve(t) {
            Term::Rec(b) => Some(count_abs(s, b)),
            _ => None,
        }
    }
    /// Rebuilds `h` into `cx.to`, where `h` stands as a value: a `Rec` of n >= 2 binders met here is bare and is
    /// expanded (k = 0), and so is a spine headed by one with fewer than n arguments.
    fn go(from: &TermStore, cx: &mut Cx, h: Hash) -> Hash {
        if let Some(&c) = cx.memo.get(&h) {
            return c;
        }
        let c = match from.resolve(h).clone() {
            t @ (Term::Var(_) | Term::Lit(_) | Term::Prim(..) | Term::If(..) | Term::Abs(_)) => {
                let t = t.map_subterms(|c, _| go(from, cx, c));
                cx.to.intern(t)
            }
            Term::App(..) => {
                let (head, args) = unwind(from, h);
                match rec_binders(from, head) {
                    Some(n) if n >= 2 && args.len() < n => expand(from, cx, head, &args),
                    _ => {
                        let mut f = whole(from, cx, head);
                        for a in args {
                            let a = go(from, cx, a);
                            f = cx.to.app(f, a);
                        }
                        f
                    }
                }
            }
            Term::Rec(_) => match rec_binders(from, h) {
                Some(n) if n >= 2 => expand(from, cx, h, &[]),
                _ => whole(from, cx, h),
            },
        };
        cx.memo.insert(h, c);
        c
    }
    /// `h` where a `Rec` is never a bare value, so one is rebuilt with its binder count and its body rewritten, not
    /// expanded: the entry, a spine's head, and the body of a `Rec` (the expansion's binders would join that `Rec`'s
    /// chain, and an `Eta` step on it would meet another arity). Anything else is `go`'s.
    fn whole(from: &TermStore, cx: &mut Cx, h: Hash) -> Hash {
        let Term::Rec(b) = *from.resolve(h) else { return go(from, cx, h) };
        let (k, body) = crate::jit::shape::peel_abs(from, b);
        let mut r = whole(from, cx, body);
        for _ in 0..k {
            r = cx.to.abs(r);
        }
        cx.to.rec(r)
    }
    /// The expansion of `R e1 .. ek` (R the `Rec` `r` of n binders, k = `args.len()` < n, possibly 0):
    /// `(\x1 .. xn. R↑ x1 .. xn) e1' .. ek'`. Records the eta redex, the lambda itself: an `Eta` step meets it before
    /// any step has removed an inner expansion's wrapper (a redex's step runs before those of the redexes in it).
    fn expand(from: &TermStore, cx: &mut Cx, r: Hash, args: &[Hash]) -> Hash {
        let n = rec_binders(from, r).expect("`expand` takes a `Rec`") as u32;
        let rewritten = whole(from, cx, r);
        let mut t = lift(&mut cx.to, rewritten, n, 0, &mut HashMap::new());
        for j in (0..n).rev() {
            let x = cx.to.var(j);
            t = cx.to.app(t, x);
        }
        for _ in 0..n {
            t = cx.to.abs(t);
        }
        if !cx.etas.contains(&t) {
            cx.etas.push(t);
        }
        for &a in args {
            let a = go(from, cx, a);
            t = cx.to.app(t, a);
        }
        t
    }
    let term = whole(from, &mut cx, base);
    // A base that holds an expansion's eta redex of its own: the checker would contract it too and miss the base, so
    // there is nothing to certify. A held redex is compared as the checker meets it, rewritten: its `Rec` may hold
    // under-applications, which the base has unexpanded and the recorded redex expanded. The rewrite's expansions are
    // taken here: the scan below rebuilds lambdas the rewrite never met on their own (a link of a `Rec`'s chain), and
    // an expansion made there is in no step of the trace.
    let mut etas = std::mem::take(&mut cx.etas);
    let recorded: HashSet<Hash> = etas.iter().copied().collect();
    let mut held = HashSet::new();
    let mut stack = vec![base];
    while let Some(t) = stack.pop() {
        if !held.insert(t) {
            continue;
        }
        if matches!(from.resolve(t), Term::Abs(_)) && recorded.contains(&go(from, &mut cx, t)) {
            return None;
        }
        stack.extend(from.resolve(t).subterms().map(|(c, _)| c));
    }
    let to = cx.to;
    // Largest redex first: a redex has more nodes than any term in it, so each precedes the redexes it holds, and
    // contracting it leaves their hashes intact. Build order does not give this: a redex built later can equal an
    // inner redex as an earlier one holds it, lifted.
    etas.sort_by_key(|&r| std::cmp::Reverse(size(&to, r)));
    let trace: Vec<Step> = etas.into_iter().map(|redex| Step { kind: Kind::Eta, redex }).collect();
    if trace.is_empty() || trace.len() > MAX_STEPS || size(&to, term) > MAX_NODES {
        return None;
    }
    Some(Specialised { store: to, term, trace })
}

/// A second, independent replay of `trace` from `h`, using the
/// specialiser's own substitution (`import`, `instantiate`, `replace`) --
/// never `spec_check`'s. Used only as `spec_check.rs`'s mutation test's
/// oracle: `check` accepting a mutated trace is not, by itself, proof the
/// mutant reaches the claim by anything other than an accident of the
/// checker; this gives the test a way to confirm the claim independently.
/// `None` if any step fails to replay (the redex is absent or off its
/// kind's shape) or is an `Eta`. Replays βv, distribute and fold steps. A βv spine's arguments are substituted
/// as they stand, value or not: this confirms where a trace ends, and does not judge whether a step is sound.
#[cfg(test)]
pub(crate) fn replay(store: &TermStore, h: Hash, trace: &[Step]) -> Option<(TermStore, Hash)> {
    fn contains(s: &TermStore, t: Hash, target: Hash, seen: &mut HashSet<Hash>) -> bool {
        t == target || (seen.insert(t) && s.resolve(t).subterms().any(|(c, _)| contains(s, c, target, seen)))
    }
    let mut s = TermStore::new();
    let mut cur = import(store, &mut s, h, &mut HashMap::new());
    for step in trace {
        let redex = step.redex;
        if !contains(&s, cur, redex, &mut HashSet::new()) {
            return None;
        }
        let contracted = match step.kind {
            Kind::BetaV => {
                let (head, args) = unwind(&s, redex);
                if args.is_empty() || count_abs(&s, head) < args.len() {
                    return None;
                }
                spine_contract(&mut s, head, &args)
            }
            Kind::Dist => {
                let &Term::App(f, _) = s.resolve(redex) else { return None };
                if !matches!(s.resolve(f), Term::If(..)) {
                    return None;
                }
                dist_contract(&mut s, redex)
            }
            Kind::Fold => {
                let on_literal = matches!(*s.resolve(redex), Term::If(c, ..) if matches!(s.resolve(c), Term::Lit(_)));
                if prim_value(&s, redex).is_none() && !on_literal {
                    return None;
                }
                fold_contract(&mut s, redex)
            }
            Kind::Eta => return None,
        };
        cur = replace(&mut s, cur, redex, contracted, &mut HashMap::new());
    }
    Some((s, cur))
}

#[cfg(test)]
mod tests;
