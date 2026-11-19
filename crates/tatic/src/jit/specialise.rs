//! The untrusted half of closure specialisation. It rewrites a term by βv
//! steps that inline known closures, and records each step so
//! `spec_check::check` can replay it. Nothing here has to be right for the
//! result to be sound: a wrong step is rejected by the checker, which uses
//! its own substitution. It only has to be right for the result to be
//! fast. The policy is in the spec's "Specialiser policy"
//! (`docs/superpowers/specs/2026-09-24-closure-specialisation-design.md`).

use crate::verify::spec_check::{MAX_NODES, MAX_STEPS, Step};
use crate::lang::term::{Hash, Term, TermStore};
use hashbrown::{HashMap, HashSet};

pub struct Specialised {
    /// Holds `term` and everything it reaches. Hashes are content hashes,
    /// so `h`'s own subterms keep their hashes here.
    pub store: TermStore,
    pub term: Hash,
    pub trace: Vec<Step>,
}

/// Reduces, innermost first, every application spine the policy allows,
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
    'spines: while let Some(spine) = find_spine(&s, cur) {
        let (mut head, mut args) = unwind(&s, spine);
        let k = count_abs(&s, head).min(args.len());
        for i in 0..k {
            if trace.len() == MAX_STEPS {
                break 'spines;
            }
            let redex = s.app(head, args[i]);
            let Term::Abs(body) = s.resolve(head).clone() else {
                unreachable!("the first k heads of a reducible spine are lambdas");
            };
            let contracted = instantiate(&mut s, body, args[i]);
            let next = replace(&mut s, cur, redex, contracted, &mut HashMap::new());
            if size(&s, next) > MAX_NODES {
                break 'spines;
            }
            trace.push(Step::BetaV { redex });
            cur = next;
            head = contracted;
            // The pass rewrote every occurrence of `redex`, including any
            // inside the spine's remaining arguments. Track that, so the
            // next redex is the one actually in `cur`.
            let mut memo = HashMap::new();
            for a in &mut args[i + 1..] {
                *a = replace(&mut s, *a, redex, contracted, &mut memo);
            }
        }
    }
    Specialised { store: s, term: cur, trace }
}

fn import(from: &TermStore, to: &mut TermStore, h: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash {
    if let Some(&c) = memo.get(&h) {
        return c;
    }
    let c = match from.resolve(h).clone() {
        t @ (Term::Var(_) | Term::Lit(_)) => to.intern(t),
        Term::Prim(op, a, b) => {
            let (a, b) = (import(from, to, a, memo), import(from, to, b, memo));
            to.prim(op, a, b)
        }
        Term::If(c, x, y) => {
            let (c, x, y) = (import(from, to, c, memo), import(from, to, x, memo), import(from, to, y, memo));
            to.if_(c, x, y)
        }
        Term::Abs(b) => {
            let b = import(from, to, b, memo);
            to.abs(b)
        }
        Term::App(f, a) => {
            let (f, a) = (import(from, to, f, memo), import(from, to, a, memo));
            to.app(f, a)
        }
        Term::Rec(b) => {
            let b = import(from, to, b, memo);
            to.rec(b)
        }
    };
    memo.insert(h, c);
    c
}

/// `t` as `(head, [a₁, .., a_n])` for `t = App(…App(head, a₁)…, a_n)`.
fn unwind(s: &TermStore, mut t: Hash) -> (Hash, Vec<Hash>) {
    let mut args = Vec::new();
    while let &Term::App(f, a) = s.resolve(t) {
        args.push(a);
        t = f;
    }
    args.reverse();
    (t, args)
}

/// How many `Abs` binders `t` starts with (a `Rec` does not count).
fn count_abs(s: &TermStore, mut t: Hash) -> usize {
    let mut n = 0;
    while let &Term::Abs(b) = s.resolve(t) {
        n += 1;
        t = b;
    }
    n
}

/// `t` with its first `k` `Abs` binders removed.
fn peel(s: &TermStore, mut t: Hash, k: usize) -> Hash {
    for _ in 0..k {
        let &Term::Abs(b) = s.resolve(t) else { unreachable!("peel past the leading lambdas") };
        t = b;
    }
    t
}

/// The first reducible maximal spine, visiting arguments before the spine
/// that takes them. So when a spine is judged, its arguments have already
/// been reduced as far as they can be.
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
            Term::Var(_) | Term::Lit(_) => None,
            Term::Prim(_, a, b) => go(s, a, false, seen, memos).or_else(|| go(s, b, false, seen, memos)),
            Term::If(c, x, y) => go(s, c, false, seen, memos)
                .or_else(|| go(s, x, false, seen, memos))
                .or_else(|| go(s, y, false, seen, memos)),
            Term::Abs(b) | Term::Rec(b) => go(s, b, false, seen, memos),
            Term::App(f, a) => go(s, a, false, seen, memos)
                .or_else(|| go(s, f, true, seen, memos))
                .or_else(|| (!in_fn_pos && reducible(s, t, memos)).then_some(t)),
        }
    }
    go(s, t, false, &mut HashSet::new(), &mut Memos::default())
}

/// `occurrences` and `has_free` memos. Both are pure functions of their
/// memo keys, so one pair serves every argument of every spine in a pass.
#[derive(Default)]
struct Memos {
    occurrences: HashMap<(Hash, u32, bool), (usize, bool)>,
    has_free: HashMap<(Hash, u32), bool>,
}

/// The spine policy. Reduce `App(…App(Abs^m b, a₁)…, a_n)`'s first
/// `k = min(m, n)` arguments only if every one of them:
/// - is a `Var` or `Lit`: always cheap; or
/// - is a closed `Abs`/`Rec`: a static table entry, deduped by hash, so
///   copies cost nothing; or
/// - binds a parameter used at most once in `b`, and not under a lambda
///   left unapplied. Otherwise a capturing closure created once would be
///   created at every use, or on every iteration of a loop inside `b`
///   (GHC's "OnceInLam").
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
        _ => false,
    })
}

fn has_free(s: &TermStore, t: Hash, depth: u32, memo: &mut HashMap<(Hash, u32), bool>) -> bool {
    if let Some(&r) = memo.get(&(t, depth)) {
        return r;
    }
    let r = match *s.resolve(t) {
        Term::Var(i) => i >= depth,
        Term::Lit(_) => false,
        Term::Prim(_, a, b) | Term::App(a, b) => has_free(s, a, depth, memo) || has_free(s, b, depth, memo),
        Term::If(c, x, y) => has_free(s, c, depth, memo) || has_free(s, x, depth, memo) || has_free(s, y, depth, memo),
        Term::Abs(b) | Term::Rec(b) => has_free(s, b, depth + 1, memo),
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
        Term::Lit(_) => (0, false),
        Term::Prim(_, a, b) => add(occurrences(s, a, idx, under, memo), occurrences(s, b, idx, under, memo)),
        Term::If(c, x, y) => {
            let cx = add(occurrences(s, c, idx, under, memo), occurrences(s, x, idx, under, memo));
            add(cx, occurrences(s, y, idx, under, memo))
        }
        Term::Abs(b) | Term::Rec(b) => occurrences(s, b, idx + 1, true, memo),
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
            Term::Prim(op, a, b) => {
                let (a, b) = (go(s, a, d, v, memo), go(s, b, d, v, memo));
                s.prim(op, a, b)
            }
            Term::If(c, x, y) => {
                let (c, x, y) = (go(s, c, d, v, memo), go(s, x, d, v, memo), go(s, y, d, v, memo));
                s.if_(c, x, y)
            }
            Term::Abs(b) => {
                let b = go(s, b, d + 1, v, memo);
                s.abs(b)
            }
            Term::App(f, a) => {
                let (f, a) = (go(s, f, d, v, memo), go(s, a, d, v, memo));
                s.app(f, a)
            }
            Term::Rec(b) => {
                let b = go(s, b, d + 1, v, memo);
                s.rec(b)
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
        Term::Prim(op, a, b) => {
            let (a, b) = (lift(s, a, by, depth, memo), lift(s, b, by, depth, memo));
            s.prim(op, a, b)
        }
        Term::If(c, x, y) => {
            let (c, x, y) = (lift(s, c, by, depth, memo), lift(s, x, by, depth, memo), lift(s, y, by, depth, memo));
            s.if_(c, x, y)
        }
        Term::Abs(b) => {
            let b = lift(s, b, by, depth + 1, memo);
            s.abs(b)
        }
        Term::App(f, a) => {
            let (f, a) = (lift(s, f, by, depth, memo), lift(s, a, by, depth, memo));
            s.app(f, a)
        }
        Term::Rec(b) => {
            let b = lift(s, b, by, depth + 1, memo);
            s.rec(b)
        }
    };
    memo.insert((t, depth), r);
    r
}

/// `t` with every variable free at `depth` (index `>= depth`) lowered by `by`: the inverse of `lift`, and the checker's
/// η contraction `R↑ -> R`. Every such variable must be at least `by` past `depth` (R mentions no eta binder).
fn lower(s: &mut TermStore, t: Hash, by: u32, depth: u32, memo: &mut HashMap<(Hash, u32), Hash>) -> Hash {
    if let Some(&r) = memo.get(&(t, depth)) {
        return r;
    }
    let r = match s.resolve(t).clone() {
        Term::Var(i) if i >= depth => {
            debug_assert!(i >= depth + by, "an eta redex's rec mentions one of its binders");
            s.var(i - by)
        }
        Term::Var(_) | Term::Lit(_) => t,
        Term::Prim(op, a, b) => {
            let (a, b) = (lower(s, a, by, depth, memo), lower(s, b, by, depth, memo));
            s.prim(op, a, b)
        }
        Term::If(c, x, y) => {
            let (c, x, y) = (lower(s, c, by, depth, memo), lower(s, x, by, depth, memo), lower(s, y, by, depth, memo));
            s.if_(c, x, y)
        }
        Term::Abs(b) => {
            let b = lower(s, b, by, depth + 1, memo);
            s.abs(b)
        }
        Term::App(f, a) => {
            let (f, a) = (lower(s, f, by, depth, memo), lower(s, a, by, depth, memo));
            s.app(f, a)
        }
        Term::Rec(b) => {
            let b = lower(s, b, by, depth + 1, memo);
            s.rec(b)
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
        Term::Prim(op, a, b) => {
            let (a, b) = (replace(s, a, target, with, memo), replace(s, b, target, with, memo));
            s.prim(op, a, b)
        }
        Term::If(c, x, y) => {
            let (c, x, y) = (replace(s, c, target, with, memo), replace(s, x, target, with, memo), replace(s, y, target, with, memo));
            s.if_(c, x, y)
        }
        Term::Abs(b) => {
            let b = replace(s, b, target, with, memo);
            s.abs(b)
        }
        Term::App(f, a) => {
            let (f, a) = (replace(s, f, target, with, memo), replace(s, a, target, with, memo));
            s.app(f, a)
        }
        Term::Rec(b) => {
            let b = replace(s, b, target, with, memo);
            s.rec(b)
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
        match *s.resolve(u) {
            Term::Var(_) | Term::Lit(_) => {}
            Term::Prim(_, a, b) | Term::App(a, b) => stack.extend([a, b]),
            Term::If(c, x, y) => stack.extend([c, x, y]),
            Term::Abs(b) | Term::Rec(b) => stack.push(b),
        }
    }
    seen.len()
}

/// The curry rewrite, the second untrusted rewrite beside `specialise`. Every `Abs` chain of k ≥ 2 binders below the
/// entry's own binders, `\a1 .. ak. e`, becomes `\a1. I (\a2. I (.. \ak. e))` with `I = \z. z` one shared node. The
/// entry's chain and every `Rec` chain stay flat (a `Rec`'s body is rewritten), so `peel` stops at each `I` call, every
/// closure value has arity 1 and the module can be `unary`. No de Bruijn shift is needed: each inner lambda is `I`'s
/// argument, not under its binder.
///
/// A `Rec` of n ≥ 2 binders under-applied to k < n arguments, or standing bare (k = 0, never the entry), is expanded
/// (spec D1): `R e1 .. ek` becomes `(\x1 .. xk. I (\y1. I (.. I (\ym. R↑ x1 .. xk y1 .. ym)))) e1 .. ek`, so every
/// call the module makes is exact. A `Rec` in head position, and any saturated call, is left as it is.
///
/// The returned trace runs the other way from `specialise`'s: from the rewritten `term` back to `base`, one `BetaV`
/// per distinct inserted redex `App(I, Abs ..)`, parents first, then one `Eta` per contraction of an expansion's
/// `\x1 .. xn. R x1 .. xn`, innermost first, so `check(&c.store, c.term, &c.trace, base)` certifies it. `None` when
/// the base is over `MAX_NODES` or open (the checker would reject it whatever the trace), when that replay does not
/// give the base back (it holds an `I (\..)` of its own, or an expansion's eta redex, which the replay would contract
/// too; a base `I e` with `e` not a lambda is kept and certifies), when nothing is inserted, or when the result needs
/// more than `MAX_STEPS` steps or is over `MAX_NODES`.
pub(crate) fn curry(from: &TermStore, base: Hash) -> Option<Specialised> {
    // `specialise`'s own entry test; it also bounds the recursion below at `MAX_NODES` deep.
    if size(from, base) > MAX_NODES || has_free(from, base, 0, &mut HashMap::new()) {
        return None;
    }
    let mut to = TermStore::new();
    let id = {
        let v = to.var(0);
        to.abs(v)
    };
    /// What the rebuild carries: the rewritten term's store `to`; `out`, where the replay's terms (`strip`ped, then
    /// eta-contracted) live, with `strip`'s memo; the shared `I`; `go`'s memo; and each expansion's `R*` (`expand`).
    struct Cx {
        to: TermStore,
        out: TermStore,
        id: Hash,
        memo: HashMap<(Hash, bool), Hash>,
        smemo: HashMap<Hash, Hash>,
        rs: Vec<Hash>,
    }
    let mut cx = Cx { to, out: TermStore::new(), id, memo: HashMap::new(), smemo: HashMap::new(), rs: Vec::new() };
    fn rec_binders(s: &TermStore, t: Hash) -> Option<usize> {
        match *s.resolve(t) {
            Term::Rec(b) => Some(count_abs(s, b)),
            _ => None,
        }
    }
    /// Rebuilds `h` into `cx.to`. Memoised by `(h, entry)`: only the root is the entry, and the entry's and each `Rec`'s
    /// chain are peeled by a loop, never memoised, so a plain lambda equal to a `Rec`'s body is still rewritten. A
    /// `Rec` of n >= 2 binders that is not the entry and not a spine head is expanded (k = 0), and so is a spine headed
    /// by one with fewer than n arguments.
    fn go(from: &TermStore, cx: &mut Cx, h: Hash, entry: bool) -> Hash {
        if let Some(&c) = cx.memo.get(&(h, entry)) {
            return c;
        }
        let c = match from.resolve(h).clone() {
            t @ (Term::Var(_) | Term::Lit(_)) => cx.to.intern(t),
            Term::Prim(op, a, b) => {
                let (a, b) = (go(from, cx, a, false), go(from, cx, b, false));
                cx.to.prim(op, a, b)
            }
            Term::If(c, x, y) => {
                let (c, x, y) = (go(from, cx, c, false), go(from, cx, x, false), go(from, cx, y, false));
                cx.to.if_(c, x, y)
            }
            Term::App(..) => {
                let (head, args) = unwind(from, h);
                match rec_binders(from, head) {
                    Some(n) if n >= 2 && args.len() < n => expand(from, cx, head, &args),
                    // A spine head is never a bare value, so a `Rec` there is rebuilt as it is.
                    heads => {
                        let mut f = if heads.is_some() { rec(from, cx, head) } else { go(from, cx, head, false) };
                        for a in args {
                            let a = go(from, cx, a, false);
                            f = cx.to.app(f, a);
                        }
                        f
                    }
                }
            }
            Term::Rec(_) => match rec_binders(from, h) {
                Some(n) if n >= 2 && !entry => expand(from, cx, h, &[]),
                _ => rec(from, cx, h),
            },
            Term::Abs(_) => {
                let k = count_abs(from, h);
                let body = go(from, cx, peel(from, h, k), false);
                let mut r = cx.to.abs(body);
                for _ in 1..k {
                    r = if entry { r } else { cx.to.app(cx.id, r) };
                    r = cx.to.abs(r);
                }
                r
            }
        };
        cx.memo.insert((h, entry), c);
        c
    }
    /// A `Rec` rebuilt with its binder count (its body rewritten).
    fn rec(from: &TermStore, cx: &mut Cx, h: Hash) -> Hash {
        let Term::Rec(b) = *from.resolve(h) else { unreachable!("`rec` takes a `Rec`") };
        let k = count_abs(from, b);
        let mut r = go(from, cx, peel(from, b, k), false);
        for _ in 0..k {
            r = cx.to.abs(r);
        }
        cx.to.rec(r)
    }
    /// The expansion of `R e1 .. ek` (R the `Rec` `r` of n binders, k = `args.len()` < n, possibly 0):
    /// `(\x1 .. xk. I (\y1. I (.. I (\ym. R↑ x1 .. xk y1 .. ym)))) e1' .. ek'`, m = n - k, `R↑` = R rewritten and lifted
    /// past the n new binders. Records the expansion's `R*`: R rewritten, its `I`s and its own inner expansions contracted
    /// (`go` runs innermost first, so those are recorded already), which is what R is when `contract` reaches this
    /// expansion's redex.
    fn expand(from: &TermStore, cx: &mut Cx, r: Hash, args: &[Hash]) -> Hash {
        let n = rec_binders(from, r).expect("`expand` takes a `Rec`") as u32;
        let rewritten = rec(from, cx, r);
        let stripped = strip(&cx.to, &mut cx.out, cx.id, rewritten, &mut cx.smemo);
        let r_star = contract(&mut cx.out, stripped, &cx.rs, &mut Vec::new());
        if !cx.rs.contains(&r_star) {
            cx.rs.push(r_star);
        }
        let mut t = lift(&mut cx.to, rewritten, n, 0, &mut HashMap::new());
        for j in (0..n).rev() {
            let x = cx.to.var(j);
            t = cx.to.app(t, x);
        }
        for _ in args.len()..n as usize {
            t = cx.to.abs(t);
            t = cx.to.app(cx.id, t);
        }
        for _ in args {
            t = cx.to.abs(t);
        }
        for &a in args {
            let a = go(from, cx, a, false);
            t = cx.to.app(t, a);
        }
        t
    }
    /// `t` with the eta redex of every recorded `R*` contracted, one `Eta` step per contraction. Only a redex built
    /// from a recorded `R*` is contracted, by hash everywhere it occurs, as the checker does, so an outer redex waits
    /// until the inner ones in it are gone, and a base that holds one of these redexes is contracted too (and then
    /// misses the base).
    fn contract(out: &mut TermStore, mut t: Hash, rs: &[Hash], steps: &mut Vec<Step>) -> Hash {
        loop {
            let before = steps.len();
            for &r in rs {
                let n = rec_binders(out, r).expect("a recorded `R*` is a `Rec`") as u32;
                // The D2 shape, by construction: n leading binders, `App`^n(R↑, Var(n-1), .., Var(0)), R a literal
                // `Rec` of n binders (`rec_binders`), R free of the binders (`lower` asserts it).
                let lifted = lift(out, r, n, 0, &mut HashMap::new());
                let mut redex = lifted;
                for j in (0..n).rev() {
                    let x = out.var(j);
                    redex = out.app(redex, x);
                }
                for _ in 0..n {
                    redex = out.abs(redex);
                }
                let contracted = lower(out, lifted, n, 0, &mut HashMap::new());
                debug_assert_eq!(contracted, r, "lower inverts lift");
                let next = replace(out, t, redex, contracted, &mut HashMap::new());
                if next != t {
                    steps.push(Step::Eta { redex });
                    t = next;
                }
            }
            if steps.len() == before || steps.len() > MAX_STEPS {
                return t;
            }
        }
    }
    /// An inserted redex: `I` applied to a lambda. The only `App(I, _)` curry makes, and the only one `strip` removes.
    fn inserted(to: &TermStore, id: Hash, t: Hash) -> bool {
        matches!(*to.resolve(t), Term::App(f, a) if f == id && matches!(to.resolve(a), Term::Abs(_)))
    }
    /// `t` with every inserted redex contracted: what the `BetaV` steps replay to. Tests the pre-strip node, as the
    /// trace filter does, and rebuilds into `out` (hashes are content hashes, so the result compares with `base`).
    fn strip(to: &TermStore, out: &mut TermStore, id: Hash, t: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash {
        if let Some(&c) = memo.get(&t) {
            return c;
        }
        let c = match *to.resolve(t) {
            Term::App(_, a) if inserted(to, id, t) => strip(to, out, id, a, memo),
            Term::Var(_) | Term::Lit(_) => out.intern(to.resolve(t).clone()),
            Term::Prim(op, a, b) => {
                let (a, b) = (strip(to, out, id, a, memo), strip(to, out, id, b, memo));
                out.prim(op, a, b)
            }
            Term::App(a, b) => {
                let (a, b) = (strip(to, out, id, a, memo), strip(to, out, id, b, memo));
                out.app(a, b)
            }
            Term::If(c, x, y) => {
                let (c, x, y) = (strip(to, out, id, c, memo), strip(to, out, id, x, memo), strip(to, out, id, y, memo));
                out.if_(c, x, y)
            }
            Term::Abs(b) => {
                let b = strip(to, out, id, b, memo);
                out.abs(b)
            }
            Term::Rec(b) => {
                let b = strip(to, out, id, b, memo);
                out.rec(b)
            }
        };
        memo.insert(t, c);
        c
    }
    let term = go(from, &mut cx, base, true);
    let Cx { to, mut out, id, mut smemo, rs, .. } = cx;
    // The replay: the `BetaV` steps below contract exactly the inserted redexes, then the `Eta` steps contract each
    // expansion's eta redex. The trace ends at `base` only if that gives `base` back (it does not when `base` holds an
    // `I (\..)` of its own, or an expansion's eta redex).
    let stripped = strip(&to, &mut out, id, term, &mut smemo);
    let mut etas = Vec::new();
    if contract(&mut out, stripped, &rs, &mut etas) != base {
        return None;
    }
    // Every node once, children before parents; reversed, parents come first, so contracting one inserted redex
    // leaves every later one's hash intact.
    let mut order = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = vec![(term, false)];
    while let Some((t, done)) = stack.pop() {
        if done {
            order.push(t);
            continue;
        }
        if !seen.insert(t) {
            continue;
        }
        stack.push((t, true));
        match *to.resolve(t) {
            Term::Var(_) | Term::Lit(_) => {}
            Term::Prim(_, a, b) | Term::App(a, b) => stack.extend([(a, false), (b, false)]),
            Term::If(c, x, y) => stack.extend([(c, false), (x, false), (y, false)]),
            Term::Abs(b) | Term::Rec(b) => stack.push((b, false)),
        }
    }
    let mut trace: Vec<Step> =
        order.into_iter().rev().filter(|&t| inserted(&to, id, t)).map(|redex| Step::BetaV { redex }).collect();
    trace.extend(etas);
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
/// `None` if any step fails to replay (the redex is absent, isn't
/// `App(Abs(_), _)`, or its argument isn't a value).
#[cfg(test)]
pub(crate) fn replay(store: &TermStore, h: Hash, trace: &[Step]) -> Option<(TermStore, Hash)> {
    fn contains(s: &TermStore, t: Hash, target: Hash) -> bool {
        if t == target {
            return true;
        }
        match *s.resolve(t) {
            Term::Var(_) | Term::Lit(_) => false,
            Term::Prim(_, a, b) | Term::App(a, b) => contains(s, a, target) || contains(s, b, target),
            Term::If(c, x, y) => contains(s, c, target) || contains(s, x, target) || contains(s, y, target),
            Term::Abs(b) | Term::Rec(b) => contains(s, b, target),
        }
    }
    let mut s = TermStore::new();
    let mut cur = import(store, &mut s, h, &mut HashMap::new());
    for step in trace {
        let &Step::BetaV { redex } = step else { return None };
        if !contains(&s, cur, redex) {
            return None;
        }
        let &Term::App(f, a) = s.resolve(redex) else { return None };
        let &Term::Abs(body) = s.resolve(f) else { return None };
        if !matches!(s.resolve(a), Term::Var(_) | Term::Lit(_) | Term::Abs(_) | Term::Rec(_)) {
            return None;
        }
        let contracted = instantiate(&mut s, body, a);
        cur = replace(&mut s, cur, redex, contracted, &mut HashMap::new());
    }
    Some((s, cur))
}

#[cfg(test)]
mod tests;
