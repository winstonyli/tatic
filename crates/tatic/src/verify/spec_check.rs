//! The trusted half of closure specialisation. It replays a certificate (a
//! trace of βv, distribute, fold and η steps) from the source term, and accepts only
//! if every step is a real contraction of its kind and the replay ends at
//! exactly the claimed term. See `docs/superpowers/specs/2026-09-24-closure-specialisation-design.md`.
//!
//! Why βv, η, distribution and folding, and nothing more: `eval` is call-by-value, with errors
//! (`DivisionError`, `TypeError`, ...) and unbounded `Rec`, so full β is
//! unsound (`(\x. 0) (1/0)` fails; `0` doesn't). For a value `V` (a bound
//! `Var`, `Lit`, `Abs`, `Rec`), `(\. M) V = M[0 := V]` is an observational
//! equivalence closed under every context (Plotkin 1975). So a step may
//! rewrite anywhere, including under binders. Because an equal subterm
//! may be replaced in any context, a step also rewrites every occurrence
//! at once. `App(Rec, V)` is never a redex: `Rec` is never unfolded.
//! Distribution pushes an argument into the arms of the `if` it is applied
//! to: `(if c t e) a` becomes `if c (t a) (e a)`. In both forms `eval` runs
//! `c`, then the chosen arm, then `a`, then the application, so `a` runs
//! exactly once, after `c` and the arm, and every error and divergence comes
//! in the same order. No binder is crossed, so nothing is shifted and a closed
//! term stays closed. The step holds in every context and has no side
//! condition: `a` need not be a value.
//! Folding contracts an operator on two literals to its value, and an `if` on a literal to its taken arm. The node
//! and the literal are the same `Int` in every context, since `eval` runs the operator on two `Int`s and gets that
//! value; the untaken arm never runs; and the result is a subterm or a literal, so nothing is shifted and a closed
//! term stays closed. An operator with no value on its literals (`div` and `mod` by zero, `div` of the least integer
//! by -1) has no fold. The fold trusts `PrimOp::value`, the row's value function, which `eval` also runs (the gate does not);
//! `jit/op_table_tests.rs` holds it to wasmtime and to the row's circuit on samples; the import test does not see it.
//! The last step is η on a literal `Rec`: `\x1 .. xn. R x1 .. xn` and `R`
//! (a `Rec` whose inner term has n leading binders, mentioning none of the xi)
//! are closures made with no effect that bind the same n parameters and run
//! the same body, so they are equal in every context. It is not a βv step, and
//! the head must be a literal `Rec` (an `Abs` is never expanded, a `Var` may
//! hold an `Int`).
//! An install at `n` arguments claims one thing: for every `a1 .. an`, the code answers what
//! `eval::apply_term(h, [a1 .. an])` answers. That is a claim about `h` applied to `n` numbers, not about `h` in every
//! context, so the compiler's source is the call closed over its arguments, `applied(h, n) = \w1 .. wn. h w1 .. wn`
//! (`h` closed, so unshifted), and never `h`. For a closed `h`, `apply_term(applied(h, n), a)` and `apply_term(h, a)`
//! are the same `Result` for every `a` of length `n`: the first binds the `wi`, then evaluates `h` and applies it to each
//! in order, which is what `apply_term` does with `h`. The two terms are not equal in every context (`applied(h, 1)`
//! is a closure where `h` may fail or loop): `applied` builds a proof device that is never evaluated.
//! The source must be closed, so that every `Var` is bound and so a value
//! (see `check`).
//!
//! This file is independent of the specialiser by construction. It uses
//! only `crate::lang::term` and `std` (a test enforces this) and has its own
//! substitution, so a bug in `specialise.rs`'s substitution cannot be
//! mirrored here.

use crate::lang::term::{Hash, Term, TermStore};
use hashbrown::{HashMap, HashSet};

/// The longest trace `check` accepts. The specialiser stops here too.
pub const MAX_STEPS: usize = 256;
/// The most distinct nodes any term in a replay may have. The specialiser
/// stops here too.
pub const MAX_NODES: usize = 4096;

/// One certificate step: a kind of contraction and the node it contracts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub kind: Kind,
    pub redex: Hash,
}

/// The kinds of contraction; each is documented as the contraction of `Step::redex`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Contract the βv redex, an `App(Abs(body), value)`, to
    /// `body[0 := value]`. Every occurrence in the current term is
    /// rewritten in one pass; occurrences the contraction itself creates
    /// are not rewritten.
    BetaV,
    /// Contract the η redex, `\x1 .. xn. R x1 .. xn` (exactly n leading
    /// binders, then `App^n(R, Var(n-1), .., Var(0))`, R a literal `Rec` whose
    /// inner term has exactly n leading binders, n >= 1, and R mentions none
    /// of the n binders), to R shifted down by n. Every occurrence is
    /// rewritten in one pass, as for `BetaV`.
    Eta,
    /// Distribute the argument of the `if`-headed call, an
    /// `App(If(c, t, e), a)`, into the arms: `If(c, App(t, a), App(e, a))`.
    /// Every occurrence is rewritten in one pass, as for `BetaV`.
    Dist,
    /// Fold the node: an operator on two literals, `Prim(op, Lit x, Lit y)`, where the operator has a value on them
    /// (`PrimOp::value`), to that literal; or an `If(Lit k, t, e)` to `t` if `k != 0`, else `e`. Every occurrence is
    /// rewritten in one pass, as for `BetaV`.
    Fold,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckError {
    /// The index of the failing step, or `trace.len()` for a failure after
    /// the last step.
    pub step: usize,
    pub reason: &'static str,
}

/// Laws a gate accepted: closed pairs `(lam (x1 .. xk) l, lam (x1 .. xk) r)` in a store of their own, in insertion
/// order. A pair claims `l` and `r` are the same word whatever words the `k` variables hold. Nothing here proves
/// that: `add_checked_law` checks the shape only, and its one caller outside tests is the gate, which adds a pair
/// after the kernel has checked it (`scripts/check/law_adder_check.sh`). The scans are linear: a few dozen laws.
#[derive(Default)]
pub struct Laws {
    store: TermStore,
    rules: Vec<(Hash, Hash)>,
}

impl Laws {
    /// `k`, the number of variables, when the pair has the shape of a law, else why not. Each side is its leading
    /// `Abs` binders (a `Rec` is not one) over a body. A law binds one to three variables (none is a closed operator
    /// term, which is fold's work), the same number on both sides; its lhs body is an operator; both bodies hold only
    /// operators, variables and literals; every variable is one of the `k`; and each of the `k` occurs in the lhs body.
    pub fn law_shape(store: &TermStore, lhs: Hash, rhs: Hash) -> Result<usize, &'static str> {
        let peel = |mut t: Hash| {
            let mut k = 0usize;
            while let &Term::Abs(b) = store.resolve(t) {
                k += 1;
                t = b;
            }
            (k, t)
        };
        let ((k, l), (k_rhs, r)) = (peel(lhs), peel(rhs));
        if !(1..=3).contains(&k) {
            return Err("a law binds one to three variables");
        }
        if k_rhs != k {
            return Err("the two sides bind different numbers of variables");
        }
        if !matches!(store.resolve(l), Term::Prim(..)) {
            return Err("the lhs body is not an operator");
        }
        // Every distinct node of a body, the body first.
        let nodes = |body: Hash| {
            let (mut seen, mut stack, mut out) = (HashSet::new(), vec![body], Vec::new());
            while let Some(t) = stack.pop() {
                if seen.insert(t) {
                    out.push(t);
                    stack.extend(children(store.resolve(t)));
                }
            }
            out
        };
        let (in_l, in_r) = (nodes(l), nodes(r));
        let all = || in_l.iter().chain(&in_r).map(|&t| store.resolve(t));
        if all().any(|t| !matches!(t, Term::Prim(..) | Term::Var(_) | Term::Lit(_))) {
            return Err("a body holds a binder, an application or an if");
        }
        if all().any(|t| matches!(*t, Term::Var(i) if i as usize >= k)) {
            return Err("a body has a variable no binder binds");
        }
        let used = |i: usize| in_l.iter().any(|&t| matches!(*store.resolve(t), Term::Var(j) if j as usize == i));
        if !(0..k).all(used) {
            return Err("a binder does not occur in the lhs body");
        }
        Ok(k)
    }

    /// Copies the pair in when `law_shape` accepts it; `Ok` and nothing added when the same pair is held already; an
    /// lhs held with another rhs is refused. The caller answers for the pair being true.
    pub fn add_checked_law(&mut self, store: &TermStore, lhs: Hash, rhs: Hash) -> Result<(), &'static str> {
        Self::law_shape(store, lhs, rhs)?;
        if let Some(&(_, held)) = self.rules.iter().find(|&&(l, _)| l == lhs) {
            return if held == rhs { Ok(()) } else { Err("the lhs is held with another rhs") };
        }
        let mut memo = HashMap::new();
        let pair = (copy(store, &mut self.store, lhs, &mut memo), copy(store, &mut self.store, rhs, &mut memo));
        self.rules.push(pair);
        Ok(())
    }

    /// The pairs `(lhs, rhs)`, in insertion order; their terms are in `store`.
    pub fn iter(&self) -> impl Iterator<Item = (Hash, Hash)> + '_ {
        self.rules.iter().copied()
    }

    /// The store that holds every law's two sides.
    pub fn store(&self) -> &TermStore {
        &self.store
    }
}

/// Accepts iff replaying `trace` from `h` (resolved in `store`) is valid at
/// every step and ends at `claimed`.
pub fn check(store: &TermStore, h: Hash, trace: &[Step], claimed: Hash) -> Result<(), CheckError> {
    let fail = |step, reason| Err(CheckError { step, reason });
    if trace.len() > MAX_STEPS {
        return fail(trace.len(), "trace longer than MAX_STEPS");
    }
    if node_count(store, h) > MAX_NODES {
        return fail(0, "source term larger than MAX_NODES");
    }
    // A `Var` is a value only when it is bound: `eval` starts from an empty
    // environment, so an unbound one is `Err(UnboundVariable)`, and
    // `(\x. 0) v5` would contract an error away. In a closed source every
    // `Var` in every occurrence is bound by an enclosing binder, and every
    // step keeps a term closed, so requiring it here makes every `Var` a value.
    if has_free_var(store, h, 0, &mut HashMap::new()) {
        return fail(0, "source term has free variables");
    }
    let mut s = TermStore::new();
    let mut cur = copy(store, &mut s, h, &mut HashMap::new());
    for (i, step) in trace.iter().enumerate() {
        let redex = step.redex;
        if !occurs(&s, cur, redex) {
            return fail(i, "redex does not occur in the current term");
        }
        let contracted = match step.kind {
            Kind::BetaV => beta_v(&mut s, redex),
            Kind::Eta => eta(&mut s, redex),
            Kind::Dist => dist(&mut s, redex),
            Kind::Fold => fold(&mut s, redex),
        };
        let contracted = match contracted {
            Ok(r) => r,
            Err(reason) => return fail(i, reason),
        };
        cur = replace_all(&mut s, cur, redex, contracted, &mut HashMap::new());
        if node_count(&s, cur) > MAX_NODES {
            return fail(i, "term larger than MAX_NODES");
        }
    }
    if cur != claimed {
        return fail(trace.len(), "replay does not end at the claimed term");
    }
    Ok(())
}

/// The βv contraction of `App(Abs(body), value)` to `body[0 := value]`, or why `redex` is not that shape. A `Var`
/// argument is bound, since the source is closed, and so a value.
fn beta_v(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str> {
    let &Term::App(f, a) = s.resolve(redex) else {
        return Err("redex is not an application");
    };
    let &Term::Abs(body) = s.resolve(f) else {
        return Err("redex head is not a lambda");
    };
    if !matches!(s.resolve(a), Term::Var(_) | Term::Lit(_) | Term::Abs(_) | Term::Rec(_)) {
        return Err("redex argument is not a value");
    }
    Ok(beta(s, body, a))
}

/// The distribution of `App(If(c, t, e), a)` to `If(c, App(t, a), App(e, a))`, or why `redex` is not that shape.
fn dist(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str> {
    let &Term::App(f, a) = s.resolve(redex) else {
        return Err("redex is not an application");
    };
    let &Term::If(c, t, e) = s.resolve(f) else {
        return Err("redex head is not an if");
    };
    let (ta, ea) = (s.app(t, a), s.app(e, a));
    Ok(s.if_(c, ta, ea))
}

/// The fold of `Prim(op, Lit x, Lit y)` to the literal `op.value(x, y)`, or of `If(Lit k, t, e)` to `t` (`k != 0`) or
/// `e`, or why `redex` is not that shape.
fn fold(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str> {
    match *s.resolve(redex) {
        Term::Prim(op, a, b) => {
            let (&Term::Lit(x), &Term::Lit(y)) = (s.resolve(a), s.resolve(b)) else {
                return Err("fold operands are not literals");
            };
            match op.value(x, y) {
                Some(v) => Ok(s.lit(v)),
                None => Err("the operator has no value on these literals"),
            }
        }
        Term::If(c, t, e) => match *s.resolve(c) {
            Term::Lit(k) => Ok(if k != 0 { t } else { e }),
            _ => Err("fold condition is not a literal"),
        },
        _ => Err("redex is not an operator or an if"),
    }
}

/// The η contraction of `\x1 .. xn. R x1 .. xn` to `R` shifted down by n, or
/// why `redex` is not that shape.
fn eta(s: &mut TermStore, redex: Hash) -> Result<Hash, &'static str> {
    let (mut n, mut t) = (0u32, redex);
    while let &Term::Abs(b) = s.resolve(t) {
        n += 1;
        t = b;
    }
    if n == 0 {
        return Err("eta redex has no binders");
    }
    // The outermost application takes the last parameter, `Var(0)`.
    for j in 0..n {
        let &Term::App(f, a) = s.resolve(t) else {
            return Err("eta redex body is not n applications");
        };
        if *s.resolve(a) != Term::Var(j) {
            return Err("eta arguments are not the binders in order");
        }
        t = f;
    }
    let &Term::Rec(inner) = s.resolve(t) else {
        return Err("eta head is not a literal rec");
    };
    let mut arity = 0u32;
    let mut b = inner;
    while let &Term::Abs(next) = s.resolve(b) {
        arity += 1;
        b = next;
    }
    if arity != n {
        return Err("rec arity differs from the binder count");
    }
    if mentions_binders(s, t, 0, n, &mut HashMap::new()) {
        return Err("rec mentions an eta binder");
    }
    Ok(shift(s, t, 0, -i64::from(n), &mut HashMap::new()))
}

/// Whether `t`, under `depth` binders of its own, has a variable that points
/// at one of the `n` binders just outside it. Memoised per (node, depth), so a
/// shared term costs its distinct nodes, not its paths.
fn mentions_binders(s: &TermStore, t: Hash, depth: u32, n: u32, memo: &mut HashMap<(Hash, u32), bool>) -> bool {
    if let Some(&r) = memo.get(&(t, depth)) {
        return r;
    }
    let term = s.resolve(t);
    let r = match *term {
        Term::Var(i) => i >= depth && i - depth < n,
        Term::Abs(b) | Term::Rec(b) => mentions_binders(s, b, depth + 1, n, memo),
        _ => children(term).into_iter().any(|c| mentions_binders(s, c, depth, n, memo)),
    };
    memo.insert((t, depth), r);
    r
}

fn children(t: &Term) -> Vec<Hash> {
    match *t {
        Term::Var(_) | Term::Lit(_) => vec![],
        Term::Prim(_, a, b) | Term::App(a, b) => vec![a, b],
        Term::If(c, x, y) => vec![c, x, y],
        Term::Abs(b) | Term::Rec(b) => vec![b],
    }
}

/// Distinct nodes reachable from `h`. It stops counting once past
/// `MAX_NODES`, since callers only compare against that.
fn node_count(s: &TermStore, h: Hash) -> usize {
    let mut seen = HashSet::new();
    let mut stack = vec![h];
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            if seen.len() > MAX_NODES {
                break;
            }
            stack.extend(children(s.resolve(t)));
        }
    }
    seen.len()
}

/// `\w1 .. wn. h w1 .. wn` in a store of its own, the source the pipeline compiles for calls of `h` at `n` arguments
/// (the header's last paragraph). `None` when `h` is open: the new binders would capture its free variables, which
/// `check` cannot see. A closed `h` goes under the binders unshifted.
pub fn applied(store: &TermStore, h: Hash, n: usize) -> Option<(TermStore, Hash)> {
    if has_free_var(store, h, 0, &mut HashMap::new()) {
        return None;
    }
    let mut s = TermStore::new();
    let mut t = copy(store, &mut s, h, &mut HashMap::new());
    // `w1` is the outermost binder, `Var(n - 1)` under all `n`, and is applied first.
    for i in (0..n).rev() {
        let w = s.var(u32::try_from(i).ok()?);
        t = s.app(t, w);
    }
    for _ in 0..n {
        t = s.abs(t);
    }
    Some((s, t))
}

/// Whether `t`, under `depth` enclosing binders, has a variable those
/// binders don't bind. The checker's own walk, sharing nothing with the
/// specialiser's `has_free`.
fn has_free_var(s: &TermStore, t: Hash, depth: u32, memo: &mut HashMap<(Hash, u32), bool>) -> bool {
    if let Some(&r) = memo.get(&(t, depth)) {
        return r;
    }
    let term = s.resolve(t);
    let r = match *term {
        Term::Var(i) => i >= depth,
        Term::Abs(b) | Term::Rec(b) => has_free_var(s, b, depth + 1, memo),
        _ => children(term).into_iter().any(|c| has_free_var(s, c, depth, memo)),
    };
    memo.insert((t, depth), r);
    r
}

fn occurs(s: &TermStore, t: Hash, target: Hash) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![t];
    while let Some(u) = stack.pop() {
        if u == target {
            return true;
        }
        if seen.insert(u) {
            stack.extend(children(s.resolve(u)));
        }
    }
    false
}

/// Rebuilds `t` with `f` applied to each child. `f` also receives how many
/// binders the child sits under relative to `t`: 1 for an `Abs`/`Rec`
/// body, 0 otherwise.
fn rebuild(s: &mut TermStore, t: Term, mut f: impl FnMut(&mut TermStore, Hash, u32) -> Hash) -> Hash {
    let t = match t {
        Term::Var(_) | Term::Lit(_) => t,
        Term::Prim(op, a, b) => {
            let a = f(s, a, 0);
            Term::Prim(op, a, f(s, b, 0))
        }
        Term::If(c, x, y) => {
            let c = f(s, c, 0);
            let x = f(s, x, 0);
            Term::If(c, x, f(s, y, 0))
        }
        Term::Abs(b) => Term::Abs(f(s, b, 1)),
        Term::App(g, a) => {
            let g = f(s, g, 0);
            Term::App(g, f(s, a, 0))
        }
        Term::Rec(b) => Term::Rec(f(s, b, 1)),
    };
    s.intern(t)
}

/// Copies `h` and everything it reaches into `to`. Hashes are content
/// hashes, so every node keeps its hash.
fn copy(from: &TermStore, to: &mut TermStore, h: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash {
    if let Some(&c) = memo.get(&h) {
        return c;
    }
    let c = rebuild(to, from.resolve(h).clone(), |to, child, _| copy(from, to, child, memo));
    memo.insert(h, c);
    c
}

/// Adds `d` to every variable of `t` with index `>= cutoff`, i.e. every
/// variable free relative to `cutoff` enclosing binders.
fn shift(s: &mut TermStore, t: Hash, cutoff: u32, d: i64, memo: &mut HashMap<(Hash, u32), Hash>) -> Hash {
    if let Some(&r) = memo.get(&(t, cutoff)) {
        return r;
    }
    let term = s.resolve(t).clone();
    let r = match term {
        Term::Var(i) if i >= cutoff => {
            let j = u32::try_from(i64::from(i) + d).expect("a downward shift reached a negative index, so beta left the substituted variable behind");
            s.var(j)
        }
        other => rebuild(s, other, |s, c, bind| shift(s, c, cutoff + bind, d, memo)),
    };
    memo.insert((t, cutoff), r);
    r
}

/// `t[j := v shifted up by j]` (TAPL's `[j ↦ s]t`, with the shift of `s`
/// applied lazily at each hit and cached per depth in `v_at`).
fn subst(s: &mut TermStore, t: Hash, j: u32, v: Hash, memo: &mut HashMap<(Hash, u32), Hash>, v_at: &mut HashMap<u32, Hash>) -> Hash {
    if let Some(&r) = memo.get(&(t, j)) {
        return r;
    }
    let term = s.resolve(t).clone();
    let r = match term {
        Term::Var(i) if i == j => match v_at.get(&j) {
            Some(&r) => r,
            None => {
                let r = shift(s, v, 0, i64::from(j), &mut HashMap::new());
                v_at.insert(j, r);
                r
            }
        },
        other => rebuild(s, other, |s, c, bind| subst(s, c, j + bind, v, memo, v_at)),
    };
    memo.insert((t, j), r);
    r
}

/// The βv contraction of `App(Abs(body), a)`:
/// `↑⁻¹([0 ↦ ↑¹a] body)` (Pierce, TAPL §6.3).
fn beta(s: &mut TermStore, body: Hash, a: Hash) -> Hash {
    let a_up = shift(s, a, 0, 1, &mut HashMap::new());
    let substituted = subst(s, body, 0, a_up, &mut HashMap::new(), &mut HashMap::new());
    shift(s, substituted, 0, -1, &mut HashMap::new())
}

/// `t` with every occurrence of `target` replaced by `with`, in one pass.
/// The replacement is context-free: an equal subterm has the same free
/// variables wherever it occurs.
fn replace_all(s: &mut TermStore, t: Hash, target: Hash, with: Hash, memo: &mut HashMap<Hash, Hash>) -> Hash {
    if t == target {
        return with;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let term = s.resolve(t).clone();
    let r = rebuild(s, term, |s, c, _| replace_all(s, c, target, with, memo));
    memo.insert(t, r);
    r
}

#[cfg(test)]
mod tests;
