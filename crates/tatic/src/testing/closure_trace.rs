//! The containment check's tracer: an interpreter that records every closure call a run makes, and the check that each
//! call entered a member of its site's class in the gate's reading (`proof/gate/reach.rs#closures`).
//!
//! Why: since stage 2 the compiler and the gate share one reading of which lambdas a closure call site can reach, and the
//! per-site classes become the wasm dispatch tables. A class that is too small has no differential left: the gate would
//! accept and the code would trap where the interpreter has a value. This asks the interpreter instead.
//!
//! Independence. Nothing here reads `reach.rs`'s internals or `jit::shape`: the term is expanded into this file's own
//! tree (`Tracer::build`: its own peel, its own application spine, its own self-call rule), the lambda occurrences and the
//! call sites are numbered by this file's own walk, and the tree is run by this file's own curried evaluator (the
//! semantics of `lang::eval`, re-written over the tree). What is shared: `TermStore::resolve` and `Term` (the term
//! language itself) and `PrimOp::row` (an operator's value), none of which says anything about closures.
//!
//! The mapping. A dynamic call is `(owner, ordinal, callee)`: the position of the lambda whose body made the call, the
//! call's number in that owner's emission order, and the position of the lambda it entered. Positions are the reading's
//! numbering (`Positions`): the lambda occurrences in breadth-first order, each owner's in the order its body meets them
//! (a known call's root before its arguments), the entry last. The ordinals are the reading's emission order: arguments
//! first, then, flat, one number for the whole call, or, nested (every closure value of one argument), one per argument
//! right after it. The tree has one node per occurrence, not per hash, so two occurrences of one lambda term (hash-consing)
//! stay apart. The walk is `Tracer::cross_check`ed against the `Reach` it is compared with: the mode, the set of lambdas
//! used as values, the known calls, every position's term, every owner's occurrences, and each owner's site count and widths.
//!
//! What could make the mapping wrong, and what stops it: (1) the two walks number differently: any difference in count,
//! width, term, value set, known calls or occurrence order is an `Err` before a single run; (2) the walks number the sites
//! of one owner in different orders but the same widths: NOT detected (a swap of two same-width sites of one owner
//! reads as a violation or hides one); (3) the evaluator here differs from `lang::eval`: each completed run's result is
//! compared with `apply_term`'s, error kinds included.
//!
//! Limits: a run covers the corpus term and the argument tuples it is given, to a step bound (a run past it keeps the
//! calls it made, which are still real calls); the arguments are integers, so a branch a term takes only on another
//! argument is not entered.

use std::collections::BTreeSet;
use std::rc::Rc;

use tatic_kernel::grow;

use crate::lang::eval::{apply_term, EvalError};
use crate::lang::term::{Hash, PrimOp, Term, TermStore};
use crate::proof::gate::reach::Reach;

/// What this file's walk makes of a term.
enum Node {
    Var(u32),
    Lit(i64),
    Prim(PrimOp, Box<Node>, Box<Node>),
    If(Box<Node>, Box<Node>, Box<Node>),
    /// A lambda used as a value: its arena index.
    Value(usize),
    /// `self a1 .. an` with exactly the function's arity of arguments.
    SelfCall(Vec<Node>),
    Call { head: Head, args: Vec<Node>, hop: Vec<usize>, done: usize },
}

enum Head {
    Var(u32),
    /// A literal lambda in function position: its arena index (its arity is `m`, the arguments it takes before the call
    /// goes through a head).
    Known(usize),
}

/// One lambda occurrence. Arena index 0 is the entry, then the occurrences in the order they were met.
struct Lam {
    arity: usize,
    is_rec: bool,
    term: Hash,
    body_term: Hash,
    body: Option<Node>,
    /// The occurrences its body meets, in order.
    kids: Vec<usize>,
    /// The known calls' roots among them.
    known: Vec<usize>,
    /// Used as a closure value somewhere.
    valued: bool,
    /// The width of each call's class when read flat, in emission order; and how many calls there are nested (width 2).
    flat: Vec<usize>,
    nested: usize,
}

/// Why a term has no tree.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Unbuilt {
    /// A shape the reading does not take either (a literal head that is no lambda, a call with too few arguments, ...).
    Outside,
    /// More nodes than the budget.
    TooLarge,
}

/// A closure call the run made.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Call {
    pub(crate) owner: usize,
    pub(crate) ordinal: usize,
    pub(crate) callee: usize,
}

pub(crate) struct Tracer {
    lams: Vec<Lam>,
    /// Every lambda used as a value takes one argument: calls are read one argument at a time.
    nest: bool,
}

/// This file's own peel: `(arity, body, is_rec)`; a `rec` needs at least one parameter.
fn peel(store: &TermStore, h: Hash) -> Option<(usize, Hash, bool)> {
    let (mut cur, is_rec) = match store.resolve(h) {
        Term::Rec(inner) => (*inner, true),
        _ => (h, false),
    };
    let mut k = 0;
    while let Term::Abs(b) = store.resolve(cur) {
        k += 1;
        cur = *b;
    }
    (!is_rec || k > 0).then_some((k, cur, is_rec))
}

/// An application chain as its head and its arguments in order.
fn spine(store: &TermStore, mut h: Hash) -> (Hash, Vec<Hash>) {
    let mut args = vec![];
    while let Term::App(f, a) = store.resolve(h) {
        args.push(*a);
        h = *f;
    }
    args.reverse();
    (h, args)
}

/// The lambda a function's body met so far, and the number of calls it has emitted.
struct Cx {
    arity: usize,
    is_rec: bool,
    kids: Vec<usize>,
    known: Vec<usize>,
    flat: Vec<usize>,
    nested: usize,
}

struct Builder<'a> {
    store: &'a TermStore,
    lams: Vec<Lam>,
    budget: usize,
}

impl Builder<'_> {
    fn lam(&mut self, cx: &mut Cx, h: Hash, valued: bool) -> Result<usize, Unbuilt> {
        let (arity, body_term, is_rec) = peel(self.store, h).ok_or(Unbuilt::Outside)?;
        let idx = self.lams.len();
        self.lams.push(Lam {
            arity,
            is_rec,
            term: h,
            body_term,
            body: None,
            kids: vec![],
            known: vec![],
            valued,
            flat: vec![],
            nested: 0,
        });
        cx.kids.push(idx);
        Ok(idx)
    }

    fn node(&mut self, cx: &mut Cx, h: Hash) -> Result<Node, Unbuilt> {
        self.budget = self.budget.checked_sub(1).ok_or(Unbuilt::TooLarge)?;
        grow(|| {
            let store = self.store;
            Ok(match store.resolve(h) {
                Term::Var(i) => Node::Var(*i),
                Term::Lit(n) => Node::Lit(*n),
                Term::Prim(op, a, b) => {
                    let a = self.node(cx, *a)?;
                    Node::Prim(*op, Box::new(a), Box::new(self.node(cx, *b)?))
                }
                Term::If(c, t, e) => {
                    let c = self.node(cx, *c)?;
                    let t = self.node(cx, *t)?;
                    Node::If(Box::new(c), Box::new(t), Box::new(self.node(cx, *e)?))
                }
                Term::Abs(_) | Term::Rec(_) => {
                    let (arity, _, _) = peel(store, h).ok_or(Unbuilt::Outside)?;
                    (arity > 0).then_some(()).ok_or(Unbuilt::Outside)?;
                    Node::Value(self.lam(cx, h, true)?)
                }
                Term::App(..) => {
                    let (root, args) = spine(store, h);
                    if cx.is_rec && args.len() == cx.arity && matches!(store.resolve(root), Term::Var(i) if *i as usize == cx.arity) {
                        let args = args.into_iter().map(|a| self.node(cx, a)).collect::<Result<Vec<_>, _>>()?;
                        return Ok(Node::SelfCall(args));
                    }
                    let (head, m) = match store.resolve(root) {
                        Term::Var(i) => (Head::Var(*i), 0),
                        Term::Abs(_) | Term::Rec(_) => {
                            let (m, _, _) = peel(store, root).filter(|p| p.0 > 0).ok_or(Unbuilt::Outside)?;
                            (args.len() >= m).then_some(()).ok_or(Unbuilt::Outside)?;
                            let k = self.lam(cx, root, false)?;
                            cx.known.push(k);
                            (Head::Known(k), m)
                        }
                        _ => return Err(Unbuilt::Outside),
                    };
                    let (mut nodes, mut hop) = (vec![], vec![]);
                    for (j, &a) in args.iter().enumerate() {
                        nodes.push(self.node(cx, a)?);
                        hop.push(if j >= m {
                            cx.nested += 1;
                            cx.nested - 1
                        } else {
                            0
                        });
                    }
                    let done = cx.flat.len();
                    if args.len() > m {
                        cx.flat.push(args.len() - m + 1);
                    }
                    Node::Call { head, args: nodes, hop, done }
                }
            })
        })
    }
}

impl Tracer {
    /// The tree of the module `entry` compiles to, at most `budget` nodes (a term is expanded as a tree).
    pub(crate) fn build(store: &TermStore, entry: Hash, budget: usize) -> Result<Tracer, Unbuilt> {
        let mut b = Builder { store, lams: vec![], budget };
        let mut root = Cx { arity: 0, is_rec: false, kids: vec![], known: vec![], flat: vec![], nested: 0 };
        b.lam(&mut root, entry, false)?;
        let mut i = 0;
        while i < b.lams.len() {
            let (arity, is_rec, body) = (b.lams[i].arity, b.lams[i].is_rec, b.lams[i].body_term);
            let mut cx = Cx { arity, is_rec, kids: vec![], known: vec![], flat: vec![], nested: 0 };
            let node = b.node(&mut cx, body)?;
            let l = &mut b.lams[i];
            (l.body, l.kids, l.known, l.flat, l.nested) = (Some(node), cx.kids, cx.known, cx.flat, cx.nested);
            i += 1;
        }
        let nest = b.lams.iter().filter(|l| l.valued).all(|l| l.arity == 1);
        Ok(Tracer { lams: b.lams, nest })
    }

    /// The reading's position of arena index `k`: the occurrences in breadth-first order, the entry last.
    fn pos(&self, k: usize) -> usize {
        if k == 0 {
            self.lams.len() - 1
        } else {
            k - 1
        }
    }

    /// This tree's numbering against `reach`'s: `Err` names the first difference (see the module doc, "The mapping").
    pub(crate) fn cross_check(&self, reach: &Reach) -> Result<(), String> {
        let n = self.lams.len();
        let want = |what: &str, a: String, b: String| (a == b).then_some(()).ok_or(format!("mapping: {what}: tree {a}, reading {b}"));
        want("mode (nested)", format!("{}", self.nest), format!("{}", reach.nest))?;
        want("position count", format!("{n}"), format!("{}", reach.positions.terms.len()))?;
        want("owner count", format!("{n}"), format!("{}", reach.sites.len()))?;
        let values: BTreeSet<usize> = (1..n).filter(|&k| self.lams[k].valued).map(|k| self.pos(k)).collect();
        want("lambdas used as values", format!("{values:?}"), format!("{:?}", reach.values))?;
        for k in 0..n {
            let (l, p) = (&self.lams[k], self.pos(k));
            want(&format!("term of position {p}"), format!("{:?}", Some(l.term)), format!("{:?}", reach.positions.terms[p]))?;
            for (ordinal, &kid) in l.kids.iter().enumerate() {
                want(
                    &format!("occurrence {ordinal} of owner {p}"),
                    format!("{:?}", Some(self.pos(kid))),
                    format!("{:?}", reach.positions.pos(p, ordinal)),
                )?;
            }
            want(&format!("occurrence count of owner {p}"), "None".into(), format!("{:?}", reach.positions.pos(p, l.kids.len())))?;
            let known: BTreeSet<usize> = l.known.iter().map(|&c| self.pos(c)).collect();
            want(&format!("known calls of owner {p}"), format!("{known:?}"), format!("{:?}", reach.calls[p]))?;
            let widths: Vec<usize> = if self.nest { vec![2; l.nested] } else { l.flat.clone() };
            let read: Vec<usize> = reach.sites[p].iter().map(|d| d.width).collect();
            want(&format!("call widths of owner {p}"), format!("{widths:?}"), format!("{read:?}"))?;
        }
        Ok(())
    }

    /// Runs the entry on `args` (integers), at most `fuel` evaluation steps: the closure calls made, and the result if the
    /// run finished.
    pub(crate) fn run(&self, args: &[i64], fuel: usize) -> Run {
        let mut r = Runner { t: self, fuel, depth: 0, calls: vec![] };
        let out = (|| {
            let entry = &self.lams[0];
            let mut v = if entry.arity == 0 && !entry.is_rec { r.ev(0, &None, entry.body.as_ref().expect("built"))? } else { r.value(&None, 0) };
            for &a in args {
                v = r.apply(v, Value::Int(a))?;
            }
            match v {
                Value::Int(n) => Ok(n),
                _ => Err(Stop::Err(EvalError::TypeError)),
            }
        })();
        let result = match out {
            Ok(n) => Some(Ok(n)),
            Err(Stop::Err(e)) => Some(Err(e)),
            Err(Stop::Bound) => None,
        };
        Run { calls: r.calls, result }
    }
}

/// What a run made.
pub(crate) struct Run {
    pub(crate) calls: Vec<Call>,
    /// The result when the run finished, `None` when it stopped at the step or depth bound.
    pub(crate) result: Option<Result<i64, EvalError>>,
}

#[derive(Clone)]
enum Value {
    Int(i64),
    /// An environment, a lambda (arena index) and how many of its parameters are still to come.
    Clo(Env, usize, usize),
    Rec(Env, usize),
}

#[derive(Clone)]
struct Cell(Value, Env);

type Env = Option<Rc<Cell>>;

enum Stop {
    Err(EvalError),
    /// The step or depth bound.
    Bound,
}

/// The deepest nesting of calls a run follows (a loop here is a recursion, unlike `lang::eval`'s).
const MAX_DEPTH: usize = 20_000;

struct Runner<'a> {
    t: &'a Tracer,
    fuel: usize,
    depth: usize,
    calls: Vec<Call>,
}

fn lookup(env: &Env, mut i: u32) -> Result<Value, Stop> {
    let mut cur = env;
    loop {
        let Some(rc) = cur else { return Err(Stop::Err(EvalError::UnboundVariable)) };
        if i == 0 {
            return Ok(rc.0.clone());
        }
        i -= 1;
        cur = &rc.1;
    }
}

impl Runner<'_> {
    fn value(&self, env: &Env, k: usize) -> Value {
        let l = &self.t.lams[k];
        if l.is_rec { Value::Rec(env.clone(), k) } else { Value::Clo(env.clone(), k, l.arity) }
    }

    fn ev(&mut self, owner: usize, env: &Env, n: &Node) -> Result<Value, Stop> {
        self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Bound)?;
        (self.depth < MAX_DEPTH).then_some(()).ok_or(Stop::Bound)?;
        self.depth += 1;
        let out = grow(|| self.ev_node(owner, env, n));
        self.depth -= 1;
        out
    }

    fn int(&mut self, owner: usize, env: &Env, n: &Node) -> Result<i64, Stop> {
        match self.ev(owner, env, n)? {
            Value::Int(x) => Ok(x),
            _ => Err(Stop::Err(EvalError::TypeError)),
        }
    }

    fn ev_node(&mut self, owner: usize, env: &Env, n: &Node) -> Result<Value, Stop> {
        match n {
            Node::Var(i) => lookup(env, *i),
            Node::Lit(x) => Ok(Value::Int(*x)),
            Node::Prim(op, a, b) => {
                let (a, b) = (self.ev(owner, env, a)?, self.ev(owner, env, b)?);
                let (Value::Int(x), Value::Int(y)) = (a, b) else { return Err(Stop::Err(EvalError::TypeError)) };
                op.row().value.expect("a 2-to-1 row has a value")(64, x, y).map(Value::Int).ok_or(Stop::Err(EvalError::DivisionError))
            }
            Node::If(c, t, e) => {
                let c = self.int(owner, env, c)?;
                self.ev(owner, env, if c != 0 { t } else { e })
            }
            Node::Value(k) => Ok(self.value(env, *k)),
            Node::SelfCall(args) => {
                let mut f = lookup(env, self.t.lams[owner].arity as u32)?;
                for a in args {
                    let a = self.ev(owner, env, a)?;
                    f = self.apply(f, a)?;
                }
                Ok(f)
            }
            Node::Call { head, args, hop, done } => {
                let (mut f, m) = match head {
                    Head::Var(i) => (lookup(env, *i)?, 0),
                    Head::Known(k) => (self.value(env, *k), self.t.lams[*k].arity),
                };
                for (j, a) in args.iter().enumerate() {
                    let a = self.ev(owner, env, a)?;
                    let ordinal = if self.t.nest { hop[j] } else { *done };
                    if j >= m && (self.t.nest || j == m) {
                        if let Value::Clo(_, k, _) | Value::Rec(_, k) = f {
                            self.calls.push(Call { owner: self.t.pos(owner), ordinal, callee: self.t.pos(k) });
                        }
                    }
                    f = self.apply(f, a)?;
                }
                Ok(f)
            }
        }
    }

    fn apply(&mut self, f: Value, a: Value) -> Result<Value, Stop> {
        match f {
            Value::Clo(env, k, left) => {
                let env = Some(Rc::new(Cell(a, env)));
                if left > 1 {
                    Ok(Value::Clo(env, k, left - 1))
                } else {
                    let body = self.t.lams[k].body.as_ref().expect("built");
                    self.ev(k, &env, body)
                }
            }
            Value::Rec(env, k) => {
                let me = Value::Rec(env.clone(), k);
                let ext = Some(Rc::new(Cell(me, env)));
                self.apply(Value::Clo(ext, k, self.t.lams[k].arity), a)
            }
            Value::Int(_) => Err(Stop::Err(EvalError::NotAFunction)),
        }
    }
}

/// A closure call that entered a lambda its site's class lacks.
#[derive(Debug)]
pub(crate) struct Violation {
    pub(crate) args: Vec<i64>,
    pub(crate) call: Call,
    pub(crate) class: Vec<usize>,
}

/// What `check` saw over one term.
#[derive(Debug, Default)]
pub(crate) struct Checked {
    pub(crate) runs: usize,
    /// Runs that finished inside the bound.
    pub(crate) finished: usize,
    /// Closure calls observed, over all runs.
    pub(crate) calls: usize,
    pub(crate) violations: Vec<Violation>,
}

/// Runs `entry` on each argument tuple and checks every closure call it makes against `reach`'s class of its site. `Ok(None)`
/// when the term is too large to expand; `Err` when the tree and the reading number differently (`cross_check`), when it has
/// no tree though the reading took it, or when a finished run's result is not `lang::eval`'s.
pub(crate) fn check(store: &TermStore, entry: Hash, reach: &Reach, tuples: &[Vec<i64>], fuel: usize) -> Result<Option<Checked>, String> {
    let t = match Tracer::build(store, entry, 1 << 20) {
        Ok(t) => t,
        Err(Unbuilt::TooLarge) => return Ok(None),
        Err(Unbuilt::Outside) => return Err("the reading took a term the tree does not".into()),
    };
    t.cross_check(reach)?;
    let mut out = Checked::default();
    for args in tuples {
        let run = t.run(args, fuel);
        out.runs += 1;
        out.calls += run.calls.len();
        if let Some(r) = &run.result {
            out.finished += 1;
            let want = apply_term(store, entry, args);
            if *r != want {
                return Err(format!("the tree's run on {args:?} gave {r:?}, lang::eval gave {want:?}"));
            }
        }
        for c in run.calls.iter().collect::<BTreeSet<_>>() {
            let class = &reach.sites[c.owner][c.ordinal].members;
            if !class.contains(&c.callee) {
                out.violations.push(Violation { args: args.clone(), call: *c, class: class.clone() });
            }
        }
    }
    Ok(Some(out))
}

/// The integer arguments a term of `k` parameters is run on: each of `vals` in every position, and for `k >= 2` the
/// pairs over the first two with the rest fixed at the middle value.
pub(crate) fn grid(k: usize, vals: &[i64]) -> Vec<Vec<i64>> {
    match k {
        0 => vec![vec![]],
        1 => vals.iter().map(|&v| vec![v]).collect(),
        _ => vals
            .iter()
            .flat_map(|&a| vals.iter().map(move |&b| (a, b)))
            .map(|(a, b)| {
                let mut t = vec![a, b];
                t.resize(k, vals[vals.len() / 2]);
                t
            })
            .collect(),
    }
}
