//! The containment check's tracer: an interpreter that records every closure call a run makes, and the check that each
//! call entered a member of its site's class in the gate's reading (`gate/reach.rs#closures`).
//!
//! Why: since stage 2 the compiler and the gate share one reading of which lambdas a closure call site can reach, and the
//! per-site classes become the wasm dispatch tables. A class that is too small has no differential left: the gate would
//! accept and the code would trap where the interpreter has a value. This asks the interpreter instead.
//!
//! Independence. Nothing here reads `reach.rs`'s internals or `jit::shape`: the term is expanded into this file's own
//! tree (`Builder`: its own peel, its own application spine, its own self-call rule), the lambda occurrences and the
//! call sites are numbered by this file's own walk, and the tree is run by this file's own curried evaluator (the
//! semantics of `lang::eval`, re-written over the tree). What is shared: `TermStore::resolve` and `Term` (the term
//! language itself) and `PrimOp::value` (an operator's value), none of which says anything about closures.
//!
//! Counts and forms. The reading gives each closure value a parameter count (a lambda of a chain of `c` takes
//! `c` parameters and returns the rest of the chain) and each call site a form (one call of all its arguments, or one
//! argument at a time). This file does not read either from the reading: it derives them from its own runs.
//! * Pass A runs the finest tree (every lambda used as a value takes one parameter) and records, at each call through a
//!   head, the lambda occurrence entered (a path of child indices, stable under any splitting of a chain), how many
//!   arguments the site gave it and whether it is the first hop (`Obs`).
//! * `derive` gives an occurrence the count `e` when every first-hop entry gave it exactly `e` arguments (`2 <= e <= chain`),
//!   and 1 otherwise or when a site read one argument at a time enters it at a later hop; it iterates to a fixpoint.
//! * Pass B rebuilds the tree with those counts, and a site is flat when a lambda it entered has two or more parameters
//!   (`Tracer::set_forms`). An occurrence or site no run reached takes the reading's count or form, which only numbers
//!   code no call enters; the counts of both are reported (`Checked`). A reading count below the derived one is accepted
//!   (finer, conservative); above it, or any other difference, is an `Err` from `cross_check`.
//! * Pass B's runs check the width itself, independent of both: a flat site must enter a closure of exactly its argument
//!   count and a one-argument-at-a-time site one of a single parameter (`Checked::width_violations`).
//!
//! The mapping. A dynamic call is `(owner, ordinal, callee)`: the position of the lambda whose body made the call, the
//! call's number in that owner's emission order, and the position of the lambda it entered. Positions are the reading's
//! numbering (`Positions`): the lambda occurrences in breadth-first order, each owner's in the order its body meets them
//! (a known call's root before its arguments), the entry last. The ordinals are the reading's emission order: arguments
//! first, then, flat, one number for the whole call, or, nested (every closure value of one argument), one per argument
//! right after it. The tree has one node per occurrence, not per hash, so two occurrences of one lambda term (hash-consing)
//! stay apart. The walk is `Tracer::cross_check`ed against the `Reach` it is compared with: the parameter count and term
//! of every position, the set of lambdas used as values, the known calls, every owner's occurrences, and each owner's call
//! forms and widths.
//!
//! What could make the mapping wrong, and what stops it: (1) the two walks number differently: any difference in count,
//! width, form, term, value set, known calls or occurrence order is an `Err` before a single run; (2) the walks number the
//! sites of one owner in different orders but the same widths and forms: NOT detected (a swap of two same-width sites of
//! one owner reads as a violation or hides one); (3) the evaluator here differs from `lang::eval`: each completed run's
//! result is compared with `apply_term`'s, error kinds included.
//!
//! Limits: a run covers the corpus term and the argument tuples it is given, to a step bound (a run past it keeps the
//! calls it made, which are still real calls); the arguments are integers, so a branch a term takes only on another
//! argument is not entered (`inputs` adds the term's own literals, which are the guards most terms test).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use tatic_kernel::grow;

use crate::gate::reach::Reach;
use crate::lang::eval::{apply_term, EvalError};
use crate::lang::term::{Hash, PrimOp, Term, TermStore};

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
    /// A call; `site` is its index in `Tracer::sites` when it goes through a closure (a variable head, or the arguments a
    /// known head leaves over).
    Call { head: Head, args: Vec<Node>, site: Option<usize> },
}

enum Head {
    Var(u32),
    /// A literal lambda in function position: its arena index (its arity is `m`, the arguments it takes before the call
    /// goes through a head).
    Known(usize),
}

/// One lambda occurrence. Arena index 0 is the entry, then the occurrences in the order they were met.
struct Lam {
    /// The parameters it takes (a count of its chain, or the whole chain).
    arity: usize,
    /// The whole chain of Abs from this occurrence.
    chain: usize,
    is_rec: bool,
    term: Hash,
    /// The occurrence's path (see `step`).
    path: u64,
    body_term: Hash,
    body_path: u64,
    body: Option<Node>,
    /// The occurrences its body meets, in order.
    kids: Vec<usize>,
    /// The known calls' roots among them.
    known: Vec<usize>,
    /// Used as a closure value somewhere.
    valued: bool,
    /// The sites its body makes, in the walk's order (a known call's after its first `m` arguments' sites).
    order: Vec<usize>,
    /// The width of each `call_indirect` its code makes, in emission order (set by `number`).
    emit: Vec<usize>,
}

/// One closure call site of the tree.
struct SiteInfo {
    owner: usize,
    /// Its place in the owner's `order`.
    idx: usize,
    /// The path of the call's outermost application.
    key: u64,
    /// Arguments taken before the call goes through a head (a known head's parameters).
    m: usize,
    n: usize,
    /// Read one argument at a time (set by `set_forms`).
    nested: bool,
    /// The emission number of each hop's `call_indirect` when nested, of the whole call when flat.
    hop: Vec<usize>,
    done: usize,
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

/// What a pass-A run saw at one hop of a call through a head: the occurrence entered and how many arguments the site gave.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Obs {
    site: u64,
    first: bool,
    e: usize,
    occ: u64,
    rec: bool,
    chain: usize,
}

/// The parameter count of each lambda occurrence (by path) the runs derived.
#[derive(Default)]
pub(crate) struct Plan {
    counts: HashMap<u64, usize>,
}

pub(crate) struct Tracer {
    lams: Vec<Lam>,
    sites: Vec<SiteInfo>,
}

/// A child's path: a fingerprint of the child indices from the entry, the same for any splitting of a lambda chain.
fn step(p: u64, i: u64) -> u64 {
    (p ^ (i + 0x9E37)).wrapping_mul(0x0000_0100_0000_01b3).rotate_left(7) ^ 0xA5A5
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

/// The lambda a function's body met so far.
struct Cx {
    owner: usize,
    arity: usize,
    is_rec: bool,
    kids: Vec<usize>,
    known: Vec<usize>,
    order: Vec<usize>,
}

struct Builder<'a> {
    store: &'a TermStore,
    lams: Vec<Lam>,
    sites: Vec<SiteInfo>,
    budget: usize,
    plan: &'a Plan,
    fallback: Option<&'a Reach>,
}

impl Builder<'_> {
    /// A lambda occurrence of `h` at `path`, taking `count` parameters (`None`: its whole chain).
    fn lam(&mut self, cx: &mut Cx, h: Hash, valued: bool, count: Option<usize>, path: u64) -> Result<usize, Unbuilt> {
        let (chain, whole_body, is_rec) = peel(self.store, h).ok_or(Unbuilt::Outside)?;
        let (arity, body_term, body_path) = match count {
            Some(c) if !is_rec => {
                (1..=chain).contains(&c).then_some(()).ok_or(Unbuilt::Outside)?;
                let (mut cur, mut p) = (h, path);
                for _ in 0..c {
                    let Term::Abs(b) = self.store.resolve(cur) else { return Err(Unbuilt::Outside) };
                    (cur, p) = (*b, step(p, 0));
                }
                (c, cur, p)
            }
            _ => {
                let mut p = path;
                for _ in 0..chain + usize::from(is_rec) {
                    p = step(p, 0);
                }
                (chain, whole_body, p)
            }
        };
        let idx = self.lams.len();
        self.lams.push(Lam {
            arity,
            chain,
            is_rec,
            term: h,
            path,
            body_term,
            body_path,
            body: None,
            kids: vec![],
            known: vec![],
            valued,
            order: vec![],
            emit: vec![],
        });
        cx.kids.push(idx);
        Ok(idx)
    }

    /// The count of the valued lambda occurrence about to be made at `path`, of a chain of `chain`: the runs' count, unless
    /// the reading's is smaller (a finer grouping), and the reading's where no run reached it.
    fn pick(&self, chain: usize, path: u64) -> usize {
        let reading = self.fallback.and_then(|r| r.positions.counts.get(self.lams.len().wrapping_sub(1)).copied());
        let c = match (self.plan.counts.get(&path).copied(), reading) {
            (Some(d), Some(r)) if (1..d).contains(&r) => r,
            (Some(d), _) => d,
            (None, Some(r)) => r,
            (None, None) => 1,
        };
        c.clamp(1, chain)
    }

    fn node(&mut self, cx: &mut Cx, h: Hash, p: u64) -> Result<Node, Unbuilt> {
        self.budget = self.budget.checked_sub(1).ok_or(Unbuilt::TooLarge)?;
        grow(|| {
            let store = self.store;
            Ok(match store.resolve(h) {
                Term::Var(i) => Node::Var(*i),
                Term::Lit(n) => Node::Lit(*n),
                Term::Prim(op, a, b) => {
                    let a = self.node(cx, *a, step(p, 0))?;
                    Node::Prim(*op, Box::new(a), Box::new(self.node(cx, *b, step(p, 1))?))
                }
                Term::If(c, t, e) => {
                    let c = self.node(cx, *c, step(p, 0))?;
                    let t = self.node(cx, *t, step(p, 1))?;
                    Node::If(Box::new(c), Box::new(t), Box::new(self.node(cx, *e, step(p, 2))?))
                }
                Term::Abs(_) | Term::Rec(_) => {
                    let (chain, _, is_rec) = peel(store, h).ok_or(Unbuilt::Outside)?;
                    (chain > 0).then_some(()).ok_or(Unbuilt::Outside)?;
                    let count = if is_rec { None } else { Some(self.pick(chain, p)) };
                    Node::Value(self.lam(cx, h, true, count, p)?)
                }
                Term::App(..) => {
                    let (root, args) = spine(store, h);
                    let n = args.len();
                    // the application node at depth i of the spine and the path of the argument it holds
                    let mut at = vec![];
                    let mut q = p;
                    for _ in 0..n {
                        at.push(q);
                        q = step(q, 0);
                    }
                    let (root_path, arg_path) = (q, |j: usize| step(at[n - 1 - j], 1));
                    let arg_paths: Vec<u64> = (0..n).map(arg_path).collect();
                    if cx.is_rec && n == cx.arity && matches!(store.resolve(root), Term::Var(i) if *i as usize == cx.arity) {
                        let args = args.into_iter().enumerate().map(|(j, a)| self.node(cx, a, arg_paths[j])).collect::<Result<Vec<_>, _>>()?;
                        return Ok(Node::SelfCall(args));
                    }
                    let (head, m) = match store.resolve(root) {
                        Term::Var(i) => (Head::Var(*i), 0),
                        Term::Abs(_) | Term::Rec(_) => {
                            let (chain, _, is_rec) = peel(store, root).filter(|p| p.0 > 0).ok_or(Unbuilt::Outside)?;
                            let m = if is_rec {
                                (n >= chain).then_some(chain).ok_or(Unbuilt::Outside)?
                            } else {
                                chain.min(n)
                            };
                            let k = self.lam(cx, root, false, (!is_rec).then_some(m), root_path)?;
                            cx.known.push(k);
                            (Head::Known(k), m)
                        }
                        _ => return Err(Unbuilt::Outside),
                    };
                    let through = matches!(head, Head::Var(_)) || n > m;
                    let mut site = None;
                    let mut nodes = vec![];
                    for (j, &a) in args.iter().enumerate() {
                        if through && site.is_none() && j >= m {
                            // the walk numbers a call after the sites of the arguments a known head takes
                            let s = self.sites.len();
                            self.sites.push(SiteInfo { owner: cx.owner, idx: cx.order.len(), key: p, m, n, nested: true, hop: vec![0; n], done: 0 });
                            cx.order.push(s);
                            site = Some(s);
                        }
                        nodes.push(self.node(cx, a, arg_paths[j])?);
                    }
                    Node::Call { head, args: nodes, site }
                }
            })
        })
    }
}

/// Numbers the `call_indirect`s of one owner's body in the reading's emission order: arguments first, then each hop right
/// after its argument (nested) or one for the whole call (flat).
fn number(sites: &mut [SiteInfo], emit: &mut Vec<usize>, n: &Node) {
    match n {
        Node::Var(_) | Node::Lit(_) | Node::Value(_) => {}
        Node::Prim(_, a, b) => {
            number(sites, emit, a);
            number(sites, emit, b);
        }
        Node::If(c, t, e) => {
            number(sites, emit, c);
            number(sites, emit, t);
            number(sites, emit, e);
        }
        Node::SelfCall(args) => args.iter().for_each(|a| number(sites, emit, a)),
        Node::Call { args, site, .. } => {
            for (j, a) in args.iter().enumerate() {
                number(sites, emit, a);
                if let Some(s) = *site {
                    if sites[s].nested && j >= sites[s].m {
                        sites[s].hop[j] = emit.len();
                        emit.push(2);
                    }
                }
            }
            if let Some(s) = *site {
                if !sites[s].nested {
                    sites[s].done = emit.len();
                    emit.push(sites[s].n - sites[s].m + 1);
                }
            }
        }
    }
}

impl Tracer {
    /// The tree of the module `entry` compiles to, at most `budget` nodes (a term is expanded as a tree). Valued
    /// lambdas take `plan`'s counts (one parameter where it has none and there is no `fallback` reading).
    pub(crate) fn build(store: &TermStore, entry: Hash, budget: usize, plan: &Plan, fallback: Option<&Reach>) -> Result<Tracer, Unbuilt> {
        let mut b = Builder { store, lams: vec![], sites: vec![], budget, plan, fallback };
        let mut root = Cx { owner: 0, arity: 0, is_rec: false, kids: vec![], known: vec![], order: vec![] };
        b.lam(&mut root, entry, false, None, 0)?;
        let mut i = 0;
        while i < b.lams.len() {
            let (arity, is_rec, body, path) = (b.lams[i].arity, b.lams[i].is_rec, b.lams[i].body_term, b.lams[i].body_path);
            let mut cx = Cx { owner: i, arity, is_rec, kids: vec![], known: vec![], order: vec![] };
            let node = b.node(&mut cx, body, path)?;
            let l = &mut b.lams[i];
            (l.body, l.kids, l.known, l.order) = (Some(node), cx.kids, cx.known, cx.order);
            i += 1;
        }
        let mut t = Tracer { lams: b.lams, sites: b.sites };
        t.renumber();
        Ok(t)
    }

    /// Numbers every owner's `call_indirect`s under the sites' current forms.
    fn renumber(&mut self) {
        for k in 0..self.lams.len() {
            let mut emit = vec![];
            let body = self.lams[k].body.take().expect("built");
            number(&mut self.sites, &mut emit, &body);
            self.lams[k].body = Some(body);
            self.lams[k].emit = emit;
        }
    }

    /// A site is read flat when a lambda a run entered at its first hop takes two or more parameters; one no run reached
    /// takes `reach`'s form.
    fn set_forms(&mut self, obs: &HashSet<Obs>, reach: &Reach) {
        let by_path: HashMap<u64, usize> = self.lams.iter().enumerate().map(|(k, l)| (l.path, k)).collect();
        let mut flat: HashMap<u64, bool> = HashMap::new();
        for o in obs.iter().filter(|o| o.first) {
            let g = by_path.get(&o.occ).is_some_and(|&k| self.lams[k].arity >= 2);
            *flat.entry(o.site).or_insert(false) |= g;
        }
        for s in 0..self.sites.len() {
            let (key, owner, idx) = (self.sites[s].key, self.sites[s].owner, self.sites[s].idx);
            if let Some(&f) = flat.get(&key) {
                self.sites[s].nested = !f;
            } else {
                let p = self.pos(owner);
                self.sites[s].nested = reach.nested.get(p).and_then(|o| o.get(idx)).copied().unwrap_or(true);
            }
        }
        self.renumber();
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
        want("position count", format!("{n}"), format!("{}", reach.positions.terms.len()))?;
        want("owner count", format!("{n}"), format!("{}", reach.sites.len()))?;
        let values: BTreeSet<usize> = (1..n).filter(|&k| self.lams[k].valued).map(|k| self.pos(k)).collect();
        want("lambdas used as values", format!("{values:?}"), format!("{:?}", reach.values))?;
        for k in 0..n {
            let (l, p) = (&self.lams[k], self.pos(k));
            want(&format!("term of position {p}"), format!("{:?}", Some(l.term)), format!("{:?}", reach.positions.terms[p]))?;
            want(&format!("parameter count of position {p}"), format!("{}", l.arity), format!("{}", reach.positions.counts[p]))?;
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
            let forms: Vec<bool> = l.order.iter().map(|&s| self.sites[s].nested).collect();
            want(&format!("call forms of owner {p}"), format!("{forms:?}"), format!("{:?}", reach.nested[p]))?;
            let read: Vec<usize> = reach.sites[p].iter().map(|d| d.width).collect();
            want(&format!("call widths of owner {p}"), format!("{:?}", l.emit), format!("{read:?}"))?;
        }
        Ok(())
    }

    /// Runs the entry on `args` (integers), at most `fuel` evaluation steps: the closure calls made, and the result if the
    /// run finished. `observe` also records what each hop entered (`Obs`).
    pub(crate) fn run(&self, args: &[i64], fuel: usize, observe: bool) -> Run {
        let mut r = Runner { t: self, fuel, depth: 0, calls: vec![], observe, obs: HashSet::new(), widths: vec![] };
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
        Run { calls: r.calls, result, obs: r.obs, widths: r.widths }
    }
}

/// What a run made.
pub(crate) struct Run {
    pub(crate) calls: Vec<Call>,
    /// The result when the run finished, `None` when it stopped at the step or depth bound.
    pub(crate) result: Option<Result<i64, EvalError>>,
    obs: HashSet<Obs>,
    /// Calls whose callee's parameter count is not the width the site's form gives: `(call, wanted, found)`.
    widths: Vec<(Call, usize, usize)>,
}

/// The counts of every valued occurrence the runs' calls say, and the demotions they force: an occurrence takes `e` when
/// every first-hop entry gave it `e` arguments (`2 <= e <= chain`), and 1 when entries disagree, when `e` is out of range,
/// or when a site read one argument at a time enters it at a later hop; demoting an occurrence can make a site nested,
/// which can demote another, so it repeats.
fn derive(obs: &HashSet<Obs>) -> Plan {
    let mut firsts: HashMap<u64, BTreeSet<usize>> = HashMap::new();
    let mut info: HashMap<u64, (usize, bool)> = HashMap::new();
    for o in obs {
        info.insert(o.occ, (o.chain, o.rec));
        if o.first {
            firsts.entry(o.occ).or_default().insert(o.e);
        }
    }
    let count = |occ: u64, demoted: &HashSet<u64>| -> Option<usize> {
        let &(chain, rec) = info.get(&occ)?;
        if rec {
            return Some(chain);
        }
        if demoted.contains(&occ) {
            return Some(1);
        }
        Some(match firsts.get(&occ) {
            Some(es) if es.len() == 1 => {
                let e = *es.iter().next().unwrap();
                if (2..=chain).contains(&e) { e } else { 1 }
            }
            _ => 1,
        })
    };
    let mut demoted: HashSet<u64> = HashSet::new();
    loop {
        let flat: HashSet<u64> = obs.iter().filter(|o| o.first && count(o.occ, &demoted).is_some_and(|c| c >= 2)).map(|o| o.site).collect();
        let more: Vec<u64> = obs
            .iter()
            .filter(|o| !o.first && !o.rec && !flat.contains(&o.site) && count(o.occ, &demoted).is_some_and(|c| c >= 2))
            .map(|o| o.occ)
            .collect();
        if more.is_empty() {
            break;
        }
        demoted.extend(more);
    }
    Plan { counts: info.iter().filter(|&(_, &(_, rec))| !rec).filter_map(|(&occ, _)| count(occ, &demoted).map(|c| (occ, c))).collect() }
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
    observe: bool,
    obs: HashSet<Obs>,
    widths: Vec<(Call, usize, usize)>,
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
                op.value(x, y).map(Value::Int).ok_or(Stop::Err(EvalError::DivisionError))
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
            Node::Call { head, args, site } => {
                let t = self.t;
                let (mut f, m) = match head {
                    Head::Var(i) => (lookup(env, *i)?, 0),
                    Head::Known(k) => (self.value(env, *k), t.lams[*k].arity),
                };
                for (j, a) in args.iter().enumerate() {
                    let a = self.ev(owner, env, a)?;
                    if let (Some(s), true) = (*site, j >= m) {
                        let si = &t.sites[s];
                        let entered = match &f {
                            Value::Clo(_, k, left) => Some((*k, *left == t.lams[*k].arity)),
                            Value::Rec(_, k) => Some((*k, true)),
                            Value::Int(_) => None,
                        };
                        if let Some((k, fresh)) = entered {
                            let l = &t.lams[k];
                            if self.observe && fresh {
                                self.obs.insert(Obs { site: si.key, first: j == m, e: si.n - si.m, occ: l.path, rec: l.is_rec, chain: l.chain });
                            }
                            if si.nested || j == m {
                                let ordinal = if si.nested { si.hop[j] } else { si.done };
                                let call = Call { owner: t.pos(owner), ordinal, callee: t.pos(k) };
                                self.calls.push(call);
                                let wanted = if si.nested { 1 } else { si.n - si.m };
                                if l.arity != wanted {
                                    self.widths.push((call, wanted, l.arity));
                                }
                            }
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
    /// A call whose callee's parameter count is not the width its site's form gives (flat: the arguments given; nested: one).
    pub(crate) width_violations: Vec<String>,
}

/// Runs `entry` on each argument tuple and checks every closure call it makes against `reach`'s class of its site. `Ok(None)`
/// when the term is too large to expand; `Err` when the tree and the reading number differently (`cross_check`), when it has
/// no tree though the reading took it, or when a finished run's result is not `lang::eval`'s.
pub(crate) fn check(store: &TermStore, entry: Hash, reach: &Reach, tuples: &[Vec<i64>], fuel: usize) -> Result<Option<Checked>, String> {
    let budget = 1 << 20;
    let a = match Tracer::build(store, entry, budget, &Plan::default(), None) {
        Ok(t) => t,
        Err(Unbuilt::TooLarge) => return Ok(None),
        Err(Unbuilt::Outside) => return Err("the reading took a term the tree does not".into()),
    };
    let mut obs = HashSet::new();
    for args in tuples {
        obs.extend(a.run(args, fuel, true).obs);
    }
    drop(a);
    let plan = derive(&obs);
    let mut t = match Tracer::build(store, entry, budget, &plan, Some(reach)) {
        Ok(t) => t,
        Err(Unbuilt::TooLarge) => return Ok(None),
        Err(Unbuilt::Outside) => return Err("the reading took a term the tree does not".into()),
    };
    t.set_forms(&obs, reach);
    t.cross_check(reach)?;
    let mut out = Checked::default();
    for args in tuples {
        let run = t.run(args, fuel, false);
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
        for (c, wanted, found) in run.widths.iter().collect::<BTreeSet<_>>() {
            out.width_violations.push(format!("args {args:?}: owner {} site {} entered {} which takes {found} parameters, the site's form calls with {wanted}", c.owner, c.ordinal, c.callee));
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

/// `base` and the literals the term itself holds (at most `extra` of them): the guards a term tests are among its literals,
/// so a branch behind `(eq v 777)` is entered on `777`.
pub(crate) fn inputs(store: &TermStore, entry: Hash, base: &[i64], extra: usize) -> Vec<i64> {
    let mut vals = base.to_vec();
    let (mut seen, mut stack) = (HashSet::new(), vec![entry]);
    while let Some(h) = stack.pop() {
        if !seen.insert(h) {
            continue;
        }
        match store.resolve(h) {
            Term::Lit(n) => {
                if !vals.contains(n) && vals.len() < base.len() + extra {
                    vals.push(*n);
                }
            }
            Term::Var(_) => {}
            Term::Prim(_, a, b) | Term::App(a, b) => stack.extend([*b, *a]),
            Term::If(c, t, e) => stack.extend([*e, *t, *c]),
            Term::Abs(b) | Term::Rec(b) => stack.push(*b),
        }
    }
    vals
}
