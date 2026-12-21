//! The scan (trusted, the first pass of `gate/reach.rs`): from syntax alone, how many parameters each closure value
//! written as a lambda takes.
//!
//! A closure value takes `n` parameters when every use of the parameter it is bound to calls it with `n` arguments, or
//! its whole chain when no use says anything. A *use node* is a lambda's parameter `k` or the value its body returns; its
//! value is in the flat lattice `TOP` (no use) > `n >= 2` > `1` (any other use, calls of different lengths, unknown),
//! ordered by `meet`. The scan gives each node its own uses' count (its atom) and the nodes it is passed on to (its
//! dependencies): an argument of a literal head (or of a self call) goes to that head's parameter, a body's value to its
//! result node, a saturated call's value to the call's context, an over-applied call's result meets the arguments left
//! over, a call short of the head's chain says `1` to the head's result (and, of a lambda head, hands its context to the
//! node of the rest of the chain, `part`, the closure value that call returns), and a lambda used as a value, whose callers
//! it does not see, meets `1` in all its nodes (and a lambda or `Rec` of one binder says `1` to the node it goes to).
//! `UseCounts::solve`
//! takes the greatest solution with a worklist (a node whose value moved lowers the nodes that depend on it), so a cycle
//! of passes-on (a `Rec` handing its parameters back swapped) keeps the meet of its atoms. Nodes are keyed by the
//! lambda's hash, so every occurrence of one lambda shares them (two calls of one head over-applied by different counts
//! both read `1`). What it does not follow reads `1`: the uses of the rest of a partly applied chain past the call's own
//! context, a closure bound to the variable
//! of an unknown head, the argument of an unknown head, the parameter of a lambda used as a value, a self call in the
//! entry.
//!
//! The counts are outside the reading's soundness argument: a count that does not fit a call fails the per-hop check
//! (`reach.rs#sites_agree`).

use std::collections::VecDeque;

use hashbrown::HashMap;

use super::Slots;
use super::WALK_STEPS;
use crate::jit::shape::{classify, ensure, peel, peel_abs, unwind_app_spine, Shape, Why};
use crate::lang::term::{Hash, Term, TermStore};

/// The scan's use counts (decided from syntax before the walk). A *use node* is a lambda's parameter `k` (`(h, k)`) or the
/// value its body returns (`(h, RESULT)`). Its value is how many arguments its uses call it with, in the flat lattice
/// `TOP` (no use says anything) > `n >= 2` (every use is a call of `n` arguments) > `1` (a use of another kind, calls of
/// different lengths, or unknown: one parameter), ordered by `meet`. A node's value is the meet of its own uses' counts
/// (`atom`) and the values of the nodes it is passed on to (`deps`); `solve` takes the greatest solution.
#[derive(Default)]
#[cfg_attr(test, derive(Clone))]
pub(super) struct UseCounts {
    pub(super) atom: Vec<usize>,
    pub(super) deps: Vec<Vec<usize>>,
    pub(super) val: Vec<usize>,
    ids: HashMap<(Hash, usize), usize>,
}

pub(super) const TOP: usize = usize::MAX;
pub(super) const RESULT: usize = usize::MAX - 1;
/// The use node key of what is left of a lambda's chain after a call of `n` arguments, `n` short of the chain: the
/// closure value that call returns.
pub(super) fn part(n: usize) -> usize {
    RESULT - n
}
/// What a use says when the scan cannot follow it: one parameter.
pub(super) const UNKNOWN: Ctx = Ctx::Count(1);

/// What the context of a node does with the value the node evaluates to.
#[derive(Clone, Copy)]
pub(super) enum Ctx {
    /// Calls it with this many arguments (`1`: any other use, or unknown).
    Count(usize),
    /// Passes it on to this use node (an argument of a known head, a body's result).
    Node(usize),
}

/// What a de Bruijn index of the scan's scope is bound to.
#[derive(Clone, Copy)]
pub(super) enum Binder {
    /// The parameter whose use node this is.
    Param(usize),
    /// The self binder of the `Rec` `h` of `n` parameters.
    SelfOf(Hash, usize),
    Other,
}

impl UseCounts {
    pub(super) fn node(&mut self, h: Hash, k: usize) -> usize {
        let n = self.val.len();
        let id = *self.ids.entry((h, k)).or_insert(n);
        if id == n {
            self.atom.push(TOP);
            self.deps.push(vec![]);
            self.val.push(TOP);
        }
        id
    }

    /// The lattice's meet.
    pub(super) fn meet(a: usize, b: usize) -> usize {
        match (a, b) {
            (TOP, x) | (x, TOP) => x,
            (a, b) if a == b => a,
            _ => 1,
        }
    }

    /// The node `n` is used as `ctx` says.
    pub(super) fn flow(&mut self, n: usize, ctx: Ctx) {
        match ctx {
            Ctx::Count(c) => self.atom[n] = Self::meet(self.atom[n], c),
            Ctx::Node(m) => self.deps[n].push(m),
        }
    }

    /// The greatest solution of `val[n] = meet(atom[n], val[d] for d in deps[n])`: start from the atoms and, from every
    /// node that says something (not `TOP`) and has nodes that depend on it, lower those to the meet with its value,
    /// queueing each node that moved (and has dependents). A value only goes down (`TOP`, a count, `1`), so a node is
    /// lowered and queued at most twice, and an edge is looked at once per time its source is popped:
    /// `3 * (nodes + edges)` steps at the most, whatever the order. A cycle of passes-on (a `Rec` handing a parameter to
    /// itself) keeps its atoms' meet. Building the reverse edges costs `nodes + edges`, each pop one and one per edge out
    /// of it, all against `WALK_STEPS` (`steps`): `Why::Steps` past it.
    pub(super) fn solve(&mut self, steps: &mut usize) -> Result<(), Why> {
        self.val.clone_from(&self.atom);
        let mut users = vec![vec![]; self.val.len()];
        for (n, ds) in self.deps.iter().enumerate() {
            for &d in ds {
                users[d].push(n);
            }
        }
        *steps += self.val.len() + users.iter().map(Vec::len).sum::<usize>();
        ensure(*steps <= WALK_STEPS, Why::Steps)?;
        let mut queue: VecDeque<usize> = (0..self.val.len()).filter(|&n| self.val[n] != TOP && !users[n].is_empty()).collect();
        while let Some(d) = queue.pop_front() {
            *steps += 1 + users[d].len();
            ensure(*steps <= WALK_STEPS, Why::Steps)?;
            for &n in &users[d] {
                let v = Self::meet(self.val[n], self.val[d]);
                if v != self.val[n] {
                    self.val[n] = v;
                    if !users[n].is_empty() {
                        queue.push_back(n);
                    }
                }
            }
        }
        Ok(())
    }

    /// What the uses of `(h, k)` say, once the scan is done and solved.
    pub(super) fn get(&mut self, h: Hash, k: usize) -> usize {
        let n = self.node(h, k);
        self.val[n]
    }
}

impl Slots<'_> {
    /// The scan (before the walk, from syntax alone): in the scope `env`, what the context `ctx` does with the value `h`
    /// evaluates to, and so what every parameter use inside `h` is. One pass over the term as a tree (charged against
    /// `WALK_STEPS`), one rule per position of a use:
    /// * a parameter called with `n` arguments: its node meets `n`; any other use (an operand, a condition, an argument of
    ///   an unknown head, a result no one applies) meets `1`;
    /// * a parameter passed as argument `j` of a known head (a literal lambda, or a self call), or returned from a body, or
    ///   standing for an `If`'s arm, takes that head's parameter `j`'s count, the body's result's, or the `If`'s own
    ///   context's: its node depends on that node (the closure it holds is used as that node's uses call it);
    /// * a call of a known head `g` of `m` parameters: its arguments go to `g`'s parameters, and its value to `g`'s result
    ///   node when saturated (`n == m`), or meets `n - m` when over-applied; `g`'s result node takes its context's count,
    ///   and meets `1` when the call is short of the chain (`n < m`), where the node of the rest of a lambda's chain (`part`) takes the context's count;
    /// * a lambda used as a value has callers the scan does not see: its parameters and result meet `1`; a lambda or `Rec` of one
    ///   binder that goes to a node can be read at one parameter only, so the node meets `1` and the other values it
    ///   holds are read at one too (a lambda of more binders, which can be read at fewer, says nothing: it would cost a
    ///   grouped call wherever part of its chain is called; a `Rec` of more binders says nothing either: no measured term
    ///   needs it).
    pub(super) fn scan(&mut self, h: Hash, ctx: Ctx, env: &mut Vec<Binder>) -> Result<(), Why> {
        self.charge()?;
        let store = self.store;
        tatic_kernel::grow(|| {
            match store.resolve(h) {
                Term::Lit(_) => {}
                Term::Var(i) => match binder(env, *i) {
                    Binder::Param(n) => self.uses.flow(n, ctx),
                    Binder::SelfOf(r, m) => self.unknown(r, m),
                    Binder::Other => {}
                },
                Term::Prim(_, a, b) => {
                    self.scan(*a, UNKNOWN, env)?;
                    self.scan(*b, UNKNOWN, env)?;
                }
                Term::If(c, t, e) => {
                    self.scan(*c, UNKNOWN, env)?;
                    self.scan(*t, ctx, env)?;
                    self.scan(*e, ctx, env)?;
                }
                Term::Abs(_) | Term::Rec(_) => {
                    let (m, ..) = peel(store, h).ok_or(Why::NoChain)?;
                    // a lambda or `Rec` of one binder can be read at one parameter only, and says so to the node it goes to
                    if let (Ctx::Node(n), 1) = (ctx, m) {
                        self.uses.flow(n, Ctx::Count(1));
                    }
                    self.unknown(h, m);
                    self.scan_lambda(h, env)?;
                }
                // the call's head by `classify` (no self call is asked for: the scope says which variable is one)
                Term::App(..) => match classify(store, h, 0, None) {
                    Shape::VarCall { var, args } => match binder(env, var) {
                        Binder::Param(n) => {
                            self.uses.flow(n, Ctx::Count(args.len()));
                            self.scan_args(None, &args, ctx, env)?;
                        }
                        Binder::SelfOf(r, m) => self.scan_args(Some((r, m)), &args, ctx, env)?,
                        Binder::Other => self.scan_args(None, &args, ctx, env)?,
                    },
                    // the use nodes are those of the head's whole chain, whatever part of it this call takes
                    Shape::CombinatorCall { root, args, .. } => {
                        let m = self.scan_lambda(root, env)?;
                        self.scan_args(Some((root, m)), &args, ctx, env)?;
                    }
                    _ => {
                        let (root, args) = unwind_app_spine(store, h);
                        self.scan(root, UNKNOWN, env)?;
                        self.scan_args(None, &args, ctx, env)?;
                    }
                },
            }
            Ok(())
        })
    }

    /// The arguments `args` of a call of `head` (the lambda `g` of `m` parameters, when it is known), whose value is used
    /// as `ctx` says.
    fn scan_args(&mut self, head: Option<(Hash, usize)>, args: &[Hash], ctx: Ctx, env: &mut Vec<Binder>) -> Result<(), Why> {
        for (j, &a) in args.iter().enumerate() {
            let c = head.filter(|&(_, m)| j < m).map_or(UNKNOWN, |(g, _)| Ctx::Node(self.uses.node(g, j)));
            self.scan(a, c, env)?;
        }
        if let Some((g, m)) = head {
            let res = self.uses.node(g, RESULT);
            match args.len().cmp(&m) {
                // a call short of the chain (a self call too) leaves a closure the scan does not follow, so it does not
                // see how the body's value is used either; the rest of a lambda's chain is a closure value the call's
                // context uses, and that node (`part`) takes the context's count
                std::cmp::Ordering::Less => {
                    self.uses.flow(res, UNKNOWN);
                    if matches!(self.store.resolve(g), Term::Abs(_)) {
                        let rest = self.uses.node(g, part(args.len()));
                        self.uses.flow(rest, ctx);
                    }
                }
                std::cmp::Ordering::Equal => self.uses.flow(res, ctx),
                std::cmp::Ordering::Greater => self.uses.flow(res, Ctx::Count(args.len() - m)),
            }
        }
        Ok(())
    }

    /// The body of the lambda `h` (a `Rec`'s self binder, then its parameters, are the scope's last binders), its result
    /// used as its result node says; the length of `h`'s chain.
    fn scan_lambda(&mut self, h: Hash, env: &mut Vec<Binder>) -> Result<usize, Why> {
        let (m, body, is_rec) = peel(self.store, h).ok_or(Why::NoChain)?;
        let base = env.len();
        if is_rec {
            env.push(Binder::SelfOf(h, m));
        }
        for k in 0..m {
            env.push(Binder::Param(self.uses.node(h, k)));
        }
        let res = Ctx::Node(self.uses.node(h, RESULT));
        let out = self.scan(body, res, env);
        env.truncate(base);
        out.map(|()| m)
    }

    /// The lambda `h` of `m` parameters has callers the scan does not see.
    fn unknown(&mut self, h: Hash, m: usize) {
        for k in (0..m).chain([RESULT]) {
            let n = self.uses.node(h, k);
            self.uses.flow(n, UNKNOWN);
        }
    }
}

/// What the de Bruijn index `i` is bound to in the scan's scope `env` (its last entry is index 0).
fn binder(env: &[Binder], i: u32) -> Binder {
    env.len().checked_sub(1 + i as usize).map_or(Binder::Other, |x| env[x])
}

/// How many parameters the lambda `v` takes as a closure value, when its node's uses say `d`: its whole chain where no
/// use says anything (`TOP`) or the uses call it with the chain's length, that many when they call it with two or more
/// but fewer arguments, else one. Asked at each lambda, never of a result's shape: every value that reaches a node (an
/// `If`'s arms, a `Let`'s body, the closure a variable holds) reads the node's one count. A `Rec` is not asked: the walk
/// reads it with its whole chain.
pub(super) fn resolve(store: &TermStore, d: usize, v: Hash) -> usize {
    let chain = peel_abs(store, v).0;
    match d {
        TOP => chain,
        n if n == chain || (2..chain).contains(&n) => n,
        _ => 1,
    }
}
