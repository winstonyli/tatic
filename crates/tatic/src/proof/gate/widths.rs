//! The gate's closure width check (trusted): from the registry's source terms alone, whether no closure call in the module
//! can reach a closure value of another width, and so how the module's closure calls are read.
//!
//! Why: the machine, the statement and the simulation dispatch a closure call over the module's dynamic set of the call's
//! width (`tatic_wasm::machine::dynamic_set`), so a call that reaches a closure of another width answers `z` on both sides
//! where the code traps (wasm types `call_indirect` by width) and the term answers. The gate must therefore know, by its
//! own reading of the term, that no call can. It never asks `compile::build` or `ir::Module::flow_widths_agree`, which are
//! untrusted: the same union-find over value slots is written again here, over terms (`classify`, `peel`, `free_vars`:
//! the shape analysis the reading `parse` already trusts), not over the IR.
//!
//! The check. A module whose closure values (lambda literals used as values) all take one argument is *unary*: its calls
//! are read nested, one argument at a time (`Src::apply`'s `nest`), every call is at width 2, every closure is at width 2,
//! and there is nothing to track. Any other module is read flat, one dispatch of `n` arguments per call, and the check is a
//! union-find over value slots: a slot for each function's parameters, its environment slots (its captures,
//! `free_vars`) and its return, and one for each node's value. `walk` joins the slots between which a value can move:
//! * a variable is the slot of its parameter or capture, so every use of it shares one;
//! * an `If`'s two arms and a function's body and its return share one; a comparison, an `Arith` and a literal hold no
//!   closure, so their slots are fresh and joined to nothing;
//! * a self call's arguments are the function's own parameters and its value is its return; a known call (a literal
//!   combinator) joins each argument to the callee's parameter, each captured variable of the caller to the callee's
//!   environment slot, and its value is the callee's return; a closure value joins the same captures to the environment
//!   slots of its lambda, and its own slot is *seeded* with the lambda's arity; a call through a head joins the head's
//!   slot to a seed of the call's argument count (an over-application's head is the known call's return);
//! * the one inexact place, a call through a head: which closure it enters is not followed. Every argument of every such
//!   call is joined to one slot (`any_args`) that holds the parameters of every lambda used as a value, and every such
//!   call's value to one (`any_ret`) that holds those lambdas' returns.
//! The module is accepted when no class holds two seeds of different widths.
//!
//! Soundness, by induction on a run: a closure value is born at a lambda literal, whose slot is seeded with its arity; a
//! value moves from one slot to another only along the rules above (a variable read, an `If` arm, a body to its return, an
//! argument to a parameter, a capture to an environment slot, a call's result), each a join, or through an unknown call,
//! which can enter only a lambda used as a value, whose parameters and return are in the `any_*` classes the call's
//! arguments and result are in. So every closure value a slot ever holds has its birth slot in the slot's class. A call
//! at `n` arguments seeds its head's class with `n`, so when the class holds one seed every closure that reaches the head
//! has arity `n`. Arguments of unknown calls share one class, so closures of two widths passed through unknown calls are
//! declined (`None`), not tracked apart.
//!
//! What it rests on. That the value a call's head has is a closure at all, and that a known call or a closure's
//! parameter gets the arguments the term gives it: the module is well typed (`verify::typing`, which runs before the gate,
//! `jit::prove_install`; its soundness is fuzzed, not proved: PARKED.md, "Closures of more than one arity in one module").
//! And that the records have the widths and environment kinds the term implies: `width_check` and, for a lambda used as a
//! value, `gate::build`'s `Pointer` record check, which put it in the dynamic set of its width.
//!
//! The walk is a tree walk (as `parse`'s is), so it is charged one step per node and gives up past `WALK_STEPS` (the walk only:
//! `free_vars` before it is a tree walk too, uncharged here as in `parse` and the builder): a hash-consed
//! doubling term is exponential to walk and the kernel's work budget does not see this module.
//!
//! `shape.rs` is trusted common code: `classify`, `peel` and `free_vars` are shared with the untrusted builder, so a bug in them
//! would be common to this check and `ir::Module::flow_widths_agree`, and the differential tests cannot see it. The reading
//! `parse` already rests on them the same way (PARKED.md, "Closures of more than one arity in one module").
//!
//! `None` is "cannot show it": the verdict is `NotCovered`, never `Rejected` or `Accepted`.

use std::collections::BTreeSet;

use hashbrown::HashMap;

use crate::jit::shape::{classify, free_vars, peel, Shape};
use crate::lang::term::{Hash, TermStore};

use super::closure_width;

/// How a module's closure calls are read, once the check has shown no call can reach a closure of another width.
pub(crate) struct Closures {
    /// Every closure value is of one argument: closure calls are read one argument at a time.
    pub(crate) nest: bool,
    /// The module positions whose lambda is used as a value somewhere in the module.
    pub(crate) values: BTreeSet<usize>,
    /// By module position: the argument counts of the closure calls of its source term (a call through a head, and an
    /// over-application's remaining arguments).
    calls: Vec<BTreeSet<usize>>,
}

impl Closures {
    /// The widths position `p`'s closure calls reach the code at: each call's argument count and the env word, or only
    /// a one-argument call's when the calls are nested.
    pub(crate) fn call_widths(&self, p: usize) -> Vec<usize> {
        let ks = &self.calls[p];
        if self.nest { ks.first().map(|_| closure_width(1)).into_iter().collect() } else { ks.iter().map(|&k| closure_width(k)).collect() }
    }
}

/// The most nodes the walk visits, summed over the module's functions. A term is read as a tree, so a hash-consed DAG that
/// doubles (`t + t`, repeated) is exponential to walk; past this the check says "cannot show it" (`None`, `NotCovered`).
const WALK_STEPS: usize = 1 << 18;

/// One function of the module (the source at a position) and its slots.
struct FnSlots {
    arity: usize,
    is_rec: bool,
    body: Hash,
    /// `free_vars` of its body: slot `j` of its environment holds the enclosing scope's variable `caps[j]`.
    caps: Vec<u32>,
    params: usize,
    envs: usize,
    ret: usize,
}

struct Slots<'a> {
    store: &'a TermStore,
    pos_of: &'a dyn Fn(Hash) -> Option<usize>,
    parent: Vec<usize>,
    /// `(slot, width)`: a closure of that arity is in the slot, or a call of that argument count is made on it.
    seeds: Vec<(usize, usize)>,
    fns: Vec<Option<FnSlots>>,
    values: BTreeSet<usize>,
    calls: Vec<BTreeSet<usize>>,
    any_args: usize,
    any_ret: usize,
    /// Nodes walked so far: the walk is a tree walk over a hash-consed DAG, so it is charged (`WALK_STEPS`).
    steps: usize,
}

/// The closure check of the module whose positions hold `sources` (`pos_of`: a lambda's term to its position). `None`
/// when it cannot be shown that no closure call reaches a closure of another width, or the sources are not a module the
/// walk can read (a function without a body, an unread shape, a variable out of range).
pub(crate) fn closures(store: &TermStore, sources: &[Option<Hash>], pos_of: &dyn Fn(Hash) -> Option<usize>) -> Option<Closures> {
    let mut fl = Slots { store, pos_of, parent: vec![], seeds: vec![], fns: vec![], values: BTreeSet::new(), calls: vec![BTreeSet::new(); sources.len()], any_args: 0, any_ret: 0, steps: 0 };
    for src in sources {
        let f = match src {
            None => None,
            Some(h) => {
                let (arity, body, is_rec) = peel(store, *h)?;
                let caps = free_vars(store, body, arity, is_rec);
                let (params, envs, ret) = (fl.fresh_n(arity), fl.fresh_n(caps.len()), fl.fresh());
                Some(FnSlots { arity, is_rec, body, caps, params, envs, ret })
            }
        };
        fl.fns.push(f);
    }
    (fl.any_args, fl.any_ret) = (fl.fresh(), fl.fresh());
    for p in 0..fl.fns.len() {
        if let Some(f) = &fl.fns[p] {
            let (body, ret) = (f.body, f.ret);
            let b = fl.walk(p, body)?;
            fl.union(b, ret);
        }
    }
    for &g in &fl.values.clone() {
        let f = fl.fns[g].as_ref()?;
        let (params, arity, ret) = (f.params, f.arity, f.ret);
        (0..arity).for_each(|i| fl.union(params + i, fl.any_args));
        fl.union(ret, fl.any_ret);
    }
    let nest = fl.values.iter().all(|&g| fl.fns[g].as_ref().is_some_and(|f| f.arity == 1));
    (nest || fl.widths_agree()).then_some(Closures { nest, values: fl.values, calls: fl.calls })
}

impl Slots<'_> {
    fn fresh_n(&mut self, n: usize) -> usize {
        let base = self.parent.len();
        self.parent.extend(base..base + n.max(1));
        base
    }

    fn fresh(&mut self) -> usize {
        self.fresh_n(1)
    }

    fn find(&mut self, mut s: usize) -> usize {
        while self.parent[s] != s {
            self.parent[s] = self.parent[self.parent[s]];
            s = self.parent[s];
        }
        s
    }

    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        self.parent[a] = b;
    }

    /// No class holds two widths.
    fn widths_agree(&mut self) -> bool {
        let mut width_of: HashMap<usize, usize> = HashMap::new();
        for (slot, w) in std::mem::take(&mut self.seeds) {
            let root = self.find(slot);
            if *width_of.entry(root).or_insert(w) != w {
                return false;
            }
        }
        true
    }

    /// The slot of variable `v` of function `p`'s scope: a parameter (de Bruijn 0 is the last, slot `arity - 1`), or a
    /// capture, by its rank among `free_vars`. `None` for the self binder, which is no value, and for a variable out of range.
    fn var(&self, p: usize, v: u32) -> Option<usize> {
        let f = self.fns[p].as_ref()?;
        let v = v as usize;
        if v < f.arity {
            return Some(f.params + (f.arity - 1 - v));
        }
        let rel = u32::try_from(v.checked_sub(f.arity + usize::from(f.is_rec))?).ok()?;
        Some(f.envs + f.caps.iter().position(|&c| c == rel)?)
    }

    /// `h`, a lambda of the registry (a known call's head or a closure value), read from function `p`: its position and
    /// arity, with each variable it captures, read in `p`'s scope, joined to its environment slot.
    fn lambda(&mut self, p: usize, h: Hash) -> Option<(usize, usize)> {
        let g = (self.pos_of)(h)?;
        let (arity, caps, envs) = self.fns.get(g)?.as_ref().map(|f| (f.arity, f.caps.clone(), f.envs))?;
        for (j, v) in caps.into_iter().enumerate() {
            let s = self.var(p, v)?;
            self.union(s, envs + j);
        }
        Some((g, arity))
    }

    /// A call at `n` arguments through the head slot `head`: the head's class gets a seed of `n`, the arguments join the
    /// unknown calls' argument class and the value is a fresh slot joined to their return class.
    fn through_head(&mut self, p: usize, head: usize, args: &[usize]) -> usize {
        self.calls[p].insert(args.len());
        self.seeds.push((head, args.len()));
        args.iter().for_each(|&a| self.union(a, self.any_args));
        let r = self.fresh();
        self.union(r, self.any_ret);
        r
    }

    /// The value slot of `h` in function `p`, with every join its subterm adds. `None` for what the reading does not
    /// take. There is no wildcard arm: a new `Shape` must say how it moves a value.
    fn walk(&mut self, p: usize, h: Hash) -> Option<usize> {
        self.steps += 1;
        (self.steps <= WALK_STEPS).then_some(())?;
        tatic_kernel::grow(|| {
            let (store, f) = (self.store, self.fns[p].as_ref()?);
            let (arity, self_idx, params, ret) = (f.arity, f.is_rec.then_some(f.arity as u32), f.params, f.ret);
            let walks = |fl: &mut Self, hs: &[Hash]| hs.iter().map(|&a| fl.walk(p, a)).collect::<Option<Vec<usize>>>();
            Some(match classify(store, h, arity, self_idx) {
                Shape::If(c, t, e) => {
                    self.walk(p, c)?;
                    let (t, e) = (self.walk(p, t)?, self.walk(p, e)?);
                    self.union(t, e);
                    t
                }
                Shape::SelfCall(hs) => {
                    for (k, s) in walks(self, &hs)?.into_iter().enumerate() {
                        self.union(s, params + k);
                    }
                    ret
                }
                Shape::VarCall { var, args, .. } => {
                    let head = self.var(p, var)?;
                    let args = walks(self, &args)?;
                    self.through_head(p, head, &args)
                }
                Shape::CombinatorCall { root, arity: m, args } => {
                    (args.len() >= m).then_some(())?;
                    let (g, _) = self.lambda(p, root)?;
                    let (gparams, gret) = self.fns[g].as_ref().map(|f| (f.params, f.ret))?;
                    let args = walks(self, &args)?;
                    args[..m].iter().enumerate().for_each(|(k, &s)| self.union(s, gparams + k));
                    if args.len() == m { gret } else { self.through_head(p, gret, &args[m..]) }
                }
                Shape::Prim(_, a, b) => {
                    walks(self, &[a, b])?;
                    self.fresh()
                }
                Shape::Var(v) => self.var(p, v)?,
                Shape::Lit(_) => self.fresh(),
                Shape::Combinator { .. } => {
                    let (g, a) = self.lambda(p, h)?;
                    (a > 0).then_some(())?;
                    self.values.insert(g);
                    let s = self.fresh();
                    self.seeds.push((s, a));
                    s
                }
                Shape::OtherCall => return None,
            })
        })
    }
}
