//! The gate's closure reading (trusted): from the compiled term alone, which lambda occurrence is which module position,
//! and for each closure call site the callee class, the positions it can enter. How the module's closure calls are read.
//!
//! Why: the machine, the statement and the simulation dispatch a closure call over the members of a table
//! (`tatic_wasm::machine::Dispatch`), and wasm types `call_indirect` by width, so a call that reaches a closure the table
//! lacks answers `z` on both sides where the term answers a value. The gate must therefore know, by its own reading of
//! the term, which closures each call can reach, and compare that with the table each `call_indirect` names
//! (`gate.rs#pairing`). It never asks `compile::build` or the IR, which are untrusted: the union-find over value slots is
//! written over terms (`classify`, `peel`, `free_indices`: the shape analysis the reading `parse` already trusts), not over
//! the IR. The compiler may use this reading (`compile::build` runs `closures` first and numbers its positions by it);
//! the reverse is what the independence test forbids.
//!
//! Positions. Every lambda occurrence (a closure value, or the root of a known call) is its own module position, numbered
//! by the one walk below: the entry's body first, then position 0's, 1's, ..., each occurrence the next number as the walk
//! meets it (a known call's root before its arguments). An owner's occurrences are consecutive, so a position is the
//! owner's and the occurrence's ordinal in it (`Positions::pos`); the entry is the last position. The compiler registers
//! lambdas by that pair and the gate checks the registry it was handed against `Positions::terms`.
//!
//! The reading. A *slot* stands for each function's parameters, its environment slots (its captures, `free_indices`) and its
//! return, and for each node's value. `walk` joins the slots between which a value can move (a union-find):
//! * a variable is the slot of its parameter or capture, so every use of it shares one;
//! * an `If`'s two arms and a function's body and its return share one; a comparison, an `Arith` and a literal hold no
//!   closure, so their slots are fresh and joined to nothing;
//! * a self call's arguments are the function's own parameters and its value is its return; a known call (a literal
//!   combinator) joins each argument to the callee's parameter, each captured variable of the caller to the callee's
//!   environment slot, and its value is the callee's return; a closure value joins the same captures to the environment
//!   slots of its lambda, and its own slot is *seeded* with the lambda's position;
//! * a call through a head (a variable, or the result of a known call's over-application) is a *site*: the head's slot,
//!   its arguments and a result slot. Which closure it enters is not followed by the walk.
//!
//! The fixpoint (`solve`). A site's class is the positions seeded in its head's class. A call through a head can enter
//! only those, so it joins its arguments to the parameters, and its value to the return, of each of them; the joins merge
//! classes, which can grow another site's class, so the step repeats until no class changes (each hop of each pass is
//! charged). The calls are read *flat* (one hop of `n` arguments) unless every closure value takes one argument
//! (`Reach::nest`): then each call is read one argument at a time (`(f a) b`, as `Src::apply`'s `nest` and the compiler's
//! `nest_calls` do), hop `j`'s head being hop `j - 1`'s result slot.
//!
//! Accepted when, flat, no class holds two widths (a call's argument count, a closure's arity); a nested reading has one
//! width. A head whose class holds no lambda reaches an empty table of the call's width, not a decline (spec D1): it
//! answers `z` on both sides, which rests on the module being well typed (only an entry parameter's class is empty then).
//!
//! Soundness, by induction on a run: a closure value is born at a lambda occurrence, whose slot is seeded with its
//! position; a value moves from one slot to another only along the rules above (a variable read, an `If` arm, a body to
//! its return, an argument to a parameter, a capture to an environment slot, a call's result), each a join, or through a
//! call, which can enter only a closure whose birth slot is in its head's class, and the fixpoint has joined that
//! closure's parameters and return to the call's arguments and result. So every closure value a slot ever holds has its
//! birth slot in the slot's class, and a call enters a member of its class.
//!
//! What it rests on. That the value a call's head has is a closure at all, and that a known call or a closure's
//! parameter gets the arguments the term gives it: the module is well typed (`verify::typing`, which runs before the gate,
//! `jit::prove_install`; its soundness is fuzzed, not proved: PARKED.md, "Closures of more than one arity in one module").
//! And that the records have the widths and environment kinds the term implies: `width_check` and, for a lambda used as a
//! value, `gate::build`'s `Pointer` record check.
//!
//! The walk is a tree walk (as `parse`'s is), so it is charged one step per node and one per hop of each fixpoint pass,
//! and gives up past `WALK_STEPS`: a hash-consed doubling term is exponential to walk and the kernel's work budget does not
//! see this module. What a lambda captures is read from `shape::free_indices`, one memoized merge per distinct node, charged
//! for the captures beyond one a node holds, so a chain of nested lambdas costs a step a node, not a walk of everything
//! below each lambda (and a shared node is merged once, not once per path to it). The lists are the reading's to own:
//! `Positions::caps` hands them, by position, to the builder and the gate, which take no capture list of their own.
//!
//! `shape.rs` is trusted common code: `classify`, `peel` and `free_indices` are shared with the untrusted builder, so a bug
//! in them is common to this reading and the builder, and nothing here can see it. The reading `parse` already rests on
//! them the same way (PARKED.md, "Closures of more than one arity in one module").
//!
//! `None` is "cannot show it": the verdict is `NotCovered`, never `Rejected` or `Accepted`.

use std::collections::BTreeSet;
use std::rc::Rc;

use hashbrown::HashMap;
use tatic_wasm::machine::Dispatch;

use crate::jit::shape::{classify, free_indices, peel, Shape};
use crate::lang::term::{Hash, TermStore};

/// The module's positions as the walk numbered them: the lambda occurrences, then the entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Positions {
    /// By walk order (the entry first, then position 0, 1, ...): the first position among the occurrences that owner met,
    /// and a last entry past the final one, so an owner's occurrences are `first[w]..first[w + 1]`.
    first: Vec<usize>,
    /// The registry's hash list by module position, the entry last: what each position's source term must be.
    pub(crate) terms: Vec<Option<Hash>>,
    /// Each position's parameter count, the entry last: the reading says it per occurrence (`shape::peel_at` takes it),
    /// here `peel`'s whole chain.
    pub(crate) counts: Vec<usize>,
    /// What each position's lambda captures, the entry last, ascending: slot `j` of its environment holds the enclosing
    /// scope's variable `caps[p][j]` (the body's free indices past its parameters and its self binder). The reading's
    /// own, from its memoized merge (`shape::free_indices`). The builder lays its environments out by it and the gate
    /// reads captures and checks widths by it.
    pub(crate) caps: Vec<Vec<u32>>,
}

impl Positions {
    /// The entry's module position: the last.
    pub(crate) fn entry(&self) -> usize {
        self.terms.len() - 1
    }

    /// The module position of the `ordinal`th lambda occurrence in `owner`'s body (a module position, the entry's the last),
    /// in the walk's order; `None` past the owner's count.
    pub(crate) fn pos(&self, owner: usize, ordinal: usize) -> Option<usize> {
        let w = if owner == self.entry() { 0 } else { owner + 1 };
        let at = self.first.get(w)?.checked_add(ordinal)?;
        (at < *self.first.get(w + 1)?).then_some(at)
    }
}

/// How a module's closure calls are read.
pub(crate) struct Reach {
    /// Every closure value is of one argument: closure calls are read one argument at a time.
    pub(crate) nest: bool,
    /// The module positions whose lambda is used as a value somewhere in the module.
    pub(crate) values: BTreeSet<usize>,
    /// By owner position (the entry last), in emission order: the class of each `call_indirect` the owner's code makes (a
    /// nested call contributes one per argument, hop `j` right after argument `j`).
    pub(crate) sites: Vec<Vec<Dispatch>>,
    pub(crate) positions: Positions,
    /// By owner position: the positions of its known calls (a literal combinator in function position).
    pub(crate) calls: Vec<BTreeSet<usize>>,
}

/// The most steps the reading takes: nodes the walk visits plus fixpoint hops, over the whole module. A term is read as
/// a tree, so a hash-consed DAG that doubles (`t + t`, repeated) is exponential to walk; past this the reading says
/// "cannot show it" (`None`, `NotCovered`).
const WALK_STEPS: usize = 1 << 18;

/// One function of the module (the source at a position) and its slots.
struct FnSlots {
    arity: usize,
    is_rec: bool,
    body: Hash,
    /// What its body captures (`free_indices`): slot `j` of its environment holds the enclosing scope's variable `caps[j]`.
    /// Moved to `Positions::caps` when the walk ends.
    caps: Vec<u32>,
    params: usize,
    envs: usize,
    ret: usize,
}

/// A call through a head: `hops[j]` is the result slot after argument `j` (the nested reading), `res` the whole value.
struct Site {
    head: usize,
    args: Vec<usize>,
    hops: Vec<usize>,
    res: usize,
}

/// What an owner's code emits, in emission order: hop `j` of site `s` right after argument `j`, and the whole call after
/// its last argument. The flat reading keeps the `Done`s, the nested one the `Hop`s.
#[derive(Clone, Copy)]
enum Event {
    Hop(usize, usize),
    Done(usize),
}

/// The reading's state. Functions are indexed by walk order: the entry is 0 and position `p` is `p + 1`.
struct Slots<'a> {
    store: &'a TermStore,
    parent: Vec<usize>,
    /// `(slot, position)`: the closure value of that lambda is in the slot.
    seeds: Vec<(usize, usize)>,
    fns: Vec<FnSlots>,
    /// The lambda occurrences' terms, by position.
    terms: Vec<Hash>,
    values: BTreeSet<usize>,
    /// By walk order: the positions of its known calls.
    calls: Vec<BTreeSet<usize>>,
    /// By walk order: its calls in emission order.
    events: Vec<Vec<Event>>,
    sites: Vec<Site>,
    /// Steps taken so far (`WALK_STEPS`).
    steps: usize,
    /// The indices free in each term met, by hash (`free_indices`).
    fv: HashMap<Hash, Rc<[u32]>>,
}

/// The walk alone: the positions of the module `entry` compiles to, for a caller that builds a module from them without
/// the classes.
#[cfg(test)]
pub(crate) fn positions(store: &TermStore, entry: Hash) -> Option<Positions> {
    read(store, entry).map(|(_, p)| p)
}

/// What the walk alone cost: the distinct terms it merged free indices of, and the steps it took.
#[cfg(test)]
pub(crate) fn read_cost(store: &TermStore, entry: Hash) -> Option<(usize, usize)> {
    read(store, entry).map(|(fl, _)| (fl.fv.len(), fl.steps))
}

/// The closure reading of the module `entry` compiles to: its positions, then `nest`, then the classes. `None` when it
/// cannot be shown that no closure call reaches a closure of another width, or the term is not a module the walk can read
/// (a function without a body, an unread shape, a variable out of range, a call without arguments, an entry with a free
/// variable, past `WALK_STEPS`).
pub(crate) fn closures(store: &TermStore, entry: Hash) -> Option<Reach> {
    let (mut fl, positions) = read(store, entry)?;
    let nest = fl.values.iter().all(|&g| fl.fns[g + 1].arity == 1);
    fl.solve(nest)?;
    (nest || fl.widths_agree()).then_some(())?;
    let members = fl.members();
    let mut sites_w = Vec::with_capacity(fl.fns.len());
    for w in 0..fl.fns.len() {
        let mut out = vec![];
        for ev in fl.events[w].clone() {
            let (head, width) = match (ev, nest) {
                (Event::Hop(s, j), true) => (if j == 0 { fl.sites[s].head } else { fl.sites[s].hops[j - 1] }, 2),
                (Event::Done(s), false) => (fl.sites[s].head, fl.sites[s].args.len() + 1),
                _ => continue,
            };
            let root = fl.find(head);
            out.push(Dispatch { width, members: members.get(&root).map(|m| m.iter().copied().collect()).unwrap_or_default() });
        }
        sites_w.push(out);
    }
    Some(Reach { nest, values: fl.values, sites: by_position(sites_w), positions, calls: by_position(fl.calls) })
}

/// `v` by walk order (the entry first) as by module position (the entry last).
fn by_position<T>(mut v: Vec<T>) -> Vec<T> {
    v.rotate_left(1);
    v
}

/// Phase 1: the walk, the entry first, then each position in turn, numbering the lambda occurrences.
fn read(store: &TermStore, entry: Hash) -> Option<(Slots<'_>, Positions)> {
    let mut fl = Slots {
        store,
        parent: vec![],
        seeds: vec![],
        fns: vec![],
        terms: vec![],
        values: BTreeSet::new(),
        calls: vec![],
        events: vec![],
        sites: vec![],
        steps: 0,
        fv: HashMap::new(),
    };
    fl.add(entry)?;
    // the engine calls the entry on `Int`s with no environment, so its free variables have no value and its environment
    // slots no mark: an open entry is not a module (the compiler declines one too, but this reading must not lean on it)
    fl.fns[0].caps.is_empty().then_some(())?;
    let mut first = vec![];
    let mut w = 0;
    while w < fl.fns.len() {
        first.push(fl.terms.len());
        let (body, ret) = (fl.fns[w].body, fl.fns[w].ret);
        let b = fl.walk(w, body)?;
        fl.union(b, ret);
        w += 1;
    }
    first.push(fl.terms.len());
    let terms = fl.terms.iter().copied().chain([entry]).map(Some).collect();
    let counts = fl.fns.iter().skip(1).chain(fl.fns.first()).map(|f| f.arity).collect();
    // the walk has read every capture; the positions keep the lists
    let caps = by_position(fl.fns.iter_mut().map(|f| std::mem::take(&mut f.caps)).collect());
    Some((fl, Positions { first, terms, counts, caps }))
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

    /// Joins two slots' classes; whether they were apart.
    fn union(&mut self, a: usize, b: usize) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        self.parent[a] = b;
        a != b
    }

    /// Charges one step: `None` past `WALK_STEPS`.
    fn charge(&mut self) -> Option<()> {
        self.steps += 1;
        (self.steps <= WALK_STEPS).then_some(())
    }

    /// A function of the term `h`, its slots fresh; its walk order index.
    fn add(&mut self, h: Hash) -> Option<usize> {
        let (arity, body, is_rec) = peel(self.store, h)?;
        let fi = free_indices(self.store, &mut self.fv, &mut self.steps, WALK_STEPS, body)?;
        let base = (arity + usize::from(is_rec)) as u32;
        let caps: Vec<u32> = fi.iter().filter(|&&i| i >= base).map(|&i| i - base).collect();
        // a test build checks the memoized reading against the walk of the body, while the walk stays cheap
        #[cfg(test)]
        if self.fv.len() <= 2000 {
            assert_eq!(caps, crate::jit::shape::free_vars(self.store, body, arity, is_rec));
        }
        self.steps += caps.len().saturating_sub(1);
        (self.steps <= WALK_STEPS).then_some(())?;
        let (params, envs, ret) = (self.fresh_n(arity), self.fresh_n(caps.len()), self.fresh());
        self.fns.push(FnSlots { arity, is_rec, body, caps, params, envs, ret });
        self.calls.push(BTreeSet::new());
        self.events.push(vec![]);
        Some(self.fns.len() - 1)
    }

    /// The slot of variable `v` of function `w`'s scope: a parameter (de Bruijn 0 is the last, slot `arity - 1`), or a
    /// capture, by its rank among the captures. `None` for the self binder, which is no value, and for a variable out of range.
    fn var(&self, w: usize, v: u32) -> Option<usize> {
        let f = self.fns.get(w)?;
        let v = v as usize;
        if v < f.arity {
            return Some(f.params + (f.arity - 1 - v));
        }
        let rel = u32::try_from(v.checked_sub(f.arity + usize::from(f.is_rec))?).ok()?;
        Some(f.envs + f.caps.iter().position(|&c| c == rel)?)
    }

    /// `h`, a lambda occurrence (a known call's root or a closure value) in function `w`: the next position, with its
    /// arity, each variable it captures read in `w`'s scope and joined to its environment slot.
    fn lambda(&mut self, w: usize, h: Hash) -> Option<(usize, usize)> {
        let g = self.terms.len();
        let wg = self.add(h)?;
        debug_assert_eq!(wg, g + 1);
        self.terms.push(h);
        let (arity, caps, envs) = (self.fns[wg].arity, self.fns[wg].caps.clone(), self.fns[wg].envs);
        for (j, v) in caps.into_iter().enumerate() {
            let s = self.var(w, v)?;
            self.union(s, envs + j);
        }
        Some((g, arity))
    }

    /// A call through the head slot `head` with the arguments `hs`, in function `w`: each argument is walked, and a hop
    /// recorded right after it (the emission order), then the call as a whole. The value is the call's result slot.
    fn call(&mut self, w: usize, head: usize, hs: &[Hash]) -> Option<usize> {
        (!hs.is_empty()).then_some(())?;
        let (id, res) = (self.sites.len(), self.fresh());
        self.sites.push(Site { head, args: vec![], hops: vec![], res });
        for &a in hs {
            let s = self.walk(w, a)?;
            let hop = self.fresh();
            let site = &mut self.sites[id];
            site.args.push(s);
            site.hops.push(hop);
            let j = site.args.len() - 1;
            self.events[w].push(Event::Hop(id, j));
        }
        self.events[w].push(Event::Done(id));
        Some(res)
    }

    /// The value slot of `h` in function `w`, with every join its subterm adds. `None` for what the reading does not
    /// take. There is no wildcard arm: a new `Shape` must say how it moves a value.
    fn walk(&mut self, w: usize, h: Hash) -> Option<usize> {
        self.charge()?;
        tatic_kernel::grow(|| {
            let (store, f) = (self.store, &self.fns[w]);
            let (arity, self_idx, params, ret) = (f.arity, f.is_rec.then_some(f.arity as u32), f.params, f.ret);
            let walks = |fl: &mut Self, hs: &[Hash]| hs.iter().map(|&a| fl.walk(w, a)).collect::<Option<Vec<usize>>>();
            Some(match classify(store, h, arity, self_idx) {
                Shape::If(c, t, e) => {
                    self.walk(w, c)?;
                    let (t, e) = (self.walk(w, t)?, self.walk(w, e)?);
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
                    let head = self.var(w, var)?;
                    self.call(w, head, &args)?
                }
                Shape::CombinatorCall { root, arity: m, args } => {
                    (args.len() >= m).then_some(())?;
                    let (g, _) = self.lambda(w, root)?;
                    self.calls[w].insert(g);
                    let (gparams, gret) = (self.fns[g + 1].params, self.fns[g + 1].ret);
                    for (k, s) in walks(self, &args[..m])?.into_iter().enumerate() {
                        self.union(s, gparams + k);
                    }
                    if args.len() == m { gret } else { self.call(w, gret, &args[m..])? }
                }
                Shape::Prim(_, a, b) => {
                    walks(self, &[a, b])?;
                    self.fresh()
                }
                Shape::Var(v) => self.var(w, v)?,
                Shape::Lit(_) => self.fresh(),
                Shape::Combinator => {
                    let (g, a) = self.lambda(w, h)?;
                    (a > 0).then_some(())?;
                    self.values.insert(g);
                    let s = self.fresh();
                    self.seeds.push((s, g));
                    s
                }
                Shape::OtherCall => return None,
            })
        })
    }

    /// The positions seeded in each class.
    fn members(&mut self) -> HashMap<usize, BTreeSet<usize>> {
        let mut m: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        for i in 0..self.seeds.len() {
            let (slot, pos) = self.seeds[i];
            let root = self.find(slot);
            m.entry(root).or_default().insert(pos);
        }
        m
    }

    /// The hops of site `s`, `(head, arguments, result)` each: one for all its arguments, or one per argument when nested.
    fn hops(&self, s: usize, nest: bool) -> Vec<(usize, Vec<usize>, usize)> {
        let site = &self.sites[s];
        if nest {
            (0..site.args.len()).map(|j| (if j == 0 { site.head } else { site.hops[j - 1] }, vec![site.args[j]], site.hops[j])).collect()
        } else {
            vec![(site.head, site.args.clone(), site.res)]
        }
    }

    /// The fixpoint: each hop joins its arguments to the parameters, and its result to the return, of every lambda seeded
    /// in its head's class, until no class changes. `None` past `WALK_STEPS`.
    fn solve(&mut self, nest: bool) -> Option<()> {
        if nest {
            for s in 0..self.sites.len() {
                let (last, res) = (*self.sites[s].hops.last()?, self.sites[s].res);
                self.union(last, res);
            }
        }
        loop {
            let members = self.members();
            let mut changed = false;
            for s in 0..self.sites.len() {
                for (head, args, res) in self.hops(s, nest) {
                    self.charge()?;
                    let root = self.find(head);
                    let Some(ms) = members.get(&root) else { continue };
                    for &g in ms {
                        let (arity, params, ret) = (self.fns[g + 1].arity, self.fns[g + 1].params, self.fns[g + 1].ret);
                        if arity != args.len() {
                            continue;
                        }
                        for (i, &a) in args.iter().enumerate() {
                            changed |= self.union(a, params + i);
                        }
                        changed |= self.union(res, ret);
                    }
                }
            }
            if !changed {
                return Some(());
            }
        }
    }

    /// No class holds two widths: a call's argument count and a closure's arity, over the same class.
    fn widths_agree(&mut self) -> bool {
        let mut width_of: HashMap<usize, usize> = HashMap::new();
        for i in 0..self.seeds.len() {
            let (slot, pos) = self.seeds[i];
            let (root, w) = (self.find(slot), self.fns[pos + 1].arity);
            if *width_of.entry(root).or_insert(w) != w {
                return false;
            }
        }
        for s in 0..self.sites.len() {
            let (head, w) = (self.sites[s].head, self.sites[s].args.len());
            let root = self.find(head);
            if *width_of.entry(root).or_insert(w) != w {
                return false;
            }
        }
        true
    }
}
