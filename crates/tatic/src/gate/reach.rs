//! The gate's closure reading (trusted): from the compiled term alone, which lambda occurrence is which module position,
//! how many parameters each takes, and for each closure call site the callee class, the form it is read in and the
//! positions it can enter. How the module's closure calls are read.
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
//! The reading is five passes over the term, in this order:
//!
//! 1. The scan (`reach/scan.rs`), from syntax alone: how many parameters each closure value written as a lambda takes,
//!    `n` when every use of the parameter it is bound to calls it with `n` arguments, its whole chain when no use says
//!    anything, else one (one too when a lambda or `Rec` of one binder is handed to that parameter).
//! 2. The walk (`walk`), one tree walk from the entry. Every lambda occurrence (a closure value, or the root of a known
//!    call) is its own module position, numbered by the walk: the entry's body first, then position 0's, 1's, ..., each
//!    occurrence the next number as the walk meets it (a known call's root before its arguments). An owner's occurrences
//!    are consecutive, so a position is the owner's and the occurrence's ordinal in it (`Positions::pos`); the entry is
//!    the last position. The compiler registers lambdas by that pair and the gate checks the registry it was handed
//!    against `Positions::terms`. A closure value takes the parameter count `resolve` makes of its node's value and its
//!    chain (`Positions::counts`): a lambda keeps what is left of its chain as the lambda its body returns, and a `Rec`
//!    always takes its whole chain, so a call that gives one fewer arguments fails the per-hop check.
//!
//!    The walk joins *slots*, one for each function's parameters, its environment (its captures, `free_indices`) and its
//!    return, and for each node's value (a union-find):
//!    * a variable is the slot of its parameter or capture, so every use of it shares one;
//!    * an `If`'s two arms and a function's body and its return share one; a comparison, an `Arith` and a literal hold no
//!      closure, so their slots are fresh and joined to nothing;
//!    * a self call's arguments are the function's own parameters and its value is its return; a known call (a literal
//!      combinator) joins each argument to the callee's parameter, each captured variable of the caller to the callee's
//!      environment slot, and its value is the callee's return; a closure value joins the same captures to the
//!      environment slots of its lambda, and its own slot is *seeded* with the lambda's position;
//!    * a call through a head (a variable, or the result of a known call's over-application) is a *site*: the head's
//!      slot, its arguments and a result slot. Which closure it enters is not followed by the walk.
//! 3. The fixpoint (`Slots::solve`). A site's class is the positions seeded in its head's class. A call through a head can
//!    enter only those, so it joins its arguments to the parameters, and its value to the return, of each of them whose
//!    arity is the call's; the joins merge classes, which can grow another site's class, so the step repeats until no
//!    class changes (each hop of each pass is charged).
//! 4. The per-hop check (`sites_agree`). A call is read *flat* (one hop of all its arguments) when its head's class, from
//!    the walk's own joins, holds a closure of two or more parameters (`Slots::marks`), else *nested* (one argument at a
//!    time, `(f a) b`, hop `j`'s head being hop `j - 1`'s result slot): the form is per call site (`Reach::nested`), so
//!    one module can hold both. Every hop's argument count must equal the arity of every closure in its head's class,
//!    or the reading is `Err(Why::Width)`: the scan's counts are meant to make this hold, and this is what says it
//!    does. A head whose
//!    class holds no lambda reaches an empty table of the call's width, not a decline (spec D1): it answers `z` on both
//!    sides, and the code traps there.
//! 5. The kind check (`kinds_agree`). The classes say which closures a slot can hold; they say nothing of a
//!    number, so a closure could reach a place the evaluator wants an `Int` (an operand, a condition, the entry's result)
//!    through a call the per-hop check finds legal (a partial application is a call of one argument). The walk therefore
//!    marks the slots that hold a number (a literal, an arithmetic result, an entry parameter: the engine calls the entry
//!    on `Int`s) or need one (an operand, a condition, the entry's result), and no class may hold a mark and a lambda's
//!    birth: the reading is `Err(Why::Kind)`. A call whose head's class holds a number and no lambda is not refused (it has an
//!    empty table and traps, above).
//!
//! Soundness, by induction on a run: a closure value is born at a lambda occurrence, whose slot is seeded with its
//! position; a value moves from one slot to another only along the rules above (a variable read, an `If` arm, a body to
//! its return, an argument to a parameter, a capture to an environment slot, a call's result), each a join, or through a
//! call, which can enter only a closure whose birth slot is in its head's class, and the fixpoint has joined that
//! closure's parameters and return to the call's arguments and result. So every closure value a slot ever holds has its
//! birth slot in the slot's class, and a call enters a member of its class. The scan is not in this argument: it decides
//! how many parameters a closure takes and so which calls are flat, and a count that does not fit a call's arguments
//! fails the per-hop check.
//!
//! What it rests on. That a known call or a closure's parameter gets the arguments the term gives it (the walk takes only a
//! saturated known call), and, for the kind check, that every flow of a value is a join the walk makes: a class holds the
//! births of every value its slots can have, a closure's at its lambda and a number's at a literal, an arithmetic result
//! or an entry parameter, so a slot whose class has no lambda holds no closure. It no longer rests on the module being
//! well typed (`verify::typing`) for a closure to stay out of an `Int` place (an inference from the argument and the
//! tests, not a proof). And that the records have the widths and environment kinds the term implies: `width_check` and,
//! for a lambda used as a value, `gate::build`'s `Pointer` record check.
//!
//! The scan and the walk are tree walks (as `parse`'s is), so each is charged one step per node, `solve` its
//! nodes and dependencies once to build the reverse edges and then one step per node popped and per edge out of it
//! (at most `3 * (nodes + dependencies)`), and the fixpoint one per hop of each pass, all against one budget,
//! `WALK_STEPS`; the reading gives up past it: a hash-consed doubling term is exponential to walk and the kernel's work
//! budget does not see this module. What a lambda captures is read from `shape::free_indices`, one memoized merge per
//! distinct node, charged for the captures beyond one a node holds, so a chain of nested lambdas costs a step a node,
//! not a walk of everything below each lambda. The lists are the reading's to own: `Positions::caps` hands them, by
//! position, to the builder and the gate, which take no capture list of their own.
//!
//! `shape.rs` is trusted common code: `classify`, `peel` and `free_indices` are shared with the untrusted builder, so a bug
//! in them is common to this reading and the builder, and nothing here can see it. The reading `parse` already rests on
//! them the same way (PARKED.md, "Closures of more than one arity in one module").
//!
//! `Err` is "cannot show it", with the first cause met (`shape.rs#Why`): the verdict is `NotCovered`, never `Rejected`
//! or `Accepted`.

use std::collections::BTreeSet;
use std::rc::Rc;

use hashbrown::HashMap;
use tatic_wasm::machine::Dispatch;

use crate::jit::shape::{classify, ensure, free_indices, peel, peel_at, Shape, Why};
use crate::lang::term::{Hash, Term, TermStore};

mod scan;
use scan::{part, resolve, UseCounts, RESULT, UNKNOWN};

/// The module's positions as the walk numbered them: the lambda occurrences, then the entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Positions {
    /// By walk order (the entry first, then position 0, 1, ...): the first position among the occurrences that owner met,
    /// and a last entry past the final one, so an owner's occurrences are `first[w]..first[w + 1]`.
    first: Vec<usize>,
    /// The registry's hash list by module position, the entry last: what each position's source term must be.
    pub(crate) terms: Vec<Option<Hash>>,
    /// Each position's parameter count, the entry last: a hash does not fix it (the same lambda is a head of one
    /// argument at one occurrence and a value at another), so the reading says it per occurrence (`shape::peel_at`).
    pub(crate) counts: Vec<usize>,
    /// What each position's lambda captures, the entry last, ascending: slot `j` of its environment holds the enclosing
    /// scope's variable `caps[p][j]` (the body's free indices past its parameters and its self binder). The reading's
    /// own, from its memoized merge (`shape::free_indices`) and a function of the position's count, not of its hash. The
    /// builder lays its environments out by it and the gate reads captures and checks widths by it.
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
    /// The module positions whose lambda is used as a value somewhere in the module.
    pub(crate) values: BTreeSet<usize>,
    /// By owner position (the entry last), in emission order: the class of each `call_indirect` the owner's code makes (a
    /// nested call contributes one per argument, hop `j` right after argument `j`).
    pub(crate) sites: Vec<Vec<Dispatch>>,
    /// By owner position, one entry per closure call of its body in the walk's order (the call before its arguments'
    /// calls): whether the call is read one argument at a time (`(f a) b`) rather than as one call of all its arguments.
    pub(crate) nested: Vec<Vec<bool>>,
    pub(crate) positions: Positions,
    /// By owner position: the positions of its known calls (a literal combinator in function position).
    pub(crate) calls: Vec<BTreeSet<usize>>,
}

/// The most steps the reading takes: nodes the walk visits plus fixpoint hops, over the whole module. A term is read as
/// a tree, so a hash-consed DAG that doubles (`t + t`, repeated) is exponential to walk; past this the reading says
/// "cannot show it" (`Err`, `NotCovered`).
const WALK_STEPS: usize = 1 << 18;

/// One function of the module (the source at a position) and its slots.
struct FnSlots {
    arity: usize,
    is_rec: bool,
    body: Hash,
    /// The free indices of its body past its parameters and self binder: slot `j` of its environment holds the enclosing
    /// scope's variable `caps[j]`. Moved to `Positions::caps` when the walk ends.
    caps: Vec<u32>,
    params: usize,
    envs: usize,
    ret: usize,
    /// What the scan says of the closures this function's result is (the result node's value; of a lambda head called
    /// short of its chain, the node of the rest of it), which the lambdas its body returns resolve.
    body_scan: Option<usize>,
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
    /// By walk order: the ids of its calls in the walk's order (a call before the calls of its arguments).
    order: Vec<Vec<usize>>,
    /// The value slots whose lambda the scan groups (a count of two or more): a call whose head's class holds one is read
    /// as one call of all its arguments.
    marks: Vec<usize>,
    /// The value slots that hold a number, or that need one: a literal, an arithmetic result, an operand of an operation,
    /// a condition, and the entry's parameters and result (`kinds_agree`).
    nums: Vec<usize>,
    /// What the scan found of the module's lambdas' uses.
    uses: UseCounts,
    /// Steps taken so far (`WALK_STEPS`).
    steps: usize,
    /// The indices free in each term met, by hash (`free_indices`).
    fv: HashMap<Hash, Rc<[u32]>>,
}

/// The walk alone: the positions of the module `entry` compiles to, for a caller that builds a module from them without
/// the classes.
#[cfg(test)]
pub(crate) fn positions(store: &TermStore, entry: Hash) -> Result<Positions, Why> {
    read(store, entry).map(|(_, p)| p)
}

/// What the walk alone cost: the distinct terms it merged free indices of, and the steps it took.
#[cfg(test)]
pub(crate) fn read_cost(store: &TermStore, entry: Hash) -> Result<(usize, usize), Why> {
    read(store, entry).map(|(fl, _)| (fl.fv.len(), fl.steps))
}

/// The closure reading of the module `entry` compiles to: its positions, each call's form, then the classes. `Err`,
/// with the first cause the passes meet (`shape.rs#Why`), when it cannot be shown that no closure call reaches a
/// closure of another width, or that no closure reaches a number's place, or the term is not a module the walk can
/// read (a function without a body, an unread shape, a variable out of range, a call without arguments, an entry with
/// a free variable, past `WALK_STEPS`).
pub(crate) fn closures(store: &TermStore, entry: Hash) -> Result<Reach, Why> {
    let (mut fl, positions, nest) = classes(store, entry)?;
    fl.kinds_agree()?;
    Ok(reach(fl, positions, &nest))
}

/// The reading without the kind check: a test builds from it the module the marks refuse, to hand the checking gate.
#[cfg(test)]
pub(crate) fn closures_unkinded(store: &TermStore, entry: Hash) -> Result<Reach, Why> {
    let (fl, positions, nest) = classes(store, entry)?;
    Ok(reach(fl, positions, &nest))
}

/// Passes 1 to 4: the scan and the walk (`read`), each call's form, the fixpoint and the per-hop check. `nest[s]` is
/// whether site `s` is read one argument at a time.
fn classes(store: &TermStore, entry: Hash) -> Result<(Slots<'_>, Positions, Vec<bool>), Why> {
    let (mut fl, positions) = read(store, entry)?;
    // Per call: one argument at a time unless its head's class holds a grouped value (from the walk's own joins, before
    // the fixpoint adds any).
    let grouped: BTreeSet<usize> = fl.marks.clone().into_iter().map(|m| fl.find(m)).collect();
    let mut nest = Vec::with_capacity(fl.sites.len());
    for s in 0..fl.sites.len() {
        let head = fl.find(fl.sites[s].head);
        nest.push(!grouped.contains(&head));
    }
    fl.solve(&nest)?;
    fl.sites_agree(&nest)?;
    Ok((fl, positions, nest))
}

/// The classes as the module's tables: each owner's `call_indirect`s in emission order, and its calls' forms.
fn reach(mut fl: Slots<'_>, positions: Positions, nest: &[bool]) -> Reach {
    let members = fl.members();
    let mut sites_w = Vec::with_capacity(fl.fns.len());
    for w in 0..fl.fns.len() {
        let mut out = vec![];
        for ev in fl.events[w].clone() {
            let (head, width) = match ev {
                Event::Hop(s, j) if nest[s] => (if j == 0 { fl.sites[s].head } else { fl.sites[s].hops[j - 1] }, 2),
                Event::Done(s) if !nest[s] => (fl.sites[s].head, fl.sites[s].args.len() + 1),
                _ => continue,
            };
            let root = fl.find(head);
            out.push(Dispatch { width, members: members.get(&root).map(|m| m.iter().copied().collect()).unwrap_or_default() });
        }
        sites_w.push(out);
    }
    let forms = fl.order.iter().map(|ids| ids.iter().map(|&s| nest[s]).collect()).collect();
    Reach { values: fl.values, sites: by_position(sites_w), nested: by_position(forms), positions, calls: by_position(fl.calls) }
}

/// `v` by walk order (the entry first) as by module position (the entry last).
fn by_position<T>(mut v: Vec<T>) -> Vec<T> {
    v.rotate_left(1);
    v
}

/// Passes 1 and 2: the scan, then the walk, the entry first, then each position in turn, numbering the lambda
/// occurrences.
fn read(store: &TermStore, entry: Hash) -> Result<(Slots<'_>, Positions), Why> {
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
        order: vec![],
        marks: vec![],
        nums: vec![],
        uses: UseCounts::default(),
        steps: 0,
        fv: HashMap::new(),
    };
    fl.scan(entry, UNKNOWN, &mut vec![])?;
    fl.uses.solve(&mut fl.steps)?;
    fl.add(entry, None)?;
    // the engine calls the entry on `Int`s with no environment, so its free variables have no value and its environment
    // slots no mark: an open entry is not a module (the compiler declines one too, but this reading must not lean on it)
    ensure(fl.fns[0].caps.is_empty(), Why::Open)?;
    // the entry takes numbers and answers a number (the engine calls it on `Int`s and reads an `Int`)
    let f0 = &fl.fns[0];
    let entry_nums: Vec<usize> = (f0.params..f0.params + f0.arity).chain([f0.ret]).collect();
    fl.nums.extend(entry_nums);
    let mut first = vec![];
    let mut w = 0;
    while w < fl.fns.len() {
        first.push(fl.terms.len());
        let (body, ret, scan) = (fl.fns[w].body, fl.fns[w].ret, fl.fns[w].body_scan);
        let b = fl.walk(w, body, scan)?;
        fl.union(b, ret);
        w += 1;
    }
    first.push(fl.terms.len());
    let terms = fl.terms.iter().copied().chain([entry]).map(Some).collect();
    let counts = fl.fns.iter().skip(1).chain(fl.fns.first()).map(|f| f.arity).collect();
    // the walk has read every capture; the positions keep the lists
    let caps = by_position(fl.fns.iter_mut().map(|f| std::mem::take(&mut f.caps)).collect());
    Ok((fl, Positions { first, terms, counts, caps }))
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

    /// Charges one step: `Why::Steps` past `WALK_STEPS`.
    fn charge(&mut self) -> Result<(), Why> {
        self.steps += 1;
        ensure(self.steps <= WALK_STEPS, Why::Steps)
    }

    /// A function of the term `h` taking `count` parameters (`None`: the whole chain), its slots fresh; its walk order
    /// index. What is left of the chain is the body, which is the lambda the function returns.
    fn add(&mut self, h: Hash, count: Option<usize>) -> Result<usize, Why> {
        let (arity, body, is_rec) = match count {
            None => peel(self.store, h).ok_or(Why::NoChain)?,
            Some(n) => peel_at(self.store, h, n).ok_or(Why::Misfit)?,
        };
        let fi = free_indices(self.store, &mut self.fv, &mut self.steps, WALK_STEPS, body).ok_or(Why::Steps)?;
        let base = (arity + usize::from(is_rec)) as u32;
        let caps: Vec<u32> = fi.iter().filter(|&&i| i >= base).map(|&i| i - base).collect();
        // a test build checks the memoized reading against the walk of the body, while the walk stays cheap
        #[cfg(test)]
        if self.fv.len() <= 2000 {
            assert_eq!(caps, crate::jit::shape::free_vars(self.store, body, arity, is_rec));
        }
        self.steps += caps.len().saturating_sub(1);
        ensure(self.steps <= WALK_STEPS, Why::Steps)?;
        let (params, envs, ret) = (self.fresh_n(arity), self.fresh_n(caps.len()), self.fresh());
        self.fns.push(FnSlots { arity, is_rec, body, caps, params, envs, ret, body_scan: None });
        self.calls.push(BTreeSet::new());
        self.events.push(vec![]);
        self.order.push(vec![]);
        Ok(self.fns.len() - 1)
    }

    /// The slot of variable `v` of function `w`'s scope: a parameter (de Bruijn 0 is the last, slot `arity - 1`), or a
    /// capture, by its rank among the captures. `Why::OwnName` for the self binder, which is no value, and `Why::Misfit` for a
    /// variable the captures do not list.
    fn var(&self, w: usize, v: u32) -> Result<usize, Why> {
        let f = self.fns.get(w).ok_or(Why::Misfit)?;
        let v = v as usize;
        if v < f.arity {
            return Ok(f.params + (f.arity - 1 - v));
        }
        // below the captures there is only the self binder
        let rel = v.checked_sub(f.arity + usize::from(f.is_rec)).ok_or(Why::OwnName)?;
        let slot = f.caps.iter().position(|&c| c as usize == rel).ok_or(Why::Misfit)?;
        Ok(f.envs + slot)
    }

    /// `h`, a lambda occurrence (a known call's root or a closure value) in function `w`: the next position, with its
    /// arity, each variable it captures read in `w`'s scope and joined to its environment slot.
    fn lambda(&mut self, w: usize, h: Hash, count: Option<usize>) -> Result<(usize, usize), Why> {
        let g = self.terms.len();
        let wg = self.add(h, count)?;
        debug_assert_eq!(wg, g + 1);
        self.terms.push(h);
        let (arity, caps, envs) = (self.fns[wg].arity, self.fns[wg].caps.clone(), self.fns[wg].envs);
        for (j, v) in caps.into_iter().enumerate() {
            let s = self.var(w, v)?;
            self.union(s, envs + j);
        }
        Ok((g, arity))
    }

    /// A call through the head slot `head` with the arguments `hs`, in function `w`: each argument is walked, and a hop
    /// recorded right after it (the emission order), then the call as a whole. The value is the call's result slot.
    fn call(&mut self, w: usize, head: usize, hs: &[Hash]) -> Result<usize, Why> {
        ensure(!hs.is_empty(), Why::Misfit)?;
        let (id, res) = (self.sites.len(), self.fresh());
        self.sites.push(Site { head, args: vec![], hops: vec![], res });
        self.order[w].push(id);
        for &a in hs {
            let s = self.walk(w, a, None)?;
            let hop = self.fresh();
            let site = &mut self.sites[id];
            site.args.push(s);
            site.hops.push(hop);
            let j = site.args.len() - 1;
            self.events[w].push(Event::Hop(id, j));
        }
        self.events[w].push(Event::Done(id));
        Ok(res)
    }

    /// The value slot of `h` in function `w`, with every join its subterm adds. `Err` for what the reading does not
    /// take. There is no wildcard arm: a new `Shape` must say how it moves a value.
    ///
    /// `scan` is what the parent says of this node when it is a closure value: its use node's value, which an `If` hands
    /// to both arms and each lambda makes its parameter count of (`resolve`); `None` for any other position, where a
    /// value takes one parameter.
    fn walk(&mut self, w: usize, h: Hash, scan: Option<usize>) -> Result<usize, Why> {
        self.charge()?;
        tatic_kernel::grow(|| {
            let (store, f) = (self.store, &self.fns[w]);
            let (arity, self_idx, params, ret) = (f.arity, f.is_rec.then_some(f.arity as u32), f.params, f.ret);
            let walks = |fl: &mut Self, hs: &[Hash]| hs.iter().map(|&a| fl.walk(w, a, None)).collect::<Result<Vec<usize>, Why>>();
            Ok(match classify(store, h, arity, self_idx) {
                Shape::If(c, t, e) => {
                    let c = self.walk(w, c, None)?;
                    self.nums.push(c);
                    // the arms of an `If` that is a let's argument or an over-applied head's result are that value
                    let (t, e) = (self.walk(w, t, scan)?, self.walk(w, e, scan)?);
                    self.union(t, e);
                    t
                }
                Shape::SelfCall(hs) => {
                    // the arguments of a self call are the owner's own parameters, which the scan counted (the entry has
                    // no position, so no hash here, and reads count one)
                    let owner = w.checked_sub(1).map(|p| self.terms[p]);
                    for (k, &a) in hs.iter().enumerate() {
                        let scan = owner.map(|o| self.uses.get(o, k));
                        let s = self.walk(w, a, scan)?;
                        self.union(s, params + k);
                    }
                    ret
                }
                Shape::VarCall { var, args, .. } => {
                    let head = self.var(w, var)?;
                    self.call(w, head, &args)?
                }
                Shape::CombinatorCall { root, arity: m, args } => {
                    // the head takes `m` parameters (`classify`): of a lambda's chain what is left is the lambda its body
                    // returns, and only a head that takes its whole chain has its body's value as its result
                    let lam = matches!(store.resolve(root), Term::Abs(_));
                    let (g, _) = self.lambda(w, root, lam.then_some(m))?;
                    self.calls[w].insert(g);
                    let body = self.fns[g + 1].body;
                    // a lambda head called short of its chain returns the rest of it, a closure value the call's context uses
                    let rest = lam && matches!(store.resolve(body), Term::Abs(_));
                    self.fns[g + 1].body_scan = Some(self.uses.get(root, if rest { part(m) } else { RESULT }));
                    let (gparams, gret) = (self.fns[g + 1].params, self.fns[g + 1].ret);
                    let mut slots = Vec::with_capacity(m);
                    for (k, &a) in args[..m].iter().enumerate() {
                        let scan = Some(self.uses.get(root, k));
                        slots.push(self.walk(w, a, scan)?);
                    }
                    for (k, s) in slots.into_iter().enumerate() {
                        self.union(s, gparams + k);
                    }
                    if args.len() == m { gret } else { self.call(w, gret, &args[m..])? }
                }
                Shape::Prim(_, a, b) => {
                    let ops = walks(self, &[a, b])?;
                    let s = self.fresh();
                    self.nums.extend(ops);
                    self.nums.push(s);
                    s
                }
                Shape::Var(v) => self.var(w, v)?,
                Shape::Lit(_) => {
                    let s = self.fresh();
                    self.nums.push(s);
                    s
                }
                Shape::Combinator => {
                    // a `Rec` takes its whole chain whatever the scan says (a call short of it fails `sites_agree`); a
                    // lambda takes the scan's count (one parameter where nothing says more) and returns what is left of
                    // its chain
                    let count = matches!(store.resolve(h), Term::Abs(_)).then(|| scan.map_or(1, |d| resolve(store, d, h)));
                    let (g, a) = self.lambda(w, h, count)?;
                    ensure(a > 0, Why::Misfit)?;
                    self.values.insert(g);
                    let s = self.fresh();
                    self.seeds.push((s, g));
                    if a >= 2 {
                        self.marks.push(s);
                    }
                    s
                }
                Shape::OtherCall(why) => return Err(why),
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
    /// in its head's class, until no class changes. `Why::Steps` past `WALK_STEPS`.
    fn solve(&mut self, nest: &[bool]) -> Result<(), Why> {
        for s in (0..self.sites.len()).filter(|&s| nest[s]) {
            let (last, res) = (*self.sites[s].hops.last().ok_or(Why::Misfit)?, self.sites[s].res);
            self.union(last, res);
        }
        loop {
            let members = self.members();
            let mut changed = false;
            for s in 0..self.sites.len() {
                for (head, args, res) in self.hops(s, nest[s]) {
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
                return Ok(());
            }
        }
    }

    /// Every hop reaches only closures of its width: the hop's argument count against the arity of each closure seeded in
    /// its head's class (so a call read one argument at a time never meets a grouped closure, and one read whole never
    /// meets another width). The scan's classes are meant to make this hold; this is what says it does.
    fn sites_agree(&mut self, nest: &[bool]) -> Result<(), Why> {
        let members = self.members();
        for s in 0..self.sites.len() {
            for (head, args, _) in self.hops(s, nest[s]) {
                let root = self.find(head);
                let ok = members.get(&root).is_none_or(|ms| ms.iter().all(|&g| self.fns[g + 1].arity == args.len()));
                ensure(ok, Why::Width)?;
            }
        }
        Ok(())
    }

    /// No class holds both a closure and a number. A number is born at a literal, an arithmetic result or an entry
    /// parameter, and wanted at an operand, a condition and the entry's result (`nums`); a closure is born at a lambda
    /// (`seeds`); a value moves along the same joins, so the class of a slot holds the births of every value the slot can
    /// ever have. A class with a closure's birth and a number mark is a slot that can hold either: an operand that gets a
    /// closure, an `if` that answers a number on one arm and a closure on the other, an entry that answers a closure:
    /// the reading is `Err(Why::Kind)`. A call whose head's class holds a number and no closure is not refused (an empty table,
    /// which traps), and a class with no birth at all holds no value (dead code).
    fn kinds_agree(&mut self) -> Result<(), Why> {
        let members = self.members();
        for i in 0..self.nums.len() {
            let root = self.find(self.nums[i]);
            ensure(!members.contains_key(&root), Why::Kind)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
