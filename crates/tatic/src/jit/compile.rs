//! Analyses a term in a restricted "first-order arithmetic with
//! self-recursion and closures" fragment of the term language and builds
//! the JIT's IR (`ir.rs`), which `lower_wat.rs` turns into WebAssembly text
//! (WAT) — our formalization of the target machine. `wasmtime` then
//! JIT-compiles that WAT (via Cranelift) to native code.
//!
//! Only a subset of terms fall in this fragment: closed expressions built
//! from `Var`/`Lit`/`Prim`/`If`, fully-saturated self-calls (optionally
//! wrapped in `Rec` for recursion), fully-saturated applications of
//! either a variable (a parameter *or* a captured free variable) or a
//! literal lambda value ("combinator" below, *capturing* or not) holding a
//! closure, and an *over*-applied literal lambda (calling whatever its saturated
//! call returns with more arguments); an *under*-applied lambda takes the arguments it is given and returns the lambda
//! of the rest of its chain, and an under-applied `Rec` is declined (`shape.rs#classify`). A module is in the fragment only if the
//! gate's reading of the term (`gate/reach.rs`, run first by `build`)
//! shows that no hop of a closure call can reach a closure of another width and that no value is both a number and a
//! closure; the reading also numbers the module's positions (one per lambda occurrence), says how many parameters each
//! takes, and gives each call its class and its form: all its arguments at once where its head's class holds a closure
//! of two or more parameters, else one argument at a time (`Reach::nested`).
//! The `Rec` expansion (`specialise.rs#expand_recs`) is tried on a term the reading declines. Anything else (a genuinely
//! free/unbound variable, ...) is rejected with its cause (`shape.rs#Why`), and the
//! caller falls back to the interpreter — the JIT never has to be
//! complete, only sound about what it accepts.
//!
//! This module holds the combinator registry and the builder (`build`); term
//! shape (`classify`) is in `shape.rs`, and what a lambda captures is the reading's
//! (`reach::Positions::caps`). How the IR becomes Wasm --
//! the closure representation, partial application and over-application --
//! is documented where it is implemented, in
//! `lower_wat.rs`'s module docs.

use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

use hashbrown::HashMap;

use crate::jit::ir;
use crate::jit::shape::{Shape, Why, classify, ensure, is_comparison, local_index, peel_at};
use crate::lang::term::{Hash, Term, TermStore};
use crate::gate::reach::{self, Positions, Reach};
use tatic_wasm::machine::{Dispatch, Entry};
use tatic_wasm::print::{print_func, print_tables};

/// One piece of a compiled module, in print order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// Module scaffolding printed verbatim: templates, the export. The tables
    /// are not text: they are `CompiledFragment::tables`.
    Text(String),
    /// A lowered function at module position `pos` (a combinator's index;
    /// the entry's is the combinator count): its record, which the printer
    /// turns into header, body and closing paren, and `source`, the term the
    /// registry holds at that position (the entry's is the compiled term;
    /// `None` until `try_compile` fills it, as `lower` alone knows no terms).
    Func { pos: usize, entry: Entry, source: Option<Hash> },
}

pub struct CompiledFragment {
    pub arity: usize,
    pub module: Vec<Item>,
    /// The module's table list (`Ins::CallIndirect(t)` names `tables[t]`), which `wat` prints before the first function.
    pub tables: Vec<Dispatch>,
    /// Whether the module exports a mutable `"hp"` global (the bump
    /// allocator's next-free-byte pointer) that `jit.rs` must reset to 0
    /// before *every* top-level call. `jit.rs` caches and reuses one
    /// compiled instance across many calls, so without a reset every
    /// closure environment any call allocates would leak forever.
    /// Resetting inside the compiled function itself (say, at `$f`'s
    /// entry) would be unsound: a non-tail self-call is an ordinary `call
    /// $f` that re-enters it from the top, and would free closures created
    /// earlier in the same top-level call that are still needed after the
    /// recursive call returns. Resetting from the host, once per top-level
    /// call, has no such hazard. `false` for a fragment that never
    /// allocates (no allocator, nothing to reset).
    pub needs_hp_reset: bool,
    /// The entry function `$f`'s module position: the combinator count.
    pub entry_pos: usize,
}

impl CompiledFragment {
    /// The module's WAT text.
    pub fn wat(&self) -> String {
        let mut w = String::new();
        let mut printed = false;
        for item in &self.module {
            match item {
                Item::Text(s) => w.push_str(s),
                Item::Func { pos, entry, .. } => {
                    if !std::mem::replace(&mut printed, true) {
                        print_tables(&self.tables, &mut w);
                    }
                    print_func(tatic_wasm::wasm::table(), &self.tables, *pos, self.entry_pos, entry, &mut w)
                }
            }
        }
        w
    }

    /// The entry function `$f`'s record: what the gate proves, so the list proved is the list printed.
    pub fn entry(&self) -> &Entry {
        self.records()[self.entry_pos].expect("every module has an entry function $f")
    }

    /// Every function's record by module position (a combinator's index, the entry last); `None` for a position
    /// no `Item::Func` holds.
    pub fn records(&self) -> Vec<Option<&Entry>> {
        let mut out = vec![None; self.entry_pos + 1];
        for item in &self.module {
            if let Item::Func { pos, entry, .. } = item {
                out[*pos] = Some(entry);
            }
        }
        out
    }

    /// The registered term at each module position (the entry's is the compiled term); `None` where no term is
    /// recorded (a text slot has no source).
    pub fn sources(&self) -> Vec<Option<Hash>> {
        let mut out = vec![None; self.entry_pos + 1];
        for item in &self.module {
            if let Item::Func { pos, source, .. } = item {
                out[*pos] = *source;
            }
        }
        out
    }
}

/// The registry of lambda occurrences found while building a function. Each occurrence is its own combinator, at the
/// module position the gate's reading numbered (`positions`: the owner's position and the occurrence's ordinal in its
/// body, so two equal subterms are two positions); a combinator's arity and its own environment slot layout are the
/// reading's (`Positions::counts` and `Positions::caps`, `layout`); `registered[pos]` says it has been, and `pending`
/// holds ones not yet built (to find what they themselves reference).
struct Combinators<'a> {
    positions: &'a Positions,
    pending: Vec<(Hash, usize)>,
    registered: Vec<bool>,
}

impl<'a> Combinators<'a> {
    fn new(positions: &'a Positions) -> Self {
        Combinators { positions, pending: Vec::new(), registered: vec![false; positions.terms.len()] }
    }

    /// The combinator at `pos`: its arity and its environment layout (slot `j` holds the enclosing scope's variable
    /// `caps[j]`), as the reading gave them.
    fn layout(&self, pos: usize) -> (usize, &'a [u32]) {
        (self.positions.counts[pos], &self.positions.caps[pos])
    }

    /// Registers `h` (a lambda value, i.e. an `Abs`-chain -- or a named
    /// self-recursive value, an `Abs`-chain wrapped in `Rec`), the
    /// `ordinal`th lambda occurrence in `owner`'s body, at the position the
    /// gate's numbering gives it, which it returns. `None` if the numbering
    /// has no such occurrence, holds another term there, or has registered
    /// it already, or if the reading gives it no parameter (a bare closure
    /// value always takes at least one argument -- if it didn't, there'd be
    /// nothing to apply). `is_rec` isn't recorded here -- the loop in
    /// `build_unchecked` re-`peel`s each pending combinator when it
    /// actually builds its body, and determines `self_idx` from that.
    fn register(&mut self, owner: usize, ordinal: usize, h: Hash) -> Result<usize, Why> {
        let pos = self.positions.pos(owner, ordinal).ok_or(Why::Misfit)?;
        ensure(self.positions.terms[pos] == Some(h) && !self.registered[pos] && self.positions.counts[pos] > 0, Why::Misfit)?;
        self.registered[pos] = true;
        self.pending.push((h, pos));
        Ok(pos)
    }
}

/// `build_unchecked` at the positions and the nesting of the gate's reading (`reach::closures`, run first): the IR of `h`
/// (see `ir.rs`), or the cause (`shape.rs#Why`) where the reading or the fragment does not take the term: the reading's
/// first, then the two shapes only the builder refuses (a comparison as a value, an `If` on no comparison). Each
/// closure call has its own form (`Reach::nested`): one argument at a time, or all at once where its head's class
/// holds a closure of two or more parameters; a hop that meets another width is declined, for
/// `compile_specialised`'s `Rec` expansion to try.
/// The registry is read out beside the module: the source term at each combinator index; the reading is returned too,
/// for the tables the lowering prints (`Reach::sites`).
pub(crate) fn build(store: &TermStore, h: Hash) -> Result<(ir::Module, Vec<Option<Hash>>, Reach), Why> {
    let reach = reach::closures(store, h)?;
    let (module, sources) = build_unchecked(store, h, &reach.positions, &reach.nested)?;
    Ok((module, sources, reach))
}

/// Builds the IR for `h` (see `ir.rs`) at the module positions `positions` (`reach::positions`): the whole term-analysis
/// half of compilation, with none of the representation choices. It is one walk: `$f`'s body first, then every registered
/// combinator's body, dequeued in the LIFO order the registry fills; each combinator's index (and therefore its table
/// slot) is the gate's numbering, not the order it is built in. `Err` exactly where the fragment rejects a term, or the
/// numbering does not fit it (`Why::Misfit`), but for the closure width rule: the IR of a term whose closure calls may reach a closure
/// of another width comes back, and the tests lower it to hand the gate such a module (`gate/tests/gate_reach.rs`).
pub(crate) fn build_unchecked(store: &TermStore, h: Hash, positions: &Positions, nested: &[Vec<bool>]) -> Result<(ir::Module, Vec<Option<Hash>>), Why> {
    let (arity, body, is_rec) = positions.counts.last().and_then(|&n| peel_at(store, h, n)).ok_or(Why::Misfit)?;
    ensure(positions.terms[positions.entry()] == Some(h), Why::Misfit)?;
    let mut reg = Combinators::new(positions);
    let entry = build_function(store, arity, body, is_rec, &[], positions.entry(), nested, &mut reg)?;
    let mut lifted: HashMap<usize, ir::Func> = HashMap::new();
    while let Some((h_c, pos)) = reg.pending.pop() {
        let (c_arity, c_body, c_is_rec) = peel_at(store, h_c, positions.counts[pos]).ok_or(Why::Misfit)?;
        let func = build_function(store, c_arity, c_body, c_is_rec, reg.layout(pos).1, pos, nested, &mut reg)?;
        lifted.insert(pos, func);
    }
    let combinators = (0..positions.entry()).map(|pos| lifted.remove(&pos)).collect::<Option<Vec<_>>>().ok_or(Why::Misfit)?;
    Ok((ir::Module { entry, combinators }, positions.terms[..positions.entry()].to_vec()))
}

/// `callee` called on `args`: one call of all of them, or, where the reading says the call is nested, `(f a) b`, one call
/// per argument (a call cannot then reach a closure of another arity). The decompiler folds a call's arguments one
/// application at a time, so either decompiles to the term it was built from.
fn call_unknown(callee: ir::Node, args: Vec<ir::Node>, nested: bool) -> ir::Node {
    if nested {
        return args.into_iter().fold(callee, |f, a| ir::Node::CallUnknown { callee: Box::new(f), args: vec![a] });
    }
    ir::Node::CallUnknown { callee: Box::new(callee), args }
}

/// Everything about the function being built that stays fixed across its
/// body.
struct BuildCtx<'a, 'b> {
    store: &'a TermStore,
    arity: usize,
    self_idx: Option<u32>,
    /// This function's environment layout (the reading's, `Positions::caps`): slot `j`
    /// holds the enclosing scope's relative variable `captures[j]`.
    captures: &'b [u32],
    /// This function's module position, and how many lambda occurrences its body has registered so far: the next one is
    /// the gate's numbering of (owner, ordinal).
    owner: usize,
    registered: Cell<usize>,
    /// The reading's form of each closure call of this function's body, in the walk's order (`Reach::nested[owner]`; a
    /// call past the list, or no list, is read whole), and how many calls the build has met so far.
    nested: &'b [bool],
    calls: Cell<usize>,
}

impl BuildCtx<'_, '_> {
    /// Whether the next closure call of this function's body is read one argument at a time.
    fn next_call_nested(&self) -> bool {
        self.nested.get(self.calls.replace(self.calls.get() + 1)).copied().unwrap_or(false)
    }

    /// Registers `h`, the next lambda occurrence of this function's body, in `reg`.
    fn register(&self, reg: &mut Combinators, h: Hash) -> Result<usize, Why> {
        reg.register(self.owner, self.registered.replace(self.registered.get() + 1), h)
    }
}

#[allow(clippy::too_many_arguments)]
fn build_function(store: &TermStore, arity: usize, body: Hash, is_rec: bool, captures: &[u32], owner: usize, nested: &[Vec<bool>], reg: &mut Combinators) -> Result<ir::Func, Why> {
    let self_idx = is_rec.then_some(arity as u32);
    let ctx = BuildCtx { store, arity, self_idx, captures, owner, registered: Cell::new(0), nested: nested.get(owner).map_or(&[], Vec::as_slice), calls: Cell::new(0) };
    let body = build_node(&ctx, reg, body)?;
    Ok(ir::Func { arity, is_rec, env_len: captures.len(), body })
}

fn build_args(ctx: &BuildCtx, reg: &mut Combinators, args: &[Hash]) -> Result<Vec<ir::Node>, Why> {
    args.iter().map(|&a| build_node(ctx, reg, a)).collect()
}

/// One node. Sub-terms are built in the order their code is emitted, and
/// that order is combinator registration order, which is table-index
/// order (pinned by the golden WAT snapshots, `tests/golden_wat.rs`).
fn build_node(ctx: &BuildCtx, reg: &mut Combinators, h: Hash) -> Result<ir::Node, Why> {
    use ir::Node;
    Ok(match classify(ctx.store, h, ctx.arity, ctx.self_idx) {
        Shape::If(c, t, e) => {
            // The condition must be a direct comparison, a source op that
            // `PrimOp::name` maps to a bit-result row.
            let Term::Prim(cmp, a, b) = ctx.store.resolve(c) else { return Err(Why::Cond) };
            let (cmp, a, b) = (*cmp, *a, *b);
            if !is_comparison(cmp) {
                return Err(Why::Cond);
            }
            let a = build_node(ctx, reg, a)?;
            let b = build_node(ctx, reg, b)?;
            let then = build_node(ctx, reg, t)?;
            let els = build_node(ctx, reg, e)?;
            Node::If { cmp, a: Box::new(a), b: Box::new(b), then: Box::new(then), els: Box::new(els) }
        }
        Shape::SelfCall(args) => Node::SelfCall { args: build_args(ctx, reg, &args)? },
        Shape::VarCall { var, args, .. } => {
            let callee = Node::Read(build_read(ctx, var)?);
            let nested = ctx.next_call_nested();
            call_unknown(callee, build_args(ctx, reg, &args)?, nested)
        }
        Shape::CombinatorCall { root, args, .. } => {
            let idx = ctx.register(reg, root)?;
            let (root_arity, captures) = reg.layout(idx);
            match args.len().cmp(&root_arity) {
                std::cmp::Ordering::Equal => {
                    let env = build_env(ctx, captures)?;
                    Node::CallKnown { f: idx, env, args: build_args(ctx, reg, &args)? }
                }
                std::cmp::Ordering::Greater => {
                    // Over-application: the saturated call's result is
                    // itself called on the remaining arguments.
                    let env = build_env(ctx, captures)?;
                    let sat = Node::CallKnown { f: idx, env, args: build_args(ctx, reg, &args[..root_arity])? };
                    let nested = ctx.next_call_nested();
                    call_unknown(sat, build_args(ctx, reg, &args[root_arity..])?, nested)
                }
                // `classify` gives a head no more parameters than it has arguments (an under-applied `Rec` is an
                // `OtherCall`), and the reading's count is `classify`'s.
                std::cmp::Ordering::Less => return Err(Why::Misfit),
            }
        }
        Shape::OtherCall(why) => return Err(why),
        Shape::Var(i) => Node::Read(build_read(ctx, i)?),
        Shape::Lit(n) => Node::Lit(n),
        Shape::Prim(op, a, b) => {
            if is_comparison(op) {
                return Err(Why::CmpValue); // a comparison is only legal as an `If` condition
            }
            let a = build_node(ctx, reg, a)?;
            let b = build_node(ctx, reg, b)?;
            Node::Arith(op, Box::new(a), Box::new(b))
        }
        Shape::Combinator => {
            let idx = ctx.register(reg, h)?;
            Node::MakeClosure { f: idx, env: build_env(ctx, reg.layout(idx).1)? }
        }
    })
}

/// Resolves absolute variable `v` to one of this function's parameters or
/// one of its environment slots. `Err` if it is neither: a variable the
/// captures do not list, or this function's own self-reference used as a
/// plain value, which the fragment does not support.
fn build_read(ctx: &BuildCtx, v: u32) -> Result<ir::Read, Why> {
    let arity = ctx.arity as u32;
    if v < arity {
        return local_index(v, ctx.arity).map(ir::Read::Param).ok_or(Why::Misfit);
    }
    // Must match the reading's captures (`Positions::caps`, which start
    // past the parameters): `Rec` binds the self-reference at `arity`,
    // before any real capture.
    let capture_base = if ctx.self_idx.is_some() { arity + 1 } else { arity };
    if v < capture_base {
        return Err(Why::OwnName);
    }
    let rel = v - capture_base;
    let slot = ctx.captures.iter().position(|&c| c == rel).ok_or(Why::Misfit)?;
    Ok(ir::Read::Env(slot as u32))
}

/// The reads that fill an environment with layout `captures`. Each entry
/// is a variable of *this* scope: a lambda literal is always found at the
/// top level of the function building it, because every nested lambda is
/// lifted into a combinator of its own.
fn build_env(ctx: &BuildCtx, captures: &[u32]) -> Result<Vec<ir::Read>, Why> {
    captures.iter().map(|&rel| build_read(ctx, rel)).collect()
}

/// A bug in an untrusted pass that the pipeline caught. Never a property of
/// the term: in debug and test builds it panics; in release the term is
/// rejected soundly (the interpreter runs it) and the bug counted, so the
/// release-mode fuzzers can assert none happened.
#[derive(Clone, Copy, Debug)]
pub enum BuilderBug {
    /// `try_compile` found the builder's IR ill-formed (`ir::check`).
    IllFormed,
    /// `try_compile` rejected a well-formed module that did not decompile
    /// back to the source term (`decompile::decompile`): a builder bug, or a
    /// false alarm in the decompiler, and either way a bug.
    Untranslated,
    /// `compile_specialised` discarded a rewrite because `spec_check::check`
    /// rejected its trace: a specialiser or `Rec` expansion bug.
    BadTrace,
}

static BUILDER_BUGS: [AtomicUsize; 3] = [const { AtomicUsize::new(0) }; 3];

/// How many `kind` bugs were caught, process-wide. A process-wide counter
/// rather than a `jit` `Stats` field: `Stats` lives on one `jit::Cache` and
/// only sees calls routed through it, while fuzzers and other direct callers
/// of `try_compile` never touch a `Cache` at all.
pub fn builder_bugs(kind: BuilderBug) -> usize {
    BUILDER_BUGS[kind as usize].load(Ordering::Relaxed)
}

/// Counts a `kind` bug, and panics with `msg` in debug and test builds.
fn builder_bug(kind: BuilderBug, msg: impl FnOnce() -> String) {
    BUILDER_BUGS[kind as usize].fetch_add(1, Ordering::Relaxed);
    if cfg!(debug_assertions) {
        panic!("{}", msg());
    }
}

/// The largest term, counted as a tree, that `try_compile` compiles. The IR
/// has no `let`, so a subterm is emitted once per use, and the checker,
/// decompiler, lowering, wasmtime, sample verification and the provers
/// all walk the result: the whole JIT path costs about 0.4 s at this size,
/// doubling with it. The corpus's largest compiled term is 838 nodes
/// (`docs/related-work/` §47).
const MAX_TREE_NODES: u64 = 16_384;

/// `h`'s size as a tree (every shared subterm counted once per use), or
/// `MAX_TREE_NODES + 1` if that is larger. Linear in the DAG.
pub(crate) fn tree_size(store: &TermStore, h: Hash) -> u64 {
    let cap = MAX_TREE_NODES + 1;
    let mut size: HashMap<Hash, u64> = HashMap::new();
    // Post-order without recursion: a node is sized once its children are.
    let mut stack = vec![(h, false)];
    while let Some((u, children_done)) = stack.pop() {
        if size.contains_key(&u) {
            continue;
        }
        let kids = store.resolve(u).subterms().map(|(k, _)| k);
        if children_done {
            let n = kids.fold(1, |n: u64, k| n.saturating_add(size[&k]));
            size.insert(u, n.min(cap));
        } else {
            stack.push((u, true));
            stack.extend(kids.map(|k| (k, false)));
        }
    }
    size[&h]
}

/// Why `try_compile_why` declined a term. `Decline::further` ranks the variants by how far the term got (the order
/// they are written in), so the pipeline (`compile_specialised_why`) reports the furthest of its attempts. An attempt
/// that has no `Rec` expansion to try adds no decline, so a term every attempt finds too large reads `TooLarge`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decline {
    /// Larger as a tree than `MAX_TREE_NODES`.
    TooLarge,
    /// Outside the compilable fragment, or not read by the gate's reading (`build`), for the cause it names.
    Outside(Why),
    /// A builder bug (`BuilderBug`): an ill-formed or untranslated module, or a class missing from the reading.
    Bug,
    /// The module needs more tables than a wasm module may declare (`lower_wat::MAX_TABLES`): by decision it runs
    /// interpreted (`PARKED.md`, "The 100-table cap").
    TableCap,
}

impl Decline {
    /// The one of two attempts' declines that got further; of two that got as far, the earlier attempt's, so a cause
    /// (`Outside`) is that of the first attempt to get there: the specialised term's before the source term's, each as
    /// it is before its `Rec` expansion.
    fn further(self, later: Decline) -> Decline {
        let rank = |d: Decline| match d {
            Decline::TooLarge => 0,
            Decline::Outside(_) => 1,
            Decline::Bug => 2,
            Decline::TableCap => 3,
        };
        if rank(later) > rank(self) { later } else { self }
    }
}

/// Try to compile `h` as an `arity`-ary numeric function (or, for `arity`
/// `0`, a single closed expression to evaluate once). Returns `None` if
/// `h` (or any combinator value it uses) falls outside the compilable
/// fragment, or is larger as a tree than `MAX_TREE_NODES`: the interpreter
/// runs those. Every accepted module has been decompiled back to `h`.
pub fn try_compile(store: &TermStore, h: Hash) -> Option<CompiledFragment> {
    try_compile_why(store, h).ok()
}

/// `try_compile`, naming the reason it declined.
pub fn try_compile_why(store: &TermStore, h: Hash) -> Result<CompiledFragment, Decline> {
    if tree_size(store, h) > MAX_TREE_NODES {
        return Err(Decline::TooLarge);
    }
    let (m, sources, reach) = build(store, h).map_err(Decline::Outside)?;
    if let Err(e) = ir::check(&m) {
        builder_bug(BuilderBug::IllFormed, || format!("the IR builder produced an ill-formed module for {h:?}: {e}"));
        return Err(Decline::Bug);
    }
    // Translation validation: the IR must mean exactly `h`, up to an
    // arity trap (a `call_indirect` type mismatch on a closure applied at
    // the wrong arity) -- a real runtime distinction the
    // term semantics doesn't model as separate from ordinary evaluation.
    // `jit.rs` doesn't install such a fragment: the gate's closure reading
    // (`gate::reach::closures`) declines it, so it gets no `Accepted`.
    // Sample verification alone would miss one reached only off-sample.
    // A mismatch here is a builder bug like an ill-formed module.
    if crate::verify::decompile::decompile(&m, &mut TermStore::new()) != Some(h) {
        builder_bug(BuilderBug::Untranslated, || format!("the IR for {h:?} failed translation validation: it does not decompile back to the source term"));
        return Err(Decline::Bug);
    }
    let mut frag = crate::jit::lower_wat::lower(&m, &reach.sites)?;
    for item in &mut frag.module {
        if let Item::Func { pos, source, .. } = item {
            *source = if *pos == m.combinators.len() { Some(h) } else { sources[*pos] };
        }
    }
    Ok(frag)
}

/// What `compile_specialised` compiled.
pub struct Compiled {
    pub frag: CompiledFragment,
    /// The store and term the fragment was compiled from: `applied(h, n)` (`spec_check.rs`) or a rewrite of it by
    /// checked traces (βv, distribute, fold, η; see `compile_specialised`). Always the gate's proof term.
    pub term: (TermStore, Hash),
}

/// The one pipeline driver: for calls of `h` at `n` arguments, compile `applied(h, n)` (`spec_check.rs`, trusted: the
/// call, closed over its arguments), specialising it first (`specialise.rs`, untrusted), checking the certificate
/// (`spec_check.rs`, trusted and independent), and compiling the result with `try_compile`. The passes stay separate:
/// `try_compile` is a pure translation whose module decompiles to exactly the term it was given. This function adds
/// only certificate-checked steps from `applied(h, n)` to that term. Each base in turn (the checked specialisation,
/// then `applied(h, n)`) is compiled as it is, or, if that declines, its `Rec`s are expanded
/// (`specialise.rs#expand_recs`), its reverse trace checked, and compiled once
/// more; an expansion that declines, other than at a cause that is not `Why::Kind`, is specialised once, that trace
/// checked, and compiled (`compile_expanded`).
///
/// The claim, stated here once: the installed module decompiles to `t`, `applied(h, n)` answers what `h` answers at
/// `n` arguments (`spec_check.rs`'s header), and `t ≡ applied(h, n)` by at most three checked traces (βv, distribute and
/// fold steps, and η for the `Rec` expansions): `applied → sp.term`, then `e → sp.term` for its expansion `e`, then
/// `e → t` where the expansion is specialised; from `applied` itself (no specialisation applied, or the specialised
/// term and its expansions declined) the first is absent and `e → applied`. That equivalence is not kernel-checked
/// (docs/related-work/ §37).
pub fn compile_specialised(store: &TermStore, h: Hash, n: usize) -> Option<Compiled> {
    compile_specialised_why(store, h, n).ok()
}

/// `compile_specialised`, naming why it declined: the furthest any attempt got (the specialised base, `applied(h, n)`, and the `Rec` expansion
/// of each), so a term whose only compilable form needs too many tables reads `TableCap` whatever the other attempts said.
/// An open `h` has no applied term: `Outside(Why::Open)`.
pub fn compile_specialised_why(store: &TermStore, h: Hash, n: usize) -> Result<Compiled, Decline> {
    let Some((s, a)) = crate::verify::spec_check::applied(store, h, n) else { return Err(Decline::Outside(Why::Open)) };
    let sp = crate::jit::specialise::specialise(&s, a);
    compile_candidate(s, a, sp)
}

/// Compiles `h`, a term of `store` (taken by value: the result's `term` may be it), through the checked specialisation `sp` of it.
fn compile_candidate(store: TermStore, h: Hash, sp: crate::jit::specialise::Specialised) -> Result<Compiled, Decline> {
    let mut furthest = Decline::TooLarge;
    if !sp.trace.is_empty() {
        match crate::verify::spec_check::check(&store, h, &sp.trace, sp.term) {
            // `sp.store` is the specialiser's, but it can't lie about
            // `sp.term`: a store's hashes are the content hashes of what it
            // holds, and the checker accepted that hash.
            Ok(()) => {
                match try_compile_why(&sp.store, sp.term) {
                    Ok(frag) => return Ok(Compiled { frag, term: (sp.store, sp.term) }),
                    Err(why) => furthest = furthest.further(why),
                }
                match compile_expanded(&sp.store, sp.term) {
                    Some(Ok(c)) => return Ok(c),
                    Some(Err(why)) => furthest = furthest.further(why),
                    None => {}
                }
            }
            Err(e) => builder_bug(BuilderBug::BadTrace, || {
                format!("the specialiser produced a trace the checker rejects for {h:?}: step {}: {}", e.step, e.reason)
            }),
        }
    }
    match try_compile_why(&store, h) {
        Ok(frag) => Ok(Compiled { frag, term: (store, h) }),
        Err(why) => match compile_expanded(&store, h) {
            Some(Ok(c)) => Ok(c),
            Some(Err(expanded)) => Err(furthest.further(why).further(expanded)),
            None => Err(furthest.further(why)),
        },
    }
}

/// Expands the `Rec`s of `base` (`specialise.rs#expand_recs`) and compiles the result once its
/// reverse trace checks back to `base`. The order, specialise then expand, is
/// fixed: `specialise.rs#reducible` would contract every wrapper the expansion applied to values its policy moves. That contraction is
/// tried second, on an expansion that declines: where the wrapper is the entry's result, the entry takes the binders
/// left and answers what the `Rec` answers, not a closure. `None` when there is no
/// expansion to try (`expand_recs`): no attempt, so no cause.
fn compile_expanded(store: &TermStore, base: Hash) -> Option<Result<Compiled, Decline>> {
    let c = crate::jit::specialise::expand_recs(store, base)?;
    if let Err(e) = crate::verify::spec_check::check(&c.store, c.term, &c.trace, base) {
        builder_bug(BuilderBug::BadTrace, || {
            format!("the `Rec` expansion produced a trace the checker rejects for {base:?}: step {}: {}", e.step, e.reason)
        });
        return Some(Err(Decline::Bug));
    }
    let why = match try_compile_why(&c.store, c.term) {
        Ok(frag) => return Some(Ok(Compiled { frag, term: (c.store, c.term) })),
        Err(why) => why,
    };
    // The expansion declined: specialise it once, which contracts each wrapper the expansion applied to values
    // (`specialise.rs#reducible`), so `(\x1 .. xn. R x1 .. xn) v1 .. vk` is the lambda of the binders left and, as an
    // entry's result, joins the entry's chain. A third checked trace, `c.term -> sp.term`. Not tried where the
    // expansion stops at a cause other than a value that may be a number or a closure (`Why::Kind`, as when the
    // entry answers a closure): measured over the typed family and the templates, every second attempt that compiles
    // follows a `Kind` (`docs/tier-cycle/`, "The fold step (2026-12-11)"). A decline with no cause is tried as before.
    if matches!(why, Decline::Outside(w) if !matches!(w, Why::Kind)) {
        return Some(Err(why));
    }
    let sp = crate::jit::specialise::specialise(&c.store, c.term);
    if sp.trace.is_empty() {
        return Some(Err(why));
    }
    if let Err(e) = crate::verify::spec_check::check(&c.store, c.term, &sp.trace, sp.term) {
        builder_bug(BuilderBug::BadTrace, || {
            format!("the specialiser produced a trace the checker rejects for the expansion of {base:?}: step {}: {}", e.step, e.reason)
        });
        return Some(Err(Decline::Bug));
    }
    Some(match try_compile_why(&sp.store, sp.term) {
        Ok(frag) => Ok(Compiled { frag, term: (sp.store, sp.term) }),
        Err(contracted) => Err(why.further(contracted)),
    })
}

#[cfg(test)]
mod applied_tests;
#[cfg(test)]
mod tests;
