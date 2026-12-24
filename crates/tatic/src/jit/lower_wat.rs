//! Lowers `ir::Module` to WebAssembly text (WAT), one template per IR node
//! (`Lowering::node`). The module-level text (the bump allocator) is
//! `tatic_wasm::print::header_text`, which the proof gate requires. Every representation choice lives here;
//! `compile.rs` decides only term shape and builds the IR.
//!
//! Every call (`SelfCall`, `CallKnown`) lowers to `Ins::Call(position)`; then
//! each function's tail self calls are rewritten to the loop form (`loop_form`:
//! the arguments written to the parameter slots by `local.set`, then `Br`),
//! which the printer wraps in `loop $top` and the gate proves like a call. Every
//! remaining call prints as `call` (a non-self call chain is a DAG, so its depth
//! is bounded by the module), so tail recursion runs in constant Wasm
//! call-stack depth.
//!
//! ## Closures: real closure conversion, uniform representation
//!
//! Every value in this fragment is a plain `i64`, including a closure
//! value -- but a closure packs *two* things into that one `i64`: a
//! table index (low 32 bits) identifying which compiled function to call
//! (the function's module position, valid in every table of the module),
//! and a pointer into linear memory (high 32 bits) to that closure's
//! *environment* -- the captured values it closed over, laid out as
//! consecutive `i64` slots and allocated by the bump allocator (see
//! `tatic_wasm::print::emit_allocator`) at the point the closure is created. A
//! *non-capturing* lambda ("known function"/"known call" in the compiler
//! literature) still needs no environment at all -- its pointer half is
//! just `0`, a constant, and its env word (slot 0) goes unread -- so this
//! is one uniform representation, not two: every combinator that can be
//! reached through the table takes an `i32` env word as slot 0,
//! whether or not its own body ever reads from it, precisely so a
//! `call_indirect` site never needs to know in advance whether the
//! closure it's calling captures anything. The exception is a capturing
//! combinator nothing reaches through the table -- never packed into a
//! value, never a partial-application root (`direct_only`). It is lambda
//! lifted: it takes its captures as leading `i64` parameters (frame slots
//! `0 ..`, before its own parameters) instead, so calling it allocates
//! nothing.
//!
//! The reading (`Positions::caps`, from `shape::free_indices`) says what a lambda literal captures, relative to
//! its own parameter range, from its body (following *into* further
//! nested lambdas too, since a closure nested inside another one still
//! captures from the very same enclosing scope) -- this becomes the
//! environment's slot layout (`ir::Func::env_len`, and the `env` of every
//! `MakeClosure`/`CallKnown` that creates one). Wherever the IR creates a
//! closure, `push_closure_env` allocates that layout's worth of memory
//! and, slot by slot, stores each captured value's *current* value, one
//! `ir::Read` per slot (`compile::build_read` resolved each to either one
//! of the current function's own parameters or one of *its* own
//! environment slots -- so a closure nested several levels deep captures
//! through as many levels as it needs to, uniformly). A self-recursive
//! value's own self-reference is never treated as a capture (it's bound
//! by `Rec`, resolved separately by `match_self_call`, and never itself a
//! plain readable value) -- the reading excludes it explicitly rather than
//! have it (wrongly) show up as an uncapturable free variable in every
//! recursive function.
//!
//! A closure value can then be *applied* two ways. `CallUnknown` calls one
//! through a `Read` (a parameter *or* a captured free variable, the same
//! either way) with as many arguments as every closure that can flow
//! there takes (`reach::closures`, run first by
//! `compile::build`); its template is Wasm's `call_indirect` through the
//! table of its call site's class (`Dispatch`, carried in
//! `CompiledFragment::tables` and printed by `tatic_wasm::print::print_tables`),
//! unpacking the environment pointer and table index back out of
//! the packed `i64` first. `CallKnown` calls a literal lambda appearing
//! directly in function position (the builder's registry gives it a table
//! slot); its template is an ordinary, statically-known `call`, with a
//! freshly created environment passed as that call's first argument --
//! or, for a lambda-lifted (`direct_only`) callee, the captured values
//! themselves.
//! `MakeClosure`, a lambda passed around as a value it's never applied to
//! (an argument, a branch's result, ...), packs its (possibly-empty)
//! environment and table index into a single `i64` the same way.
//!
//! What's out of scope: capturing an enclosing self-recursive binding's
//! own self-reference as a plain value from a *nested* closure (an honest,
//! structural rejection -- see the reading's self-exclusion -- rather than
//! a special-cased check). This lowering does not check that a value passed
//! into a closure-typed parameter has the arity that parameter's
//! own body expects of it (the gate's reading does, per hop, before a module
//! is built: `reach.rs#sites_agree`) -- `call_indirect`'s own dynamic type check
//! catches a mismatch as a trap, caught safely by `jit.rs`'s sample
//! verification the same way any other compiler bug would be.
//!
//! ## Partial application: a count per lambda occurrence
//!
//! An *under*-applied literal lambda has no node of its own: the gate's reading gives the occurrence as many parameters
//! as the call has arguments (`shape.rs#classify`), and what is left of its chain is the lambda its body returns, so a
//! module reaches this lowering holding only saturated calls and closure values (an under-applied `Rec` is declined). A variable (not
//! a literal lambda) applied with inconsistent arities has no fixed arity to compare against -- see "Mixed-arity
//! closure calls" below. Over-application of a literal lambda is a different, *narrower* problem: `root`'s own
//! identity and arity are still statically known (it's *what its body computes* that isn't) -- see
//! "Over-application" below.
//!
//! ## Over-application: dispatching a saturated call's own result
//!
//! An *over*-applied literal lambda (`root`, own arity `n`, applied to
//! `k > n` arguments) means the *first* `n` arguments saturate `root`
//! itself, and the remaining `k - n` are applied to whatever `root`'s own
//! body evaluates to once called -- which only makes sense if that's
//! itself a closure (e.g. `root = \a b. if a > 0 then (\c. ..) else (\c.
//! ..)`, returning one of two further, possibly-capturing closures
//! depending on `a`). The builder expresses it as a `CallUnknown` whose
//! callee is the saturated `CallKnown`, so it lowers exactly the way
//! calling a closure-typed *variable* does (see above) -- the only
//! difference is that the callee is a freshly computed value rather than
//! one read from a local or capture slot.
//!
//! Nothing here checks that `root`'s body genuinely denotes a closure once
//! applied -- an over-applied literal lambda whose body is a plain `Int`
//! still compiles, into a `call_indirect` on a garbage table index that
//! either traps or (astronomically unlikely) coincidentally lands on some
//! unrelated table entry. `jit.rs` never installs such a term: it isn't
//! simply typed, so `typing::well_typed` declines it before the sample
//! battery runs (`docs/related-work/` §38). Sample verification alone was
//! not enough: it only sees the ill-typed code when a sample reaches it.
//!
//! `call_indirect`'s own operand order needs the callee's packed value
//! split across *both* ends of the call (environment pointer first, table
//! index last, with the `k - n` extra arguments' own lowering -- and any
//! nested closure construction it might trigger -- necessarily
//! happening in between). The `CallUnknown` template lowers its callee
//! once and holds it in a scratch slot across the arguments, a slot below
//! every one an argument's own lowering takes.
//!
//! ## Mixed-arity closure calls
//!
//! A closure call at a width other than its closure's has no single width to
//! lower against: a `call_indirect` through a table of another width traps. A
//! closure-typed variable called with a different number of arguments at
//! different call sites is one such case, a closure of another width flowing
//! into a call through a parameter, a capture, an `If` result or an argument
//! is another. `compile::build` declines a module in which a hop of a
//! closure call can reach a closure of another width (`reach::closures`:
//! one width per hop's class of value flow). A call is one hop of all its
//! arguments where its head's class holds a closure of two or more
//! parameters, else `build` nests it into one-argument hops, each a table of width
//! two, one more than its argument (`Dispatch::width`; `Reach::nested`, a form per call site). The `Rec` expansion
//! (`specialise.rs#expand_recs`) is tried on a source the reading declines, with
//! a checked trace back to the original.

use std::cell::Cell;

use hashbrown::{HashMap, HashSet};

use tatic_wasm::machine::{Class, Dispatch, EnvAccess, Entry, Ins};
use tatic_wasm::print::{header_text, FOOTER};

use crate::jit::compile::{CompiledFragment, Decline, Item};
use crate::jit::ir::{Func, Module, Node, Read};
use crate::lang::term::PrimOp;

#[cfg(test)]
mod templates;

/// Lowers a well-formed module (`ir::check`) to WAT, its closure calls dispatching over `sites`: the class of each
/// owner's `call_indirect`s in emission order, by module position, the entry last (`reach::Reach::sites`, the gate's
/// reading; `testing::width_reach::by_width` for IR no term built). `Err(Bug)` when `sites` has fewer classes for an owner
/// than its closure calls, `Err(TableCap)` when it needs more tables than `MAX_TABLES`: every other rejection happens in `compile::build` or `ir::check`, never here. The table list has
/// one table per distinct class, numbered by the first `call_indirect` emitted for it (the entry is lowered first, then
/// positions `0..n`), holding the class's members.
pub(crate) fn lower(m: &Module, sites: &[Vec<Dispatch>]) -> Result<CompiledFragment, Decline> {
    let n = m.combinators.len();
    let bare = m.used_as_bare_value();
    let direct = direct_only(m, &bare);
    let mut lw = Lowering { direct, sites, tables: Vec::new(), short: false };
    // `$f` is lowered first (the module position order) but printed last.
    let entry = lw.function(n, &m.entry, EnvAccess::Direct);
    let mut combinators = Vec::new();
    for (idx, f) in m.combinators.iter().enumerate() {
        let env = if lw.direct.contains(&idx) { EnvAccess::Direct } else { EnvAccess::Pointer };
        combinators.push(lw.function(idx, f, env));
    }
    if lw.short {
        return Err(Decline::Bug);
    }
    if lw.tables.len() > MAX_TABLES {
        return Err(Decline::TableCap);
    }
    let tables = lw.tables;
    let needs_alloc = m.combinators.iter().enumerate().any(|(idx, f)| f.env_len > 0 && !lw.direct.contains(&idx));
    let mut module = vec![Item::Text(header_text(needs_alloc))];
    module.extend(combinators);
    module.push(entry);
    module.push(Item::Text(FOOTER.to_string()));

    Ok(CompiledFragment { arity: m.entry.arity, module, tables, needs_hp_reset: needs_alloc, entry_pos: n })
}

/// Tables a module may declare (wasmparser's `MAX_WASM_TABLES`): `lower` declines a module whose classes need more.
const MAX_TABLES: usize = 100;

/// Bytes per value slot (an `i64`): the stride of environments and call frames in linear memory.
const WORD_BYTES: usize = 8;

/// Every combinator that is only ever called directly: never packed into a
/// value. Nothing
/// reaches one through the table, so it takes its captures (none, for a
/// closed one) as `i64` parameters (frame slots `0 ..`) ahead of its
/// arguments instead of an environment pointer, and a call to it allocates
/// nothing.
fn direct_only(m: &Module, bare: &HashSet<usize>) -> HashSet<usize> {
    m.combinators.iter().enumerate().filter(|(idx, _)| !bare.contains(idx)).map(|(idx, _)| idx).collect()
}

struct Lowering<'s> {
    /// The combinators that take their captures as parameters
    /// (`direct_only`).
    direct: HashSet<usize>,
    /// The class of each owner's closure calls, in emission order (`lower`'s `sites`).
    sites: &'s [Vec<Dispatch>],
    /// The module's table list so far: one table per distinct class, in the order the classes are first called.
    tables: Vec<Dispatch>,
    /// Whether a closure call had no class in `sites`.
    short: bool,
}

/// The function currently being lowered.
struct FnCx {
    /// Its module position (`Ins::Call`'s operand).
    pos: usize,
    env: EnvAccess,
    /// Its env words, the frame slots before its parameters: its captures for a `Direct` record, the one pointer
    /// for a `Pointer` one.
    env_len: usize,
    /// The next free scratch slot: the frame slots past the width are scratch `i64`s, handed out by `take` and given
    /// back by `release` in stack order. The header declares the ones the body names (`Entry::locals`).
    next: Cell<usize>,
    /// How many closure calls (`call_indirect`s) it has emitted so far: the next one's class is the owner's next one.
    calls: Cell<usize>,
    /// The closure calls in each node of the body, itself included, by address (`closure_calls`): a call reads its
    /// arguments' count here, without walking them again.
    within: HashMap<*const Node, usize>,
}

impl FnCx {
    /// A fresh scratch slot, above every one still held.
    fn take(&self) -> usize {
        let s = self.next.get();
        self.next.set(s + 1);
        s
    }

    /// Gives `s` back: it must be the last one taken.
    fn release(&self, s: usize) {
        assert_eq!(s + 1, self.next.get(), "scratch slots are released in stack order");
        self.next.set(s);
    }
}

impl Lowering<'_> {
    /// The index of the table of the `k`th closure call of function `pos`, in emission order: the table holding its class
    /// (`sites[pos][k]`) less `pos` itself, which the call's guard answers (`guarded`), added on its first use. Past the classes it is
    /// table 0 and `short` is set (`lower` is then `Err(Bug)`).
    fn table_of(&mut self, pos: usize, k: usize) -> usize {
        let Some(class) = self.sites.get(pos).and_then(|s| s.get(k)).map(|c| c.without(pos)) else {
            self.short = true;
            return 0;
        };
        self.tables.iter().position(|d| *d == class).unwrap_or_else(|| {
            self.tables.push(class);
            self.tables.len() - 1
        })
    }

    /// Whether the `k`th closure call of function `pos` has a class that holds `pos`: the call is guarded, `if the head is pos { call pos } else { call_indirect }`.
    fn guarded(&self, pos: usize, k: usize) -> bool {
        self.sites.get(pos).and_then(|s| s.get(k)).is_some_and(|d| d.members.contains(&pos))
    }

    /// A lowered function at module position `pos`: its record (width, env access, body); the printer derives the header.
    /// Its frame is its env words, then its parameters.
    fn function(&mut self, pos: usize, f: &Func, env: EnvAccess) -> Item {
        let env_len = match env {
            EnvAccess::Direct => f.env_len,
            EnvAccess::Pointer => 1,
        };
        let width = env_len + f.arity;
        let mut within = HashMap::new();
        closure_calls(&f.body, &mut within);
        let cx = FnCx { pos, env, env_len, next: Cell::new(width), calls: Cell::new(0), within };
        let mut code = Vec::new();
        self.node(&cx, &f.body, &mut code);
        let code = loop_form(&code, pos, &rev_slots(width));
        Item::Func { pos, entry: Entry { width, env, code }, source: None }
    }

    fn node(&mut self, cx: &FnCx, n: &Node, w: &mut Vec<Ins>) {
        match n {
            Node::Lit(v) => w.push(Ins::konst(*v)),
            Node::Read(r) => read(cx, *r, w),
            Node::Arith(op, a, b) => {
                self.node(cx, a, w);
                self.node(cx, b, w);
                w.push(row_of(*op, Class::Word, "ir::check: Arith carries an arithmetic op (wasm::table)"));
            }
            Node::If { cmp, a, b, then, els } => {
                self.node(cx, a, w);
                self.node(cx, b, w);
                w.push(row_of(*cmp, Class::Bit, "ir::check: If carries a comparison (wasm::table)"));
                let (mut t, mut e) = (Vec::new(), Vec::new());
                self.node(cx, then, &mut t);
                self.node(cx, els, &mut e);
                w.push(Ins::If(t, e));
            }
            Node::SelfCall { args } => {
                // A real call back into this function. Recursion stays
                // inside the running closure instance, so its env words
                // (slots `0 .. env_len`) are forwarded unchanged.
                for k in 0..cx.env_len {
                    w.push(Ins::get(k as i64));
                }
                for a in args {
                    self.node(cx, a, w);
                }
                w.push(Ins::Call(cx.pos));
            }
            Node::CallKnown { f, env, args } => {
                if self.direct.contains(f) {
                    for r in env {
                        read(cx, *r, w);
                    }
                } else {
                    // the callee's slot 0 is an `i32` pointer
                    push_closure_env(cx, env, w);
                    w.push(Ins::row("wrap"));
                }
                for a in args {
                    self.node(cx, a, w);
                }
                w.push(Ins::Call(*f));
            }
            Node::CallUnknown { callee, args } => {
                // `call_indirect` needs the environment pointer (high 32 bits) before the arguments and the
                // table index (low 32 bits) after them, so the head is lowered once and held in a scratch slot
                // across the arguments (D6); the slot is below every one an argument's lowering takes.
                self.node(cx, callee, w);
                let h = cx.take();
                w.push(Ins::set(h as i64));
                w.push(Ins::get(h as i64));
                w.push(Ins::konst(32));
                w.push(Ins::row("shr_u"));
                // the head's calls are emitted, the arguments' come next: this call's class is the one after them
                if !self.guarded(cx.pos, cx.calls.get() + args.iter().map(|a| cx.within[&std::ptr::from_ref(a)]).sum::<usize>()) {
                    w.push(Ins::row("wrap"));
                    for a in args {
                        self.node(cx, a, w);
                    }
                    w.push(Ins::get(h as i64));
                    w.push(Ins::row("wrap"));
                    let t = self.table_of(cx.pos, cx.calls.replace(cx.calls.get() + 1));
                    w.push(Ins::CallIndirect(t));
                    cx.release(h);
                    return;
                }
                // the class holds this function: the env half and the arguments go to scratch slots, then
                // `if low(h) == own { temps; Call(own) } else { temps; call_indirect }`, the table the class less `own`
                // (`Dispatch::without`); `loop_form` turns a tail `Call(own)` into `Set`s and `Br`, so the call takes no frame.
                let temps: Vec<usize> = (0..=args.len()).map(|_| cx.take()).collect();
                w.push(Ins::set(temps[0] as i64));
                for (a, t) in args.iter().zip(&temps[1..]) {
                    self.node(cx, a, w);
                    w.push(Ins::set(*t as i64));
                }
                let t = self.table_of(cx.pos, cx.calls.replace(cx.calls.get() + 1));
                w.push(Ins::get(h as i64));
                w.push(Ins::row("wrap"));
                w.push(Ins::row("extend"));
                w.push(Ins::konst(cx.pos as i64));
                w.push(Ins::row("eq"));
                // slot 0 of a `Pointer` record is an `i32`
                let load: Vec<Ins> = temps.iter().enumerate().flat_map(|(i, t)| [Some(Ins::get(*t as i64)), (i == 0).then(|| Ins::row("wrap"))]).flatten().collect();
                let then = [load.clone(), vec![Ins::Call(cx.pos)]].concat();
                let els = [load, vec![Ins::get(h as i64), Ins::row("wrap"), Ins::CallIndirect(t)]].concat();
                w.push(Ins::If(then, els));
                for t in temps.iter().rev() {
                    cx.release(*t);
                }
                cx.release(h);
            }
            Node::MakeClosure { f, env } => {
                push_closure_env(cx, env, w);
                self.pack(*f, w);
            }
        }
    }

    /// Packs the environment word on the stack (an `i64`, see `push_closure_env`) and combinator `f`'s table index into
    /// the closure word: `env << 32 | f`.
    fn pack(&self, f: usize, w: &mut Vec<Ins>) {
        w.push(Ins::konst(32));
        w.push(Ins::row("shl"));
        w.push(Ins::konst(f as i64));
        w.push(Ins::row("or"));
    }

}

/// The closure calls in `n`, itself included: as many classes of the owner as its lowering uses. Each node's count
/// goes to `within`, by address, so the whole body is walked once.
fn closure_calls(n: &Node, within: &mut HashMap<*const Node, usize>) -> usize {
    let k = usize::from(matches!(n, Node::CallUnknown { .. })) + n.children().into_iter().map(|c| closure_calls(c, within)).sum::<usize>();
    within.insert(n, k);
    k
}

/// Reads `r`: a parameter is slot `env_len + li`; a capture is slot `k` of a `Direct` record, or a load at offset `8k`
/// through the env word in slot 0 of a `Pointer` one.
fn read(cx: &FnCx, r: Read, w: &mut Vec<Ins>) {
    match (r, cx.env) {
        (Read::Param(li), _) => w.push(Ins::get((cx.env_len + li as usize) as i64)),
        (Read::Env(k), EnvAccess::Direct) => w.push(Ins::get(k as i64)),
        (Read::Env(k), EnvAccess::Pointer) => {
            w.push(Ins::get(0));
            w.push(Ins::at("load", (k as usize * WORD_BYTES) as i64));
        }
    }
}

/// Pushes an `i64` environment word holding `env`'s values in slot order (the record's address, extended once and
/// kept in a scratch slot; each store wraps it), or `const 0` (no allocation at all) for an empty environment.
fn push_closure_env(cx: &FnCx, env: &[Read], w: &mut Vec<Ins>) {
    if env.is_empty() {
        w.push(Ins::konst(0));
        return;
    }
    let rec = cx.take();
    alloc(w, env.len() * WORD_BYTES);
    w.push(Ins::row("extend"));
    w.push(Ins::set(rec as i64));
    for (slot, r) in env.iter().enumerate() {
        w.push(Ins::get(rec as i64));
        w.push(Ins::row("wrap"));
        read(cx, *r, w);
        w.push(Ins::at("store", (slot * WORD_BYTES) as i64));
    }
    w.push(Ins::get(rec as i64));
    cx.release(rec);
}

/// The slots a self call's words are written to, top of the stack first: the last word first. `width` is the record's
/// (its env words, then its parameters).
pub(crate) fn rev_slots(width: usize) -> Vec<i64> {
    (0..width as i64).rev().collect()
}

/// The loop form (spec 2026-11-12-proved-loop-form-design.md, B1): `code` with each tail `Call(own)` replaced by a
/// `local.set` at each of `slots` (in order) then `Br`; other calls are left alone.
pub(crate) fn loop_form(code: &[Ins], own: usize, slots: &[i64]) -> Vec<Ins> {
    map_tail_calls(code, &mut |j| (j == own).then(|| slots.iter().copied().map(Ins::set).chain([Ins::Br]).collect()))
}

/// `code` (a body) with each `Call(j)` in tail position replaced by `f(j)` where that returns `Some`; the rest is
/// unchanged. A body is a tail sequence (inside the loop wrapper too: the loop's result is the function's), its last
/// instruction is in tail position, and an `If` in tail position passes it to both arms.
fn map_tail_calls(code: &[Ins], f: &mut dyn FnMut(usize) -> Option<Vec<Ins>>) -> Vec<Ins> {
    fn walk(code: &[Ins], f: &mut dyn FnMut(usize) -> Option<Vec<Ins>>) -> Vec<Ins> {
        let mut out = Vec::with_capacity(code.len());
        for (i, ins) in code.iter().enumerate() {
            let last = i + 1 == code.len();
            match ins {
                Ins::If(t, e) if last => out.push(Ins::If(walk(t, f), walk(e, f))),
                Ins::Call(j) if last => match f(*j) {
                    Some(repl) => out.extend(repl),
                    None => out.push(ins.clone()),
                },
                other => out.push(other.clone()),
            }
        }
        out
    }
    walk(code, f)
}

/// The table row of `op`, which must be of class `class`; `what` is the panic message otherwise.
fn row_of(op: PrimOp, class: Class, what: &str) -> Ins {
    let row = op.row();
    assert_eq!(row.class, class, "{what}");
    Ins::row(row.name)
}

/// `alloc` of `bytes` bytes: the size as an `i32.const` row, then the `alloc` row (the pointer, the bump applied to the
/// memory).
fn alloc(w: &mut Vec<Ins>, bytes: usize) {
    w.push(Ins::at("i32.const", bytes as i64));
    w.push(Ins::row("alloc"));
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) fn instantiate(wat: &str) -> (wasmtime::Store<()>, wasmtime::Instance) {
        let bytes = wat::parse_str(wat).expect("valid wat");
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &bytes).unwrap();
        let mut store = wasmtime::Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
        (store, instance)
    }

    use crate::jit::compile::try_compile;
    use crate::jit::ir::fixtures::{factorial, twice, twice_inc};

    /// The hand-built fixture IR lowers to the same WAT as the builder's IR
    /// for the term (`try_compile` is `lower(build(..))`). This overlaps
    /// `compile::tests::build_produces_the_hand_built_ir_for_each_fixture`;
    /// the independent pin on the lowering is `tests/golden_wat.rs`.
    fn assert_lowers_like_the_builder(fixture: (crate::lang::term::TermStore, crate::lang::term::Hash, crate::jit::ir::Module)) {
        let (s, h, m) = fixture;
        crate::jit::ir::check(&m).unwrap();
        let built = try_compile(&s, h).expect("the builder accepts every fixture");
        let lowered = lower(&m, &crate::testing::width_reach::by_width(&m)).expect("a class for every closure call");
        assert_eq!(lowered.wat(), built.wat());
        assert_eq!(lowered.arity, built.arity);
        assert_eq!(lowered.needs_hp_reset, built.needs_hp_reset);
    }

    #[test]
    fn a_directly_called_capturing_combinator_takes_its_captures_as_parameters() {
        // `capturing_closure_loop`'s `\y. acc + y` is only ever called
        // directly, so `acc` travels as a Wasm parameter and nothing in the
        // module allocates.
        let (_, s, h) = crate::support::samples::corpus().into_iter().find(|(name, ..)| *name == "capturing_closure_loop").unwrap();
        let frag = crate::jit::compile::try_compile(&s, h).unwrap();
        assert!(!frag.needs_hp_reset, "{}", frag.wat());
        assert!(!frag.wat().contains("$alloc"), "{}", frag.wat());
        let c0 = frag.records()[0].expect("$c0 is a record");
        assert_eq!((c0.env, c0.width), (EnvAccess::Direct, 2), "{}", frag.wat());
        let (mut store, instance) = instantiate(&frag.wat());
        let f = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
        for (n, acc) in [(0, 0), (1, 0), (5, 3), (100, -7)] {
            assert_eq!(f.call(&mut store, (n, acc)).unwrap(), crate::lang::eval::apply_term(&s, h, &[n, acc]).unwrap(), "n={n} acc={acc}");
        }
    }

    /// A module with more distinct site classes than a wasm module may have tables is declined by `lower`, not printed
    /// into WAT that fails to instantiate ("tables count exceeds limit of 100").
    #[test]
    fn more_distinct_classes_than_wasm_allows_tables_is_declined() {
        // `n` nested calls of parameter 0, each of its own class.
        let lowered = |n: usize| {
            let mut body = Node::Read(Read::Param(1));
            for _ in 0..n {
                body = Node::CallUnknown { callee: Box::new(Node::Read(Read::Param(0))), args: vec![body] };
            }
            let m = Module { entry: Func { arity: 2, is_rec: false, env_len: 0, body }, combinators: vec![] };
            let sites = vec![(0..n).map(|i| Dispatch { width: 2, members: vec![i] }).collect::<Vec<_>>()];
            lower(&m, &sites)
        };
        let at_cap = lowered(MAX_TABLES).expect("the cap itself is allowed");
        assert_eq!(at_cap.tables.len(), MAX_TABLES);
        assert_eq!(lowered(MAX_TABLES + 1).err(), Some(Decline::TableCap));
    }

    #[test]
    fn factorial_lowers_like_the_builder() {
        assert_lowers_like_the_builder(factorial());
    }

    #[test]
    fn a_closure_parameter_call_lowers_like_the_builder() {
        assert_lowers_like_the_builder(twice());
    }

    #[test]
    fn a_known_call_passing_a_closure_value_lowers_like_the_builder() {
        assert_lowers_like_the_builder(twice_inc());
    }

    /// Only a tail self call becomes the loop form: one followed by more code, one to another position, and one in
    /// the tail of a nested `If` are told apart.
    #[test]
    fn loop_form_rewrites_only_tail_self_calls() {
        let cond = vec![Ins::get(0), Ins::konst(0), Ins::row("le")];
        let lf = |c: &[Ins]| loop_form(c, 0, &rev_slots(2));
        let with = |tail: Vec<Ins>| [cond.clone(), vec![Ins::If(vec![Ins::konst(0)], [vec![Ins::get(0), Ins::get(1)], tail].concat())]].concat();
        let call0 = with(vec![Ins::Call(0)]);
        assert_eq!(lf(&call0), with(vec![Ins::set(1), Ins::set(0), Ins::Br]));
        let not_tail = [vec![Ins::konst(1)], call0.clone(), vec![Ins::row("add")]].concat();
        assert_eq!(lf(&not_tail), not_tail);
        let other = with(vec![Ins::Call(1)]);
        assert_eq!(lf(&other), other);
        let nested = |tail: Vec<Ins>| [cond.clone(), vec![Ins::If(vec![Ins::konst(0)], with(tail))]].concat();
        assert_eq!(lf(&nested(vec![Ins::Call(0)])), nested(vec![Ins::set(1), Ins::set(0), Ins::Br]));
    }

    /// The loop form over env words: a loop `g` reading a capture `k`, called directly (its env as a parameter) and
    /// through `call_indirect` (its env behind a pointer), runs its own body as `br $top` and agrees with `eval`. This
    /// checks the text alone; the gate's verdicts and the runs through `JitEngine::apply` are in `gate::tests::capturing`.
    #[test]
    fn env_word_loops_run_and_match_eval() {
        let terms = [
            ("(lam (k n) ((rec g (m acc) (if (le m 0) acc (g (sub m 1) (add acc k)))) n 0))", false),
            ("(lam (k n) ((rec f (i h) (if (le i 0) (h n 0) (f (sub i 1) h))) 1 (rec g (m acc) (if (le m 0) acc (g (sub m 1) (add acc k))))))", true),
        ];
        for (src, indirect) in terms {
            let mut s = crate::lang::term::TermStore::new();
            let h = crate::support::samples::source(&mut s, src);
            let frag = try_compile(&s, h).unwrap_or_else(|| panic!("{src}: compiles"));
            let wat = frag.wat();
            let records = frag.records();
            let g = if indirect {
                let ptr: Vec<usize> = (0..records.len()).filter(|&p| records[p].is_some_and(|e| e.env == EnvAccess::Pointer)).collect();
                assert_eq!(ptr.len(), 1, "{src}: one record behind a pointer: {ptr:?}\n{wat}");
                ptr[0]
            } else {
                0
            };
            let want = if indirect { EnvAccess::Pointer } else { EnvAccess::Direct };
            assert_eq!(records[g].expect("g is a record").env, want, "{src}\n{wat}");
            let label = if g == frag.entry_pos { "$f".to_string() } else { format!("$c{g}") };
            let start = wat.find(&format!("(func {label} ")).unwrap_or_else(|| panic!("{src}: {label}\n{wat}"));
            let text = &wat[start..wat[start + 1..].find("(func").map_or(wat.len(), |i| start + 1 + i)];
            assert!(text.contains("br $top"), "{src}: g loops\n{wat}");
            let (mut store, instance) = instantiate(&wat);
            let f = instance.get_typed_func::<(i64, i64), i64>(&mut store, "f").unwrap();
            for k in [-3, 0, 7] {
                for n in (0..20).chain([100_000]) {
                    let got = f.call(&mut store, (k, n)).unwrap();
                    assert_eq!(Ok(got), crate::lang::eval::apply_term(&s, h, &[k, n]), "{src}: k={k} n={n}");
                }
            }
        }
    }
}
