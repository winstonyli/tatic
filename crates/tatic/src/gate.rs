//! The gate is the one prover: a compiled term is installed only on `Verdict::Accepted`, the kernel's check of the
//! emitted instruction list itself (`jit.rs#prove_install`). The model provers this crate once held (a kernel model of
//! the interpreter's and the compiler's readings, per term shape) are deleted; see `docs/proven.md`.
//!
//! The gate (v0.8; `docs/superpowers/specs/2026-11-10-v08-recursion-once-design.md`, D3, D4): the kernel checks that the
//! instruction list the JIT prints, run on `tatic_wasm`'s machine at n = 64, simulates the source term for every
//! fuel. The statement is `tatic_wasm::machine::statement`'s (trusted); `tatic_wasm::machine::sim::prove` (untrusted)
//! makes the proof. The source side is built from the term, never from `code` (`source_fn`), so a lowering bug cannot
//! cancel itself. Both sides read operators from the one table (`tatic_wasm::wasm::table`, the row's `meaning`), and both guard
//! every Word site by the row's `dom` through the walk's probe (`choose(dom x y, K, z)`), so a wrong
//! row is the table check's to catch (`jit/op_table_tests.rs`), not the gate's. The answer is a `Verdict`: what the
//! source reading takes is `Accepted` or `Rejected` for good; the rest, and a run over `MAX_GATE_WORK` kernel work, is
//! `NotCovered`, and the term runs interpreted (`jit.rs#prove_install`).

use std::cell::Cell;
use std::collections::BTreeSet;

use tatic_kernel::{scoped, within_work, Expr, OverWork};
use tatic_wasm::encoding::{holds, low_bits};
use tatic_wasm::machine::sim::prove;
use tatic_wasm::machine::source::{src_fn, Src, CELL_BYTES};
use tatic_wasm::machine::statement::{call_cycle, statement, ModEntry, SrcFn};
use tatic_wasm::machine::{shape_check, visit_ins, Class, Dispatch, EnvAccess, Entry, Ins, Machine, Table};
use tatic_wasm::print::{header_text, FOOTER};

use crate::jit::compile::{CompiledFragment, Item};
use crate::jit::shape::{classify, ensure, is_comparison, peel_at, Shape, Why};
use crate::lang::term::{Hash, TermStore};

pub(crate) mod reach;
use reach::{Positions, Reach};

#[cfg(test)]
pub(crate) mod tests;

const N: usize = 64;

/// The most kernel work (`tatic_kernel::work`, build and check together) the gate spends on a term before it answers
/// `NotCovered`: the smallest power of two above the work of `doubling(12)` (the anchor), which runs under the JIT
/// path's 0.4 s. The anchor does 1.66 M work in about 0.22 s; past it a unit of work cost 130 to 250 ns at or under
/// 1.66 M, so the cap bounds a gate run to about 0.3 to 0.5 s whatever the term's shape (doc 15, "Unary closure calls
/// nested (2026-11-14)", decisions b1 and e1).
pub(crate) const MAX_GATE_WORK: u64 = 1 << 21;
/// The layer that refused a covered term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layer {
    /// The shape check over the module's records (`machine::shape_check`).
    Shape,
    /// The registry's terms do not pair with the records (`pairing`): a source that is not its record's, or a callee
    /// the code calls and the source does not (or the reverse).
    Pairing,
    /// The generator's walk found the machine and the source parting ways.
    Walk,
    /// The generator made a proof and the kernel refused it.
    Kernel,
}

/// The gate's answer. `NotCovered` is decided from the source and the registry-derived module, never from the
/// instruction list, or by the work cap (`MAX_GATE_WORK`, which counts the whole run, machine side too), and the term runs
/// interpreted; for a covered term the verdict is final.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Accepted,
    Rejected(Layer, String),
    NotCovered(String),
}

// holds no `Expr`, so it leaves a `scoped` region as it is
impl tatic_kernel::Escape for Verdict {
    fn escape(self) -> Self {
        self
    }
}

/// What `parse` reads a function body against: the table, the store, the function's parameter count `arity` and
/// self-reference, its record's `width` and `env` (the width `width_check` has passed against the term) and the captures
/// of its body (`Positions::caps`), the module's records (a callee's `EnvAccess`), the module's positions (`reach::closures`'s
/// numbering: the closure words are table values, no closure call can reach a closure the call's class lacks) with the
/// function's own `owner` position and the classes of its closure calls, in emission order (`Reach::sites`), which of its
/// closure calls are read nested (`Reach::nested`, one per call in the walk's order), and the counters of the lambda
/// occurrences and closure calls read so far (the walk's order: each lambda occurrence is the owner's next one, each call
/// draws its form before its arguments and its class right after them).
struct Reading<'a, 't> {
    table: &'t Table,
    store: &'a TermStore,
    arity: usize,
    width: usize,
    env: EnvAccess,
    caps: &'a [u32],
    self_idx: Option<u32>,
    records: &'a [Option<&'a Entry>],
    positions: &'a Positions,
    owner: usize,
    sites: &'a [Dispatch],
    nested: &'a [bool],
    next_occurrence: Cell<usize>,
    next_site: Cell<usize>,
    next_form: Cell<usize>,
}

/// The module position of the lambda occurrence `h` the reading meets next in the owner's body, which must be the term
/// the walk numbered there.
fn occurrence(rd: &Reading<'_, '_>, h: Hash) -> Result<usize, Why> {
    let ordinal = rd.next_occurrence.replace(rd.next_occurrence.get() + 1);
    let pos = rd.positions.pos(rd.owner, ordinal).ok_or(Why::Misfit)?;
    ensure(rd.positions.terms[pos] == Some(h), Why::Misfit)?;
    Ok(pos)
}

/// The class of the owner's next closure call, in emission order.
fn next_class(rd: &Reading<'_, '_>) -> Result<Dispatch, Why> {
    rd.sites.get(rd.next_site.replace(rd.next_site.get() + 1)).cloned().ok_or(Why::Misfit)
}

/// `head` applied to `hs`: the call's form is drawn, each argument is read, then the call's class (nested: one after each
/// argument, as the lowering emits one `call_indirect` per hop; flat: one after the last).
fn apply<'t>(rd: &Reading<'_, 't>, head: Src<'t>, hs: Vec<Hash>) -> Result<Src<'t>, Why> {
    let nested = *rd.nested.get(rd.next_form.replace(rd.next_form.get() + 1)).ok_or(Why::Misfit)?;
    let (mut args, mut classes) = (vec![], vec![]);
    for a in hs {
        args.push(parse(rd, a)?);
        if nested {
            classes.push(next_class(rd)?);
        }
    }
    if !nested {
        classes.push(next_class(rd)?);
    }
    Src::apply(rd.table, head, args, classes).ok_or(Why::Row)
}

/// The variable `v` of the function's scope as a source: a parameter is slot `width - 1 - v` (de Bruijn 0 is the last
/// parameter, written here, not taken from `shape::local_index`); a capture is the rank `j` of `v - base` among
/// the reading's captures (`Positions::caps`; `base` is the arity, or the arity + 1 under `Rec`): slot `j` in a `Direct`
/// record, and in a `Pointer`
/// record the load at byte offset `CELL_BYTES * j` through its env word, slot 0, which reads the memory as it stands
/// (D4's `Record` stores at the same offsets). The self binder is not a value.
fn read_var<'t>(rd: &Reading<'_, 't>, v: u32) -> Result<Src<'t>, Why> {
    let v = v as usize;
    if v < rd.arity {
        return Ok(Src::Param(rd.width - 1 - v));
    }
    let rel = v.checked_sub(rd.arity + usize::from(rd.self_idx.is_some())).ok_or(Why::OwnName)?;
    let j = rd.caps.iter().position(|&c| c as usize == rel).ok_or(Why::Misfit)?;
    match rd.env {
        EnvAccess::Direct => Ok(Src::Param(j)),
        EnvAccess::Pointer => Src::op(rd.table, "load", (CELL_BYTES * j as u128) as i64, vec![Src::Param(0)]).ok_or(Why::Row),
    }
}

/// The literal combinator at module position `pos`: the parameters and the captures the reading counted for it, the
/// captures read in this scope, in the reading's order.
fn captures<'t>(rd: &Reading<'_, 't>, pos: usize) -> Result<(usize, Vec<Src<'t>>), Why> {
    let caps = rd.positions.caps.get(pos).ok_or(Why::Misfit)?.iter().map(|&v| read_var(rd, v)).collect::<Result<Vec<_>, _>>()?;
    Ok((*rd.positions.counts.get(pos).ok_or(Why::Misfit)?, caps))
}

/// The closure word of the combinator `h` (a `Pointer` record at module position `pos`): `or (shl (Record caps) 32) pos`,
/// the lowering's `pack`. `caps` are `h`'s captures read in this scope; none is `Record([])`, `Lit 0`.
fn closure_word<'t>(rd: &Reading<'_, 't>, h: Hash) -> Result<Src<'t>, Why> {
    let pos = occurrence(rd, h)?;
    let (a, caps) = captures(rd, pos)?;
    ensure(a > 0, Why::Misfit)?;
    let env = Src::op(rd.table, "shl", 0, vec![Src::record(rd.table, caps).ok_or(Why::Row)?, Src::Lit(32)]).ok_or(Why::Row)?;
    Src::op(rd.table, "or", 0, vec![env, Src::Lit(pos as u128)]).ok_or(Why::Row)
}

/// `h` as a `Src`, or why not: the cause that puts it outside what `cps` reads, `Why::Row` where `rd.table` lacks a row
/// the reading needs (each constructor looks its rows up).
fn parse<'t>(rd: &Reading<'_, 't>, h: Hash) -> Result<Src<'t>, Why> {
    let (arity, store) = (rd.arity, rd.store);
    let sub = |h| parse(rd, h);
    let args = |hs: Vec<Hash>, want: usize| -> Result<Vec<Src<'t>>, Why> {
        ensure(hs.len() == want, Why::Misfit)?;
        hs.into_iter().map(|a| parse(rd, a)).collect()
    };
    match classify(store, h, arity, rd.self_idx) {
        Shape::If(c, t, e) => {
            let Shape::Prim(p, a, b) = classify(store, c, arity, rd.self_idx) else { return Err(Why::Cond) };
            // a condition that is no comparison is the term's; a comparison the table has no `Bit` row for is the table's
            Src::cond(rd.table, p.name(), sub(a)?, sub(b)?, sub(t)?, sub(e)?).ok_or(if is_comparison(p) { Why::Row } else { Why::Cond })
        }
        Shape::Var(i) => read_var(rd, i),
        Shape::Lit(v) => Ok(Src::Lit((v as u64 as u128) & low_bits(N))),
        Shape::Prim(p, a, b) => {
            let row = rd.table.row(p.name()).ok_or(Why::Row)?;
            ensure(row.class == Class::Word, if is_comparison(p) { Why::CmpValue } else { Why::Row })?;
            Src::op(rd.table, p.name(), 0, vec![sub(a)?, sub(b)?]).ok_or(Why::Row)
        }
        // a self call passes its own env words, the slots before its parameters, then its arguments
        Shape::SelfCall(hs) => Ok(Src::Call(None, (0..rd.width - arity).map(Src::Param).chain(args(hs, arity)?).collect())),
        // a call of a parameter or a capture: a closure call
        Shape::VarCall { var, args: hs, .. } => apply(rd, read_var(rd, var)?, hs),
        // a saturated call of a literal combinator the registry holds (the owner's next lambda occurrence), its captures
        // read in the caller and passed first; past its arity, the result is called. A `Pointer` callee takes one env
        // word, `wrap(Record caps)`, as the lowering's `push_closure_env` pushes it, where a `Direct` callee takes each
        // capture
        Shape::CombinatorCall { root, arity, args: mut hs } => {
            let pos = occurrence(rd, root)?;
            let (callee, caps) = captures(rd, pos)?;
            // the reading's count of the head is the one `classify` gives it
            ensure(callee == arity, Why::Misfit)?;
            let env = rd.records.get(pos).copied().flatten().ok_or(Why::Misfit)?.env;
            let lead = match env {
                EnvAccess::Direct => caps,
                EnvAccess::Pointer => vec![Src::op(rd.table, "wrap", 0, vec![Src::record(rd.table, caps).ok_or(Why::Row)?]).ok_or(Why::Row)?],
            };
            let extra = hs.split_off(callee.min(hs.len()));
            let call = Src::Call(Some(pos), lead.into_iter().chain(args(hs, callee)?).collect());
            if extra.is_empty() {
                return Ok(call);
            }
            apply(rd, call, extra)
        }
        // a closure value, packed as the lowering packs it: its captures stored in a record, `extend`ed and shifted into
        // the high half, the position in the low half. A `rec`'s too: its self binder is no capture (the reading's captures start
        // past it), and a body that uses it as a value is refused by the compiler and by `read_var`
        Shape::Combinator => closure_word(rd, h),
        Shape::OtherCall(why) => Err(why),
    }
}

/// `h`'s arity and its source function for the statement (D4's seam), or why `cps` cannot take the term. `rec`
/// is `h`'s record, whose width and `EnvAccess` (checked against the term by `width_check`) say where its parameters
/// and captures sit; `records` is the module's, for a callee's `EnvAccess`. The closure is built from the term, the
/// table and the gate's reading (`reach.positions` and `sites`) alone, never from the `Ins` list, so a lowering bug
/// cannot cancel itself. `owner` is `h`'s module position: its lambda occurrences are the owner's next ones in the walk's
/// order, and `sites` are the classes of its closure calls in emission order (`Reach::sites[owner]`), every one of which
/// the reading must draw (a count that disagrees is `Why::Misfit`). `nested` is `Reach::nested[owner]`: each closure call it
/// names is read as one-argument `Apply`s, as `compile::build` nests it. Closures are read always (a row a constructor
/// needs that the table lacks makes the term unread, `Why::Row`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn source_fn<'s>(
    table: &'s Table,
    store: &'s TermStore,
    h: Hash,
    rec: &Entry,
    records: &[Option<&Entry>],
    owner: usize,
    positions: &Positions,
    sites: &[Dispatch],
    nested: &[bool],
) -> Result<Box<SrcFn<'s>>, Why> {
    let (arity, body, is_rec) = peel_at(store, h, *positions.counts.get(owner).ok_or(Why::Misfit)?).ok_or(Why::Misfit)?;
    let caps = positions.caps.get(owner).ok_or(Why::Misfit)?.as_slice();
    let rd = Reading {
        table,
        store,
        arity,
        width: rec.width,
        env: rec.env,
        caps,
        self_idx: is_rec.then_some(arity as u32),
        records,
        positions,
        owner,
        sites,
        nested,
        next_occurrence: Cell::new(0),
        next_site: Cell::new(0),
        next_form: Cell::new(0),
    };
    let src = parse(&rd, body)?;
    ensure(rd.next_site.get() == sites.len() && rd.next_form.get() == nested.len() && positions.pos(owner, rd.next_occurrence.get()).is_none(), Why::Misfit)?;
    let w = Machine { n: N, fw: 0, table };
    Ok(src_fn(w, src))
}

/// The fragment's untyped text is the lowering's scaffolding and nothing else (trusted), run first in `build`. The printed
/// module is the `Item::Text` scaffolding, the typed `tables` (printed as `table` and `elem` lines) and the functions, so a
/// Text that declares a table, an elem segment, a `call_indirect`, a start function, a data segment, an import or another
/// function of its own, or an allocator that edits a table or hands out overlapping blocks, puts behaviour in the module that
/// the machine and the statement never see. So the text is exactly `tatic_wasm::print`'s: before the first function
/// `header_text(needs_hp_reset)`, after the last `FOOTER`, none between (adjacent Text items are one run), compared as text, so
/// no tokenizer reads it and no form is allowed that the lowering does not emit.
fn header_check(frag: &CompiledFragment) -> Result<(), String> {
    let mut runs = vec![String::new()];
    for item in &frag.module {
        match item {
            Item::Text(s) => runs.last_mut().expect("one run").push_str(s),
            _ => runs.push(String::new()),
        }
    }
    let last = runs.len() - 1;
    for (i, run) in runs.iter().enumerate() {
        let want = match i {
            0 => header_text(frag.needs_hp_reset),
            _ if i == last => FOOTER.to_string(),
            _ => String::new(),
        };
        if *run != want {
            return Err(format!("the module's header text (run {i}) is not the lowering's scaffolding: a table, an elem segment, a call_indirect or another form is the typed items' to declare"));
        }
    }
    Ok(())
}

/// The registry pairing's width check (trusted), run first in `build`: each record that holds a source has the width the
/// reading gives it, `a + |captures|` for a `Direct` record and `a + 1` for a `Pointer` one (`a` the source's parameter
/// count; the env words lead the frame). So `parse` reads a capture or a parameter at a slot of the record.
fn width_check(frag: &CompiledFragment, positions: &Positions) -> Result<(), String> {
    for (p, (src, rec)) in frag.sources().iter().zip(frag.records()).enumerate() {
        let (Some(_), Some(rec)) = (src, rec) else { continue };
        let (Some(&a), Some(caps)) = (positions.counts.get(p), positions.caps.get(p)) else {
            return Err(format!("position {p}: the reading has no such position"));
        };
        let want = a + match rec.env {
            EnvAccess::Direct => caps.len(),
            EnvAccess::Pointer => 1,
        };
        if want != rec.width {
            return Err(format!("position {p}: the record has width {}, its source needs {want}", rec.width));
        }
    }
    Ok(())
}

/// The registry pairing (trusted): each position holds a source and a record or neither, and the callees the source
/// calls are the positions the record's code calls, and each closure call's class is the table its `call_indirect` names.
/// The static half: the positions of the source's known calls (`Reach::calls`) against the targets of the code's `Call`s,
/// each without the record's own position (a self call). The dynamic half, per call site and not per owner: the owner's
/// `k`th `call_indirect` in emission order names the table (`frag.tables[t]`, the machine's list) that is equal to the owner's `k`th class (`Reach::sites`) less the owner itself (`Dispatch::without`: the source reads the owner first, `SEnv::call_dyn`, so code that does not test for it ahead of the call proves nothing), and the counts agree. So a statement built
/// from the sources is about the functions the code calls, and `SEnv::call` and `SEnv::call_dyn` find each callee. The
/// widths are `width_check`'s. The table list is exactly the distinct classes the sites name: no table that no
/// `call_indirect` names, and no two equal (the lowering numbers one table per distinct class less its owner). An empty class
/// (an empty table, the sites' own) is a table like another.
fn pairing(frag: &CompiledFragment, reach: &Reach) -> Result<(), String> {
    let (sources, records) = (frag.sources(), frag.records());
    let mut named = BTreeSet::new();
    for (p, (src, rec)) in sources.iter().zip(&records).enumerate() {
        let (Some(_), Some(rec)) = (src, rec) else {
            if src.is_some() != rec.is_some() {
                return Err(format!("position {p} holds a source or a record without the other"));
            }
            continue;
        };
        let (mut tables, mut calls) = (vec![], BTreeSet::new());
        visit_ins(&rec.code, &mut |i| match i {
            Ins::CallIndirect(t) => tables.push(*t),
            Ins::Call(j) => {
                calls.insert(*j);
            }
            _ => {}
        });
        calls.remove(&p);
        let mut from_source = reach.calls[p].clone();
        from_source.remove(&p);
        if from_source != calls {
            return Err(format!("position {p}: the source calls {from_source:?}, the code {calls:?}"));
        }
        let classes = &reach.sites[p];
        if tables.len() != classes.len() {
            return Err(format!("position {p}: the code makes {} closure calls, the source {}", tables.len(), classes.len()));
        }
        for (k, (t, class)) in tables.iter().zip(classes).enumerate() {
            let Some(table) = frag.tables.get(*t) else { return Err(format!("position {p}, call {k}: table {t} is past the {} tables", frag.tables.len())) };
            // the owner is guarded out of its own calls' tables: the source reads it first (`SEnv::call_dyn`), the code tests it before the call
            if *table != class.without(p) {
                return Err(format!("position {p}, call {k}: table {t} is {table:?}, the source's class less the owner is {:?}", class.without(p)));
            }
            named.insert(*t);
        }
    }
    if let Some(j) = (1..frag.tables.len()).find(|&j| frag.tables[..j].contains(&frag.tables[j])) {
        return Err(format!("table {j} is a duplicate of an earlier table: the list holds one table per class"));
    }
    if let Some(t) = (0..frag.tables.len()).find(|t| !named.contains(t)) {
        return Err(format!("no call names table {t}: the list holds the classes the sites name and no other"));
    }
    Ok(())
}

/// `(statement, the generator's proof)` for `h` and the module `frag` it compiled to, apart (the measurements time
/// them apart from the check). `Err` is the verdict when there is no statement to build: `NotCovered` when `cps` cannot
/// take the term or one of the registry's callees, or a record has no source term;
/// `Rejected(Shape)` when the records fail the shape check; `Rejected(Pairing)` when the sources are not the records'.
pub(crate) fn build(table: &Table, store: &TermStore, h: Hash, frag: &CompiledFragment) -> Result<(Expr, Result<Expr, String>), Verdict> {
    // `sources` and `records` index by position and keep one function a position: a position past the entry's has no
    // slot, and of two functions at one position the printed module holds both and the reading the last
    let mut held = vec![false; frag.entry_pos + 1];
    for item in &frag.module {
        let Item::Func { pos, .. } = item else { continue };
        match held.get_mut(*pos) {
            None => return Err(Verdict::Rejected(Layer::Pairing, format!("a function at position {pos} is past the entry's, {}", frag.entry_pos))),
            Some(slot) if *slot => return Err(Verdict::Rejected(Layer::Pairing, format!("two functions hold position {pos}"))),
            Some(slot) => *slot = true,
        }
    }
    let (sources, records) = (frag.sources(), frag.records());
    if sources[frag.entry_pos] != Some(h) {
        return Err(Verdict::Rejected(Layer::Pairing, "the entry's source is not the term".into()));
    }
    // the dispatch is typed by width and holds a table, so a closure call reaching a closure the table lacks traps in the
    // code but answers in the term: closures are read only when the gate's own reading of the term gives every call its
    // class (`reach::closures`); the reading also numbers the positions. It depends on the term alone, so a fragment of a
    // term outside the reading is `NotCovered` before the header and width layers (never `Accepted`)
    let reach = reach::closures(store, h).map_err(|why| Verdict::NotCovered(format!("the module is outside what the source reading takes: {why}")))?;
    // the registry is the gate's numbering, not the compiler's: a registry that differs (two occurrences exchanged, a
    // text slot) would pair the wrong sources with the records
    if sources != reach.positions.terms {
        return Err(Verdict::Rejected(Layer::Pairing, "the registry's terms are not the term's lambda occurrences in the gate's numbering".into()));
    }
    header_check(frag).map_err(|m| Verdict::Rejected(Layer::Pairing, m))?;
    // a wrong width is `Rejected(Pairing)` before `parse` reads at it; the rest of the pairing runs after the shape check
    width_check(frag, &reach.positions).map_err(|m| Verdict::Rejected(Layer::Pairing, m))?;
    // a lambda the term uses as a value sits in a table, which holds `Pointer` records
    for &g in &reach.values {
        if records[g].map(|r| r.env) != Some(EnvAccess::Pointer) {
            return Err(Verdict::Rejected(Layer::Pairing, format!("position {g}: a closure value's record is not a Pointer record")));
        }
    }
    let mut fns = Vec::with_capacity(records.len());
    for (p, rec) in records.iter().enumerate() {
        fns.push(match (rec, sources[p]) {
            (None, _) => None,
            (Some(_), None) => return Err(Verdict::NotCovered(format!("the record at position {p} has no source term"))),
            (Some(r), Some(t)) => Some(
                source_fn(table, store, t, r, &records, p, &reach.positions, &reach.sites[p], &reach.nested[p])
                    .map_err(|why| Verdict::NotCovered(format!("position {p} is outside what the source reading takes: {why}")))?,
            ),
        });
    }
    shape_check(table, &records, &frag.tables).map_err(|m| Verdict::Rejected(Layer::Shape, m))?;
    if let Some(p) = call_cycle(&records, &frag.tables) {
        return Err(Verdict::NotCovered(format!("the module's calls form a cycle through position {p}")));
    }
    pairing(frag, &reach).map_err(|m| Verdict::Rejected(Layer::Pairing, m))?;
    let module: Vec<Option<ModEntry>> = records.iter().zip(&fns).map(|(r, f)| Some(ModEntry { entry: (*r)?, src: &**(f.as_ref()?) })).collect();
    let w = Machine { n: N, fw: 0, table };
    Ok((statement(&w, &module, frag.entry_pos, &frag.tables), prove(&w, &module, frag.entry_pos, &frag.tables)))
}

/// Runs `f` with the stack room of a checking thread (`tatic_kernel::with_check_room`): `JitEngine` installs a term
/// under it, so the compile, the type check, the samples and the gate have that room on any calling thread. Here
/// because the kernel is named in `gate.rs` and `gate/` only (`scripts/check/one_prover_check.sh`).
pub(crate) fn with_check_room<R>(f: impl FnOnce() -> R) -> R {
    tatic_kernel::with_check_room(f)
}

/// The verdict on `frag`, the compiled form of `h`, at n = 64: `build`'s `Err` as it is; else the generator's refusal is
/// `Rejected(Walk)`, the kernel's `Rejected(Kernel)`, and a proof the kernel accepts `Accepted`. A run that does more
/// than `MAX_GATE_WORK` kernel work, building or checking, stops there and is `NotCovered`.
pub fn gate(table: &Table, store: &TermStore, h: Hash, frag: &CompiledFragment) -> Verdict {
    gate_within(MAX_GATE_WORK, table, store, h, frag)
}

/// `gate` with the work cap `budget` (the census replay's, `gate/tests/replay.rs`, takes a larger or smaller one).
pub fn gate_within(budget: u64, table: &Table, store: &TermStore, h: Hash, frag: &CompiledFragment) -> Verdict {
    scoped(|| {
        within_work(budget, || match build(table, store, h, frag) {
            Err(v) => v,
            Ok((_, Err(why))) => Verdict::Rejected(Layer::Walk, why),
            Ok((stmt, Ok(proof))) => match holds(&proof, &stmt) {
                Ok(()) => Verdict::Accepted,
                Err(why) => Verdict::Rejected(Layer::Kernel, why),
            },
        })
        .unwrap_or_else(|OverWork| Verdict::NotCovered(format!("over the work budget of {budget}")))
    })
}
