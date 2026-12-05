//! The gate (v0.8; `docs/superpowers/specs/2026-11-10-v08-recursion-once-design.md`, D3, D4): the kernel checks that the
//! instruction list the JIT prints, run on `tatic_wasm`'s machine at n = 64, simulates the source term for every
//! fuel. The statement is `tatic_wasm::machine::statement`'s (trusted); `tatic_wasm::machine::sim::prove` (untrusted)
//! makes the proof. The source side is built from the term, never from `code` (`source_fn`), so a lowering bug cannot
//! cancel itself. Both sides read operators from the one table (`tatic_wasm::wasm::table`, the row's `meaning`), and both guard
//! every Word site by the row's `dom` through the walk's probe (`choose(dom x y, K, z)`), so a wrong
//! row is the table check's to catch (`jit/op_table_tests.rs`), not the gate's. The answer is a `Verdict`: what the
//! source reading takes is `Accepted` or `Rejected` for good; the rest, and a run over `MAX_GATE_WORK` kernel work, is
//! `NotCovered` and goes to `kernel_verify`.

use std::cell::Cell;
use std::collections::BTreeSet;

use tatic_kernel::{scoped, within_work, Expr, OverWork};
use tatic_wasm::encoding::{holds, low_bits};
use tatic_wasm::machine::sim::prove;
use tatic_wasm::machine::source::{src_fn, Src, CELL_BYTES};
use tatic_wasm::machine::statement::{call_cycle, statement, ModEntry, SrcFn};
use tatic_wasm::machine::{shape_check, visit_ins, Class, Dispatch, EnvAccess, Entry, Ins, Machine, Table};

use crate::jit::compile::{CompiledFragment, Item};
use crate::jit::shape::{classify, free_vars, peel, Shape};
use crate::lang::term::{Hash, TermStore};

pub(crate) mod reach;
use reach::{Positions, Reach};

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
/// instruction list, or by the work cap (`MAX_GATE_WORK`, which counts the whole run, machine side too), and goes to
/// `kernel_verify`; for a covered term the verdict is final.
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
/// of its body (`free_vars`), the module's records (a callee's `EnvAccess`), the module's positions (`reach::closures`'s
/// numbering: the closure words are table values, no closure call can reach a closure the call's class lacks) with the
/// function's own `owner` position and the classes of its closure calls, in emission order (`Reach::sites`), whether
/// closure calls are read nested (`Reach::nest`), and the counters of the lambda occurrences and closure calls read so far
/// (the walk's order: each lambda occurrence is the owner's next one, each call draws its class right after its arguments).
struct Reading<'a, 't> {
    table: &'t Table,
    store: &'a TermStore,
    arity: usize,
    width: usize,
    env: EnvAccess,
    caps: Vec<u32>,
    self_idx: Option<u32>,
    records: &'a [Option<&'a Entry>],
    positions: &'a Positions,
    owner: usize,
    sites: &'a [Dispatch],
    nest: bool,
    next_occurrence: Cell<usize>,
    next_site: Cell<usize>,
}

/// The module position of the lambda occurrence `h` the reading meets next in the owner's body, which must be the term
/// the walk numbered there.
fn occurrence(rd: &Reading<'_, '_>, h: Hash) -> Option<usize> {
    let ordinal = rd.next_occurrence.replace(rd.next_occurrence.get() + 1);
    let pos = rd.positions.pos(rd.owner, ordinal)?;
    (rd.positions.terms[pos] == Some(h)).then_some(pos)
}

/// The class of the owner's next closure call, in emission order.
fn next_class(rd: &Reading<'_, '_>) -> Option<Dispatch> {
    rd.sites.get(rd.next_site.replace(rd.next_site.get() + 1)).cloned()
}

/// `head` applied to `hs`: each argument is read, then the call's class is drawn (nested: one after each argument, as the
/// lowering emits one `call_indirect` per hop; flat: one after the last).
fn apply<'t>(rd: &Reading<'_, 't>, head: Src<'t>, hs: Vec<Hash>) -> Option<Src<'t>> {
    let (mut args, mut classes) = (vec![], vec![]);
    for a in hs {
        args.push(parse(rd, a)?);
        if rd.nest {
            classes.push(next_class(rd)?);
        }
    }
    if !rd.nest {
        classes.push(next_class(rd)?);
    }
    Src::apply(rd.table, head, args, classes, rd.nest)
}

/// The variable `v` of the function's scope as a source: a parameter is slot `width - 1 - v` (de Bruijn 0 is the last
/// parameter, written here, not taken from `shape::local_index`); a capture is the rank `j` of `v - base` among
/// `free_vars` (`base` is the arity, or the arity + 1 under `Rec`): slot `j` in a `Direct` record, and in a `Pointer`
/// record the load at byte offset `CELL_BYTES * j` through its env word, slot 0, which reads the memory as it stands
/// (D4's `Record` stores at the same offsets). The self binder is not a value.
fn read_var<'t>(rd: &Reading<'_, 't>, v: u32) -> Option<Src<'t>> {
    let v = v as usize;
    if v < rd.arity {
        return Some(Src::Param(rd.width - 1 - v));
    }
    let rel = u32::try_from(v.checked_sub(rd.arity + usize::from(rd.self_idx.is_some()))?).ok()?;
    let j = rd.caps.iter().position(|&c| c == rel)?;
    match rd.env {
        EnvAccess::Direct => Some(Src::Param(j)),
        EnvAccess::Pointer => Src::op(rd.table, "load", (CELL_BYTES * j as u128) as i64, vec![Src::Param(0)]),
    }
}

/// The literal combinator `h`'s arity and its captures read in this scope, in `free_vars` order.
fn captures<'t>(rd: &Reading<'_, 't>, h: Hash) -> Option<(usize, Vec<Src<'t>>)> {
    let (a, body, is_rec) = peel(rd.store, h)?;
    let caps = free_vars(rd.store, body, a, is_rec).into_iter().map(|v| read_var(rd, v)).collect::<Option<Vec<_>>>()?;
    Some((a, caps))
}

/// The closure word of the combinator `h` (a `Pointer` record at module position `pos`): `or (shl (Record caps) 32) pos`,
/// the lowering's `pack`. `caps` are `h`'s captures read in this scope; none is `Record([])`, `Lit 0`.
fn closure_word<'t>(rd: &Reading<'_, 't>, h: Hash) -> Option<Src<'t>> {
    let (a, caps) = captures(rd, h)?;
    (a > 0).then_some(())?;
    let pos = occurrence(rd, h)?;
    let env = Src::op(rd.table, "shl", 0, vec![Src::record(rd.table, caps)?, Src::Lit(32)])?;
    Src::op(rd.table, "or", 0, vec![env, Src::Lit(pos as u128)])
}

/// `h` as a `Src`. `None` outside what `cps` reads, and where `rd.table` lacks a row the reading needs (each constructor
/// looks its rows up).
fn parse<'t>(rd: &Reading<'_, 't>, h: Hash) -> Option<Src<'t>> {
    let (arity, store) = (rd.arity, rd.store);
    let sub = |h| parse(rd, h);
    let all = |hs: Vec<Hash>| -> Option<Vec<Src<'t>>> { hs.into_iter().map(|a| parse(rd, a)).collect() };
    let args = |hs: Vec<Hash>, want: usize| -> Option<Vec<Src<'t>>> {
        let args = all(hs)?;
        (args.len() == want).then_some(args)
    };
    match classify(store, h, arity, rd.self_idx) {
        Shape::If(c, t, e) => {
            let Shape::Prim(p, a, b) = classify(store, c, arity, rd.self_idx) else { return None };
            Src::cond(rd.table, p.name(), sub(a)?, sub(b)?, sub(t)?, sub(e)?)
        }
        Shape::Var(i) => read_var(rd, i),
        Shape::Lit(v) => Some(Src::Lit((v as u64 as u128) & low_bits(N))),
        Shape::Prim(p, a, b) => {
            rd.table.row(p.name()).is_some_and(|r| r.class == Class::Word).then_some(())?;
            Src::op(rd.table, p.name(), 0, vec![sub(a)?, sub(b)?])
        }
        // a self call passes its own env words, the slots before its parameters, then its arguments
        Shape::SelfCall(hs) => Some(Src::Call(None, (0..rd.width - arity).map(Src::Param).chain(args(hs, arity)?).collect())),
        // a call of a parameter or a capture: a closure call
        Shape::VarCall { var, args: hs, .. } => apply(rd, read_var(rd, var)?, hs),
        // a saturated call of a literal combinator the registry holds (the owner's next lambda occurrence), its captures
        // read in the caller and passed first; past its arity, the result is called. A `Pointer` callee takes one env
        // word, `wrap(Record caps)`, as the lowering's `push_closure_env` pushes it, where a `Direct` callee takes each
        // capture
        Shape::CombinatorCall { root, arity: callee, args: mut hs } => {
            let pos = occurrence(rd, root)?;
            let (_, caps) = captures(rd, root)?;
            let env = rd.records.get(pos).copied().flatten()?.env;
            let lead = match env {
                EnvAccess::Direct => caps,
                EnvAccess::Pointer => vec![Src::op(rd.table, "wrap", 0, vec![Src::record(rd.table, caps)?])?],
            };
            let extra = hs.split_off(callee.min(hs.len()));
            let call = Src::Call(Some(pos), lead.into_iter().chain(args(hs, callee)?).collect());
            if extra.is_empty() {
                return Some(call);
            }
            apply(rd, call, extra)
        }
        // a closure value, packed as the lowering packs it: its captures stored in a record, `extend`ed and shifted into
        // the high half, the position in the low half. A `rec`'s too: its self binder is no capture (`free_vars` starts
        // past it), and a body that uses it as a value is refused by the compiler and by `read_var`
        Shape::Combinator { .. } => closure_word(rd, h),
        _ => None,
    }
}

/// `h`'s arity and its source function for the statement (D4's seam), or `None` when `cps` cannot take the term. `rec`
/// is `h`'s record, whose width and `EnvAccess` (checked against the term by `width_check`) say where its parameters
/// and captures sit; `records` is the module's, for a callee's `EnvAccess`. The closure is built from the term, the
/// table and the gate's reading (`reach.positions` and `sites`) alone, never from the `Ins` list, so a lowering bug
/// cannot cancel itself. `owner` is `h`'s module position: its lambda occurrences are the owner's next ones in the walk's
/// order, and `sites` are the classes of its closure calls in emission order (`Reach::sites[owner]`), every one of which
/// the reading must draw (a count that disagrees is `None`). `nest` is `Reach::nest`: each closure call is read as
/// one-argument `Apply`s, as `compile::build` nests a unary module's. Closures are read always (a row a constructor
/// needs that the table lacks makes the term unread).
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
    nest: bool,
) -> Option<(usize, Box<SrcFn<'s>>)> {
    let (arity, body, is_rec) = peel(store, h)?;
    let caps = free_vars(store, body, arity, is_rec);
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
        nest,
        next_occurrence: Cell::new(0),
        next_site: Cell::new(0),
    };
    let src = parse(&rd, body)?;
    (rd.next_site.get() == sites.len() && positions.pos(owner, rd.next_occurrence.get()).is_none()).then_some(())?;
    let w = Machine { n: N, fw: 0, table };
    Some((arity, src_fn(w, src)))
}

/// The fragment's untyped text is the lowering's scaffolding and nothing else (trusted), run first in `build`. The printed
/// module is the `Item::Text` scaffolding, the typed `tables` (printed as `table` and `elem` lines) and the functions, so a
/// Text that declares a table, an elem segment, a `call_indirect`, a start function, a data segment, an import or another
/// function of its own puts behaviour in the module that the machine and the statement never see. An allowlist of the
/// forms the lowering emits (`(module`, `(memory 0|1)`, `(global $hp`, `(func $alloc`, `(func $f` in the export, `(param`,
/// `(result`, `(local`, `(mut`, `(i32.const` and `(export "hp"|"memory"|"f"`), read by tokens, not text: the head after a
/// paren is found past whitespace and comments (`;;` to the line end, nested `(; ;)`), which WAT allows anywhere, and a
/// string is skipped whole. The allocator's instructions are bare, so a form of any other head is not the lowering's.
/// Each run of adjacent Text items is read as one (a keyword split across two is still one).
fn header_check(frag: &CompiledFragment) -> Result<(), String> {
    /// The index past whitespace and comments from `i`; `None` for a comment that does not end.
    fn trivia(b: &[u8], mut i: usize) -> Option<usize> {
        loop {
            match b.get(i..) {
                Some([c, ..]) if c.is_ascii_whitespace() => i += 1,
                Some([b';', b';', ..]) => i += b[i..].iter().position(|&c| c == b'\n').unwrap_or(b.len() - i),
                Some([b'(', b';', ..]) => {
                    let (mut depth, mut j) = (1, i + 2);
                    while depth > 0 {
                        match b.get(j..)? {
                            [b'(', b';', ..] => (depth, j) = (depth + 1, j + 2),
                            [b';', b')', ..] => (depth, j) = (depth - 1, j + 2),
                            _ => j += 1,
                        }
                    }
                    i = j;
                }
                _ => return Some(i),
            }
        }
    }
    /// The token at `i` (a string whole, an atom up to a delimiter, or one paren) and the index after it.
    fn token(b: &[u8], i: usize) -> Option<(&[u8], usize)> {
        let j = match *b.get(i)? {
            b'"' => {
                let mut j = i + 1;
                while *b.get(j)? != b'"' {
                    j += if b[j] == b'\\' { 2 } else { 1 };
                }
                j + 1
            }
            b'(' | b')' => i + 1,
            _ => i + b[i..].iter().position(|c| c.is_ascii_whitespace() || matches!(c, b'(' | b')' | b'"' | b';')).unwrap_or(b.len() - i).max(1),
        };
        Some((b.get(i..j)?, j))
    }
    fn lowering_text(text: &str) -> bool {
        let b = text.as_bytes();
        if text.contains("call_indirect") {
            return false;
        }
        let mut i = 0;
        loop {
            let Some(at) = trivia(b, i) else { return false };
            if at >= b.len() {
                return true;
            }
            let Some((tok, next)) = token(b, at) else { return false };
            i = next;
            if tok != b"(" {
                continue;
            }
            let Some(h) = trivia(b, i) else { return false };
            let Some((head, after)) = token(b, h) else { return false };
            let Some(a) = trivia(b, after) else { return false };
            let arg = token(b, a).map_or(&b""[..], |(t, _)| t);
            let ok = match head {
                b"module" | b"mut" | b"i32.const" | b"param" | b"result" | b"local" => true,
                b"memory" => matches!(arg, b"0" | b"1"),
                b"global" => arg == b"$hp",
                b"func" => matches!(arg, b"$alloc" | b"$f"),
                b"export" => matches!(arg, b"\"hp\"" | b"\"memory\"" | b"\"f\""),
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
    let mut run = String::new();
    for item in frag.module.iter().map(Some).chain([None]) {
        match item {
            Some(Item::Text(s)) => run.push_str(s),
            _ => {
                if !lowering_text(&run) {
                    return Err("the module's header text is not the lowering's scaffolding: a table, an elem segment, a call_indirect or another form is the typed items' to declare".into());
                }
                run.clear();
            }
        }
    }
    Ok(())
}

/// The registry pairing's width check (trusted), run first in `build`: each record that holds a source has the width the
/// term gives it, `a + |free_vars|` for a `Direct` record and `a + 1` for a `Pointer` one (`a` the source's parameter
/// count; the env words lead the frame). So `parse` reads a capture or a parameter at a slot of the record.
fn width_check(store: &TermStore, frag: &CompiledFragment) -> Result<(), String> {
    for (p, (src, rec)) in frag.sources().iter().zip(frag.records()).enumerate() {
        let (Some(h), Some(rec)) = (src, rec) else { continue };
        let Some((a, body, is_rec)) = peel(store, *h) else { return Err(format!("position {p}: the source is not a function")) };
        let want = a + match rec.env {
            EnvAccess::Direct => free_vars(store, body, a, is_rec).len(),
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
/// `k`th `call_indirect` in emission order names the table (`frag.tables[t]`, the machine's list) that is equal to the owner's `k`th class (`Reach::sites`), and the counts agree. So a statement built
/// from the sources is about the functions the code calls, and `SEnv::call` and `SEnv::call_dyn` find each callee. The
/// widths are `width_check`'s. A table no site names is inert: no instruction of a printed function names it.
fn pairing(frag: &CompiledFragment, reach: &Reach) -> Result<(), String> {
    let (sources, records) = (frag.sources(), frag.records());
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
            if table != class {
                return Err(format!("position {p}, call {k}: table {t} is {table:?}, the source's class is {class:?}"));
            }
        }
    }
    Ok(())
}

/// `(statement, the generator's proof)` for `h` and the module `frag` it compiled to, apart (the measurements time
/// them apart from the check). `Err` is the verdict when there is no statement to build: `NotCovered` when `cps` cannot
/// take the term or one of the registry's callees, or a record has no source term;
/// `Rejected(Shape)` when the records fail the shape check; `Rejected(Pairing)` when the sources are not the records'.
pub(crate) fn build(table: &Table, store: &TermStore, h: Hash, frag: &CompiledFragment) -> Result<(Expr, Result<Expr, String>), Verdict> {
    let (sources, records) = (frag.sources(), frag.records());
    if sources[frag.entry_pos] != Some(h) {
        return Err(Verdict::Rejected(Layer::Pairing, "the entry's source is not the term".into()));
    }
    // the dispatch is typed by width and holds a table, so a closure call reaching a closure the table lacks traps in the
    // code but answers in the term: closures are read only when the gate's own reading of the term gives every call its
    // class (`reach::closures`); the reading also numbers the positions. It depends on the term alone, so a fragment of a
    // term outside the reading is `NotCovered` before the header and width layers (never `Accepted`)
    let Some(reach) = reach::closures(store, h) else {
        return Err(Verdict::NotCovered("the module is outside what the source reading takes: its closure calls cannot be shown to reach only closures of their width".into()));
    };
    // the registry is the gate's numbering, not the compiler's: a registry that differs (two occurrences exchanged, a
    // text slot) would pair the wrong sources with the records
    if sources != reach.positions.terms {
        return Err(Verdict::Rejected(Layer::Pairing, "the registry's terms are not the term's lambda occurrences in the gate's numbering".into()));
    }
    header_check(frag).map_err(|m| Verdict::Rejected(Layer::Pairing, m))?;
    // a wrong width is `Rejected(Pairing)` before `parse` reads at it; the rest of the pairing runs after the shape check
    width_check(store, frag).map_err(|m| Verdict::Rejected(Layer::Pairing, m))?;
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
            (Some(r), Some(t)) => match source_fn(table, store, t, r, &records, p, &reach.positions, &reach.sites[p], reach.nest) {
                Some((_, f)) => Some(f),
                None => return Err(Verdict::NotCovered(format!("position {p} is outside what the source reading takes"))),
            },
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

/// The verdict on `frag`, the compiled form of `h`, at n = 64: `build`'s `Err` as it is; else the generator's refusal is
/// `Rejected(Walk)`, the kernel's `Rejected(Kernel)`, and a proof the kernel accepts `Accepted`. A run that does more
/// than `MAX_GATE_WORK` kernel work, building or checking, stops there and is `NotCovered`.
pub fn gate(table: &Table, store: &TermStore, h: Hash, frag: &CompiledFragment) -> Verdict {
    gate_within(MAX_GATE_WORK, table, store, h, frag)
}

/// `gate` with the work cap `budget` (the census replay's, `proof/tests/replay.rs`, takes a larger or smaller one).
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
