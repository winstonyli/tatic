//! The machine: programs as kernel data (docs/tier-cycle/, "Wasm programs as kernel data, kept"; option B of "Formalizing the target machine" there),
//! over a `Table` of rows (`wasm::table` is the wasm one).
//!
//! A program is a Church-encoded instruction tree typed by its start and end stacks,
//! `Prog S T = Pi F:(Sort2 -> Sort2). F T -> const -> word -> bit -> unary -> mem11 -> mem20 -> if -> call -> call_indirect -> set -> br -> F S` (one leaf
//! constructor per row class, in `ctor_list` order), where each
//! constructor takes the rest of the program (`const : Pi A. Op -> F (V,A) -> F A`, with the operand
//! `Op = Fr -> Pi R:Sort0. (V -> R) -> R` handing its word to a continuation; `word : Pi A. (V -> V -> V) ->
//! (V -> V -> Bv_1) -> F (V,A) -> F (V,V,A)` also takes the row's domain). Its meaning `M p R k` interprets `F A` as `Fr -> A -> Mem -> R` for an answer type `R : Sort0`: words are width-n Church vectors
//! (`encoding.rs`), stacks are nested `Sigma` pairs, the locals are a frame `Fr = V^fw x V` of nested word pairs
//! passed into every interpreter and on to the rest of the program (a `const`-class operand projects it; a
//! `set`-class operand rebuilds it with one slot replaced), memory is the abstract
//! `Mem` of the statement's binders `Mem al nx ld st` (`statement.rs`) that the `alloc`, `load` and `store` rows read and write (`Mem11` and `Mem20`), and an `if` chooses between its two continuations by its one-bit
//! condition (`choose`, as only the taken branch runs). A `word` site is guarded the same way: `choose(dom x y,
//! rest(op x y), z)`, with `z` the statement's out-of-fuel answer (`MeaningEnv::z`). Nothing is postulated.
use super::*;

/// `CH : Pi R:Sort0. Bv1 -> R -> R -> R`, the type of `choose_fn` and of the probe that stands for it.
pub fn ch_ty() -> Expr {
    pi(sort(0), arrow(bv_ty(1), arrow(var(0), arrow(var(0), var(0)))))
}

/// `\R w x y. w (Lift R) (\c Y g. g (c R x y)) R id`, with `Lift R = Pi Y:Sort0. (R -> Y) -> Y`, closed: the one
/// definition of the choice. A one-bit word opens only at Sort1, and `Lift R` carries the Sort0 answer through it.
///
/// A choice is built as the probe `CH R w x y`, never an unfolded copy: the arguments (a branch holds the rest of the
/// program) are neither shifted under the choice's binders when built nor again when a conversion reduces it. The
/// statement and the proof are both built under `CH` and get this term for it only at the end, so they state the very
/// same terms and the kernel's final comparison finds them equal without reducing a thing (a chain of `n` branches
/// cost `n^2` shifts when it unfolded them; `Cx::lift` would otherwise lift a continuation over `CH` on one side and not
/// on the other, `docs/tier-cycle/`, "Unary closure calls nested (2026-11-14)").
pub fn choose_fn() -> Expr {
    Cx::default().lam(sort(0), |c, r| {
        c.lam(bv_ty(1), |c, w| {
            c.lam(c.at(r), |c, x| {
                c.lam(c.at(r), |c, y| {
                    let (r, w, x, y) = (c.at(r), c.at(w), c.at(x), c.at(y));
                    let lift = pi(sort(0), arrow(arrow(shift(&r, 0, 1), var(0)), var(0)));
                    let k = lam(bool0(), lam(sort(0), lam(arrow(shift(&r, 0, 2), var(0)),
                        app(var(0), app3(var(2), shift(&r, 0, 3), shift(&x, 0, 3), shift(&y, 0, 3))))));
                    apps(w, vec![lift, k, r, lam(r, var(0))])
                })
            })
        })
    })
}

/// An interpreter case's body from `A`, its operator if any, `rest`, the frame, the stack and the memory.
type Body<'a> = dyn Fn(&mut Cx, At, &[At], At, At, At, At) -> Expr + 'a;

/// What a stack slot holds: an n-bit word or a one-bit word (a compare's result).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum K {
    W,
    B,
}

/// The shape of a row: its stack effect and the constructor class it is built through. `Const` is 0 to 1 with a word
/// result, `Word` 2 to 1 word-valued and guarded by its row's domain, `Bit` 2 to 1 bit-valued and unguarded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Const,
    Word,
    Bit,
    /// Pops one word and writes it to a parameter slot of the frame (operand: the slot); pushes nothing.
    Set,
    /// Pops one word and pushes one word, unguarded (no domain, no operand): `wrap`, `extend`.
    Unary,
    /// Pops one word and pushes one, over the abstract memory (the statement's `Mem al nx ld st`): the operator takes
    /// the memory and answers a word and the memory after.
    Mem11,
    /// Pops two words and pushes none, over the abstract memory: the operator answers the memory after.
    Mem20,
}

impl Class {
    /// How many words the row pops.
    pub fn pops(self) -> usize {
        match self {
            Class::Const => 0,
            Class::Set | Class::Unary | Class::Mem11 => 1,
            Class::Word | Class::Bit | Class::Mem20 => 2,
        }
    }
    /// What the row leaves on the stack, if anything.
    pub fn push(self) -> Option<K> {
        match self {
            Class::Const | Class::Word | Class::Unary | Class::Mem11 => Some(K::W),
            Class::Bit => Some(K::B),
            Class::Set | Class::Mem20 => None,
        }
    }
    /// Whether the row's operator reads and writes the abstract memory.
    pub fn is_memory(self) -> bool {
        matches!(self, Class::Mem11 | Class::Mem20)
    }
}

/// One leaf instruction: its name, class, kernel meaning and printed line. `meaning(c, m, operand)` is the
/// constructor's operand: for `Const` a function of the frame that hands its word (a constant, or a projection of the
/// frame) to a continuation (`Machine::operand_ty`; a plain `Fr -> V` left the redex `op fr` in every stack value, and
/// conversion blew up), for `Set` the frame with the operand's slot replaced (`Machine::setter`), for `Word`/`Bit` the
/// closed circuit (`operand` is 0). `dom` is the domain's circuit, read only at Word sites (`ops::Dom`). `value(n, x, y)` is a
/// `Word`/`Bit` row's meaning at width `n` on `n`-bit operands held sign-extended in `i64`, read mod 2^n (a bit row
/// answers 0 or 1), `None` outside its domain: the interpreter runs it at 64 bits, and tatic's table check holds it to
/// the circuit at every width it checks, and to the domain circuit and wasmtime. Other rows have none.
#[derive(Clone, Copy)]
pub struct Row {
    pub name: &'static str,
    pub class: Class,
    pub meaning: fn(&mut Cx, &Machine, i64) -> Expr,
    pub dom: crate::ops::Dom,
    pub value: Option<fn(usize, i64, i64) -> Option<i64>>,
    pub line: fn(i64) -> String,
    /// The operand is a frame slot index (`local.get`, `local.set`).
    pub frame_slot: bool,
}

/// A row prints as its name (its meaning and line are functions): a `Src` holding a row handle derives `Debug`.
impl std::fmt::Debug for Row {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name)
    }
}

/// The low `n` bits of `x`, unsigned: an `n`-bit operand of a row's `value` read without its sign.
pub fn low(n: usize, x: i64) -> u64 {
    if n == 64 { x as u64 } else { x as u64 & ((1u64 << n) - 1) }
}

impl Row {
    /// Whether the row's printed line depends on its operand `k` (a constant or a slot); a row admits an operand
    /// exactly where its line prints it, the others take 0.
    pub fn reads_operand(&self, k: i64) -> bool {
        (self.line)(k) != (self.line)(0)
    }
}

/// A backend's leaf instructions, by name.
pub struct Table {
    rows: Vec<Row>,
}

impl Table {
    /// Panics on a duplicate name.
    pub fn new(rows: Vec<Row>) -> Table {
        for (i, r) in rows.iter().enumerate() {
            assert!(rows[..i].iter().all(|q| q.name != r.name), "duplicate row {:?}", r.name);
        }
        Table { rows }
    }
    pub fn row(&self, name: &str) -> Option<&Row> {
        self.rows.iter().find(|r| r.name == name)
    }
    /// Whether the row `name` takes a frame slot as its operand (`Row::frame_slot`); a name with no row does not.
    pub fn frame_slot(&self, name: &str) -> bool {
        self.row(name).is_some_and(|r| r.frame_slot)
    }
    /// The row names, in table order.
    pub fn names(&self) -> Vec<&'static str> {
        self.rows.iter().map(|r| r.name).collect()
    }
}

/// An instruction of a function body (spec 2026-11-08-v07-straight-line-gate-design.md, section 2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ins {
    /// A table row; a 2-to-1 row carries operand 0.
    Row { name: &'static str, operand: i64 },
    If(Vec<Ins>, Vec<Ins>),
    /// `call` to the module position `j` (the printer has no tail rule; the JIT's lowering
    /// rewrites a tail call to the function's own position to the loop form, `Set`s then `Br`): pops the callee's
    /// width in words, pushes one. Its meaning continues into the callee environment's entry `j`, then the rest.
    Call(usize),
    /// `call_indirect $t{t}`, the field `t` being an index into the module's table list (`Dispatch`; printed always as
    /// `call_indirect`, never the tail form): pops the index word, then `w` words, `w` the table's width (the environment
    /// word deepest, then the arguments), which become the callee's slots `0..w`, and pushes one word. Its meaning
    /// dispatches on the index over the table's members; an index outside them answers `z`, as wasm traps on it.
    CallIndirect(usize),
    /// `br $top`: restart the function's own entry on the current frame with the activation's own return continuation.
    /// Typed like a `Call` with no arguments (pushes one word); its meaning ignores the stack under it and the code
    /// after it, which the printed function never reaches.
    Br,
}

/// The one place a table row instruction is built (`bash scripts/check/ins_row_check.sh` fails on a literal `Ins::Row`
/// construction or a local builder anywhere else). They check nothing, so a test builds an ill-formed row the same way.
impl Ins {
    /// The row `name` at operand `operand`.
    pub fn at(name: &'static str, operand: i64) -> Ins {
        Ins::Row { name, operand }
    }
    /// The row `name`, operand 0 (a 2-to-1 row, or one that prints no operand).
    pub fn row(name: &'static str) -> Ins {
        Ins::at(name, 0)
    }
    /// `local.get` of frame slot `i`.
    pub fn get(i: i64) -> Ins {
        Ins::at("local.get", i)
    }
    /// `local.set` of frame slot `i`.
    pub fn set(i: i64) -> Ins {
        Ins::at("local.set", i)
    }
    /// `const v`.
    pub fn konst(v: i64) -> Ins {
        Ins::at("const", v)
    }
}

/// One table of a module's table list: the callee width `width` of the closure calls that name it (the environment word
/// and the arguments), and the positions `members` (sorted) a call through it may enter. `width` is kept beside the
/// members because a table can be empty, and an empty table has no member to give it. Printed as a wasm table
/// (`print::print_tables`) holding exactly its members, so `call_indirect` through it traps outside them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dispatch {
    pub width: usize,
    pub members: Vec<usize>,
}

impl Dispatch {
    /// The class less position `p`: the table of a closure call whose owner `p` is guarded out (`SEnv::call_dyn`, `gate.rs#pairing`).
    pub fn without(&self, p: usize) -> Dispatch {
        Dispatch { width: self.width, members: self.members.iter().copied().filter(|m| *m != p).collect() }
    }
}

/// How a function reaches its captures: `Direct` as leading frame slots (its env words, then its parameters); `Pointer`
/// through slot 0, a pointer to its environment slots in linear memory. The record's env-word count is not stated; the
/// gate's registry pairing checks the width against the term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvAccess {
    Direct,
    Pointer,
}

/// A function of a module: its width (the words it pops: its env words, then its parameters), how it reaches its
/// captures, and its body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub width: usize,
    pub env: EnvAccess,
    pub code: Vec<Ins>,
}

impl Entry {
    /// The frame's slot count: the width, or one past the largest slot a `frame_slot` row of `table` names, at any
    /// depth. The slots past the width are scratch `i64`s; nothing stores this.
    pub fn locals(&self, table: &Table) -> usize {
        let mut n = self.width;
        visit_ins(&self.code, &mut |i| {
            if let Ins::Row { name, operand } = i {
                if table.frame_slot(name) {
                    n = n.max(usize::try_from(*operand).map_or(0, |o| o + 1));
                }
            }
        });
        n
    }
}

/// The shape check (trusted; the gate runs it before any statement exists): every record's body runs from `[]` to
/// `[word]`, holds no unknown row, reads and writes (`frame_slot` rows) only slots below its own
/// record's width, and calls only positions that have a record. A `Call` pops the callee's whole width, its env word
/// included, so a direct call into a `Pointer` record is shaped like any other; a `CallIndirect(t)` pops its table's
/// width plus the index, and a `t` past `tables` is an error. `records` is by module position;
/// `None` is scaffolding with no body.
pub fn shape_check(table: &Table, records: &[Option<&Entry>], tables: &[Dispatch]) -> Result<(), String> {
    let arities: Vec<Option<usize>> = records.iter().map(|r| r.map(|e| e.width)).collect();
    for (pos, e) in records.iter().enumerate() {
        let Some(e) = e else { continue };
        runs_to_word(table, &e.code, &arities, tables).map_err(|m| format!("position {pos}: {m}"))?;
        // a scratch slot sits past the width, and a body of n instructions can name at most n of them
        let mut n = 0;
        visit_ins(&e.code, &mut |_| n += 1);
        let bound = e.width + n;
        let mut bad = None;
        visit_ins(&e.code, &mut |i| {
            if let Ins::Row { name, operand } = i {
                if table.frame_slot(name) && usize::try_from(*operand).map_or(true, |i| i >= bound) {
                    bad.get_or_insert(format!("{name} {operand} is out of the {bound} slots (width {} and {n} instructions)", e.width));
                }
            }
        });
        if let Some(m) = bad {
            return Err(format!("position {pos}: {m}"));
        }
    }
    Ok(())
}

/// Whether `code` is a body: a list the machine runs from `[]` to `[word]`, its calls naming positions of the module.
/// The shape check's test of each record, and what `sim::prove` asks of a body before generating anything.
pub fn runs_to_word(table: &Table, code: &[Ins], arities: &[Option<usize>], tables: &[Dispatch]) -> Result<(), String> {
    let end = shape(table, code, vec![], arities, tables)?;
    if end != vec![K::W] {
        return Err(format!("the body ends on {end:?}, not one word"));
    }
    Ok(())
}

/// The one stack analysis: the stack after `code` from `st` (top first), or why the
/// code is ill formed. `arities[j]` is the number of words module position `j` pops (`None`: no such callee).
fn shape(table: &Table, code: &[Ins], mut st: Vec<K>, arities: &[Option<usize>], tables: &[Dispatch]) -> Result<Vec<K>, String> {
    let pop = |st: &mut Vec<K>, want: &[K]| {
        if !st.starts_with(want) {
            return Err(format!("stack {st:?} lacks {want:?}"));
        }
        st.drain(..want.len());
        Ok(())
    };
    // `n` words off the top: a count, never a vector of that size (a table's width is the fragment's, so untrusted)
    let pop_words = |st: &mut Vec<K>, n: usize| {
        if st.len() < n || st[..n].iter().any(|k| *k != K::W) {
            return Err(format!("stack {st:?} lacks {n} words"));
        }
        st.drain(..n);
        Ok(())
    };
    for ins in code {
        match ins {
            Ins::Row { name, operand } => {
                let Some(row) = table.row(name) else { return Err(format!("unknown row {name:?}")) };
                if !row.reads_operand(*operand) && *operand != 0 {
                    return Err(format!("row {name:?} takes no operand, got {operand}"));
                }
                pop(&mut st, &[K::W, K::W][..row.class.pops()])?;
                if let Some(k) = row.class.push() {
                    st.insert(0, k)
                }
            }
            Ins::If(t, e) => {
                // Printed as `if (result i64)`: each arm starts on an empty stack and leaves one word.
                pop(&mut st, &[K::B])?;
                for (arm, c) in [("then", t), ("else", e)] {
                    let out = shape(table, c, vec![], arities, tables)?;
                    if out != [K::W] {
                        return Err(format!("the {arm} arm ends on {out:?}, not one word from an empty stack"));
                    }
                }
                st.insert(0, K::W)
            }
            // typed like a 0-argument `Call` (pushes one word); `br $top` never falls through, so the code after it is
            // dead in the printed function and its meaning ignores it
            Ins::Br => st.insert(0, K::W),
            Ins::Call(j) => {
                let Some(Some(n)) = arities.get(*j) else { return Err(format!("call to position {j}, which has no arity")) };
                pop_words(&mut st, *n)?;
                st.insert(0, K::W)
            }
            Ins::CallIndirect(t) => {
                let Some(d) = tables.get(*t) else { return Err(format!("call_indirect through table {t}, past the {} tables", tables.len())) };
                pop_words(&mut st, d.width.saturating_add(1))?;
                st.insert(0, K::W)
            }
        }
    }
    Ok(st)
}

/// Calls `f` on every instruction of `code`, in order, recursing into the arms of an `If` after the `If` itself.
pub fn visit_ins(code: &[Ins], f: &mut dyn FnMut(&Ins)) {
    for i in code {
        f(i);
        if let Ins::If(t, e) = i {
            visit_ins(t, f);
            visit_ins(e, f)
        }
    }
}

/// Whether `code` holds a `Br` at any depth (the loop form's restart).
pub fn holds_br(code: &[Ins]) -> bool {
    let mut br = false;
    visit_ins(code, &mut |i| br |= matches!(i, Ins::Br));
    br
}

/// The tables `code`'s `CallIndirect(t)`s name, as `(t, tables[t])` ascending and distinct: every instruction at any depth
/// (an `If`'s arms and code after a `Br` included), a `t` past `tables` skipped (`shape_check` has refused it). The one list
/// of what a piece's closure calls can enter: `callees`' dynamic edges, `statement.rs#widen`'s widest closure call and the
/// `call_indirect` arm's chains (`MeaningEnv::named`) read it, so the edges, the frame width and the arm agree (spec D1a).
pub fn named_tables<'a>(code: &[Ins], tables: &'a [Dispatch]) -> Vec<(usize, &'a Dispatch)> {
    let mut named = vec![];
    visit_ins(code, &mut |i| {
        if let Ins::CallIndirect(t) = i {
            named.push(*t)
        }
    });
    named.sort_unstable();
    named.dedup();
    named.into_iter().filter_map(|t| tables.get(t).map(|d| (t, d))).collect()
}

/// The positions entry `k`'s code calls other than `k` itself, sorted and distinct: its static `Call` targets and the
/// members of the tables it names (`named_tables`).
pub fn callees(k: usize, code: &[Ins], tables: &[Dispatch]) -> Vec<usize> {
    let mut out = vec![];
    visit_ins(code, &mut |i| {
        if let Ins::Call(j) = i {
            out.push(*j)
        }
    });
    out.extend(named_tables(code, tables).into_iter().flat_map(|(_, d)| d.members.iter().copied()));
    out.retain(|j| *j != k);
    out.sort_unstable();
    out.dedup();
    out
}

/// A dispatch chain folded from the right over `set`: `step(p1, step(p2, .. z))`, where `step(c, p, rest)` builds one
/// test-and-arm. The machine's meaning and the source's call both build their chain through it, so the order cannot drift.
pub fn dispatch_chain(c: &mut Cx, set: &[usize], z: Expr, step: &mut dyn FnMut(&mut Cx, usize, Expr) -> Expr) -> Expr {
    set.iter().rev().fold(z, |rest, p| step(c, *p, rest))
}

/// The stack after `code` from `st` (top first); panics on ill-formed code. `arities` and `tables` as in `shape`.
pub fn out_stack(table: &Table, code: &[Ins], st: Vec<K>, arities: &[Option<usize>], tables: &[Dispatch]) -> Vec<K> {
    shape(table, code, st, arities, tables).unwrap_or_else(|e| panic!("{e}"))
}

/// Whether `code` from `st` is something the machine runs and falls through, or restarts at a `Br`: no unknown row or operand on a
/// 2-to-1 row, no underflow, `if` arms that each leave one word from an empty stack, each `Call(j)` to a position with an
/// arity and each `CallIndirect(t)` through a table of `tables`.
pub fn well_formed(table: &Table, code: &[Ins], st: &[K], arities: &[Option<usize>], tables: &[Dispatch]) -> bool {
    shape(table, code, st.to_vec(), arities, tables).is_ok()
}

mod prog;
pub use prog::*;

pub mod sim;
pub mod source;
pub mod statement;

#[cfg(test)]
mod loop_tests;

#[cfg(test)]
mod tests {
    use super::*;

    /// `sty`'s one shift of the base gives the nested `prod`s' term, under binders and at both word widths.
    #[test]
    fn sty_is_the_nested_prods() {
        let t = crate::wasm::table();
        let w = Machine { n: 64, fw: 0, table: t };
        Cx::default().under(sort(2), |c, base| {
            c.under(sort(2), |c, _| {
                for ks in [vec![], vec![K::W], vec![K::B, K::W], vec![K::W, K::W, K::B, K::W, K::W]] {
                    let prods = ks.iter().rev().fold(c.at(base), |acc, k| prod(w.word(*k), acc));
                    assert!(prods == w.sty(c, &ks, base), "sty differs at {ks:?}");
                }
                sort(0)
            })
        });
    }

    #[test]
    fn well_formed_rejects_unknown_rows_underflow_and_mismatched_arms() {
        let t = crate::wasm::table();
        let cmp_if = |e: Vec<Ins>| vec![Ins::konst(1), Ins::konst(2), Ins::row("lt"), Ins::If(vec![Ins::konst(1)], e)];
        assert!(!well_formed(&t, &[Ins::row("nop")], &[], &[], &[]));
        assert!(!well_formed(&t, &[Ins::row("add")], &[], &[], &[]));
        assert!(!well_formed(&t, &cmp_if(vec![]), &[], &[], &[]));
        assert!(well_formed(&t, &cmp_if(vec![Ins::konst(2)]), &[], &[], &[]));
    }

    /// A wasm `if (result i64)` arm starts on an empty stack and leaves one word, so an arm that reads the outer stack
    /// or leaves it as is would print text wasm rejects; the shape check holds arms to that rule.
    #[test]
    fn if_arms_start_empty_and_leave_one_word() {
        let t = crate::wasm::table();
        let under = |t_: Vec<Ins>, e: Vec<Ins>| vec![Ins::konst(7), Ins::konst(1), Ins::konst(2), Ins::row("lt"), Ins::If(t_, e)];
        assert!(!well_formed(&t, &under(vec![], vec![]), &[], &[], &[]), "both arms leave the outer word");
        assert!(!well_formed(&t, &under(vec![Ins::konst(1), Ins::row("add")], vec![Ins::konst(1), Ins::row("add")]), &[], &[], &[]), "arms read it");
        assert!(!well_formed(&t, &under(vec![Ins::konst(1), Ins::konst(2)], vec![Ins::konst(1), Ins::konst(2)]), &[], &[], &[]), "two words");
        assert!(!well_formed(&t, &under(vec![Ins::konst(1), Ins::konst(2), Ins::row("lt")], vec![Ins::konst(3), Ins::konst(4), Ins::row("lt")]), &[], &[], &[]), "a bit");
        let ok = under(vec![Ins::konst(1)], vec![Ins::konst(2)]);
        assert!(well_formed(&t, &ok, &[], &[], &[]));
        assert_eq!(out_stack(&t, &ok, vec![], &[], &[]), vec![K::W, K::W], "the outer word stays under the arm's");
    }

    /// A test telescope's variables with the five memory binders at `at` (`statement::mem_tys`) taken out: their marks,
    /// and the rest in the positions they had before the memory joined the telescope.
    pub(super) fn take_mem(x: &[At], at: usize) -> (MemMarks, Vec<At>) {
        (MemMarks::of(x, at), x[..at].iter().chain(&x[at + 5..]).copied().collect())
    }
    /// The constructors build the rows the lowering's literals spelled: the name, and the operand (0 for `row`).
    #[test]
    fn ins_constructors_build_the_literal_rows() {
        assert_eq!(Ins::at("load", 8), Ins::Row { name: "load", operand: 8 });
        assert_eq!(Ins::row("add"), Ins::Row { name: "add", operand: 0 });
        assert_eq!(Ins::get(3), Ins::Row { name: "local.get", operand: 3 });
        assert_eq!(Ins::set(-1), Ins::Row { name: "local.set", operand: -1 });
        assert_eq!(Ins::konst(i64::MIN), Ins::Row { name: "const", operand: i64::MIN });
    }

    #[test]
    fn well_formed_rejects_unknown_rows_and_operands_on_binary_rows() {
        let t = crate::wasm::table();
        assert!(!well_formed(&t, &[Ins::row("nope")], &[], &[], &[]));
        assert!(!well_formed(&t, &[Ins::konst(1), Ins::konst(2), Ins::at("add", 7)], &[], &[], &[]));
        assert!(well_formed(&t, &[Ins::konst(1), Ins::konst(2), Ins::row("add")], &[], &[], &[]));
    }

    /// A `Call(j)` pops its callee's arity and pushes one word; a position without an arity is ill formed.
    #[test]
    fn call_pops_the_callees_arity_and_pushes_one_word() {
        let t = crate::wasm::table();
        let ar = [Some(2), None, Some(0)];
        assert!(well_formed(&t, &[Ins::konst(1), Ins::konst(2), Ins::Call(0)], &[], &ar, &[]));
        assert_eq!(out_stack(&t, &[Ins::konst(1), Ins::konst(2), Ins::Call(0)], vec![], &ar, &[]), vec![K::W]);
        assert!(well_formed(&t, &[Ins::Call(2)], &[], &ar, &[]));
        assert!(!well_formed(&t, &[Ins::konst(1), Ins::Call(0)], &[], &ar, &[]), "underflow");
        assert!(!well_formed(&t, &[Ins::Call(1)], &[], &ar, &[]), "no arity");
        assert!(!well_formed(&t, &[Ins::Call(3)], &[], &ar, &[]), "no such position");
        assert!(!well_formed(&t, &[Ins::Call(2)], &[], &[], &[]), "no table of arities");
    }

    /// `[local.get 1, local.get 0, sub]` over the frame `(a, (b))` answers `sub b a` by `refl`, and not `sub a b`: the
    /// slots and the operand order are observable. Slot 2 of a width-2 frame is out of range.
    #[test]
    fn local_get_reads_the_frame() {
        let t = crate::wasm::table();
        let w = Machine { n: 8, fw: 2, table: t };
        let n = w.n;
        let code = [Ins::get(1), Ins::get(0), Ins::row("sub")];
        // S R Mem al nx ld st k a b s mu Z
        let law_for = |b_minus_a: bool| {
            let mut tys: Vec<Ty> = vec![ty!(|_c, _x| sort(2)), ty!(|_c, _x| sort(0))];
            tys.extend(statement::mem_tys(w, 2));
            tys.extend(vec![
                ty!(|c, x| { let t = w.sty(c, &[K::W], x[0]); w.g(c, x[1], x[2], t) }),
                ty!(|_c, _x| bv_ty(n)),
                ty!(|_c, _x| bv_ty(n)),
                ty!(|c, x| c.at(x[0])),
                ty!(|c, x| w.mem(c, x[2])),
                ty!(|c, x| c.at(x[1])),
            ]);
            law(&tys, |c, x| {
                // the rest of the telescope is read as `S R k a b s mu Z`
                let (ms, x) = take_mem(x, 2);
                let p = w.prog(c, &code, &[], x[0], &[], &[]);
                let p = c.mark(p);
                // the environment of no functions: a call answers 0 at the memory it was given
                let r = x[1];
                let none = c.lam(w.v(), |c, _j| {
                    c.lam(w.fr(), |c, _fr| {
                        let mem = w.mem(c, ms.mem);
                        c.lam(mem, |c, mu| {
                            let ret = arrow(w.v(), arrow(w.mem(c, ms.mem), c.at(r)));
                            c.lam(ret, |c, k| app2(c.at(k), lit(n, 0), c.at(mu)))
                        })
                    })
                });
                let none = c.mark(none);
                let fr = w.frame(&[c.at(x[3]), c.at(x[4])]);
                // no `Br` here; `R` is abstract, so `restart` is built from the continuation
                let restart = c.lam(w.fr(), |c, fr2| {
                    let mem = w.mem(c, ms.mem);
                    c.lam(mem, |c, mu2| app3(c.at(x[2]), c.at(fr2), mkpair(c.at(x[0]), lit(n, 0), c.at(x[5])), c.at(mu2)))
                });
                let restart = c.mark(restart);
                let ch = c.mark(choose_fn());
                let me = MeaningEnv { r, mem: ms, ch, z: x[7], calls: none, restart, named: &[], direct: &[] };
                let l = app3(w.meaning(c, p, x[2], &me), fr, c.at(x[5]), c.at(x[6]));
                let (p, q) = if b_minus_a { (x[4], x[3]) } else { (x[3], x[4]) };
                let val = app2(sub(n), c.at(p), c.at(q));
                (refl(l), id(c.at(x[1]), l, app3(c.at(x[2]), fr, mkpair(c.at(x[0]), val, c.at(x[5])), c.at(x[6]))))
            })
        };
        tatic_kernel::scoped(|| {
            let (p, s) = law_for(true);
            ck("local.get 1, local.get 0, sub = sub b a", &p, &s);
            let (p, s) = law_for(false);
            assert!(holds(&p, &s).is_err(), "sub a b must be rejected");
        });
        let out_of_range = std::panic::catch_unwind(|| {
            let t = crate::wasm::table();
            let w = Machine { n: 8, fw: 2, table: t };
            Cx::default().under(sort(2), |c, base| {
                w.prog(c, &[Ins::get(2)], &[], base, &[], &[]);
                sort(0)
            })
        });
        let msg = out_of_range.expect_err("local.get 2 at fw 2 must panic");
        let msg = msg.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(msg.contains("out of the frame's width"), "{msg}");
    }

    /// O1 (the spec's operand-free `[unpack, idx, rest]`) is not expressible: the call's result is `F S`, `S` the
    /// arity-dependent input stack, and the kernel has no implicit arguments, so `S` and `A` stay explicit binders
    /// (D3's fallback). A call of any arity types as one constructor, `Pi A S. (S -> Fr x A) -> V -> F (V, A) -> F S`.
    #[test]
    fn call_constructor_types_with_sort_binders() {
        let t = crate::wasm::table();
        let w = Machine { n: 8, fw: 3, table: t };
        let ar = [Some(1), Some(2), Some(3)];
        let calls: [(&str, Vec<Ins>); 3] = [
            ("one argument", vec![Ins::konst(1), Ins::Call(0)]),
            ("two arguments", vec![Ins::konst(1), Ins::konst(2), Ins::Call(1)]),
            ("three arguments", vec![Ins::konst(1), Ins::konst(2), Ins::konst(3), Ins::Call(2)]),
        ];
        let want = w.code_ty(&mut Cx::default(), K::W);
        for (name, code) in calls {
            let p = Cx::default().lam(sort(2), |c, base| w.prog(c, &code, &[], base, &ar, &[]));
            let got = infer(&Ctx::new(), &p).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert!(def_eq(&got, &want), "{name}: not a program from [] to [word]");
        }
    }

    /// `frame([x])` at `fw` 3 is `(x, (0, (0, 0)))`: padded with zeros and a terminal zero word.
    #[test]
    fn frame_pads_with_zeros() {
        let t = crate::wasm::table();
        let w = Machine { n: 8, fw: 3, table: t };
        let z = lit(8, 0);
        let xv = lit(8, 5);
        let want = mkpair(w.words(2, w.v()), xv, mkpair(w.words(1, w.v()), z, mkpair(w.words(0, w.v()), z, z)));
        assert!(def_eq(&w.frame(&[xv]), &want), "frame([x]) is not (x, (0, (0, 0)))");
        assert!(def_eq(&infer(&Ctx::new(), &w.frame(&[xv])).unwrap(), &w.fr()), "frame has the type Fr");
    }
}
