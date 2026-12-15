//! The source reading: a function's source (`Src`, what `tatic::gate::parse` reads from a term) in
//! continuation-passing form for the statement (`cps`), as the `SrcFn` the statement and the proof take (`src_fn`). The
//! sim tests build `Src` values by hand and use this same reading.
use super::statement::{SEnv, SrcFn};
use super::*;

/// The size of a record cell in bytes: capture `j` of a record sits at byte offset `CELL_BYTES * j` of a block of
/// `CELL_BYTES * |caps|` bytes. One constant of the reading, at least an `i64`'s width so cells are disjoint inside
/// their block; the table holds none (its `load` and `store` take the offset in bytes), and the lowering has its own
/// (`WORD_BYTES`): the walk compares the two as terms.
pub const CELL_BYTES: u128 = 8;

/// The source in a form `parse` has already checked: parameters by position, literals, rows applied to words (`Op`:
/// the word, bit, unary and memory rows that push a value), `If`s on a comparison (in any position), and calls (an
/// operand anywhere; their arguments are evaluated left to right): to the function itself (`None`) or to a callee
/// (its captures passed first) at its module position. `Apply` is a closure call, the head's word dispatched over the members of the site's class
/// (a `Dispatch`, the gate's reading of which closures reach it), the env half and the arguments (`SEnv::call_dyn`); `Record` is a block of captures, allocated and stored as
/// the lowering's `push_closure_env` does, which answers its address word. A closure value is the `Op`s that pack that
/// word with the position (`or (shl (Record caps) 32) pos`). Rows are held as handles into the table, so `cps` never
/// looks one up by name.
#[derive(Clone, Debug)]
pub enum Src<'t> {
    Param(usize),
    Lit(u128),
    /// A row of the table at an operand (a byte offset for `load`, 0 for the rows that print none) applied to its words.
    Op(&'t Row, i64, Vec<Src<'t>>),
    /// `If(cond, then, else)`: `cond` is an `Op` of a `Bit` row.
    If(Box<Src<'t>>, Box<Src<'t>>, Box<Src<'t>>),
    Call(Option<usize>, Vec<Src<'t>>),
    Apply { head: Box<Src<'t>>, args: Vec<Src<'t>>, class: Dispatch, shr_u: &'t Row, wrap: &'t Row },
    /// The captures `caps`, stored in order into a fresh block (`alloc` of `CELL_BYTES * |caps|` bytes, `extend`; each
    /// capture `wrap`ped address, its value read against the memory as it stands, `store` at offset `CELL_BYTES * j`).
    Record { caps: Vec<Src<'t>>, alloc: &'t Row, extend: &'t Row, wrap: &'t Row, store: &'t Row },
}

impl<'t> Src<'t> {
    /// The row `name` of `t` applied to `args`: `None` if the row is missing, is not one that pushes a value from the
    /// words it pops (a `Const` or `Set` row), takes an operand its line does not print, or `args` is not its pops.
    pub fn op(t: &'t Table, name: &str, operand: i64, args: Vec<Src<'t>>) -> Option<Self> {
        let row = t.row(name)?;
        let value = matches!(row.class, Class::Word | Class::Bit | Class::Unary | Class::Mem11);
        (value && args.len() == row.class.pops() && (operand == 0 || row.reads_operand(operand))).then(|| Src::Op(row, operand, args))
    }

    /// `if a cmp b then then else els`: `cmp` a `Bit` row of `t`.
    pub fn cond(t: &'t Table, cmp: &str, a: Src<'t>, b: Src<'t>, then: Src<'t>, els: Src<'t>) -> Option<Self> {
        t.row(cmp).filter(|r| r.class == Class::Bit)?;
        Some(Src::If(Box::new(Src::op(t, cmp, 0, vec![a, b])?), Box::new(then), Box::new(els)))
    }

    /// `head` applied to `args`: one `Apply` over the site's class when it has one class (`classes[0]`), or, with one class
    /// per argument, one per argument (`(f a) b`, as `compile::build` nests a call the reading nests), over `classes[j]`
    /// for argument `j`. `None` if `t` lacks the `shr_u` word row or the `wrap` unary row it reads, or `classes` is
    /// neither (a class whose width is not the env word plus that call's arguments is the caller's to refuse, not read
    /// here).
    pub fn apply(t: &'t Table, head: Src<'t>, args: Vec<Src<'t>>, classes: Vec<Dispatch>) -> Option<Self> {
        let shr_u = t.row("shr_u").filter(|r| r.class == Class::Word)?;
        let wrap = t.row("wrap").filter(|r| r.class == Class::Unary)?;
        let call = |head, args, class| Src::Apply { head: Box::new(head), args, class, shr_u, wrap };
        if classes.len() == 1 {
            let [class] = <[Dispatch; 1]>::try_from(classes).ok()?;
            Some(call(head, args, class))
        } else {
            (classes.len() == args.len()).then(|| args.into_iter().zip(classes).fold(head, |f, (a, d)| call(f, vec![a], d)))
        }
    }

    /// The record of `caps`: `Lit 0` for none (the lowering's `i64.const 0`, no allocation); else a `Record` holding the
    /// `alloc`, `extend`, `wrap` and `store` rows of `t`, `None` if one is missing or of another class.
    pub fn record(t: &'t Table, caps: Vec<Src<'t>>) -> Option<Self> {
        if caps.is_empty() {
            return Some(Src::Lit(0));
        }
        let of = |name, class| t.row(name).filter(|r| r.class == class);
        Some(Src::Record {
            caps,
            alloc: of("alloc", Class::Mem11)?,
            extend: of("extend", Class::Unary)?,
            wrap: of("wrap", Class::Unary)?,
            store: of("store", Class::Mem20)?,
        })
    }
}

/// The meaning of `row` at `operand`. A row's meaning is a closed term, so it needs no binder context.
fn meaning(w: &Machine, row: &Row, operand: i64) -> Expr {
    (row.meaning)(&mut Cx::default(), w, operand)
}

/// The arguments of a call evaluated left to right from the memory `mu` (each mark taken in turn), then `k` on all of
/// them and the memory after the last.
fn cps_args(w: &Machine, e: &SEnv, c: &mut Cx, mu: Expr, args: &[Src], done: Vec<At>, k: &dyn Fn(&mut Cx, &[At], Expr) -> Expr) -> Expr {
    match args.split_first() {
        None => k(c, &done, mu),
        Some((a, rest)) => cps(w, e, c, mu, a, &|c, x, after| {
            let mut d = done.clone();
            d.push(c.mark(x));
            cps_args(w, e, c, after, rest, d, k)
        }),
    }
}

/// The record's stores: each capture `j` of `caps` from `j`, its address `wrap` of the word `s`, its value read from the
/// memory as it stands, `store` at `CELL_BYTES * j`; then `k` on `s` and the memory after the last store.
#[allow(clippy::too_many_arguments)]
fn cps_stores(w: &Machine, e: &SEnv, c: &mut Cx, rec: (&Row, &Row), caps: &[Src], j: usize, s: At, mu: At, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr {
    let Some((cap, rest)) = caps.split_first() else { return k(c, c.at(s), c.at(mu)) };
    let (wrap, store) = rec;
    let addr = c.mark(app(meaning(w, wrap, 0), c.at(s)));
    cps(w, e, c, c.at(mu), cap, &|c, v, after| {
        let (v, after) = (c.mark(v), c.mark(after));
        let words = [c.at(addr), c.at(v)];
        let offset = (CELL_BYTES * j as u128) as i64;
        w.apply_row(c, e.r, Class::Mem20, meaning(w, store, offset), None, &words, Some((&e.mem, c.at(after))), &|c, _, stored| {
            let stored = c.mark(stored.expect("a memory row answers the memory"));
            cps_stores(w, e, c, rec, rest, j + 1, s, stored, k)
        })
    })
}

/// `s` from the memory `mu` in continuation-passing form with the continuation `k` (the answer and the memory after),
/// evaluating operands left to right, as the lowering emits them. Total: `parse` has already kept out everything else.
/// A memory row threads the memory through the one row-application builder (`Machine::apply_row`); every other node
/// passes it on, and a call hands it to the callee.
pub fn cps(w: &Machine, e: &SEnv, c: &mut Cx, mu: Expr, s: &Src, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr {
    // `choose R cond t e`, the guard `apply_row` applies, through the probe
    let pick: &dyn Fn(&Cx, Expr, Expr, Expr) -> Expr = &|c, cond, t, f| e.choose(c, cond, t, f);
    // one frame per node and continuation: run on the kernel's growable stack, as `Machine::seq` does
    tatic_kernel::grow(|| match s {
        Src::Param(i) => k(c, c.at(e.params[*i]), mu),
        Src::Lit(v) => k(c, lit(e.n, *v), mu),
        Src::Op(row, operand, args) => cps_args(w, e, c, mu, args, vec![], &|c, xs, after| {
            let after = c.mark(after);
            let words: Vec<Expr> = xs.iter().map(|x| c.at(*x)).collect();
            // a Word row's domain guard `choose(dom x y, K, z)`, as the machine's binop carries it
            let guard = (row.class == Class::Word).then(|| (constant_n(row.dom.circuit, w.n), pick, c.at(e.z)));
            let memory = row.class.is_memory().then(|| (&e.mem, c.at(after)));
            w.apply_row(c, e.r, row.class, meaning(w, row, *operand), guard, &words, memory, &|c, val, mem| {
                k(c, val.expect("an Op row pushes a word or a bit"), mem.unwrap_or_else(|| c.at(after)))
            })
        }),
        Src::If(cond, t, f) => cps(w, e, c, mu, cond, &|c, bit, after| {
            let after = c.mark(after);
            let mu1 = c.at(after);
            let (t2, f2) = (cps(w, e, c, mu1, t, k), cps(w, e, c, mu1, f, k));
            e.choose(c, bit, t2, f2)
        }),
        Src::Call(to, args) => cps_args(w, e, c, mu, args, vec![], &|c, xs, m1| e.call(c, to.unwrap_or(e.own), xs, m1, k)),
        // the lowering's order: the head, once (held in a scratch slot), its environment half (`wrap` of `shr_u` 32, the
        // shift guarded), which is the callee's first word, the arguments, then the dispatch on the held head's table
        // index (`wrap`)
        Src::Apply { head, args, class, shr_u, wrap } => cps(w, e, c, mu, head, &|c, x, m1| {
            let (x, m1) = (c.mark(x), c.mark(m1));
            let y = c.mark(lit(e.n, 32));
            let (dom, xy, zz) = (constant_n(shr_u.dom.circuit, w.n), [c.at(x), c.at(y)], c.at(e.z));
            w.apply_row(c, e.r, shr_u.class, meaning(w, shr_u, 0), Some((dom, pick, zz)), &xy, None, &|c, hi, _| {
                let env = c.mark(app(meaning(w, wrap, 0), hi.expect("a word row pushes a word")));
                let mu1 = c.at(m1);
                // the head is evaluated once and held: the dispatch reads the same word the shift did
                cps_args(w, e, c, mu1, args, vec![env], &|c, xs, m2| e.call_dyn(c, app(meaning(w, wrap, 0), c.at(x)), xs, class, m2, k))
            })
        }),
        // the lowering's `push_closure_env`: the size, `alloc`, `extend` (the word `s`, which D2's scratch slot holds),
        // then each capture stored through `wrap s`; the answer is `s`
        Src::Record { caps, alloc, extend, wrap, store } => {
            let size = lit(e.n, CELL_BYTES * caps.len() as u128);
            let mu = c.mark(mu);
            w.apply_row(c, e.r, Class::Mem11, meaning(w, alloc, 0), None, &[size], Some((&e.mem, c.at(mu))), &|c, addr, after| {
                let (after, addr) = (c.mark(after.expect("a memory row answers the memory")), addr.expect("alloc answers an address"));
                w.apply_row(c, e.r, Class::Unary, meaning(w, extend, 0), None, &[addr], None, &|c, word, _| {
                    let s = c.mark(word.expect("a unary row pushes a word"));
                    cps_stores(w, e, c, (*wrap, *store), caps, 0, s, after, k)
                })
            })
        }
    })
}

/// `src` as the source function the statement and the proof take: `cps` on a machine `w`.
pub fn src_fn<'t>(w: Machine<'t>, src: Src<'t>) -> Box<SrcFn<'t>> {
    Box::new(move |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(&w, e, c, mu, &src, k))
}
