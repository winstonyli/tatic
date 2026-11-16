//! The source reading: a function's source (`Src`, what `tatic::proof::gate::parse` reads from a term) in
//! continuation-passing form for the statement (`cps`), as the `SrcFn` the statement and the proof take (`src_fn`). The
//! sim tests build `Src` values by hand and use this same reading.
use super::statement::{SEnv, SrcFn};
use super::*;

/// The source in a form `parse` has already checked: parameters by position, literals, word rows, `If`s on a
/// comparison in tail position, and calls (an operand anywhere; their arguments are evaluated left to right): to the
/// function itself (`None`) or to a closed callee at its module position. A closed closure value is the `Prim`s that
/// pack its word (`env 0 << 32 | position`); `Apply` is a closure call, the head's word dispatched over the module's
/// dynamic set for the arguments' count (`SEnv::call_dyn`).
#[derive(Clone, Debug)]
pub enum Src {
    Param(usize),
    Lit(u128),
    Prim(&'static str, Box<Src>, Box<Src>),
    If(&'static str, Box<Src>, Box<Src>, Box<Src>, Box<Src>),
    Call(Option<usize>, Vec<Src>),
    Apply(Box<Src>, Vec<Src>),
}

/// `head` applied to `args`: one `Apply`, or, when `nest`, one per argument (`(f a) b`), as `compile::build` nests a
/// unary module's calls.
pub fn apply(head: Src, args: Vec<Src>, nest: bool) -> Src {
    if nest {
        args.into_iter().fold(head, |f, a| Src::Apply(Box::new(f), vec![a]))
    } else {
        Src::Apply(Box::new(head), args)
    }
}

/// The meaning of the row `name`. A 2-to-1 row's meaning is a closed circuit, so it needs no binder context.
fn row_term(w: &Machine, name: &str) -> Expr {
    (w.table.row(name).expect("parse admits only table rows").meaning)(&mut Cx::default(), w, 0)
}

/// The arguments of a call evaluated left to right (each mark taken in turn), then `k` on all of them.
fn cps_args(w: &Machine, e: &SEnv, c: &mut Cx, args: &[Src], done: Vec<At>, k: &dyn Fn(&mut Cx, &[At]) -> Expr) -> Expr {
    match args.split_first() {
        None => k(c, &done),
        Some((a, rest)) => cps(w, e, c, a, &|c, x| {
            let mut d = done.clone();
            d.push(c.mark(x));
            cps_args(w, e, c, rest, d, k)
        }),
    }
}

/// `s` in continuation-passing form with the continuation `k`, evaluating operands left to right, as the lowering
/// emits them. Total: `parse` has already kept out everything else.
pub fn cps(w: &Machine, e: &SEnv, c: &mut Cx, s: &Src, k: &dyn Fn(&mut Cx, Expr) -> Expr) -> Expr {
    // `choose R cond t e`, the guard `apply_row` applies, through the probe
    let pick = |c: &Cx, cond: Expr, t: Expr, f: Expr| e.choose(c, cond, t, f);
    // one frame per node and continuation: run on the kernel's growable stack, as `Machine::seq` does
    tatic_kernel::grow(|| match s {
        Src::Param(i) => k(c, c.at(e.params[*i])),
        Src::Lit(v) => k(c, lit(e.n, *v)),
        Src::Prim(o, a, b) => cps(w, e, c, a, &|c, x| {
            let x = c.mark(x);
            cps(w, e, c, b, &|c, y| {
                // the Word row's domain guard `choose(dom x y, K, z)`, as the machine's binop carries it
                let y = c.mark(y);
                let row = w.table.row(o).expect("parse admits only table rows");
                let (dom, args, zz) = (constant_n(row.dom.circuit, w.n), [c.at(x), c.at(y)], c.at(e.z));
                apply_row(c, row.class, row_term(w, o), Some(dom), &args, &pick, zz, k)
            })
        }),
        Src::If(o, a, b, t, f) => cps(w, e, c, a, &|c, x| {
            let x = c.mark(x);
            cps(w, e, c, b, &|c, y| {
                let (args, zz) = ([c.at(x), y], c.at(e.z));
                apply_row(c, Class::Bit, row_term(w, o), None, &args, &pick, zz, &|c, cond| {
                    let (t2, f2) = (cps(w, e, c, t, k), cps(w, e, c, f, k));
                    e.choose(c, cond, t2, f2)
                })
            })
        }),
        Src::Call(to, args) => cps_args(w, e, c, args, vec![], &|c, xs| e.call(c, to.unwrap_or(e.own), xs, k)),
        // the lowering's order: the head, its environment half (`shr_u` 32, guarded; the value is unused), the
        // arguments, the head again, then the dispatch on its table index (`wrap`)
        Src::Apply(head, args) => cps(w, e, c, head, &|c, x| {
            let x = c.mark(x);
            let y = c.mark(lit(e.n, 32));
            let row = w.table.row("shr_u").expect("parse admits closures only with their rows");
            let (dom, xy, zz) = (constant_n(row.dom.circuit, w.n), [c.at(x), c.at(y)], c.at(e.z));
            apply_row(c, row.class, row_term(w, "shr_u"), Some(dom), &xy, &pick, zz, &|c, _| {
                cps_args(w, e, c, args, vec![], &|c, xs| cps(w, e, c, head, &|c, hw| e.call_dyn(c, app(row_term(w, "wrap"), hw), xs, k)))
            })
        }),
    })
}

/// `src` as the source function the statement and the proof take: `cps` on a machine `w`.
pub fn src_fn<'t>(w: Machine<'t>, src: Src) -> Box<SrcFn<'t>> {
    Box::new(move |c: &mut Cx, e: &SEnv, k: &dyn Fn(&mut Cx, Expr) -> Expr| cps(&w, e, c, &src, k))
}
