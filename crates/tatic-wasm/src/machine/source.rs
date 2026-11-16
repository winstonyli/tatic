//! The source reading: a function's source (`Src`, what `tatic::proof::gate::parse` reads from a term) in
//! continuation-passing form for the statement (`cps`), as the `SrcFn` the statement and the proof take (`src_fn`). The
//! sim tests build `Src` values by hand and use this same reading.
use super::statement::{SEnv, SrcFn};
use super::*;

/// The source in a form `parse` has already checked: parameters by position, literals, word rows, `If`s on a
/// comparison in tail position, and calls (an operand anywhere; their arguments are evaluated left to right): to the
/// function itself (`None`) or to a closed callee at its module position. A closed closure value is the `Prim`s that
/// pack its word (`env 0 << 32 | position`); `Apply` is a closure call, the head's word dispatched over the module's
/// dynamic set for the width, the env half and the arguments (`SEnv::call_dyn`).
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

/// `s` from the memory `mu` in continuation-passing form with the continuation `k` (the answer and the memory after),
/// evaluating operands left to right, as the lowering emits them. Total: `parse` has already kept out everything else.
/// No source term reads or writes the memory yet: each node passes it on, and a call hands it to the callee.
pub fn cps(w: &Machine, e: &SEnv, c: &mut Cx, mu: Expr, s: &Src, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr {
    // `choose R cond t e`, the guard `apply_row` applies, through the probe
    let pick: &dyn Fn(&Cx, Expr, Expr, Expr) -> Expr = &|c, cond, t, f| e.choose(c, cond, t, f);
    // one frame per node and continuation: run on the kernel's growable stack, as `Machine::seq` does
    tatic_kernel::grow(|| match s {
        Src::Param(i) => k(c, c.at(e.params[*i]), mu),
        Src::Lit(v) => k(c, lit(e.n, *v), mu),
        Src::Prim(o, a, b) => cps(w, e, c, mu, a, &|c, x, m1| {
            let (x, m1) = (c.mark(x), c.mark(m1));
            let mu1 = c.at(m1);
            cps(w, e, c, mu1, b, &|c, y, m2| {
                // the Word row's domain guard `choose(dom x y, K, z)`, as the machine's binop carries it
                let y = c.mark(y);
                let row = w.table.row(o).expect("parse admits only table rows");
                let (dom, args, zz) = (constant_n(row.dom.circuit, w.n), [c.at(x), c.at(y)], c.at(e.z));
                w.apply_row(c, e.r, row.class, row_term(w, o), Some((dom, pick, zz)), &args, None, &|c, val, _| {
                    k(c, val.expect("a word row pushes a word"), m2)
                })
            })
        }),
        Src::If(o, a, b, t, f) => cps(w, e, c, mu, a, &|c, x, m1| {
            let (x, m1) = (c.mark(x), c.mark(m1));
            let mu1 = c.at(m1);
            cps(w, e, c, mu1, b, &|c, y, m2| {
                let (args, m2) = ([c.at(x), y], c.mark(m2));
                w.apply_row(c, e.r, Class::Bit, row_term(w, o), None, &args, None, &|c, cond, _| {
                    let mu2 = c.at(m2);
                    let (t2, f2) = (cps(w, e, c, mu2.clone(), t, k), cps(w, e, c, mu2, f, k));
                    e.choose(c, cond.expect("a bit row pushes a bit"), t2, f2)
                })
            })
        }),
        Src::Call(to, args) => cps_args(w, e, c, mu, args, vec![], &|c, xs, m1| e.call(c, to.unwrap_or(e.own), xs, m1, k)),
        // the lowering's order: the head, once (held in a scratch slot), its environment half (`wrap` of `shr_u` 32, the
        // shift guarded), which is the callee's first word, the arguments, then the dispatch on the held head's table
        // index (`wrap`)
        Src::Apply(head, args) => cps(w, e, c, mu, head, &|c, x, m1| {
            let (x, m1) = (c.mark(x), c.mark(m1));
            let y = c.mark(lit(e.n, 32));
            let row = w.table.row("shr_u").expect("parse admits closures only with their rows");
            let (dom, xy, zz) = (constant_n(row.dom.circuit, w.n), [c.at(x), c.at(y)], c.at(e.z));
            w.apply_row(c, e.r, row.class, row_term(w, "shr_u"), Some((dom, pick, zz)), &xy, None, &|c, hi, _| {
                let env = c.mark(app(row_term(w, "wrap"), hi.expect("a word row pushes a word")));
                let mu1 = c.at(m1);
                // the head is evaluated once and held: the dispatch reads the same word the shift did
                cps_args(w, e, c, mu1, args, vec![env], &|c, xs, m2| e.call_dyn(c, app(row_term(w, "wrap"), c.at(x)), xs, m2, k))
            })
        }),
    })
}

/// `src` as the source function the statement and the proof take: `cps` on a machine `w`.
pub fn src_fn<'t>(w: Machine<'t>, src: Src) -> Box<SrcFn<'t>> {
    Box::new(move |c: &mut Cx, e: &SEnv, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr| cps(&w, e, c, mu, &src, k))
}
