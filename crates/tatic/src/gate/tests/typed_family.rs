//! A family of random terms typed by construction, and the pinned count of what the pipeline does with each: compiled
//! and `Accepted`, `NotCovered`, or declined, split by what the term holds (a comparison used as a value, a `Rec`'s own
//! name used other than as an exact call at its own level, a term that answers a function). A cause of decline that grows or shrinks moves the golden.

use super::gate::{big, check_work_golden};
use crate::gate::{gate, Verdict};
use crate::lang::term::{Hash, PrimOp, Term, TermStore};
use std::collections::{BTreeMap, HashSet};
use tatic_rng::SplitMix64;

/// A type of the family: an integer or an arrow. A lambda or `Rec` of k binders takes k arrows, so under- and
/// over-application, a function handed on and an own name used as a value all arise typed.
#[derive(Clone, PartialEq)]
enum Ty {
    I,
    A(Box<Ty>, Box<Ty>),
}

fn arrows(ps: &[Ty], r: Ty) -> Ty {
    ps.iter().rev().fold(r, |acc, p| Ty::A(Box::new(p.clone()), Box::new(acc)))
}

/// `t`'s parameter types.
fn params(t: &Ty) -> Vec<Ty> {
    let (mut out, mut t) = (vec![], t);
    while let Ty::A(a, r) = t {
        out.push((**a).clone());
        t = r;
    }
    out
}

type Scope = Vec<(String, Ty)>;

/// Of 100 value operators, how many are comparisons: kept rare, since a comparison as a value is outside the compiled
/// fragment (`PARKED.md`) and would hide every other cause behind it.
const CMP_PERCENT: u32 = 2;

struct Family<'a> {
    rng: &'a mut SplitMix64,
    next: u32,
}

impl Family<'_> {
    fn fresh(&mut self, p: &str) -> String {
        self.next += 1;
        format!("{p}{}", self.next)
    }

    fn pick<'s>(&mut self, of: &[&'s str]) -> &'s str {
        of[self.rng.below(of.len() as u32) as usize]
    }

    fn lit(&mut self) -> String {
        match self.rng.below(10) {
            0 => "-1".to_string(),
            1 => "0".to_string(),
            _ => self.rng.below(6).to_string(),
        }
    }

    /// A parameter's type: mostly an integer, else a function of one or two integers.
    fn pty(&mut self) -> Ty {
        match self.rng.below(100) {
            0..=79 => Ty::I,
            80..=93 => arrows(&[Ty::I], Ty::I),
            _ => arrows(&[Ty::I, Ty::I], Ty::I),
        }
    }

    /// A function type: one to three parameters, answering an integer or, sometimes, a function of one.
    fn fty(&mut self) -> Ty {
        let n = 1 + [0usize, 0, 0, 1, 1, 2][self.rng.below(6) as usize];
        let ps: Vec<Ty> = (0..n).map(|_| self.pty()).collect();
        let r = if self.rng.below(100) < 15 { arrows(&[Ty::I], Ty::I) } else { Ty::I };
        arrows(&ps, r)
    }

    /// Every way a variable in scope gives a `want`: the variable and the types of the arguments to hand it.
    fn uses(&self, sc: &Scope, want: &Ty) -> Vec<(String, Vec<Ty>)> {
        let mut out = vec![];
        for (n, t) in sc {
            let (mut args, mut t) = (vec![], t);
            loop {
                if t == want {
                    out.push((n.clone(), args.clone()));
                }
                let Ty::A(a, r) = t else { break };
                args.push((**a).clone());
                t = r;
            }
        }
        out
    }

    fn call(&mut self, head: String, args: &[Ty], d: u32, sc: &Scope) -> String {
        if args.is_empty() {
            return head;
        }
        let mut out = vec![];
        for (i, a) in args.iter().enumerate() {
            let e = self.e(a, d.saturating_sub(1), sc);
            out.push(if i == 0 && *a == Ty::I && self.rng.below(10) < 6 { format!("(if (lt 4 {e}) 4 {e})") } else { e });
        }
        format!("({head} {})", out.join(" "))
    }

    fn leaf(&mut self, want: &Ty, sc: &Scope) -> String {
        let plain: Vec<String> = self.uses(sc, want).into_iter().filter(|u| u.1.is_empty()).map(|u| u.0).collect();
        if !plain.is_empty() && self.rng.below(3) > 0 {
            return plain[self.rng.below(plain.len() as u32) as usize].clone();
        }
        match want {
            Ty::I => self.lit(),
            _ => {
                let ps: Vec<String> = params(want).iter().map(|_| self.fresh("v")).collect();
                format!("(lam ({}) {})", ps.join(" "), self.lit())
            }
        }
    }

    /// A literal lambda or `Rec` of type `ty` (an arrow), of one binder up to all of its parameters.
    fn f(&mut self, ty: &Ty, d: u32, sc: &Scope) -> String {
        let all = params(ty);
        let k = if self.rng.below(10) < 6 { all.len() } else { 1 + self.rng.below(all.len() as u32) as usize };
        let rest = arrows(&all[k..], Ty::I);
        let ps: Vec<String> = (0..k).map(|_| self.fresh("v")).collect();
        let mut s2 = sc.clone();
        if self.rng.below(2) == 0 {
            s2.extend(ps.iter().cloned().zip(all[..k].iter().cloned()));
            return format!("(lam ({}) {})", ps.join(" "), self.e(&rest, d.saturating_sub(1), &s2));
        }
        let name = self.fresh("f");
        s2.push((name.clone(), ty.clone()));
        s2.extend(ps.iter().cloned().zip(all[..k].iter().cloned()));
        let body = if all[0] == Ty::I && self.rng.below(100) < 60 {
            // a guarded count-down on the first parameter
            let p1 = ps[0].clone();
            let base = self.e(&rest, d.saturating_sub(1), &s2);
            let dec = if self.rng.below(8) == 0 { p1.clone() } else { format!("(sub {p1} 1)") };
            let mut args = vec![dec];
            for a in &all[1..k] {
                args.push(self.e(a, d.saturating_sub(1), &s2));
            }
            let call = format!("({name} {})", args.join(" "));
            let step = match self.rng.below(4) {
                0 | 1 => call,
                2 if rest == Ty::I => format!("(add {call} {})", self.e(&Ty::I, d.saturating_sub(1), &s2)),
                _ => {
                    let r = self.fresh("r");
                    let mut s3 = s2.clone();
                    s3.push((r.clone(), rest.clone()));
                    format!("(let ({r} {call}) {})", self.e(&rest, d.saturating_sub(1), &s3))
                }
            };
            format!("(if (le {p1} 0) {base} {step})")
        } else {
            self.e(&rest, d.saturating_sub(1), &s2)
        };
        format!("(rec {name} ({}) {body})", ps.join(" "))
    }

    /// An expression of type `want`.
    fn e(&mut self, want: &Ty, d: u32, sc: &Scope) -> String {
        if d == 0 {
            return self.leaf(want, sc);
        }
        match self.rng.below(100) {
            0..=9 => self.leaf(want, sc),
            10..=24 if *want == Ty::I => {
                let op = if self.rng.below(100) < CMP_PERCENT { self.pick(&["lt", "le", "eq"]) } else { self.pick(&["add", "sub", "mul", "div", "mod"]) };
                format!("({op} {} {})", self.e(&Ty::I, d - 1, sc), self.e(&Ty::I, d - 1, sc))
            }
            25..=34 => format!("(if (lt {} {}) {} {})", self.e(&Ty::I, d - 1, sc), self.e(&Ty::I, d - 1, sc), self.e(want, d - 1, sc), self.e(want, d - 1, sc)),
            35..=46 => {
                let n = self.fresh("v");
                let t = if self.rng.below(3) == 0 { self.fty() } else { Ty::I };
                let bound = self.e(&t, d - 1, sc);
                let mut s2 = sc.clone();
                s2.push((n.clone(), t));
                format!("(let ({n} {bound}) {})", self.e(want, d - 1, &s2))
            }
            47..=70 => {
                let cands = self.uses(sc, want);
                if !cands.is_empty() && self.rng.below(10) < 6 {
                    let (n, args) = cands[self.rng.below(cands.len() as u32) as usize].clone();
                    return self.call(n, &args, d, sc);
                }
                let n = 1 + self.rng.below(2) as usize;
                let ps: Vec<Ty> = (0..n).map(|_| self.pty()).collect();
                let head = self.f(&arrows(&ps, want.clone()), d - 1, sc);
                self.call(head, &ps, d, sc)
            }
            _ => match want {
                Ty::I => {
                    let n = 1 + self.rng.below(3) as usize;
                    let mut ps = vec![Ty::I];
                    ps.extend((1..n).map(|_| self.pty()));
                    let head = self.f(&arrows(&ps, Ty::I), d, sc);
                    self.call(head, &ps, d, sc)
                }
                _ => self.f(want, d, sc),
            },
        }
    }
}

/// One entry of the family: one or two integer parameters, a lambda or a `Rec`, answering an integer or (one in four)
/// a function; always holding a `Rec`.
fn entry(rng: &mut SplitMix64) -> String {
    for _ in 0..30 {
        let depth = 1 + rng.below(4);
        let mut g = Family { rng: &mut *rng, next: 0 };
        let res = if g.rng.below(4) == 0 { arrows(&[Ty::I], Ty::I) } else { Ty::I };
        let x = ("x".to_string(), Ty::I);
        let src = match g.rng.below(100) {
            0..=39 => format!("(lam (x) {})", g.e(&res, depth, &vec![x])),
            40..=54 => format!("(lam (x y) {})", g.e(&res, depth, &vec![x, ("y".to_string(), Ty::I)])),
            55..=69 => {
                let n = 1 + g.rng.below(2) as usize;
                g.f(&arrows(&vec![Ty::I; n], res), depth, &vec![])
            }
            _ => {
                let n = 1 + g.rng.below(3) as usize;
                let mut ps = vec![Ty::I];
                ps.extend((1..n).map(|_| g.pty()));
                let head = g.f(&arrows(&ps, res), depth, &vec![x.clone()]);
                let mut args = vec![if g.rng.below(10) < 7 { "(if (lt 4 x) 4 x)".to_string() } else { "x".to_string() }];
                for a in &ps[1..] {
                    args.push(g.e(a, depth.saturating_sub(1), &vec![x.clone()]));
                }
                format!("(lam (x) ({head} {}))", args.join(" "))
            }
        };
        if src.contains("(rec ") && src.len() <= 2500 {
            return src;
        }
    }
    "(lam (x) ((rec f (a) (if (le a 0) 0 (f (sub a 1)))) x))".to_string()
}

/// What `h` holds that the compiled fragment or the reading leaves out today: a reading of its shape, not the cause of
/// a decline (a specialised term can lose what its source held).
#[derive(Default)]
struct Holds {
    /// A comparison other than as an `if`'s condition.
    cmp_value: bool,
    /// The entry `Rec`'s own name, other than as an exact call at its own level.
    own_entry: bool,
    /// A nested `Rec`'s own name, likewise.
    own_nested: bool,
}

/// `selfs` is each enclosing `Rec` as (binders between it and here, its parameter count, whether it is the entry).
/// `args` is how many arguments `h` is applied to here.
fn holds(s: &TermStore, h: Hash, cond: bool, args: usize, selfs: &[(u32, usize, bool)], root: bool, out: &mut Holds) {
    let under = |n: u32| -> Vec<(u32, usize, bool)> { selfs.iter().map(|&(d, k, e)| (d + n, k, e)).collect() };
    match s.resolve(h).clone() {
        Term::Lit(_) => {}
        Term::Var(v) => {
            for &(d, k, e) in selfs {
                // the own name sits just past the `Rec`'s own k binders: an exact call there is the one use not counted
                if v == d && !(d as usize == k && args == k) {
                    if e { out.own_entry = true } else { out.own_nested = true }
                }
            }
        }
        Term::Prim(op, a, b) => {
            out.cmp_value |= matches!(op, PrimOp::Lt | PrimOp::Le | PrimOp::Eq) && !cond;
            holds(s, a, false, 0, selfs, false, out);
            holds(s, b, false, 0, selfs, false, out);
        }
        Term::If(c, t, e) => {
            holds(s, c, true, 0, selfs, false, out);
            holds(s, t, false, 0, selfs, false, out);
            holds(s, e, false, 0, selfs, false, out);
        }
        Term::Abs(b) => holds(s, b, false, 0, &under(1), false, out),
        Term::App(f, a) => {
            holds(s, f, false, args + 1, selfs, false, out);
            holds(s, a, false, 0, selfs, false, out);
        }
        Term::Rec(inner) => {
            let (mut k, mut b) = (0usize, inner);
            while let Term::Abs(n) = s.resolve(b) {
                k += 1;
                b = *n;
            }
            let mut inside = under(k as u32 + 1);
            inside.push((k as u32, k, root));
            holds(s, b, false, 0, &inside, false, out);
        }
    }
}

/// One line of the golden: what the pipeline answers for the term (the gate's verdict, before the engine instantiates
/// the module and runs its sample check), then what the term holds.
fn outcome(src: &str) -> String {
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut held = Holds::default();
    holds(&s, h, false, 0, &[], true, &mut held);
    let answer = match crate::jit::compile::compile_specialised_why(&s, h) {
        Err(why) => format!("declined {why:?}"),
        Ok(c) => {
            if crate::verify::typing::well_typed(&s, h, c.frag.arity).is_none() {
                "compiled, not typed at its count".to_string()
            } else {
                let (ps, pt) = c.specialised.as_ref().map_or((&s, h), |(st, t)| (st, *t));
                match gate(tatic_wasm::wasm::table(), ps, pt, &c.frag) {
                    Verdict::Accepted => "Accepted".to_string(),
                    Verdict::NotCovered(_) => "NotCovered".to_string(),
                    Verdict::Rejected(_, why) => panic!("Rejected: {src}: {why}"),
                }
            }
        }
    };
    assert_ne!(answer, "declined Bug", "a builder bug: {src}");
    // the entry's own binders, and whether the term is typed only when called with more arguments than those
    let (mut binders, mut b) = (0usize, h);
    loop {
        match s.resolve(b) {
            Term::Abs(n) => (binders, b) = (binders + 1, *n),
            Term::Rec(n) if b == h => b = *n,
            _ => break,
        }
    }
    let typed = |k: usize| crate::verify::typing::well_typed(&s, h, k).is_some();
    let function_valued = !typed(binders) && (1..=3).any(|more| typed(binders + more));
    let mut tags = vec![];
    for (on, tag) in [(function_valued, "answers a function"), (held.own_entry, "own name (entry)"), (held.own_nested, "own name (nested)"), (held.cmp_value, "comparison as a value")] {
        if on {
            tags.push(tag);
        }
    }
    format!("{answer}; holds: {}", if tags.is_empty() { "none of them".to_string() } else { tags.join(", ") })
}

/// The family's first `DRAWS` terms at one seed, each distinct term through the pipeline once, counted by outcome and
/// by what the term holds. Pinned in `tests/golden/typed_family.txt`; a `Rejected` or a builder bug fails outright.
/// Three to five minutes, so it runs at the pre-tag cadence (`--ignored`), not in the edit loop.
#[test]
#[ignore = "three to five minutes: 2000 random terms through the compiler and the gate"]
fn the_typed_family_is_answered_as_pinned() {
    const DRAWS: u32 = 2000;
    let got = big(|| {
        let mut rng = SplitMix64::new(21);
        let (mut seen, mut counts) = (HashSet::new(), BTreeMap::<String, u32>::new());
        for _ in 0..DRAWS {
            let src = entry(&mut rng);
            if seen.insert(src.clone()) {
                *counts.entry(outcome(&src)).or_default() += 1;
            }
        }
        let mut out = format!("{} distinct of {DRAWS} draws\n", seen.len());
        for (k, n) in counts {
            out.push_str(&format!("{n}\t{k}\n"));
        }
        out
    });
    check_work_golden("typed_family", &got);
}

/// The reading of what a term holds, on one term of each kind.
#[test]
fn what_a_term_holds_is_read_from_its_shape() {
    for (src, want) in [
        ("(lam (x) ((rec f (n) (if (le n 0) 0 (f (sub n 1)))) x))", (false, false, false)),
        ("(lam (x) (add (lt x 1) 2))", (true, false, false)),
        ("(lam (x) ((rec f (n) (if (le n 0) 0 ((lam (g) (g 0)) f))) x))", (false, false, true)),
        ("(lam (x) ((rec f (n m) (if (le n 0) m ((f (sub n 1)) m))) x x))", (false, false, false)),
        ("(lam (x) ((rec f (n) (lam (y) (f y))) x))", (false, false, true)),
        ("(rec f (n) (if (le n 0) 0 ((lam (g) (g 0)) f)))", (false, true, false)),
    ] {
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, src).unwrap();
        let mut held = Holds::default();
        holds(&s, h, false, 0, &[], true, &mut held);
        assert_eq!((held.cmp_value, held.own_entry, held.own_nested), want, "{src}");
    }
}
