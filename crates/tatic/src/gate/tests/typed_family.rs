//! A family of random terms typed by construction, and the pinned count of what the pipeline does with each: compiled
//! and `Accepted`, `NotCovered`, or declined, split by the cause the pipeline names (`shape.rs#Why`). A cause of decline
//! that grows or shrinks moves the golden.

use super::gate::{big, check_work_golden};
use crate::gate::{gate, Verdict};
use crate::lang::term::TermStore;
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

/// Of 100 value operators, how many are comparisons: kept at 2 so that the family's pinned draws do not move.
const CMP_PERCENT: u32 = 2;

/// The operator names a family draws: a value operator is one of `cmp` in `CMP_PERCENT` of 100, else one of `arith`.
struct Ops {
    cmp: Vec<&'static str>,
    arith: Vec<&'static str>,
}

impl Ops {
    /// The five and three operators of the pinned family.
    fn pinned() -> Ops {
        Ops { cmp: vec!["lt", "le", "eq"], arith: vec!["add", "sub", "mul", "div", "mod"] }
    }

    /// Every row of the operator table (`PrimOp::all`) in both positions.
    fn every_operator() -> Ops {
        let all: Vec<&'static str> = crate::lang::term::PrimOp::all().into_iter().map(|o| o.name()).collect();
        Ops { cmp: all.clone(), arith: all }
    }
}

struct Family<'a> {
    rng: &'a mut SplitMix64,
    next: u32,
    ops: &'a Ops,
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
                let ops = self.ops;
                let op = if self.rng.below(100) < CMP_PERCENT { self.pick(&ops.cmp) } else { self.pick(&ops.arith) };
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
fn entry(rng: &mut SplitMix64, ops: &Ops) -> String {
    for _ in 0..30 {
        let depth = 1 + rng.below(4);
        let mut g = Family { rng: &mut *rng, next: 0, ops };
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

/// One line of the golden: what the pipeline answers for the term (the gate's verdict, before the engine instantiates
/// the module and runs its sample check) and the cause it names, a position's number written `N`.
fn outcome(src: &str) -> String {
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    // The count the call passes: the least the term is typed at (every family term is typed at one).
    let n = (0..=6).find(|&n| crate::verify::typing::well_typed(&s, h, n).is_some()).unwrap_or_else(|| panic!("{src}: typed at no count"));
    let answer = match crate::jit::compile::compile_specialised_why(&s, h, n) {
        Err(why) => format!("declined {why:?}"),
        Ok(c) => {
            assert_eq!(c.frag.arity, n, "{src}: compiled at another count than its call's");
            match gate(tatic_wasm::wasm::table(), &c.term.0, c.term.1, &c.frag) {
                Verdict::Accepted => "Accepted".to_string(),
                Verdict::NotCovered(m) => {
                    let mut text = String::from("NotCovered: ");
                    for c in m.chars() {
                        match c.is_ascii_digit() {
                            false => text.push(c),
                            true if text.ends_with('N') => {}
                            true => text.push('N'),
                        }
                    }
                    text
                }
                Verdict::Rejected(_, why) => panic!("Rejected: {src}: {why}"),
            }
        }
    };
    assert_ne!(answer, "declined Bug", "a builder bug: {src}");
    answer
}

/// The family's first `DRAWS` terms at one seed, each distinct term through the pipeline once, counted by outcome.
/// Pinned in `tests/golden/typed_family.txt`; a `Rejected` or a builder bug fails outright.
/// Five to eight minutes, so it runs at the pre-tag cadence (`--ignored`), not in the edit loop.
#[test]
#[ignore = "five to eight minutes: 2000 random terms through the compiler and the gate"]
fn the_typed_family_is_answered_as_pinned() {
    let got = big(|| answers(&Ops::pinned(), 2000).0);
    check_work_golden("typed_family", &got);
}

/// The family's first `draws` terms at seed 21 drawing from `ops`, each distinct term through the pipeline once: the
/// golden's text (a `Rejected` or a builder bug fails outright) and the distinct terms.
fn answers(ops: &Ops, draws: u32) -> (String, Vec<String>) {
    let mut rng = SplitMix64::new(21);
    let (mut seen, mut terms, mut counts) = (HashSet::new(), vec![], BTreeMap::<String, u32>::new());
    for _ in 0..draws {
        let src = entry(&mut rng, ops);
        if seen.insert(src.clone()) {
            *counts.entry(outcome(&src)).or_default() += 1;
            terms.push(src);
        }
    }
    let mut out = format!("{} distinct of {draws} draws\n", seen.len());
    for (k, n) in counts {
        out.push_str(&format!("{n}\t{k}\n"));
    }
    (out, terms)
}

/// The family with every row of the operator table in both operator positions, not pinned: the gate never answers
/// `Rejected` and the compiler never reports a builder bug, which `outcome` checks on each term. Every operator must
/// appear, so the draw reaches them.
#[test]
#[ignore = "minutes: random terms through the compiler and the gate, at the pre-tag cadence beside the pinned family"]
fn the_typed_family_drawing_every_operator_is_never_rejected() {
    let (text, terms) = big(|| answers(&Ops::every_operator(), 400));
    eprintln!("{text}");
    for op in crate::lang::term::PrimOp::all() {
        let head = format!("({} ", op.name());
        let n = terms.iter().filter(|t| t.contains(&head)).count();
        eprintln!("{n:>6} terms hold ({}", op.name());
        assert!(n > 0, "no term draws {}", op.name());
    }
}
