//! A pair of terms as carry machines, with `shr1` read as a one-step lag (`Pair::parse`).
use super::*;
use crate::rewrite::Node;
use hashbrown::HashMap;

/// The two sides of `t1 = t2` as machines over the same inputs. With no `shr1`, they are `Machine::parse`'s (lag 0). With
/// one, a side's output at step `p` is its term's bit `p - lag` for `lag <= p < n + lag`, and false elsewhere: a right
/// shift reads a later position, so each `shr1` delays the rest of the term one step instead. The extra input `f`
/// (`Term::v(k)`), fed `[p >= n - 1]`, lets a latch mark the end of the operand bits.
pub struct Pair {
    pub sides: [Machine; 2],
    /// 0 iff neither term has a `shr1`.
    pub lag: usize,
    /// `k`, or `k + 1` (the input `f`) when `lag > 0`.
    pub inputs: usize,
}

fn has(t: &Term, op: usize) -> bool {
    match *t.node() {
        Node::Op(o, a, b) => o == op || has(&a, op) || has(&b, op),
        _ => false,
    }
}

/// One side's machine as it is built: shared delays per source, and the valid chain `vs[l] = [l <= p < n + l]`.
struct Build {
    m: Machine,
    leaf_ix: HashMap<Term, usize>,
    delays: HashMap<(bool, usize), Src>,
    memo: HashMap<Term, (Src, usize)>,
    vs: Vec<Src>,
}

impl Build {
    fn new(k: usize) -> Build {
        let mut b = Build { m: Machine { leaves: vec![], nodes: vec![], root: Src::Leaf(0) }, leaf_ix: HashMap::new(), delays: HashMap::new(), memo: HashMap::new(), vs: vec![] };
        let (zero, f, ones) = (b.leaf(Term::ZERO), b.leaf(Term::v(k)), b.leaf(Term::ONES));
        // `lt(0, f)`: its borrow is `f | borrow`, and it outputs the stored borrow, `[f true at some step < p]` = `[p >= n]`
        let latch = b.node(zero, f, LT);
        let v0 = b.node(latch, ones, XOR);
        b.vs.push(v0);
        b
    }
    fn leaf(&mut self, t: Term) -> Src {
        let len = self.m.leaves.len();
        let i = *self.leaf_ix.entry(t).or_insert(len);
        if i == len {
            self.m.leaves.push(t);
        }
        Src::Leaf(i)
    }
    fn node(&mut self, a: Src, b: Src, o: usize) -> Src {
        self.m.nodes.push((a, b, o));
        Src::Node(self.m.nodes.len() - 1)
    }
    fn delay(&mut self, mut s: Src, d: usize) -> Src {
        for _ in 0..d {
            let key = match s {
                Src::Leaf(i) => (false, i),
                Src::Node(i) => (true, i),
            };
            s = match self.delays.get(&key) {
                Some(x) => *x,
                None => {
                    let x = self.node(s, s, SHL1);
                    self.delays.insert(key, x);
                    x
                }
            };
        }
        s
    }
    fn valid(&mut self, l: usize) -> Src {
        while self.vs.len() <= l {
            let x = self.delay(*self.vs.last().unwrap(), 1);
            self.vs.push(x);
        }
        self.vs[l]
    }
    /// The term's source and its lag.
    fn go(&mut self, t: &Term) -> (Src, usize) {
        if let Some(r) = self.memo.get(t) {
            return *r;
        }
        let r = match *t.node() {
            Node::Op(o, a, b) => {
                let (sa, la) = self.go(&a);
                match o {
                    SHR1 => {
                        let (v1, v0) = (self.valid(la + 1), self.valid(la));
                        let window = self.node(v1, v0, AND);
                        (self.node(window, sa, AND), la + 1)
                    }
                    SHL1 => (self.node(sa, sa, SHL1), la),
                    _ => {
                        let (sb, lb) = self.go(&b);
                        let l = la.max(lb);
                        let (sa, sb) = (self.delay(sa, l - la), self.delay(sb, l - lb));
                        (self.node(sa, sb, o), l)
                    }
                }
            }
            _ => (self.leaf(*t), 0),
        };
        self.memo.insert(*t, r);
        r
    }
}

impl Pair {
    /// `None` when a side is no machine: an `lt` below the root, or with a `shr1` an `lt` anywhere, a variable at index
    /// `k` or more (it would be `f`), or no name for `f` (`k + 1 > VARS.len()`).
    pub fn parse(t1: &Term, t2: &Term, k: usize) -> Option<Pair> {
        if !has(t1, SHR1) && !has(t2, SHR1) {
            return Some(Pair { sides: [Machine::parse(t1)?, Machine::parse(t2)?], lag: 0, inputs: k });
        }
        if [t1, t2].iter().any(|t| has(t, LT) || t.max_var() >= k) || k + 1 > VARS.len() {
            return None;
        }
        let mut builds = [Build::new(k), Build::new(k)];
        let roots = [builds[0].go(t1), builds[1].go(t2)];
        let lag = roots[0].1.max(roots[1].1);
        let sides = [0, 1].map(|side| {
            let b = &mut builds[side];
            let r = b.delay(roots[side].0, lag - roots[side].1);
            let v = b.valid(lag);
            b.m.root = b.node(v, r, AND);
            std::mem::replace(&mut b.m, Machine { leaves: vec![], nodes: vec![], root: Src::Leaf(0) })
        });
        Some(Pair { sides, lag, inputs: k + 1 })
    }

    /// The bits a side's lemma splits on, the larger side's: its inputs and its carries (`tree_bits` bounds it).
    pub fn bits(&self) -> usize {
        self.inputs + self.sides.iter().map(Machine::carries).max().unwrap()
    }
}

/// For a term that is a variable under shifts, bit `i` of its width-`n` value: `Some(Some((v, j)))` for bit `j` of
/// variable `v`, `Some(None)` for a shifted-in false; `None` for any other term. A lagged side of this shape outputs
/// `and(true, x_v_j)`, the eta-expansion of the statement's bit, which `tree_proof` closes by `eta_lemma`.
pub(crate) fn bare_bit(t: &Term, n: usize, i: usize) -> Option<Option<(usize, usize)>> {
    // every node's value is `n` bits wide: a bit at `i >= n` is false wherever it falls, not only at the variable
    let bit = match *t.node() {
        Node::V(v) => Some((v, i)),
        Node::Op(SHL1, a, _) if i == 0 => bare_bit(&a, n, 0).map(|_| None)?,
        Node::Op(SHL1, a, _) => bare_bit(&a, n, i - 1)?,
        Node::Op(SHR1, a, _) => bare_bit(&a, n, i + 1)?,
        _ => return None,
    };
    Some(bit.filter(|_| i < n))
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        }
    }

    fn law(s: &str) -> (Term, Term) {
        let (a, b) = s.split_once(" = ").unwrap();
        (parse_term(a), parse_term(b))
    }

    const L1: &str = "and(x, and(add(x, shr1(y, 0)), shr1(z, 0))) = and(x, shr1(and(z, add(y, add(x, x))), 0))";
    const L2: &str = "or(x, or(y, add(z, shr1(-1, 0)))) = or(or(x, y), add(z, or(x, shr1(-1, 0))))";
    const L3: &str = "shl1(sub(shr1(sub(x, y), 0), sub(x, z)), 0) = shl1(sub(shr1(sub(y, x), 0), sub(y, z)), 0)";

    // l3: a side that cannot reach every carry vector gets guarded lemmas and a preservation lemma, and its law still
    // checks: L1 runs positions past n; the `lt` and `shl1` roots output a bare carry, so a dead carry prefix shorter than
    // c cannot close there by `absurd` (no eta) and must split on
    #[test]
    fn a_side_with_unreachable_carries_is_guarded() {
        for (s, n, k) in [(L1, 4, 3), ("lt(sub(x, 0), y) = lt(x, y)", 4, 2), ("shl1(sub(x, 0), 0) = shl1(x, 0)", 4, 1)] {
            let job = &mut Job::new(Setup::process());
            tatic_kernel::scoped(|| {
                let (t1, t2) = law(s);
                let enc = tree_encoding(job, n, k, &t1, &t2).unwrap_or_else(|| panic!("no encoding: {s}"));
                assert!(enc.reach.iter().any(|r| r.contains(&false)), "every carry vector reachable: {s}");
                let (p, ty) = add_tree_law(job, n, k, &t1, &t2).unwrap();
                assert!(job.lemmas.bound.keys().any(|key| key.ends_with("|keeps")), "no preservation lemma: {s}");
                job.lemmas.ck(s, &p, &ty);
            })
        }
    }

    // l3: on L1's guarded side the cut closes dead carry prefixes by `absurd`, so the lemmas depend on it (a cut that
    // never fired would still check, and only the pinned hashes would show it)
    #[test]
    fn the_cut_closes_dead_carry_prefixes_by_absurd() {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            let (t1, t2) = law(L1);
            let enc = tree_encoding(job, 4, 3, &t1, &t2).expect("an encoding");
            let Pair { sides, inputs, .. } = Pair::parse(&t1, &t2, 3).expect("a machine");
            let sp = StepProof::new(&sides, &enc, inputs);
            let m = enc.phi[0].len();
            let uses = |side: usize, j: usize| sp.lemma(side, j, Some(absurd().0)).0 != sp.lemma(side, j, Some(t())).0;
            let guarded: Vec<usize> = (0..2).filter(|&s| sp.guarded(s)).collect();
            assert!(!guarded.is_empty(), "L1 has a guarded side");
            assert!(guarded.iter().any(|&s| (0..=m + 1).any(|j| uses(s, j))), "no guarded lemma closes a node by absurd");
        })
    }

    // x2: classes over the reachable carry vectors only; L3's sides reach 76 of 128 vectors, and m falls from 5
    #[test]
    fn reachable_classes_lower_m() {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            let (t1, t2) = law(L3);
            assert_eq!(tree_encoding(job, 4, 3, &t1, &t2).expect("an encoding").phi[0].len(), 4);
            let (p, ty) = add_tree_law(job, 4, 3, &t1, &t2).expect("a proof");
            job.lemmas.ck("L3", &p, &ty);
        })
    }

    #[test]
    fn lagged_laws_are_proved() {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            let proved = [
                ("L1", L1),
                ("L2", L2),
                ("L3", L3),
                ("shr1 of a shl1 under or", "or(y, shr1(shl1(x, 0), 0)) = or(y, and(x, shr1(-1, 0)))"),
                ("shr1 of a sum", "shr1(add(x, y), 0) = shr1(add(y, x), 0)"),
            ];
            for n in [1, 2, 4] {
                for (name, s) in proved {
                    let (t1, t2) = law(s);
                    let (p, ty) = add_tree_law(job, n, 3, &t1, &t2).unwrap_or_else(|| panic!("no proof: {name} at n = {n}"));
                    job.lemmas.ck(name, &p, &ty);
                }
            }
            // a rule over 16 input bits at n = 4, past the every-input proof's cap, which nothing proved before the lag
            let (t1, t2) = law("add(and(add(x, shr1(-1, 0)), shr1(y, 0)), add(z, u)) = add(add(z, u), and(add(x, -1), shr1(y, 0)))");
            let (p, ty) = add_tree_law(job, 4, 4, &t1, &t2).expect("a proof past the every-input cap");
            job.lemmas.ck("past the every-input cap", &p, &ty);
            let refused = [
                ("C2", "shl1(sub(shr1(sub(x, y), 0), sub(x, z)), 0) = shl1(sub(shr1(sub(y, x), 0), sub(x, z)), 0)"),
                ("C3", "shr1(shr1(shr1(shr1(x, 0), 0), 0), 0) = 0"),
                ("L2 with z for shr1(-1)", "or(x, or(y, add(z, z))) = or(or(x, y), add(z, or(x, z)))"),
            ];
            for (name, s) in refused {
                let (t1, t2) = law(s);
                assert!(add_tree_law(job, 4, 3, &t1, &t2).is_none(), "a proof of {name}");
            }
        })
    }

    // g2: a side that is a variable under shifts outputs `and(true, x_i)`, the eta-expansion of the statement's bit `x_i`;
    // each such bit is closed by `x_i = eta x_i` on its `GoodBool` witness (the last two are f1's held-out laws)
    #[test]
    fn bare_variable_sides_are_proved() {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            for (s, k) in [
                ("shr1(x, 0) = shr1(or(x, x), 0)", 1),
                ("x = or(x, and(x, shr1(-1, 0)))", 1),
                ("shl1(shr1(x, 0), 0) = and(x, shl1(shr1(-1, 0), 0))", 1),
                // the top bit is shl1's bit n, past the width: false, not x's bit n - 1
                ("shr1(shl1(x, 0), 0) = and(x, shr1(shl1(-1, 0), 0))", 1),
                ("z = sub(z, and(y, shr1(and(sub(x, and(z, y)), sub(0, -1)), 0)))", 3),
                ("z = xor(sub(y, sub(y, x)), sub(xor(z, x), shr1(sub(0, -1), 0)))", 3),
            ] {
                let (t1, t2) = law(s);
                for (a, b) in [(t1, t2), (t2, t1)] {
                    for n in [1, 4] {
                        let (p, ty) = add_tree_law(job, n, k, &a, &b).unwrap_or_else(|| panic!("no proof: {s} at n = {n}"));
                        job.lemmas.ck(s, &p, &ty);
                    }
                }
            }
        })
    }

    #[test]
    fn lagged_refusals() {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            let (a, b) = law("lt(shr1(x, 0), y) = lt(x, y)");
            assert!(Pair::parse(&a, &b, 2).is_none(), "an lt with a shr1");
            let (a, b) = law("shr1(add(x, y), 0) = shr1(add(y, x), 0)");
            assert!(Pair::parse(&a, &b, 8).is_none(), "f past VARS");
            assert!(Pair::parse(&a, &b, 7).is_some_and(|p| p.inputs == 8), "k = 7 is the last that parses");
            assert!(Pair::parse(&a, &b, 1).is_none(), "a term using variable k");
            // six nested shr1 under adds: over the bit budget, refused without a panic
            let (x, y) = (Term::v(0), Term::v(1));
            let (mut t1, mut t2) = (x, x);
            for _ in 0..6 {
                t1 = Term::op(ADD, Term::op(SHR1, t1, Term::ZERO), y);
                t2 = Term::op(ADD, y, Term::op(SHR1, t2, Term::ZERO));
            }
            let pair = Pair::parse(&t1, &t2, 2).expect("a pair");
            assert!(pair.bits() > tree_bits(job), "{} bits", pair.bits());
            assert!(add_tree_law(job, 4, 2, &t1, &t2).is_none());
            // lag 0 is today's machine
            let t = parse_term("add(x, shl1(sub(y, x), 0))");
            let pair = Pair::parse(&t, &t, 2).expect("a pair");
            assert_eq!((pair.lag, pair.inputs), (0, 2));
            assert_eq!(pair.sides[0].key(), Machine::parse(&t).unwrap().key());
        })
    }

    /// The screen bounds a lemma's bits (inputs plus carries), not carries alone: nested `shr1`s over one variable give
    /// many carries over two inputs, and such a pair is searched while its case trees stay within the budget.
    #[test]
    fn the_screen_bounds_bits_not_carries() {
        let job = &mut Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            let x = Term::v(0);
            let (mut t1, mut t2) = (x, x);
            let mut seen = vec![];
            for _ in 0..12 {
                t1 = Term::op(ADD, Term::op(SHR1, t1, Term::ZERO), x);
                t2 = Term::op(ADD, x, Term::op(SHR1, t2, Term::ZERO));
                // and with one more `add` on top, one more carry
                for (u1, u2) in [(t1, t2), (Term::op(ADD, t1, x), Term::op(ADD, x, t2))] {
                    let pair = Pair::parse(&u1, &u2, 1).expect("a pair");
                    let c = pair.sides.iter().map(Machine::carries).max().unwrap();
                    seen.push((pair.inputs, c));
                    if c > 10 && pair.inputs + c <= 14 {
                        assert!(tree_encoding(job, 4, 1, &u1, &u2).is_some(), "{} inputs, {c} carries", pair.inputs);
                        return;
                    }
                }
            }
            panic!("no pair with over 10 carries within 14 bits: {seen:?}");
        })
    }

    /// Counting mode screens a lagged pair as it screens an unlagged one: the fallback is counted from `differs_in`, and no
    /// encoding is searched (`TREE_ENCS` gets no entry). At n = 3, which no other test proves L2 at, so the memo starts empty.
    #[test]
    fn counting_screens_a_lagged_pair_without_an_encoding_search() {
        let job = &mut Job::new(Setup::process());
        let (t1, t2) = law(L2);
        let key = (3, 3, t1, t2);
        let rules = job.rules().counting(true);
        let fallbacks = job.rw.fallbacks;
        let plan = job.with_rules(rules, |job| crate::rewrite::prove_eq(job, 3, 3, &t1, &t2));
        assert!(plan.is_some(), "L2 is counted as proved");
        assert_eq!(job.rw.fallbacks, fallbacks + 1, "as one machine fallback");
        assert!(TREE_ENCS.get(&key).is_none(), "no encoding was searched");
    }

    fn mk(rng: &mut Rng, d: usize) -> Term {
        if d == 0 || rng.next() % 5 == 0 {
            return match rng.next() % 5 {
                0 => Term::ZERO,
                1 => Term::ONES,
                i => Term::v(i as usize - 2),
            };
        }
        let o = [ADD, SUB, AND, OR, XOR, SHL1, SHR1, SHR1, LT][(rng.next() % 9) as usize];
        let a = mk(rng, d - 1);
        let b = if o == SHL1 || o == SHR1 { Term::ZERO } else { mk(rng, d - 1) };
        Term::op(o, a, b)
    }

    /// Each lagged side, fed `f = [p >= n - 1]`, outputs its term's bit `p - lag` at steps `lag..n + lag` and false
    /// after, whatever the operand bits past `n`; the two sides are random terms, so their own lags differ and the
    /// shallower side is aligned to the pair's lag.
    #[test]
    fn lagged_matches_interp() {
        let mut rng = Rng(777);
        let (mut bad, mut done, mut refused, mut unequal) = (0, 0, 0, 0);
        while done < 2000 {
            let (t, u) = (mk(&mut rng, 4), mk(&mut rng, 3));
            if !has(&t, SHR1) {
                continue;
            }
            let Some(pair) = Pair::parse(&t, &u, 3) else {
                refused += 1;
                continue;
            };
            done += 1;
            unequal += (Pair::parse(&t, &t, 3).unwrap().lag != Pair::parse(&u, &u, 3).map_or(0, |p| p.lag)) as usize;
            let l = pair.lag;
            for (m, t) in pair.sides.iter().zip([&t, &u]) {
                for n in 1..=6usize {
                    let mask = (1u128 << n) - 1;
                    for _ in 0..20 {
                        let vals: Vec<u128> = (0..3).map(|_| rng.next() as u128 & mask).collect();
                        let want = t.interp(n, &vals);
                        let mut s = vec![false; m.carries()];
                        for p in 0..n + l + 3 {
                            let mut u: Vec<bool> = (0..3).map(|i| if p < n { vals[i] >> p & 1 == 1 } else { rng.next() & 1 == 1 }).collect();
                            u.push(p + 1 >= n);
                            let (o, nx) = m.step(&Bools, &u, &s);
                            s = nx;
                            let exp = p >= l && p < n + l && want >> (p - l) & 1 == 1;
                            if o != exp {
                                bad += 1;
                                if bad <= 10 {
                                    println!("MISMATCH {} n={n} vals={vals:?} step={p} L={l} got={o} want={exp}", t.show());
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        println!("lagged_matches_interp: {done} pairs ({unequal} of unequal lag), {refused} lt refusals, {bad} mismatches");
        assert!(refused > 0, "no lt term was tried");
        assert!(unequal > done / 4, "{unequal} of {done} pairs of unequal lag");
        assert_eq!(bad, 0);
    }
}
