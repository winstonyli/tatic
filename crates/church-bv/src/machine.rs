use super::rewrite::Node;
use super::*;

mod lag;
use lag::bare_bit;
pub use lag::Pair;

/// The value of an add-free bitwise term at one bit position, with its `GoodBool` witness, given the operand bits.
pub fn term_gb<G: Gates>(g: &G, tm: &Term, u: &[G::S]) -> G::S {
    match *tm.node() {
        Node::V(i) => u[i].clone(),
        Node::Zero => g.konst(false),
        Node::Ones => g.konst(true),
        Node::Op(o, a, b) => match OP_INFO[o].truth {
            Some(tt) => g.gate(tt, &term_gb(g, &a, u), &term_gb(g, &b, u)),
            None => panic!("`add` inside a leaf"),
        },
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Src {
    Leaf(usize),
    Node(usize),
}

/// A sum tree flattened in post-order: `nodes[i]` adds two sources; `root` is the last node, or the only leaf of
/// a bare add-free term (no carries).
pub struct Machine {
    pub leaves: Vec<Term>,
    /// `(left, right, op)`, `op` as in `Node::Op`: `ADD`, `SUB` and `LT` nodes carry a bit between positions (an lt,
    /// only at the root, outputs it), a row with a truth table combines its operands' bits at the same position, and
    /// `SHL1` delays its operand by one position.
    pub nodes: Vec<(Src, Src, usize)>,
    pub root: Src,
}

impl Machine {
    /// A description that determines the machine (for lemma cache keys).
    pub fn key(&self) -> String {
        format!("{}|{:?}|{:?}", self.leaves.iter().map(|l| l.show()).collect::<Vec<_>>().join(","), self.nodes, self.root)
    }

    /// A term over variables and constants with no `shr1` and `lt` only at the root: the machine computes it one bit
    /// position at a time.
    pub fn parse(t: &Term) -> Option<Machine> {
        // equal subterms are one node (so a chain of delay cells serves every shift of the same operand)
        fn go(t: &Term, m: &mut Machine, seen: &mut hashbrown::HashMap<Term, Src>, root: bool) -> Option<Src> {
            match *t.node() {
                Node::Op(o, a, b) => {
                    if o == SHR1 {
                        return None; // a right shift reads a later position: not a left-to-right machine
                    }
                    if o == LT && !root {
                        return None; // an `lt`'s stream is its borrow, not a word whose bit `i` is the comparison
                    }
                    let key = *t;
                    if let Some(src) = seen.get(&key) {
                        return Some(*src);
                    }
                    let a = go(&a, m, seen, false)?;
                    let b = if o == SHL1 { a } else { go(&b, m, seen, false)? };
                    m.nodes.push((a, b, o));
                    let src = Src::Node(m.nodes.len() - 1);
                    seen.insert(key, src);
                    Some(src)
                }
                _ => {
                    m.leaves.push(*t);
                    Some(Src::Leaf(m.leaves.len() - 1))
                }
            }
        }
        let mut m = Machine { leaves: vec![], nodes: vec![], root: Src::Leaf(0) };
        m.root = go(t, &mut m, &mut Default::default(), true)?;
        Some(m)
    }

    /// The number of carries: one per node whose operator carries (add, sub, lt and shl1; `OP_INFO`).
    pub fn carries(&self) -> usize {
        self.nodes.iter().filter(|n| OP_INFO[n.2].carries).count()
    }

    /// Whether the root is `lt`: the result is one bit, the output at position `n` (the borrow into it), which `tree_proof` pads to the 0/1 word.
    pub fn last(&self) -> bool {
        matches!(self.root, Src::Node(i) if self.nodes[i].2 == LT)
    }

    /// Whether `moore_encoding` can relate the two machines: both or neither root is an `lt` (one output bit, not a vector).
    pub fn comparable(&self, other: &Machine) -> bool {
        self.last() == other.last()
    }

    /// One position: `(output bit, next carries)` from the operand bits `u` and the carries `s`.
    pub fn step<G: Gates>(&self, g: &G, u: &[G::S], s: &[G::S]) -> (G::S, Vec<G::S>) {
        let leaf: Vec<G::S> = self.leaves.iter().map(|l| term_gb(g, l, u)).collect();
        let (mut val, mut next): (Vec<G::S>, Vec<G::S>) = (vec![], vec![]);
        let ones = g.konst(true);
        for (a, b, o) in self.nodes.iter() {
            let src = |s: &Src| match s {
                Src::Leaf(j) => leaf[*j].clone(),
                Src::Node(j) => val[*j].clone(),
            };
            let (x, y) = (src(a), src(b));
            let v = match OP_INFO[*o].truth {
                Some(tt) => g.gate(tt, &x, &y),
                None => match *o {
                    SHL1 => {
                        // a delay cell: the output is last position's operand bit
                        next.push(x.clone());
                        s[next.len() - 1].clone()
                    }
                    _ => {
                        let c = &s[next.len()];
                        // a subtractor's borrow is maj(~a, b, s)
                        next.push(if *o != ADD { g.maj(&g.gate(XOR_TRUTH, &x, &ones), &y, c) } else { g.maj(&x, &y, c) });
                        // an `lt`'s value at a position is the borrow into it: at the root, the result once every position is in
                        if *o == LT { c.clone() } else { g.sum3(&x, &y, c) }
                    }
                },
            };
            val.push(v);
        }
        let out = match self.root {
            Src::Leaf(j) => leaf[j].clone(),
            Src::Node(j) => val[j].clone(),
        };
        (out, next)
    }
}

pub struct Encoding {
    /// `phi[side][j][s]`, `s` the side's carries as a number (first carry most significant).
    pub phi: [Vec<Vec<bool>>; 2],
    /// `g[0]` output, `g[1 + j]` next `phi_j`, indexed by (the `k` operand bits, then the `m` phi values), first most significant.
    pub g: Vec<Vec<bool>>,
    /// `reach[side][s]`: whether the side reaches carries `s` from all-false (`reachable`).
    pub reach: [Vec<bool>; 2],
}

/// The carry vectors a machine reaches from all-false over every input, from its `raw_table` (`c` carries, `k` inputs).
pub fn reachable(raw: &[Vec<bool>], c: usize, k: usize) -> Vec<bool> {
    let mut seen = vec![false; 1 << c];
    seen[0] = true;
    let mut todo = vec![0];
    while let Some(s) = todo.pop() {
        for u in 0..1usize << k {
            let next = index_of(&raw[u << c | s][1..]);
            if !std::mem::replace(&mut seen[next], true) {
                todo.push(next);
            }
        }
    }
    seen
}

/// `Pi F G. Id(f, t) -> Id(mux(f, G, F), mux(t, G, F))`, which converts to `Id(F, G)` where `F` and `G` reduce to
/// lambdas: a guarded lemma's case at carries it cannot reach (l3).
fn absurd() -> (Expr, Expr) {
    let bl = bool0();
    // ctx [F, G, H, x, y, p]
    let motive = lam(bl, lam(bl, lam(id(bl, var(1), var(0)), id(bl, mux(var(2), var(4), var(5)), mux(var(1), var(4), var(5))))));
    let base = lam(bl, refl(mux(var(0), var(2), var(3))));
    let proof = lam(bl, lam(bl, lam(id(bl, f(), t()), jelim(motive, base, f(), t(), var(0)))));
    let ty = pi(bl, pi(bl, pi(id(bl, f(), t()), id(bl, mux(f(), var(1), var(2)), mux(t(), var(1), var(2))))));
    (proof, ty)
}

/// The number with bits `bits`, first most significant.
pub fn index_of(bits: &[bool]) -> usize {
    bits.iter().fold(0, |a, b| a * 2 + *b as usize)
}

/// Each machine's (out, next carries) on all assignments of (operand bits, carries), in plain Booleans.
pub fn raw_table(mach: &Machine, k: usize) -> Vec<Vec<bool>> {
    let c = mach.carries();
    (0..1usize << (k + c))
        .map(|r| {
            let bits: Vec<bool> = (0..k + c).map(|pos| r >> (k + c - 1 - pos) & 1 == 1).collect();
            let (o, next) = mach.step(&Bools, &bits[..k], &bits[k..]);
            std::iter::once(o).chain(next).collect()
        })
        .collect()
}

/// The functions `g` for which both machines factor through the encodings `phi` (one set per side) at the carries
/// each side reaches (`reach`), if any.
pub fn try_encoding(raw: &[Vec<Vec<bool>>; 2], k: usize, phi: &[Vec<Vec<bool>>; 2], reach: &[Vec<bool>; 2]) -> Option<Vec<Vec<bool>>> {
    let m = phi[0].len();
    let mut g: Vec<Vec<Option<bool>>> = vec![vec![None; 1 << (k + m)]; 1 + m];
    for side in 0..2 {
        let c = raw[side][0].len() - 1;
        let ph = |s: usize| -> Vec<bool> { phi[side].iter().map(|t| t[s]).collect() };
        for (r, row) in raw[side].iter().enumerate() {
            let (u, s) = (r >> c, r & ((1 << c) - 1));
            if !reach[side][s] {
                continue;
            }
            let key = u << m | index_of(&ph(s));
            for (j, v) in std::iter::once(row[0]).chain(ph(index_of(&row[1..]))).enumerate() {
                match g[j][key] {
                    Some(old) if old != v => return None,
                    _ => g[j][key] = Some(v),
                }
            }
        }
    }
    Some(g.into_iter().map(|t| t.into_iter().map(|v| v.unwrap_or(false)).collect()).collect())
}

/// The coarsest consistent encoding, by Moore partition refinement over the carry vectors both machines reach from
/// all-false: two vectors share a class iff no input sequence tells them apart (the same outputs; a root `lt` outputs its
/// borrow). The class number, in binary, is the phi value; a vector a side does not reach is in class 0, and only a
/// guarded lemma reads it (`StepProof`). `None` when the two start states differ, i.e. the terms differ at some width,
/// or when only one root is an `lt`; whether the start states share a class depends only on what they reach.
pub fn moore_encoding(m1: &Machine, m2: &Machine, k: usize) -> Option<Encoding> {
    if !m1.comparable(m2) {
        return None;
    }
    let raw = [raw_table(m1, k), raw_table(m2, k)];
    let cs = [m1.carries(), m2.carries()];
    let reach = [0, 1].map(|side| reachable(&raw[side], cs[side], k));
    // class[side][s]
    let mut class: [Vec<usize>; 2] = [0, 1].map(|side| vec![0; 1 << cs[side]]);
    let mut count = 0;
    loop {
        let mut ids: hashbrown::HashMap<Vec<(usize, bool, usize)>, usize> = Default::default();
        let mut next: [Vec<usize>; 2] = [vec![0; class[0].len()], vec![0; class[1].len()]];
        for side in 0..2 {
            for s in (0..1usize << cs[side]).filter(|&s| reach[side][s]) {
                let sig: Vec<(usize, bool, usize)> = std::iter::once((class[side][s], false, 0))
                    .chain((0..1usize << k).map(|u| {
                        let row = &raw[side][u << cs[side] | s];
                        (usize::MAX, row[0], class[side][index_of(&row[1..])])
                    }))
                    .collect();
                let fresh = ids.len();
                next[side][s] = *ids.entry(sig).or_insert(fresh);
            }
        }
        let done = ids.len() == count;
        count = ids.len();
        class = next;
        if done {
            break;
        }
    }
    if class[0][0] != class[1][0] {
        return None;
    }
    let m = (count.max(2) - 1).ilog2() as usize + 1;
    let phi: [Vec<Vec<bool>>; 2] = [0, 1].map(|side| (0..m).map(|j| class[side].iter().map(|c| c >> (m - 1 - j) & 1 == 1).collect()).collect());
    try_encoding(&raw, k, &phi, &reach).map(|g| Encoding { phi, g, reach })
}

/// The most bits a lemma of `add_tree_law` splits on (`Pair::bits`: its case trees have 2^bits leaves); env `TREE_BITS`.
/// 16 proves 4 held-out laws that 14 (the most any pair reached under the carry cap of 10 it replaced) leaves, with the gate
/// unchanged (docs/decisions/2026-11-30-a-more-novel-kernel.md, "A leaf budget for the carry cap (j2, 2026-11-30)").
pub fn tree_bits(job: &Job) -> usize {
    job.setup().or("TREE_BITS", 16)
}

/// `tree_encoding` results past its cheap screens, by the same key, shared by a process's threads behind one lock: per thread,
/// 87.6% of a sweep's searches redid another thread's (docs/tier-cycle/, "Survey: long-lived sweep workers"). Pure in its key;
/// `tree_bits()` is a screen before the lookup.
static TREE_ENCS: crate::task::SharedMemo<(usize, usize, Term, Term), Option<std::sync::Arc<Encoding>>> = crate::task::SharedMemo::new();

/// Whether `t1 = t2` (two sum trees of add-free leaves over `k` good vectors) has a carry encoding, and which: found by
/// `moore_encoding`; `None` when there is none. Builds no kernel terms.
pub fn tree_encoding(job: &Job, n: usize, k: usize, t1: &Term, t2: &Term) -> Option<std::sync::Arc<Encoding>> {
    // the cheap screens are not cached
    if !t1.plausibly_equals(t2, n, k) {
        return None;
    }
    let pair = Pair::parse(t1, t2, k)?;
    let cs = pair.sides.each_ref().map(Machine::carries);
    if pair.bits() > tree_bits(job) || cs[0] + cs[1] == 0 {
        return None;
    }
    let key = (n, k, *t1, *t2);
    if let Some(hit) = TREE_ENCS.get(&key) {
        return hit;
    }
    // the search runs unlocked: two threads may both search a pair, and find the same encoding
    let found = moore_encoding(&pair.sides[0], &pair.sides[1], pair.inputs).map(std::sync::Arc::new);
    TREE_ENCS.insert(key, found.clone());
    found
}

/// Proof of `t1 = t2` for two sum trees of add-free leaves over `k` good vectors, from their carry encoding (`tree_encoding`);
/// `None` when there is none.
pub fn add_tree_law(job: &mut Job, n: usize, k: usize, t1: &Term, t2: &Term) -> Option<(Expr, Expr)> {
    let key = (n, k, *t1, *t2);
    if let Some(hit) = job.lemmas.tree_laws.get(&key).map(|l| l.as_ref().map(|(p, s)| (p.get(), s.get()))) {
        return hit;
    }
    let law = tree_encoding(job, n, k, t1, t2).map(|found| tree_proof(job, n, k, t1, t2, &found));
    job.lemmas.tree_laws.insert(key, law.map(|(p, s)| (tatic_kernel::persist(p), tatic_kernel::persist(s))));
    law
}

// at a leaf's literal bits, once for the side's m + 1 F lemmas: (output, next carries, phi of the carries)
type Step = std::rc::Rc<(Expr, Vec<Expr>, Vec<Expr>)>;

/// One bit position's step proof over two machines and an encoding: the lemmas `Id(F_j, G_j(operand bits, phi(carries)))`
/// and the position's equations from them. On a side that cannot reach every carry vector each lemma is guarded by
/// `Id(I(carries), true)` (I its `reach` table), and slot m + 1 is preservation: `Id(I(carries), true) -> Id(I(next), true)`.
pub(crate) struct StepProof<'a> {
    pub(crate) machines: &'a [Machine; 2],
    pub(crate) enc: &'a Encoding,
    pub(crate) k: usize,
    steps: std::cell::RefCell<hashbrown::HashMap<(usize, Vec<bool>), Step>>,
    // the encoding's tables as closed lambdas (`table_body`), built once: each leaf of a lemma applies them (m1)
    phi_body: [Vec<Expr>; 2],
    g_body: Vec<Expr>,
    // a side's I, where it does not reach every carry vector
    guard: [Option<Expr>; 2],
}

impl<'a> StepProof<'a> {
    pub(crate) fn new(machines: &'a [Machine; 2], enc: &'a Encoding, k: usize) -> Self {
        let bodies = |tabs: &[Vec<bool>]| tabs.iter().map(|rows| table_body(rows.clone())).collect();
        let (phi_body, g_body) = (enc.phi.each_ref().map(|p| bodies(p)), bodies(&enc.g));
        let guard = enc.reach.each_ref().map(|r| r.contains(&false).then(|| table_body(r.clone())));
        StepProof { machines, enc, k, steps: Default::default(), phi_body, g_body, guard }
    }
    pub(crate) fn guarded(&self, side: usize) -> bool {
        self.guard[side].is_some()
    }
    pub(crate) fn phi(&self, side: usize, j: usize, s: &[Expr]) -> Expr {
        apps(self.phi_body[side][j], s.to_vec())
    }
    fn g(&self, j: usize, v: &[Expr]) -> Expr {
        apps(self.g_body[j], v.to_vec())
    }
    /// A side's step at (operand bits, carries): (output, next carries).
    pub(crate) fn step_of(&self, side: usize, v: &[Expr]) -> (Expr, Vec<Expr>) {
        let dummy: Vec<Gb> = v.iter().map(|e| Gb { e: *e, g: f() }).collect();
        let (o, next) = self.machines[side].step(&GoodOps, &dummy[..self.k], &dummy[self.k..]);
        (o.e, next.into_iter().map(|g| g.e).collect())
    }
    // F_j of a side at symbolic (operand bits, carries): j = 0 output, 1..=m the next phi values
    fn side_f(&self, side: usize, j: usize, v: &[Expr]) -> Expr {
        let (o, next) = self.step_of(side, v);
        match j {
            0 => o,
            _ => self.phi(side, j - 1, &next),
        }
    }
    fn step_at(&self, side: usize, v: &[Expr], bits: Option<&[bool]>) -> Step {
        let build = || {
            let (o, next) = self.step_of(side, v);
            std::rc::Rc::new((o, next, (0..self.enc.phi[0].len()).map(|q| self.phi(side, q, &v[self.k..])).collect()))
        };
        let Some(bits) = bits else { return build() };
        if let Some(hit) = self.steps.borrow().get(&(side, bits.to_vec())) {
            return hit.clone();
        }
        let s = build();
        self.steps.borrow_mut().insert((side, bits.to_vec()), s.clone());
        s
    }
    /// `Id(F_j, G_j(operand bits, phi(carries)))` for a side's `k + carries` bits by case analysis, closed, and its type.
    /// Decision-diagram proofs lost to the case tree at nv = 9 and 11 (docs/tier-cycle/, "Decision diagrams deleted").
    /// On a guarded side (`absurd` its bound lemma) the statement is `Id(I(carries), true) -> ..`, the case tree splits
    /// the carries first, and a node no reachable carries complete closes by `absurd` where both sides reduce to lambdas
    /// (no eta: a bare carry output splits on to its literal leaves).
    pub(crate) fn lemma(&self, side: usize, j: usize, absurd: Option<Expr>) -> (Expr, Expr) {
        let (k, m) = (self.k, self.enc.phi[0].len());
        let (bl, c) = (bool0(), self.machines[side].carries());
        let nv = k + c;
        // the leaf's bits too at a leaf (`Some`), the symbolic ones in the statement (`None`)
        let ab = |v: &[Expr], bits: Option<&[bool]>| {
            let s = self.step_at(side, v, bits);
            if j > m {
                return (apps(self.guard[side].unwrap(), s.1.clone()), t());
            }
            let key: Vec<Expr> = v[..k].iter().chain(&s.2).cloned().collect();
            (if j == 0 { s.0 } else { self.phi(side, j - 1, &s.1) }, self.g(j, &key))
        };
        let lits = |bits: &[bool]| bits.iter().map(|b| bit(*b)).collect::<Vec<_>>();
        let Some(i) = self.guard[side] else {
            let body = |v: &[Expr]| {
                let (a, b) = ab(v, None);
                id(bl, a, b)
            };
            return lemma_n(nv, &body, &|bits: &[bool]| refl(ab(&lits(bits), Some(bits)).0));
        };
        let absurd = absurd.expect("a guarded side's absurd lemma");
        let hyp = |v: &[Expr]| id(bl, apps(i, v[k..].to_vec()), t());
        let body = |v: &[Expr]| {
            let (a, b) = ab(v, None);
            arrow(hyp(v), id(bl, a, b))
        };
        let leaf = |bits: &[bool]| {
            let l = lits(bits);
            lam(hyp(&l), refl(ab(&l, Some(bits)).0))
        };
        let reach = &self.enc.reach[side];
        let lambda = |e: &Expr| matches!(tatic_kernel::whnf(e).node(), tatic_kernel::Node::Lam(..));
        let cut = |vals: &[Option<bool>], v: &[Expr]| {
            let d = vals[k..].iter().take_while(|x| x.is_some()).count();
            let lo = index_of(&vals[k..k + d].iter().map(|x| x.unwrap()).collect::<Vec<_>>()) << (c - d);
            if reach[lo..lo + (1 << (c - d))].contains(&true) {
                return None;
            }
            let (a, b) = ab(v, None);
            (lambda(&a) && lambda(&b)).then(|| lam(hyp(v), apps(absurd, vec![shift(&a, 0, 1), shift(&b, 0, 1), var(0)])))
        };
        (lemma_tree(nv, k, &body, &leaf, Some(&cut)), lemma_n_ty(nv, &body))
    }
    /// A side's lemma `lem` at one position: the operand bits and goods `ug`, the carries `st`, then `extra` (a guarded
    /// side's hypothesis).
    pub(crate) fn inst(&self, lem: &Expr, ug: &[Gb], st: &[Gb], extra: &[Expr]) -> Expr {
        let args = ug.iter().chain(st).map(|g| g.e).chain(ug.iter().chain(st).map(|g| g.g)).chain(extra.iter().copied());
        apps(*lem, args.collect())
    }
    /// `(F_j left, F_j right, their equality)` at one position, from the sides' lemmas `lem`, the operand bits and goods
    /// `ug`, the sides' carries `st`, the proofs `ip` that the sides' phi values agree and the sides' `extra` lemma arguments.
    pub(crate) fn eq(&self, j: usize, lem: [&Expr; 2], ug: &[Gb], st: [&[Gb]; 2], ip: &[Expr], extra: [&[Expr]; 2]) -> (Expr, Expr, Expr) {
        let m = self.enc.phi[0].len();
        let bl = bool0();
        let tr = |x: &Expr, y: &Expr, w: &Expr, p: Expr, q: Expr| trans_proof(&bl, x, y, w, p, q);
        let ub: Vec<Expr> = ug.iter().map(|g| g.e).collect();
        let sx = |side: usize| -> Vec<Expr> { st[side].iter().map(|g| g.e).collect() };
        let vs = |side: usize| -> Vec<Expr> { ub.iter().cloned().chain(sx(side)).collect() };
        let pq = |side: usize| -> Vec<Expr> { (0..m).map(|q| self.phi(side, q, &sx(side))).collect() };
        let key = |p: &[Expr]| -> Vec<Expr> { ub.iter().cloned().chain(p.iter().cloned()).collect() };
        let (fl, fr) = (self.side_f(0, j, &vs(0)), self.side_f(1, j, &vs(1)));
        let (pl, pr) = (pq(0), pq(1));
        let (gl, gr) = (self.g(j, &key(&pl)), self.g(j, &key(&pr)));
        let inst = |side: usize| self.inst(lem[side], ug, st[side], extra[side]);
        let mut fmap = self.g(j, &ub.iter().map(|e| shift(e, 0, m as i32)).chain((0..m).map(|q| var((m - 1 - q) as u32))).collect::<Vec<_>>());
        for _ in 0..m {
            fmap = lam(bl, fmap);
        }
        let link = cong_n(&bl, &bl, &fmap, &pl, &pr, ip.to_vec());
        let back = sym(&bl, &fr, &gr, inst(1));
        let mid = tr(&gl, &gr, &fr, link, back);
        (fl, fr, tr(&fl, &gl, &fr, inst(0), mid))
    }
}

fn tree_proof(job: &mut Job, n: usize, k: usize, t1: &Term, t2: &Term, enc: &Encoding) -> (Expr, Expr) {
    let Pair { sides: machines, lag, inputs, .. } = Pair::parse(t1, t2, k).expect("a machine");
    let last = machines[0].last();
    let cs = machines.each_ref().map(Machine::carries);
    let m = enc.phi[0].len();
    let sp = StepProof::new(&machines, enc, inputs);
    // bound only for a guarded side, so a pair whose sides reach every carry vector binds today's lemmas
    let absurd = (sp.guarded(0) || sp.guarded(1)).then(|| shared_lemma(job, "tree|absurd".into(), |_| absurd()).0);
    // a side that is a variable under shifts outputs the eta-expansion of the statement's bit: bound only for such a side
    let terms = [t1, t2];
    let eta = (lag > 0 && terms.iter().any(|t| bare_bit(t, n, 0).is_some())).then(|| shared_lemma(job, "tree|eta".into(), |_| eta_lemma()).0);
    // lemmas Id(F_j, G_j(operand bits, phi(carries))), shared across conjectures: keyed on the side machine, the
    // encoding tables and the lemma; a guarded side's preservation lemma (slot m + 1) on the machine and inputs alone (u1)
    let lemmas: Vec<Vec<Expr>> = (0..2)
        .map(|side| {
            (0..=m + sp.guarded(side) as usize)
                .map(|j| {
                    let nv = inputs + cs[side];
                    let key = match j > m {
                        true => format!("tree|{}|{inputs}|{nv}|keeps", machines[side].key()),
                        false => format!("tree|{}|{inputs}|{nv}|F{j}|{:?}|{:?}", machines[side].key(), enc.g[j], enc.phi[side]),
                    };
                    shared_lemma(job, key, |_| sp.lemma(side, j, absurd)).0
                })
                .collect()
        })
        .collect();
    let core = |bits: VarBitFn, goods: VarBitFn| {
        let zero = Gb { e: f(), g: good_bit(false) };
        let mut st: Vec<Vec<Gb>> = (0..2).map(|side| vec![zero.clone(); cs[side]]).collect();
        // the initial phi values agree by evaluation (both are the constant false)
        let mut ip: Vec<Expr> = (0..m).map(|j| refl(sp.phi(0, j, &vec![f(); cs[0]]))).collect();
        // a guarded side's `Id(I(carries), true)`: at all-false by evaluation, then by its preservation lemma
        let mut hp: Vec<Vec<Expr>> = (0..2).map(|side| if sp.guarded(side) { vec![refl(t())] } else { vec![] }).collect();
        let (mut s1, mut s2, mut e) = (vec![], vec![], vec![]);
        // a root `lt`'s result is its output at position `n`, past the operand bits (any bits: it outputs a carry); a
        // lagged side's word is its outputs at `lag..n + lag`
        let (first, end) = (if last { n } else { lag }, n + lag + last as usize);
        for i in 0..end {
            let mut ug: Vec<Gb> = (0..k).map(|v| if i < n { Gb { e: bits(v, i), g: goods(v, i) } } else { zero.clone() }).collect();
            if inputs > k {
                // `f`, which the latch reads: `[i >= n - 1]`
                ug.push(Gb { e: bit(i + 1 >= n), g: good_bit(i + 1 >= n) });
            }
            let eq = |j: usize| sp.eq(j, [&lemmas[0][j], &lemmas[1][j]], &ug, [&st[0], &st[1]], &ip, [&hp[0], &hp[1]]);
            if i >= first {
                let (mut l, mut r, mut p) = eq(0);
                // `x = eta x` by `GoodBool x`, where `eta x` converts to a bare side's output `and(true, x)`
                if let Some(eta) = eta {
                    for side in 0..2 {
                        if let Some(Some((v, j))) = bare_bit(terms[side], n, i - first) {
                            let (x, bl) = (bits(v, j), bool0());
                            let h = app2(eta, x, goods(v, j));
                            (p, l, r) = match side {
                                0 => (trans_proof(&bl, &x, &l, &r, h, p), x, r),
                                _ => (trans_proof(&bl, &l, &r, &x, p, sym(&bl, &x, &r, h)), l, x),
                            };
                        }
                    }
                }
                s1.push(l);
                s2.push(r);
                e.push(p);
            }
            if i + 1 == end {
                break;
            }
            ip = (1..=m).map(|j| eq(j).2).collect();
            for side in 0..2 {
                if let Some(keeps) = lemmas[side].get(m + 1) {
                    hp[side] = vec![sp.inst(keeps, &ug, &st[side], &hp[side])];
                }
                st[side] = machines[side].step(&GoodOps, &ug, &st[side]).1;
            }
        }
        // `lt` is a 0/1 word (`lt_word`): the result bit is bit 0, and bits 1..n are false on both sides
        if last {
            for _ in 1..n {
                (s1.push(f()), s2.push(f()), e.push(refl(f())));
            }
        }
        (s1, s2, e)
    };
    k_var_law(n, k, t1, t2, &core)
}

// ---- Comparison (search note section 20): `lt a b` is the final borrow of the chain for `a - b`, a `Bool0` result.

/// The conjectures of a term pool of `(rank, term)`: terms with equal values on every width-`n` tuple of `nv` variables are
/// paired with the group's head, its least member by `(rank, Ord)` whatever order the pool arrives in. They come in no
/// particular order (a map's): `search::shuffled` orders them.
pub fn pool_conjectures(pool: impl IntoIterator<Item = (usize, Term)>, n: usize, nv: usize) -> Vec<(Term, Term)> {
    use hashbrown::hash_map::Entry;
    let pool: Vec<(usize, Term)> = pool.into_iter().collect();
    let classes = value_classes(&pool.iter().map(|p| p.1).collect::<Vec<_>>(), n, nv);
    // per group: its head and the rest (a Vec that stays unallocated for a singleton)
    let mut groups: hashbrown::HashMap<u32, ((usize, Term), Vec<Term>)> = Default::default();
    for ((rank, t), class) in pool.into_iter().zip(classes) {
        match groups.entry(class) {
            Entry::Vacant(e) => {
                e.insert(((rank, t), vec![]));
            }
            Entry::Occupied(mut e) => {
                let (head, rest) = e.get_mut();
                if (rank, t) < (head.0, head.1) {
                    rest.push(std::mem::replace(head, (rank, t)).1);
                } else {
                    rest.push(t);
                }
            }
        }
    }
    groups.values().flat_map(|((_, h), rest)| rest.iter().map(move |t| (*h, *t))).collect()
}

// ---- Constant shifts (search note section 20). A shift reads another position, so it is not a carry machine; it
// is a rewiring of leaves. Laws over bitwise terms with constant shifts are proved per position: each position's
// equality is case analysis over the (variable, source position) bits it reads.

/// `x << k` (`left`) or `x >> k` as a vector operation: output bit `i` is input bit `i - k` (or `i + k`), else false.
pub fn shift_bv(n: usize, k: usize, left: bool) -> Expr {
    let d = 3 + n; // depth at the innermost body: a C kk a0..
    let v = |pos: usize| var((d - 1 - pos) as u32);
    let outs: Vec<Expr> = (0..n).map(|i| shift_src(n, k, left, i).map_or_else(f, |j| v(3 + j))).collect();
    let mut body = apps(v(2), outs);
    for _ in 0..n {
        body = lam(bool0(), body);
    }
    lam(bv_ty(n), lam(sort(1), lam(karrow(n), app2(var(2), var(1), body))))
}

/// The input position that output position `i` of a shift reads, if any.
pub fn shift_src(n: usize, k: usize, left: bool, i: usize) -> Option<usize> {
    if left { i.checked_sub(k) } else { Some(i + k).filter(|j| *j < n) }
}

/// Terms whose bit at a position reads bits of the variables at (possibly other) positions: the interface of `pos_law`.
pub trait PosTerm {
    fn pos_eval(&self, n: usize, vals: &[Expr]) -> Expr;
    fn pos_atoms(&self, n: usize, i: usize, out: &mut Vec<(usize, usize)>);
    fn pos_bit(&self, n: usize, i: usize, bit: &dyn Fn(usize, usize) -> Expr) -> Expr;
}
/// `Term`s without add/sub/lt: bitwise operators and the one-bit shifts.
impl PosTerm for Term {
    fn pos_eval(&self, n: usize, vals: &[Expr]) -> Expr {
        self.eval(&ops_for(n), n, vals)
    }
    fn pos_atoms(&self, n: usize, i: usize, out: &mut Vec<(usize, usize)>) {
        match *self.node() {
            Node::V(v) => out.push((v, i)),
            Node::Zero | Node::Ones => {}
            Node::Op(SHL1, a, _) => {
                if let Some(j) = i.checked_sub(1) {
                    a.pos_atoms(n, j, out);
                }
            }
            Node::Op(SHR1, a, _) => {
                if i + 1 < n {
                    a.pos_atoms(n, i + 1, out);
                }
            }
            Node::Op(_, a, b) => {
                a.pos_atoms(n, i, out);
                b.pos_atoms(n, i, out);
            }
        }
    }
    fn pos_bit(&self, n: usize, i: usize, bit: &dyn Fn(usize, usize) -> Expr) -> Expr {
        match *self.node() {
            Node::V(v) => bit(v, i),
            Node::Zero => f(),
            Node::Ones => t(),
            Node::Op(SHL1, a, _) => i.checked_sub(1).map_or_else(f, |j| a.pos_bit(n, j, bit)),
            Node::Op(SHR1, a, _) => {
                if i + 1 < n { a.pos_bit(n, i + 1, bit) } else { f() }
            }
            Node::Op(o, a, b) => match OP_INFO[o].truth {
                Some(tt) => gate_app(tt, a.pos_bit(n, i, bit), b.pos_bit(n, i, bit)),
                None => panic!("{} is not bitwise or a shift", OP_INFO[o].name),
            },
        }
    }
}

/// Proof of `t1 = t2` over `k` good vectors: per position, case analysis over the bits both sides read.
pub fn pos_law<T: PosTerm>(n: usize, k: usize, t1: &T, t2: &T) -> (Expr, Expr) {
    let sides = |args: &[Expr]| (t1.pos_eval(n, args), t2.pos_eval(n, args));
    k_var_law_to(n, k, &sides, &|bits, goods| {
        let (mut s1, mut s2, mut e) = (vec![], vec![], vec![]);
        for i in 0..n {
            let mut atoms = vec![];
            t1.pos_atoms(n, i, &mut atoms);
            t2.pos_atoms(n, i, &mut atoms);
            atoms.sort();
            atoms.dedup();
            let at = |vals: &[Expr]| {
                let lookup = |v: usize, j: usize| vals[atoms.iter().position(|a| *a == (v, j)).unwrap()];
                (t1.pos_bit(n, i, &lookup), t2.pos_bit(n, i, &lookup))
            };
            let (lemma, _) = lemma_n(
                atoms.len(),
                &|vals| {
                    let (a, b) = at(vals);
                    id(bool0(), a, b)
                },
                &|bs| refl(at(&bs.iter().map(|b| bit(*b)).collect::<Vec<_>>()).0),
            );
            let bit_vars: Vec<Expr> = atoms.iter().map(|(v, j)| bits(*v, *j)).collect();
            let args: Vec<Expr> = bit_vars.iter().cloned().chain(atoms.iter().map(|(v, j)| goods(*v, *j))).collect();
            let (a, b) = at(&bit_vars);
            s1.push(a);
            s2.push(b);
            e.push(apps(lemma, args));
        }
        let fbody = bits_to_bv(n);
        cong_n(&bool0(), &bv_ty(n), &fbody, &s1, &s2, e)
    })
}

#[cfg(test)]
mod tests;
