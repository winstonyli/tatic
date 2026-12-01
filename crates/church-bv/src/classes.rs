//! The learned class table (docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md): terms over x, y, z, 0
//! and -1 to size `SIZE`, enumerated from representatives only and keyed by their values on a learned key
//! (`class_key.txt`, baked in) and their sort. A class's representative is its smallest member `Machine::parse` takes,
//! else its smallest (decision 7). `lookup` and `rep` look a term's class up; `step` and `normalize` use a replacement only with a
//! proof (§3).

use super::*;
use super::rewrite::{zip_op, Node};
use std::sync::{Arc, Mutex, OnceLock};
use crate::task::SharedMemo;

/// The operators in enumeration order; `shl1` and `shr1` are unary, enumerated with the second operand `0`.
pub const OPS: [usize; 8] = [ADD, AND, OR, XOR, SUB, SHL1, SHR1, LT];
/// The largest term size the table enumerates (decision 4).
pub const SIZE: usize = 9;
/// The key, learned by `regenerate_key` and baked in, so the table depends only on the source.
pub const KEY_FILE: &str = include_str!("../data/class_key.txt");
const REGENERATE: &str = "<exe> classes::regenerate_key --exact --ignored --nocapture, then rebuild";

/// The table's key: per width, its inputs (x, y, z).
#[derive(Clone, Debug, PartialEq)]
pub struct Key {
    pub sets: Vec<(usize, Vec<[u128; 3]>)>,
}

impl Key {
    /// The header the build expects: its operators in order and its size.
    fn header() -> String {
        format!("ops {} size {SIZE}", OPS.map(|o| OP_INFO[o].name).join(" "))
    }

    /// A key file's inputs; an error when its header is not this build's (it was learned for another table) or a line is
    /// not `<width> <x> <y> <z>` with a width of 1 to 8.
    pub fn parse(text: &str) -> Result<Key, String> {
        let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
        let head = lines.next().unwrap_or("");
        if head != Key::header() {
            return Err(format!("class key header {head:?} is not {:?}: regenerate the key ({REGENERATE})", Key::header()));
        }
        let mut key = Key { sets: vec![] };
        for l in lines {
            let f: Vec<u128> = l.split_whitespace().map(str::parse).collect::<Result<_, _>>().map_err(|e| format!("class key line {l:?}: {e}"))?;
            let &[w, x, y, z] = f.as_slice() else {
                return Err(format!("class key line {l:?}: not `<width> <x> <y> <z>`"));
            };
            if !(1..=8).contains(&w) || [x, y, z].iter().any(|v| *v > low_bits(w as usize)) {
                return Err(format!("class key line {l:?}: width 1 to 8 and values within it"));
            }
            key.push(w as usize, [x, y, z]);
        }
        Ok(key)
    }

    /// The key file's text.
    #[cfg(test)]
    pub fn text(&self) -> String {
        let mut s = Key::header() + "\n";
        for (w, ins) in &self.sets {
            for x in ins {
                s += &format!("{w} {} {} {}\n", x[0], x[1], x[2]);
            }
        }
        s
    }

    /// Adds an input at width `w`.
    pub fn push(&mut self, w: usize, x: [u128; 3]) {
        match self.sets.iter_mut().find(|s| s.0 == w) {
            Some(s) => s.1.push(x),
            None => self.sets.push((w, vec![x])),
        }
    }

    /// The refinement's start: the 8 tuples of 0s and 1s, at width 8.
    #[cfg(test)]
    pub fn start() -> Key {
        let mut k = Key { sets: vec![] };
        for i in 0..8u128 {
            k.push(8, [0, 1, 2].map(|v| i >> v & 1));
        }
        k
    }

    /// Inputs over all widths.
    pub fn len(&self) -> usize {
        self.sets.iter().map(|s| s.1.len()).sum()
    }
}

/// A key file's text reads back as the same key, and the baked-in file parses.
#[test]
fn a_key_round_trips_through_its_text() {
    let mut k = Key::start();
    k.push(4, [15, 0, 7]);
    k.push(3, [1, 2, 3]);
    assert_eq!(Key::parse(&k.text()), Ok(k.clone()));
    assert_eq!(k.len(), 10);
    assert!(Key::parse(KEY_FILE).is_ok(), "{:?}", Key::parse(KEY_FILE).err());
}

/// A key learned for another operator set or size, or a malformed line, is refused with the regeneration command.
#[test]
fn a_key_with_another_header_names_the_regeneration() {
    let other_ops = Key::start().text().replacen(" lt size", " size", 1);
    let other_size = Key::start().text().replacen("size 9", "size 11", 1);
    for text in [other_ops, other_size] {
        let e = Key::parse(&text).unwrap_err();
        assert!(e.contains("classes::regenerate_key"), "{e}");
    }
    let head = Key::start().text().lines().next().unwrap().to_string();
    assert!(Key::parse(&format!("{head}\n8 1 2\n")).is_err(), "three fields");
    assert!(Key::parse(&format!("{head}\n4 16 0 0\n")).is_err(), "a value wider than its width");
    assert!(Key::parse(&format!("{head}\n9 0 0 0\n")).is_err(), "width 9");
}

/// Built from the key file to size 5 (spec "Testing"): padding maps to its leaf, value-equal two-leaf nodes (the
/// old twin filter's classes) share a representative, a unary operator's ignored operand becomes `0`, and an `lt` whose first member the
/// machine refuses is represented by a later one it takes (decision 7: both size 5, the `shr1` one enumerated first).
#[test]
fn the_size_5_table_maps_terms_to_their_representatives() {
    let (c, _) = Classes::build(&Key::parse(KEY_FILE).unwrap(), 5, 0, 0);
    let n = |s: &str| c.canonical(&parse_term(s)).show();
    assert_eq!(n("sub(y, y)"), "0");
    assert_eq!(n("add(x, 0)"), "x");
    assert_eq!(n("sub(-1, x)"), "xor(x, -1)");
    assert_eq!(n("xor(x, -1)"), "xor(x, -1)");
    assert_eq!(n("shr1(x, y)"), "shr1(x, 0)");
    assert_eq!(n("lt(0, shr1(x, 0))"), "lt(sub(0, -1), x)");
    let rep = |s: &str| c.rep(&parse_term(s)).map(|t| t.show());
    assert_eq!(rep("add(x, 0)").as_deref(), Some("x"));
    assert_eq!(rep("x"), None, "a representative maps to nothing");
    assert_eq!(rep("add(u, 0)"), None, "a fourth variable");
}

/// Every stored representative is a fixpoint below its root (spec §5): no proper subterm is one the table replaces, a
/// displaced representative included (docs/tier-cycle/, "Displaced representatives stay inside stored ones").
#[test]
fn representatives_are_fixpoints_below_the_root() {
    fn subterms(t: &Term, out: &mut Vec<Term>) {
        if let Node::Op(_, a, b) = *t.node() {
            for s in [a, b] {
                out.push(s);
                subterms(&s, out);
            }
        }
    }
    let (c, _) = Classes::build(&Key::parse(KEY_FILE).unwrap(), SIZE, 0, 0);
    let reps: Vec<Term> = c.map.values().copied().collect();
    let held: Vec<String> = reps
        .iter()
        .filter_map(|r| {
            let mut s = vec![];
            subterms(r, &mut s);
            s.iter().find_map(|u| c.rep(u).map(|n| format!("{} holds {} -> {}", r.show(), u.show(), n.show())))
        })
        .collect();
    assert!(held.is_empty(), "{} representatives hold a replaced subterm, e.g. {:?}", held.len(), &held[..held.len().min(3)]);
}

/// The full table from the key file, pinned: its counts and a fingerprint of its representatives (not of `class_hash`'s
/// keys), so a change to how the build computes or hashes values (not what they are) leaves the table as it was.
#[test]
fn the_full_table_is_pinned() {
    use std::hash::{Hash, Hasher};
    let (c, st) = Classes::build(&Key::parse(KEY_FILE).unwrap(), SIZE, 0, 0);
    let print = c.map.values().fold(0u64, |acc, r| {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        r.show().hash(&mut h);
        acc ^ h.finish()
    });
    assert_eq!((c.len(), st.lts, st.merges, st.displaced, print), (341866, 95616, 647669, 798, 6359512567973285473));
}

/// A class's key: a term's values on the key's inputs (all widths end to end) and whether it is an `lt` (a second sort),
/// hashed to 128 bits (SipHash: foldhash on fixed seeds built no faster, docs/tier-cycle/, "What a build spends").
fn class_hash(vals: &[u8], lt: bool) -> (u64, u64) {
    use std::hash::{Hash, Hasher};
    let (mut h1, mut h2) = (std::collections::hash_map::DefaultHasher::new(), std::collections::hash_map::DefaultHasher::new());
    (lt, vals).hash(&mut h1);
    (0xa5u8, vals, lt).hash(&mut h2);
    (h1.finish(), h2.finish())
}

/// The table: each class's key to its representative, and the lookup's memos: values (one per key width, in key order)
/// and `rep`'s answers, so a term's 432 values are gathered and hashed once per process (run 2026-10-23-phase1-prof).
pub struct Classes {
    map: hashbrown::HashMap<(u64, u64), Term>,
    memos: Mutex<(Vec<ValueMemo<u8>>, hashbrown::HashMap<Term, Option<Term>>)>,
}

/// What a build saw besides the table: the merges the key proposed (a new term whose key a class already has), a uniform
/// sample of them as (member, its class's representative when the build ends), the representatives a later member
/// displaced (decision 7), the `lt` classes, and the build's time.
pub struct BuildStats {
    pub merges: usize,
    pub sample: Vec<(Term, Term)>,
    pub displaced: usize,
    pub lts: usize,
    pub millis: u128,
}

/// The process's table, built on first use from the baked-in key.
static CLASSES: OnceLock<Classes> = OnceLock::new();

impl Classes {
    /// The table to `size` under `key`, from representatives only, with a reservoir sample of `sample_n` merges (`seed`
    /// drives it). The terms' values live only while it builds.
    pub fn build(key: &Key, size: usize, sample_n: usize, mut seed: u128) -> (Classes, BuildStats) {
        let t0 = std::time::Instant::now();
        // the key's inputs end to end, one run per width: (where it starts, its mask), then the end
        let (mut runs, mut cols) = (vec![], [vec![], vec![], vec![]]);
        for (w, ins) in &key.sets {
            runs.push((cols[0].len(), low_bits(*w)));
            for x in ins {
                for v in 0..3 {
                    cols[v].push(x[v] as u8);
                }
            }
        }
        let len = cols[0].len();
        runs.push((len, 0));
        let leaf = |t: &Term| -> Vec<u8> {
            match *t.node() {
                Node::V(v) => cols[v].clone(),
                Node::Zero => vec![0; len],
                _ => runs.windows(2).flat_map(|r| std::iter::repeat_n(r[0].1 as u8, r[1].0 - r[0].0)).collect(),
            }
        };
        // a run at a time, so each loop has its operator and mask fixed (called per element through a function pointer it
        // was 65% of a build: docs/tier-cycle/, "What a build spends")
        let zip = |o: usize, out: &mut [u8], a: &[u8], b: &[u8]| {
            for r in runs.windows(2) {
                let s = r[0].0..r[1].0;
                zip_op(o, &mut out[s.clone()], &a[s.clone()], &b[s], r[0].1);
            }
        };
        // a candidate's values, copied out only for a new class
        let mut buf = vec![0u8; len];
        let mut map: hashbrown::HashMap<(u64, u64), Term> = Default::default();
        let mut st = BuildStats { merges: 0, sample: vec![], displaced: 0, lts: 0, millis: 0 };
        // representatives a later member displaced, to the member: the sample's pairs are fixed up from it at the end
        let mut moved: hashbrown::HashMap<Term, Term> = Default::default();
        // per size, the bit-vector representatives and their values (no `lt`: the table keeps it out of the operands, PARKED "The class table's `lt` sort")
        let mut reps: Vec<Vec<(Term, Vec<u8>)>> = vec![vec![]; size + 1];
        for t in [Term::v(0), Term::v(1), Term::v(2), Term::ZERO, Term::ONES] {
            let (v, h) = (leaf(&t), class_hash(&leaf(&t), false));
            if !map.contains_key(&h) {
                map.insert(h, t);
                reps[1].push((t, v));
            }
        }
        for s in (3..=size).step_by(2) {
            let (done, rest) = reps.split_at_mut(s);
            let new = &mut rest[0];
            for sa in (1..s - 1).step_by(2) {
                let sb = s - 1 - sa;
                for (ra, va) in &done[sa] {
                    for (rb, vb) in &done[sb] {
                        for o in OPS {
                            if OP_INFO[o].shift && *rb != Term::ZERO {
                                continue;
                            }
                            zip(o, &mut buf, va, vb);
                            let h = class_hash(&buf, o == LT);
                            // made only when needed: most candidates are merges, and interned terms are never freed
                            let term = || Term::op(o, *ra, *rb);
                            match map.get_mut(&h) {
                                Some(rep) => {
                                    if Machine::parse(rep).is_none() && Machine::parse(&term()).is_some() {
                                        moved.insert(*rep, term());
                                        *rep = term();
                                        st.displaced += 1;
                                    }
                                    st.merges += 1;
                                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                                    let slot = if st.sample.len() < sample_n { Some(st.sample.len()) } else { Some((seed >> 64) as usize % st.merges).filter(|&x| x < sample_n) };
                                    if let Some(x) = slot {
                                        let c = (term(), *rep);
                                        if x == st.sample.len() {
                                            st.sample.push(c);
                                        } else {
                                            st.sample[x] = c;
                                        }
                                    }
                                }
                                None => {
                                    map.insert(h, term());
                                    if o == LT {
                                        st.lts += 1;
                                    } else {
                                        new.push((term(), buf.clone()));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        drop(reps);
        // a displaced representative stays inside the representatives built over it, at sizes its successor (larger) could
        // not reach: put the successor there, so each is a fixpoint below its root (spec §5; values unchanged, a term may
        // pass `size`; docs/tier-cycle/, "Displaced representatives stay inside stored ones"). A successor holds no
        // displaced term (it parses, so its subterms do), so one pass is enough.
        fn subst(t: Term, moved: &hashbrown::HashMap<Term, Term>) -> Term {
            if let Some(&n) = moved.get(&t) {
                return n;
            }
            match *t.node() {
                Node::Op(o, a, b) => {
                    let (a1, b1) = (subst(a, moved), subst(b, moved));
                    if (a1, b1) == (a, b) { t } else { Term::op(o, a1, b1) }
                }
                _ => t,
            }
        }
        for r in map.values_mut() {
            *r = subst(*r, &moved);
        }
        // a sampled pair's representative as the build ends: a displaced one is now a member
        for (u, r) in st.sample.iter_mut() {
            if let Some(&n) = moved.get(r) {
                (*u, *r) = if *u == n { (*r, n) } else { (*u, n) };
            }
            *r = subst(*r, &moved);
        }
        // a displacement can leave a pair as a term against itself, which is no claim
        st.sample.retain(|(u, r)| u != r);
        let memos = key.sets.iter().map(|(w, ins)| ValueMemo::new(*w, ins.len(), (0..3).map(|v| ins.iter().map(|x| x[v] as u8).collect()).collect())).collect();
        st.millis = t0.elapsed().as_millis();
        (Classes { map, memos: Mutex::new((memos, Default::default())) }, st)
    }

    /// The process's table, built from `KEY_FILE` on first use; a key learned for another table fails the process.
    pub fn get() -> &'static Classes {
        CLASSES.get_or_init(|| {
            let key = Key::parse(KEY_FILE).unwrap_or_else(|e| panic!("{e}"));
            let (c, st) = Classes::build(&key, SIZE, 0, 0);
            println!("CLASSES {} classes ({} lt) to size {SIZE} under {} key inputs, built in {} ms", c.len(), st.lts, key.len(), st.millis);
            // the build's values go back to the system (spec §1, plan R9: commit 191 MB to 72 MB with large OS pages off,
            // as sweep children run; none returned with them on, 257 MB; run 2026-10-23-class-commit)
            unsafe { libmimalloc_sys::mi_collect(true) };
            c
        })
    }

    /// Classes in the table.
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// The representative of `t`'s class, `t` itself included, when the table knows the class; `None` otherwise, and for
    /// a term over a variable other than x, y, z. Pure: no proof. One memo holds every term asked (spec §5).
    pub fn lookup(&self, t: &Term) -> Option<Term> {
        if t.max_var() >= 3 {
            return None;
        }
        let (values, reps) = &mut *self.memos.lock().unwrap_or_else(|e| e.into_inner());
        *reps.entry(*t).or_insert_with(|| {
            let mut vals = vec![];
            for m in values.iter_mut() {
                vals.extend_from_slice(m.values(t));
            }
            self.map.get(&class_hash(&vals, matches!(*t.node(), Node::Op(LT, ..)))).copied()
        })
    }

    /// The representative of `t`'s class when the table knows it and it is not `t` (`lookup`, the term itself left out).
    pub fn rep(&self, t: &Term) -> Option<Term> {
        self.lookup(t).filter(|r| r != t)
    }

    /// Every stored representative (the streams' seeds, spec §9).
    pub fn reps(&self) -> impl Iterator<Item = Term> + '_ {
        self.map.values().copied()
    }

    /// Terms in the process's lookup memo, or `None` before the table is built (it is not built here): the worker prints
    /// it after each task, so a gate reads the memo's peak (spec §9).
    pub fn memo_len() -> Option<usize> {
        CLASSES.get().map(|c| c.memos.lock().unwrap_or_else(|e| e.into_inner()).1.len())
    }

    /// `t` with every node, bottom-up, replaced by its class's representative where the table knows it (no proof: the law
    /// generator's twin filter).
    pub fn canonical(&self, t: &Term) -> Term {
        let t1 = match *t.node() {
            Node::Op(o, a, b) => Term::op(o, self.canonical(&a), self.canonical(&b)),
            _ => *t,
        };
        self.rep(&t1).unwrap_or(t1)
    }
}

/// How a replacement `u -> r` is proved (spec §3, R2, R3): its prover, the law's sides over `V(0..)` and its arguments.
pub(crate) struct Verdict {
    kind: LawKind,
    lhs: Term,
    rhs: Term,
    args: Vec<Term>,
}

/// Replacements' verdicts by (width, `tree_bits`, u, r). Pure: a verdict depends only on its key (`tree_encoding` reads the
/// bit budget before its own memo).
static VERDICTS: SharedMemo<(usize, usize, Term, Term), Option<Arc<Verdict>>> = SharedMemo::new();

/// The verdict on `u -> r` at width `n`: `Bitwise` when neither side has `add`, `sub` or `lt` and they agree at widths
/// 1..=5; else `Tree` when `tree_encoding` finds a carry encoding with each `shr1` node a fresh variable (decision 3);
/// else none (decision 6).
pub(crate) fn verdict(job: &Job, n: usize, u: &Term, r: &Term) -> Option<Verdict> {
    let kv = 1 + u.max_var().max(r.max_var());
    let vars = (0..kv).map(Term::v);
    if u.add_free() && r.add_free() {
        return bitwise_holds(u, r, kv).then(|| Verdict { kind: LawKind::Bitwise, lhs: *u, rhs: *r, args: vars.collect() });
    }
    fn atomize(t: Term, kv: usize, atoms: &mut Vec<Term>) -> Term {
        match *t.node() {
            Node::Op(SHR1, ..) => {
                let i = atoms.iter().position(|a| *a == t).unwrap_or_else(|| {
                    atoms.push(t);
                    atoms.len() - 1
                });
                Term::v(kv + i)
            }
            Node::Op(o, a, b) => Term::op(o, atomize(a, kv, atoms), atomize(b, kv, atoms)),
            _ => t,
        }
    }
    let mut atoms = vec![];
    let (lhs, rhs) = (atomize(*u, kv, &mut atoms), atomize(*r, kv, &mut atoms));
    let args: Vec<Term> = vars.chain(atoms).collect();
    tree_encoding(job, n, args.len(), &lhs, &rhs)?;
    Some(Verdict { kind: LawKind::Tree, lhs, rhs, args })
}

impl Classes {
    /// `rep(t)` and its verdict when that replacement has a proof at width `n` and its representative is over the context's
    /// `k` variables; the verdict is shared, not copied, out of the memo.
    fn replacement(&self, job: &Job, n: usize, k: usize, t: &Term) -> Option<(Term, Arc<Verdict>)> {
        let r = self.rep(t)?;
        if r.max_var() >= k {
            return None;
        }
        let key = (n, tree_bits(job), *t, r);
        let v = match VERDICTS.get(&key) {
            Some(v) => v,
            None => {
                let v = verdict(job, n, t, &r).map(Arc::new);
                if VERDICTS.insert(key, v.clone()) && v.is_none() {
                    println!("CLASS_UNUSABLE {} = {}", t.show(), r.show());
                }
                v
            }
        }?;
        Some((r, v))
    }

    /// `rep(t)` when that replacement has a proof at width `n` and its representative is over the context's `k` variables,
    /// with its plan (`Plan::Law`, or the shared `Plan::Counting` while counting); counted in `job.table_steps`.
    pub fn step(&self, job: &mut Job, n: usize, k: usize, t: &Term) -> Option<(Term, PlanRc)> {
        let (r, v) = self.replacement(job, n, k, t)?;
        job.table_steps.insert((*t, r));
        Some((r, Plan::law(job, v.kind, v.lhs, v.rhs, v.args.clone())))
    }

    /// `t` with the table's replacement taken at every node, bottom-up: what `step` would reach, with no plan built and no
    /// step counted. An operator node's result is kept in `memo` and read back when asked again (`stream_laws` asks for a
    /// group's head once per conjecture; docs/tier-cycle/, "F1 landed"); a leaf is replaced, not looked up.
    pub fn normalize(&self, job: &Job, n: usize, k: usize, t: &Term, memo: &mut NormalForms) -> Term {
        let Node::Op(o, a, b) = *t.node() else { return self.replacement(job, n, k, t).map_or(*t, |(r, _)| r) };
        if let Some(r) = memo.get(t) {
            return *r;
        }
        let (a1, b1) = (self.normalize(job, n, k, &a, memo), self.normalize(job, n, k, &b, memo));
        let t1 = if (a1, b1) == (a, b) { *t } else { Term::op(o, a1, b1) };
        let out = self.replacement(job, n, k, &t1).map_or(t1, |(r, _)| r);
        memo.insert(*t, out);
        out
    }
}

/// `Classes::normalize`'s results by operator term, for one width and context.
pub type NormalForms = hashbrown::HashMap<Term, Term>;

/// The key refinement's refuter (R8 of the plan): 4096 pseudo-random width-8 inputs, every width-4 input, every width-3
/// input, then the screen's width-8 inputs.
#[cfg(test)]
struct Refuter {
    r8: ValueMemo<u8>,
    e4: ValueMemo<u8>,
    e3: ValueMemo<u8>,
}

#[cfg(test)]
impl Refuter {
    const TESTS: usize = 4096;
    fn new() -> Refuter {
        let mut seed = 0x6a09_e667_f3bc_c908u128;
        let tvars: std::sync::Arc<[Box<[u8]>]> = (0..3)
            .map(|_| {
                (0..Self::TESTS)
                    .map(|_| {
                        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        (seed >> 40) as u8
                    })
                    .collect()
            })
            .collect();
        Refuter { r8: ValueMemo::new(8, Self::TESTS, tvars), e4: ValueMemo::exhaustive(4, 3), e3: ValueMemo::exhaustive(3, 3) }
    }

    /// An input on which `a` and `b` differ: (width, tuple).
    fn refute(&mut self, a: &Term, b: &Term) -> Option<(usize, [u128; 3])> {
        let tuple = |v: Vec<u128>| [v[0], v[1], v[2]];
        if let Some(i) = self.r8.first_difference(a, b, Self::TESTS) {
            return Some((8, tuple(self.r8.input(i))));
        }
        if let Some(i) = self.e4.first_difference(a, b, 1 << 12) {
            return Some((4, tuple(self.e4.input(i))));
        }
        if let Some(i) = self.e3.first_difference(a, b, 1 << 9) {
            return Some((3, tuple(self.e3.input(i))));
        }
        a.counterexample(b, 8, 3).map(|x| (8, tuple(x)))
    }
}

/// Regenerates `class_key.txt` (spec §2; run `2026-10-22-key-refine`): from the 8 tuples of 0s and 1s, each round builds
/// the table, refutes a sample of 20000 of its merges, and adds one refuting input per refuted merge that the inputs added
/// this round do not already separate. The file is written only on a round whose sample has no refuted merge; rebuild to
/// use it.
#[test]
#[ignore]
fn regenerate_key() {
    let mut key = Key::start();
    for round in 0..30u128 {
        let (c, st) = Classes::build(&key, SIZE, 20000, 0x51ed_270b_27a3_c1f5 + round);
        // the memos grow with every term refuted, so each thousand pairs starts fresh ones
        let mut refuter = Refuter::new();
        let (mut refuted, mut added) = (0usize, Vec::<(usize, [u128; 3])>::new());
        for (i, (u, r)) in st.sample.iter().enumerate() {
            if i % 1000 == 999 {
                refuter = Refuter::new();
            }
            if let Some(cex) = refuter.refute(u, r) {
                refuted += 1;
                if !added.iter().any(|(w, x)| u.interp(*w, x) != r.interp(*w, x)) {
                    added.push(cex);
                }
            }
        }
        println!(
            "ROUND {round}: key {} inputs, {} classes ({} lt), {} merges, {} displaced, refuted {refuted} of {}, added {}, build {} ms",
            key.len(),
            c.len(),
            st.lts,
            st.merges,
            st.displaced,
            st.sample.len(),
            added.len(),
            st.millis
        );
        if refuted == 0 {
            let path = data_path("class_key.txt");
            std::fs::write(&path, key.text()).unwrap();
            println!("WROTE {} ({} inputs: {})", path.display(), key.len(), key.sets.iter().map(|(w, i)| format!("{} at width {w}", i.len())).collect::<Vec<_>>().join(", "));
            return;
        }
        for (w, x) in added {
            key.push(w, x);
        }
    }
    panic!("the key did not converge in 30 rounds; class_key.txt is unchanged");
}

/// The held-out set's size bands (a law's band: its larger side's size), its laws per band, and its salt, which no
/// sweep salt or draw shift reaches (spec decision 10, plan R6). Bands 15 and 17 lie past the loops' sizes (class-table
/// phase 3 plan, D1); the gate reads the files, and `held_files_are_the_bands` keeps them equal to this list.
pub const HELD_BANDS: [usize; 4] = [11, 13, 15, 17];
#[cfg(test)]
pub const HELD_PER_BAND: usize = 1000;
#[cfg(test)]
pub const HELD_SALT: usize = 7_777_777;
const REGENERATE_HELD: &str = "<exe> classes::regenerate_held --exact --ignored --nocapture, then rebuild";

/// The committed held-out files (`data/<name>`), baked in like the key so a copied exe reads nothing from its build
/// tree: the bands' files (`held_laws`) and the `lt` set's (`held_lt::held_lt_laws`). `held_files_are_the_bands` keeps
/// this list equal to the files present and to `HELD_BANDS`.
const HELD_FILES: [(&str, &str); 5] = [
    ("held_11.txt", include_str!("../data/held_11.txt")),
    ("held_13.txt", include_str!("../data/held_13.txt")),
    ("held_15.txt", include_str!("../data/held_15.txt")),
    ("held_17.txt", include_str!("../data/held_17.txt")),
    ("held_lt.txt", include_str!("../data/held_lt.txt")),
];

/// The baked text of the held-out file `name` (one of `HELD_FILES`).
pub fn held_file(name: &str) -> &'static str {
    HELD_FILES.iter().find(|f| f.0 == name).unwrap_or_else(|| panic!("no baked held-out file {name}")).1
}

/// `data/<name>`, written by the regenerators.
#[cfg(test)]
pub fn data_path(name: &str) -> std::path::PathBuf {
    crate::crate_dir().join("data").join(name)
}

/// The growths of the table's representatives (size `SIZE`, two nodes per growth) a band's laws come from: the fewest
/// that reach it, and at least the loops' `STREAM_LEVELS` (phase 3 plan, R1).
pub fn held_levels(band: usize) -> usize {
    crate::streams::STREAM_LEVELS.max(band.saturating_sub(SIZE).div_ceil(2))
}

/// FNV-1a 64 of a text's trimmed lines joined by `\n`: the same for any line endings.
fn text_hash(text: &str) -> u64 {
    use std::fmt::Write;
    crate::search::Fnv::of(|h| {
        text.lines().map(str::trim).enumerate().try_for_each(|(i, l)| if i == 0 { h.write_str(l) } else { write!(h, "\n{l}") })
    })
}

fn held_header(what: &str, band: usize) -> String {
    format!("held {what} of size {band}, class key fnv {:016x}, table size {SIZE}", text_hash(KEY_FILE))
}

/// A held-out file's text: its header, then `lhs = rhs` lines.
#[cfg(test)]
pub fn held_text(what: &str, band: usize, laws: &[(Term, Term)]) -> String {
    let mut s = held_header(what, band) + "\n";
    for (a, b) in laws {
        s += &format!("{} = {}\n", a.show(), b.show());
    }
    s
}

/// A held-out file's laws (`what` names them in the header); an error when its header is not this build's (another
/// key, size or band). The error states only the mismatch: each reader adds its own regenerate command.
pub fn parse_held(what: &str, band: usize, text: &str) -> Result<Vec<(Term, Term)>, String> {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    let head = lines.next().unwrap_or("");
    if head != held_header(what, band) {
        return Err(format!("held-out header {head:?} is not {:?}", held_header(what, band)));
    }
    Ok(lines.filter_map(|l| l.split_once(" = ")).map(|(a, b)| (parse_term(a), parse_term(b))).collect())
}

/// The committed held-out laws of `band`; a file for another key fails the process.
pub fn held_laws(band: usize) -> Vec<(Term, Term)> {
    parse_held("laws", band, held_file(&format!("held_{band}.txt"))).unwrap_or_else(|e| panic!("{e} ({REGENERATE_HELD})"))
}

/// Regenerates the `held_<band>.txt` files (spec decision 10): each band from the stream sequence at `HELD_SALT` grown
/// `held_levels(band)` times, laws salt 1's loops serve dropped (phases 1-3, their first 300 laws: the gate's first
/// salt; counted), each band's first `HELD_PER_BAND` laws in sequence order (round-robin over the streams). Run when
/// the key or the table's size changes.
#[test]
#[ignore]
fn regenerate_held() {
    let s1 = crate::streams::stream_sequence(1, crate::streams::STREAM_LEVELS);
    let served: hashbrown::HashSet<(Term, Term)> = (1..=3).flat_map(|p| crate::streams::residue(&s1, p, 0, 300)).collect();
    let seqs = crate::streams::stream_sequences(HELD_SALT, &HELD_BANDS.map(held_levels));
    for (band, seq) in HELD_BANDS.into_iter().zip(seqs) {
        let all: Vec<(Term, Term)> = seq.iter().filter(|(a, b)| a.size().max(b.size()) == band).cloned().collect();
        let overlap = all.iter().filter(|l| served.contains(*l)).count();
        let laws: Vec<(Term, Term)> = all.iter().filter(|l| !served.contains(*l)).take(HELD_PER_BAND).cloned().collect();
        assert_eq!(laws.len(), HELD_PER_BAND, "band {band}: {} laws in the band", all.len());
        std::fs::write(data_path(&format!("held_{band}.txt")), held_text("laws", band, &laws)).unwrap();
        println!("HELD {band}: {} of {} laws in the band from {} growths; {overlap} served by salt 1's loops, dropped", laws.len(), all.len(), held_levels(band));
    }
}

/// A held-out file's text reads back as its laws, and its header names this build's key and size.
#[test]
fn held_text_round_trips() {
    let laws = vec![(parse_term("add(x, y)"), parse_term("add(y, x)"))];
    let back = parse_held("laws", 11, &held_text("laws", 11, &laws)).unwrap();
    assert_eq!(back.len(), 1);
    assert!(back[0] == laws[0]);
}

/// Review Focus 2: a header for another key, size, band or label fails, naming the mismatch.
#[test]
fn a_held_header_for_another_key_fails() {
    let e = parse_held("laws", 11, "held laws of size 11, class key fnv 0000000000000000, table size 9\n").err().expect("another key's header read");
    assert!(e.contains("is not"), "{e}");
    assert!(parse_held("laws", 13, &held_text("laws", 11, &[])).is_err());
    assert!(parse_held("laws", 11, &held_text("lt laws", 11, &[])).is_err());
}

/// Review Focus 2: the key's hash ignores line endings, so a CRLF checkout of the same key reads the same files.
#[test]
fn held_header_ignores_line_endings() {
    assert_eq!(text_hash(KEY_FILE), text_hash(&KEY_FILE.replace("\r\n", "\n").replace('\n', "\r\n")));
}

/// The committed held-out files match this build's key and size, and hold 1000 laws of their band each.
#[test]
fn held_files_match_the_key() {
    for band in HELD_BANDS {
        let laws = held_laws(band);
        assert_eq!(laws.len(), HELD_PER_BAND, "band {band}");
        assert!(laws.iter().all(|(a, b)| a.size().max(b.size()) == band), "band {band}");
    }
}

/// Each band comes from the fewest growths of the table's representatives (two nodes each) that reach it, and never
/// fewer than the loops' own (`STREAM_LEVELS`), so bands 11 and 13 are the loops' sequence (phase 3 plan, R1).
#[test]
fn held_bands_take_the_fewest_growths() {
    assert_eq!(HELD_BANDS.map(held_levels), [2, 2, 3, 4]);
}

/// The held-out files present are `HELD_BANDS`' exactly, plus `lt`'s (the gate reads whatever `held_*.txt` exist), and
/// they are the ones baked in (`HELD_FILES`).
#[test]
fn held_files_are_the_bands() {
    let dir = data_path("");
    let mut found: Vec<String> =
        std::fs::read_dir(&dir).unwrap().filter_map(|e| Some(e.ok()?.file_name().to_str()?.to_string())).filter(|n| n.starts_with("held_") && n.ends_with(".txt")).collect();
    found.sort();
    let mut want: Vec<String> = HELD_BANDS.iter().map(|b| format!("held_{b}.txt")).chain(["held_lt.txt".to_string()]).collect();
    want.sort();
    assert_eq!(found, want, "held_*.txt in {}: regenerate ({REGENERATE_HELD})", dir.display());
    let mut baked: Vec<String> = HELD_FILES.iter().map(|f| f.0.to_string()).collect();
    baked.sort();
    assert_eq!(baked, want, "HELD_FILES bakes other files than data/ holds");
}

/// A step's replacement has a plan that compiles to a kernel-checked proof at width 4: an `add` law (`Tree`), a bitwise
/// law (`Bitwise`), one over a `shr1` atom, and `shr1` with a nonzero ignored operand.
#[test]
fn steps_compile_to_checked_proofs() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let c = Classes::get();
        for (s, want) in [("sub(add(x, y), y)", "x"), ("and(x, or(x, y))", "x"), ("add(shr1(x, 0), 0)", "shr1(x, 0)"), ("shr1(x, y)", "shr1(x, 0)")] {
            let t = parse_term(s);
            let (r, plan) = c.step(job, 4, 3, &t).unwrap_or_else(|| panic!("{s}: no step"));
            assert_eq!(r.show(), want);
            let (p, st) = law_proof(job, 4, 3, &t, &r, &plan);
            job.lemmas.ck(s, &p, &st);
        }
        assert_eq!(job.table_steps.len(), 4);
    });
}

/// Counting takes the same steps (the verdict is decided the same way, R3) and builds no plan; `normalize` reaches the
/// term `step` does at every node and counts and builds nothing (spec "Testing": counting and compiling agree).
#[test]
fn counting_and_compiling_agree() {
    let (a, b) = (parse_term("add(sub(add(x, y), y), and(z, or(z, x)))"), parse_term("add(and(x, or(x, y)), z)"));
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let c = Classes::get();
        let rules = job.rules().counting(true);
        for s in ["sub(add(x, y), y)", "and(x, or(x, y))", "shr1(x, y)"] {
            let t = parse_term(s);
            let counted = job.with_rules(rules.clone(), |job| c.step(job, 4, 3, &t));
            let (r, plan) = counted.unwrap_or_else(|| panic!("{s}: no counted step"));
            assert!(matches!(*plan, Plan::Counting), "{s}");
            assert_eq!(c.step(job, 4, 3, &t).map(|(r, _)| r.show()), Some(r.show()), "{s}");
        }
        let memo = &mut NormalForms::default();
        let before = job.table_steps.len();
        let (na, nb) = (c.normalize(job, 4, 3, &a, memo), c.normalize(job, 4, 3, &b, memo));
        assert_eq!(na.show(), nb.show(), "the law meets");
        assert_eq!(job.table_steps.len(), before, "normalize counts no step");
    });
}

/// One memo across calls: each term gets the normal form a fresh memo gives, a term asked again is read from the memo (a
/// planted entry comes back), and the memo holds every operator subterm asked and no leaf.
#[test]
fn normal_forms_are_memoized_per_operator_node() {
    let ts = ["add(sub(add(x, y), y), and(z, or(z, x)))", "add(and(x, or(x, y)), z)", "sub(add(x, y), y)"].map(parse_term);
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let c = Classes::get();
        let mut memo = NormalForms::default();
        for t in &ts {
            let m = c.normalize(job, 4, 3, t, &mut memo);
            assert_eq!(m.show(), c.normalize(job, 4, 3, t, &mut NormalForms::default()).show(), "{}", t.show());
            memo.insert(*t, Term::ONES);
            assert!(c.normalize(job, 4, 3, t, &mut memo) == Term::ONES, "{}: not read from the memo", t.show());
            memo.insert(*t, m);
        }
        let mut subs = vec![];
        ts.iter().for_each(|t| t.subterms(&mut subs));
        let shows = |ts: &mut dyn Iterator<Item = Term>| ts.map(|t| t.show()).collect::<std::collections::BTreeSet<_>>();
        assert_eq!(shows(&mut memo.keys().copied()), shows(&mut subs.into_iter().filter(|s| matches!(*s.node(), Node::Op(..)))));
    });
}

/// A representative over a variable the context lacks is not used (R2): `add(y, 0)` steps to `y` with two variables, not
/// with one.
#[test]
fn a_representative_outside_the_context_is_not_used() {
    let job = &mut Job::new(Setup::process());
    let c = Classes::get();
    let t = parse_term("add(y, 0)");
    assert_eq!(c.step(job, 4, 2, &t).map(|(r, _)| r.show()).as_deref(), Some("y"));
    assert!(c.step(job, 4, 1, &t).is_none());
}

/// Every replacement the table makes on both sides of the held-out laws (`held_laws` of `HELD_BANDS`; open by construction,
/// so the laws themselves do not meet) with a verdict at width 4 compiles from `step`'s plan to a kernel-checked proof.
/// Past the table's domain some have none (the rewriter then falls back to the rules); prints the replacements, their
/// verdicts by prover, the proofs checked with their time, and how many with no verdict the key's refuter refutes (false
/// matches of `lookup` beyond its domain, PARKED.md). Fails if any is refuted, or if one with no verdict has no shift on
/// either side (the shifts are what leave the table's domain).
#[test]
#[ignore]
fn held_out_replacements_prove() {
    let c = Classes::get();
    // the replacements canonicalizing makes (the table's own choice, before any verdict)
    fn walk(c: &Classes, t: &Term, out: &mut hashbrown::HashSet<(Term, Term)>) -> Term {
        let t1 = match *t.node() {
            Node::Op(o, a, b) => Term::op(o, walk(c, &a, out), walk(c, &b, out)),
            _ => *t,
        };
        match c.rep(&t1) {
            Some(r) => {
                out.insert((t1, r));
                r
            }
            None => t1,
        }
    }
    let mut pairs = hashbrown::HashSet::new();
    for band in HELD_BANDS {
        let laws = held_laws(band);
        for (a, b) in &laws {
            walk(c, a, &mut pairs);
            walk(c, b, &mut pairs);
        }
        println!("LAWS band {band}: {}", laws.len());
    }
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let t0 = std::time::Instant::now();
        let mut pairs: Vec<_> = pairs.into_iter().collect();
        pairs.sort();
        let (mut by_prover, mut unusable, mut refuter) = (std::collections::BTreeMap::<&str, usize>::new(), vec![], Refuter::new());
        for (u, r) in &pairs {
            let Some((r1, plan)) = c.step(job, 4, 3, u) else {
                unusable.push((u, r, refuter.refute(u, r).is_some()));
                continue;
            };
            assert!(r1 == *r, "step's representative is rep's");
            let v = VERDICTS.get(&(4, tree_bits(job), *u, *r)).flatten().unwrap();
            *by_prover.entry(match v.kind { LawKind::Bitwise => "bitwise", LawKind::Tree => "tree", _ => "other" }).or_default() += 1;
            let (p, s) = law_proof(job, 4, 3, u, r, &plan);
            job.lemmas.ck(&format!("{} = {}", u.show(), r.show()), &p, &s);
        }
        let checked = pairs.len() - unusable.len();
        assert!(checked > 0, "no replacement with a verdict");
        let refuted = unusable.iter().filter(|(_, _, f)| *f).count();
        println!(
            "REPLACEMENTS {} made, verdicts by prover {by_prover:?}, {checked} proofs checked in {} ms; {} with no verdict, {refuted} of them refuted (false matches)",
            pairs.len(),
            t0.elapsed().as_millis(),
            unusable.len()
        );
        assert_eq!(refuted, 0, "a replacement the table makes is false");
        for (u, r, _) in &unusable {
            assert!(u.has_shift() || r.has_shift(), "{} -> {} has no verdict and no shift", u.show(), r.show());
        }
    });
}

/// The table closes a law the join left at 20000 visits (run `2026-10-22-join-residue`) with no
/// machine proof, and the proof checks; with `ABLATE=classes` the law takes the old path (a machine proof, or none).
#[test]
fn rewrite_plan_closes_a_residue_law_by_the_table() {
    let (a, b) = (parse_term("add(and(z, xor(x, -1)), y)"), parse_term("add(xor(x, and(xor(x, -1), z)), sub(y, x))"));
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let plan = rewrite_plan(job, 4, 3, &a, &b).expect("closed by the table");
        assert_eq!(job.rw.fallbacks, 0);
        assert!(!job.table_steps.is_empty());
        let (p, s) = law_proof(job, 4, 3, &a, &b, &plan);
        job.lemmas.ck("residue law", &p, &s);
    });
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    let r = rewrite_plan(job, 4, 3, &a, &b);
    assert!(job.table_steps.is_empty(), "the ablated path takes no table step");
    assert!(r.is_none() || job.rw.fallbacks > 0, "without the table the law needs the machine or stays open");
}

/// A pair whose normal forms differ keeps none of the table steps taken on it (`Job::steps_if_closed`, as the
/// kernel-check task counts): `sub(add(x, y), y)` steps to `x`, which does not meet `y`.
#[test]
fn steps_of_a_pair_left_open_are_not_counted() {
    let (a, b) = (parse_term("sub(add(x, y), y)"), parse_term("y"));
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        assert!(Classes::get().step(job, 4, 3, &a).is_some());
        job.table_steps.clear();
        assert!(job.steps_if_closed(|job| rewrite_plan(job, 4, 3, &a, &b)).is_none());
        assert!(job.table_steps.is_empty(), "{} steps counted", job.table_steps.len());
    });
}

/// `lookup` answers a known class with its representative, the term itself included; `rep` only when it differs; a
/// term over a fourth variable is unknown.
#[test]
fn lookup_includes_the_term_itself() {
    let (c, _) = Classes::build(&Key::parse(KEY_FILE).unwrap(), 5, 0, 0);
    let show = |t: Option<Term>| t.map(|t| t.show());
    let x = parse_term("x");
    assert_eq!(show(c.lookup(&x)), Some("x".to_string()));
    assert_eq!(show(c.rep(&x)), None);
    assert_eq!(show(c.lookup(&parse_term("sub(y, y)"))), Some("0".to_string()));
    assert_eq!(show(c.lookup(&parse_term("add(x, u)"))), None);
}

/// Phase 2 (spec §5): a node the table knows is final in `rewrite`. `sub(add(x, y), y)` rewrites to `x` with no rule
/// tried (the rule trace stays empty) and a table step counted; with `ABLATE=classes` rules are tried and
/// no table step is taken.
#[test]
fn rewrite_takes_the_table_before_any_rule() {
    let t = parse_term("sub(add(x, y), y)");
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        job.rw.trace = Some(vec![]);
        let (r, _) = rewrite(job, &t, 4, 3);
        assert_eq!(r.show(), "x");
        assert_eq!(job.rw.trace.as_ref().unwrap().len(), 0, "a rule was tried");
        assert!(!job.table_steps.is_empty());
    });
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    tatic_kernel::scoped(|| {
        job.rw.trace = Some(vec![]);
        rewrite(job, &t, 4, 3);
        assert!(!job.rw.trace.as_ref().unwrap().is_empty(), "no rule was tried");
        assert!(job.table_steps.is_empty());
    });
}

/// A node over a fourth variable is unknown to the table: `sub(add(x, u), u)` goes to the rules (the trace records
/// them) and no table step is taken at a node with `u`.
#[test]
fn rewrite_leaves_a_fourth_variable_to_the_rules() {
    let t = parse_term("sub(add(x, u), u)");
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        job.rw.trace = Some(vec![]);
        let (r, _) = rewrite(job, &t, 4, 4);
        assert_eq!(r.show(), "x");
        assert!(!job.rw.trace.as_ref().unwrap().is_empty());
        assert!(job.table_steps.iter().all(|(u, _)| !u.has_var(3)));
    });
}

/// Review Focus 1: a node past the table's size whose values match a stored class is replaced only through `step`'s
/// verdict. `add(add(add(x, y), z), add(add(x, z), y))` (size 11, children normal) has the class of a term within size
/// 9; it is replaced, and the replacement is a counted (proved) step from a node larger than `SIZE`.
#[test]
fn rewrite_replaces_a_node_past_the_table_only_with_a_proof() {
    let t = parse_term("add(add(add(x, y), z), add(add(x, z), y))");
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (r, plan) = rewrite(job, &t, 4, 3);
        assert!(r.size() <= SIZE, "{}", r.show());
        assert!(job.table_steps.iter().any(|(u, _)| u.size() > SIZE), "no counted step from a node past the table's size");
        let (p, s) = law_proof(job, 4, 3, &t, &r, &plan);
        job.lemmas.ck("past the table's size", &p, &s);
    });
}
