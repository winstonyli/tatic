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
    /// `fingerprint`, kept once asked for through `held_print`.
    print: OnceLock<u64>,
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
            t.map_children(|c| subst(c, moved))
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
        (Classes { map, memos: Mutex::new((memos, Default::default())), print: OnceLock::new() }, st)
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

    /// A fingerprint of the representatives' spellings: the sum of the FNV of each one's text (no class key in it, so a
    /// change to how values are hashed leaves it). A held-out file's header carries it (`held_header`).
    pub fn fingerprint(&self) -> u64 {
        self.map.values().fold(0u64, |acc, r| acc.wrapping_add(crate::search::Fnv::of(|w| r.show_into(w))))
    }

    /// `fingerprint`, computed once: for the process's table, which does not change.
    fn held_print(&self) -> u64 {
        *self.print.get_or_init(|| self.fingerprint())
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
        let t1 = t.map_children(|c| self.canonical(&c));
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
            _ => t.map_children(|c| atomize(c, kv, atoms)),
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
    /// step counted. An operator node's result is kept in `memo` and read back when asked again (the stream filter asks for a
    /// group's head once per conjecture; docs/tier-cycle/, "F1 landed"); a leaf is replaced, not looked up.
    pub fn normalize(&self, job: &Job, n: usize, k: usize, t: &Term, memo: &mut NormalForms) -> Term {
        if !matches!(*t.node(), Node::Op(..)) {
            return self.replacement(job, n, k, t).map_or(*t, |(r, _)| r);
        }
        if let Some(r) = memo.get(t) {
            return *r;
        }
        let t1 = t.map_children(|c| self.normalize(job, n, k, &c, memo));
        let out = self.replacement(job, n, k, &t1).map_or(t1, |(r, _)| r);
        memo.insert(*t, out);
        out
    }
}

/// `Classes::normalize`'s results by operator term, for one width and context.
pub type NormalForms = hashbrown::HashMap<Term, Term>;

/// The held-out set's size bands (a law's band: its larger side's size), its laws per band, and its salt, which no
/// sweep salt or draw shift reaches (spec decision 10, plan R6). Bands 15 and 17 lie past the loops' sizes (class-table
/// phase 3 plan, D1); the gate reads the files, and `held_files_are_the_bands` keeps them equal to this list.
pub const HELD_BANDS: [usize; 4] = [11, 13, 15, 17];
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

/// A held-out file's first line: what it holds, the key, the table's size and the process table's `fingerprint`, since
/// the laws are drawn from the representatives' spellings, which the key and size do not fix.
fn held_header(what: &str, band: usize) -> String {
    let print = Classes::get().held_print();
    format!("held {what} of size {band}, class key fnv {:016x}, table size {SIZE}, representatives fnv {print:016x}", text_hash(KEY_FILE))
}

/// A held-out file's laws (`what` names them in the header); an error when its header is not this build's (another
/// key, size, band or spelling of the representatives). The error states only the mismatch: each reader adds its own regenerate command.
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

#[cfg(test)]
pub const HELD_SALT: usize = 7_777_777;

/// `data/<name>`, written by the regenerators.
#[cfg(test)]
pub fn data_path(name: &str) -> std::path::PathBuf {
    crate::crate_dir().join("data").join(name)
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

#[cfg(test)]
#[test]
#[ignore]
fn regenerate_key() {
    tests::regenerate_key()
}

#[cfg(test)]
#[test]
#[ignore]
fn regenerate_held() {
    tests::regenerate_held()
}

#[cfg(test)]
#[test]
#[ignore]
fn held_out_replacements_prove() {
    tests::held_out_replacements_prove()
}

#[cfg(test)]
mod tests;
