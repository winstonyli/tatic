use super::rewrite::Node;
use super::*;

/// The gate operations shared by the proof-term builder (`GoodOps`, over `Gb`) and plain evaluation (`Bools`).
pub trait Gates {
    type S: Clone;
    fn and(&self, x: &Self::S, y: &Self::S) -> Self::S;
    fn or(&self, x: &Self::S, y: &Self::S) -> Self::S;
    fn xor(&self, x: &Self::S, y: &Self::S) -> Self::S;
    fn konst(&self, b: bool) -> Self::S;
    fn sum3(&self, a: &Self::S, b: &Self::S, c: &Self::S) -> Self::S {
        let ab = self.xor(a, b);
        self.xor(&ab, c)
    }
    fn maj(&self, a: &Self::S, b: &Self::S, c: &Self::S) -> Self::S {
        let (ab, x) = (self.and(a, b), self.xor(a, b));
        let cx = self.and(c, &x);
        self.or(&ab, &cx)
    }
}

/// Plain Booleans: decides what `GoodOps` builds (`raw_table`), with no kernel terms.
pub struct Bools;

impl Gates for Bools {
    type S = bool;
    fn and(&self, x: &bool, y: &bool) -> bool {
        *x && *y
    }
    fn or(&self, x: &bool, y: &bool) -> bool {
        *x || *y
    }
    fn xor(&self, x: &bool, y: &bool) -> bool {
        x != y
    }
    fn konst(&self, b: bool) -> bool {
        b
    }
}

impl Gates for GoodOps {
    type S = Gb;
    fn and(&self, x: &Gb, y: &Gb) -> Gb {
        GoodOps::and(self, x, y)
    }
    fn or(&self, x: &Gb, y: &Gb) -> Gb {
        GoodOps::or(self, x, y)
    }
    fn xor(&self, x: &Gb, y: &Gb) -> Gb {
        GoodOps::xor(self, x, y)
    }
    fn konst(&self, b: bool) -> Gb {
        Gb { e: bit(b), g: good_bit(b) }
    }
}

/// FNV-1a 64 of the text written into it (`write!`, `Term::show_into`), so a text is hashed without being built:
/// `shuffled`'s order, the pin test's digest, the held files' key hash.
pub struct Fnv(u64);
impl Fnv {
    /// The hash of the text `write` writes.
    pub fn of(write: impl FnOnce(&mut Fnv) -> std::fmt::Result) -> u64 {
        let mut h = Fnv(0xcbf2_9ce4_8422_2325);
        write(&mut h).expect("an Fnv takes any text");
        h.0
    }
}
impl std::fmt::Write for Fnv {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0 = s.bytes().fold(self.0, |h, c| (h ^ c as u64).wrapping_mul(0x100_0000_01b3));
        Ok(())
    }
}

/// `laws` in the order of the `Fnv` of the salt and each law's text (deterministic across runs), then of the text itself
/// (`Ord` of the sides): a total order, so the result owes nothing to the order given (the conjectures arrive in a
/// map's). Salt 0 has no hash, so the text order.
pub fn shuffled(laws: Vec<(Term, Term)>, salt: usize) -> Vec<(Term, Term)> {
    use std::fmt::Write;
    let key = |a: &Term, b: &Term| {
        if salt == 0 {
            return 0;
        }
        Fnv::of(|h| {
            write!(h, "{salt}|")?;
            a.show_into(h)?;
            h.write_str(" = ")?;
            b.show_into(h)
        })
    };
    let mut keyed: Vec<(u64, (Term, Term))> = laws.into_iter().map(|(a, b)| (key(&a, &b), (a, b))).collect();
    keyed.sort_unstable_by(|(k, (a, b)), (m, (c, d))| k.cmp(m).then_with(|| a.cmp(c)).then_with(|| b.cmp(d)));
    keyed.into_iter().map(|(_, law)| law).collect()
}

/// The law-sequence variable `k` from `env` as a number, as `Setup::or` reads one (`job::parsed`).
pub fn num(env: &dyn Fn(&str) -> Option<String>, k: &str, d: usize) -> usize {
    crate::job::parsed(k, env(k).as_deref(), d)
}

/// Laws as the `lhs = rhs` lines `read_laws` reads.
pub fn laws_text(laws: &[(String, Term, Term)]) -> String {
    laws.iter().map(|(_, a, b)| format!("{} = {}\n", a.show(), b.show())).collect()
}

/// `RULEMINER_GUARD`: from `clean` machine-free laws, score about `k`: every `step`-th, each standing for `clean / sampled` laws (weight in
/// units of 1000 per straggler), so the sample's net gain estimates the whole window's.
pub fn guard_plan(clean: usize, k: usize) -> (usize, i64) {
    let step = clean.div_ceil(k.max(1)).max(1);
    (step, 1000 * clean as i64 / clean.div_ceil(step).max(1) as i64)
}

/// A law's twin key (the law generator's twin filter, docs/superpowers/specs/2026-10-17-law-generator-design.md §1; on
/// the class table since docs/superpowers/specs/2026-10-22-class-table-normal-form-design.md §6): the least `(a, b)`
/// (`Term`'s order, that of the `a = b` text) over the six renamings of x, y, z and both side orders, of the law renamed and then each side's children made
/// canonical (renaming first, since a representative is not preserved by renaming), and then the children of every
/// commutative node (add, and, or, xor) sorted bottom-up, at every node of each side. The sort is there because the class
/// table's representatives hold no `lt` under an operator and the table stops at its size, so canonical alone misses a
/// commuted node under an `lt` or in a larger term: the held_lt.txt of that day had 1000 distinct keys of 1000 laws before and 729
/// after (it was redrawn under this key since), and held_13, 15 and 17 gain 11, 14 and 15 trivial laws (held_11 none), found by the counted spike
/// `docs/superpowers/spikes/2026-12-06-law-key-b1-count.patch`. A side's root is kept (canonicalizing it too would make
/// every law trivial whose sides are of one class, which every true law within the table's size is), and the
/// root's own children are sorted for the key only: `None` is when the sides are equal with the root's children left in
/// place, so a swap at the root (`and(P, Q) = and(Q, P)`) is a law and one below it is not.
pub fn twin_key(a: &Term, b: &Term) -> Option<(Term, Term)> {
    fn sorted(t: Term) -> Term {
        let t = t.map_children(sorted);
        match *t.node() {
            Node::Op(o, x, y) if [ADD, AND, OR, XOR].contains(&o) && y < x => Term::op(o, y, x),
            _ => t,
        }
    }
    let c = crate::classes::Classes::get();
    let side = |t: Term| match *t.node() {
        Node::Op(o, x, y) => Term::op(o, sorted(c.canonical(&x)), sorted(c.canonical(&y))),
        _ => t,
    };
    if side(*a) == side(*b) {
        return None;
    }
    let root_sorted = |t: Term| match *t.node() {
        Node::Op(o, x, y) if [ADD, AND, OR, XOR].contains(&o) && y < x => Term::op(o, y, x),
        _ => t,
    };
    const PERMS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    fn renamed(t: Term, to: &[usize; 3]) -> Term {
        match *t.node() {
            Node::V(i) => Term::v(to[i]),
            _ => t.map_children(|c| renamed(c, to)),
        }
    }
    let mut best: Option<(Term, Term)> = None;
    for p in &PERMS {
        for (l, r) in [(a, b), (b, a)] {
            let s = (root_sorted(side(renamed(*l, p))), root_sorted(side(renamed(*r, p))));
            if best.as_ref().is_none_or(|k| s < *k) {
                best = Some(s);
            }
        }
    }
    best
}

/// `x`, `y`, `z`, `0` and `-1`.
pub(crate) fn leaves3() -> Vec<Term> {
    (0..3).map(Term::v).chain([Term::ZERO, Term::ONES]).collect()
}

pub(crate) fn mk(o: usize, a: &Term, b: &Term) -> Term {
    Term::op(o, *a, *b)
}

/// The setup of the rule-set check tests: the `CHECK_RULES` (none when unset, printed as `CHECK_RULES none`) as the job's
/// rules to install, in file order, the stream laws' variable count, and the `lhs = rhs` laws of `CHECK_LAWFILE` (required,
/// as the driver passes them) that are plausible at widths 1-6.
fn check_laws(job: &Job) -> (Rules, Vec<(Term, Term)>, usize, Vec<(String, Term, Term)>) {
    let text = match job.setup().var("CHECK_RULES") {
        Some(f) => std::fs::read_to_string(f).unwrap(),
        None => {
            println!("CHECK_RULES none");
            String::new()
        }
    };
    let rules = parse_rules(&text);
    let kv = STREAM_VARS;
    let laws = read_named_laws(job.setup().var("CHECK_LAWFILE").expect("CHECK_LAWFILE: the laws to check"));
    let laws = laws.into_iter().filter(|(_, t1, t2)| t1.is_law(t2, kv)).collect();
    let installed = job.rules().with_mined(job.setup(), rules.clone());
    (installed, rules, kv, laws)
}

pub fn run_rule_set_kernel_check() {
    rule_set_kernel_check_task(&Setup::process())
}

pub fn rule_set_kernel_check_task(setup: &Arc<Setup>) {
    let job = &mut Job::new(setup.clone());
    let _save = lemma_cache::Save(setup.clone());
    tatic_kernel::scoped(|| {
        let (rules, _, kv, laws) = check_laws(job);
        // CHECK_FAST=1: count only (machine fallbacks are counted without building their proofs, nothing is kernel-checked, no NFSAME pass);
        // the CHECKED line and so M are unchanged, for exploration (the miner's RULEMINER_FAST, applied to serving)
        let fast = job.setup().flag("CHECK_FAST", false);
        job.with_rules(rules.counting(fast), |job| {
            let (mut proved, mut free, mut none, mut exhausted, mut joined) = (0, 0, 0, 0, 0);
            let mut cost = JoinCost::default();
            for (name, t1, t2) in &laws {
                // the proof is built under what the plan left of the budget, and its machine proofs and joins count too
                let ((r, plan_spent, proof), spent) = job.measured(LAW_STEPS, |job| {
                    let (r, plan_spent) = job.spent(|job| job.steps_if_closed(|job| rewrite_plan(job, 4, kv, t1, t2)));
                    let proof = r.as_ref().filter(|_| !fast).map(|plan| law_proof(job, 4, kv, t1, t2, plan));
                    (r, plan_spent, proof)
                });
                cost.add(spent.join);
                // a law that used up the step budget: a rewrite cycle, or rules that grow (docs/tier-cycle/, "A rewrite cycle")
                if plan_spent.steps >= LAW_STEPS {
                    exhausted += 1;
                    println!("EXHAUSTED {name}");
                }
                if let Some((p, s)) = proof {
                    job.lemmas.ck(name, &p, &s);
                }
                match r {
                    Some(_) => {
                        proved += 1;
                        let machine = spent.fallbacks;
                        free += (machine == 0) as u32;
                        joined += (machine == 0 && spent.join.met > 0) as u32;
                        if machine > 0 {
                            println!("MACHINE {machine} {name}");
                        }
                    }
                    None => {
                        none += 1;
                        println!("NONE {name}");
                    }
                }
            }
            println!("CHECKED {proved} laws kernel-checked ({free} with no whole-term machine proof), {none} not proved, {exhausted} used up the rule budget");
            println!("JOINED {joined} of them by the join, {} searches reaching {} terms", cost.searches, cost.reached);
            for (key, v) in [("proved", proved), ("free", free), ("none", none), ("exhausted", exhausted), ("joined", joined)].map(|(k, v)| (k, u64::from(v))).into_iter().chain([("reached", cost.reached), ("classes", job.table_steps.len() as u64)]) {
                job.setup().result(key, v);
            }
            if fast {
                return;
            }
            // confluence on this law set: both sides of a law reach the same normal form (the check above counts machine-free proofs, which can also come from a middle term)
            let (mut same, mut total) = (0, 0);
            for (_, t1, t2) in &laws {
                let n1 = job.measured(LAW_STEPS, |job| rewrite(job, t1, 4, kv).0).0;
                let n2 = job.measured(LAW_STEPS, |job| rewrite(job, t2, 4, kv).0).0;
                total += 1;
                same += (n1 == n2) as u32;
            }
            println!("NFSAME {same} of {total} laws have equal normal forms on both sides");
        })
    });
}

pub fn run_proof_cost_split() {
    let job = &mut Job::new(Setup::process());
    use std::time::{Duration, Instant};
    tatic_kernel::scoped(|| {
        let (installed, rules, kv, laws) = check_laws(job);
        job.with_rules(installed, |job| {
            #[derive(Default)]
            struct Acc { n: u32, build: Duration, check: Duration, nodes: usize, occ: u128 }
            let mut acc = [Acc::default(), Acc::default(), Acc::default()]; // [rules, joined, machine]
            let mut none = 0;
            for (name, t1, t2) in &laws {
                let t = Instant::now();
                let (proof, spent) = job.measured(LAW_STEPS, |job| rewrite_law(job, 4, kv, t1, t2));
                let Some((p, s)) = proof else { none += 1; continue };
                let build = t.elapsed();
                let t = Instant::now();
                job.lemmas.ck(name, &p, &s);
                let check = t.elapsed();
                let (nodes, occ) = tatic_kernel::term_sizes(&p);
                let a = &mut acc[if spent.fallbacks != 0 { 2 } else { (spent.join.met > 0) as usize }];
                (a.n, a.build, a.check, a.nodes, a.occ) = (a.n + 1, a.build + build, a.check + check, a.nodes + nodes, a.occ + occ);
            }
            let mut ra = Acc::default();
            for (l, r) in &rules {
                let k = l.max_var().max(r.max_var()) + 1;
                let t = Instant::now();
                let Some((p, ty)) = prove_rule(job, 4, k, l, r) else { continue };
                let build = t.elapsed();
                let t = Instant::now();
                job.lemmas.ck(&l.show(), &p, &ty);
                let check = t.elapsed();
                let (nodes, occ) = tatic_kernel::term_sizes(&p);
                (ra.n, ra.build, ra.check, ra.nodes, ra.occ) = (ra.n + 1, ra.build + build, ra.check + check, ra.nodes + nodes, ra.occ + occ);
            }
            for (what, a) in [("rules", &acc[0]), ("joined", &acc[1]), ("machine", &acc[2]), ("rule-proofs", &ra)] {
                println!("COST {what}: n={} build={:.1}ms check={:.1}ms nodes={} occurrences={}", a.n, a.build.as_secs_f64() * 1e3, a.check.as_secs_f64() * 1e3, a.nodes, a.occ);
            }
            println!("COST not-proved={none}");
        })
    });
}

/// The `lhs = rhs` lines of a file as term pairs.
pub fn read_laws(path: &str) -> Vec<(Term, Term)> {
    std::fs::read_to_string(path).unwrap().lines().filter_map(|l| l.split_once(" = ")).map(|(a, b)| (parse_term(a), parse_term(b))).collect()
}

/// `read_laws` with each law named by its `lhs = rhs` text.
pub fn read_named_laws(path: &str) -> Vec<(String, Term, Term)> {
    read_laws(path).into_iter().map(|(a, b)| (format!("{} = {}", a.show(), b.show()), a, b)).collect()
}

#[cfg(test)]
#[test]
#[ignore]
fn rule_miner() {
    tests::rule_miner()
}

#[cfg(test)]
#[test]
#[ignore]
fn rule_set_kernel_check() {
    tests::rule_set_kernel_check()
}

#[cfg(test)]
#[test]
#[ignore]
fn proof_cost_split() {
    tests::proof_cost_split()
}

#[cfg(test)]
mod tests;
