use super::*;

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
    let other_ops = Key::start().text().replacen(" shr1 size", " size", 1);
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

/// The table's order on terms (spec "The rule"): size first; then the head, a leaf below an operator, leaves x, y, z,
/// 0, -1, operators by their place in `STAGES` flattened; then the operands left to right.
#[test]
fn the_term_order_is_size_then_head_then_operands() {
    use std::cmp::Ordering::*;
    let o = |a: &str, b: &str| term_order(parse_term(a), parse_term(b));
    for w in ["x", "y", "z", "0", "-1"].windows(2) {
        assert_eq!(o(w[0], w[1]), Less, "{} before {}", w[0], w[1]);
    }
    let heads = ["and(x, y)", "or(x, y)", "xor(x, y)", "shl1(x, 0)", "add(x, y)", "sub(x, y)", "lt(x, y)", "shr1(x, 0)"];
    for w in heads.windows(2) {
        assert_eq!((o(w[0], w[1]), o(w[1], w[0])), (Less, Greater), "{} before {}", w[0], w[1]);
    }
    assert_eq!(o("-1", "and(x, y)"), Less, "size first");
    assert_eq!(o("shr1(x, 0)", "and(and(x, y), z)"), Less, "size before the head");
    assert_eq!(o("xor(x, -1)", "xor(-1, x)"), Less, "operands left to right");
    assert_eq!(o("and(x, and(y, z))", "and(and(x, y), z)"), Less, "the first operand by its size");
    assert_eq!(o("add(and(x, y), z)", "add(add(x, y), z)"), Less, "a smaller subterm makes a smaller term");
    assert_eq!(o("sub(x, y)", "sub(x, y)"), Equal);
}

/// The table is a function of the key and `STAGES` alone (spec "Goals"): built to size 7 with the operators met in
/// reverse, with `sub` and `xor` exchanged, and with the operand sizes descending, it has the classes and spellings of
/// the list's own order.
#[test]
fn the_table_is_the_same_under_any_enumeration_order() {
    let key = Key::parse(KEY_FILE).unwrap();
    let at = |meet: &[usize], descending: bool| {
        let (c, _) = Classes::build_ordered(&key, 7, 0, 0, meet, descending);
        (c.len(), c.fingerprint())
    };
    let list = STAGES.concat();
    let base = at(&list, false);
    let reversed: Vec<usize> = list.iter().rev().copied().collect();
    let swapped: Vec<usize> = list.iter().map(|&o| if o == SUB { XOR } else if o == XOR { SUB } else { o }).collect();
    for (name, meet, descending) in [("reversed", reversed, false), ("sub and xor exchanged", swapped, false), ("sizes descending", list.clone(), true)] {
        assert_eq!(at(&meet, descending), base, "{name}");
    }
}

/// Built from the key file to size 5 (the staged rule, docs/superpowers/specs/2026-12-08-staged-class-table-design.md):
/// padding maps to its leaf, value-equal two-leaf nodes share a representative, a unary operator's ignored operand
/// becomes `0`, a class the gates and `shl1` reach keeps their spelling (`add(x, x)` is `shl1(x, 0)`), and an `lt` class
/// (the arithmetic stage reaches it) holds the representative of its operand's class, which the first stage spells at
/// size 5 (`1` is `xor(-1, shl1(-1, 0))`), so the representative passes the size the table was built to. The merge
/// sample pairs a member with its class's representative, never a term with itself.
#[test]
fn the_size_5_table_maps_terms_to_their_representatives() {
    let (c, sample) = Classes::build(&Key::parse(KEY_FILE).unwrap(), 5, 200, 1);
    let n = |s: &str| c.canonical(&parse_term(s)).show();
    assert_eq!(n("sub(y, y)"), "0");
    assert_eq!(n("add(x, 0)"), "x");
    assert_eq!(n("sub(-1, x)"), "xor(x, -1)");
    assert_eq!(n("xor(x, -1)"), "xor(x, -1)");
    assert_eq!(n("shr1(x, y)"), "shr1(x, 0)");
    assert_eq!(n("add(x, x)"), "shl1(x, 0)");
    assert_eq!(n("sub(0, -1)"), "xor(-1, shl1(-1, 0))");
    assert_eq!(n("lt(0, shr1(x, 0))"), "lt(xor(-1, shl1(-1, 0)), x)");
    let rep = |s: &str| c.rep(&parse_term(s)).map(|t| t.show());
    assert_eq!(rep("add(x, 0)").as_deref(), Some("x"));
    assert_eq!(rep("x"), None, "a representative maps to nothing");
    assert_eq!(rep("add(u, 0)"), None, "a fourth variable");
    assert!(!sample.is_empty() && sample.len() <= 200, "{}", sample.len());
    for (u, r) in &sample {
        assert!(u != r, "{}", u.show());
        assert!(c.lookup(u) == Some(*r), "{} -> {}", u.show(), r.show());
    }
}

/// Every stored representative is a fixpoint below its root (spec §5): no proper subterm is one the table replaces.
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

/// The full table from the key file, pinned: its class count and a fingerprint of its representatives (not of `class_hash`'s
/// keys), so a change to how the build computes or hashes values (not what they are) leaves the table as it was.
/// Re-pinned for the staged table under the key learned until 30 clean rounds in a row (2026-12-08, run
/// `2026-12-08-stg-suite1`).
#[test]
fn the_full_table_is_pinned() {
    let (c, _) = Classes::build(&Key::parse(KEY_FILE).unwrap(), SIZE, 0, 0);
    assert_eq!((c.len(), c.fingerprint()), (341912, 0x8e9e_698e_fdf5_d712));
}

/// The fingerprint reads spellings: one class spelled by another of its members changes it.
#[test]
fn the_fingerprint_changes_with_one_spelling() {
    let (mut c, _) = Classes::build(&Key::parse(KEY_FILE).unwrap(), 5, 0, 0);
    let before = c.fingerprint();
    let not_x = parse_term("xor(x, -1)");
    let slot = c.map.values_mut().find(|r| **r == not_x).expect("the size-5 table spells a not xor(x, -1)");
    *slot = parse_term("sub(-1, x)");
    assert_ne!(c.fingerprint(), before);
}

/// A held-out file drawn from another spelling of the table does not parse.
#[test]
fn a_held_header_for_other_representatives_fails() {
    let head = held_text("laws", 11, &[]);
    let (kept, print) = head.trim_end().rsplit_once(' ').unwrap();
    assert!(kept.ends_with("representatives fnv"), "{head}");
    let other = format!("{kept} {:016x}
", u64::from_str_radix(print, 16).unwrap() ^ 1);
    assert!(parse_held("laws", 11, &head).is_ok());
    assert!(parse_held("laws", 11, &other).is_err());
}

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

/// Clean rounds in a row before `regenerate_key` writes its key. One clean round is not enough: the key that stopped at
/// its first one (2026-10-22) had 44 of 599,274 sampled merges refuted over 30 other seeds (run
/// `2026-12-08-staged-keyrounds-first`).
#[cfg(test)]
const DRY_ROUNDS: usize = 30;

/// Regenerates `class_key.txt` (spec §2; run `2026-10-22-key-refine`): from the 8 tuples of 0s and 1s, each round builds
/// the table, refutes a sample of 20000 of its merges, and adds one refuting input per refuted merge that the inputs added
/// this round do not already separate. The file is written after `DRY_ROUNDS` rounds in a row with no refuted merge;
/// rebuild to use it. With env `KEY_CHECK=1` it writes nothing: `DRY_ROUNDS` rounds from the baked key on seeds the
/// learning never used, failing when more than 1 in 100,000 sampled merges is refuted (a key that stops at its first
/// clean round has 7 to 9); run it after a change to the table's build.
pub(super) fn regenerate_key() {
    let check = std::env::var("KEY_CHECK").is_ok_and(|v| v == "1");
    let mut key = if check { Key::parse(KEY_FILE).unwrap() } else { Key::start() };
    let seed = 0x51ed_270b_27a3_c1f5 + if check { 1u128 << 32 } else { 0 };
    let (mut dry, mut refuted_all, mut sampled_all) = (0usize, 0usize, 0usize);
    for round in 0..if check { DRY_ROUNDS as u128 } else { 1000 } {
        let t0 = std::time::Instant::now();
        let (c, sample) = Classes::build(&key, SIZE, 20000, seed + round);
        // the memos grow with every term refuted, so each thousand pairs starts fresh ones
        let mut refuter = Refuter::new();
        let (mut refuted, mut added) = (0usize, Vec::<(usize, [u128; 3])>::new());
        for (i, (u, r)) in sample.iter().enumerate() {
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
        dry = if refuted == 0 { dry + 1 } else { 0 };
        (refuted_all, sampled_all) = (refuted_all + refuted, sampled_all + sample.len());
        println!(
            "ROUND {round}: key {} inputs, {} classes, refuted {refuted} of {}, added {}, clean in a row {dry}, round {} ms",
            key.len(),
            c.len(),
            sample.len(),
            added.len(),
            t0.elapsed().as_millis()
        );
        if check {
            continue;
        }
        if dry == DRY_ROUNDS {
            let path = data_path("class_key.txt");
            std::fs::write(&path, key.text()).unwrap();
            println!("WROTE {} ({} inputs: {})", path.display(), key.len(), key.sets.iter().map(|(w, i)| format!("{} at width {w}", i.len())).collect::<Vec<_>>().join(", "));
            return;
        }
        for (w, x) in added {
            key.push(w, x);
        }
    }
    if check {
        println!("KEY CHECK: refuted {refuted_all} of {sampled_all} sampled merges");
        assert!(sampled_all > 0 && refuted_all * 100_000 <= sampled_all, "the baked key refutes {refuted_all} of {sampled_all} sampled merges; learn it again with regenerate_key");
        return;
    }
    panic!("the key did not reach {DRY_ROUNDS} clean rounds in a row in 1000 rounds; class_key.txt is unchanged");
}

#[cfg(test)]
pub const HELD_PER_BAND: usize = 1000;

/// Regenerates the `held_<band>.txt` files (spec decision 10): each band from the stream sequence at `HELD_SALT` grown
/// `held_levels(band)` times, laws salt 1's loops serve dropped (phases 1-3, their first 300 laws: the gate's first
/// salt; counted), each band's first `HELD_PER_BAND` laws in sequence order (round-robin over the streams). Run when
/// the key or the table's size changes.
pub(super) fn regenerate_held() {
    let s1 = crate::streams::stream_sequence(1, crate::streams::STREAM_LEVELS);
    let served: hashbrown::HashSet<(Term, Term)> = (1..=3).flat_map(|p| s1.window(p, 0, 300)).collect();
    let seqs = crate::streams::stream_sequences(HELD_SALT, &HELD_BANDS.map(held_levels));
    for (band, seq) in HELD_BANDS.into_iter().zip(seqs) {
        let seq = seq.all();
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
pub(super) fn held_out_replacements_prove() {
    let c = Classes::get();
    // the replacements canonicalizing makes (the table's own choice, before any verdict)
    fn walk(c: &Classes, t: &Term, out: &mut hashbrown::HashSet<(Term, Term)>) -> Term {
        let t1 = t.map_children(|u| walk(c, &u, out));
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
