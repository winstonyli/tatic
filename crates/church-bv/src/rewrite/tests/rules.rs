use super::*;

#[test]
fn rule_order_does_not_change_rewriting() {
    let job = &Job::new(Setup::process());
    // overlapping rules: under list order the first one would win on sub(sub(x, y), z) whichever it is
    let a = "sub(sub(x, y), z) -> sub(x, add(y, z))\nsub(x, y) -> add(x, sub(0, y))\nsub(sub(x, y), z) -> sub(sub(x, z), y)\n";
    let b = "sub(sub(x, y), z) -> sub(sub(x, z), y)\nsub(x, y) -> add(x, sub(0, y))\nsub(sub(x, y), z) -> sub(x, add(y, z))\n";
    let installed = |text: &str| -> Vec<String> { Rules::new(job.setup(), parse_rules(text)).mined().iter().map(|(l, r)| format!("{} -> {}", l.show(), r.show())).collect() };
    let (ia, ib) = (installed(a), installed(b));
    assert_eq!(ia, ib);
    assert!(ia.last().unwrap().starts_with("sub(x, y)"), "the general rule goes after the specific ones: {ia:?}");
}

/// A proof neither sees nor changes the caller's `rewrote` (Q4): before, it took the list over, so the terms the proof
/// took up joined it, or the proof's last rewrite cleared it.
#[test]
fn a_proof_leaves_the_callers_rewrote_alone() {
    let job = &mut Job::new(Setup::process());
    let t = parse_term("add(x, y)");
    job.rw.rewrote.push(t);
    let seen = proving(job, &[], |job| job.rw.rewrote.len());
    assert_eq!(seen, 0, "the proof starts with a list of its own");
    assert!(job.rw.rewrote.len() == 1 && job.rw.rewrote[0] == t, "the caller's list is as it was");
}

#[test]
fn unification_and_overlaps() {
    let t = parse_term;
    assert!(unify(&t("sub(sub(x, y), z)"), &t("sub(u, add(x, y))"), &mut vec![None; 8]));
    assert!(!unify(&t("x"), &t("add(x, y)"), &mut vec![None; 8]), "occurs check");
    assert!(!unify(&t("sub(x, x)"), &t("sub(0, -1)"), &mut vec![None; 8]), "a variable takes one value");
    // the two sub/sub orientations overlap at the root; sub(x, y) -> .. overlaps both below and at the root
    let rules = parse_rules("sub(sub(x, y), z) -> sub(x, add(y, z))\nsub(sub(x, y), z) -> sub(sub(x, z), y)\nlt(x, add(y, z)) -> lt(x, add(z, y))\n");
    let o = rule_overlaps(&rules);
    assert!(o.contains(&(0, 1, true)) && o.contains(&(1, 0, true)));
    assert!(o.contains(&(0, 0, false)), "sub(sub(x, y), z) also matches its own inner sub(x, y) position");
    assert!(!o.iter().any(|&(i, j, _)| (i == 2) != (j == 2)), "lt rules do not overlap sub rules: {o:?}");
}

/// `OVERLAP_RULES=<rules file>`: prints every overlapping pair of the file's rules and the counts.
#[test]
#[ignore]
fn rule_overlap_report() {
    let job = &Job::new(Setup::process());
    let rules = parse_rules(&std::fs::read_to_string(job.setup().var("OVERLAP_RULES").expect("set OVERLAP_RULES=<file>")).unwrap());
    let o = rule_overlaps(&rules);
    // a root overlap where one left side is an instance of the other is settled by specific-first order; the rest are not
    let inst = |a: &Term, b: &Term| match_pat(a, b, &mut vec![None; a.max_var() + 1]);
    let mut kinds = [0usize; 3];
    for &(i, j, root) in &o {
        let (li, lj) = (&rules[i].0, &rules[j].0);
        let kind = if !root { 0 } else if inst(li, lj) || inst(lj, li) { 1 } else { 2 };
        kinds[kind] += 1;
        println!("OVERLAP {} {} -> {}  WITH  {} -> {}", ["inner", "nested", "cross"][kind], li.show(), rules[i].1.show(), lj.show(), rules[j].1.show());
    }
    let touched: hashbrown::HashSet<usize> = o.iter().flat_map(|&(i, j, _)| [i, j]).collect();
    println!(
        "OVERLAPS {} rules, {} overlapping pairs: {} inner, {} at the root with one left side an instance of the other, {} at the root otherwise; {} rules in some overlap",
        rules.len(), o.len(), kinds[0], kinds[1], kinds[2], touched.len()
    );
}

/// A rule proved inside a rewrite (`proving`) runs with its rule blocked and as a rewriting job of its own: the caller's
/// budget, trace, fallbacks and blocked rules are as before.
#[test]
fn proving_leaves_the_callers_rewrite_state() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        (job.rw.budget, job.rw.trace, job.rw.fallbacks) = (777, Some(vec![]), 5);
        let blocked = job.blocked.len();
        let (l, r) = (parse_term("shr1(xor(x, -1), 0)"), parse_term("xor(shr1(x, 0), shr1(-1, 0))"));
        let inner = proving(job, &[(l, r)], |job| {
            let blocked = job.blocked.len();
            (blocked, rewrite_law(job, 4, 1, &l, &r).is_some())
        });
        assert_eq!(inner, (blocked + 1, true));
        assert_eq!((job.rw.budget, job.rw.trace.as_ref().map(Vec::len), job.rw.fallbacks, job.blocked.len()), (777, Some(0), 5, blocked));
    })
}

#[test]
fn rule_table_lists_every_matching_rule_in_order() {
    let job = &Job::new(Setup::process());
    // built-in rules plus run-time ones with a variable, a leaf and a nested operand at the root's operands
    let mined = parse_rules("x -> and(x, x)\nsub(0, x) -> x\nadd(sub(x, y), z) -> sub(add(x, z), y)\n");
    let table = RuleTable::new(job.setup(), mined);
    let mut leaves: Vec<Term> = vec![Term::ZERO, Term::ONES, Term::v(0)];
    leaves.extend(terms(3, true));
    let (mut tried, mut skipped) = (0, 0);
    for t in &leaves {
        let ids: Vec<usize> = table.candidates(t).map(|(i, _)| i).collect();
        assert!(ids.windows(2).all(|w| w[0] < w[1]), "{}: out of order", t.show());
        for (i, r) in table.rules.iter().enumerate().filter(|(_, r)| !job.setup().ablated(r.name)) {
            if match_pat(&r.lhs, t, &mut [None; RULE_VARS]) {
                assert!(ids.contains(&i), "{}: {} matches but is not a candidate", t.show(), r.lhs.show());
            }
        }
        tried += ids.len();
        skipped += table.rules.len() - ids.len();
    }
    assert!(skipped > 0 && tried > 0, "{tried} tried, {skipped} skipped");
}

/// `PatIndex::get` offers every pattern that matches a term, and for a pattern whose repeated variables all lie within
/// depth 2 only those: it checks the shape down to the grandchildren, a leaf's own class, and that the positions within
/// depth 2 holding one variable hold one subterm.
#[test]
fn pat_index_offers_only_matches_down_to_grandchildren() {
    let pats = ["and(x, or(y, 0))", "and(x, or(y, z))", "0", "add(x, x)", "y", "-1", "or(and(x, -1), y)", "or(and(x, y), and(y, x))", "or(x, and(x, 0))"];
    let pats: Vec<Term> = pats.map(parse_term).to_vec();
    let ix = PatIndex::new(pats.iter().enumerate().map(|(i, p)| (i, p, ())));
    let mut terms = vec![Term::v(0), Term::v(1), Term::ZERO, Term::ONES];
    for _ in 0..2 {
        let level: Vec<Term> = terms.iter().flat_map(|&a| terms.iter().flat_map(move |&b| [ADD, AND, OR].map(|o| Term::op(o, a, b)))).collect();
        terms.extend(level);
    }
    let mut matched = vec![0; pats.len()];
    for t in &terms {
        let offered: Vec<usize> = ix.get(t).map(|(i, ())| i).collect();
        for (i, p) in pats.iter().enumerate() {
            let m = match_pat(p, t, &mut [None; RULE_VARS]);
            assert!(m == offered.contains(&i), "{} {} {} but is{} offered", p.show(), if m { "matches" } else { "does not match" }, t.show(), if m { " not" } else { "" });
            matched[i] += m as usize;
        }
    }
    assert!(matched.iter().all(|&m| m > 0) && matched.iter().sum::<usize>() > 1000, "matched {matched:?}");
}
