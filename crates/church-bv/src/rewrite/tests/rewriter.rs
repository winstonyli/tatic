use super::*;

/// `embeds` on chains of one operator: `s` is y under 50 `add(_, x)` nodes and `t` is z under 60, so `s` does not embed,
/// and the plain recursion, coupling or skipping at each of `t`'s 60 nodes, makes about 3 x 2^60 = 3.5e18 calls. A
/// sweep's mine spun on such a pair for hours (docs/tier-cycle/, "The hang"). With y at the bottom of both, `s` embeds
/// (the plain recursion finds it in 111 calls: this half checks the answer, not the speed).
#[test]
fn embedding_long_chains_finishes() {
    let chain = |leaf, n| (0..n).fold(Term::v(leaf), |c, _| Term::op(ADD, c, Term::v(0)));
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let s = chain(1, 50);
        let _ = tx.send((embeds(&s, &chain(2, 60)), embeds(&s, &chain(1, 60))));
    });
    assert_eq!(rx.recv_timeout(std::time::Duration::from_secs(10)), Ok((false, true)), "an answer within 10 s");
}

/// `embeds` gives the plain recursion's answer (Kruskal's definition, kept here as the reference) on every pair of terms over
/// `add`, `and`, x, y, 0 and -1: those of up to 5 nodes against those of up to 7.
#[test]
fn embedding_matches_the_plain_recursion() {
    fn plain(s: &Term, t: &Term) -> bool {
        let couple = match (*s.node(), *t.node()) {
            (Node::V(i), Node::V(j)) => i == j,
            (Node::Zero, Node::Zero) | (Node::Ones, Node::Ones) => true,
            (Node::Op(f, s1, s2), Node::Op(g, t1, t2)) => f == g && plain(&s1, &t1) && plain(&s2, &t2),
            _ => false,
        };
        couple || matches!(*t.node(), Node::Op(_, t1, t2) if plain(s, &t1) || plain(s, &t2))
    }
    // the terms by size: sized[n] holds those of n nodes
    let mut sized: Vec<Vec<Term>> = vec![vec![], vec![Term::v(0), Term::v(1), Term::ZERO, Term::ONES]];
    for n in 2..=7 {
        let mut ts = vec![];
        for a in 1..n - 1 {
            for x in &sized[a] {
                for y in &sized[n - 1 - a] {
                    ts.extend([ADD, AND].map(|o| Term::op(o, *x, *y)));
                }
            }
        }
        sized.push(ts);
    }
    let (small, all) = (sized[..=5].concat(), sized.concat());
    let (mut pairs, mut yes, mut differ) = (0, 0, vec![]);
    for s in &small {
        for t in &all {
            let e = embeds(s, t);
            if e != plain(s, t) {
                differ.push(format!("{} in {}: {e}", s.show(), t.show()));
            }
            (pairs, yes) = (pairs + 1, yes + e as usize);
        }
    }
    println!("{pairs} pairs, {yes} embed");
    assert!(differ.is_empty(), "{} of {pairs} differ, first: {:?}", differ.len(), &differ[..differ.len().min(5)]);
    assert!(yes > 0 && yes < pairs, "both answers occur");
}

/// sbo3's rewrite cycle (docs/tier-cycle/, "Why ordered sbo3 still cycled"): two rules and a permutative one bring
/// `sub(sub(z, x), sub(y, z))` back to itself. `rewrite` cuts it, so the law is proved without using up the step budget, and the
/// proof checks.
/// The table's normal form is off: this tests the rules' cuts and memo, which act only where the table does not (spec,
/// Testing).
#[test]
fn rewrite_cycles_are_cut() {
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    tatic_kernel::scoped(|| {
        let rules = "sub(sub(x, y), z) -> sub(x, add(y, z))\nadd(x, sub(y, z)) -> sub(x, sub(z, y))\nsub(x, sub(y, z)) -> sub(z, sub(y, x))\n";
        let (t1, t2) = (parse_term("sub(sub(z, x), sub(y, z))"), parse_term("sub(add(z, z), add(x, y))"));
        let (out, spent) = job.measured(LAW_STEPS, |job| job.with_mined(parse_rules(rules), |job| rewrite_law(job, 4, 3, &t1, &t2)));
        let (cuts, left) = (spent.cycle_cuts, LAW_STEPS - spent.steps);
        println!("cuts {cuts}, budget left {left}, proved {}", out.is_some());
        assert!(cuts > 0, "no cycle cut");
        assert!(left > 0, "the step budget ran out");
        let (p, s) = out.expect("proved");
        job.lemmas.ck("cycle law", &p, &s);
    })
}

/// cmp3d's growing chain (docs/tier-cycle/, "Growth cut"): the two rules rewrite into each other and each lap copies the first
/// argument in, so no term repeats. The term on the path embeds in its larger copy, and the cut ends the chain there instead of at
/// the budget (which it runs out with only the repeat cut).
/// The table's normal form is off: this tests the rules' cuts and memo, which act only where the table does not (spec,
/// Testing).
#[test]
fn growing_rewrite_chains_are_cut() {
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    tatic_kernel::scoped(|| {
        let rules = "lt(x, sub(y, z)) -> lt(x, add(sub(x, y), z))\nlt(x, add(y, z)) -> lt(x, sub(sub(x, y), z))\n";
        let (t1, t2) = (parse_term("lt(z, add(add(x, x), y))"), parse_term("lt(z, add(y, add(x, x)))"));
        let (out, spent) = job.measured(LAW_STEPS, |job| job.with_mined(parse_rules(rules), |job| rewrite_law(job, 4, 3, &t1, &t2)));
        let (cuts, left) = (spent.cycle_cuts, LAW_STEPS - spent.steps);
        println!("cuts {cuts}, budget left {left}, proved {}", out.is_some());
        assert!(cuts > 0, "no growth cut");
        assert!(left > 0, "the step budget ran out");
        if let Some((p, s)) = out {
            job.lemmas.ck("growth law", &p, &s);
        }
    })
}

/// The table's normal form is off: this tests the rules' cuts and memo, which act only where the table does not (spec,
/// Testing).
#[test]
fn filtered_memo_entries_hold_under_an_extra_rule() {
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    let (n, kv) = (4, 3);
    let terms: Vec<Term> =
        ["sub(sub(z, x), sub(y, z))", "add(sub(x, y), sub(add(y, z), x))", "sub(add(x, y), sub(z, x))", "or(sub(x, y), and(sub(x, y), z))"].iter().map(|s| parse_term(s)).collect();
    let base = parse_rules("sub(add(x, y), z) -> add(sub(x, z), y)\n");
    // every term rewritten under `rules` with `memo` in force: the normal forms, the steps used, and the memo afterwards
    let run = |job: &mut Job, rules: &[(Term, Term)], memo: RewriteMemo| {
        job.rw.memo = Some(memo);
        job.rw.trace = Some(vec![]);
        let out: Vec<(String, i64)> = job.with_mined(rules.to_vec(), |job| {
            terms
                .iter()
                .map(|t| {
                    let (nf, spent) = job.measured(LAW_STEPS, |job| rewrite(job, t, n, kv).0.show());
                    (nf, spent.steps)
                })
                .collect()
        });
        job.rw.trace = None;
        (out, job.rw.memo.take().unwrap())
    };
    let (before, memo) = run(job, &base, RewriteMemo::new(kv));
    for extra in ["sub(sub(x, y), z) -> sub(x, add(y, z))\n", "or(x, and(x, y)) -> x\n"] {
        let rules: Vec<(Term, Term)> = base.iter().cloned().chain(parse_rules(extra)).collect();
        let l = &rules.last().unwrap().0;
        let seed = memo.filtered(|tr| !tr.touched_by(rules.last().unwrap(), |fired| fired.preempted_by(|f| run_order(l, &rules.last().unwrap().1) < run_order(&f.0, &f.1))));
        assert!(!seed.map.is_empty() && seed.map.len() < memo.map.len(), "{extra}: the filter kept {} of {}", seed.map.len(), memo.map.len());
        let fresh = run(job, &rules, RewriteMemo::new(kv)).0;
        assert_eq!(run(job, &rules, seed).0, fresh, "{extra}");
        // the unfiltered memo would replay `before` (debug builds reject such a replay, `check_replay`)
        assert_ne!(before, fresh, "{extra}: the extra rule changes nothing here");
    }
}

/// `TraceIndex::touched` gives the traces `Trace::touched_by` accepts, for rules matching forward, backward and nowhere, and
/// for a condition on the fired rule.
/// The table's normal form is off: this tests the rules' cuts and memo, which act only where the table does not (spec,
/// Testing).
#[test]
fn trace_index_agrees_with_touched_by() {
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    let (n, kv) = (4, 3);
    let mut traces: Vec<Trace> = [("sub(x, y)", "sub(0, sub(y, x))"), ("add(add(z, y), sub(x, -1))", "add(sub(add(x, y), -1), z)"), ("xor(xor(x, y), z)", "xor(z, xor(y, x))")]
        .iter()
        .map(|(a, b)| join_trace(job, a, b, "").1)
        .collect();
    for t in ["sub(sub(x, y), and(x, y))", "or(and(x, y), xor(x, -1))", "add(x, sub(0, x))", "xor(or(x, y), and(x, y))"] {
        job.rw.trace = Some(vec![]);
        rewrite(job, &parse_term(t), n, kv);
        traces.push(Trace::new(job.rw.trace.take().unwrap()));
    }
    traces.push(Trace::default());
    let index = TraceIndex::new(&traces);
    // rules whose sides are the traces' own terms (each matches itself) and patterns with variables
    let mut terms: Vec<Term> = traces.iter().flat_map(|tr| tr.items().iter().map(|(t, _)| *t)).collect();
    terms.sort();
    terms.dedup();
    let mut rules: Vec<(Term, Term)> = terms.iter().step_by(7).zip(terms.iter().skip(3).step_by(11)).map(|(l, r)| (*l, *r)).collect();
    rules.extend(parse_rules("xor(sub(x, y), -1) -> add(sub(y, x), -1)\nor(x, and(x, y)) -> x\nsub(x, y) -> add(x, sub(0, y))\nadd(x, y) -> add(y, x)\n"));
    rules.push((parse_term("and(x, or(y, x))"), parse_term("xor(sub(x, y), -1)")));
    rules.extend(parse_rules("and(and(and(x, y), z), and(x, y)) -> and(x, and(y, z))\nor(or(x, -1), or(y, -1)) -> -1\n"));
    let (mut some, mut none, mut narrowed) = (0, 0, 0);
    for rule in &rules {
        let mut got = vec![];
        for also in [&(|_: &Fired| true) as &dyn Fn(&Fired) -> bool, &|f: &Fired| *f != Fired::Fixed, &|f: &Fired| *f == Fired::Join] {
            let want: Vec<usize> = (0..traces.len()).filter(|&i| traces[i].touched_by(rule, also)).collect();
            assert_eq!(index.touched(rule, also), want, "{} -> {}", rule.0.show(), rule.1.show());
            if want.is_empty() { none += 1 } else { some += 1 }
            got.push(want);
        }
        narrowed += (got[0] != got[2]) as usize;
    }
    assert!(some > 20 && none > 5 && narrowed > 3, "touched {some}, untouched {none}, narrowed by the condition {narrowed}");
}

/// A memo hit gives what a fresh rewrite would, also under rules that cycle: an entry made where the path was short is replayed
/// inside a call that a fresh rewrite would cut (docs/tier-cycle/, "Memo replays that a fresh rewrite would cut").
#[test]
fn memo_hits_match_fresh_rewrites_under_cycling_rules() {
    let job = &mut Job::new(Setup::process());
    let (n, kv) = (4, 3);
    // t = lt(x, sub(y, z)) -> u = lt(x, add(y, z)) -> v = lt(x, or(sub(y, z), y)) -> lt(x, and(..)): t embeds in v, so rewriting t
    // cuts at v, while u on its own (rewritten first, into the memo) does not
    // and t again, replayed from its own entry (its cut was against itself), then u, whose entry made inside t's call is not kept
    let terms: Vec<Term> = ["lt(x, add(y, z))", "lt(x, sub(y, z))", "lt(x, sub(y, z))", "lt(x, add(y, z))"].iter().map(|s| parse_term(s)).collect();
    let rules = "lt(x, sub(y, z)) -> lt(x, add(y, z))\nlt(x, add(y, z)) -> lt(x, or(sub(y, z), y))\nlt(x, or(y, z)) -> lt(x, and(y, z))\n";
    let (fresh, memo) = job.with_mined(parse_rules(rules), |job| {
        let mut run = |memo: Option<RewriteMemo>| {
            job.rw.memo = memo;
            let out: Vec<(String, i64)> = terms
                .iter()
                .map(|t| {
                    let (nf, spent) = job.measured(LAW_STEPS, |job| rewrite(job, t, n, kv).0.show());
                    (nf, spent.steps)
                })
                .collect();
            job.rw.memo.take();
            out
        };
        (run(None), run(Some(RewriteMemo::new(kv))))
    });
    let differ: Vec<_> = terms.iter().zip(fresh.iter().zip(&memo)).filter(|(_, (f, m))| f != m).map(|(t, (f, m))| format!("{}: fresh {f:?} memo {m:?}", t.show())).collect();
    assert!(differ.is_empty(), "{} of {} differ:\n{}", differ.len(), terms.len(), differ.join("\n"));
}

/// A rewrite whose cuts were all against terms its own call took up is kept: any replay cuts them again. One cut against a
/// term further out is not (docs/tier-cycle/, "Survey: `rewrite_memo`'s 17.4% of CPU").
/// The table's normal form is off: this tests the rules' cuts and memo, which act only where the table does not (spec,
/// Testing).
#[test]
fn memo_keeps_rewrites_cut_inside_their_own_call() {
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "classes".into())]));
    let (n, kv) = (4, 3);
    // rewriting t goes t -> u -> v, where t embeds in v: the cut is against t itself; u's own call, inside t's, is cut by t
    let (t, u) = (parse_term("lt(x, sub(y, z))"), parse_term("lt(x, add(y, z))"));
    let rules = parse_rules("lt(x, sub(y, z)) -> lt(x, add(y, z))\nlt(x, add(y, z)) -> lt(x, or(sub(y, z), y))\nlt(x, or(y, z)) -> lt(x, and(y, z))\n");
    job.rw.memo = Some(RewriteMemo::new(kv));
    let (_, spent) = job.measured(LAW_STEPS, |job| job.with_mined(rules, |job| rewrite(job, &t, n, kv)));
    let cut = spent.cycle_cuts > 0;
    let memo = job.rw.memo.take().unwrap();
    assert!(cut, "rewriting t cuts");
    assert!(memo.map.contains_key(&(n, t)), "t's rewrite, cut only against itself, is kept");
    assert!(!memo.map.contains_key(&(n, u)), "u's rewrite inside t's, cut against t, is not");
}
