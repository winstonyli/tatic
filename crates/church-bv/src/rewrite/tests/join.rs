use super::*;

/// After a step, `join_walk` skips the subtrees left of the step's path: there a step and this one, the other
/// taken first, would reach the same term. Its ancestors, the rewritten subterm and what is right of it stay.
#[test]
fn join_walk_after_a_step_skips_the_subtrees_left_of_its_path() {
    // the step rewrote `c` in `add(and(a, b), or(c, d))`: right at the root, then left
    let t = parse_term("add(and(x, y), or(xor(x, y), sub(y, x)))");
    let table = RuleTable::new(&Setup::process(), vec![]);
    let walked = |order: Option<StepPath>| {
        walked::start(true);
        join_walk(t, order, &table, &[], 1000, &mut vec![], &mut |_, _, _, _, _| true);
        let mut v: Vec<String> = walked::take().unwrap().into_iter().map(|t| t.show()).collect();
        v.sort();
        v
    };
    let mut all = vec![];
    t.subterms(&mut all);
    let mut want: Vec<String> = all.iter().map(|t| t.show()).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    assert_eq!(walked(None), want);
    // `and(x, y)` is left of the path; `x` and `y` stay, as subterms of the right side too
    want.retain(|s| s != "and(x, y)");
    assert_eq!(walked(Some(StepPath { at: 5 })), want);
    // a step at the root leaves nothing to its left
    assert_eq!(walked(Some(StepPath { at: 0 })).len(), want.len() + 1);
}

/// A step orders the walk after it only when it did not shrink the term: then the other order's middle term is no larger
/// than the end term, so within the cap whenever the end term is.
#[test]
fn a_join_step_orders_the_walk_after_it_only_when_it_did_not_shrink_the_term() {
    let (from, path) = (parse_term("add(and(x, y), add(z, 0))"), StepPath { at: 4 });
    let step = JoinStep { from, path, eq: 0 };
    let ordered = |to: &str| step.order(parse_term(to)).map(|p| p.at);
    assert_eq!(ordered("add(and(x, y), z)"), None, "the step shrank the term");
    assert_eq!(ordered("add(and(x, y), add(0, z))"), Some(4), "same size");
    assert_eq!(ordered("add(and(x, y), add(z, add(0, 0)))"), Some(4), "grew");
}

/// A join step's path holds at any depth: band-17 mines reached depth 69 in a 1423-node term, where a 64-bit path lost
/// its top levels and `Spine::down` walked off a leaf (run `2026-10-25-held-seen`).
#[test]
fn a_join_steps_path_holds_past_depth_64() {
    // 70 levels, going left at every third one
    let left = |i: usize| i % 3 == 0;
    let chain = |bottom: Term| (0..70).rev().fold(bottom, |t, i| if left(i) { Term::op(ADD, t, Term::v(0)) } else { Term::op(ADD, Term::v(0), t) });
    let from = chain(Term::v(1));
    let (mut up, mut x) = (vec![], from);
    while let Node::Op(o, a, b) = *x.node() {
        let right = !left(up.len());
        up.push((o, a, b, right));
        x = if right { b } else { a };
    }
    assert!(up.len() == 70 && x == Term::v(1));
    let (step, at) = (JoinStep::new(from, &up, 0), Term::v(2));
    assert!(step.spine(at).make() == chain(at), "the spine rebuilds the reached term");
    assert!(step.spine(at).is(chain(at)), "and recognises it");
}

/// `Need::skips` skips a match only when its step is over the cap, and every match over the cap for a rule that repeats
/// no variable, such as commutativity: so `join_walk` skipping by it changes no search.
#[test]
fn join_need_skips_only_steps_over_the_cap() {
    let job = &Job::new(Setup::process());
    let rule = |l: &str, r: &str| TableRule { name: "t", lhs: parse_term(l), rhs: parse_term(r), vars: 2, permutative: false };
    let (eqs, _) = join_eqs(job.setup(), &[rule("and(x, or(x, y))", "x"), rule("add(x, x)", "shl1(x, 0)"), rule("xor(x, y)", "xor(y, xor(x, 0))")]);
    let mut terms = vec![Term::v(0), Term::v(1), Term::ZERO];
    for _ in 0..2 {
        let level: Vec<Term> = terms.iter().flat_map(|&a| terms.iter().flat_map(move |&b| [ADD, AND, OR, XOR, SHL1].map(|o| Term::op(o, a, b)))).collect();
        terms.extend(level);
    }
    let (mut matched, mut exact) = (0, 0);
    for e in &eqs {
        for &t in &terms {
            let mut sub = [None; RULE_VARS];
            if match_pat(&e.from, &t, &mut sub) {
                let size = subst_sig(&e.to, &sub).1;
                let skips: Vec<bool> = (0..size + 3).map(|cap| e.need.skips(cap as isize - t.size() as isize, cap as isize)).collect();
                for (cap, &s) in skips.iter().enumerate() {
                    assert!(!s || size > cap, "{} -> {} at {}: skipped at cap {cap}, step {size}", e.from.show(), e.to.show(), t.show());
                }
                matched += 1;
                exact += (matches!(e.kind, LawKind::Comm) && skips.iter().enumerate().all(|(cap, &s)| s == (size > cap))) as usize;
            }
        }
    }
    assert!(matched > 1000 && exact > 100, "matched {matched}, exact for add's commutativity {exact}");
}

/// The bounded join closes an equal pair by a mined rule and add commutativity (a plan whose sides are the pair's and which
/// the kernel accepts, and which counting finds too), and gives none for a pair that is not equal.
#[test]
fn join_eq_closes_an_equal_pair_by_rule_and_comm_steps() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let rules = job.rules().with_mined(job.setup(), vec![(parse_term("add(sub(add(x, y), -1), z)"), parse_term("add(sub(x, -1), add(y, z))"))]);
        job.with_rules(rules, |job| {
        let (n, k) = (4, 3);
        let (a, b) = (parse_term("add(add(z, y), sub(x, -1))"), parse_term("add(sub(add(x, y), -1), z)"));
        let counting = job.rules().counting(true);
        let counted = job.with_rules(counting, |job| join_eq(job, n, k, &a, &b));
        assert!(matches!(counted.as_deref(), Some(Plan::Counting)), "counting found no join");
        let plan = join_eq(job, n, k, &a, &b).expect("a join");
        assert!(Compiler::new(n, k).proof(job, &plan).0 == a && Compiler::new(n, k).proof(job, &plan).1 == b);
        let (p, s) = law_proof(job, n, k, &a, &b, &plan);
        job.lemmas.ck("joined", &p, &s);
        assert!(join_eq(job, n, k, &a, &parse_term("add(sub(add(x, y), -1), y)")).is_none());
        })
    })
}

/// A join step is known before it is made: `subst_sig` and `place_sh` give the `sh` and size of the term `subst_pat` and
/// `Spine::make` make, and `is_step` and `Spine::is_step` know that term from its place and match, against a made term or
/// a step's whose spine is not made, and only it.
#[test]
fn a_join_step_is_known_before_it_is_made() {
    let (x, z) = (Term::v(0), Term::v(2));
    let and = |a, b| Term::op(AND, a, b);
    let or = |a, b| Term::op(OR, a, b);
    let (p, inner) = (parse_term("add(sub(x, y), add(y, -1))"), parse_term("xor(and(z, x), 0)"));
    let mut sub = [None; RULE_VARS];
    (sub[0], sub[1]) = (Some(parse_term("add(y, z)")), Some(inner));
    let u = subst_pat(&p, &sub);
    assert!(subst_sig(&p, &sub) == (u.sh(), u.size()));
    // from `and(or(x, inner), z)`, left then right: `inner` becomes `u`
    let from = and(or(x, inner), z);
    let up = [(AND, or(x, inner), z, false), (OR, x, inner, true)];
    let step = JoinStep::new(from, &up, 0).spine(u);
    let t = step.make();
    assert!(t == and(or(x, u), z) && place_sh(&up, u.sh()) == t.sh());
    assert!(is_step(t, &up, &p, &sub) && step.is(t));
    for (other, why) in [(and(or(x, u), x), "another sibling"), (from, "another replacement"), (and(Term::op(XOR, x, u), z), "another operator")] {
        assert!(!is_step(other, &up, &p, &sub) && !step.is(other), "{why}");
    }
    // the same term by another step, neither spine made: at the same place
    assert!(step.is_step(&up, &p, &sub));
    assert!(!step.is_step(&[(AND, or(x, inner), x, false), (OR, x, inner, true)], &p, &sub), "another sibling");
    // at a place above the spine's end, its pattern down the spine
    let (q, mut sub2) = (parse_term("or(x, y)"), [None; RULE_VARS]);
    (sub2[0], sub2[1]) = (Some(x), Some(u));
    assert!(step.is_step(&[(AND, or(x, x), z, false)], &q, &sub2));
    assert!(!step.is_step(&[(AND, or(x, x), x, false)], &q, &sub2), "another sibling");
    let (r, mut sub3) = (parse_term("and(or(x, y), z)"), [None; RULE_VARS]);
    (sub3[0], sub3[1], sub3[2]) = (Some(x), Some(u), Some(z));
    assert!(step.is_step(&[], &r, &sub3));
    sub3[2] = Some(x);
    assert!(!step.is_step(&[], &r, &sub3), "another sibling under the pattern");
    // a pattern variable above the spine's end
    let (v, mut sub4) = (parse_term("and(y, z)"), [None; RULE_VARS]);
    (sub4[1], sub4[2]) = (Some(or(x, u)), Some(z));
    assert!(step.is_step(&[], &v, &sub4));
    sub4[1] = Some(or(x, inner));
    assert!(!step.is_step(&[], &v, &sub4), "another term for the variable");
    // at a place below the spine's end
    let mut other = sub;
    other[1] = Some(x);
    let shallow = JoinStep::new(from, &up[..1], 0).spine(or(x, u));
    assert!(shallow.make() == t && shallow.is(t) && shallow.is_step(&up, &p, &sub));
    assert!(!shallow.is_step(&up, &p, &other), "another match");
    // a pattern past the spine's end, and another operator under it
    sub3[2] = Some(z);
    assert!(shallow.is_step(&[], &r, &sub3) && !shallow.is_step(&[], &parse_term("and(xor(x, y), z)"), &sub3));
    sub3[1] = Some(x);
    assert!(!shallow.is_step(&[], &r, &sub3), "another term past the spine's end");
    // `and(u, or(x, u))` by a spine down the right child and a step down the left
    let right = JoinStep::new(and(u, z), &[(AND, u, z, true)], 0).spine(or(x, u));
    assert!(right.make() == and(u, or(x, u)) && right.is_step(&[(AND, z, or(x, u), false)], &p, &sub));
    assert!(!right.is_step(&[(AND, z, or(x, x), false)], &p, &sub), "paths apart, another sibling");
    assert!(!right.is_step(&[(AND, z, or(x, u), false)], &p, &other), "paths apart, another match");
    // a pattern at the root down a spine that goes right, and another operator at the root
    let (w, mut sub5) = (parse_term("and(x, y)"), [None; RULE_VARS]);
    (sub5[0], sub5[1]) = (Some(u), Some(or(x, u)));
    assert!(right.is_step(&[], &w, &sub5) && !right.is_step(&[], &parse_term("xor(x, y)"), &sub5));
    sub5[0] = Some(z);
    assert!(!right.is_step(&[], &w, &sub5), "another term off the right");
    (sub5[0], sub5[1]) = (Some(u), Some(or(x, x)));
    assert!(!right.is_step(&[], &w, &sub5), "another term down the right");
}

/// A join that fails records every term it examined (`Fired::Join`), so a candidate that could make it meet is seen: in the
/// join a rule acts wherever either usable side matches, here at a term no rewrite of the two sides asks about.
#[test]
fn failed_join_traces_every_term_it_examines() {
    let job = &mut Job::new(Setup::process());
    let (a, b) = ("sub(x, y)", "sub(0, sub(y, x))");
    let (met, joined) = join_trace(job, a, b, "");
    assert!(!met);
    // ~(y - x) = x - y - 1, at `xor(sub(y, x), -1)`, a step from `sub(0, sub(y, x))`
    let rule = parse_rules("xor(sub(x, y), -1) -> add(sub(y, x), -1)\n")[0];
    let sides = Trace::new(vec![(parse_term(a), Fired::None), (parse_term(b), Fired::None)]);
    assert!(!sides.touched_by(&rule, |_| true), "the rule's left side matches neither side");
    assert!(joined.touched_by(&rule, |_| true), "the join examined a term the rule's left side matches");
    let back = (parse_term("and(x, or(y, x))"), rule.0);
    assert!(joined.touched_by(&back, |_| true), "a rule whose right side matches there acts backward");
    assert!(!Trace::new(joined.items().iter().map(|(t, _)| (*t, Fired::None)).collect()).touched_by(&back, |_| true), "but not in a rewrite");
    assert!(!joined.touched_by(&parse_rules("or(x, and(x, y)) -> x\n")[0], |_| true), "no or anywhere, and x cannot be a step's start");
}

/// A join that meets records only the terms on its path (what the search examined at them), where the rules its plan used
/// fired: a rule added elsewhere leaves the plan a proof (the miner's error is a search that more rules would push past the
/// visit cap, docs/decisions/2026-10-17-monotone-join.md), and a rule it used, removed, touches the trace.
#[test]
fn met_join_traces_its_path_only() {
    let job = &mut Job::new(Setup::process());
    let (a, b) = ("add(add(z, y), sub(x, -1))", "add(sub(add(x, y), -1), z)");
    let (met, joined) = join_trace(job, a, b, "");
    assert!(met);
    for t in [a, b] {
        assert!(joined.items().iter().any(|(u, _)| *u == parse_term(t)), "{t} is on the path");
    }
    // -(~x) = x + 1, at `sub(0, xor(x, -1))`, a term the search examined off its path
    assert!(!joined.touched_by(&parse_rules("sub(0, xor(x, -1)) -> sub(0, sub(-1, x))\n")[0], |_| true));
    let rule = "or(x, y) -> add(xor(x, y), and(x, y))\n";
    let (met, joined) = join_trace(job, "or(x, y)", "add(xor(x, y), and(x, y))", rule);
    assert!(met);
    assert!(joined.touched_by(&parse_rules(rule)[0], |_| true), "the plan used the rule");
}

/// Join results are kept in `RewriteMemo` with the terms each search examined: under an extra rule `filtered` keeps the entries
/// the rule touches nowhere, and they give what a fresh search would; a hit gives the stored result.
#[test]
fn filtered_join_entries_hold_under_an_extra_rule() {
    let job = &mut Job::new(Setup::process());
    let (n, kv) = (4, 3);
    let pairs: Vec<(Term, Term)> = [("or(x, y)", "add(xor(x, y), and(x, y))"), ("xor(xor(x, y), z)", "xor(z, xor(y, x))")]
        .iter()
        .map(|(a, b)| (parse_term(a), parse_term(b)))
        .collect();
    let run = |job: &mut Job, rules: Vec<(Term, Term)>, memo: RewriteMemo| {
        job.rw.memo = Some(memo);
        let out: Vec<bool> = job.with_mined(rules, |job| pairs.iter().map(|(a, b)| join_eq(job, n, kv, a, b).is_some()).collect());
        (out, job.rw.memo.take().unwrap())
    };
    let (before, memo) = run(job, vec![], RewriteMemo::new(kv));
    assert_eq!(memo.joins.len(), pairs.len());
    assert_eq!(run(job, vec![], memo.filtered(|_| true)).0, before, "hits");
    let rule = parse_rules("or(x, y) -> add(xor(x, y), and(x, y))\n")[0];
    let seed = memo.filtered(|tr| !tr.touched_by(&rule, |_| true));
    assert_eq!(seed.joins.len(), 1, "the xor pair's search met no or, nor xor beside and under add");
    let fresh = run(job, vec![rule], RewriteMemo::new(kv)).0;
    assert_eq!(run(job, vec![rule], seed).0, fresh);
    assert_ne!(before, fresh, "the rule joins the first pair");
}

/// `Job::join_cost` counts the searches run, the terms they reached and the ones that met; a memo hit runs none and counts as a hit.
#[test]
fn join_cost_counts_searches_but_not_memo_hits() {
    let job = &mut Job::new(Setup::process());
    let (a, b) = (parse_term("xor(xor(x, y), z)"), parse_term("xor(z, xor(y, x))"));
    job.rw.memo = Some(RewriteMemo::new(3));
    let (first, s1) = job.spent(|job| join_eq(job, 4, 3, &a, &b).is_some());
    let (second, s2) = job.spent(|job| join_eq(job, 4, 3, &a, &b).is_some());
    job.rw.memo.take();
    assert!(first && second);
    assert_eq!((s1.join.searches, s1.join.met), (1, 1));
    assert!(s1.join.reached >= 2, "both sides at least");
    assert_eq!(s2.join, JoinCost { hits: 1, ..JoinCost::default() }, "the second call was a hit");
    assert!(s1.join.nanos > 0 && s1.join.failed_nanos == 0, "a met search's time counts, not as failed");
    // an equal pair the join cannot close (`failed_join_traces_every_term_it_examines`)
    let (closed, s3) = job.spent(|job| join_eq(job, 4, 3, &parse_term("sub(x, y)"), &parse_term("sub(0, sub(y, x))")).is_some());
    assert!(!closed && s3.join.met == 0 && s3.join.failed_nanos > 0 && s3.join.nanos == s3.join.failed_nanos);
}

/// The join store serves a pair it holds a path for, with a plan the kernel accepts (and by counting, `Rules::counting`),
/// without a search; it serves none once a law on the path leaves the table, and no job without a store is served.
#[test]
fn join_store_serves_a_stored_path_under_its_laws_only() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let rule = (parse_term("add(sub(add(x, y), -1), z)"), parse_term("add(sub(x, -1), add(y, z))"));
        let (n, k) = (4, 3);
        let (a, b) = (parse_term("add(add(z, y), sub(x, -1))"), parse_term("add(sub(add(x, y), -1), z)"));
        let join = |job: &mut Job| {
            job.rw.memo = Some(RewriteMemo::new(k));
            let (plan, spent) = job.spent(|job| join_eq(job, n, k, &a, &b));
            job.rw.memo.take();
            (plan, spent.join.searches, spent.join.stored)
        };
        job.with_mined(vec![rule], |job| {
            assert!(matches!(join(job), (Some(_), 1, 0)), "no store: searched");
            job.join_store = Some(JoinStoreUse::Feed(JoinStore::default()));
            assert!(matches!(join(job), (Some(_), 1, 0)), "an empty store: searched, and the path fed");
            let (plan, searches, stored) = join(job);
            assert_eq!((searches, stored), (0, 1), "served from the store");
            let plan = plan.expect("a stored join");
            assert!(Compiler::new(n, k).proof(job, &plan).0 == a && Compiler::new(n, k).proof(job, &plan).1 == b);
            let (p, s) = law_proof(job, n, k, &a, &b, &plan);
            job.lemmas.ck("stored", &p, &s);
            let counting = job.rules().counting(true);
            let (counted, _, stored) = job.with_rules(counting, |job| join(job));
            assert!(matches!(counted.as_deref(), Some(Plan::Counting)) && stored == 1, "counting is served too");
        });
        assert_eq!(join(job).2, 0, "the rule left: no stored path");
        job.join_store = None;
    })
}

/// A cached failed search stands only while the join store has no path for its pair: the store grows as searches feed it,
/// and a failure cached before (in a seeded memo, `RewriteMemo::filtered`) hid a path the miner's scoring workers saw, so a
/// mine re-chose a rule it had for each round's phantom gain (run 2026-10-22-hidden-twins-2, 8631 rounds).
#[test]
fn a_cached_failed_join_yields_to_a_stored_path() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (n, k) = (4, 3);
        let rule = (parse_term("add(sub(add(x, y), -1), z)"), parse_term("add(sub(x, -1), add(y, z))"));
        let (a, b) = (parse_term("add(add(z, y), sub(x, -1))"), parse_term("add(sub(add(x, y), -1), z)"));
        job.with_mined(vec![rule], |job| {
            job.join_store = Some(JoinStoreUse::Feed(JoinStore::default()));
            job.rw.memo = Some(RewriteMemo::new(k));
            assert!(join_eq(job, n, k, &a, &b).is_some(), "searched, and the path fed");
            let mut stale = RewriteMemo::new(k);
            stale.joins.insert((a, b), std::rc::Rc::new((None, Trace::default())));
            job.rw.memo = Some(stale);
            let (plan, spent) = job.spent(|job| join_eq(job, n, k, &a, &b));
            assert!(plan.is_some() && spent.join.stored == 1, "served from the store over the cached failure");
            assert!(job.rw.memo.take().unwrap().joins[&(a, b)].0.is_some(), "the memo now holds the met join");
            job.join_store = None;
        })
    })
}

/// A worker reads the store as it was frozen: what the feeding job adds later is not in its copy.
#[test]
fn join_store_workers_read_the_frozen_copy() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let k = 3;
        job.with_mined(vec![(parse_term("add(sub(add(x, y), -1), z)"), parse_term("add(sub(x, -1), add(y, z))"))], |job| {
            let (a, b) = (parse_term("add(add(z, y), sub(x, -1))"), parse_term("add(sub(add(x, y), -1), z)"));
            let (c, d) = (parse_term("xor(xor(x, y), z)"), parse_term("xor(z, xor(y, x))"));
            let join = move |job: &mut Job, x: &Term, y: &Term| {
                job.rw.memo = Some(RewriteMemo::new(k));
                let (joined, spent) = job.spent(|job| join_eq(job, 4, k, x, y));
                assert!(joined.is_some());
                job.rw.memo.take();
                spent.join.stored
            };
            job.join_store = Some(JoinStoreUse::Feed(JoinStore::default()));
            join(job, &a, &b);
            let frozen = job.join_store.as_ref().and_then(JoinStoreUse::frozen).expect("the job feeds a store");
            join(job, &c, &d);
            let rules = job.rules().mined().to_vec();
            let setup = job.setup().clone();
            let worker = std::thread::spawn(move || {
                let job = &mut Job::new(setup);
                tatic_kernel::scoped(|| {
                    job.with_mined(rules, |job| {
                        job.join_store = Some(JoinStoreUse::Read(frozen));
                        (join(job, &a, &b), join(job, &c, &d))
                    })
                })
            });
            assert_eq!(worker.join().unwrap(), (1, 0), "the pair joined before the freeze is served, the one after is not");
            assert_eq!(join(job, &c, &d), 1, "the feeding job reads its own store");
            job.join_store = None;
        })
    })
}

/// A stored path is served read either way, through several steps, and after its law moves to another index in the table;
/// the kernel accepts each plan.
#[test]
fn join_store_serves_paths_backwards_through_several_steps_and_moved_laws() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (n, k) = (4, 3);
        let rule = (parse_term("add(sub(add(x, y), -1), z)"), parse_term("add(sub(x, -1), add(y, z))"));
        let other = (parse_term("sub(x, sub(x, y))"), parse_term("y"));
        let pairs = [
            (parse_term("add(add(z, y), sub(x, -1))"), parse_term("add(sub(add(x, y), -1), z)")),
            (parse_term("xor(xor(x, y), z)"), parse_term("xor(z, xor(y, x))")),
        ];
        let served = |job: &mut Job, a: &Term, b: &Term| {
            job.rw.memo = Some(RewriteMemo::new(k));
            let (plan, spent) = job.spent(|job| join_eq(job, n, k, a, b));
            let plan = plan.expect("joined");
            job.rw.memo.take();
            let (p, s) = law_proof(job, n, k, a, b, &plan);
            job.lemmas.ck("stored", &p, &s);
            spent.join.stored
        };
        let before = job.with_mined(vec![rule], |job| {
            job.join_store = Some(JoinStoreUse::Feed(JoinStore::default()));
            for (a, b) in &pairs {
                served(job, a, b);
            }
            let (c, d) = &pairs[1];
            assert!(stored_join(job, *d, *c).expect("stored").1.len() > 2, "the xor pair's path has several steps");
            job.rules().table.join_key.clone()
        });
        job.with_mined(vec![other, rule], |job| {
            let after = &job.rules().table.join_key;
            assert!(before.iter().any(|(law, i)| after.get(law).is_some_and(|j| j != i)), "a law moved");
            for (a, b) in &pairs {
                assert_eq!((served(job, b, a), served(job, a, b)), (1, 1), "served backwards and forwards, the rule moved");
            }
        });
        job.join_store = None;
    })
}

/// A search feeds the store only where the store is read (the memo on, no rule blocked): the miner's proofs run on its main
/// thread at 1 thread and on others otherwise, so a store they fed would depend on the thread count.
#[test]
fn join_store_is_fed_only_where_it_is_read() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let k = 3;
        let rule = (parse_term("add(sub(add(x, y), -1), z)"), parse_term("add(sub(x, -1), add(y, z))"));
        job.with_mined(vec![rule], |job| {
            let (a, b) = (parse_term("add(add(z, y), sub(x, -1))"), parse_term("add(sub(add(x, y), -1), z)"));
            let join = |job: &mut Job, memo: bool| {
                job.rw.memo = memo.then(|| RewriteMemo::new(k));
                let (joined, spent) = job.spent(|job| join_eq(job, 4, k, &a, &b));
                assert!(joined.is_some());
                job.rw.memo.take();
                spent.join.stored
            };
            job.join_store = Some(JoinStoreUse::Feed(JoinStore::default()));
            join(job, false);
            job.blocked.push(rule);
            join(job, true);
            job.blocked.clear();
            assert_eq!(join(job, true), 0, "searched without the memo and while proving: neither fed the store");
            assert_eq!(join(job, true), 1, "searched with the memo: fed");
            job.join_store = None;
        })
    })
}

/// A failed search's examined set is the subterms of the terms it expanded: `join_search` checks it against the nodes
/// `join_walk` visited (`walked`, the old computation) on every traced failed search, here on 300 random pairs equal on
/// random inputs (a term and a few steps of true laws from a pool) under random sets of mined laws of the same pool, which
/// the pair's steps mostly are not in, so most searches fail. A job reusing its search arena and a fresh one agree on each
/// verdict, and a traced search and an untraced one do too.
#[test]
fn a_failed_joins_examined_set_is_the_subterms_of_its_expanded_terms() {
    const POOL: [&str; 12] = [
        "add(x, y) -> add(y, x)", "xor(x, y) -> xor(y, x)", "and(x, y) -> and(y, x)", "or(x, y) -> or(y, x)",
        "add(add(x, y), z) -> add(x, add(y, z))", "xor(xor(x, y), z) -> xor(x, xor(y, z))", "or(x, y) -> add(xor(x, y), and(x, y))",
        "add(x, y) -> add(xor(x, y), add(and(x, y), and(x, y)))", "xor(x, -1) -> sub(-1, x)", "sub(x, y) -> add(x, sub(0, y))",
        "xor(x, y) -> sub(or(x, y), and(x, y))", "and(x, y) -> add(x, sub(0, or(x, xor(y, -1))))",
    ];
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 33) as usize % n
    };
    fn term(next: &mut impl FnMut(usize) -> usize, depth: usize) -> String {
        if depth == 0 || next(4) == 0 {
            return ["x", "y", "z", "-1", "0"][next(5)].into();
        }
        format!("{}({}, {})", ["add", "xor", "and", "or", "sub"][next(5)], term(next, depth - 1), term(next, depth - 1))
    }
    // every term one rewrite by `rule` from `t`, at any place
    fn rewrites(t: Term, rule: &(Term, Term)) -> Vec<Term> {
        let mut out = vec![];
        let mut sub = [None; RULE_VARS];
        if match_pat(&rule.0, &t, &mut sub) {
            out.push(subst_pat(&rule.1, &sub));
        }
        if let Node::Op(o, a, b) = *t.node() {
            out.extend(rewrites(a, rule).into_iter().map(|a| Term::op(o, a, b)));
            out.extend(rewrites(b, rule).into_iter().map(|b| Term::op(o, a, b)));
        }
        out
    }
    let rules: Vec<(Term, Term)> = POOL.iter().map(|r| parse_rules(&format!("{r}\n"))[0]).collect();
    // a fresh job's verdict and trace of the pair under the laws
    let fresh = |a: &Term, b: &Term, mined: &[(Term, Term)], traced: bool| {
        let job = &mut Job::new(Setup::process());
        job.rw.trace = traced.then(Vec::new);
        let met = job.with_mined(mined.to_vec(), |job| join_eq(job, 4, 3, a, b).is_some());
        (met, job.rw.trace.take().map(|v| v.into_iter().map(|(t, _)| t).collect::<std::collections::HashSet<Term>>()))
    };
    let job = &mut Job::new(Setup::process());
    let (mut searched, mut failed, mut met) = (0, 0, 0);
    for _ in 0..20000 {
        if searched == 300 {
            break;
        }
        let a = parse_term(&term(&mut next, 3));
        let mut b = a;
        for _ in 0..1 + next(3) {
            let r = &rules[next(rules.len())];
            let all = rewrites(b, r);
            if !all.is_empty() {
                b = all[next(all.len())];
            }
        }
        if a == b || a.differs_in(&b, 4, 3, 16) {
            continue;
        }
        let mined: Vec<(Term, Term)> = (0..next(4)).map(|_| rules[next(rules.len())]).collect();
        let (verdict, trace) = {
            let before = job.join_cost.searches;
            job.rw.trace = Some(vec![]);
            let v = job.with_mined(mined.clone(), |job| join_eq(job, 4, 3, &a, &b).is_some());
            let trace = job.rw.trace.take().unwrap();
            if job.join_cost.searches == before {
                continue;
            }
            (v, trace.into_iter().map(|(t, _)| t).collect::<std::collections::HashSet<Term>>())
        };
        searched += 1;
        if verdict { met += 1 } else { failed += 1 }
        let (again, again_trace) = fresh(&a, &b, &mined, true);
        assert_eq!(again, verdict, "a fresh job");
        assert!(again_trace.unwrap() == trace, "a fresh job traces the same terms");
        assert_eq!(fresh(&a, &b, &mined, false).0, verdict, "untraced");
    }
    assert_eq!(searched, 300, "pairs enough searched");
    assert!(failed >= 100 && met >= 20, "failed {failed}, met {met}");
}
