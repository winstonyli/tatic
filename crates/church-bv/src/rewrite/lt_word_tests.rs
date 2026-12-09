//! `lt` as a 0/1 word: its value, rules mixing it with words, and machine laws under word operators.
use super::*;

#[test]
fn lt_word_is_the_zero_extended_comparison() {
    tatic_kernel::scoped(|| {
        for (a, b) in [(0u128, 0u128), (3, 5), (5, 3), (7, 7), (0, 15), (15, 0), (8, 9)] {
            let e = app2(ops_for(4)[LT].clone(), lit(4, a), lit(4, b));
            assert_eq!(normalize(&e), normalize(&lit(4, (a < b) as u128)), "lt {a} {b}");
        }
    });
}

#[test]
fn mixed_and_nested_lt_rules_prove_over_every_input() {
    let job = &mut Job::new(Setup::process());
    let rule = |l: &str, r: &str| (parse_term(l), parse_term(r));
    for (l, r) in [
        rule("and(lt(x, y), lt(y, x))", "0"),          // nested
        rule("and(lt(x, y), sub(0, -1))", "lt(x, y)"), // mixed, the left root a word
        rule("lt(x, y)", "and(lt(x, y), sub(0, -1))"), // mixed, the left root lt
    ] {
        assert!(prove_rule(job, 4, 2, &l, &r).is_some(), "{} = {}", l.show(), r.show());
    }
    let wrong = rule("and(lt(x, y), lt(x, z))", "lt(x, y)");
    assert!(prove_rule(job, 4, 3, &wrong.0, &wrong.1).is_none());
}

/// An `lt` operand stepped under `and`: whichever step proves it (the mined rule or the class table, both machine laws
/// through `tree_proof`), the plan's `Cong` needs that law at the word sort.
#[test]
fn a_machine_lt_law_is_used_under_a_word_operator() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let p = parse_term;
        let r = job.with_mined(vec![(p("lt(x, x)"), p("lt(-1, -1)"))], |job| rewrite_law(job, 4, 2, &p("and(lt(x, x), y)"), &p("and(lt(-1, -1), y)")));
        let (pf, s) = r.expect("proved");
        job.lemmas.ck("and(lt(x,x), y) = and(lt(-1,-1), y)", &pf, &s);
    })
}

/// A rule instantiated at an argument with an `lt` inside an `lt`: `Plan::Law` takes the argument's witness from
/// `witnessed`, which must be `GoodBv (lt_word ..)` at every level.
#[test]
fn a_rule_at_a_nested_lt_argument_builds_and_checks() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (p, a) = (parse_term, "lt(lt(x, y), z)");
        let (l, r) = (p(&format!("and({a}, {a})")), p(a));
        let (pf, s) = job.with_mined(vec![(p("and(x, x)"), p("x"))], |job| rewrite_law(job, 4, 3, &l, &r)).expect("proved");
        job.lemmas.ck("and(a, a) = a at a nested lt", &pf, &s);
    })
}


/// A three-variable rule with an `lt` below its root proves at n = 4.
#[test]
fn a_three_variable_nested_lt_rule_proves() {
    let job = &mut Job::new(Setup::process());
    let (l, r) = (parse_term("and(lt(x, y), z)"), parse_term("and(lt(x, y), and(z, sub(0, -1)))"));
    assert!(prove_rule(job, 4, 3, &l, &r).is_some());
}

/// A mined rule from an `lt` root to a word root, used as a rewrite step: the sides' roots differ in kind, so
/// `rewrite_plan` skips its `lt_roots` path, the rule fires as `Plan::Law` at the `lt` root and the law compiles at
/// `bv n`. Without the rule nothing closes it: the machine refuses the mixed pair (`Machine::comparable`).
#[test]
fn a_mined_rule_steps_an_lt_root_to_a_word() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let p = parse_term;
        let (l, r) = (p("lt(and(x, sub(0, -1)), sub(0, -1))"), p("xor(and(x, sub(0, -1)), sub(0, -1))"));
        assert!(rewrite_law(job, 4, 1, &l, &r).is_none(), "proved without the mined rule");
        // the rule over the sides' rewriter normal forms, as the miner states its rules
        let rule = (p("lt(x, or(x, add(x, -1)))"), p("xor(-1, or(x, shl1(-1, 0)))"));
        let (pf, s) = job.with_mined(vec![rule], |job| rewrite_law(job, 4, 1, &l, &r)).expect("proved");
        job.lemmas.ck("lt(and(x,1),1) = xor(and(x,1),1)", &pf, &s);
    })
}
