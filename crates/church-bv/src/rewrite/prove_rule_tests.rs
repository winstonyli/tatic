//! The every-input rule proof: what it proves, its input-bit cap, and the switch that leaves it the only route.
use super::*;

/// A rule no other route proves, with `shr1` beside an `lt` (the lagged carry machine refuses that pair), is proved over
/// every input when it has at most `EVERY_INPUT_BITS` input bits; a false one is not, nor a true one past the cap
/// (docs/tier-cycle/, "At the loops' width, every-input proofs").
#[test]
fn a_rule_past_every_route_is_proved_over_every_input() {
    let job = &mut Job::new(Setup::process());
    let rule = |l: &str, r: &str| (parse_term(l), parse_term(r));
    let k = |(l, r): &(Term, Term)| l.max_var().max(r.max_var()) + 1;
    let shr = rule("lt(shr1(add(x, y), 0), z)", "lt(shr1(add(y, x), 0), z)");
    assert!(prove_rule(job, 4, k(&shr), &shr.0, &shr.1).is_some());
    // no other route proves it: the lagged machine refuses the pair, the add-tree law finds none, and with the routes
    // ablated the every-input proof is what remains
    assert!(crate::Pair::parse(&shr.0, &shr.1, k(&shr)).is_none());
    assert!(add_tree_law(job, 4, k(&shr), &shr.0, &shr.1).is_none());
    let lt = rule("lt(shr1(x, 0), x)", "lt(0, x)");
    assert!(prove_rule(job, 4, k(&lt), &lt.0, &lt.1).is_some());
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "routes".into())]));
    assert!(prove_rule(job, 4, k(&shr), &shr.0, &shr.1).is_some(), "the every-input proof survives the ablation");
    assert!(prove_rule(job, 4, k(&lt), &lt.0, &lt.1).is_some());
    let job = &mut Job::new(Setup::process());
    let wrong = rule("lt(shr1(add(x, y), 0), z)", "lt(shr1(add(y, z), 0), x)");
    assert!(prove_rule(job, 4, k(&wrong), &wrong.0, &wrong.1).is_none());
    let wide = rule("lt(shr1(add(x, y), 0), add(z, u))", "lt(shr1(add(y, x), 0), add(u, z))");
    assert!(prove_rule(job, 4, k(&wide), &wide.0, &wide.1).is_none(), "16 input bits is past the cap");
}

/// `ABLATE=routes` leaves `prove_rule` the every-input proof alone (PARKED "The every-input proof as the only rule
/// prover"): a bitwise rule over 16 input bits, which the case split proves, is then refused, and one over 8 still proves.
#[test]
fn ablating_the_routes_leaves_the_every_input_proof() {
    let rule = |l: &str, r: &str| (parse_term(l), parse_term(r));
    let wide = rule("and(and(x, y), and(z, u))", "and(and(x, z), and(y, u))");
    let narrow = rule("and(x, or(x, y))", "x");
    let job = &mut Job::new(Setup::process());
    assert!(prove_rule(job, 4, 4, &wide.0, &wide.1).is_some());
    let job = &mut Job::new(Setup::with_env(vec![("ABLATE".into(), "routes".into())]));
    assert!(prove_rule(job, 4, 4, &wide.0, &wide.1).is_none());
    assert!(prove_rule(job, 4, 2, &narrow.0, &narrow.1).is_some());
}
