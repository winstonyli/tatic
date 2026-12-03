use super::*;

/// One law per kind of step (assoc and comm, a rule, a constant carry, the carry-encoding search, a collapse, an `lt` root, the
/// bit-0 mask): counting (`Rules::counting`) finds it too without building a plan, and the proving plan's sides are the law's and it
/// compiles to a proof the kernel accepts.
#[test]
fn plans_compile_to_checked_proofs() {
    let job = &mut Job::new(Setup::process());
    tatic_kernel::scoped(|| {
        let (v, z, ones) = (Term::v, Term::ZERO, Term::ONES);
        let op = |o: usize, a: Term, b: Term| Term::op(o, a, b);
        let shr = |a: Term| op(SHR1, a, Term::ZERO);
        let laws = [
            (op(ADD, op(ADD, v(2), v(0)), v(1)), op(ADD, v(1), op(ADD, v(0), v(2)))),
            (op(SHL1, op(AND, v(0), v(1)), z), op(AND, op(SHL1, v(0), z), op(SHL1, v(1), z))),
            (op(ADD, v(0), op(XOR, v(0), ones)), ones),
            (op(SUB, ones, v(1)), op(XOR, v(1), ones)),
            (op(OR, v(0), op(AND, v(0), v(1))), v(0)),
            (op(LT, v(0), op(ADD, v(1), z)), op(LT, v(0), v(1))),
            (shr(op(ADD, v(0), v(0))), shr(op(SUB, op(ADD, v(0), v(0)), ones))),
        ];
        for (l, r) in &laws {
            let k = l.max_var().max(r.max_var()) + 1;
            let plans = [false, true].map(|counting| {
                let rules = job.rules().counting(counting);
                job.with_rules(rules, |job| rewrite_plan(job, 4, k, l, r)).unwrap_or_else(|| panic!("no plan for {} = {} (counting: {counting})", l.show(), r.show()))
            });
            assert!(matches!(*plans[1], Plan::Counting), "counting built a plan for {} = {}", l.show(), r.show());
            let (a, b, _) = Compiler::new(4, k).proof(job, &plans[0]);
            assert!((a, b) == (*l, *r), "{} = {}", l.show(), r.show());
            let (p, s) = law_proof(job, 4, k, l, r, &plans[0]);
            job.lemmas.ck(&format!("{} = {}", l.show(), r.show()), &p, &s);
        }
    })
}
