use super::*;

mod term;
mod values;
mod rules;
mod rewriter;
mod join;
mod plan;
mod laws;

/// The join's trace under `rules`: the terms `join_eq` recorded (`Fired::Join`) and whether it met.
fn join_trace(job: &mut Job, a: &str, b: &str, rules: &str) -> (bool, Trace) {
    job.rw.trace = Some(vec![]);
    let met = job.with_mined(parse_rules(rules), |job| join_eq(job, 4, 3, &parse_term(a), &parse_term(b)).is_some());
    (met, Trace::new(job.rw.trace.take().unwrap()))
}

/// Sample terms in no particular order (leaves, every operator, shared and permuted subterms).
const PIN_SOURCE: [&str; 38] = [
    "add(x, add(y, z))", "x", "and(add(x, y), -1)", "-1", "add(y, x)", "q", "xor(x, -1)", "0", "add(x, y)",
    "add(add(x, y), z)", "add(x, x)", "and(x, y)", "or(x, 0)", "sub(-1, x)", "lt(x, y)", "shl1(x, x)", "shr1(y, y)",
    "add(add(x, y), y)", "add(add(x, z), y)", "and(add(x, y), 0)", "xor(and(x, y), or(x, y))", "xor(and(x, y), or(y, x))",
    "or(and(x, y), and(x, z))", "sub(add(x, y), y)", "sub(x, sub(x, y))", "lt(sub(x, y), 0)", "shl1(add(x, y), x)",
    "add(shl1(x, x), 0)", "add(0, x)", "add(-1, x)", "add(u, v)", "add(w, p)", "and(-1, 0)", "y",
    "xor(xor(x, y), xor(z, u))", "xor(xor(x, y), xor(z, v))", "add(add(add(x, y), z), u)", "add(x, add(y, add(z, u)))",
];
