use crate::testing::op;
use super::*;
use crate::jit::ir::fixtures::{factorial, twice, twice_inc};
use crate::lang::term::PrimOp;

fn roundtrips(m: &Module, h: Hash) -> bool {
    decompile(m, &mut TermStore::new()) == Some(h)
}

#[test]
fn each_fixture_decompiles_to_its_source_term() {
    for (_, h, m) in [factorial(), twice(), twice_inc()] {
        assert!(roundtrips(&m, h));
    }
}

/// The module the pipeline compiles for a corpus term, and the term it was built from: the call as `compile_specialised`
/// compiled it, `applied(h, n)` at the count `h` writes or its specialised or expanded form.
fn pipeline_module(name: &str, s: TermStore, h: Hash) -> (TermStore, Hash, Module) {
    let n = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
    let c = crate::jit::compile::compile_specialised(&s, h, n, &crate::verify::spec_check::Laws::default()).unwrap_or_else(|| panic!("{name} compiles"));
    let (s, h) = c.term;
    let m = crate::jit::compile::build(&s, h).unwrap_or_else(|why| panic!("{name} builds: {why}")).0;
    (s, h, m)
}

/// The modules of a corpus term to mutate, each with the hash it decompiles to: the one the pipeline installs and,
/// where specialisation changed the term, the source's own, which keeps the closures the specialiser removes.
fn mutation_subjects(name: &'static str, s: TermStore, h: Hash) -> Vec<(&'static str, Hash, Module)> {
    let own = crate::jit::compile::build(&s, h).ok().map(|b| (name, h, b.0));
    let (_, installed, m) = pipeline_module(name, s, h);
    std::iter::once((name, installed, m)).chain(own.filter(|o| o.1 != installed)).collect()
}

#[test]
fn every_built_corpus_module_decompiles_to_its_source_hash() {
    // No false alarms on the real corpus: a correct compilation must
    // always pass the gate.
    for (name, s, h) in crate::support::samples::corpus() {
        let (_, h, m) = pipeline_module(name, s, h);
        assert!(roundtrips(&m, h), "{name} does not decompile to its source hash");
    }
}

#[test]
fn a_dangling_reference_decompiles_to_nothing() {
    let (_, _, mut m) = twice_inc();
    m.entry.body = Node::MakeClosure { f: 9, env: vec![] };
    assert_eq!(decompile(&m, &mut TermStore::new()), None);
    m.entry.body = Node::Read(Read::Param(0)); // entry arity is 0
    assert_eq!(decompile(&m, &mut TermStore::new()), None);
    m.entry.body = Node::SelfCall { args: vec![] }; // entry is not recursive
    assert_eq!(decompile(&m, &mut TermStore::new()), None);
}

#[test]
fn an_environment_slot_resolves_through_the_building_sites_environment() {
    // \x. (\y. x - y) 5, with x captured in slot 0 of $c0.
    let mut s = TermStore::new();
    let x_inner = s.var(1);
    let y = s.var(0);
    let body = s.prim(op("sub"), x_inner, y);
    let lam = s.abs(body);
    let five = s.lit(5);
    let call = s.app(lam, five);
    let h = s.abs(call);
    let m = Module {
        entry: Func { arity: 1, is_rec: false, env_len: 0, body: Node::CallKnown { f: 0, env: vec![Read::Param(0)], args: vec![Node::Lit(5)] } },
        combinators: vec![Func {
            arity: 1,
            is_rec: false,
            env_len: 1,
            body: Node::Arith(op("sub"), Box::new(Node::Read(Read::Env(0))), Box::new(Node::Read(Read::Param(0)))),
        }],
    };
    assert!(roundtrips(&m, h));
}

#[test]
fn an_environment_slot_in_a_recursive_combinator_is_offset_past_its_self_binder() {
    // \x. (rec g n. if n <= 0 then x else g (n - 1)) 3, with x captured
    // in slot 0 of a *recursive* $c0. Inside `rec g n`'s own scope:
    // n = Var(0) (nearest), g = Var(1) (Rec's self binder), x = Var(2)
    // (captured from the outer \x). This is the shape
    // `an_environment_slot_resolves_through_the_building_sites_environment`
    // doesn't cover: there, $c0 is not recursive, so the `+
    // u32::from(f.is_rec)` term in `var`'s `Read::Env` arm is always 0.
    let mut s = TermStore::new();
    let n = s.var(0);
    let g = s.var(1);
    let x = s.var(2);
    let zero = s.lit(0);
    let cond = s.prim(op("le"), n, zero);
    let one = s.lit(1);
    let n_minus_1 = s.prim(op("sub"), n, one);
    let g_call = s.app(g, n_minus_1);
    let body = s.if_(cond, x, g_call);
    let abs_n = s.abs(body);
    let rec_g = s.rec(abs_n);
    let three = s.lit(3);
    let applied = s.app(rec_g, three);
    let h = s.abs(applied);
    let m = Module {
        entry: Func { arity: 1, is_rec: false, env_len: 0, body: Node::CallKnown { f: 0, env: vec![Read::Param(0)], args: vec![Node::Lit(3)] } },
        combinators: vec![Func {
            arity: 1,
            is_rec: true,
            env_len: 1,
            body: Node::If {
                cond: Box::new(Node::Arith(op("le"), Box::new(Node::Read(Read::Param(0))), Box::new(Node::Lit(0)))),
                then: Box::new(Node::Read(Read::Env(0))),
                els: Box::new(Node::SelfCall {
                    args: vec![Node::Arith(op("sub"), Box::new(Node::Read(Read::Param(0))), Box::new(Node::Lit(1)))],
                }),
            },
        }],
    };
    assert!(roundtrips(&m, h));
    // The fixture is real: it is exactly what `compile::build` produces
    // for this source term, not just a module the decompiler happens to
    // accept.
    assert_eq!(crate::jit::compile::build(&s, h).ok().map(|r| r.0), Some(m));
}

#[test]
fn the_decompiler_imports_nothing_from_the_compiler() {
    // The whole point of the check is that a bug in `compile.rs`'s or
    // `lower_wat.rs`'s helpers cannot be mirrored here. Only the code
    // above `mod tests` is scanned, so `crate::jit::compile::build` --
    // allowed here, in tests only, as the thing under test -- doesn't
    // trip it. `decompile` itself contains "compile" as a substring but
    // is a single token, so it's fine.
    crate::testing::independence::assert_independent("decompile.rs", include_str!("../decompile.rs"), &["compile", "lower_wat"], &["jit::ir", "lang::term"]);
}

use crate::jit::ir::check;
use hashbrown::HashSet;

const KINDS: [&str; 11] = [
    "swap arguments 0,1",
    "swap arguments 1,2",
    "swap environment slots",
    "swap branches",
    "shift a read up",
    "shift a read down",
    "shift an environment entry up",
    "shift an environment entry down",
    "change an operator",
    "retarget a combinator up",
    "retarget a combinator down",
];

fn next_arith(op: PrimOp) -> PrimOp {
    match op.name() {
        "add" => crate::testing::op("sub"),
        "sub" => crate::testing::op("mul"),
        "mul" => crate::testing::op("div"),
        "div" => crate::testing::op("mod"),
        "mod" => crate::testing::op("add"),
        _ => op,
    }
}

fn next_cmp(op: PrimOp) -> PrimOp {
    match op.name() {
        "lt" => crate::testing::op("le"),
        "le" => crate::testing::op("eq"),
        "eq" => crate::testing::op("lt"),
        _ => op,
    }
}

fn swap_adjacent<T: PartialEq>(v: &mut [T], i: usize) -> bool {
    if i + 1 < v.len() && v[i] != v[i + 1] {
        v.swap(i, i + 1);
        true
    } else {
        false
    }
}

fn shift(r: &mut Read, up: bool) -> bool {
    let k = match r {
        Read::Param(k) | Read::Env(k) => k,
    };
    if up {
        *k += 1;
        true
    } else if *k > 0 {
        *k -= 1;
        true
    } else {
        false
    }
}

/// Moves index `i` to a neighbouring combinator that exists and is
/// *different*. Retargeting to a structurally identical combinator
/// would not change the meaning, so it is not a mutation.
fn retarget(i: &mut usize, up: bool, combinators: &[Func]) -> bool {
    let j = if up { *i + 1 } else if *i > 0 { *i - 1 } else { return false };
    if j >= combinators.len() || combinators[j] == combinators[*i] {
        return false;
    }
    *i = j;
    true
}

/// Whether `a` and `b` are the same node once every combinator index is read as its combinator: each lambda
/// occurrence is its own combinator (stage 2), so two equal ones in the arms of an `If`, made or called, are two
/// positions that mean the same, and exchanging them is no mutation.
fn same_value(a: &Node, b: &Node, combinators: &[Func]) -> bool {
    fn canon(n: &mut Node, combinators: &[Func]) {
        if let Node::MakeClosure { f, .. } | Node::CallKnown { f, .. } = n {
            *f = combinators.iter().position(|c| *c == combinators[*f]).expect("a combinator equals itself");
        }
        n.children_mut().into_iter().for_each(|c| canon(c, combinators));
    }
    let (mut a, mut b) = (a.clone(), b.clone());
    canon(&mut a, combinators);
    canon(&mut b, combinators);
    a == b
}

/// Applies mutation `variant` (an index into `KINDS`) to `n`. Returns
/// whether it applied and changed something.
fn mutate(n: &mut Node, variant: usize, combinators: &[Func]) -> bool {
    fn args(n: &mut Node) -> Option<&mut Vec<Node>> {
        match n {
            Node::SelfCall { args, .. } | Node::CallKnown { args, .. } | Node::CallUnknown { args, .. } => Some(args),
            _ => None,
        }
    }
    fn env(n: &mut Node) -> Option<&mut Vec<Read>> {
        match n {
            Node::CallKnown { env, .. } | Node::MakeClosure { env, .. } => Some(env),
            _ => None,
        }
    }
    match variant {
        0 | 1 => args(n).is_some_and(|a| swap_adjacent(a, variant)),
        2 => env(n).is_some_and(|e| swap_adjacent(e, 0)),
        3 => match n {
            Node::If { then, els, .. } if !same_value(then, els, combinators) => {
                std::mem::swap(then, els);
                true
            }
            _ => false,
        },
        4 | 5 => match n {
            Node::Read(r) => shift(r, variant == 4),
            _ => false,
        },
        // Slot 0 is always the capturing scope's highest-indexed
        // variable (see the corpus note in task-3-report.md), so
        // shifting it *up* never has headroom. Slot 0 shifting *down*
        // (variant 7) still exercises the "down" direction fine; the
        // "up" direction (variant 6) instead shifts the *last* slot,
        // which has headroom whenever the environment holds more than
        // one distinct free variable.
        6 => env(n).and_then(|e| e.last_mut()).is_some_and(|r| shift(r, true)),
        7 => env(n).and_then(|e| e.first_mut()).is_some_and(|r| shift(r, false)),
        8 => match n {
            Node::Arith(op, ..) => {
                *op = if matches!(op.name(), "lt" | "le" | "eq") { next_cmp(*op) } else { next_arith(*op) };
                true
            }
            _ => false,
        },
        9 | 10 => match n {
            Node::CallKnown { f, .. } | Node::MakeClosure { f, .. } => retarget(f, variant == 9, combinators),
            _ => false,
        },
        _ => false,
    }
}

fn preorder_len(n: &Node) -> usize {
    1 + n.children().into_iter().map(preorder_len).sum::<usize>()
}

/// The `k`-th node of `n` in preorder (`k` counts down to 0).
fn nth_mut<'a>(n: &'a mut Node, k: &mut usize) -> Option<&'a mut Node> {
    if *k == 0 {
        return Some(n);
    }
    *k -= 1;
    for c in n.children_mut() {
        if let Some(found) = nth_mut(c, k) {
            return Some(found);
        }
    }
    None
}

#[test]
fn every_single_point_mutation_of_a_built_module_is_rejected() {
    // For every real module, every node, and every mutation kind that
    // applies and leaves the module well-formed (so `lower` would accept
    // it), the mutant must NOT decompile to the source hash. If one did,
    // the gate would accept a module that means something else.
    let mut applied = 0usize;
    let mut kinds_seen = HashSet::new();
    for (name, h, m) in crate::support::samples::corpus().into_iter().flat_map(|(name, s, h)| mutation_subjects(name, s, h)) {
        for fi in 0..m.funcs().count() {
            let nodes = preorder_len(&m.funcs().nth(fi).unwrap().body);
            for k in 0..nodes {
                for (variant, kind) in KINDS.iter().enumerate() {
                    let mut mutant = m.clone();
                    let changed = {
                        let mut fs = mutant.funcs_mut();
                        let mut kk = k;
                        let node = nth_mut(&mut fs[fi].body, &mut kk).unwrap();
                        mutate(node, variant, &m.combinators)
                    };
                    if !changed || mutant == m || check(&mutant).is_err() {
                        continue;
                    }
                    applied += 1;
                    kinds_seen.insert(*kind);
                    assert_ne!(
                        decompile(&mutant, &mut TermStore::new()),
                        Some(h),
                        "{name}: `{kind}` at node {k} of function {fi} still decompiles to the source hash"
                    );
                }
            }
        }
    }
    // Not vacuous: many mutants were actually tried, of every kind.
    assert!(applied >= 190, "only {applied} well-formed mutants were tried");
    for kind in KINDS {
        assert!(kinds_seen.contains(kind), "no well-formed mutant of kind `{kind}` was produced");
    }
}
