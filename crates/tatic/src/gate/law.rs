//! The gate's second proof: a law. A law is a closed pair of word functions (`spec_check::Laws`), and this file is the
//! one place that adds one to a `Laws`, after the kernel has checked it at width 64. It states the law itself, from
//! the pair alone, hands the statement to an untrusted prover, re-proves the prover's lemmas into a table of its own
//! and checks the proof against its own statement under that table. Nothing the prover returns is trusted: a lemma
//! with no proof, a proof of another statement or a run past the cap adds nothing.
//!
//! Trusted here, and unproved:
//! - the statement builder (`statement`): that a body read as the rows' circuits, `lit(64, v)` and the bound words is
//!   what `eval` computes for it on `Int`s. It rests, as the fold step does, on the operator table, which
//!   `crates/tatic/src/jit/op_table_tests.rs` holds to wasmtime and to the rows' circuits on samples, and reads an
//!   operator as the row `PrimOp::row` names, which the gate's source reading also takes;
//! - the totality test (`partial`): `div` and `mod` have a domain, and their circuits are total where `eval` fails,
//!   so the kernel would accept `(sub (div x y) (div x y)) = 0`; a pair with a partial operator is refused;
//! - that every `Int` is a good word: the law has `GoodBv` premises, and nothing in the kernel ties an `i64` to them
//!   (`lit(64, v)` is good by construction for every `v`).
//!
//! There is no rule for any particular operator: a law whose two spellings the kernel cannot convert (one that shifts
//! a bare variable, where church-bv rewires bits and the row is a barrel shifter: the cause is inferred, not tested) does not check and gives no law.

use hashbrown::HashMap;
use tatic_kernel::{app, app2, def_eq, id, pi, scoped, var, within_work, work, Expr, Postulates};
use tatic_wasm::encoding::{bv_ty, constant_n, dom_true, good_bv, lit, Cx};
use tatic_wasm::machine::Machine;

use crate::lang::term::{Hash, Term, TermStore};
use crate::verify::spec_check::Laws;

/// The width a law is stated and checked at.
const N: usize = 64;

/// The most kernel work (`tatic_kernel::work`) the gate spends checking one law, its lemma table's replay included,
/// before it refuses it: a cap of its own, apart from `MAX_GATE_WORK`. The rule: the larger of `1 << 22` and the
/// smallest power of two at least twice the largest work among the laws the stage must accept (`MUST_ACCEPT` and the
/// `lt_u` row of this module's tests). Run 2026-12-27-v17-law-costs (`docs/runs/2026-12-27/v17_law_costs.txt`): the
/// largest is the adder identity, `(add (xor x y) (shl (and x y) 1)) = (add x y)`, at 1,975,608, so the floor stands.
pub const MAX_LAW_WORK: u64 = 1 << 22;

/// Why a pair is not a law. Nothing is added to the `Laws` on any of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LawRefusal {
    /// The pair has not the shape of a law (`Laws::law_shape`'s reason), or its lhs is held with another rhs.
    Shape(&'static str),
    /// A body holds an operator with a domain (the row's name): its circuit is total where `eval` fails.
    Partial(&'static str),
    /// The prover gave no proof.
    NoProof,
    /// The kernel refused the proof, or a lemma of its table (then `lemma i: why`).
    Kernel(String),
    /// The checks did more work than the cap.
    OverWork,
}

// holds no `Expr`, so it leaves a `scoped` region as it is
impl tatic_kernel::Escape for LawRefusal {
    fn escape(self) -> Self {
        self
    }
}

/// Adds the pair `(lhs, rhs)` of `store` to `laws` if the kernel accepts it as a law, and answers the kernel work of
/// the checks. `prover` is given the statement and returns a closed proof of it and its lemma table in order, each
/// lemma a statement with its proof (`None`: none given). A run that does more than `MAX_LAW_WORK` kernel work on the
/// checks stops there and is refused.
pub fn prove_law(
    laws: &mut Laws,
    store: &TermStore,
    lhs: Hash,
    rhs: Hash,
    prover: impl FnOnce(&Expr) -> Option<(Expr, Vec<(Expr, Option<Expr>)>)>,
) -> Result<u64, LawRefusal> {
    prove_law_within(MAX_LAW_WORK, laws, store, lhs, rhs, prover)
}

/// `prove_law` with the work cap `budget` (the cost run and the lowered-cap test take another). In order: the shape;
/// the totality of every operator, before the prover is called; the statement; the prover, which runs on this thread,
/// in the same region as the checks (so its terms live until them) and, like the two steps before it, outside the
/// cap; then, under the cap, each
/// lemma proved in order into a fresh table (`Postulates::prove`, never `push`) and the proof checked against the
/// statement under that table. Only then is the pair added.
pub fn prove_law_within(
    budget: u64,
    laws: &mut Laws,
    store: &TermStore,
    lhs: Hash,
    rhs: Hash,
    prover: impl FnOnce(&Expr) -> Option<(Expr, Vec<(Expr, Option<Expr>)>)>,
) -> Result<u64, LawRefusal> {
    let k = Laws::law_shape(store, lhs, rhs).map_err(LawRefusal::Shape)?;
    let spent = scoped(|| {
        let (l, r) = (body(store, lhs, k), body(store, rhs, k));
        if let Some(name) = partial(store, l).or_else(|| partial(store, r)) {
            return Err(LawRefusal::Partial(name));
        }
        let statement = statement(store, l, r, k);
        let Some((proof, lemmas)) = prover(&statement) else {
            return Err(LawRefusal::NoProof);
        };
        let before = work();
        within_work(budget, || {
            let mut table = Postulates::new();
            for (i, (lemma, proof)) in lemmas.into_iter().enumerate() {
                let refused = |why: String| LawRefusal::Kernel(format!("lemma {i}: {why}"));
                let proof = proof.ok_or_else(|| refused("no proof".into()))?;
                // `prove` checks the proof against the statement, which first asks that the statement is a type, and
                // pushes only then: an untrusted entry is refused, never a panic.
                table.prove(lemma, proof).map_err(refused)?;
            }
            table.check(&proof, &statement).map_err(LawRefusal::Kernel)?;
            Ok(work() - before)
        })
        .unwrap_or(Err(LawRefusal::OverWork))
    })?;
    laws.add_checked_law(store, lhs, rhs).map_err(LawRefusal::Shape)?;
    Ok(spent)
}

/// `t` without its `k` leading lambdas (`Laws::law_shape` counted them).
fn body(store: &TermStore, mut t: Hash, k: usize) -> Hash {
    for _ in 0..k {
        let &Term::Abs(b) = store.resolve(t) else { unreachable!("a law's side has k leading lambdas") };
        t = b;
    }
    t
}

/// The name of an operator of `t` that is not total, if it has one. A row is total when its domain circuit converts
/// to the constant-true one at the law's width.
fn partial(store: &TermStore, t: Hash) -> Option<&'static str> {
    let (mut seen, mut stack) = (hashbrown::HashSet::new(), vec![t]);
    while let Some(u) = stack.pop() {
        if !seen.insert(u) {
            continue;
        }
        if let &Term::Prim(op, ..) = store.resolve(u) {
            let row = op.row();
            if !def_eq(&constant_n(row.dom.circuit, N), &constant_n(dom_true, N)) {
                return Some(row.name);
            }
        }
        stack.extend(store.resolve(u).subterms().map(|(c, _)| c));
    }
    None
}

/// `Pi x1 .. xk : Bv_64. GoodBv x1 -> .. -> GoodBv xk -> Id(Bv_64, [l], [r])`, the `xi` the law's binders, outermost
/// first. `[t]` reads an operator as its row's circuit, a literal `v` as `lit(64, v)` and the body's `Var(i)` as the
/// word `var(k + i)`, past the `k` premises.
fn statement(store: &TermStore, l: Hash, r: Hash, k: usize) -> Expr {
    let machine = Machine { n: N, fw: 0, table: tatic_wasm::wasm::table() };
    let mut memo = HashMap::new();
    let bv = bv_ty(N);
    let mut stmt = id(bv, word(store, l, k, &machine, &mut memo), word(store, r, k, &machine, &mut memo));
    for _ in 0..k {
        stmt = pi(app(good_bv(N), var(k as u32 - 1)), stmt);
    }
    for _ in 0..k {
        stmt = pi(bv, stmt);
    }
    stmt
}

/// `[t]` of `statement`, under the `k` words and their `k` premises.
fn word(store: &TermStore, t: Hash, k: usize, machine: &Machine, memo: &mut HashMap<Hash, Expr>) -> Expr {
    if let Some(&e) = memo.get(&t) {
        return e;
    }
    let e = match *store.resolve(t) {
        Term::Var(i) => var(k as u32 + i),
        Term::Lit(v) => lit(N, u128::from(v as u64)),
        Term::Prim(op, a, b) => {
            let (a, b) = (word(store, a, k, machine, memo), word(store, b, k, machine, memo));
            app2((op.row().meaning)(&mut Cx::default(), machine, 0), a, b)
        }
        _ => unreachable!("a law's body holds only operators, variables and literals"),
    };
    memo.insert(t, e);
    e
}

#[cfg(test)]
mod tests;
