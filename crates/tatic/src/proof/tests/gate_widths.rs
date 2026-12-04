//! The gate's own closure width check (`proof/gate/widths.rs`): a flat module of closures of two widths is `Accepted` when
//! its flows keep the widths apart, and `NotCovered` for each way a call could reach a closure of another width. The
//! refusals are tested against the gate with `compile::build_unchecked`'s IR lowered, so the gate cannot lean on
//! `compile::build`'s own decline (`ir::Module::flow_widths_agree`), which these modules would not get past.

use tatic_wasm::machine::Ins;

use super::gate::{gate_big, lowered_with, rewrite_code};
use crate::testing::ins_mutate::table_index;
use crate::jit::compile::{build, build_unchecked};
use crate::jit::JitEngine;
use crate::lang::term::{Hash, TermStore};
use crate::proof::gate::widths::closures;
use crate::proof::gate::Verdict;
use crate::support::samples::source;

/// Two closure values of different arity, each called only at its own: flat, not unary, and every flow keeps one width.
const TWO_WIDTHS: &str = "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (add (f x) (g x 2)))))";

/// A known call returns an arity-2 closure and the call passes both its arguments, beside an arity-1 closure.
const RETURNED_AT_ITS_WIDTH: &str =
    "(lam (x) (let (f (lam (a) (add a 1))) (add (f x) ((lam (a) (if (lt 0 a) (lam (b c) (add b c)) (lam (b c) (sub b c)))) x 3 4))))";

/// Each way a call reaches a closure of another width, in a module that is not unary (it has a closure of arity 2).
const CROSSED: &[(&str, &str)] = &[
    (
        "a partial application of a two-argument closure",
        "(lam (x) (let (f (lam (a b) (add a b))) (let (g (lam (a) (add a 1))) (add (g x) (let (h (f x)) (h 2))))))",
    ),
    (
        "an over-application of a one-argument closure",
        "(lam (x) (let (g (lam (a b) (add a b))) (let (f (lam (a) (if (lt 0 a) (lam (b) (add b 1)) (lam (b) (sub b 1))))) (add (g x 1) (f x 2)))))",
    ),
    (
        "an `if` between closures of two arities, then called",
        "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (let (h (if (lt 0 x) f g)) (h x)))))",
    ),
    (
        "closures of two arities passed through an unknown call",
        "(lam (x) (let (id (lam (c) c)) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (add (let (h (id f)) (h x)) (let (k (id g)) (k x 2)))))))",
    ),
    (
        "a closure returned from a known call and over-applied by one argument too few",
        "(lam (x) (let (f (lam (a) (add a 1))) (add (f x) ((lam (a) (if (lt 0 a) (lam (b c) (add b c)) (lam (b c) (sub b c)))) x 3))))",
    ),
    (
        "a closure captured by another and called there at another width",
        "(lam (x) (let (g (lam (a b) (add a b))) (let (h (lam (y) (g y))) (h x))))",
    ),
];

/// The registry of a lowered module and the entry's term, as the gate takes them.
fn sources_of(sources: &[Option<Hash>], entry: Hash) -> Vec<Option<Hash>> {
    sources.iter().cloned().chain([Some(entry)]).collect()
}

#[test]
fn a_flat_module_of_two_widths_whose_flows_keep_them_apart_is_accepted_and_installed() {
    for (name, src) in [("two widths", TWO_WIDTHS), ("a closure returned at its width", RETURNED_AT_ITS_WIDTH)] {
        let (s, h, frag) = lowered_with(src, build);
        let shown = format!("{:?}", frag.module);
        let widths: std::collections::BTreeSet<usize> =
            frag.records().iter().flatten().filter(|r| r.env == tatic_wasm::machine::EnvAccess::Pointer).map(|r| r.width).collect();
        assert!(widths.len() >= 2, "{name}: closures of one width in {shown}");
        let v = gate_big(s, h, frag);
        assert_eq!(v, Verdict::Accepted, "{name}: {shown}");
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let mut jit = JitEngine::new();
        for n in [-3i64, 0, 5, 1000] {
            assert_eq!(jit.apply(&s, h, &[n]), crate::lang::eval::apply_term(&s, h, &[n]), "{name} at {n}");
        }
        assert_eq!(jit.stats.compiled, 1, "{name}: {:?}", jit.stats);
    }
}

#[test]
fn every_way_a_call_reaches_a_closure_of_another_width_is_not_covered() {
    for (what, src) in CROSSED {
        let (s, h, frag) = lowered_with(src, build_unchecked);
        let mut probe = TermStore::new();
        let ph = source(&mut probe, src);
        assert!(build(&probe, ph).is_none(), "{what}: `compile::build` accepts it, so it is not a case the gate must refuse itself");
        let shown = format!("{:?}", frag.module);
        let sources = frag.sources();
        assert!(closures(&s, &sources, &|x| sources.iter().position(|t| *t == Some(x))).is_none(), "{what}: the check shows it safe");
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::NotCovered(m) if m.contains("outside what the source reading takes")), "{what}: {v:?} for {shown}");
    }
}

/// A call whose table is swapped in the accepted module's code reaches the wrong width's set (or a table past the list): the gate refuses it.
#[test]
fn a_call_with_its_width_swapped_in_an_accepted_module_is_not_accepted() {
    let mut swapped = 0;
    for src in [TWO_WIDTHS, RETURNED_AT_ITS_WIDTH] {
        for (from, to) in [(0usize, 1usize), (1, 0), (0, 2)] {
            let (s, h, frag) = lowered_with(src, build);
            let shown = format!("{:?}", frag.module);
            let hit = std::cell::Cell::new(false);
            let bad = rewrite_code(frag, &|code| {
                if let Some(i) = code.iter().position(|i| *i == Ins::CallIndirect(from)) {
                    code[i] = Ins::CallIndirect(to);
                    hit.set(true);
                }
            });
            if !hit.get() {
                continue;
            }
            swapped += 1;
            let v = gate_big(s, h, bad);
            assert!(matches!(v, Verdict::Rejected(..) | Verdict::NotCovered(_)), "{from} -> {to}: {v:?} for {shown}");
        }
    }
    assert!(swapped >= 2, "only {swapped} calls swapped");
}

/// A table of a fragment is untrusted data: a width no stack can hold is `Rejected(Shape)`, not an overflow or an
/// allocation the size of the number.
#[test]
fn a_table_of_an_absurd_width_is_rejected() {
    for width in [usize::MAX, usize::MAX - 1, 1 << 60] {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, build);
        frag.tables[0].width = width;
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(crate::proof::gate::Layer::Shape, _)), "width {width}: {v:?}");
    }
}

/// A table that is not the set of the module's `Pointer` records of its width is `Rejected(Pairing)`: a member dropped,
/// members swapped between the two tables, and a `Pointer` record whose width moved to the other table's (records are
/// indexed by position, entry last, so a record cannot be added without renumbering them). The swap is the case only the
/// table check catches: the others also differ in the per-owner callee comparison.
#[test]
fn a_dropped_table_member_is_rejected() {
    use crate::jit::compile::Item;
    use crate::proof::gate::Layer;
    use tatic_wasm::machine::EnvAccess;
    let mut tried = 0;
    for src in [TWO_WIDTHS, RETURNED_AT_ITS_WIDTH] {
        let base = || lowered_with(src, build);
        let (_, _, frag) = base();
        let shown = format!("{:?} {:?}", frag.tables, frag.module);
        let (lo, hi) = (table_index(&frag, 2), table_index(&frag, 3));
        assert!(frag.tables.iter().all(|d| !d.members.is_empty()), "an empty table in {shown}");
        let mut cases: Vec<(&str, Box<dyn Fn(&mut crate::jit::compile::CompiledFragment)>)> = vec![
            ("a member dropped", Box::new(move |f| {
                f.tables[hi].members.pop();
            })),
            ("members swapped", Box::new(move |f| {
                let (a, b) = (f.tables[lo].members.clone(), f.tables[hi].members.clone());
                (f.tables[lo].members, f.tables[hi].members) = (b, a);
            })),
        ];
        cases.push(("a record of another width", Box::new(move |f| {
            let entry = f
                .module
                .iter_mut()
                .find_map(|i| match i {
                    Item::Func { entry, .. } if entry.env == EnvAccess::Pointer && entry.width == 2 => Some(entry),
                    _ => None,
                })
                .expect("a Pointer record of width 2");
            entry.width = 3;
        })));
        for (what, mutate) in cases {
            let (s, h, mut frag) = base();
            mutate(&mut frag);
            tried += 1;
            let v = gate_big(s, h, frag);
            assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{what}: {v:?} for {shown}");
        }
    }
    assert_eq!(tried, 6);
}

/// Two tables of one width are `Rejected(Pairing)`: the statement's dispatch reads the first table of a call's width
/// while the machine's reads the table the call names, so the gate admits one table per width.
#[test]
fn two_tables_of_one_width_are_rejected() {
    use crate::proof::gate::Layer;
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, build);
    let again = frag.tables[0].clone();
    frag.tables.push(again);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "{v:?}");
}

/// The gate's term-level check and the IR's (`ir::Module::flow_widths_agree`) are two readings of one rule: on every
/// off-sample probe and census term they give the same answer, and the same unary reading.
#[test]
fn the_term_level_check_agrees_with_the_irs_flow_rule() {
    let mut seen = 0;
    let probes = crate::jit::flow_probe_tests::SHAPES.iter().map(|(name, src)| {
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, src).unwrap_or_else(|e| panic!("{name}: {e}"));
        (name.to_string(), s, h)
    });
    let census = super::baseline::census().into_iter().map(|(name, s, h)| (name.to_string(), s, h));
    for (name, s, h) in probes.chain(census) {
        let Some((m, sources)) = build_unchecked(&s, h) else { continue };
        let sources = sources_of(&sources, h);
        let got = closures(&s, &sources, &|x| sources.iter().position(|t| *t == Some(x)));
        assert_eq!(got.is_some(), m.flow_widths_agree(), "{name}: the gate's check and the IR's differ");
        if let Some(c) = got {
            assert_eq!(c.nest, m.unary(), "{name}: the gate reads the calls nested when the IR does not, or the reverse");
        }
        seen += 1;
    }
    assert!(seen > 50, "only {seen} terms compared");
}

/// The check is the gate's own: it names none of the builder, the lowering or the IR's flow (`testing/independence.rs`).
#[test]
fn the_width_check_shares_no_code_with_the_builder() {
    crate::testing::independence::assert_independent(
        "gate/widths.rs",
        include_str!("../gate/widths.rs"),
        &["compile", "lower_wat", "ir", "Flow", "flow_widths_agree", "used_as_bare_value", "unary"],
        &["jit::shape", "lang::term", "closure_width"],
    );
}

/// A lambda the term uses as a value must have a `Pointer` record, or it is not in the dynamic set of its width and a call
/// that reaches it answers `z` on both sides. A capturing arity-1 closure has the same width either way (`width_check`
/// passes), so only this check sees the record made `Direct`.
#[test]
fn a_closure_value_whose_record_is_not_a_pointer_record_is_rejected() {
    use crate::jit::compile::Item;
    use tatic_wasm::machine::EnvAccess;
    let (s, h, mut frag) = lowered_with("(lam (x) (let (f (lam (a) (add a x))) (f 1)))", build);
    let shown = format!("{:?}", frag.module);
    let mut hit = false;
    for item in &mut frag.module {
        if let Item::Func { entry, .. } = item
            && entry.env == EnvAccess::Pointer
        {
            entry.env = EnvAccess::Direct;
            hit = true;
        }
    }
    assert!(hit, "no Pointer record in {shown}");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(crate::proof::gate::Layer::Pairing, m) if m.contains("not a Pointer record")), "{v:?} for {shown}");
}

/// A doubling term (`t = t + t`, `DEPTH` times, over a closure call) is a small hash-consed DAG and an exponentially large
/// tree. The check walks the tree, so it is charged per step and gives up past its budget (`NotCovered`) rather than run
/// for exponential time.
#[test]
fn a_doubling_term_exhausts_the_checks_walk_budget_instead_of_running_exponentially() {
    use crate::lang::term::PrimOp;
    const DEPTH: usize = 19;
    let mut s = TermStore::new();
    // `\x. (\f. t_DEPTH) (\a. a + 1)`, with t_0 = f x (f is Var 0, x is Var 1 under `\f`) and t_{i+1} = t_i + t_i.
    let (f, x) = (s.var(0), s.var(1));
    let mut t = s.app(f, x);
    for _ in 0..DEPTH {
        t = s.prim(PrimOp::Add, t, t);
    }
    let (a, one) = (s.var(0), s.lit(1));
    let inc_body = s.prim(PrimOp::Add, a, one);
    let inc = s.abs(inc_body);
    let with_f = s.abs(t);
    let call = s.app(with_f, inc);
    let h = s.abs(call);
    let (_m, mut sources) = build_unchecked(&s, h).expect("builds");
    sources.push(Some(h));
    let got = closures(&s, &sources, &|x| sources.iter().position(|t| *t == Some(x)));
    assert!(got.is_none(), "the walk finished within its budget on a tree of 2^{DEPTH} nodes");
}

/// A fragment's `Item::Text` is untyped scaffolding the gate does not read, and the printed module is its text beside the
/// typed `tables`: a Text that declares a table, an elem segment or a `call_indirect` of its own would put dispatch in the
/// module the machine never sees. Each is `Rejected(Pairing)` (`gate::header_check`), whether in a fresh Text item, in
/// the scaffolding already there, with a space after the paren, or split across two adjacent Text items.
#[test]
fn a_header_text_that_declares_dispatch_is_rejected() {
    use crate::jit::compile::Item;
    use crate::proof::gate::Layer;
    let cases: &[(&str, &[&str])] = &[
        ("an extra elem", &["  (elem (table $t0) (i32.const 9) func $c0)
"]),
        ("an extra table", &["  (table $t9 4 funcref)
"]),
        ("a call_indirect", &["  (func $x call_indirect (type 0))
"]),
        ("a return_call_indirect", &["  (func $x return_call_indirect $t0)
"]),
        ("a spaced elem", &["  (  elem (i32.const 9) func $c0)
"]),
        ("a comment between the paren and the keyword", &["  ( (; c ;) table $t9 4 funcref)
"]),
        ("a line comment between the paren and the keyword", &["  ( ;; c
 elem (i32.const 9) func $c0)
"]),
        ("an inline elem in a table", &["  (table $t9 funcref (elem $c0))
"]),
        ("a start function", &["  (start $c0)
"]),
        ("a data segment", &["  (data (i32.const 0) \"x\")
"]),
        ("an import", &["  (import \"a\" \"b\" (func $x))
"]),
        ("another global", &["  (global $g (mut i32) (i32.const 0))
"]),
        ("another func", &["  (func $x (result i64) i64.const 0)
"]),
        ("another export", &["  (export \"g\" (func $c0))
"]),
        ("a type", &["  (type $t (func))
"]),
        ("an unterminated comment", &["  (; (elem
"]),
        ("a split table", &["  (ta", "ble $t9 4 funcref)
"]),
    ];
    for (what, texts) in cases {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, build);
        for (k, t) in texts.iter().enumerate() {
            frag.module.insert(1 + k, Item::Text(t.to_string()));
        }
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, m) if m.contains("header")), "{what}: {v:?}");
    }
    // in the scaffolding already there (the first Text item)
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, build);
    let Some(Item::Text(w)) = frag.module.first_mut() else { panic!("the module starts with a Text") };
    w.push_str("  (elem (i32.const 9) func $c0)
");
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, _)), "appended to the header: {v:?}");
}

/// A table of width 0 is `Rejected(Pairing)`: the printed type has one parameter where the machine pops none, and such a
/// table is always empty (no record has width 0), so only the module's validation would fail. No call names it, so the
/// shape check has nothing to say.
#[test]
fn a_table_of_width_zero_is_rejected() {
    use crate::proof::gate::Layer;
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, build);
    let mut empty = frag.tables[0].clone();
    (empty.width, empty.members) = (0, vec![]);
    frag.tables.push(empty);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, m) if m.contains("width 0")), "{v:?}");
}
