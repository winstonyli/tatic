//! The gate's own reading of the callee classes (`gate/reach.rs`): a flat module of closures of two widths is
//! `Accepted` when its flows keep the widths apart, and `NotCovered` for each way a call could reach a closure of another
//! width. The refusals are tested against the gate with `compile::build_unchecked`'s IR lowered by the width rule
//! (`testing::width_reach::by_width`), so the gate cannot lean on `compile::build`'s own decline, which these modules would
//! not get past.

use tatic_wasm::machine::Ins;

use super::gate::{checked, gate_big, lowered_with, rewrite_code, unchecked};
use crate::testing::ins_mutate::table_index;
use crate::jit::compile::build;
use crate::jit::JitEngine;
use crate::lang::term::TermStore;
use crate::gate::reach::closures;
use crate::gate::Verdict;
use crate::support::samples::source;

/// Two closure values of different arity, each called only at its own: the two-argument call is flat, and every flow keeps one width.
pub(super) const TWO_WIDTHS: &str = "(lam (x) (let (f (lam (a) (add a 1))) (let (g (lam (a b) (add a b))) (add (f x) (g x 2)))))";

/// A known call returns an arity-2 closure and the call passes both its arguments, beside an arity-1 closure.
const RETURNED_AT_ITS_WIDTH: &str =
    "(lam (x) (let (f (lam (a) (add a 1))) (add (f x) ((lam (a) (if (lt 0 a) (lam (b c) (add b c)) (lam (b c) (sub b c)))) x 3 4))))";

/// Each way a call reaches a closure of another width, in a module that has a closure of arity 2.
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

#[test]
fn a_flat_module_of_two_widths_whose_flows_keep_them_apart_is_accepted_and_installed() {
    for (name, src) in [("two widths", TWO_WIDTHS), ("a closure returned at its width", RETURNED_AT_ITS_WIDTH)] {
        let (s, h, frag) = lowered_with(src, checked);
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

/// Which of `CROSSED` is well typed (`verify::typing`).
const CROSSED_TYPED: [bool; 6] = [true, true, false, false, false, false];

/// Each way a call reaches a closure of another width. Per case it pins: whether the term is well typed (cases 1 and 2
/// are; 3 to 6 are not: a closure word reaches an `add` or the result, or the one `id` is used at two types); that the
/// reading reads exactly the well-typed ones (the kind check, `reach.rs#kinds_agree`: the gate alone, without the typing
/// gate, refuses the others); that the gate `Accepted`s the lowering of those and says `NotCovered` to a lowering of the
/// others made from the reading without its kind check; that the `JitEngine` installs exactly the well-typed ones and
/// answers like the interpreter on every input; and that the old by-width lowering (`unchecked`) is not accepted.
#[test]
fn every_way_a_call_reaches_a_closure_of_another_width_is_read_and_installed_only_when_well_typed() {
    for ((what, src), typed) in CROSSED.iter().zip(CROSSED_TYPED) {
        let (s, h, frag) = lowered_with(src, checked_unkinded);
        assert_eq!(closures(&s, h).is_ok(), typed, "{what}: the reading");
        assert_eq!(build(&s, h).is_ok(), typed, "{what}: `compile::build`");
        assert_eq!(crate::verify::typing::well_typed(&s, h, 1).is_some(), typed, "{what}: well typed");
        let v = gate_big(s, h, frag);
        if typed {
            assert_eq!(v, Verdict::Accepted, "{what}: the compiler's lowering");
        } else {
            assert!(matches!(&v, Verdict::NotCovered(m) if m.contains("outside what the source reading takes")), "{what}: the gate alone: {v:?}");
        }

        let (s, h, frag) = lowered_with(src, unchecked);
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, _) | Verdict::NotCovered(_)), "{what}: the by-width lowering: {v:?}");

        let mut s = TermStore::new();
        let h = source(&mut s, src);
        let mut jit = JitEngine::new();
        for x in [-1000i64, -1, 0, 1, 7, 1000] {
            let (got, want) = (jit.apply(&s, h, &[x]), crate::lang::eval::apply_term(&s, h, &[x]));
            assert!(same(&got, &want), "{what} at {x}: jit {got:?} vs eval {want:?}");
        }
        assert_eq!(jit.stats.compiled, u64::from(typed), "{what}: {:?}", jit.stats);
    }
}

/// The compiler's build from the reading without its kind check (`closures_unkinded`): the module the marks refuse, for
/// the checking gate.
pub(super) fn checked_unkinded(s: &TermStore, h: crate::lang::term::Hash) -> Option<super::gate::Built> {
    let reach = crate::gate::reach::closures_unkinded(s, h).ok()?;
    let (m, sources) = crate::jit::compile::build_unchecked(s, h, &reach.positions, &reach.nested).ok()?;
    Some((m, sources, reach.sites))
}

pub(super) type Answer = Result<i64, crate::lang::eval::EvalError>;

/// Both answers agree: equal values, or both fail (the JIT traps where the evaluator names the error).
pub(super) fn same(a: &Answer, b: &Answer) -> bool {
    a == b || (a.is_err() && b.is_err())
}

/// A call whose table is swapped in the accepted module's code reaches the wrong width's set (or a table past the list): the gate refuses it.
#[test]
fn a_call_with_its_width_swapped_in_an_accepted_module_is_not_accepted() {
    let mut swapped = 0;
    for src in [TWO_WIDTHS, RETURNED_AT_ITS_WIDTH] {
        for (from, to) in [(0usize, 1usize), (1, 0), (0, 2)] {
            let (s, h, frag) = lowered_with(src, checked);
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
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
        frag.tables[0].width = width;
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Shape, _)), "width {width}: {v:?}");
    }
}

/// A table that is not the set of the module's `Pointer` records of its width is `Rejected(Pairing)`: a member dropped,
/// members swapped between the two tables, and a `Pointer` record whose width moved to the other table's (records are
/// indexed by position, entry last, so a record cannot be added without renumbering them). The swap is the case only the
/// table check catches: the others also differ in the per-owner callee comparison.
#[test]
fn a_dropped_table_member_is_rejected() {
    use crate::jit::compile::Item;
    use crate::gate::Layer;
    use tatic_wasm::machine::EnvAccess;
    let mut tried = 0;
    for src in [TWO_WIDTHS, RETURNED_AT_ITS_WIDTH] {
        let base = || lowered_with(src, checked);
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

/// The table list is exactly the reading's distinct classes (`pairing`: every table is named by a site, and no two are
/// equal). A second table equal to the first, which one call names instead (the call's class is still the one it has, so
/// the per-site check passes), is a duplicate: `Rejected(Pairing)`, the only layer that sees it (shape and cycle
/// checks read members, which are the same).
#[test]
fn a_duplicate_of_a_table_that_a_call_names_instead_is_rejected_by_pairing() {
    let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
    let copy = frag.tables.len();
    frag.tables.push(frag.tables[0].clone());
    let hit = std::cell::Cell::new(false);
    let frag = rewrite_code(frag, &|code| {
        if let Some(i) = code.iter().position(|i| *i == Ins::CallIndirect(0)) {
            code[i] = Ins::CallIndirect(copy);
            hit.set(true);
        }
    });
    assert!(hit.get(), "no call_indirect of table 0 in {:?}", frag.module);
    let v = gate_big(s, h, frag);
    assert!(matches!(&v, Verdict::Rejected(crate::gate::Layer::Pairing, m) if m.contains("duplicate")), "{v:?}");
}

/// A table no call names is `Rejected(Pairing)`: the list holds the classes the sites name and nothing else. An empty
/// table of a width the module has is a class no site has (a legitimate empty class is named by its site: `twice` and
/// `iterate` stay accepted); a copy of a real table is the duplicate that no call names.
#[test]
fn an_extra_table_no_call_names_is_rejected_by_pairing() {
    use crate::gate::Layer;
    for (what, want) in [("an empty table", "no call names"), ("a copy of a table", "duplicate")] {
        let (s, h, mut frag) = lowered_with(TWO_WIDTHS, checked);
        let extra = if what == "a copy of a table" {
            frag.tables[0].clone()
        } else {
            tatic_wasm::machine::Dispatch { width: frag.tables[0].width, members: vec![] }
        };
        frag.tables.push(extra);
        let v = gate_big(s, h, frag);
        assert!(matches!(&v, Verdict::Rejected(Layer::Pairing, m) if m.contains(want)), "{what}: {v:?}");
    }
}

/// Each cause of decline (`shape.rs#Why`) on one term that has it: what the reading answers, and that one compile
/// attempt (`try_compile_why`) names the same cause, or the builder's own where the reading takes the term (a comparison
/// as a value, an `If` on no comparison). `Open` and `Steps` are pinned where their terms are built
/// (`gate_shapes.rs`); no term is known to give `Misfit`, and `Row` is the source reading's (`toy_table.rs`).
#[test]
fn each_cause_of_decline_is_named_by_the_reading_and_by_the_compile_attempt() {
    use crate::jit::compile::{try_compile_why, Decline};
    use crate::jit::shape::Why;
    for (src, read, built) in [
        ("(lam (x) (add (lt x 1) 2))", None, Why::CmpValue),
        ("(lam (x) (if x 1 2))", None, Why::Cond),
        ("(lam (x) ((rec f (n) (if (le n 0) 0 ((lam (g) (g 0)) f))) x))", Some(Why::OwnName), Why::OwnName),
        ("(lam (x) ((rec f (n) (if (le n 0) 0 ((lam (y) (f y)) n))) x))", Some(Why::OwnName), Why::OwnName),
        ("(lam (x) ((rec f (n m) (if (le n 0) m (f (sub n 1) m))) x))", Some(Why::ShortRec), Why::ShortRec),
        ("(lam (x) ((if (le x 0) (lam (y) y) (lam (y) (add y 1))) x))", Some(Why::Head), Why::Head),
        ("(lam (x) (add (lam (y) y) x))", Some(Why::Kind), Why::Kind),
        // a `Rec` of two binders called with both arguments and with one: it takes its whole chain, so the short call's hop
        // meets another width
        ("(lam (x) ((lam (g) (add (g x x) ((lam (h) (h x)) (g x)))) (rec f (n m) (if (le n 0) m (f (sub n 1) m)))))", Some(Why::Width), Why::Width),
        // a closure held by a variable beside a lambda of its count, the two arms of a result called at that count: the
        // lambda is read at one parameter (`scan.rs#resolve` asks the result's shape, an `If` with a leaf that is no
        // lambda) and the variable's closure at two, so the hop meets two widths though both take the call's count
        ("(lam (x) ((lam (g) ((lam (v) (if (le v 0) g (lam (a b) 0))) x 1 x)) (lam (n m) m)))", Some(Why::Width), Why::Width),
    ] {
        let mut s = TermStore::new();
        let h = source(&mut s, src);
        assert_eq!(closures(&s, h).err(), read, "{src}: the reading");
        assert_eq!(try_compile_why(&s, h).err(), Some(Decline::Outside(built)), "{src}: the attempt");
    }
    // a `Rec` with no parameter has no surface form
    let mut s = TermStore::new();
    let five = s.lit(5);
    let h = s.rec(five);
    assert_eq!(closures(&s, h).err(), Some(Why::NoChain));
    assert_eq!(try_compile_why(&s, h).err(), Some(Decline::Outside(Why::NoChain)));
}
