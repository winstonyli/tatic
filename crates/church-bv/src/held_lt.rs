//! The `lt` held-out set (docs/superpowers/specs/2026-11-19-lt-word-spike-design.md, stage 0): open laws from the 7 `lt`
//! streams that need a fact about `lt` to hold, picked by the class test (`class_test`).

#[cfg(test)]
use super::*;
use crate::{classes::parse_held, Term};

/// The class test keeps a law only when replacing its `lt` subterms by free variables breaks it.
#[test]
fn the_class_test_keeps_only_laws_that_need_an_lt_fact() {
    let t = |a: &str, b: &str| class_test(&parse_term(a), &parse_term(b));
    assert_eq!(t("and(lt(x, y), lt(y, x))", "0"), ClassTest::Kept); // an order fact
    assert_eq!(t("and(lt(x, y), sub(0, -1))", "lt(x, y)"), ClassTest::Kept); // the 0/1 range is a fact too
    assert_eq!(t("or(lt(x, y), lt(x, y))", "lt(x, y)"), ClassTest::Holds); // Boolean algebra, shared across sides
    assert_eq!(t("xor(lt(add(x, y), z), lt(add(y, x), z))", "0"), ClassTest::Holds); // congruence up to commutation
    assert_eq!(t("xor(lt(lt(x, y), z), lt(lt(x, y), z))", "0"), ClassTest::Holds); // innermost first
    assert_eq!(t("lt(x, x)", "0"), ClassTest::NoLtBelow);
    assert_eq!(t("and(lt(x, y), and(lt(y, z), lt(z, x)))", "0"), ClassTest::OverCap);
}

/// The committed file is one band of 1000 laws.
#[test]
fn the_held_lt_file_reads() {
    let laws = held_lt_laws();
    assert_eq!(laws.len(), 1000);
    let band = laws[0].0.size().max(laws[0].1.size());
    assert!(laws.iter().all(|(a, b)| a.size().max(b.size()) == band));
}

/// `data/held_lt.txt`.
fn held_lt_path() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("data/held_lt.txt")
}

/// How to rebuild `data/held_lt.txt`, named in the reader's panics.
const REGENERATE_HELD_LT: &str = "cargo test -p church-bv --lib held_lt::regenerate_held_lt -- --exact --ignored --nocapture (it peaks near 14 GB: launch it through run.ps1 -MaxMemGB 16)";

/// The `lt` held-out laws (`data/held_lt.txt`), read with the band its header names; a read or header failure panics.
pub(crate) fn held_lt_laws() -> Vec<(Term, Term)> {
    let text = std::fs::read_to_string(held_lt_path()).unwrap_or_else(|e| panic!("{}: {e} ({REGENERATE_HELD_LT})", held_lt_path().display()));
    let band = text
        .lines()
        .next()
        .and_then(|l| l.strip_prefix("held lt laws of size "))
        .and_then(|r| r.split(',').next())
        .and_then(|n| n.parse().ok())
        .unwrap_or(0);
    parse_held("lt laws", band, &text).unwrap_or_else(|e| panic!("{e} ({REGENERATE_HELD_LT})"))
}

/// The class test's verdict on a law (spec item 5).
#[cfg(test)]
#[derive(Debug, PartialEq, Eq)]
enum ClassTest {
    /// No `lt` strictly below either side's root: a root `lt` alone is not a fact about `lt`.
    NoLtBelow,
    /// More than 2 distinct `lt` subterms (over 5 variables in all).
    OverCap,
    /// The law holds with its `lt` subterms as free variables: it needs no fact about `lt`.
    Holds,
    /// The law breaks with its `lt` subterms free: it needs a fact about `lt`.
    Kept,
}

/// The class test (spec item 5): each `lt` subterm, innermost first, becomes a fresh variable `v(3 + i)`, shared by `lt`
/// subterms whose operands are equal up to the order of `add`, `and`, `or` and `xor` children; the law is `Kept` when the
/// two sides then disagree on some width-4 input.
#[cfg(test)]
fn class_test(a: &Term, b: &Term) -> ClassTest {
    use super::rewrite::Node;
    /// `t` with the children of every commutative node sorted by `Term::cmp`.
    fn sorted(t: Term) -> Term {
        match *t.node() {
            Node::Op(o, x, y) => {
                let (x, y) = (sorted(x), sorted(y));
                if [ADD, AND, OR, XOR].contains(&o) && y < x { Term::op(o, y, x) } else { Term::op(o, x, y) }
            }
            _ => t,
        }
    }
    /// `t` with its `lt` subterms replaced post-order; `fresh` holds each variable's operand pair.
    fn replace(t: Term, fresh: &mut Vec<(Term, Term)>) -> Term {
        match *t.node() {
            Node::Op(o, x, y) => {
                let (x, y) = (replace(x, fresh), replace(y, fresh));
                if o != LT {
                    return Term::op(o, x, y);
                }
                let key = (sorted(x), sorted(y));
                let i = fresh.iter().position(|k| *k == key).unwrap_or_else(|| {
                    fresh.push(key);
                    fresh.len() - 1
                });
                Term::v(STREAM_VARS + i)
            }
            _ => t,
        }
    }
    fn lts(t: Term) -> usize {
        match *t.node() {
            Node::Op(o, x, y) => usize::from(o == LT) + lts(x) + lts(y),
            _ => 0,
        }
    }
    let below = |t: &Term| lts(*t) - usize::from(matches!(*t.node(), Node::Op(LT, ..)));
    if below(a) + below(b) == 0 {
        return ClassTest::NoLtBelow;
    }
    let mut fresh = vec![];
    let (a, b) = (replace(*a, &mut fresh), replace(*b, &mut fresh));
    if fresh.len() > 2 {
        return ClassTest::OverCap;
    }
    if ValueMemo::exhaustive(4, STREAM_VARS + fresh.len()).agree(&a, &b) { ClassTest::Holds } else { ClassTest::Kept }
}

/// The twin keys of the laws salts 1-3's loops serve with `lt` on top (`streams::served_window`; phases 1-3, their first
/// 300 laws): the laws a held-out `lt` law may not be a twin of.
#[cfg(test)]
fn served_keys() -> hashbrown::HashSet<(Term, Term)> {
    (1..=3).flat_map(|s| (1..=3).flat_map(move |p| crate::streams::served_window(s, p, 0, 300, true))).filter_map(|(a, b)| crate::search::twin_key(&a, &b)).collect()
}

/// The committed file was drawn against the 63-stream served sequence (c1); with `lt` served on top instead, count its
/// laws that are twins of a served law (the arm's leak into the held-out set).
#[test]
#[ignore]
fn held_lt_twins_of_lt_on_top() {
    let served = served_keys();
    let twins = held_lt_laws().iter().filter(|(a, b)| crate::search::twin_key(a, b).is_some_and(|k| served.contains(&k))).count();
    println!("HELD_LT twins of laws served with lt on top: {twins} of 1000");
}

/// Regenerates `data/held_lt.txt` (spec items 4 and 6): the 7 `lt` streams at `HELD_SALT`, then `HELD_SALT + 1` and on
/// (at most `HELD_LT_SALTS` salts) until one size has 1000 kept laws, each grown as the deepest control band's; each law
/// that is open, has a twin key no loop of salts 1-3 serves (phases 1-3, their first 300 laws) and no kept law shares,
/// and passes the class test; the file is the first 1000 such laws (salt order, then sequence order) of the smallest
/// size that has 1000.
#[test]
#[ignore]
fn regenerate_held_lt() {
    use crate::classes::{held_levels, held_text, HELD_SALT};
    use crate::search::twin_key;
    use crate::streams::{lt_stream_sets, stream_sequences_over};
    use std::collections::BTreeMap;
    /// The most held salts the generator draws before it gives up.
    const HELD_LT_SALTS: usize = 8;
    let served = served_keys();
    let (mut kept_keys, mut kept, mut over) = (hashbrown::HashSet::new(), BTreeMap::<usize, Vec<(Term, Term)>>::new(), BTreeMap::<usize, usize>::new());
    let (mut notlaw, mut nokey, mut twin, mut dup, mut nolt, mut holds) = (0, 0, 0, 0, 0, 0);
    let mut salts = 0;
    for salt in (HELD_SALT..).take(HELD_LT_SALTS) {
        salts += 1;
        let seq = stream_sequences_over(&lt_stream_sets(), salt, &[held_levels(17)]).pop().unwrap();
        for &(a, b) in seq.iter() {
            if !a.is_law(&b, STREAM_VARS) {
                notlaw += 1;
                continue;
            }
            let Some(key) = twin_key(&a, &b) else {
                nokey += 1;
                continue;
            };
            if served.contains(&key) {
                twin += 1;
                continue;
            }
            if kept_keys.contains(&key) {
                dup += 1;
                continue;
            }
            let size = a.size().max(b.size());
            match class_test(&a, &b) {
                ClassTest::NoLtBelow => nolt += 1,
                ClassTest::Holds => holds += 1,
                ClassTest::OverCap => *over.entry(size).or_default() += 1,
                ClassTest::Kept => {
                    kept_keys.insert(key);
                    kept.entry(size).or_default().push((a, b));
                }
            }
        }
        if kept.values().any(|l| l.len() >= 1000) {
            break;
        }
    }
    println!("HELD_LT {salts} salts from {HELD_SALT}");
    for s in kept.keys().chain(over.keys()).copied().collect::<std::collections::BTreeSet<_>>() {
        println!("HELD_LT size {s}: {} kept, {} over the variable cap", kept.get(&s).map_or(0, Vec::len), over.get(&s).copied().unwrap_or(0));
    }
    println!("HELD_LT dropped: {notlaw} not is_law, {nokey} no twin key, {twin} served twins, {dup} duplicate keys, {nolt} no lt below a root, {holds} hold without lt facts");
    let (&band, laws) = kept.iter().find(|(_, l)| l.len() >= 1000).expect("no size has 1000 kept lt laws");
    std::fs::write(held_lt_path(), held_text("lt laws", band, &laws[..1000])).unwrap();
    println!("HELD_LT band {band}: 1000 of {} kept laws", laws.len());
}
