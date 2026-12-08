use super::*;

/// `Term::op` makes one node per term whatever a thread's cache holds: terms made on another thread are the same pointers,
/// and each node is the one asked for, with more terms than cache slots so that slots are shared.
#[test]
fn op_is_one_node_per_term_across_threads() {
    let build = || {
        let mut level = vec![Term::v(0), Term::v(1), Term::ZERO, Term::ONES];
        let mut out = vec![];
        for _ in 0..3 {
            let mut next = vec![];
            for o in 0..5 {
                for &a in &level {
                    for &b in level.iter().take(100_000 / (5 * level.len()) + 1) {
                        next.push(((o, a, b), Term::op(o, a, b)));
                    }
                }
            }
            level = next.iter().map(|e| e.1).collect();
            out.extend(next);
        }
        out
    };
    let (here, there, again) = (build(), std::thread::spawn(build).join().unwrap(), build());
    assert!(here.len() > 1 << 16, "more terms than cache slots");
    for (((o, a, b), t), (_, u)) in here.iter().zip(&there) {
        assert!(*t.node() == Node::Op(*o, *a, *b), "the node asked for");
        assert!(t == u, "one node across threads");
    }
    assert!(here.iter().zip(&again).all(|(x, y)| x.1 == y.1), "one node on a second look");
}

/// Threads making the same new terms at once (racing to insert them, and the table growing under them) get one node each.
#[test]
fn op_racing_threads_make_one_node_per_term() {
    let barrier = std::sync::Barrier::new(8);
    let build = || {
        barrier.wait();
        // terms no other test makes: variable 40 on the left of every one
        let mut level = vec![Term::v(40), Term::v(41), Term::v(42)];
        let mut out = vec![];
        for _ in 0..3 {
            let next: Vec<Term> = (0..5).flat_map(|o| level.iter().flat_map(move |&a| [Term::v(40), Term::v(43)].map(|b| (o, a, b)))).map(|(o, a, b)| Term::op(o, a, b)).collect();
            out.extend(&next);
            level = next;
        }
        let wide: Vec<Term> = out.iter().flat_map(|&a| out.iter().take(200).map(move |&b| Term::op(SUB, a, b))).collect();
        out.extend(wide);
        out
    };
    let all: Vec<Vec<Term>> = std::thread::scope(|s| (0..8).map(|_| s.spawn(build)).collect::<Vec<_>>().into_iter().map(|h| h.join().unwrap()).collect());
    assert!(all[0].len() > 100_000, "enough new terms to grow the table");
    assert!(all.iter().all(|v| v == &all[0]), "one node per term across racing threads");
}

/// `RewriteMemo::filtered`: a memo built under some rules keeps its results under one more rule, tried last, for the entries whose
/// traces that rule's left side matches at no term where no rule fired; the rule miner seeds each candidate's scoring with them. The whole memo would replay
/// results the extra rule changes.
/// A pattern matches a term only where the term's shape has every bit the pattern needs, so a trace whose shapes lack one
/// can be skipped (docs/tier-cycle/, "Survey: the next lever"); and the filter does reject.
#[test]
fn shapes_hold_every_bit_a_matching_pattern_needs() {
    let rules = parse_rules("sub(sub(x, y), z) -> sub(x, add(y, z))\nor(x, and(x, y)) -> x\nadd(x, 0) -> x\nxor(x, x) -> 0\nand(-1, x) -> x\nx -> x\n");
    let mut subs = vec![];
    for t in ["sub(sub(add(x, y), z), sub(x, 0))", "or(and(x, y), and(x, and(x, y)))", "xor(add(x, 0), add(x, 0))", "and(-1, -1)", "sub(x, add(y, z))"] {
        parse_term(t).subterms(&mut subs);
    }
    let mut matched = 0;
    for (l, _) in &rules {
        for t in &subs {
            if matches(l, t) {
                matched += 1;
                assert_eq!(t.shape() & l.needs(), l.needs(), "{} matches {} but its shape lacks a needed bit", l.show(), t.show());
            }
        }
    }
    assert!(matched > rules.len(), "every rule matches somewhere");
    let (l, t) = (parse_term("and(x, or(y, z))"), parse_term("and(x, y)"));
    assert_ne!(t.shape() & l.needs(), l.needs(), "an or child is needed and missing");
}

#[test]
pub fn refute_returns_a_witness_for_false_laws_and_none_for_true_ones() {
    let t = |s: &str| parse_term(s);
    for (l, r) in [("add(x, y)", "add(y, x)"), ("xor(x, x)", "0"), ("sub(add(x, y), y)", "x")] {
        assert!(t(l).refute(&t(r), 2).is_none(), "{l} = {r} is a law");
    }
    for (l, r) in [("lt(x, y)", "lt(y, x)"), ("sub(x, y)", "sub(y, x)"), ("and(x, y)", "or(x, y)"), ("shl1(x, 0)", "x")] {
        let (l, r) = (t(l), t(r));
        let (w, vals) = l.refute(&r, 2).unwrap_or_else(|| panic!("{} = {} is false", l.show(), r.show()));
        assert_ne!(l.interp(w, &vals), r.interp(w, &vals), "witness for {} = {}", l.show(), r.show());
    }
}

#[test]
fn term_interning() {
    let (x, y) = (Term::v(0), Term::v(1));
    let a = Term::op(ADD, x, Term::op(XOR, y, Term::ONES));
    let b = Term::op(ADD, x, Term::op(XOR, y, Term::ONES));
    assert!(std::ptr::eq(a.node(), b.node()));
    assert!(a != Term::op(ADD, Term::op(XOR, y, Term::ONES), x));
    // built on 8 threads at once: one node per term
    let built: Vec<Vec<Term>> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..8)
            .map(|_| s.spawn(|| (0..200).map(|i| Term::op(i % 8, Term::v(i % 5), Term::op(AND, Term::v(i % 7), Term::ZERO))).collect::<Vec<_>>()))
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for w in &built[1..] {
        assert!(w.iter().zip(&built[0]).all(|(p, q)| std::ptr::eq(p.node(), q.node())));
    }
    assert_eq!((std::mem::size_of::<Term>(), std::mem::size_of::<Node>()), (8, 32));
}

#[test]
fn term_attributes_match_a_walk() {
    fn walk(t: &Term) -> (usize, Vec<usize>) {
        match *t.node() {
            Node::V(i) => (1, vec![i]),
            Node::Op(_, a, b) => {
                let ((sa, mut va), (sb, vb)) = (walk(&a), walk(&b));
                va.extend(vb);
                (1 + sa + sb, va)
            }
            _ => (1, vec![]),
        }
    }
    let high = Term::op(XOR, Term::op(AND, Term::v(63), Term::v(9)), Term::v(40));
    let ts: Vec<Term> = PIN_SOURCE.iter().map(|s| parse_term(s)).chain([high, Term::ZERO, Term::ONES, Term::v(0)]).collect();
    for t in &ts {
        let (size, vars) = walk(t);
        assert_eq!(t.size(), size, "{}", t.size());
        assert_eq!(t.max_var(), vars.iter().copied().max().unwrap_or(0));
        assert!((0..70).all(|v| t.has_var(v) == vars.contains(&v)));
    }
}

/// `map_children` returns the same term, with no `Term::op` call, when no child changes, makes one node when one does,
/// and returns a leaf as it is.
#[test]
fn map_children_rebuilds_only_when_a_child_changes() {
    use crate::work::{here, Site};
    let t = parse_term("and(xor(x, y), or(y, 0))");
    let Node::Op(o, a, b) = *t.node() else { unreachable!() };
    let before = here(Site::Op);
    assert!(t.map_children(|c| c) == t, "an identity map is the same term");
    assert_eq!(here(Site::Op), before, "an identity map makes no node");
    let swapped = t.map_children(|c| if c == a { b } else { a });
    assert!(swapped == Term::op(o, b, a));
    assert_eq!(here(Site::Op), before + 2, "one node made by the map, one by the expected value");
    let mut seen = vec![];
    t.map_children(|c| {
        seen.push(c);
        c
    });
    assert!(seen == [a, b], "the left child first");
    assert!(Term::v(3).map_children(|_| Term::ZERO) == Term::v(3) && Term::ONES.map_children(|_| Term::ZERO) == Term::ONES);
}

/// Commutes and associates are computed from a row's `words`; today's rows with both are `add` and the three gates.
#[test]
fn commutes_and_associates_are_read_from_words() {
    let both: Vec<_> = (0..OP_INFO.len()).filter(|&o| commutes(o) && associates(o)).collect();
    assert_eq!(both, [ADD, AND, OR, XOR]);
    // and each alone: no other row has either
    assert_eq!((0..OP_INFO.len()).filter(|&o| commutes(o)).collect::<Vec<_>>(), both);
    assert_eq!((0..OP_INFO.len()).filter(|&o| associates(o)).collect::<Vec<_>>(), both);
    let andn = Words { w8: |x, y, _| x & !y, w128: |x, y, _| x & !y }; // truth 0b0100: neither
    assert_eq!(props(&andn), (false, false));
    let first = Words { w8: |x, _, _| x, w128: |x, _, _| x }; // associates, does not commute
    assert_eq!(props(&first), (false, true));
}

/// The one commutative sort: `sort_root` swaps a commuting node's children into order and nothing else, `sorted` does
/// so at every node.
#[test]
fn one_sort_orders_commuting_children_only() {
    let (x, y) = (Term::v(0), Term::v(1));
    let (x, y) = if x < y { (x, y) } else { (y, x) };
    for o in 0..OP_INFO.len() {
        let t = Term::op(o, y, x);
        assert_eq!(t.sort_root() == Term::op(o, x, y), commutes(o), "{}", OP_INFO[o].name);
    }
    let deep = Term::op(SUB, Term::op(XOR, y, x), Term::op(ADD, y, x));
    assert!(deep.sorted() == Term::op(SUB, Term::op(XOR, x, y), Term::op(ADD, x, y)));
    assert!(deep.sort_root() == deep);
}
