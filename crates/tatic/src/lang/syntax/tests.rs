use crate::testing::op;
use super::*;
use crate::lang::eval;

/// Parses `src` or panics naming it.
fn h(src: &str) -> (TermStore, Hash) {
    let mut s = TermStore::new();
    let hash = parse(&mut s, src).unwrap_or_else(|e| panic!("{src}: {e}"));
    (s, hash)
}

fn names(n: &[&str]) -> Names {
    Names(n.iter().map(|s| s.to_string()).collect())
}

#[test]
fn rejects_each_bad_spelling() {
    // a surplus part, an empty form, or a missing operand of an operator or application is reported at the form's opening
    // parenthesis; a missing part of `lam`, `rec`, `if` or `let` at the token found in its place
    let rows: &[(&str, usize)] = &[
        ("(lam (add) add)", 6),
        (";", 0),
        ("(lam (x) (add x))", 9),
        ("(add 1 2 3)", 0),
        ("(if 1 2 3 4)", 0),
        ("(if 1 2)", 7),
        ("(lam (x))", 8),
        ("(lam (x) x x)", 0),
        ("(let (x 1 2) x)", 5),
        ("(lam (x) add)", 9),
        ("x", 0),
        ("(lam (y) x)", 9),
        ("1 2", 2),
        ("1)", 1),
        ("+5", 0),
        ("-", 0),
        ("--5", 0),
        ("1_000", 0),
        ("-5x", 0),
        ("-9223372036854775809", 0),
        ("9223372036854775808", 0),
        ("(lam (x) (x))", 9),
        ("()", 0),
        ("(add 1 2", 8),
        ("", 0),
        ("   ", 3),
        ("(lam (x) é)", 9),
        // a binder is not in scope in its own value
        ("(let (x x) x)", 8),
    ];
    for (src, pos) in rows {
        let mut s = TermStore::new();
        let e = match parse(&mut s, src) {
            Err(e) => e,
            Ok(_) => panic!("{src:?} was read"),
        };
        assert_eq!(e.pos, *pos, "{src:?}: {e}");
    }
}

#[test]
fn accepts_spellings_the_printer_does_not_emit() {
    let rows = [
        ("((lam (x) (add x 1)) 5)", "(let (x 5) (add x 1))"),
        ("(lam (f g x) (f(g x)))", "(lam (f g x) (f (g x)))"),
        ("\t(add\n1\r\n2) ", "(add 1 2)"),
        ("(lam () 5)", "5"),
        ("(lam (x) (lam (y) x))", "(lam (x y) x)"),
        ("(rec f (x) (lam (y) x))", "(rec f (x y) x)"),
    ];
    for (a, b) in rows {
        assert_eq!(h(a).1, h(b).1, "{a:?} against {b:?}");
    }
}

#[test]
fn printer_rows() {
    for s in [
        "(lam (v0) (let (v1 v0) v1))",
        "(let (v0 5) v0)",
        "(let (v0 5) (lam (v1) v1))",
        "(lam (v0) ((let (v1 v0) (lam (v2) (v1 (v1 v2)))) 5))",
        "(rec v0 (v1 v2) (v0 v1 v2))",
        "(rec v0 () v0)",
        "(if 1 -5 -9223372036854775808)",
        "(lam (v0 v1) (v0 (v1 v0) 3))",
    ] {
        let (store, hash) = h(s);
        assert_eq!(print(&store, hash), s);
    }
}

#[test]
fn a_budget_that_covers_the_term_prints_it_unchanged() {
    for s in [
        "(lam (v0) (let (v1 v0) v1))",
        "(let (v0 5) (lam (v1) v1))",
        "(lam (v0) ((let (v1 v0) (lam (v2) (v1 (v1 v2)))) 5))",
        "(rec v0 (v1 v2) (if (lt v1 v2) (v0 v1 v2) 3))",
        "(lam (v0 v1) (v0 (v1 v0) 3))",
        "7",
    ] {
        let (store, hash) = h(s);
        assert_eq!(print_bounded(&store, hash, 1000), print(&store, hash));
        assert_eq!(print_bounded(&store, hash, 1000), s);
    }
    // the exact size of a term is enough: `(add (add v0 1) 2)` under a lam is Abs, Prim, Prim, Var, Lit, Lit
    let (store, hash) = h("(lam (v0) (add (add v0 1) 2))");
    assert_eq!(print_bounded(&store, hash, 6), "(lam (v0) (add (add v0 1) 2))");
}

#[test]
fn a_budget_that_runs_out_cuts_with_a_token_the_reader_refuses() {
    let (store, hash) = h("(lam (v0) (add (add v0 1) (add v0 2)))");
    assert_eq!(print_bounded(&store, hash, 5), "(lam (v0) (add (add v0 1) ...))");
    assert_eq!(print_bounded(&store, hash, 2), "(lam (v0) (add ... ...))");
    assert_eq!(print_bounded(&store, hash, 0), CUT);
    // a node costs one whatever it prints as: a leaf past the budget is cut as well
    let (store, hash) = h("(add 1 2)");
    assert_eq!(print_bounded(&store, hash, 2), "(add 1 ...)");
    // the token is not source text, so a cut term cannot be mistaken for a whole one
    let mut s = TermStore::new();
    assert!(parse(&mut s, CUT).is_err());
    assert!(parse(&mut s, "(add 1 ...)").is_err());
}

#[test]
fn names_fall_back_in_scope_order() {
    let rows: &[(&str, &[&str], &str)] = &[
        ("(lam (x y) y)", &["v1"], "(lam (v1 v1_1) v1_1)"),
        ("(lam (x y z) (x y z))", &["a", "a", "v1"], "(lam (a v1 v2) (a v1 v2))"),
        ("(lam (x y z) z)", &["x", "v2", "add"], "(lam (x v2 v2_1) v2_1)"),
        ("(lam (x) x)", &["a b"], "(lam (v0) v0)"),
        ("(lam (x) x)", &["("], "(lam (v0) v0)"),
        ("(lam (x) x)", &["x", "y"], "(lam (x) x)"),
    ];
    for (src, n, want) in rows {
        let (store, hash) = h(src);
        assert_eq!(print_named(&store, hash, &names(n)), *want, "{src:?} with {n:?}");
    }
}

#[test]
fn names_are_in_term_order() {
    let src = "(let (x (lam (a) a)) (lam (b) (x b)))";
    let mut s = TermStore::new();
    let (hash, n) = parse_named(&mut s, src).unwrap();
    assert_eq!(n, names(&["x", "b", "a"]));
    assert_eq!(print_named(&s, hash, &n), src);
    let mut s = TermStore::new();
    assert_eq!(parse_named(&mut s, "(rec f (n) (f n))").unwrap().1, names(&["f", "n"]));
}

#[test]
fn de_bruijn_indices_by_hand() {
    let mut s = TermStore::new();
    let v0 = s.var(0);
    let v1 = s.var(1);
    let v2 = s.var(2);
    let abs_v0 = s.abs(v0);
    let shadow = s.abs(abs_v0);
    assert_eq!(h("(lam (x x) x)").1, shadow);
    assert_eq!(h("(lam (x) (lam (x) x))").1, shadow);

    let abs_v1 = s.abs(v1);
    let outer = s.abs(abs_v1);
    assert_eq!(h("(lam (x y) x)").1, outer);

    let five = s.lit(5);
    let sum = s.prim(op("add"), v1, v0);
    let inner = s.abs(sum);
    let lam2 = s.abs(inner);
    let redex = s.app(lam2, five);
    let applied = s.app(redex, v0);
    let want = s.abs(applied);
    assert_eq!(h("(lam (w) ((let (v0 5) (lam (v1) (add v0 v1))) w))").1, want);

    let fb = s.app(v2, v0);
    let fba = s.app(fb, v1);
    let b = s.abs(fba);
    let a = s.abs(b);
    let want = s.rec(a);
    assert_eq!(h("(rec f (a b) (f b a))").1, want);

    let min = s.lit(i64::MIN);
    assert_eq!(h("-9223372036854775808").1, min);
    let call = s.app(v0, min);
    let want = s.abs(call);
    assert_eq!(h("(lam (f) (f -9223372036854775808))").1, want);
}

#[test]
#[should_panic]
fn printing_a_free_variable_panics() {
    let mut store = TermStore::new();
    let v = store.intern(Term::Var(2));
    print(&store, v);
}

#[test]
fn deep_chains_read_and_print_on_a_check_stack_thread() {
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(|| {
            const N: usize = 10_000;
            let src = format!("{}1{}", "(add ".repeat(N), " 1)".repeat(N));
            let (store, hash) = h(&src);
            assert_eq!(print(&store, hash), src);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn literal() {
    let mut s = TermStore::new();
    let h = parse(&mut s, "42").unwrap();
    assert_eq!(*s.resolve(h), Term::Lit(42));
}

#[test]
fn comparison_and_if() {
    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(if (lt 1 2) 10 20)").unwrap();
    assert_eq!(eval::apply_term(&s, parsed, &[]).unwrap(), 10);
}

#[test]
fn lambda_application_and_last_param_is_innermost() {
    // (lam (x y) (sub x y)) applied to (10, 3): x = 10 (first-applied, outer),
    // y = 3 (last-applied, inner) -- if the convention were backwards
    // this would come out -7 instead of 7.
    let mut s = TermStore::new();
    let f = parse(&mut s, "(lam (x y) (sub x y))").unwrap();
    let ten = s.lit(10);
    let three = s.lit(3);
    let applied = s.app2(f, ten, three);
    assert_eq!(eval::apply_term(&s, applied, &[]).unwrap(), 7);
}

#[test]
fn let_binding() {
    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(let (x 5) (add x 1))").unwrap();
    assert_eq!(eval::apply_term(&s, parsed, &[]).unwrap(), 6);
}

#[test]
fn shadowing_resolves_to_the_innermost_binder() {
    let mut s = TermStore::new();
    let f = parse(&mut s, "(lam (x) (lam (x) x))").unwrap();
    let a = s.lit(1);
    let b = s.lit(2);
    let applied = s.app2(f, a, b);
    assert_eq!(eval::apply_term(&s, applied, &[]).unwrap(), 2);
}

#[test]
fn factorial_matches_the_hand_built_term_exactly() {
    // The factorial -- content-addressed
    // hashing means an *identical* structure, however it was built,
    // hashes identically; this is a strictly stronger check than "it
    // evaluates to the same answer".
    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))").unwrap();

    let n = s.var(0);
    let fv = s.var(1);
    let one = s.lit(1);
    let cond = s.prim(op("le"), n, one);
    let n_minus_1 = s.prim(op("sub"), n, one);
    let rec_call = s.app(fv, n_minus_1);
    let else_branch = s.prim(op("mul"), n, rec_call);
    let body = s.if_(cond, one, else_branch);
    let abs = s.abs(body);
    let hand_built = s.rec(abs);

    assert_eq!(parsed, hand_built);
    assert_eq!(eval::apply_term(&s, parsed, &[10]).unwrap(), 3628800);
}

#[test]
fn gcd_two_params_matches_the_hand_built_term_exactly() {
    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(rec f (a b) (if (eq b 0) a (f b (mod a b))))").unwrap();

    let b = s.var(0);
    let a = s.var(1);
    let f = s.var(2);
    let zero = s.lit(0);
    let cond = s.prim(op("eq"), b, zero);
    let a_mod_b = s.prim(op("mod"), a, b);
    let rec_call = s.app2(f, b, a_mod_b);
    let body = s.if_(cond, a, rec_call);
    let inner = s.abs(body);
    let abs = s.abs(inner);
    let hand_built = s.rec(abs);

    assert_eq!(parsed, hand_built);
    assert_eq!(eval::apply_term(&s, parsed, &[48, 18]).unwrap(), 6);
}

#[test]
fn higher_order_let_chain_evaluates_like_the_inlined_sample() {
    // Mirrors samples::twice_inc_5: (twice inc) 5, but with
    // twice/inc each bound through their own let -- a behavioral
    // check, not a hash-equality one, since a let is a different term
    // from the inlined version (an App(Abs(..), ..) per let), not just a
    // different way of writing the same one.
    //
    // Interesting, honest finding: `(let (x e1) e2)` is
    // `App(Abs(e2), e1)`, so nesting a *second* let inside the
    // first's body makes the inner let's own `(lam (y) ..)` value reference
    // the outer let's binding by `Var`, not by name -- and when
    // compile.rs peels that inner lambda *standalone* (as it does for
    // any candidate combinator), that outer reference is exactly a
    // captured free variable. Nothing about the *source* looks like a
    // capturing closure; the capture is an artifact of two lets
    // nesting this way. compile.rs's closure
    // conversion (see its module docs) handles this correctly -- it
    // compiles and runs, not just falls back to the interpreter.
    //
    // A second, later finding: this term's outer `inc` parameter is
    // never actually *called* anywhere in its own body (`inc` is only
    // ever passed along, as a plain value, to `twice`). The gate reads
    // the fragment as it reads any other, so the term is installed.
    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(let (inc (lam (y) (add y 1))) (let (twice (lam (f x) (f (f x)))) (twice inc 5)))").unwrap();
    assert_eq!(eval::apply_term(&s, parsed, &[]).unwrap(), 7);

    use crate::jit::JitEngine;
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, parsed, &[]).unwrap(), 7);
    assert!(
        jit.is_kernel_verified(parsed, 0),
        "the gate accepts this term (its fragment is read as the gate reads any other), so it is installed"
    );
    assert_eq!(jit.stats.compiled, 1);
    assert_eq!(jit.stats.interpreted, 0);
}

#[test]
fn a_single_let_around_a_closure_still_compiles() {
    // (let (twice ..) (twice (lam (y) (add y 1)) 5)) -- inc is
    // inlined directly rather than separately let-bound, so twice's
    // own let-lambda doesn't reference anything outside its own
    // parameter range when peeled standalone: no accidental capture
    // (see the test above), and this does compile and get proven.
    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(let (twice (lam (f x) (f (f x)))) (twice (lam (y) (add y 1)) 5))").unwrap();
    assert_eq!(eval::apply_term(&s, parsed, &[]).unwrap(), 7);

    use crate::jit::JitEngine;
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, parsed, &[]).unwrap(), 7);
    assert!(jit.is_kernel_verified(parsed, 0));
}

#[test]
fn compiles_and_runs_through_the_jit_like_any_hand_built_term() {
    use crate::jit::JitEngine;

    let mut s = TermStore::new();
    let parsed = parse(&mut s, "(rec f (a b) (if (eq b 0) a (f b (mod a b))))").unwrap();
    let mut jit = JitEngine::new();
    assert_eq!(jit.apply(&s, parsed, &[270, 192]).unwrap(), 6);
    assert!(jit.is_kernel_verified(parsed, 2));
}

fn rows(s: &mut TermStore, rows: &[(&str, i64)]) -> Vec<(String, Hash)> {
    rows.iter().map(|(n, v)| (n.to_string(), s.lit(*v))).collect()
}

#[test]
fn parse_in_resolves_a_row_to_its_hash() {
    let mut s = TermStore::new();
    let defs = rows(&mut s, &[("x", 5)]);
    let (five, one) = (s.lit(5), s.lit(1));
    assert_eq!(parse_in(&mut s, "x", &defs).unwrap(), five);
    let sum = s.prim(op("add"), five, one);
    assert_eq!(parse_in(&mut s, "(add x 1)", &defs).unwrap(), sum);
    // a later row shadows an earlier one of the same name
    let defs = rows(&mut s, &[("x", 5), ("x", 6)]);
    let six = s.lit(6);
    assert_eq!(parse_in(&mut s, "x", &defs).unwrap(), six);
}

#[test]
fn scope_shadows_the_table() {
    let mut s = TermStore::new();
    let defs = rows(&mut s, &[("x", 5)]);
    let v0 = s.var(0);
    let id = s.abs(v0);
    assert_eq!(parse_in(&mut s, "(lam (x) x)", &defs).unwrap(), id);
    // a let's value is read before its binder is in scope, so it reads the row; the body reads the binder
    let five = s.lit(5);
    let redex = s.app(id, five);
    assert_eq!(parse_in(&mut s, "(let (x x) x)", &defs).unwrap(), redex);
}

#[test]
fn parse_in_reports_an_unbound_name_in_the_line() {
    let mut s = TermStore::new();
    let defs = rows(&mut s, &[("x", 5)]);
    let e = parse_in(&mut s, "(add x y)", &defs).unwrap_err();
    assert_eq!((e.message.as_str(), e.pos), ("unbound variable `y`", 7));
    let e = parse_in(&mut s, "1 2", &defs).unwrap_err();
    assert_eq!((e.message.as_str(), e.pos), ("text after the end of the term", 2));
}

#[test]
fn a_table_the_text_does_not_use_reads_as_parse() {
    // the rows are named like the text's own binders: each use in the text is of a binder, never of a row
    for src in ["(lam (a b) (add a b))", "(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))"] {
        let mut s = TermStore::new();
        let h = parse(&mut s, src).unwrap();
        let defs = rows(&mut s, &[("a", 1), ("b", 2), ("f", 3), ("n", 4), ("unused", 5)]);
        assert_eq!(parse_in(&mut s, src, &defs).unwrap(), h);
    }
}

/// Every operator's name is reserved, the ones that became operators with the handle too: a binder named like one is
/// an error at the binder, and the name reads as its operator.
#[test]
fn the_new_operator_names_are_reserved() {
    for name in ["or", "shl", "shr_u", "lt_u", "and", "xor"] {
        let mut s = TermStore::new();
        let e = parse(&mut s, &format!("(lam ({name}) {name})")).expect_err(name);
        assert_eq!(e.pos, 6, "{name}: {e}");
        assert!(e.message.starts_with("reserved word"), "{name}: {e}");
    }
    let mut s = TermStore::new();
    let src = "(lam (a b) (shl a b))";
    let (h, names) = parse_named(&mut s, src).unwrap();
    assert_eq!(print_named(&s, h, &names), src);
}
