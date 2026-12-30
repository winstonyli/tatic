//! Fuzzes the reader and printer's two laws on random closed terms. Hash law: `parse(print(h)) == h`, and `print` gives
//! one text for a term whichever store holds it. Names law: for random names `n` (NAMEs, reserved words, repeats and a
//! non-NAME), `s = print_named(h, n)` reads back to `h` with names that print `s` again.
//!
//! The generator covers every constructor (`Prim` with the eight operators `add` to `eq`, or with every row of the operator table in the `..._drawing_every_operator` tests, `If`, `Abs`, `App`, `Rec` of random
//! arity), a direct redex `App(Abs b, v)` (printed as a `let`) and a redex applied to a further argument. Every `Var`
//! is bound, since `print` panics on a free one. Literals range over both signs plus the `i64` extremes.
//!
//! A second test holds the read-back law (`eval::readback`) on the same generator restricted to terms that terminate by
//! construction (`gen_term` with `calls` off).
//!
//! Deterministic (the splitmix64 PRNG `compile_fuzz.rs` uses), seed-scanned, bounded generation depth.

use tatic::lang::syntax::{parse, parse_in, parse_named, print, print_named, Names};
use tatic::lang::eval::{self, Env};
use tatic::lang::term::{Hash, PrimOp, Term, TermStore};

use tatic_rng::SplitMix64 as Rng;

const MAX_LIT: i64 = 50;
const MAX_DEPTH: u32 = 6;
/// The fewest of `readback_law_on_random_terms`'s 3000 terms that must evaluate (the rest end in a type error or a
/// division by zero), and the fewest of those values that must be functions, so the read-back of a closure is
/// exercised; each is half the count measured when it was written (2237 evaluated, 526 of them functions).
const FLOOR: u32 = 1118;
const FUNCTION_FLOOR: u32 = 263;

/// The eight operators the pinned draws of these tests use, in order; `PrimOp::all()` is every row of the table.
fn first_eight_ops() -> [PrimOp; 8] {
    ["add", "sub", "mul", "div", "mod", "lt", "le", "eq"].map(|n| PrimOp::named(n).unwrap())
}

fn gen_leaf(rng: &mut Rng, s: &mut TermStore, scope: u32) -> Hash {
    if scope > 0 && rng.below(2) == 0 {
        s.var(rng.below(scope))
    } else {
        let n = match rng.below(20) {
            0 => i64::MIN,
            1 => i64::MAX,
            _ => rng.i64_range(-MAX_LIT, MAX_LIT),
        };
        s.lit(n)
    }
}

/// `scope` is how many binders currently enclose the term being built, so
/// every `Var` this ever generates (via `gen_leaf`) is genuinely bound --
/// `print` isn't exercised outside its own documented contract.
///
/// With `calls` off, the arms that apply an arbitrary function (3), build a `rec` (4) or apply a redex's result (6) are
/// drawn as a bare redex (5), with the same draws: every application is then a `let` of a literal `lam` and no variable
/// is ever applied, so evaluation terminates by construction. (Leaving out `rec` alone would not do: arm 3 can build
/// `((lam (x) (x x)) (lam (x) (x x)))`.) With `calls` on, a seed gives the term it always gave.
fn gen_term(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32, calls: bool, ops: &[PrimOp]) -> Hash {
    if fuel == 0 || rng.below(3) == 0 {
        return gen_leaf(rng, s, scope);
    }
    let f = fuel - 1;
    let arm = rng.below(7);
    match if calls || !matches!(arm, 3 | 4 | 6) { arm } else { 5 } {
        0 => {
            let op = ops[rng.below(ops.len() as u32) as usize];
            let a = gen_term(rng, s, scope, f, calls, ops);
            let b = gen_term(rng, s, scope, f, calls, ops);
            s.prim(op, a, b)
        }
        1 => {
            let c = gen_term(rng, s, scope, f, calls, ops);
            let t = gen_term(rng, s, scope, f, calls, ops);
            let e = gen_term(rng, s, scope, f, calls, ops);
            s.if_(c, t, e)
        }
        2 => {
            let body = gen_term(rng, s, scope + 1, f, calls, ops);
            s.abs(body)
        }
        3 => {
            let func = gen_term(rng, s, scope, f, calls, ops);
            let arg = gen_term(rng, s, scope, f, calls, ops);
            s.app(func, arg)
        }
        // a redex (printed as a `let`), bare (5) or applied to one more argument (6)
        arm @ (5 | 6) => {
            let v = gen_term(rng, s, scope, f, calls, ops);
            let b = gen_term(rng, s, scope + 1, f, calls, ops);
            let lam = s.abs(b);
            let redex = s.app(lam, v);
            if arm == 5 {
                redex
            } else {
                let arg = gen_term(rng, s, scope, f, calls, ops);
                s.app(redex, arg)
            }
        }
        4 => {
            let arity = rng.below(3);
            let body = gen_term(rng, s, scope + arity + 1, f, calls, ops); // +1 self, +arity params
            let mut inner = body;
            for _ in 0..arity {
                inner = s.abs(inner);
            }
            s.rec(inner)
        }
        _ => unreachable!("below(7)"),
    }
}

fn random_names(rng: &mut Rng) -> Names {
    const POOL: [&str; 14] = ["x", "y", "f", "_a", "v0", "v1", "v1_1", "add", "lam", "let", "rec", "if", "lt", "a b"];
    Names((0..rng.below(12)).map(|_| POOL[rng.below(POOL.len() as u32) as usize].to_string()).collect())
}

#[test]
fn syntax_round_trips_random_terms() {
    round_trips(&first_eight_ops());
}

/// The same law with every row of the operator table drawn, so every operator's name reads and prints back.
#[test]
fn syntax_round_trips_random_terms_drawing_every_operator() {
    round_trips(&PrimOp::all());
}

fn round_trips(ops: &[PrimOp]) {
    const SEEDS: u64 = 3000;
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x5117_AC7A_u64 ^ seed);
        let mut s = TermStore::new();
        let h = gen_term(&mut rng, &mut s, 0, MAX_DEPTH, true, ops);

        let text = print(&s, h);
        let mut fresh = TermStore::new();
        let reparsed = parse(&mut fresh, &text)
            .unwrap_or_else(|e| panic!("seed={seed}: printed text failed to reparse: {text:?}
error: {e}"));
        assert_eq!(reparsed, h, "seed={seed}: round-trip mismatch; printed: {text:?}");
        assert_eq!(print(&fresh, h), text, "seed={seed}: the print depends on the store");

        // a table of definitions cannot change the reading of printed text: it is closed, and the scope is tried first
        let id = parse(&mut fresh, "(lam (y) y)").unwrap();
        let hostile = [("v0".to_string(), fresh.lit(7)), ("v1".to_string(), id), ("x".to_string(), fresh.lit(-1))];
        assert_eq!(parse_in(&mut fresh, &text, &hostile).unwrap(), h, "seed={seed}: a table changed the reading of printed text");

        let n = random_names(&mut rng);
        let s1 = print_named(&s, h, &n);
        let mut fresh2 = TermStore::new();
        let (h2, n2) = parse_named(&mut fresh2, &s1)
            .unwrap_or_else(|e| panic!("seed={seed}: named text failed to reparse: {s1:?} (names {n:?})
error: {e}"));
        assert_eq!(h2, h, "seed={seed}: named round-trip mismatch; printed: {s1:?}");
        assert_eq!(print_named(&fresh2, h2, &n2), s1, "seed={seed}: read names do not print the text again");
    }
}

/// The read-back law (`eval::readback`): the value of a term reads back as a closed value term that behaves as the
/// term does. The generator runs with `calls` off, so every term terminates (see `gen_term`).
#[test]
fn readback_law_on_random_terms() {
    readback_law(&first_eight_ops());
}

/// The same law with every row of the operator table drawn (`eval` and the read-back's behaviour on `lt_u` to `xor`).
#[test]
fn readback_law_on_random_terms_drawing_every_operator() {
    readback_law(&PrimOp::all());
}

fn readback_law(ops: &[PrimOp]) {
    const SEEDS: u64 = 3000;
    let (mut evaluated, mut functions) = (0, 0);
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x8EAD_BAC4_u64 ^ seed);
        let mut s = TermStore::new();
        let t = gen_term(&mut rng, &mut s, 0, MAX_DEPTH, false, ops);
        let Ok(v) = eval::eval(&s, &Env::Empty, t) else { continue };
        evaluated += 1;
        functions += u32::from(!matches!(v, eval::Value::Int(_)));
        let r = eval::readback(&mut s, &v);
        assert!(matches!(s.resolve(r), Term::Lit(_) | Term::Abs(_) | Term::Rec(_)), "seed={seed}: not a value term");
        let text = print(&s, r);
        assert_eq!(parse(&mut s, &text).unwrap(), r, "seed={seed}: the read-back is not closed: {text}");
        for args in [&[][..], &[1], &[1, -2]] {
            assert_eq!(eval::apply_term(&s, r, args), eval::apply_term(&s, t, args), "seed={seed}: {text} on {args:?}");
        }
    }
    assert!(evaluated >= FLOOR, "only {evaluated} of {SEEDS} terms evaluated");
    assert!(functions >= FUNCTION_FLOOR, "only {functions} of {evaluated} values were functions");
}
