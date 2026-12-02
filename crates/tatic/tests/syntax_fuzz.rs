//! Fuzzes the reader and printer's two laws on random closed terms. Hash law: `parse(print(h)) == h`, and `print` gives
//! one text for a term whichever store holds it. Names law: for random names `n` (NAMEs, reserved words, repeats and a
//! non-NAME), `s = print_named(h, n)` reads back to `h` with names that print `s` again.
//!
//! The generator covers every constructor (`Prim` with all eight operators, `If`, `Abs`, `App`, `Rec` of random
//! arity), a direct redex `App(Abs b, v)` (printed as a `let`) and a redex applied to a further argument. Every `Var`
//! is bound, since `print` panics on a free one. Literals range over both signs plus the `i64` extremes.
//!
//! Deterministic (the splitmix64 PRNG `compile_fuzz.rs` uses), seed-scanned, bounded generation depth.

use tatic::lang::syntax::{parse, parse_in, parse_named, print, print_named, Names};
use tatic::lang::term::{Hash, PrimOp, TermStore};

use tatic_rng::SplitMix64 as Rng;

const MAX_LIT: i64 = 50;
const MAX_DEPTH: u32 = 6;

fn random_prim_op(rng: &mut Rng) -> PrimOp {
    use PrimOp::*;
    [Add, Sub, Mul, Div, Mod, Lt, Le, Eq][rng.below(8) as usize]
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
fn gen_term(rng: &mut Rng, s: &mut TermStore, scope: u32, fuel: u32) -> Hash {
    if fuel == 0 || rng.below(3) == 0 {
        return gen_leaf(rng, s, scope);
    }
    let f = fuel - 1;
    match rng.below(7) {
        0 => {
            let op = random_prim_op(rng);
            let a = gen_term(rng, s, scope, f);
            let b = gen_term(rng, s, scope, f);
            s.prim(op, a, b)
        }
        1 => {
            let c = gen_term(rng, s, scope, f);
            let t = gen_term(rng, s, scope, f);
            let e = gen_term(rng, s, scope, f);
            s.if_(c, t, e)
        }
        2 => {
            let body = gen_term(rng, s, scope + 1, f);
            s.abs(body)
        }
        3 => {
            let func = gen_term(rng, s, scope, f);
            let arg = gen_term(rng, s, scope, f);
            s.app(func, arg)
        }
        // a redex (printed as a `let`), bare (5) or applied to one more argument (6)
        arm @ (5 | 6) => {
            let v = gen_term(rng, s, scope, f);
            let b = gen_term(rng, s, scope + 1, f);
            let lam = s.abs(b);
            let redex = s.app(lam, v);
            if arm == 5 {
                redex
            } else {
                let arg = gen_term(rng, s, scope, f);
                s.app(redex, arg)
            }
        }
        4 => {
            let arity = rng.below(3);
            let body = gen_term(rng, s, scope + arity + 1, f); // +1 self, +arity params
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
    const SEEDS: u64 = 3000;
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x5117_AC7A_u64 ^ seed);
        let mut s = TermStore::new();
        let h = gen_term(&mut rng, &mut s, 0, MAX_DEPTH);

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
