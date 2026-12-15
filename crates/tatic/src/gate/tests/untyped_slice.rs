//! The number marks as the gate's own typing, on random untyped terms: the generator, a runner for a compiled fragment
//! and the seeded slice that pins that no accepted fragment answers otherwise than the interpreter.

use super::gate::big;
use super::gate_reach::{checked_unkinded, same, Answer};
use crate::gate::{gate, Verdict};
use crate::lang::term::TermStore;

/// The answers of a compiled fragment of one parameter at each of `xs` (a trap or a non-integer result is an error).
fn run_fragment(frag: &crate::jit::compile::CompiledFragment, xs: &[i64]) -> Vec<Answer> {
    use crate::lang::eval::EvalError;
    assert_eq!(frag.arity, 1, "the grid has one parameter");
    let bytes = wat::parse_str(frag.wat()).expect("valid wat");
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
    let func = instance.get_func(&mut store, "f").unwrap();
    let hp = instance.get_global(&mut store, "hp");
    xs.iter()
        .map(|&x| {
            if let Some(hp) = hp {
                hp.set(&mut store, wasmtime::Val::I32(0)).unwrap();
            }
            let mut out = [wasmtime::Val::I64(0)];
            func.call(&mut store, &[wasmtime::Val::I64(x)], &mut out).map_err(|_| EvalError::Trap)?;
            match out[0] {
                wasmtime::Val::I64(n) => Ok(n),
                _ => Err(EvalError::TypeError),
            }
        })
        .collect()
}

/// A random untyped term over literals, variables, `add`/`sub`/`mul`, `if (lt ..)`, one- and two-parameter lambdas, `let`
/// and calls of one or two arguments (most are ill typed).
fn untyped_term(rng: &mut tatic_rng::SplitMix64, depth: u32, scope: &[String], next: &mut u32) -> String {
    let leaf = |rng: &mut tatic_rng::SplitMix64| -> String {
        if !scope.is_empty() && rng.below(3) > 0 { scope[rng.below(scope.len() as u32) as usize].clone() } else { rng.below(6).to_string() }
    };
    if depth == 0 {
        return leaf(rng);
    }
    let fresh = |next: &mut u32| {
        *next += 1;
        format!("v{next}")
    };
    match rng.below(11) {
        0 => leaf(rng),
        1 | 2 => {
            let op = ["add", "sub", "mul"][rng.below(3) as usize];
            format!("({op} {} {})", untyped_term(rng, depth - 1, scope, next), untyped_term(rng, depth - 1, scope, next))
        }
        3 => format!(
            "(if (lt {} {}) {} {})",
            untyped_term(rng, depth - 1, scope, next),
            untyped_term(rng, depth - 1, scope, next),
            untyped_term(rng, depth - 1, scope, next),
            untyped_term(rng, depth - 1, scope, next)
        ),
        4 | 5 => {
            let p = fresh(next);
            let mut sc = scope.to_vec();
            sc.push(p.clone());
            format!("(lam ({p}) {})", untyped_term(rng, depth - 1, &sc, next))
        }
        6 => {
            let (p, q) = (fresh(next), fresh(next));
            let mut sc = scope.to_vec();
            sc.extend([p.clone(), q.clone()]);
            format!("(lam ({p} {q}) {})", untyped_term(rng, depth - 1, &sc, next))
        }
        7 => {
            let n = fresh(next);
            let e = untyped_term(rng, depth - 1, scope, next);
            let mut sc = scope.to_vec();
            sc.push(n.clone());
            format!("(let ({n} {e}) {})", untyped_term(rng, depth - 1, &sc, next))
        }
        _ => {
            let head = untyped_term(rng, depth - 1, scope, next);
            let args = if rng.below(2) == 0 { 1 } else { 2 };
            let a: Vec<String> = (0..args).map(|_| untyped_term(rng, depth - 1, scope, next)).collect();
            format!("({head} {})", a.join(" "))
        }
    }
}

/// Whether some application `(v ..)` of a variable has `v` itself inside it: the shape of a self application, which can
/// diverge in the interpreter.
fn self_applies(src: &str) -> bool {
    let b = src.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'(' {
            let rest = &src[i + 1..];
            let name: String = rest.chars().take_while(|c| c.is_alphanumeric()).collect();
            if !name.is_empty() && !["lam", "let", "if", "add", "sub", "mul", "lt"].contains(&name.as_str()) {
                let mut depth = 1;
                let mut j = i + 1;
                while j < b.len() && depth > 0 {
                    depth += i32::from(b[j] == b'(') - i32::from(b[j] == b')');
                    j += 1;
                }
                let inner = &src[i + 1 + name.len()..j];
                if inner.split(|c: char| !c.is_alphanumeric()).any(|tok| tok == name) {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

/// The number marks are the gate's own typing: of `SLICE` random untyped terms, each built from the reading without its
/// kind check (so the gate sees a module the compiler would not emit) and run on a grid, none the gate accepts answers
/// otherwise than the interpreter (both failing counts as agreeing). `(accepted, built)` is pinned so the slice cannot
/// go vacuous; the mutant that makes `kinds_agree` say yes must fail this test.
#[test]
fn a_seeded_slice_of_untyped_terms_never_installs_a_wrong_fragment() {
    const GRID: [i64; 8] = [-3, -1, 0, 1, 2, 5, 7, 1000];
    const SLICE: u32 = 200;
    let (accepted, built, wrong) = big(|| {
        let mut rng = tatic_rng::SplitMix64::new(1);
        let (mut accepted, mut built, mut wrong) = (0, 0, vec![]);
        for _ in 0..SLICE {
            let depth = 2 + rng.below(3);
            let mut next = 0;
            let src = format!("(lam (x) {})", untyped_term(&mut rng, depth, &["x".to_string()], &mut next));
            if self_applies(&src) {
                continue;
            }
            let mut s = TermStore::new();
            let Ok(h) = crate::lang::syntax::parse(&mut s, &src) else { continue };
            let Some((m, sources, sites)) = checked_unkinded(&s, h) else { continue };
            let Ok(mut frag) = crate::jit::lower_wat::lower(&m, &sites) else { continue };
            for item in &mut frag.module {
                if let crate::jit::compile::Item::Func { pos, source, .. } = item {
                    *source = if *pos == m.combinators.len() { Some(h) } else { sources[*pos] };
                }
            }
            if frag.arity != 1 {
                continue;
            }
            built += 1;
            let want: Vec<Answer> = GRID.iter().map(|&x| crate::lang::eval::apply_term(&s, h, &[x])).collect();
            let got = run_fragment(&frag, &GRID);
            let differs = got.iter().zip(&want).any(|(g, w)| !same(g, w));
            if gate(tatic_wasm::wasm::table(), &s, h, &frag) == Verdict::Accepted {
                accepted += 1;
                if differs {
                    wrong.push(src);
                }
            }
        }
        (accepted, built, wrong)
    });
    assert!(wrong.is_empty(), "accepted, and not the interpreter's answers:\n{}", wrong.join("\n"));
    println!("seeded slice: {accepted} accepted of {built} built");
    assert!(accepted >= 20 && built > accepted, "{accepted} accepted of {built} built");
}
