//! Reference interpreter: defines the semantics every other representation
//! of a term (in particular, JIT-compiled code) is judged equivalent to.
//!
//! `eval` is trampolined for its own tail positions (`If`'s chosen branch,
//! and applying a value that resolves the current call) rather than
//! recursing through ordinary Rust calls: it mutates a local `(env, h)`
//! pair in a `loop` and only ever `return`s once it hits something that
//! isn't itself a further tail call (a `Var`, `Lit`, `Prim`, or a fresh
//! `Closure`/`Rec` value). This matters because a *tail-recursive* term
//! (see `lower_wat.rs`'s own `loop`/`br` lowering for the same shape) is
//! exactly a term whose self-call sits in one of these tail positions --
//! without trampolining, each iteration would consume a fresh native stack
//! frame here, capping how deep any tail-recursive term could run before
//! overflowing (empirically, somewhere between 8,000 and 10,000 levels
//! even in release mode) for a reason that has nothing to do with the
//! term's own semantics, unlike a genuinely *non*-tail-recursive call
//! (e.g. naive `fib`), which still grows the stack here exactly as it
//! grows a Wasm `call` chain in the compiled reading -- an honest, shared
//! limit, not something trampolining is meant to paper over.

use std::collections::HashMap;
use std::rc::Rc;

use crate::lang::term::{Hash, PrimOp, Term, TermStore};

#[derive(Clone)]
pub enum Value {
    Int(i64),
    Closure(Env, Hash),
    /// A not-yet-unrolled self-recursive function value (see `Term::Rec`).
    Rec(Env, Hash),
}

#[derive(Clone, Default)]
pub enum Env {
    #[default]
    Empty,
    Cons(Rc<(Value, Env)>),
}

impl Env {
    fn push(&self, v: Value) -> Env {
        Env::Cons(Rc::new((v, self.clone())))
    }

    fn get(&self, mut i: u32) -> Result<Value, EvalError> {
        let mut cur = self;
        loop {
            match cur {
                Env::Empty => return Err(EvalError::UnboundVariable),
                Env::Cons(rc) => {
                    if i == 0 {
                        return Ok(rc.0.clone());
                    }
                    i -= 1;
                    cur = &rc.1;
                }
            }
        }
    }
}

/// A value as a closed value term: an integer as its literal, a closure or `Rec` value as its `lam` or `rec` with each
/// captured value read back in place of its variable.
///
/// Two laws (tested below; the second is also fuzzed in `tests/syntax_fuzz.rs`): a closed value term `r` reads back as itself,
/// `readback(eval(r)) == r`; and for a closed term `t` with value `v`, `readback(v)` is a closed literal, `lam` or `rec`
/// that behaves as `t` does.
pub fn readback(store: &mut TermStore, v: &Value) -> Hash {
    Readback::default().value(store, v)
}

/// An environment cell's address: what a captured value is shared by. The cells outlive the call, since the value
/// being read back holds them.
type Cell = *const (Value, Env);

/// One read-back's memo, so a value captured along several paths is read back once.
#[derive(Default)]
struct Readback {
    values: HashMap<Cell, Hash>,
    closed: HashMap<(Hash, u32, Cell), Hash>,
}

impl Readback {
    fn value(&mut self, store: &mut TermStore, v: &Value) -> Hash {
        match v {
            Value::Int(n) => store.lit(*n),
            Value::Closure(env, body) => {
                let b = self.close(store, *body, 1, env);
                store.abs(b)
            }
            // index 0 of `inner` is the function itself, bound by the `rec`
            Value::Rec(env, inner) => {
                let b = self.close(store, *inner, 1, env);
                store.rec(b)
            }
        }
    }

    /// `t` with each variable past its own `depth` binders replaced by the read-back of `env`'s value at that index.
    /// Those are closed terms, so nothing is shifted.
    fn close(&mut self, store: &mut TermStore, t: Hash, depth: u32, env: &Env) -> Hash {
        let cell: Cell = match env {
            Env::Empty => std::ptr::null(),
            Env::Cons(rc) => Rc::as_ptr(rc),
        };
        if let Some(h) = self.closed.get(&(t, depth, cell)) {
            return *h;
        }
        let out = match store.resolve(t).clone() {
            Term::Var(i) if i < depth => t,
            Term::Var(i) => {
                let mut cur = env;
                let mut k = i - depth;
                let rc = loop {
                    let Env::Cons(rc) = cur else { panic!("read-back: a variable past the environment") };
                    if k == 0 {
                        break rc;
                    }
                    k -= 1;
                    cur = &rc.1;
                };
                match self.values.get(&Rc::as_ptr(rc)) {
                    Some(h) => *h,
                    None => {
                        let h = self.value(store, &rc.0);
                        self.values.insert(Rc::as_ptr(rc), h);
                        h
                    }
                }
            }
            Term::Lit(_) => t,
            Term::Prim(op, a, b) => {
                let (a, b) = (self.close(store, a, depth, env), self.close(store, b, depth, env));
                store.prim(op, a, b)
            }
            Term::If(c, a, b) => {
                let (c, a, b) = (self.close(store, c, depth, env), self.close(store, a, depth, env), self.close(store, b, depth, env));
                store.if_(c, a, b)
            }
            Term::App(a, b) => {
                let (a, b) = (self.close(store, a, depth, env), self.close(store, b, depth, env));
                store.app(a, b)
            }
            Term::Abs(b) => {
                let b = self.close(store, b, depth + 1, env);
                store.abs(b)
            }
            Term::Rec(b) => {
                let b = self.close(store, b, depth + 1, env);
                store.rec(b)
            }
        };
        self.closed.insert((t, depth, cell), out);
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalError {
    UnboundVariable,
    TypeError,
    DivByZero,
    NotAFunction,
    /// A compiled (JIT) code path trapped; carried through so callers can
    /// compare interpreter and compiled outcomes uniformly.
    Trap,
}

pub fn eval(store: &TermStore, env: &Env, h: Hash) -> Result<Value, EvalError> {
    let mut env = env.clone();
    let mut h = h;
    loop {
        match store.resolve(h) {
            Term::Var(i) => return env.get(*i),
            Term::Lit(n) => return Ok(Value::Int(*n)),
            Term::Prim(op, a, b) => {
                let a = eval(store, &env, *a)?;
                let b = eval(store, &env, *b)?;
                let (Value::Int(x), Value::Int(y)) = (a, b) else {
                    return Err(EvalError::TypeError);
                };
                return apply_prim(*op, x, y);
            }
            Term::If(c, t, e) => {
                let Value::Int(cv) = eval(store, &env, *c)? else {
                    return Err(EvalError::TypeError);
                };
                h = if cv != 0 { *t } else { *e };
            }
            Term::Abs(body) => return Ok(Value::Closure(env.clone(), *body)),
            Term::Rec(inner) => return Ok(Value::Rec(env.clone(), *inner)),
            Term::App(f, a) => {
                let fv = eval(store, &env, *f)?;
                let av = eval(store, &env, *a)?;
                let (next_env, next_h) = apply_step(store, fv, av)?;
                env = next_env;
                h = next_h;
            }
        }
    }
}

/// Reduces applying `f` to `arg` down to the `(env, h)` pair whose
/// evaluation *is* the result -- shared by `eval`'s own tail-position
/// `App` handling (which loops on the result instead of recursing) and
/// `apply_value` below (which isn't itself in a tail position -- it's
/// driven by `apply_term`'s own, separate, bounded-by-arity loop over
/// concrete argument values -- so it just evaluates the pair directly).
/// A `Rec` value unrolls one layer (binding the recursive value itself
/// into scope) before recursing into itself; this recursion is bounded by
/// how many `Rec`-unrollings the applied value chains through, not by
/// anything that scales with a term's own loop-iteration count, so it
/// stays a plain call.
fn apply_step(store: &TermStore, f: Value, arg: Value) -> Result<(Env, Hash), EvalError> {
    match f {
        Value::Closure(env, body) => Ok((env.push(arg), body)),
        Value::Rec(env, inner) => {
            // Unroll one layer: bind the recursive value itself into scope,
            // then evaluate `inner` (typically an `Abs`, so this just makes
            // a closure) and apply as normal.
            let self_val = Value::Rec(env.clone(), inner);
            let ext = env.push(self_val);
            let fval = eval(store, &ext, inner)?;
            apply_step(store, fval, arg)
        }
        Value::Int(_) => Err(EvalError::NotAFunction),
    }
}

fn apply_prim(op: PrimOp, x: i64, y: i64) -> Result<Value, EvalError> {
    // An op with a row runs the row's value, `None` outside its domain (`%` needs `y != 0`); `Div` has no row.
    match op.row() {
        Some(r) => r.value.expect("a 2-to-1 row has a value")(64, x, y).map(Value::Int).ok_or(EvalError::DivByZero),
        None if y == 0 => Err(EvalError::DivByZero),
        None => Ok(Value::Int(x.wrapping_div(y))),
    }
}

fn apply_value(store: &TermStore, f: Value, arg: Value) -> Result<Value, EvalError> {
    let (env, h) = apply_step(store, f, arg)?;
    eval(store, &env, h)
}

/// Evaluate `h` as a (possibly zero-arity) function and apply it to `args`
/// in order. This is the interpreter-only entry point mirrored by the JIT.
pub fn apply_term(store: &TermStore, h: Hash, args: &[i64]) -> Result<i64, EvalError> {
    let mut v = eval(store, &Env::Empty, h)?;
    for &a in args {
        v = apply_value(store, v, Value::Int(a))?;
    }
    match v {
        Value::Int(n) => Ok(n),
        _ => Err(EvalError::TypeError),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::support::samples::{capturing_closure_loop, factorial, source, twice_inc_5};

    #[test]
    fn factorial_interprets_correctly() {
        let mut s = TermStore::new();
        let fact = factorial(&mut s);
        assert_eq!(apply_term(&s, fact, &[0]).unwrap(), 1);
        assert_eq!(apply_term(&s, fact, &[1]).unwrap(), 1);
        assert_eq!(apply_term(&s, fact, &[5]).unwrap(), 120);
        assert_eq!(apply_term(&s, fact, &[10]).unwrap(), 3628800);
    }

    #[test]
    fn deep_tail_recursion_does_not_overflow_the_native_stack() {
        // Comfortably past the ~8,000-10,000 levels a plain (non-
        // trampolined) recursive eval() overflows at even in release mode
        // (see this module's own docs) -- if eval's App/If handling ever
        // regresses back to recursing instead of looping on a tail call,
        // this crashes the whole test process (a real stack overflow
        // aborts, it doesn't panic cleanly), not just fails an assertion.
        // The simplest tail-recursive shape, isolating the trampoline
        // itself from any other per-iteration cost.
        let mut s = TermStore::new();
        let h = source(&mut s, "(rec f (n) (if (le n 0) 0 (f (sub n 1))))");
        assert_eq!(apply_term(&s, h, &[2_000_000]).unwrap(), 0);
    }

    #[test]
    fn deep_tail_recursion_creating_and_calling_a_fresh_closure_each_iteration_does_not_overflow() {
        // Exercises the trampoline's App/Closure-application path (not
        // just If's own tail branch) at depth.
        let mut s = TermStore::new();
        let h = capturing_closure_loop(&mut s);
        assert_eq!(apply_term(&s, h, &[100_000, 0]).unwrap(), 100_000 * 100_001 / 2);
    }

    #[test]
    fn higher_order_terms_still_work() {
        let mut s = TermStore::new();
        let applied = twice_inc_5(&mut s);
        assert_eq!(apply_term(&s, applied, &[]).unwrap(), 7);
    }

    #[test]
    fn div_by_zero_errors_instead_of_panicking() {
        let mut s = TermStore::new();
        let div = source(&mut s, "(div 1 0)");
        assert_eq!(apply_term(&s, div, &[]), Err(EvalError::DivByZero));
    }

    #[test]
    fn mod_by_zero_errors_through_the_rows_domain() {
        let mut s = TermStore::new();
        let rem = source(&mut s, "(lam (a b) (mod a b))");
        assert_eq!(apply_term(&s, rem, &[5, 0]), Err(EvalError::DivByZero));
        assert_eq!(apply_term(&s, rem, &[-7, 2]), Ok(-1));
    }

    const FACT: &str = "(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))";
    const MK: &str = "(rec f (n) (lam (g k) (if (le n 0) (g k) ((f (sub n 1)) g (add k n)))))";

    fn read(s: &mut TermStore, src: &str) -> Hash {
        crate::lang::syntax::parse(s, src).unwrap_or_else(|e| panic!("{src}: {e}"))
    }

    /// Law 1: a closed value term evaluates to a value that reads back as that term.
    #[test]
    fn readback_of_a_value_term_is_itself() {
        let rows = [
            "0",
            "-7",
            "(lam (y) (add y 1))",
            "(lam (f x) (f (f x)))",
            "(lam (a) (lam (b) (add a b)))",
            "(lam (x) (let (y x) y))",
            "(rec f () f)",
            FACT,
            MK,
        ];
        for r in rows {
            let mut s = TermStore::new();
            let h = read(&mut s, r);
            let v = eval(&s, &Env::Empty, h).unwrap_or_else(|e| panic!("{r}: {e:?}"));
            assert_eq!(readback(&mut s, &v), h, "{r}");
        }
    }

    /// Law 2: the read-back of a term's value is a closed value term that behaves as the term does.
    #[test]
    fn readback_of_a_value_behaves_as_its_term() {
        let inc = "(lam (y) (add y 1))";
        let rows: [(String, &str, &[i64], i64); 3] = [
            (format!("(let (fact {FACT}) (fact 12))"), "479001600", &[], 479001600),
            ("(let (adder (lam (a) (lam (b) (add a b)))) (adder 5))".to_string(), "(lam (v0) (add 5 v0))", &[1], 6),
            (
                format!("(let (inc {inc}) (let (twice (lam (f x) (f (f x)))) (twice inc)))"),
                "(lam (v0) (let (v1 (let (v1 v0) (add v1 1))) (add v1 1)))",
                &[5],
                7,
            ),
        ];
        for (t, text, args, want) in rows {
            let mut s = TermStore::new();
            let h = read(&mut s, &t);
            let v = eval(&s, &Env::Empty, h).unwrap();
            let r = readback(&mut s, &v);
            assert!(matches!(s.resolve(r), Term::Lit(_) | Term::Abs(_) | Term::Rec(_)), "{t}: not a value term");
            assert_eq!(crate::lang::syntax::print(&s, r), text, "{t}");
            assert_eq!(read(&mut s, text), r, "{t}: the read-back is not closed");
            assert_eq!(apply_term(&s, r, args), Ok(want), "{t}: the read-back");
            assert_eq!(apply_term(&s, h, args), Ok(want), "{t}: the term");
        }

        // a closure over the rec it was made in and that rec's argument (the probe's `sum3`); the unused `inc` binding
        // in its environment is not read
        let mut s = TermStore::new();
        let h = read(&mut s, &format!("(let (inc {inc}) (let (mk {MK}) (mk 3)))"));
        let v = eval(&s, &Env::Empty, h).unwrap();
        let r = readback(&mut s, &v);
        assert_eq!(
            crate::lang::syntax::print(&s, r),
            "(lam (v0 v1) (if (le 3 0) (v0 v1) ((rec v2 (v3 v4 v5) (if (le v3 0) (v4 v5) (v2 (sub v3 1) v4 (add v5 v3)))) (sub 3 1) v0 (add v1 3))))"
        );
        let inc = read(&mut s, inc);
        let zero = s.lit(0);
        let line = s.app2(r, inc, zero);
        assert_eq!(apply_term(&s, line, &[]), Ok(7));
    }

    /// One captured value reached along two paths at each of 40 levels is read back once: without a memo shared across
    /// the whole call (keyed by environment cell) it would take 2^40 steps. The result's tree has about 2^40 nodes over a linear number of distinct ones, so it is never printed.
    #[test]
    fn readback_shares_a_captured_value() {
        let mut src = String::from("(let (x0 (lam (a) (add a 1))) ");
        for i in 1..=40 {
            let j = i - 1;
            src.push_str(&format!("(let (p{i} (lam (a) (x{j} a))) (let (q{i} (lam (a) (x{j} (add a 0)))) (let (x{i} (lam (a) (if 1 (p{i} a) (q{i} a)))) "));
        }
        src.push_str("x40");
        src.push_str(&")".repeat(1 + 3 * 40));
        let mut s = TermStore::new();
        let h = read(&mut s, &src);
        let v = eval(&s, &Env::Empty, h).unwrap();
        let start = std::time::Instant::now();
        let r = readback(&mut s, &v);
        assert!(start.elapsed() < std::time::Duration::from_secs(2), "read-back took {:?}", start.elapsed());
        assert!(matches!(s.resolve(r), Term::Abs(_)));
        assert_eq!(apply_term(&s, r, &[1]), Ok(2));
    }
}
