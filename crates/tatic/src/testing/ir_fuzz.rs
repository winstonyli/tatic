//! Differential tests for the lowering templates (step 3 of the JIT IR
//! spec). An IR module is run two ways:
//! 1. through `lower_wat::lower` and wasmtime;
//! 2. through `decompile` and `eval::apply_term`.
//!
//! The results must agree. An interpreter `DivisionError` must match a Wasm
//! trap. The per-template tests cover each template at edge values. The
//! generator produces random well-typed, non-recursive modules.

use crate::testing::op;
use std::sync::OnceLock;

use crate::verify::decompile::decompile;
use crate::lang::eval::{apply_term, EvalError};
use crate::jit::ir::{check, Func, Module, Node, Read};
use crate::jit::lower_wat::lower;
use crate::testing::width_reach::by_width;
use crate::lang::term::{PrimOp, TermStore};

/// The edge values of a 64-bit word, also the operator table's full edge set (`jit/op_table_tests.rs`).
pub(crate) const EDGES: [i64; 8] =[i64::MIN, i64::MIN + 1, -7, -1, 0, 1, 7, i64::MAX];

fn engine() -> &'static wasmtime::Engine {
    static ENGINE: OnceLock<wasmtime::Engine> = OnceLock::new();
    ENGINE.get_or_init(wasmtime::Engine::default)
}

/// Runs `m` compiled: `Ok(value)` or `Err(())` for a trap.
fn run_wasm(m: &Module, args: &[i64]) -> Result<i64, ()> {
    let frag = lower(m, &by_width(m)).expect("a class for every closure call");
    let bytes = wat::parse_str(&frag.wat()).expect("lowered WAT parses");
    let module = wasmtime::Module::new(engine(), &bytes).expect("lowered WAT validates");
    let mut store = wasmtime::Store::new(engine(), ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).expect("instantiates");
    let f = instance.get_func(&mut store, "f").expect("exports f");
    let wargs: Vec<wasmtime::Val> = args.iter().map(|&a| wasmtime::Val::I64(a)).collect();
    let mut out = [wasmtime::Val::I64(0)];
    f.call(&mut store, &wargs, &mut out).map_err(|_| ())?;
    match out[0] {
        wasmtime::Val::I64(v) => Ok(v),
        _ => panic!("f returned a non-i64"),
    }
}

/// Runs `m` by meaning: the decompiled term, interpreted.
fn run_reference(m: &Module, args: &[i64]) -> Result<i64, EvalError> {
    let mut s = TermStore::new();
    let h = decompile(m, &mut s).expect("a well-formed module decompiles");
    apply_term(&s, h, args)
}

/// Asserts the two agree on `args`. Only a division by zero may fail, and
/// it must fail on both sides. Returns whether it did, so callers can watch
/// for the fuzzer degenerating into mostly-trapping runs (see `fuzz`).
fn agree(m: &Module, args: &[i64], what: &str) -> bool {
    check(m).unwrap_or_else(|e| panic!("{what}: test module is ill-formed: {e}"));
    let wasm = run_wasm(m, args);
    let reference = run_reference(m, args);
    match (&wasm, &reference) {
        (Ok(a), Ok(b)) if a == b => false,
        (Err(()), Err(EvalError::DivisionError)) => true,
        _ => panic!("{what}: args {args:?}: compiled {wasm:?} vs interpreted {reference:?}"),
    }
}

fn b(n: Node) -> Box<Node> {
    Box::new(n)
}
fn p(li: u32) -> Node {
    Node::Read(Read::Param(li))
}
fn e(k: u32) -> Node {
    Node::Read(Read::Env(k))
}
fn entry(arity: usize, is_rec: bool, body: Node, combinators: Vec<Func>) -> Module {
    Module { entry: Func { arity, is_rec, env_len: 0, body }, combinators }
}
fn lifted(arity: usize, env_len: usize, body: Node) -> Func {
    Func { arity, is_rec: false, env_len, body }
}

#[test]
fn arithmetic_templates_agree_at_edge_values() {
    for op in [op("add"), op("sub"), op("mul"), op("div"), op("mod")] {
        let m = entry(2, false, Node::Arith(op, b(p(0)), b(p(1))), vec![]);
        for x in EDGES {
            for y in EDGES {
                agree(&m, &[x, y], &format!("{op:?}"));
            }
        }
    }
}

#[test]
fn comparison_templates_agree_at_edge_values() {
    for cmp in [op("lt"), op("le"), op("eq")] {
        let m = entry(2, false, Node::If { cond: b(Node::Arith(cmp, b(p(0)), b(p(1)))), then: b(Node::Lit(1)), els: b(Node::Lit(0)) }, vec![]);
        for x in EDGES {
            for y in EDGES {
                agree(&m, &[x, y], &format!("{cmp:?}"));
            }
        }
    }
}

#[test]
fn tail_and_non_tail_self_call_templates_agree() {
    // rec f n acc = if n <= 0 then acc else f (n - 1) (acc + n), a loop.
    let tail = entry(
        2,
        true,
        Node::If {
            cond: b(Node::Arith(op("le"), b(p(0)), b(Node::Lit(0)))),
            then: b(p(1)),
            els: b(Node::SelfCall { args: vec![Node::Arith(op("sub"), b(p(0)), b(Node::Lit(1))), Node::Arith(op("add"), b(p(1)), b(p(0)))] }),
        },
        vec![],
    );
    // rec f n = if n <= 0 then 0 else n + f (n - 1), a real call.
    let non_tail = entry(
        1,
        true,
        Node::If {
            cond: b(Node::Arith(op("le"), b(p(0)), b(Node::Lit(0)))),
            then: b(Node::Lit(0)),
            els: b(Node::Arith(op("add"), b(p(0)), b(Node::SelfCall { args: vec![Node::Arith(op("sub"), b(p(0)), b(Node::Lit(1)))] }))),
        },
        vec![],
    );
    for n in [i64::MIN, -1, 0, 1, 2, 10, 100] {
        for acc in EDGES {
            agree(&tail, &[n, acc], "tail self-call");
        }
        agree(&non_tail, &[n], "non-tail self-call");
    }
}

/// A combinator only ever called directly takes its captures as Wasm
/// parameters (`lower_wat::direct_only`) rather than through an
/// environment pointer. These cover the slot order, recursion that
/// forwards the captures, and closures built from them.
#[test]
fn direct_only_combinator_templates_agree() {
    let rec_capturing = |tail: bool| {
        // c0 = rec g n = if n <= 0 then e0 else (e0 + g (n - 1)) or g (n - 1).
        let call = Node::SelfCall { args: vec![Node::Arith(op("sub"), b(p(0)), b(Node::Lit(1)))] };
        let els = if tail { call } else { Node::Arith(op("add"), b(e(0)), b(call)) };
        Func { arity: 1, is_rec: true, env_len: 1, body: Node::If { cond: b(Node::Arith(op("le"), b(p(0)), b(Node::Lit(0)))), then: b(e(0)), els: b(els) } }
    };
    let cases = [
        // Two captures, where swapping them changes the result.
        (
            "two captures",
            entry(
                2,
                false,
                Node::CallKnown { f: 0, env: vec![Read::Param(0), Read::Param(1)], args: vec![Node::Lit(7)] },
                vec![lifted(1, 2, Node::Arith(op("sub"), b(Node::Arith(op("sub"), b(e(0)), b(e(1)))), b(p(0))))],
            ),
        ),
        ("non-tail recursion", entry(2, false, Node::CallKnown { f: 0, env: vec![Read::Param(0)], args: vec![Node::Lit(10)] }, vec![rec_capturing(false)])),
        ("tail recursion", entry(2, false, Node::CallKnown { f: 0, env: vec![Read::Param(0)], args: vec![Node::Lit(10)] }, vec![rec_capturing(true)])),
        // A direct call made from inside one, forwarding its capture.
        (
            "direct inside direct",
            entry(
                2,
                false,
                Node::CallKnown { f: 0, env: vec![Read::Param(1)], args: vec![p(0)] },
                vec![lifted(1, 1, Node::CallKnown { f: 1, env: vec![Read::Env(0)], args: vec![p(0)] }), minus_closure()],
            ),
        ),
        // An escaping closure built from one's capture.
        (
            "closure inside direct",
            entry(
                2,
                false,
                Node::CallKnown { f: 0, env: vec![Read::Param(1)], args: vec![p(0)] },
                vec![lifted(1, 1, Node::CallUnknown { callee: b(Node::MakeClosure { f: 1, env: vec![Read::Env(0)] }), args: vec![p(0)] }), minus_closure()],
            ),
        ),
    ];
    for (what, m) in &cases {
        for x in EDGES {
            agree(m, &[x, 3], what);
            agree(m, &[3, x], what);
        }
    }
}

/// `\x. (\y. x - y)` as `$c0`, capturing `x` in slot 0.
fn minus_closure() -> Func {
    lifted(1, 1, Node::Arith(op("sub"), b(e(0)), b(p(0))))
}

#[test]
fn closure_templates_agree() {
    // A known call with an environment.
    let known = entry(1, false, Node::CallKnown { f: 0, env: vec![Read::Param(0)], args: vec![Node::Lit(5)] }, vec![minus_closure()]);
    // An unknown call on a freshly built closure.
    let unknown = entry(
        1,
        false,
        Node::CallUnknown { callee: b(Node::MakeClosure { f: 0, env: vec![Read::Param(0)] }), args: vec![Node::Lit(3)] },
        vec![minus_closure()],
    );
    // Over-application: $c0 returns the closure $c1 over its argument.
    let over = entry(
        1,
        false,
        Node::CallUnknown { callee: b(Node::CallKnown { f: 0, env: vec![], args: vec![p(0)] }), args: vec![Node::Lit(4)] },
        vec![lifted(1, 0, Node::MakeClosure { f: 1, env: vec![Read::Param(0)] }), minus_closure()],
    );
    // A three-argument closure.
    let three = entry(
        1,
        false,
        Node::CallUnknown {
            callee: b(Node::MakeClosure { f: 0, env: vec![Read::Param(0)] }),
            args: vec![Node::Lit(1), Node::Lit(20), Node::Lit(300)],
        },
        vec![lifted(3, 1, Node::Arith(op("sub"), b(Node::Arith(op("sub"), b(Node::Arith(op("sub"), b(e(0)), b(p(0)))), b(p(1)))), b(p(2))))],
    );
    // A four-argument closure, the top of the spec's 1-4 arity range.
    let four = entry(
        1,
        false,
        Node::CallUnknown {
            callee: b(Node::MakeClosure { f: 0, env: vec![Read::Param(0)] }),
            args: vec![Node::Lit(1), Node::Lit(20), Node::Lit(300), Node::Lit(4000)],
        },
        vec![lifted(
            4,
            1,
            Node::Arith(
                op("sub"),
                b(Node::Arith(op("sub"), b(Node::Arith(op("sub"), b(Node::Arith(op("sub"), b(e(0)), b(p(0)))), b(p(1)))), b(p(2)))),
                b(p(3)),
            ),
        )],
    );
    for x in EDGES {
        for (m, what) in [
            (&known, "known call"),
            (&unknown, "unknown call"),
            (&over, "over-application"),
            (&three, "three-argument call"),
            (&four, "four-argument call"),
        ] {
            agree(m, &[x], what);
        }
    }
}

// ---- Random well-typed IR ---------------------------------------------

/// The `tatic-rng` crate's SplitMix64 stream, drawn in `usize` and percent.
struct Rng(tatic_rng::SplitMix64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0.next_u64()
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

/// A value's type. Every closure takes `Int` arguments and returns `Int`,
/// which keeps every generated `CallUnknown` well-typed, so the interpreter
/// never type-errors on a correct module.
#[derive(Clone, Copy, PartialEq)]
enum Ty {
    Int,
    Clo(usize),
}

/// The function being generated: the types of its readable values.
struct Scope {
    reads: Vec<(Read, Ty)>,
}

struct Gen<'r> {
    rng: &'r mut Rng,
    combinators: Vec<Func>,
    /// The operators of an arithmetic node, and of an `if`'s condition.
    arith: &'r [PrimOp],
    cmps: &'r [PrimOp],
}

/// The operators a generator draws: the eight of the pinned draws (`add` to `mod`, then `lt`, `le`, `eq` for a
/// condition), or every row of the operator table in both places.
struct Ops {
    arith: Vec<PrimOp>,
    cmps: Vec<PrimOp>,
}

impl Ops {
    fn pinned() -> Ops {
        Ops { arith: ["add", "sub", "mul", "div", "mod"].map(op).to_vec(), cmps: ["lt", "le", "eq"].map(op).to_vec() }
    }

    fn every_operator() -> Ops {
        Ops { arith: PrimOp::all(), cmps: PrimOp::all() }
    }
}

impl Gen<'_> {
    fn reads_of(&self, sc: &Scope, ty: Ty) -> Vec<Read> {
        sc.reads.iter().filter(|(_, t)| *t == ty).map(|(r, _)| *r).collect()
    }

    fn int(&mut self, sc: &Scope, depth: u32) -> Node {
        let ints = self.reads_of(sc, Ty::Int);
        let leaf = depth == 0 || self.rng.chance(30);
        if leaf {
            if !ints.is_empty() && self.rng.chance(60) {
                return Node::Read(ints[self.rng.below(ints.len())]);
            }
            return Node::Lit(if self.rng.chance(50) { EDGES[self.rng.below(EDGES.len())] } else { self.rng.below(10) as i64 - 3 });
        }
        match self.rng.below(5) {
            0 => {
                let op = self.arith[self.rng.below(self.arith.len())];
                Node::Arith(op, Box::new(self.int(sc, depth - 1)), Box::new(self.int(sc, depth - 1)))
            }
            1 => {
                let cmp = self.cmps[self.rng.below(self.cmps.len())];
                Node::If {
                    cond: Box::new(Node::Arith(cmp, Box::new(self.int(sc, depth - 1)), Box::new(self.int(sc, depth - 1)))),
                    then: Box::new(self.int(sc, depth - 1)),
                    els: Box::new(self.int(sc, depth - 1)),
                }
            }
            2 => {
                // Up to the spec's arity-4 ceiling.
                let k = 1 + self.rng.below(4);
                let callee = self.clo(sc, k, depth - 1);
                let args = (0..k).map(|_| self.int(sc, depth - 1)).collect();
                Node::CallUnknown { callee: Box::new(callee), args }
            }
            _ => {
                // A known call to a fresh Int-returning lambda. It may take
                // one closure-typed parameter, which exercises reading a
                // closure out of a local.
                let k = 1 + self.rng.below(3);
                let mut params = vec![Ty::Int; k];
                if self.rng.chance(40) {
                    params[self.rng.below(k)] = Ty::Clo(1 + self.rng.below(2));
                }
                let (f, env) = self.fresh_lambda(sc, &params, depth - 1);
                let args = params
                    .iter()
                    .map(|&t| match t {
                        Ty::Int => self.int(sc, depth - 1),
                        Ty::Clo(j) => self.clo(sc, j, depth - 1),
                    })
                    .collect();
                Node::CallKnown { f, env, args }
            }
        }
    }

    /// A closure value taking `k` Ints.
    fn clo(&mut self, sc: &Scope, k: usize, depth: u32) -> Node {
        let own = self.reads_of(sc, Ty::Clo(k));
        if !own.is_empty() && self.rng.chance(50) {
            return Node::Read(own[self.rng.below(own.len())]);
        }
        match self.rng.below(2) {
            0 => {
                let (f, env) = self.fresh_lambda(sc, &vec![Ty::Int; k], depth);
                Node::MakeClosure { f, env }
            }
            _ => {
                // Over-application's callee: a known call returning a
                // closure.
                let (f, env) = self.fresh_closure_returning(sc, k, depth);
                Node::CallKnown { f, env, args: vec![self.int(sc, depth.saturating_sub(1))] }
            }
        }
    }

    /// Registers a new lambda with parameter types `params` (local `li` has
    /// type `params[li]`), capturing a random subset of `sc`'s reads. It
    /// returns its index and the environment its building site passes.
    fn fresh_lambda(&mut self, sc: &Scope, params: &[Ty], depth: u32) -> (usize, Vec<Read>) {
        let (idx, env, inner) = self.open(sc, params);
        let body = self.int(&inner, depth);
        self.close(idx, params.len(), env.len(), body);
        (idx, env)
    }

    /// Like `fresh_lambda`, with one Int parameter and a body that
    /// returns a `Clo(k)`.
    fn fresh_closure_returning(&mut self, sc: &Scope, k: usize, depth: u32) -> (usize, Vec<Read>) {
        let (idx, env, inner) = self.open(sc, &[Ty::Int]);
        let body = self.clo(&inner, k, depth.saturating_sub(1));
        self.close(idx, 1, env.len(), body);
        (idx, env)
    }

    fn open(&mut self, sc: &Scope, params: &[Ty]) -> (usize, Vec<Read>, Scope) {
        let idx = self.combinators.len();
        self.combinators.push(Func { arity: 0, is_rec: false, env_len: 0, body: Node::Lit(0) }); // placeholder, filled by `close`
        let captured: Vec<(Read, Ty)> = sc.reads.iter().copied().filter(|_| self.rng.chance(50)).collect();
        let env: Vec<Read> = captured.iter().map(|(r, _)| *r).collect();
        let mut inner = Scope { reads: Vec::new() };
        for (li, &t) in params.iter().enumerate() {
            inner.reads.push((Read::Param(li as u32), t));
        }
        for (k, &(_, t)) in captured.iter().enumerate() {
            inner.reads.push((Read::Env(k as u32), t));
        }
        (idx, env, inner)
    }

    fn close(&mut self, idx: usize, arity: usize, env_len: usize, body: Node) {
        self.combinators[idx] = Func { arity, is_rec: false, env_len, body };
    }
}

fn random_module(rng: &mut Rng, ops: &Ops) -> Module {
    let arity = rng.below(3);
    let mut g = Gen { rng, combinators: Vec::new(), arith: &ops.arith, cmps: &ops.cmps };
    let sc = Scope { reads: (0..arity).map(|li| (Read::Param(li as u32), Ty::Int)).collect() };
    let body = g.int(&sc, 4);
    Module { entry: Func { arity, is_rec: false, env_len: 0, body }, combinators: g.combinators }
}

fn fuzz(seeds: u64, ops: &Ops) {
    let mut runs: u64 = 0;
    let mut both_err: u64 = 0;
    for seed in 0..seeds {
        // A fresh `Rng` per seed, not one carried across the loop: a
        // failure's message names only `seed`, so reproducing it must not
        // require replaying every earlier iteration's draws first.
        let mut rng = Rng(tatic_rng::SplitMix64::new(0x7A71C_u64.wrapping_add(seed.wrapping_mul(0x9E3779B97F4A7C15))));
        let m = random_module(&mut rng, ops);
        check(&m).unwrap_or_else(|e| panic!("seed {seed}: the generator produced an ill-formed module: {e}"));
        for _ in 0..3 {
            let args: Vec<i64> = (0..m.entry.arity).map(|_| EDGES[rng.below(EDGES.len())]).collect();
            runs += 1;
            if agree(&m, &args, &format!("random module, seed {seed}")) {
                both_err += 1;
            }
        }
    }
    // Measured: 26/450 (5.8%) at 150 seeds, 1471/15000 (9.8%) at 5000 seeds.
    // A ceiling well above that catches the fuzzer degenerating into mostly
    // division-by-zero (e.g. a generator change that stops producing
    // interesting non-trapping values) without being sensitive to the
    // ordinary variation between runs.
    assert!(both_err * 5 <= runs, "too many both-sides-error runs: {both_err}/{runs} (over 20%)");
}

#[test]
fn random_well_typed_modules_agree() {
    fuzz(150, &Ops::pinned());
}

/// The same fuzz with every row of the operator table drawn, as an arithmetic node and as an `if`'s condition.
#[test]
fn random_well_typed_modules_drawing_every_operator_agree() {
    fuzz(150, &Ops::every_operator());
}

/// The long run, in release: `cargo test --release --lib ir_fuzz -- --ignored`.
#[test]
#[ignore]
fn random_well_typed_modules_agree_long() {
    fuzz(5000, &Ops::pinned());
}

/// The long run of the every-operator fuzz.
#[test]
#[ignore]
fn random_well_typed_modules_drawing_every_operator_agree_long() {
    fuzz(5000, &Ops::every_operator());
}
