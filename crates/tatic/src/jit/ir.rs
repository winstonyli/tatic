//! The JIT's intermediate representation, between `compile.rs`'s term
//! analysis (`compile::build`) and `lower_wat.rs`'s WAT templates. It is
//! closure-converted but representation-neutral. It records which function,
//! which local, which environment slot and which kind of call. How a
//! closure is packed, where its environment lives and which scratch locals
//! a template uses are left to the lowering. See
//! `docs/superpowers/specs/2026-09-23-jit-ir-design.md` for why this level
//! was chosen, and for what the decompiler (`decompile.rs`, step 2) checks
//! against it.
//!
//! Every field is either read by both the lowering and the decompiler,
//! read by the decompiler alone and unable to change runtime meaning, or
//! read by the lowering alone as a representation choice that `check`
//! validates. This is the spec's "field parity". It is what keeps the
//! step-2 decompile check from being vacuous.

use hashbrown::{HashMap, HashSet};

use crate::jit::shape::is_comparison;
use crate::lang::term::PrimOp;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Module {
    /// `$f`. It never has an environment.
    pub entry: Func,
    /// Position is table index is the `$c{idx}` name.
    pub combinators: Vec<Combinator>,
    pub dispatch: Dispatch,
}

/// How a `CallUnknown` is lowered. It is one choice for the whole module:
/// `typing.rs`'s simple types don't record arity, so nothing here proves
/// that a closure value never reaches a variable called at another arity.
/// `Curried` is required as soon as any variable anywhere is, unless the
/// module is unary (`Module::unary`): then `compile::build` nests every
/// closure call into one-argument calls (up to `MAX_NEST` arguments) and
/// keeps `Fast`. Under `Fast` a mismatch traps; `jit.rs` keeps such a
/// fragment out through the universal-proof gate (`docs/related-work/` §40).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Dispatch {
    Fast,
    Curried,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Combinator {
    /// A lambda literal, closure-converted.
    Lifted(Func),
    /// A partial-application wrapper for combinator `root` with `supplied`
    /// of its arguments already given. Its body is a fixed lowering
    /// template (`emit_pap_wrapper`), so the IR holds none.
    Pap { root: usize, supplied: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Func {
    pub arity: usize,
    pub is_rec: bool,
    /// Number of environment slots. Every site that builds this function's
    /// closure supplies exactly this many.
    pub env_len: usize,
    pub body: Node,
}

/// A value read: one of the function's own parameters (its `li`-th, counted after the env words: wasm local
/// `env_len + li`, which is *not* the de Bruijn index -- see `shape::local_index`), or an environment slot (a leading
/// local of a `Direct` record, a load from the env pointer in local 0 of a `Pointer` one).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Read {
    Param(u32),
    Env(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Node {
    Lit(i64),
    Read(Read),
    Arith(PrimOp, Box<Node>, Box<Node>),
    If { cmp: PrimOp, a: Box<Node>, b: Box<Node>, then: Box<Node>, els: Box<Node> },
    /// A call back into the enclosing recursive function; in tail position it
    /// becomes the loop form (`lower_wat.rs#loop_form`), elsewhere it prints `call`.
    SelfCall { args: Vec<Node> },
    /// A saturated call to a statically known combinator.
    CallKnown { f: usize, env: Vec<Read>, args: Vec<Node> },
    /// A call through a closure value of unknown arity. Over-application is
    /// `CallUnknown { callee: CallKnown{..}, .. }`, not a node of its own.
    CallUnknown { callee: Box<Node>, args: Vec<Node> },
    MakeClosure { f: usize, env: Vec<Read> },
    /// A partial application: the wrapper's closure over `root`'s
    /// environment plus the supplied arguments.
    MakePap { wrapper: usize, root_env: Vec<Read>, args: Vec<Node> },
}

impl Node {
    /// Every direct child node, in evaluation order. Environments hold
    /// `Read`s, not nodes, so they are not included.
    pub(crate) fn children(&self) -> Vec<&Node> {
        match self {
            Node::Lit(_) | Node::Read(_) | Node::MakeClosure { .. } => vec![],
            Node::Arith(_, a, b) => vec![&**a, &**b],
            Node::If { a, b, then, els, .. } => vec![&**a, &**b, &**then, &**els],
            Node::SelfCall { args, .. } | Node::CallKnown { args, .. } | Node::MakePap { args, .. } => args.iter().collect(),
            Node::CallUnknown { callee, args } => std::iter::once(&**callee).chain(args).collect(),
        }
    }

    /// `children`, mutably, in the same order.
    pub(crate) fn children_mut(&mut self) -> Vec<&mut Node> {
        match self {
            Node::Lit(_) | Node::Read(_) | Node::MakeClosure { .. } => vec![],
            Node::Arith(_, a, b) => vec![&mut **a, &mut **b],
            Node::If { a, b, then, els, .. } => vec![&mut **a, &mut **b, &mut **then, &mut **els],
            Node::SelfCall { args, .. } | Node::CallKnown { args, .. } | Node::MakePap { args, .. } => args.iter_mut().collect(),
            Node::CallUnknown { callee, args } => std::iter::once(&mut **callee).chain(args.iter_mut()).collect(),
        }
    }
}

/// The most arguments a closure call of a unary module (`Module::unary`) is nested for. Under `Fast` the lowering
/// evaluates a non-`Read` callee twice (once for the environment half of the closure word, once for the table index),
/// so a k-argument call nested into k one-argument calls makes `2^k - 1` `call_indirect`s and runs its `j`-th argument
/// `2^(k-j)` times. Past this a unary module keeps its flat calls (and the gate does not read them nested). A stopgap:
/// PARKED "Nested closure calls double per argument".
pub(crate) const MAX_NEST: usize = 3;

impl Module {
    /// `$f`, then every `Lifted` combinator in index order.
    pub(crate) fn funcs(&self) -> impl Iterator<Item = &Func> {
        std::iter::once(&self.entry).chain(self.combinators.iter().filter_map(|c| match c {
            Combinator::Lifted(f) => Some(f),
            Combinator::Pap { .. } => None,
        }))
    }

    /// `funcs`, mutably, in the same order.
    pub(crate) fn funcs_mut(&mut self) -> Vec<&mut Func> {
        std::iter::once(&mut self.entry)
            .chain(self.combinators.iter_mut().filter_map(|c| match c {
                Combinator::Lifted(f) => Some(f),
                Combinator::Pap { .. } => None,
            }))
            .collect()
    }

    /// Every combinator that is packed into a closure value somewhere, as
    /// opposed to only ever being called directly.
    pub(crate) fn used_as_bare_value(&self) -> HashSet<usize> {
        fn go(n: &Node, out: &mut HashSet<usize>) {
            match n {
                Node::MakeClosure { f, .. } => {
                    out.insert(*f);
                }
                Node::MakePap { wrapper, .. } => {
                    out.insert(*wrapper);
                }
                _ => {}
            }
            for c in n.children() {
                go(c, out);
            }
        }
        let mut out = HashSet::new();
        for f in self.funcs() {
            go(&f.body, &mut out);
        }
        out
    }

    /// Every closure value is a lambda literal of arity 1 (there is no partial-application wrapper): a k-argument
    /// `CallUnknown` is then the same as k nested one-argument ones (`compile::build` nests them), and no nested call
    /// can reach a closure of another arity. A combinator only ever called directly is never a closure value, so its
    /// arity does not count.
    pub(crate) fn unary(&self) -> bool {
        !self.combinators.iter().any(|c| matches!(c, Combinator::Pap { .. }))
            && self.used_as_bare_value().into_iter().all(|i| matches!(&self.combinators[i], Combinator::Lifted(f) if f.arity == 1))
    }
}

/// Checks the spec's well-formedness rules. The lowering assumes every one
/// of them and does not re-check. A failure means a builder bug; the term
/// is rejected, never miscompiled.
pub(crate) fn check(m: &Module) -> Result<(), String> {
    if m.entry.env_len != 0 {
        return Err("$f has an environment".into());
    }
    check_func(m, &m.entry).map_err(|e| format!("$f: {e}"))?;
    for (idx, c) in m.combinators.iter().enumerate() {
        match c {
            Combinator::Lifted(f) => {
                // A lambda literal binds at least one argument. The curried
                // dispatch's stage chain (`emit_curried_stages`) has no
                // stage 0 for a nullary combinator.
                if f.arity == 0 {
                    return Err(format!("$c{idx}: a lambda of arity 0"));
                }
                check_func(m, f).map_err(|e| format!("$c{idx}: {e}"))?
            }
            Combinator::Pap { root, supplied } => {
                let r = lifted(m, *root)?;
                if *supplied == 0 || *supplied >= r.arity {
                    return Err(format!("$c{idx}: a partial application supplying {supplied} of {} arguments", r.arity));
                }
            }
        }
    }
    check_acyclic(m)?;
    Ok(())
}

/// Every combinator index a node directly closes over: `CallKnown`/
/// `MakeClosure`'s `f`, or (through a `Pap` wrapper) its `root`. `SelfCall`
/// is not an edge here: it denotes the enclosing function through a bound
/// variable, never a fresh closure over it.
fn combinator_targets(m: &Module, n: &Node, out: &mut Vec<usize>) {
    match n {
        Node::CallKnown { f, .. } | Node::MakeClosure { f, .. } => out.push(*f),
        Node::MakePap { wrapper, .. } => {
            // `check_node` (run by `check_func`, above `check_acyclic` in
            // `check`) already rejects a `wrapper` that isn't a `Pap`, so
            // this `if let` never actually skips on check-passing input --
            // it stays an `if let` rather than an unwrap because this
            // function has no way to fail, and isn't itself the check.
            if let Some(Combinator::Pap { root, .. }) = m.combinators.get(*wrapper) {
                out.push(*root);
            }
        }
        _ => {}
    }
    for c in n.children() {
        combinator_targets(m, c, out);
    }
}

/// The combinator reference graph -- `Lifted` bodies, followed through
/// `CallKnown`/`MakeClosure`/`MakePap` -- must be acyclic. `SelfCall` is the
/// only way a function refers to itself, so a lambda literal's own term
/// never contains itself, and the builder can never produce a cycle here.
/// `decompile`'s `closure` only memoises a combinator's hash *after*
/// rebuilding its body, so a cyclic reference would make it recurse
/// forever; nothing about lowering a closure needs a cycle either.
fn check_acyclic(m: &Module) -> Result<(), String> {
    #[derive(Clone, Copy, PartialEq)]
    enum Color {
        White,
        Grey,
        Black,
    }
    fn visit(m: &Module, i: usize, color: &mut [Color]) -> Result<(), String> {
        match color[i] {
            Color::Grey => return Err(format!("$c{i} refers to itself")),
            Color::Black => return Ok(()),
            Color::White => {}
        }
        color[i] = Color::Grey;
        if let Some(Combinator::Lifted(f)) = m.combinators.get(i) {
            let mut targets = vec![];
            combinator_targets(m, &f.body, &mut targets);
            for j in targets {
                if j < color.len() {
                    visit(m, j, color)?;
                }
            }
        }
        color[i] = Color::Black;
        Ok(())
    }
    let mut color = vec![Color::White; m.combinators.len()];
    (0..m.combinators.len()).try_for_each(|i| visit(m, i, &mut color))
}

fn lifted(m: &Module, idx: usize) -> Result<&Func, String> {
    match m.combinators.get(idx) {
        Some(Combinator::Lifted(f)) => Ok(f),
        Some(Combinator::Pap { .. }) => Err(format!("$c{idx} is a partial-application wrapper, not a lambda")),
        None => Err(format!("there is no $c{idx}")),
    }
}

fn check_func(m: &Module, f: &Func) -> Result<(), String> {
    // A nullary recursive function's self-call would call itself with no
    // argument to change: an infinite loop (`shape::peel` never builds one
    // either).
    if f.is_rec && f.arity == 0 {
        return Err("a recursive function of arity 0".into());
    }
    check_node(m, f, &f.body, &mut HashMap::new())
}

fn check_read(f: &Func, r: Read) -> Result<(), String> {
    match r {
        Read::Param(li) if (li as usize) < f.arity => Ok(()),
        Read::Env(k) if (k as usize) < f.env_len => Ok(()),
        _ => Err(format!("{r:?} is out of range (arity {}, env_len {})", f.arity, f.env_len)),
    }
}

fn check_env(f: &Func, expected_len: usize, env: &[Read]) -> Result<(), String> {
    if env.len() != expected_len {
        return Err(format!("an environment of {} slots for a function expecting {expected_len}", env.len()));
    }
    env.iter().try_for_each(|r| check_read(f, *r))
}

/// `callee_arities` records, for this function, how many arguments each
/// `Read` callee has been applied to so far. Under `Dispatch::Fast` they
/// must all agree.
fn check_node(m: &Module, f: &Func, n: &Node, callee_arities: &mut HashMap<Read, usize>) -> Result<(), String> {
    match n {
        Node::Lit(_) => {}
        Node::Read(r) => check_read(f, *r)?,
        Node::Arith(op, ..) => {
            if is_comparison(*op) {
                return Err(format!("{op:?} used as arithmetic"));
            }
        }
        Node::If { cmp, .. } => {
            if !is_comparison(*cmp) {
                return Err(format!("{cmp:?} used as a condition"));
            }
        }
        Node::SelfCall { args } => {
            if !f.is_rec {
                return Err("a self-call in a non-recursive function".into());
            }
            if args.len() != f.arity {
                return Err(format!("a self-call with {} of {} arguments", args.len(), f.arity));
            }
        }
        Node::CallKnown { f: g, env, args } => {
            let gf = lifted(m, *g)?;
            if args.len() != gf.arity {
                return Err(format!("a known call to $c{g} with {} of {} arguments", args.len(), gf.arity));
            }
            check_env(f, gf.env_len, env)?;
        }
        Node::CallUnknown { callee, args } => {
            // With no arguments the lowering still emits a call, while the
            // decompiler would read the bare callee: the two would disagree.
            if args.is_empty() {
                return Err("an unknown call with no arguments".into());
            }
            if m.dispatch == Dispatch::Fast
                && let Node::Read(r) = **callee
            {
                let k = *callee_arities.entry(r).or_insert(args.len());
                if k != args.len() {
                    return Err(format!("{r:?} called with both {k} and {} arguments under Fast dispatch", args.len()));
                }
            }
        }
        Node::MakeClosure { f: g, env } => check_env(f, lifted(m, *g)?.env_len, env)?,
        Node::MakePap { wrapper, root_env, args } => {
            let Some(Combinator::Pap { root, supplied }) = m.combinators.get(*wrapper) else {
                return Err(format!("$c{wrapper} is not a partial-application wrapper"));
            };
            if *supplied != args.len() {
                return Err(format!("a partial application of $c{wrapper} with {} arguments, but it supplies {supplied}", args.len()));
            }
            check_env(f, lifted(m, *root)?.env_len, root_env)?;
        }
    }
    n.children().into_iter().try_for_each(|c| check_node(m, f, c, callee_arities))
}

/// Hand-built terms together with the IR `compile::build` must produce for
/// them. `compile`'s tests use them to pin the builder. `lower_wat`'s
/// tests check that each fixture's IR lowers to the same WAT as the
/// builder's IR for the term, which overlaps
/// `compile::tests::build_produces_the_hand_built_ir_for_each_fixture`;
/// the independent pin on the lowering is `tests/golden_wat.rs`.
#[cfg(test)]
pub(crate) mod fixtures {
    use super::*;
    use crate::lang::term::{Hash, TermStore};

    fn b(n: Node) -> Box<Node> {
        Box::new(n)
    }

    /// `rec f n = if n <= 1 then 1 else n * f(n - 1)`
    pub(crate) fn factorial() -> (TermStore, Hash, Module) {
        let mut s = TermStore::new();
        let h = crate::support::samples::factorial(&mut s);
        let p0 = || Node::Read(Read::Param(0));
        let m = Module {
            entry: Func {
                arity: 1,
                is_rec: true,
                env_len: 0,
                body: Node::If {
                    cmp: PrimOp::Le,
                    a: b(p0()),
                    b: b(Node::Lit(1)),
                    then: b(Node::Lit(1)),
                    els: b(Node::Arith(
                        PrimOp::Mul,
                        b(p0()),
                        b(Node::SelfCall { args: vec![Node::Arith(PrimOp::Sub, b(p0()), b(Node::Lit(1)))] }),
                    )),
                },
            },
            combinators: vec![],
            dispatch: Dispatch::Fast,
        };
        (s, h, m)
    }

    /// `\f x. f (f x)`: `f` is `Var(1)` (local `$p0`), `x` is `Var(0)` (`$p1`).
    pub(crate) fn twice() -> (TermStore, Hash, Module) {
        let mut s = TermStore::new();
        let h = crate::support::samples::twice(&mut s);
        let f = || b(Node::Read(Read::Param(0)));
        let m = Module {
            entry: Func {
                arity: 2,
                is_rec: false,
                env_len: 0,
                body: Node::CallUnknown { callee: f(), args: vec![Node::CallUnknown { callee: f(), args: vec![Node::Read(Read::Param(1))] }] },
            },
            combinators: vec![],
            dispatch: Dispatch::Fast,
        };
        (s, h, m)
    }

    /// `(\f x. f (f x)) (\y. y + 1) 5`: `twice` becomes `$c0`, called
    /// directly; `inc` becomes `$c1`, passed as a closure value.
    pub(crate) fn twice_inc() -> (TermStore, Hash, Module) {
        let mut s = TermStore::new();
        let h = crate::support::samples::twice_inc_5(&mut s);
        let (_, _, twice_ir) = twice();
        let m = Module {
            entry: Func {
                arity: 0,
                is_rec: false,
                env_len: 0,
                body: Node::CallKnown { f: 0, env: vec![], args: vec![Node::MakeClosure { f: 1, env: vec![] }, Node::Lit(5)] },
            },
            combinators: vec![
                Combinator::Lifted(twice_ir.entry),
                Combinator::Lifted(Func {
                    arity: 1,
                    is_rec: false,
                    env_len: 0,
                    body: Node::Arith(PrimOp::Add, b(Node::Read(Read::Param(0))), b(Node::Lit(1))),
                }),
            ],
            dispatch: Dispatch::Fast,
        };
        (s, h, m)
    }
}

#[cfg(test)]
mod tests {
    use super::fixtures::*;
    use super::*;

    fn lit(n: i64) -> Box<Node> {
        Box::new(Node::Lit(n))
    }

    fn with_entry(body: Node, arity: usize, is_rec: bool) -> Module {
        Module { entry: Func { arity, is_rec, env_len: 0, body }, combinators: vec![], dispatch: Dispatch::Fast }
    }

    fn rejects(m: &Module, needle: &str) {
        let err = check(m).expect_err("should be ill-formed");
        assert!(err.contains(needle), "expected an error mentioning {needle:?}, got {err:?}");
    }

    #[test]
    fn funcs_enumerates_the_entry_then_every_lifted_combinator_in_order() {
        let (_, _, m) = twice_inc();
        let funcs: Vec<&Func> = m.funcs().collect();
        assert_eq!(funcs.len(), 3);
        assert!(std::ptr::eq(funcs[0], &m.entry));
        let Combinator::Lifted(c0) = &m.combinators[0] else { panic!("expected $c0 to be lifted") };
        let Combinator::Lifted(c1) = &m.combinators[1] else { panic!("expected $c1 to be lifted") };
        assert!(std::ptr::eq(funcs[1], c0));
        assert!(std::ptr::eq(funcs[2], c1));
    }

    #[test]
    fn every_fixture_is_well_formed() {
        for (_, _, m) in [factorial(), twice(), twice_inc()] {
            check(&m).unwrap();
        }
    }

    #[test]
    fn the_entry_function_cannot_have_an_environment() {
        let (_, _, mut m) = factorial();
        m.entry.env_len = 1;
        rejects(&m, "has an environment");
    }

    #[test]
    fn a_read_must_be_in_range() {
        rejects(&with_entry(Node::Read(Read::Param(1)), 1, false), "out of range");
        rejects(&with_entry(Node::Read(Read::Env(0)), 1, false), "out of range");
    }

    #[test]
    fn a_comparison_is_not_arithmetic_and_arithmetic_is_not_a_condition() {
        rejects(&with_entry(Node::Arith(PrimOp::Lt, lit(1), lit(2)), 0, false), "used as arithmetic");
        let bad_if = Node::If { cmp: PrimOp::Add, a: lit(1), b: lit(2), then: lit(3), els: lit(4) };
        rejects(&with_entry(bad_if, 0, false), "used as a condition");
    }

    #[test]
    fn a_self_call_needs_a_recursive_function_and_saturation() {
        let call = || Node::SelfCall { args: vec![Node::Lit(0)] };
        rejects(&with_entry(call(), 1, false), "non-recursive");
        rejects(&with_entry(Node::SelfCall { args: vec![] }, 1, true), "0 of 1");
        check(&with_entry(Node::Arith(PrimOp::Add, Box::new(call()), lit(1)), 1, true)).unwrap();
        check(&with_entry(call(), 1, true)).unwrap();
        let in_branch = Node::If { cmp: PrimOp::Lt, a: lit(0), b: lit(1), then: Box::new(call()), els: lit(2) };
        check(&with_entry(in_branch, 1, true)).unwrap();
    }

    #[test]
    fn a_known_call_must_saturate_a_lambda_with_a_matching_environment() {
        let (_, _, mut m) = twice_inc();
        m.entry.body = Node::CallKnown { f: 0, env: vec![], args: vec![Node::Lit(5)] };
        rejects(&m, "1 of 2");
        m.entry.body = Node::MakeClosure { f: 1, env: vec![Read::Param(0)] };
        m.entry.arity = 1;
        rejects(&m, "environment of 1 slots");
        m.combinators.push(Combinator::Pap { root: 0, supplied: 1 });
        m.entry.body = Node::CallKnown { f: 2, env: vec![], args: vec![Node::Lit(1)] };
        rejects(&m, "not a lambda");
    }

    #[test]
    fn a_partial_application_must_match_its_wrapper() {
        let (_, _, mut m) = twice_inc();
        m.combinators.push(Combinator::Pap { root: 0, supplied: 1 });
        m.entry.body = Node::MakePap { wrapper: 2, root_env: vec![], args: vec![Node::Lit(1), Node::Lit(2)] };
        rejects(&m, "it supplies 1");
        m.entry.body = Node::MakePap { wrapper: 1, root_env: vec![], args: vec![Node::Lit(1)] };
        rejects(&m, "not a partial-application wrapper");
        m.entry.body = Node::Lit(0);
        m.combinators[2] = Combinator::Pap { root: 0, supplied: 2 };
        rejects(&m, "supplying 2 of 2");
    }

    #[test]
    fn a_lambda_binds_at_least_one_argument() {
        let (_, _, mut m) = twice_inc();
        m.combinators[1] = Combinator::Lifted(Func { arity: 0, is_rec: false, env_len: 0, body: Node::Lit(1) });
        m.dispatch = Dispatch::Curried;
        rejects(&m, "a lambda of arity 0");
    }

    #[test]
    fn a_recursive_function_binds_at_least_one_argument() {
        // Would call itself forever with nothing to change.
        rejects(&with_entry(Node::SelfCall { args: vec![] }, 0, true), "recursive function of arity 0");
        // A nullary entry is fine when it is not recursive.
        check(&with_entry(Node::Lit(1), 0, false)).unwrap();
    }

    #[test]
    fn an_unknown_call_has_at_least_one_argument() {
        let call = Node::CallUnknown { callee: Box::new(Node::Read(Read::Param(0))), args: vec![] };
        rejects(&with_entry(call, 1, false), "unknown call with no arguments");
    }

    #[test]
    fn a_partial_application_wrapper_needs_a_lambda_root() {
        let (_, _, mut m) = twice_inc();
        m.combinators.push(Combinator::Pap { root: 0, supplied: 1 });
        m.combinators.push(Combinator::Pap { root: 2, supplied: 1 });
        rejects(&m, "$c2 is a partial-application wrapper, not a lambda");
    }

    #[test]
    fn a_partial_application_carries_its_roots_environment() {
        let (_, _, mut m) = twice_inc();
        m.combinators.push(Combinator::Pap { root: 0, supplied: 1 });
        m.entry.arity = 1;
        m.entry.body = Node::MakePap { wrapper: 2, root_env: vec![Read::Param(0)], args: vec![Node::Lit(1)] };
        rejects(&m, "environment of 1 slots for a function expecting 0");
    }

    #[test]
    fn a_closure_points_at_a_lambda() {
        let (_, _, mut m) = twice_inc();
        m.combinators.push(Combinator::Pap { root: 0, supplied: 1 });
        m.entry.body = Node::MakeClosure { f: 2, env: vec![] };
        rejects(&m, "$c2 is a partial-application wrapper, not a lambda");
    }

    #[test]
    fn fast_dispatch_needs_one_arity_per_callee() {
        let p0 = || Box::new(Node::Read(Read::Param(0)));
        let one = Node::CallUnknown { callee: p0(), args: vec![Node::Lit(1)] };
        let two = Node::CallUnknown { callee: p0(), args: vec![Node::Lit(1), Node::Lit(2)] };
        let mut m = with_entry(Node::Arith(PrimOp::Add, Box::new(one), Box::new(two)), 1, false);
        rejects(&m, "under Fast dispatch");
        m.dispatch = Dispatch::Curried;
        check(&m).unwrap();
    }

    #[test]
    fn combinator_references_must_be_acyclic() {
        // $c0 -> $c1 -> $c0: neither is recursive, so nothing but a bug in
        // the builder could produce this, but `check` must still catch it,
        // since `decompile`'s `closure` cannot terminate on it.
        let mut two_cycle = with_entry(Node::Lit(0), 0, false);
        two_cycle.combinators = vec![
            Combinator::Lifted(Func { arity: 1, is_rec: false, env_len: 0, body: Node::MakeClosure { f: 1, env: vec![] } }),
            Combinator::Lifted(Func { arity: 1, is_rec: false, env_len: 0, body: Node::MakeClosure { f: 0, env: vec![] } }),
        ];
        rejects(&two_cycle, "refers to itself");

        // A combinator whose own body closes directly over itself.
        let mut self_cycle = with_entry(Node::Lit(0), 0, false);
        self_cycle.combinators = vec![Combinator::Lifted(Func { arity: 1, is_rec: false, env_len: 0, body: Node::MakeClosure { f: 0, env: vec![] } })];
        rejects(&self_cycle, "refers to itself");
    }
}
