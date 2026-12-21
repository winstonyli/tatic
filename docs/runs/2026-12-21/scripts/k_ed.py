"""k probe edit (temporary, on top of the k1 self-ref spike patch; reverted with git): adds K_LOG (every declined attempt of
try_compile_why) to compile.rs and the ignored tests k1_arms, k3_compile, k3_depth to the typed family's test file.
Usage: python -P k_ed.py <tree>"""
import sys
R = sys.argv[1]

def rw(path, edits):
    with open(path, 'r', encoding='utf-8', newline='') as h: t = h.read()
    nl = '\r\n' if '\r\n' in t else '\n'
    for old, new in edits:
        o = old.replace('\r\n', '\n').replace('\n', nl)
        assert t.count(o) == 1, (path, old[:50], t.count(o))
        t = t.replace(o, new.replace('\r\n', '\n').replace('\n', nl))
    return t, path

def write(t, path):
    with open(path, 'w', encoding='utf-8', newline='') as h: h.write(t)

c, p = rw(R + '/crates/tatic/src/jit/compile.rs', [(
"pub fn try_compile_why(store: &TermStore, h: Hash) -> Result<CompiledFragment, Decline> {\n    if tree_size",
"""thread_local! {
    pub static K_LOG: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn try_compile_why(store: &TermStore, h: Hash) -> Result<CompiledFragment, Decline> {
    let r = try_compile_why_inner(store, h);
    if let Err(w) = &r {
        K_LOG.with(|l| l.borrow_mut().push(format!("{w:?}")));
    }
    r
}

fn try_compile_why_inner(store: &TermStore, h: Hash) -> Result<CompiledFragment, Decline> {
    if tree_size""")])
write(c, p)

BLOCK = r'''
fn k_written(src: &str) -> usize {
    let rest = match src.strip_prefix("(lam (") {
        Some(r) => r,
        None => src.strip_prefix("(rec ").and_then(|r| r.split_once(" (")).map(|x| x.1).expect("entry form"),
    };
    rest.split(')').next().unwrap().split_whitespace().count()
}

fn k_outcome(src: &str) -> (String, String) {
    crate::jit::compile::K_LOG.with(|l| l.borrow_mut().clear());
    let a = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| outcome(src))) {
        Ok(a) => a,
        Err(p) => {
            let m = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
            format!("PANIC {}", m.chars().take(100).collect::<String>().replace(['\n', '\t'], " "))
        }
    };
    let log = crate::jit::compile::K_LOG.with(|l| l.borrow().join(","));
    (a, log)
}

#[test]
#[ignore = "probe k1"]
fn k1_arms() {
    big(|| {
        let mut rng = SplitMix64::new(21);
        let mut seen = HashSet::new();
        for k in 0..2000u32 {
            let src = entry(&mut rng);
            if !seen.insert(src.clone()) {
                continue;
            }
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &src).unwrap();
            let typed: Vec<usize> = (0..=6).filter(|&n| crate::verify::typing::well_typed(&s, h, n).is_some()).collect();
            let w = k_written(&src);
            let n = typed.first().copied().unwrap_or(w);
            let a: Vec<String> = (1..=n).map(|i| format!("w{i}")).collect();
            let wrapped = if n == 0 { src.clone() } else { format!("(lam ({}) ({src} {}))", a.join(" "), a.join(" ")) };
            let root = if src.starts_with("(rec ") { "rec" } else { "lam" };
            let (b, blog) = k_outcome(&src);
            let (e, elog) = if wrapped == src { (b.clone(), blog.clone()) } else { k_outcome(&wrapped) };
            println!("\nK1\t{k}\t{root}\t{w}\t{n}\t{}\t{b}\t{blog}\t{e}\t{elog}\t{src}", typed.len());
        }
    });
}

fn k_has_selfref(n: &crate::jit::ir::Node) -> bool {
    use crate::jit::ir::{Node, Read};
    let here = match n {
        Node::Read(Read::SelfRef) => true,
        Node::MakeClosure { env, .. } | Node::CallKnown { env, .. } => env.contains(&Read::SelfRef),
        _ => false,
    };
    here || n.children().into_iter().any(k_has_selfref)
}

const K3_TERMS: &[&str] = &[
    // 0 baseline: an exact self call, not in tail position
    "(lam (x) ((rec f (n) (if (le n 0) 0 (add 1 (f (sub n 1))))) x))",
    // 1 the own name let-bound, called through the binding (a value if the specialiser keeps it)
    "(lam (x) ((rec f (n) (let (g f) (if (le n 0) 0 (add 1 (g (sub n 1)))))) x))",
    // 2 the own name chosen by an if (not a value to beta), called through the binding
    "(lam (x) ((rec f (n) (let (g (if (le n 0) f f)) (if (le n 0) 0 (add 1 (g (sub n 1)))))) x))",
    // 3 handed to a recursive apply-combinator that calls it back (a call cycle)
    "(lam (x) ((rec f (n) ((rec ap (g k) (if (le k 0) 0 (add 1 (g (sub k 1))))) f n)) x))",
    // 4 handed to a non-recursive apply-combinator literal
    "(lam (x) ((rec f (n) (if (le n 0) 0 (add 1 ((lam (g k) (g k)) f (sub n 1))))) x))",
    // 5 used under an inner lambda
    "(lam (x) ((rec f (n) (if (le n 0) 0 (add 1 ((lam (k) (f k)) (sub n 1))))) x))",
    // 6 root rec, own name let-bound (as the entry)
    "(rec f (n) (let (g f) (if (le n 0) 0 (add 1 (g (sub n 1))))))",
    // 7 tail version of 2
    "(lam (x) ((rec f (n) (let (g (if (le n 0) f f)) (if (le n 0) 0 (g (sub n 1))))) x))",
    // 8 baseline tail self call
    "(lam (x) ((rec f (n) (if (le n 0) 0 (f (sub n 1)))) x))",
    // 9 like 2 with a two-binder rec (an accumulator), through the name
    "(lam (x) ((rec f (n a) (let (g (if (le n 0) f f)) (if (le n 0) a (g (sub n 1) (add a 1))))) x 0))",
];

#[test]
#[ignore = "probe k3"]
fn k3_compile() {
    big(|| {
        for (i, src) in K3_TERMS.iter().enumerate() {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, src).unwrap();
            let line = match crate::jit::compile::compile_specialised_why(&s, h) {
                Err(d) => format!("declined {d:?}"),
                Ok(c) => {
                    let typed = crate::verify::typing::well_typed(&s, h, c.frag.arity).is_some();
                    let (s2, h2) = match &c.specialised { Some((s2, h2)) => (s2, *h2), None => (&s, h) };
                    let sr = crate::jit::compile::build(s2, h2).is_ok_and(|(m, ..)| m.funcs().any(|f| k_has_selfref(&f.body)));
                    let v = match gate(tatic_wasm::wasm::table(), s2, h2, &c.frag) {
                        Verdict::Accepted => "Accepted".to_string(),
                        Verdict::NotCovered(m) => format!("NotCovered: {m}"),
                        Verdict::Rejected(_, m) => format!("Rejected: {m}"),
                    };
                    format!("compiled arity={} typed={typed} spec={} selfref={sr} gate={v}", c.frag.arity, c.specialised.is_some())
                }
            };
            println!("\nK3C\t{i}\t{line}\t{src}");
        }
    });
}

#[test]
#[ignore = "probe k3"]
fn k3_depth() {
    let i: usize = std::env::var("K3_TERM").unwrap().parse().unwrap();
    let d: i64 = std::env::var("K3_D").unwrap().parse().unwrap();
    let which = std::env::var("K3_WHICH").unwrap();
    big(move || {
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, K3_TERMS[i]).unwrap();
        if which == "eval" {
            let r = crate::lang::eval::apply_term(&s, h, &[d]);
            println!("\nK3R\teval\t{i}\t{d}\t{r:?}");
        } else {
            let mut e = crate::jit::JitEngine::new();
            let warm = e.apply(&s, h, &[3]);
            let st = e.stats;
            println!("\nK3R\twarm\t{i}\t{d}\t{warm:?}\tcompiled={} interpreted={} cache_hits={}", st.compiled, st.interpreted, st.cache_hits);
            let r = e.apply(&s, h, &[d]);
            let st = e.stats;
            println!("\nK3R\tjit\t{i}\t{d}\t{r:?}\tcompiled={} interpreted={} cache_hits={}", st.compiled, st.interpreted, st.cache_hits);
        }
    });
}
'''
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
assert 'k1_arms' not in u
NL = '\r\n' if '\r\n' in u else '\n'
u += BLOCK.replace('\r\n', '\n').replace('\n', NL)
write(u, q)
