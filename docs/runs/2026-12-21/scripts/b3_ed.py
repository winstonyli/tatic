"""b3 (temporary edit, reverted with git): a switch and a counter on z1's second attempt in compile.rs, and a test that
puts the typed family's distinct terms through the compile pipeline alone. Usage (as <scratch>/b3/ed.py, which b3_build.sh calls): python -P b3_ed.py <tree> on|off"""
import sys
R, on = sys.argv[1], sys.argv[2] == 'on'
def rw(f, edits):
    p = R + '/' + f
    with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
    nl = '\r\n' if '\r\n' in t else '\n'
    for old, new in edits: assert t.count(old.replace('\n', nl)) == 1, (f, old[:40])
    for old, new in edits: t = t.replace(old.replace('\n', nl), new.replace('\n', nl))
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t)
rw('crates/tatic/src/jit/compile.rs', [(
 "    let sp = crate::jit::specialise::specialise(&c.store, c.term);\n    if sp.trace.is_empty() {",
 "    if !B3_ON {\n        return Some(Err(why));\n    }\n    B3_TRIES.fetch_add(1, Ordering::Relaxed);\n    let sp = crate::jit::specialise::specialise(&c.store, c.term);\n    if sp.trace.is_empty() {"),
 ("fn compile_expanded(", "pub(crate) static B3_TRIES: AtomicUsize = AtomicUsize::new(0);\nconst B3_ON: bool = %s;\nfn compile_expanded(" % ('true' if on else 'false'))])
rw('crates/tatic/src/gate/tests/typed_family.rs', [(
 "/// The family's first `DRAWS` terms at one seed",
 """#[test]
#[ignore = "b3 probe, temporary"]
fn b3_family_compile() {
    big(|| {
        let mut rng = SplitMix64::new(21);
        let (mut seen, mut n, mut ok) = (HashSet::new(), 0, 0);
        for _ in 0..2000 {
            let src = entry(&mut rng);
            if seen.insert(src.clone()) {
                let mut s = TermStore::new();
                let h = crate::lang::syntax::parse(&mut s, &src).unwrap();
                n += 1;
                ok += usize::from(crate::jit::compile::compile_specialised_why(&s, h).is_ok());
            }
        }
        let tries = crate::jit::compile::B3_TRIES.load(std::sync::atomic::Ordering::Relaxed);
        println!("B3 {n} terms, {ok} compiled, {tries} second attempts");
    });
}

/// The family's first `DRAWS` terms at one seed""")])
