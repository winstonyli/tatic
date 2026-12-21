"""c3, c4 (temporary edit on top of b3_ed.py's `on` arm, reverted with git): each second attempt of compile_expanded
prints `C4<TAB>applied<TAB>trace<TAB>ok`: whether the expansion holds a wrapper applied to an argument, whether the
specialiser's trace is empty, and whether the result compiles; and a test that types the six h2 templates z1 leaves
at ShortRec (argv[2], one source a line) at 1, 2 and 3 parameters. Usage (as <scratch>/c/ed.py, which c34_run.sh calls): python -P c34_ed.py <tree> <six.txt>"""
import sys, io
R = sys.argv[1] + '/'
six = [l.strip() for l in io.open(sys.argv[2], encoding='utf-8') if l.strip()]
def rw(f, edits):
    p = R + f
    with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
    nl = '\r\n' if '\r\n' in t else '\n'
    for old, new in edits: assert t.count(old.replace('\n', nl)) == 1, (f, old[:40])
    for old, new in edits: t = t.replace(old.replace('\n', nl), new.replace('\n', nl))
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t)
rw('crates/tatic/src/jit/compile.rs', [
 ("    B3_TRIES.fetch_add(1, Ordering::Relaxed);\n",
  """    B3_TRIES.fetch_add(1, Ordering::Relaxed);
    let c4_p = {
        let etas: hashbrown::HashSet<Hash> = c.trace.iter().map(|s| s.redex).collect();
        let (mut seen, mut st, mut p) = (hashbrown::HashSet::new(), vec![c.term], false);
        while let Some(t) = st.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Term::App(f, _) = *c.store.resolve(t) {
                p |= etas.contains(&f);
            }
            st.extend(c.store.resolve(t).subterms().map(|(x, _)| x));
        }
        p
    };
"""),
 ("    if sp.trace.is_empty() {\n        return Some(Err(why));",
  "    if sp.trace.is_empty() {\n        println!(\"C4\t{c4_p}\tempty\tfalse\");\n        return Some(Err(why));"),
 ("    Some(match try_compile_why(&sp.store, sp.term) {",
  "    let c4_r = try_compile_why(&sp.store, sp.term);\n    println!(\"C4\t{c4_p}\tsteps\t{}\", c4_r.is_ok());\n    Some(match c4_r {"),
])
srcs = ',\n'.join('        "%s"' % s for s in six)
rw('crates/tatic/src/gate/tests/typed_family.rs', [(
 "#[test]\n#[ignore = \"b3 probe, temporary\"]",
 """#[test]
#[ignore = "c3 probe, temporary"]
fn c3_six_typed() {
    for src in [
%s,
    ] {
        let mut s = TermStore::new();
        let h = crate::lang::syntax::parse(&mut s, src).unwrap();
        let typed: Vec<bool> = (1..=3).map(|k| crate::verify::typing::well_typed(&s, h, k).is_some()).collect();
        println!("C3\t{typed:?}\t{src}");
    }
}

#[test]
#[ignore = "b3 probe, temporary\"]""" % srcs)])
