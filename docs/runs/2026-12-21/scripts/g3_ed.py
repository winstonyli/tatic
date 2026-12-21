"""g3 (temporary edit on top of the a2 entry-wrap spike patch, reverted with git): each wrapped attempt that declines
prints `G3<TAB>base|spec<TAB>its own decline` (the spike reports the earlier attempt's cause instead), and a test puts
the eight family terms that stay `OwnName` (argv[2]: row<TAB>source) through the pipeline, printing `G3T<TAB>row<TAB>answer`.
Usage (as <scratch>/g3/ed.py, which g3_run.sh calls): python -P g3_ed.py <tree> <eight.tsv>"""
import sys, io
R = sys.argv[1] + '/'
rows = [l.rstrip('\r\n').split('\t') for l in io.open(sys.argv[2], encoding='utf-8') if l.strip()]
def rw(f, edits, n=1):
    p = R + f
    with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
    nl = '\r\n' if '\r\n' in t else '\n'
    for old, new, k in edits: assert t.count(old.replace('\n', nl)) == k, (f, old[:40], t.count(old.replace('\n', nl)))
    for old, new, k in edits: t = t.replace(old.replace('\n', nl), new.replace('\n', nl))
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t)
rw('crates/tatic/src/jit/compile.rs', [
 ('match compile_wrapped(store, h, "base") {\n                Ok(c) => return Ok(c),\n                Err(w) => reported = reported.further(w),',
  'match compile_wrapped(store, h, "base") {\n                Ok(c) => return Ok(c),\n                Err(w) => { println!("\nG3\tbase\t{w:?}"); reported = reported.further(w) }', 1),
 ('match compile_wrapped(&sp.store, sp.term, "spec") {\n                    Ok(c) => return Ok(c),\n                    Err(w) => reported = reported.further(w),',
  'match compile_wrapped(&sp.store, sp.term, "spec") {\n                    Ok(c) => return Ok(c),\n                    Err(w) => { println!("\nG3\tspec\t{w:?}"); reported = reported.further(w) }', 1)])
body = '\n'.join('        (%s, "%s"),' % (r, s) for r, s in rows)
rw('crates/tatic/src/gate/tests/typed_family.rs', [(
 "/// The family's first `DRAWS` terms at one seed",
 """#[test]
#[ignore = "g3 probe, temporary"]
fn g3_eight() {
    big(|| {
        for (row, src) in [
%s
        ] {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, src).unwrap();
            println!("\nG3T\t{row}\tstart");
            let r = crate::jit::compile::compile_specialised_why(&s, h);
            println!("\nG3T\t{row}\t{}", match &r { Ok(_) => "compiled".to_string(), Err(e) => format!("{e:?}") });
        }
    });
}

/// The family's first `DRAWS` terms at one seed""" % body, 1)])
