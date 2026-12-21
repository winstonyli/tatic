"""d2, d3 (temporary edit on top of b3_ed.py's `on` arm, reverted with git): a second attempt of compile_expanded
that takes steps prints `D2<TAB>first decline<TAB>its own result`, and the family probe prints, after each term's
attempts, `D3<TAB>k<TAB>pipeline answer<TAB>the parameter counts 1..6 the term is typed at<TAB>source`.
Usage (as <scratch>/d/ed.py, which d23_run.sh calls): python -P d23_ed.py <tree>"""
import sys
R = sys.argv[1] + '/'
def rw(f, edits):
    p = R + f
    with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
    nl = '\r\n' if '\r\n' in t else '\n'
    for old, new in edits: assert t.count(old.replace('\n', nl)) == 1, (f, old[:40])
    for old, new in edits: t = t.replace(old.replace('\n', nl), new.replace('\n', nl))
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t)
rw('crates/tatic/src/jit/compile.rs', [
 ("    if sp.trace.is_empty() {\n        return Some(Err(why));",
  "    if sp.trace.is_empty() {\n        println!(\"\nD2\t{why:?}\tno step\");\n        return Some(Err(why));"),
 ("    Some(match try_compile_why(&sp.store, sp.term) {",
  "    let d2_r = try_compile_why(&sp.store, sp.term);\n    println!(\"\nD2\t{why:?}\t{}\", match &d2_r { Ok(_) => \"compiles\".to_string(), Err(e) => format!(\"{e:?}\") });\n    Some(match d2_r {"),
])
rw('crates/tatic/src/gate/tests/typed_family.rs', [
 ("        for _ in 0..2000 {\n            let src = entry(&mut rng);\n            if seen.insert(src.clone()) {\n                let mut s = TermStore::new();",
  "        for k in 0..2000 {\n            let src = entry(&mut rng);\n            if seen.insert(src.clone()) {\n                let mut s = TermStore::new();"),
 ("                ok += usize::from(crate::jit::compile::compile_specialised_why(&s, h).is_ok());\n",
  "                let r = crate::jit::compile::compile_specialised_why(&s, h);\n                let typed: Vec<usize> = (1..=6).filter(|&n| crate::verify::typing::well_typed(&s, h, n).is_some()).collect();\n                println!(\"\nD3\t{k}\t{}\t{typed:?}\t{src}\", match &r { Ok(c) => format!(\"compiled at {}\", c.frag.arity), Err(e) => format!(\"{e:?}\") });\n                ok += usize::from(r.is_ok());\n"),
])
