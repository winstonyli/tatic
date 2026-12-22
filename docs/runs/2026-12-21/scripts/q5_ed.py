"""q5 probe edit (temporary): k_ed.py's edits (run first), then k1_arms extended with the self-reference columns of arm E
(sr, nsr, nfuncs after src), helper k_sr_of / k_sr, and the file-driven q5_compile and q5_run. Idempotence: asserts.
Usage: python -P q5_ed.py <tree> <q5_block.rs.txt>   (run after k_ed.py <tree>)"""
import sys
R, blk = sys.argv[1:3]
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
NL = '\r\n' if '\r\n' in u else '\n'
u = u.replace('\r\n', '\n')

old = '            println!("\\nK1\\t{k}\\t{root}\\t{w}\\t{n}\\t{}\\t{b}\\t{blog}\\t{e}\\t{elog}\\t{src}", typed.len());'
assert u.count(old) == 1
new = '''            let (sr, nsr, nf) = if e == "Accepted" { k_sr(&wrapped) } else { ("-".to_string(), 0, 0) };
            println!("\\nK1\\t{k}\\t{root}\\t{w}\\t{n}\\t{}\\t{b}\\t{blog}\\t{e}\\t{elog}\\t{src}\\t{sr}\\t{nsr}\\t{nf}", typed.len());'''
u = u.replace(old, new)

anchor = 'const K3_TERMS'
assert u.count(anchor) == 1
helper = '''fn k_sr_of(s2: &TermStore, h2: crate::lang::term::Hash) -> (bool, usize, usize) {
    match crate::jit::compile::build(s2, h2) {
        Ok((m, ..)) => {
            let nf = m.funcs().count();
            let nsr = m.funcs().filter(|f| k_has_selfref(&f.body)).count();
            (nsr > 0, nsr, nf)
        }
        Err(_) => (false, 0, 0),
    }
}

fn k_sr(src: &str) -> (String, usize, usize) {
    let mut s = TermStore::new();
    let h = crate::lang::syntax::parse(&mut s, src).unwrap();
    match crate::jit::compile::compile_specialised_why(&s, h) {
        Err(_) => ("nocompile".to_string(), 0, 0),
        Ok(c) => {
            let (s2, h2) = match &c.specialised { Some((s2, h2)) => (s2, *h2), None => (&s, h) };
            let (sr, nsr, nf) = k_sr_of(s2, h2);
            (sr.to_string(), nsr, nf)
        }
    }
}

'''
u = u.replace(anchor, helper + anchor)
with open(blk, 'r', encoding='utf-8', newline='') as h: add = h.read().replace('\r\n', '\n')
assert 'fn q5_run' not in u
u += add
with open(q, 'w', encoding='utf-8', newline='') as h: h.write(u.replace('\n', NL))
