"""i3 (temporary edits, reverted with git): adds the ignored test `i3_applied` to the typed family's test file, which
prints each distinct term's outcome as written and wrapped in the source to the least count it is typed at (the
applied entry, written by hand); arm `off` also removes z1's second attempt from `compile_expanded`.
Usage (as <scratch>/i3/ed.py, which i3_run.sh calls): python -P i3_ed.py <tree> on|off"""
import sys
R = sys.argv[1]
p = R + '/crates/tatic/src/jit/compile.rs'
with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
old = "    if matches!(why, Decline::Outside(w) if !matches!(w, Why::Kind)) {"
assert t.count(old) == 1
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
assert 'i3_applied' not in u
NL = '\r\n' if '\r\n' in u else '\n'
BLOCK = r'''
fn i3_written(src: &str) -> usize {
    let rest = match src.strip_prefix("(lam (") {
        Some(r) => r,
        None => src.strip_prefix("(rec ").and_then(|r| r.split_once(" (")).map(|x| x.1).expect("entry form"),
    };
    rest.split(')').next().unwrap().split_whitespace().count()
}

fn i3_outcome(src: &str) -> String {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| outcome(src))) {
        Ok(a) => a,
        Err(p) => {
            let m = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
            format!("PANIC {}", m.chars().take(100).collect::<String>().replace(['\n', '\t'], " "))
        }
    }
}

#[test]
#[ignore = "probe i3"]
fn i3_applied() {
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
            let w = i3_written(&src);
            let n = typed.first().copied().unwrap_or(w);
            let a: Vec<String> = (1..=n).map(|i| format!("w{i}")).collect();
            let wrapped = if n == 0 { src.clone() } else { format!("(lam ({}) ({src} {}))", a.join(" "), a.join(" ")) };
            println!("\nI3\t{k}\t{w}\t{n}\t{}\t{}\t{}", typed.len(), i3_outcome(&src), i3_outcome(&wrapped));
        }
    });
}
'''
u += BLOCK.replace('\r\n', '\n').replace('\n', NL)
if sys.argv[2] == 'off':
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t.replace(old, "    if true {"))
with open(q, 'w', encoding='utf-8', newline='') as h: h.write(u)
