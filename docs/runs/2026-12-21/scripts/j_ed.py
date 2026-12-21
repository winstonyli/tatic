"""j (temporary edits, reverted with git): adds the ignored probe tests j1_sizes, j2_modules, j3_b2 and j4_arm_{z,a,b,c} to the typed
family's test file (the applied term is built in the store, as the real constructor would); arm `off` also removes z1's second
attempt from `compile_expanded`. Usage (as <scratch>/j/j_ed.py): python -P j_ed.py <tree> <i3_applied.tsv> on|off"""
import sys, io
R, I3, arm = sys.argv[1], sys.argv[2], sys.argv[3]
p = R + '/crates/tatic/src/jit/compile.rs'
with open(p, 'r', encoding='utf-8', newline='') as h: t = h.read()
old = "    if matches!(why, Decline::Outside(w) if !matches!(w, Why::Kind)) {"
assert t.count(old) == 1
q = R + '/crates/tatic/src/gate/tests/typed_family.rs'
with open(q, 'r', encoding='utf-8', newline='') as h: u = h.read()
assert 'j1_sizes' not in u
NL = '\r\n' if '\r\n' in u else '\n'
tab = [(0, 0)] * 2000
for l in list(io.open(I3, encoding='utf-8'))[1:]:
    f = l.rstrip('\r\n').split('\t'); tab[int(f[0])] = (int(f[1]), int(f[2]))
assert sum(1 for x in tab if x != (0, 0)) == 1918
TABLE = ', '.join('(%d, %d)' % x for x in tab)
BLOCK = r'''
/// (written count, least typed count) of the family's draw k, from i3_applied.tsv; (0, 0) where the draw repeats an earlier one.
static J_WN: [(u8, u8); 2000] = [@TABLE@];

fn j_written(src: &str) -> usize {
    let rest = match src.strip_prefix("(lam (") {
        Some(r) => r,
        None => src.strip_prefix("(rec ").and_then(|r| r.split_once(" (")).map(|x| x.1).expect("entry form"),
    };
    rest.split(')').next().unwrap().split_whitespace().count()
}

/// `\w1 .. wn. h w1 .. wn`, built in the store (h closed, so unshifted).
fn j_applied(s: &mut TermStore, h: crate::lang::term::Hash, n: usize) -> crate::lang::term::Hash {
    use crate::lang::term::Term;
    let mut t = h;
    for i in (0..n).rev() {
        let v = s.intern(Term::Var(i as u32));
        t = s.intern(Term::App(t, v));
    }
    for _ in 0..n {
        t = s.intern(Term::Abs(t));
    }
    t
}

fn j_free(s: &TermStore, t: crate::lang::term::Hash, d: u32, memo: &mut std::collections::HashMap<(crate::lang::term::Hash, u32), bool>) -> bool {
    use crate::lang::term::Term;
    if let Some(&r) = memo.get(&(t, d)) {
        return r;
    }
    let r = match *s.resolve(t) {
        Term::Var(i) => i >= d,
        Term::Abs(b) | Term::Rec(b) => j_free(s, b, d + 1, memo),
        ref x => x.subterms().map(|c| c.0).collect::<Vec<_>>().into_iter().any(|c| j_free(s, c, d, memo)),
    };
    memo.insert((t, d), r);
    r
}

/// (tree size, distinct nodes) of `h`, uncapped (the tree size saturates at 2^60).
fn j_size(s: &TermStore, h: crate::lang::term::Hash) -> (u64, usize) {
    let mut size: std::collections::HashMap<crate::lang::term::Hash, u64> = std::collections::HashMap::new();
    let mut stack = vec![(h, false)];
    while let Some((u, done)) = stack.pop() {
        if size.contains_key(&u) {
            continue;
        }
        let kids: Vec<_> = s.resolve(u).subterms().map(|(k, _)| k).collect();
        if done {
            let n = kids.iter().fold(1u64, |n, k| n.saturating_add(size[k]).min(1 << 60));
            size.insert(u, n);
        } else {
            stack.push((u, true));
            stack.extend(kids.iter().map(|&k| (k, false)));
        }
    }
    (size[&h], size.len())
}

fn j_typed(s: &TermStore, h: crate::lang::term::Hash) -> Vec<usize> {
    (0..=6).filter(|&n| crate::verify::typing::well_typed(s, h, n).is_some()).collect()
}

fn j_row1(corpus: &str, name: &str, s: &mut TermStore, h: crate::lang::term::Hash, wtext: Option<usize>) {
    let (kind, own) = match crate::jit::shape::peel(s, h) {
        Some((k, _, true)) => ("rec", k),
        Some((k, _, false)) if k > 0 => ("lam", k),
        _ => ("other", 0),
    };
    let typed = j_typed(s, h);
    let n = typed.first().copied().unwrap_or(own);
    let open = j_free(s, h, 0, &mut std::collections::HashMap::new());
    let (ht, hd) = j_size(s, h);
    assert_eq!(crate::jit::compile::tree_size(s, h), ht.min(16_385), "{name}");
    let a = j_applied(s, h, n);
    let (at, ad) = j_size(s, a);
    let w = wtext.map_or(String::new(), |w| w.to_string());
    if ht > 4096 || hd > 2048 {
        let (rw, ra) = (j_run(s, h), j_run(s, a));
        println!("J1BIG\t{corpus}\t{name}\t{kind}\t{n}\t{ht}\t{hd}\t{at}\t{ad}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", rw.ok, rw.why, rw.spec, rw.verdict, rw.work, ra.ok, ra.why, ra.spec, ra.verdict);
    }
    println!("J1\t{corpus}\t{name}\t{kind}\t{own}\t{w}\t{}\t{n}\t{}\t{open}\t{ht}\t{hd}\t{at}\t{ad}", typed.len(), typed.first().is_some());
}

#[test]
#[ignore = "probe j1"]
fn j1_sizes() {
    big(|| {
        let mut rng = SplitMix64::new(21);
        let mut seen = HashSet::new();
        let (mut same, mut diff) = (0, 0);
        for k in 0..2000u32 {
            let src = entry(&mut rng);
            if !seen.insert(src.clone()) {
                continue;
            }
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &src).unwrap();
            let w = j_written(&src);
            j_row1("family", &format!("f{k}"), &mut s, h, Some(w));
            let n = j_typed(&s, h).first().copied().unwrap_or(w);
            if n > 0 {
                let a: Vec<String> = (1..=n).map(|i| format!("w{i}")).collect();
                let txt = format!("(lam ({}) ({src} {}))", a.join(" "), a.join(" "));
                let want = crate::lang::syntax::parse(&mut s, &txt).unwrap();
                if want == j_applied(&mut s, h, n) { same += 1 } else { diff += 1 }
            }
        }
        println!("J1CHK\tstructural applied term equals the parsed wrapped text for {same}, differs for {diff}");
        for (name, mut s, h) in super::baseline::census() {
            j_row1("census41", name, &mut s, h, None);
        }
        for path in std::env::var("J_IN").unwrap_or_default().split(';').filter(|p| !p.is_empty()) {
            let stem = std::path::Path::new(path).file_stem().unwrap().to_string_lossy().to_string();
            for line in std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.is_empty()) {
                let (name, src) = line.split_once('\t').unwrap();
                let mut s = TermStore::new();
                match crate::lang::syntax::parse(&mut s, src) {
                    Ok(h) => j_row1(&stem, name, &mut s, h, None),
                    Err(e) => println!("J1ERR\t{stem}\t{name}\t{e:?}"),
                }
            }
        }
    });
}

#[derive(Default)]
struct JR {
    ok: bool,
    why: String,
    arity: usize,
    spec: bool,
    verdict: String,
    work: u64,
    bytes: usize,
    wat: String,
}

fn j_run(s: &TermStore, h: crate::lang::term::Hash) -> JR {
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match crate::jit::compile::compile_specialised_why(s, h) {
        Err(why) => JR { why: format!("{why:?}"), verdict: "declined".into(), ..Default::default() },
        Ok(c) => {
            let wat = c.frag.wat();
            let bytes = wat::parse_str(&wat).map_or(0, |b| b.len());
            let (ps, pt) = c.specialised.as_ref().map_or((s, h), |(st, t)| (st, *t));
            let (verdict, work) = if crate::verify::typing::well_typed(s, h, c.frag.arity).is_none() {
                ("NotTyped".to_string(), 0)
            } else {
                let w0 = tatic_kernel::work();
                let v = crate::gate::gate_within(crate::gate::MAX_GATE_WORK, tatic_wasm::wasm::table(), ps, pt, &c.frag);
                let work = tatic_kernel::work() - w0;
                (match v {
                    Verdict::Accepted => "Accepted".to_string(),
                    Verdict::NotCovered(_) => "NotCovered".to_string(),
                    Verdict::Rejected(l, _) => format!("Rejected({l:?})"),
                }, work)
            };
            JR { ok: true, arity: c.frag.arity, spec: c.specialised.is_some(), verdict, work, bytes, wat, ..Default::default() }
        }
    }));
    r.unwrap_or_else(|_| JR { why: "PANIC".into(), verdict: "panic".into(), ..Default::default() })
}

#[test]
#[ignore = "probe j2"]
fn j2_modules() {
    big(|| {
        let mut rng = SplitMix64::new(21);
        let mut seen = HashSet::new();
        for k in 0..2000usize {
            let src = entry(&mut rng);
            if !seen.insert(src.clone()) {
                continue;
            }
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &src).unwrap();
            let w = j_written(&src);
            let n = j_typed(&s, h).first().copied().unwrap_or(w);
            assert_eq!(J_WN[k], (w as u8, n as u8), "draw {k}");
            let (kind, own) = match crate::jit::shape::peel(&s, h) { Some((k, _, true)) => ("rec", k), Some((k, _, false)) => ("lam", k), None => ("other", 0) };
            let a = j_applied(&mut s, h, n);
            let (rw, ra) = (j_run(&s, h), j_run(&s, a));
            let same = rw.ok && ra.ok && rw.wat == ra.wat;
            println!("J2	{k}	{kind}	{w}	{own}	{n}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{}	{same}",
                rw.ok, rw.why, rw.arity, rw.spec, rw.verdict, rw.work, rw.bytes, ra.ok, ra.why, ra.arity, ra.spec, ra.verdict, ra.work, ra.bytes, rw.wat.len(), ra.wat.len(), rw.wat.lines().count(), ra.wat.lines().count());
        }
    });
}

fn j_outcome(src: &str) -> String {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| outcome(src))) {
        Ok(a) => a,
        Err(p) => {
            let m = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
            format!("PANIC {}", m.chars().take(100).collect::<String>().replace(['\n', '\t'], " "))
        }
    }
}

#[test]
#[ignore = "probe j3"]
fn j3_b2() {
    big(|| {
        let path = std::env::var("J_B2").unwrap();
        for line in std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.is_empty()) {
            let (name, src) = line.split_once('\t').unwrap();
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, src).unwrap();
            let own = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
            let typed = j_typed(&s, h);
            let n = typed.first().copied().unwrap_or(own);
            let a: Vec<String> = (1..=n).map(|i| format!("w{i}")).collect();
            let wrapped = if n == 0 { src.to_string() } else { format!("(lam ({}) ({src} {}))", a.join(" "), a.join(" ")) };
            println!("\nJ3\t{name}\t{own}\t{n}\t{}\t{}\t{}", typed.len(), j_outcome(src), j_outcome(&wrapped));
        }
    });
}

fn j4(arm: char) {
    big(move || {
        let mut rng = SplitMix64::new(21);
        let mut seen = HashSet::new();
        let (mut t, mut ok) = (0, 0);
        for k in 0..2000usize {
            let src = entry(&mut rng);
            if !seen.insert(src.clone()) {
                continue;
            }
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &src).unwrap();
            let (w, n) = (J_WN[k].0 as usize, J_WN[k].1 as usize);
            t += 1;
            let h2 = match arm {
                'c' => j_applied(&mut s, h, n),
                'b' if n != crate::jit::shape::peel(&s, h).map_or(0, |p| p.0) => j_applied(&mut s, h, n),
                _ => h,
            };
            if arm != 'z' {
                ok += usize::from(crate::jit::compile::compile_specialised_why(&s, h2).is_ok());
            }
        }
        println!("J4 {arm} {t} terms, {ok} compiled");
    });
}

#[test]
#[ignore = "probe j4"]
fn j4_arm_z() { j4('z') }
#[test]
#[ignore = "probe j4"]
fn j4_arm_a() { j4('a') }
#[test]
#[ignore = "probe j4"]
fn j4_arm_b() { j4('b') }
#[test]
#[ignore = "probe j4"]
fn j4_arm_c() { j4('c') }
'''.replace('@TABLE@', TABLE)
u += BLOCK.replace('\r\n', '\n').replace('\n', NL)
if arm == 'off':
    with open(p, 'w', encoding='utf-8', newline='') as h: h.write(t.replace(old, "    if true {"))
with open(q, 'w', encoding='utf-8', newline='') as h: h.write(u)
