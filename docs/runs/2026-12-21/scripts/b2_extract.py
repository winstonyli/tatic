"""b2: lift the m1 template generator (m1_gen.rs, whole) and `h2_templates` out of the s probe patch into the tree
(argv[2]), with a throwaway test that writes every template as `name<TAB>source` to TATIC_TPL_OUT.
Usage (as <scratch>/b2/extract.py): python -P b2_extract.py <grouping-s-probe.patch> <tree>"""
import sys, io
L = io.open(sys.argv[1], encoding='utf-8', newline='').read().replace('\r\n', '\n').split('\n')
T = sys.argv[2] + '/crates/tatic/src/gate/tests'
i = L.index('+++ b/crates/tatic/src/gate/tests/m1_gen.rs')
assert L[i + 1].startswith('@@ -0,0 +1,508 @@')
m1 = L[i + 2:i + 2 + 508]
assert all(l.startswith('+') for l in m1)
a = next(k for k, l in enumerate(L) if l.startswith('+fn h2_templates() -> Vec<String> {'))
b = next(k for k in range(a, len(L)) if L[k] == '+}')
h2 = L[a - 1:b + 1]
assert all(l.startswith('+') for l in h2)
dump = '''//! b2 (throwaway): every h2 and m1 template as `name<TAB>source`, to the file TATIC_TPL_OUT.

''' + '\n'.join(l[1:] for l in h2) + '''

#[test]
#[ignore = "b2 dump, throwaway"]
fn tpl_dump() {
    use std::io::Write;
    let mut out = std::fs::File::create(std::env::var("TATIC_TPL_OUT").unwrap()).unwrap();
    let mut rows: Vec<(String, String)> = h2_templates().into_iter().enumerate().map(|(i, s)| (format!("h2-{i}"), s)).collect();
    rows.extend(super::m1_gen::templates().into_iter().map(|t| (t.2, t.0)));
    for (name, src) in &rows {
        writeln!(out, "{name}\t{src}").unwrap();
    }
    println!("dumped {} templates", rows.len());
}
'''
mods = io.open(T + '.rs', encoding='utf-8', newline='').read()
nl = '\r\n' if '\r\n' in mods else '\n'
assert mods.count('mod typed_family;') == 1
io.open(T + '/m1_gen.rs', 'w', encoding='utf-8', newline='\n').write('\n'.join(l[1:] for l in m1) + '\n')
io.open(T + '/tpl_dump.rs', 'w', encoding='utf-8', newline='\n').write(dump)
io.open(T + '.rs', 'w', encoding='utf-8', newline='').write(mods.replace('mod typed_family;', 'mod typed_family;' + nl + 'mod m1_gen;' + nl + 'mod tpl_dump;'))
