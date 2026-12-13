"""i2_read.py G1_LOG I2_LOG: task i2, per term, the reading of the g1 tree against the fixpoint tree.

Reads the `g1` rows of probe `g1_probe` (gate/tests/gate_reach.rs) from two run logs; the last column holds
`gv=.. nn=.. wp=.. cs=<each position's parameter count, comma separated> fm=<per owner, its closure calls' forms,
n nested / f flat, owners comma separated>`. Prints: the rows whose verdict, form, curry flag, answers hash or work
differ, and, per id whose positions (cs) or forms (fm) differ, both readings and which is more grouped (more flat
closure calls, then more positions of two or more parameters). The census ids are the 10-hex ids, the rest are named."""
import io, sys, collections

def rows(path):
    out = {}
    for line in io.open(path, encoding='utf-8', errors='replace'):
        if line.startswith('test ') and 'g1\t' in line:
            line = line[line.index('g1\t'):]
        if not line.startswith('g1\t'):
            continue
        c = line.rstrip('\n').split('\t')
        if len(c) > 14:
            kv = dict(p.split('=', 1) for p in c[14].split(' ') if '=' in p)
            c = c[:14] + [kv]
        out[c[1]] = c
    return out

a, b = rows(sys.argv[1]), rows(sys.argv[2])
ids = [i for i in b if i in a]
print(f'rows: g1 {len(a)}, i2 {len(b)}, common {len(ids)}')

def key(c):
    kv = c[14] if len(c) > 14 and isinstance(c[14], dict) else {}
    fm = kv.get('fm', '')
    cs = [int(x) for x in kv.get('cs', '').split(',') if x]
    return cs, fm

def grouped(c):
    cs, fm = key(c)
    return fm.count('f'), sum(1 for x in cs if x >= 2)

# columns: 2 form, 3 curried, 4 verdict, 5 work, 9 positions, 12 disagreements, 13 answers hash
for name, k in (('form', 2), ('curried', 3), ('verdict', 4), ('answers hash', 13), ('work', 5), ('disagreements', 12)):
    d = [i for i in ids if len(a[i]) > k and len(b[i]) > k and a[i][k] != b[i][k]]
    print(f'{name} differs: {len(d)}', [(i, a[i][k], b[i][k]) for i in d[:12]])

diff = [i for i in ids if key(a[i]) != key(b[i])]
print(f'\nterms whose positions (cs) or forms (fm) differ: {len(diff)} of {len(ids)}')
cmp = collections.Counter()
for i in diff:
    ga, gb = grouped(a[i]), grouped(b[i])
    verdict = 'i2 more grouped' if gb > ga else 'g1 more grouped' if ga > gb else 'same grouping, other layout'
    cmp[verdict] += 1
    csa, fma = key(a[i]); csb, fmb = key(b[i])
    print(f'{i}\t{verdict}\tg1 cs={",".join(map(str, csa))} fm={fma} | i2 cs={",".join(map(str, csb))} fm={fmb}\twork {a[i][5]} -> {b[i][5]}\t{a[i][2]}/{a[i][3]} -> {b[i][2]}/{b[i][3]}')
print(dict(cmp))
