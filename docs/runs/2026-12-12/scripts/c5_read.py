"""Reads EXPDEMAND lines (c5-expansion-demand.patch) from ERR_LOG [OUT_LOG]; prints distinct input hashes by outcome
class, and for terms needing an eta expansion (curried success with eta>0) the tests and distinct terms per test.
OUT_LOG, if given, attributes lines whose thread is unnamed via the preceding "test NAME ..." line (--nocapture)."""
import re, sys, collections

err = sys.argv[1]
out = sys.argv[2] if len(sys.argv) > 2 else None
rx = re.compile(r'EXPDEMAND (\S+) (\S+) eta=(\d+) beta=(\d+) thread=(.*)$')
rows = []  # (hash, attempt, eta, beta, thread)
if out:
    cur = None
    for l in open(out, encoding='utf-8', errors='replace'):
        m = re.match(r'test (\S+) \.\.\.', l)
        if m:
            cur = m.group(1)
        i = l.find('EXPDEMAND ')
        if i >= 0:
            m = rx.match(l[i:].rstrip('\n'))
            if m:
                h, a, e, b, t = m.groups()
                if t == 'unnamed' and cur:
                    t = cur + ' (by order)'
                rows.append((h, a, int(e), int(b), t))
else:
    for l in open(err, encoding='utf-8', errors='replace'):
        m = rx.match(l.rstrip('\n'))
        if m:
            h, a, e, b, t = m.groups()
            rows.append((h, a, int(e), int(b), t))

def cls(a, e):
    if a.endswith('curried'):
        return a + (' NEEDS-ETA' if e > 0 else ' I-only')
    return a

print('lines', len(rows), 'distinct hashes', len({r[0] for r in rows}))
by = collections.defaultdict(set)
for h, a, e, b, t in rows:
    by[cls(a, e)].add(h)
for k in sorted(by):
    print(f'{k:40} {len(by[k])} distinct hashes')
# a hash may appear in several classes (different attempts of the same term in different tests); show best class per hash
eta = [r for r in rows if r[1].endswith('curried') and r[2] > 0]
pt = collections.defaultdict(set)
for h, a, e, b, t in eta:
    pt[t].add(h)
print('NEEDS-ETA hashes', len({r[0] for r in eta}), 'tests', len(pt))
for t, hs in sorted(pt.items(), key=lambda x: -len(x[1])):
    gen = bool(re.search(r'prop|fuzz|random|gen|arbitrary|sweep|enumer', t, re.I))
    print(f'  {len(hs):4} {t}{"   <-- generator-like name" if gen else ""}')
print('distinct (eta,beta) of NEEDS-ETA:', sorted({(r[2], r[3]) for r in eta})[:30])
