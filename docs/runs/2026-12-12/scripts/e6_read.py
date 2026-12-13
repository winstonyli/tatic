"""Reads EXPDEMAND and NOEXP lines (e6 patch) from a cargo test --nocapture OUT_LOG (stdout carries both the
"test NAME ..." lines and the counter lines). Usage: python -P e6_read.py OUT_LOG [--examples N].
Per test (the line's ctx= test+seed when the test sets one, else the preceding "test NAME ..." line): distinct input hashes,
curried successes, those with eta>0, seeds seen; then every eta>0 term with its NOEXP outcome, and the compile-anyway
tally. beta= is the BetaV count, which in a curry trace is exactly the inserted-I count."""
import re, sys, collections

path = sys.argv[1]
nex = int(sys.argv[sys.argv.index('--examples') + 1]) if '--examples' in sys.argv else 3
rx = re.compile(r'(EXPDEMAND|NOEXP) (\S+) (\S+)(?: -> (\S+))? eta=(\d+) beta=(\d+) dist=(\d+) fold=(\d+)(?: thread=(\S*) ctx=(\S*) src=(.*))?$')
cur = None
rows = []   # (test, seed, hash, attempt, eta, beta, dist, fold, src)
noexp = {}  # (test, hash) -> path
last = None
for l in open(path, encoding='utf-8', errors='replace'):
    m = re.match(r'test (\S+) \.\.\.', l)
    if m:
        cur = m.group(1)
    for tag in ('EXPDEMAND ', 'NOEXP '):
        i = l.find(tag)
        if i < 0:
            continue
        m = rx.match(l[i:].rstrip('\r\n'))
        if not m:
            continue
        kind, h, a, to, e, b, d, f, th, ctx, src = m.groups()
        if kind == 'NOEXP':
            if last:
                noexp[last] = to
            continue
        test, seed = cur or '?', None
        if ctx and ctx != '-':
            mm = re.match(r'(\S+?)_seed=(\d+)', ctx)
            if mm:
                test, seed = mm.group(1), int(mm.group(2))
        row = (test, seed, h, a, int(e), int(b), int(d), int(f), src)
        rows.append(row)
        last = (test, h, a)
        break

by = collections.defaultdict(list)
for r in rows:
    by[r[0]].append(r)
print('lines', len(rows), 'distinct hashes', len({r[2] for r in rows}))
print(f'{"test":70} {"terms":>6} {"curried":>7} {"eta>0":>6} {"seeds":>6}')
for t, rs in sorted(by.items()):
    terms = {r[2] for r in rs}
    cur_ = {r[2] for r in rs if r[3].endswith('curried')}
    eta = {r[2] for r in rs if r[3].endswith('curried') and r[4] > 0}
    seeds = {r[1] for r in rs if r[1] is not None}
    print(f'{t:70} {len(terms):6} {len(cur_):7} {len(eta):6} {len(seeds):6}')
cls = collections.Counter(r[3] for r in rs_all) if (rs_all := rows) else {}
print('attempt classes (lines):', dict(cls))
print('(eta,beta,dist,fold) of eta>0:', sorted({r[4:8] for r in rows if r[3].endswith('curried') and r[4] > 0}))
print('\neta>0 terms and their no-expansion outcome:')
seen = set()
tally = collections.Counter()
for r in rows:
    if r[3].endswith('curried') and r[4] > 0 and (r[0], r[2]) not in seen:
        seen.add((r[0], r[2]))
        out = noexp.get((r[0], r[2], r[3]), '?')
        tally[out] += 1
        print(f'  {r[0]} seed={r[1]} {r[2]} {r[3]} eta={r[4]} beta={r[5]} dist={r[6]} fold={r[7]} -> noexp {out}')
        if r[1] is not None and nex >= 0:
            print(f'      src: {r[8]}')
print('\nnoexp tally over (test, hash) pairs:', dict(tally))
dh = {}
for (t, h, a), o in noexp.items():
    dh[h] = o
print('noexp tally over distinct hashes:', dict(collections.Counter(dh.values())))
# Control (patch probing every curried success): the no-expansion outcome of curried successes with eta == 0.
ctl = collections.Counter()
for r in rows:
    if r[3].endswith('curried') and r[4] == 0:
        ctl[noexp.get((r[0], r[2], r[3]), '?')] += 1
print('control, no-expansion outcome of eta==0 curried successes (lines):', dict(ctl))
