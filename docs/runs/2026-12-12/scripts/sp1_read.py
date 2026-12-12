# sp1_read.py ERRLOG OUTLOG [LETS_OUTLOG]: SP1's tables. Kernel work of the proof generator by phase and worker, Cx::at by
# phase (on a variable or not), pairs the walk met twice, each continuation miss against its nearest earlier pair at
# the same depth (subterms that differ), and, with the third file, the census's calls of a literal lambda.
import io, re, sys, collections
rows = [m[1] for m in (re.search(r'(\w+)\t(?:pipe|direct)\t', l) for l in io.open(sys.argv[2], encoding='utf-8')) if m]
PH = ['other', 'law hyps', 'pieces', 'whnf machine', 'whnf source', 'walk rest', 'frame slots']
W = ['infer', 'whnf', 'nf', 'conv', 'shift', 'inst']
per, cur = [], {'ph': [], 'miss': [], 'rep': 0}
for l in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    if l.startswith('PHASE '):
        a, b = re.findall(r'\[(.*?)\]', l)
        cur['ph'].append(([int(x) for x in a.split(',')], [int(x) for x in b.split(',')]))
    elif l.startswith('MISS '):
        m = re.search(r'earlier-at-depth (\d+) nearest (None|Some\(\((\d+), (\d+), (\d+), (true|false)\)\)) source-head-closed (\w+) same-source-head (\d+)', l)
        cur['miss'].append((int(m[1]), None if m[2] == 'None' else (int(m[3]), int(m[4]), int(m[5]), m[6] == 'true'), m[7] == 'true', int(m[8])))
    elif l.startswith('REPEAT '):
        cur['rep'] += 1
    elif l.startswith('PROVE '):
        per.append(cur); cur = {'ph': [], 'miss': [], 'rep': 0}
assert len(per) == len(rows), (len(per), len(rows))
def table(sel, title):
    tot = [[0] * 6 for _ in PH]; at = [[0] * 4 for _ in PH]
    for r in sel:
        for p, (k, a) in enumerate(r['ph']):
            for i in range(6): tot[p][i] += k[i]
            for i in range(4): at[p][i] += a[i]
    all_ = sum(map(sum, tot))
    print(f"== {title}: proof work {all_}, shift {sum(t[4] for t in tot)}")
    print(f"{'phase':13} {'work':>9} {'share':>6} {'whnf':>8} {'shift':>8} {'inst':>8} | at(var): calls work | at(term): calls work")
    for p, n in enumerate(PH):
        s = sum(tot[p])
        print(f"{n:13} {s:9} {s / all_:6.3f} {tot[p][1]:8} {tot[p][4]:8} {tot[p][5]:8} | {at[p][2]:8} {at[p][3]:8} | {at[p][0]:8} {at[p][1]:8}")
    print(f"at on a variable: {sum(a[3] for a in at)} work in {sum(a[2] for a in at)} calls; on a term: {sum(a[1] for a in at)} in {sum(a[0] for a in at)}")
seen, distinct = set(), []
for n, r in zip(rows, per):
    key = repr(r['ph'])
    if key not in seen: seen.add(key); distinct.append(r)
table(distinct, f"{len(distinct)} distinct rows")
table([per[rows.index('31_src')]], '31007a8141 (31_src)')
print("== repeats and misses per row")
for n, r in zip(rows, per):
    ms = r['miss']
    near = [m[1] for m in ms if m[1]]
    hist = collections.Counter(min(x[0], 9) for x in near)
    print(f"{n:22} repeats {r['rep']:3} misses {len(ms):3} first-at-depth {sum(1 for m in ms if not m[1]):3} nearest holes " + ' '.join(f"{k}{'+' if k == 9 else ''}:{v}" for k, v in sorted(hist.items())) + f" | source head closed {sum(m[2] for m in ms)} same head earlier {sum(1 for m in ms if m[3])}")
if len(sys.argv) > 3:
    c = collections.Counter(); terms = collections.Counter(); n = 0
    for l in io.open(sys.argv[3], encoding='utf-8'):
        if 'lets\t' not in l: continue
        l = l[l.index('lets\t'):]
        f = l.rstrip('\n').split('\t'); n += 1
        v = [int(x) for x in f[3:7]]
        for k, x in zip(['identity', 'exact', 'over', 'under'], v):
            c[k] += x; terms[k] += x > 0
        c[f[2]] += 1
    print(f"== lets over {n} census terms: forms {dict((k, c[k]) for k in ['specialised', 'source', 'NotCompiled'])}")
    for k in ['identity', 'exact', 'over', 'under']: print(f"{k:9} calls {c[k]:6} in {terms[k]:5} terms")
