# m_kinds.py ERRLOG OUTLOG: per probe row, the proof's kernel work by worker (infer, whnf_step, nf_whnf, conv_whnf, shift,
# inst), the share of it inside the walk's two whnf calls (machine side, source side), and the continuation memo's
# misses that were the same pair lifted from a shallower depth (with TATIC_M4 set) or the same machine continuation only.
import io, re, sys
rows = [re.search(r'(\w+)\t(?:pipe|direct)\t.*?\tbuild (\d+)', l) for l in io.open(sys.argv[2], encoding='utf-8')]
rows = [(m[1], int(m[2])) for m in rows if m]
ks, miss = [], []
cur = 0
for l in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    if l.startswith('CNT '):
        cur += int(re.search(r'contmiss (\d+)', l)[1])
    if l.startswith('KINDS '):
        a, b = re.findall(r'\[(.*?)\]', l)
        ks.append(([int(x) for x in a.split(',')], [int(x) for x in b.split(',')]))
        miss.append(cur); cur = 0
assert len(ks) == len(rows)
N = ['infer', 'whnf', 'nf', 'conv', 'shift', 'inst']
for (n, bld), (p, w), ms in zip(rows, ks, miss):
    tot = sum(p)
    print(f"{n:21} prove {tot:7} " + ' '.join(f"{k} {v}" for k, v in zip(N, p)))
    print(f"{'':21}  walk whnf, machine " + ' '.join(f"{k} {v}" for k, v in zip(N, w[:6]) if v) + f" = {sum(w[:6])}; source " + ' '.join(f"{k} {v}" for k, v in zip(N, w[6:12]) if v) + f" = {sum(w[6:12])}; misses {ms} lifted-same {w[12]} machine-only {w[13]}")
