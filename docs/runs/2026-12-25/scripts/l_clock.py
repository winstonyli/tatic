"""The late steps of the traced spin that hold no switch, device interrupt or DPC of their own CPU, matched against that CPU's clock interrupts, received IPIs and timer events (zz_j_trace8 under xperfquiet with CLOCKINT+IPI+TIMER; session item q2, 2026-12-25).
Events: xperf -a dumper lines CSwitch, Interrupt, DPC, DPCTmr, IpiReceive and UnknownEvent/Classic (the dumper names neither the clock interrupt nor the timer events: they are the PerfInfo provider {ce1dbfb4-...} by type code, of which only a time and a CPU are read here). The clocks are lined up as in k_other_cpus.py.
For each kind on the probe's CPU: its count, the unnamed steps with one inside (4 us either side), the same windows 700 us later and earlier (chance), the same for the unnamed steps 2.0 to 2.1 ms after the one before, the kind's own events (while the probe ran) that lie in any late step and in an unnamed one, and the time between its events.
Args: j_steps.txt, ev_all.txt, the thread id the test printed, its CPU."""
import sys, bisect, collections
steps = [(float(p[0]), float(p[1])) for p in (l.split() for l in open(sys.argv[1])) if p and p[0] != 'call']
tid, cpu = sys.argv[3], sys.argv[4]
away, pend, kern = [], None, []
pt = collections.defaultdict(list)   # kind -> times on the probe's CPU
for l in open(sys.argv[2], encoding='utf-8', errors='replace'):
    f = [c.strip() for c in l.split(',')]
    if f[0] == 'CSwitch':
        if len(f) < 17 or not f[1].isdigit(): continue
        t = int(f[1])
        if f[9] == tid: pend = t
        elif f[3] == tid and pend is not None: away.append((pend, t)); pend = None
    elif f[0] in ('Interrupt', 'DPC', 'DPCTmr') and f[1].isdigit():
        if f[3] == cpu: kern.append((int(f[1]) - int(f[2]), int(f[1])))
    elif f[0] == 'IpiReceive' and f[1].isdigit():
        if f[4] == cpu: pt['IPI received'].append(int(f[1]))
    elif f[0] == 'UnknownEvent/Classic' and f[1].isdigit() and f[4] == cpu:
        pt[f[5][1:9] + ' ' + f[6]].append(int(f[1]))
big = sorted(away, key=lambda a: a[0] - a[1])[:40]
votes = collections.Counter()
for o, i in big:
    for e, d in steps:
        if abs(d - (i - o)) < 25: votes[round((i - e) / 10)] += 1
b, n = votes.most_common(1)[0]
offs = sorted(i - e for o, i in big for e, d in steps if abs(d - (i - o)) < 25 and abs((i - e) / 10 - b) <= 1.5)
off = offs[len(offs) // 2]
TOL = 4.0
def idx(iv):  # intervals -> (starts sorted, running maximum of their ends)
    iv = sorted(iv); m, mx = [], float('-inf')
    for a, b in iv: mx = max(mx, b); m.append(mx)
    return [a for a, _ in iv], m
def has(ix, s, e):  # any interval that starts by e+TOL and ends at or after s-TOL
    j = bisect.bisect_right(ix[0], e + TOL)
    return j > 0 and ix[1][j - 1] >= s - TOL
A, K = idx(away), idx(kern)
allw = [(e - d + off, e + off) for e, d in steps]
neither = [w for w in allw if not has(A, *w) and not has(K, *w)]
ends = [x[1] for x in neither]
per = [x for x, g in zip(neither[1:], (b - a for a, b in zip(ends, ends[1:]))) if 2000 <= g < 2100]
t0, t1 = allw[0][0], allw[-1][1]
W, N = idx(allw), idx(neither)
print(f'offset {off:.1f} us ({n} votes); late steps {len(steps)}; holding no switch, device interrupt or DPC of CPU {cpu}: {len(neither)}, of which {len(per)} come 2.0 to 2.1 ms after the one before')
print('kind (provider, type code): events on the CPU while the probe ran; unnamed steps with one inside, 700 us later, 700 us earlier; the 2 ms steps with one inside, 700 us later; the events inside any late step, inside an unnamed one; median time between events, us (10th to 90th percentile)')
def count(ws, ix, shift): return sum(has(ix, s + shift, e + shift) for s, e in ws)
for k in sorted(pt, key=lambda k: -len(pt[k])):
    ts = sorted(t for t in pt[k] if t0 <= t <= t1)
    if not ts: continue
    T = idx([(t, t) for t in ts])
    g = sorted(b - a for a, b in zip(ts, ts[1:])); q = lambda f: g[int(len(g) * f)] if g else 0
    print(f'  {k:>16}: {len(ts):>6};  ' + ' '.join(f'{count(neither, T, x):>5}' for x in (0, 700, -700)) + ';  ' + ' '.join(f'{count(per, T, x):>5}' for x in (0, 700)) + f';  {sum(has(W, t, t) for t in ts):>5} {sum(has(N, t, t) for t in ts):>5};  {q(0.5)} ({q(0.1)} to {q(0.9)})')
# what is left: unnamed steps with none of the kinds above inside
L = idx([(t, t) for k in pt for t in pt[k]])
left = [w for w in neither if not has(L, *w)]
d = sorted(e - s for s, e in left)
print(f'unnamed steps with none of these inside: {len(left)}' + (f'; median {d[len(d)//2]:.1f} us, 90th {d[len(d)*9//10]:.1f}, max {d[-1]:.1f}, total {sum(d)/1000:.1f} ms' if d else ''))
dn = sorted(e - s for s, e in neither)
print(f'unnamed steps: median {dn[len(dn)//2]:.1f} us, 90th {dn[len(dn)*9//10]:.1f}, max {dn[-1]:.1f}, total {sum(dn)/1000:.1f} ms of {(t1 - t0)/1000:.0f} ms')
