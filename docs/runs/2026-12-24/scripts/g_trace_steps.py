"""Each late step of the traced spin matched to a context switch, an interrupt or a DPC on its CPU (zz_g_d_for_trace; session item k2, 2026-12-24).
Trace: profile.ps1 -Mode xperf (kernel flags with INTERRUPT+DPC) -Exe <run folder>/probe.exe -ExeArgs zz_g_d_for_trace,--nocapture -Out trace_g.etl; then
xperf -i trace_g.etl -a dumper | grep -aE "^ *(CSwitch|Interrupt|DPC|DPCTmr)," > ev_all.txt. The probe's clock and the trace's are lined up by the thread's longest times away.
Args: g_steps.txt (the test's file), ev_all.txt, the thread id the test printed, its CPU, and optionally the SampledProfile lines of that CPU (the trace's own 1 kHz sampling interrupt)."""
import sys, bisect, collections
steps, calls = [], []
for l in open(sys.argv[1]):
    p = l.split()
    if p[0] == 'call': calls.append((float(p[1]), float(p[2])))
    else: steps.append((float(p[0]), float(p[1])))
tid, cpu = sys.argv[3], sys.argv[4]
away, kern = [], []          # (out, in) of the thread on its CPU; (start, end, kind, name) of ISRs and DPCs there
pend = None
for l in open(sys.argv[2], encoding='utf-8', errors='replace'):
    f = [c.strip() for c in l.split(',')]
    if f[0] == 'CSwitch':
        if len(f) < 17 or not f[1].isdigit(): continue
        if f[9] == tid: pend = int(f[1])
        elif f[3] == tid and pend is not None: away.append((pend, int(f[1]))); pend = None
    elif f[0] in ('Interrupt', 'DPC', 'DPCTmr') and f[1].isdigit() and f[3] == cpu:
        ts, el = int(f[1]), int(f[2])
        kern.append((ts - el, ts, f[0], f[-1].split('!')[0]))
print(f'steps of 3 us or more {len(steps)}, calls {len(calls)}, times away {len(away)}, interrupts and DPCs on CPU {cpu}: {len(kern)}')
# offset: trace time = probe time + off. The longest times away against steps of nearly the same length.
big = sorted(away, key=lambda a: a[0] - a[1])[:40]
votes = collections.Counter()
for o, i in big:
    for e, d in steps:
        if abs(d - (i - o)) < 25: votes[round((i - e) / 10)] += 1
b, n = votes.most_common(1)[0]
offs = sorted(i - e for o, i in big for e, d in steps if abs(d - (i - o)) < 25 and abs((i - e) / 10 - b) <= 1.5)
off = offs[len(offs) // 2]
print(f'offset {off:.1f} us from {len(offs)} of the 40 longest times away (best bin {n} votes, next {votes.most_common(2)[-1][1]})')
away.sort(); kern.sort()
a_in = [a[1] for a in away]; k_end = [k[1] for k in kern]
TOL = 4.0
def overlap(lst, ends, s, e):
    out = []
    j = bisect.bisect_left(ends, s - TOL)
    while j < len(lst) and lst[j][0] <= e + TOL:
        if lst[j][1] >= s - TOL: out.append(lst[j])
        j += 1
    return out
names = ['3-30', '30-300', '300-1000', 'over 1000']
def size(d): return sum(d >= x for x in (30, 300, 1000))
tab = collections.defaultdict(lambda: [0] * 4); who = collections.Counter(); kinds = []
prof = sorted(int(l.split(',')[1]) for l in open(sys.argv[5], encoding='utf-8', errors='replace')) if len(sys.argv) > 5 else []
samp = []
print(f'profile samples on the CPU: {len(prof)}')
unexpl = []
for e, d in steps:
    s, e2 = e - d + off, e + off
    if overlap(away, a_in, s, e2): k = 'switch'
    else:
        ks = overlap(kern, k_end, s, e2)
        if ks:
            k = 'interrupt or DPC'
            who['+'.join(sorted({f'{x[2]} {x[3]}' for x in ks}))] += 1
        elif prof and bisect.bisect_right(prof, e2 + TOL) > bisect.bisect_left(prof, s - TOL): k = 'profile sample'; samp.append(d)
        else: k = 'neither'; unexpl.append(d)
    tab[k][size(d)] += 1; kinds.append((e, k))
print('late steps by what the trace shows inside them, by size in us (' + ', '.join(names) + '):')
for k in ('switch', 'interrupt or DPC', 'profile sample', 'neither'): print(f'  {k}: {tab[k]} total {sum(tab[k])}')
print('interrupt-or-DPC steps by what ran (top 12):')
for k, v in who.most_common(12): print(f'  {v} {k}')
unexpl.sort()
samp.sort()
if samp: print(f'profile sample: n {len(samp)}, median {samp[len(samp)//2]:.1f} us, 90th {samp[len(samp)*9//10]:.1f}, total {sum(samp)/1e3:.1f} ms')
if unexpl: print(f'neither: n {len(unexpl)}, median {unexpl[len(unexpl)//2]:.1f} us, 90th {unexpl[len(unexpl)*9//10]:.1f}, max {unexpl[-1]:.1f}, total {sum(unexpl)/1e3:.1f} ms')
for per in (500.0, 1000.0, 15625.0):
    for kk in ('neither', 'profile sample'):
        ph = [0] * 10
        for e, k in kinds:
            if k == kk: ph[int((e % per) / per * 10)] += 1
        print(f'{kk}: step ends by tenth of a {per:g} us period: {ph}')
ne = [e for e, k in kinds if k == 'neither']
gaps = [b - a for a, b in zip(ne, ne[1:])]
if gaps:
    hist = collections.Counter(min(int(g / 100), 30) for g in gaps)
    print('neither: time from one to the next, by 100 us (last = 3 ms or more):', [hist.get(i, 0) for i in range(31)])
# the other way: switches and kernel events on the CPU while the thread was on it that no late step covers
se = sorted((e - d + off, e + off) for e, d in steps); s_end = [x[1] for x in se]
miss_a = sum(1 for o, i in away if not overlap(se, s_end, o, i))
on = [k for k in kern if not overlap(away, a_in, k[0], k[1])]
miss_k = [k for k in on if not overlap(se, s_end, k[0], k[1])]
print(f'times away with no late step over them: {miss_a} of {len(away)}; interrupts and DPCs outside a time away: {len(on)}, of which under no late step: {len(miss_k)} (elapsed median {sorted(k[1]-k[0] for k in miss_k)[len(miss_k)//2] if miss_k else 0} us)')
# the call after each gap by the worst thing in the gap
ke = [x[0] for x in kinds]; prev = 0.0; grp = collections.defaultdict(list)
for a, d in calls:
    lo, hi = bisect.bisect_left(ke, prev), bisect.bisect_right(ke, a)
    ks = {k for _, k in kinds[lo:hi]}
    g = 'a switch' if 'switch' in ks else 'late steps but no switch' if ks else 'no late step'
    grp[g].append(d); prev = a + d
for g, v in grp.items():
    v.sort(); print(f'call after a gap with {g}: n {len(v)}, median {v[len(v)//2]:.2f} us, 10th {v[len(v)//10]:.2f}, 90th {v[len(v)*9//10]:.2f}')
