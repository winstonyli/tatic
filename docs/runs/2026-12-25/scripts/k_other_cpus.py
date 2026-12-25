"""The late steps of the traced spin that hold no switch, interrupt or DPC of their own CPU, matched against every other CPU's events (zz_j_trace8; session item p2, 2026-12-25).
For each CPU: the share of those steps with a context switch, or an interrupt or DPC, of that CPU inside them (4 us either side), beside the same windows moved 700 us later and earlier (chance).
Events as for docs/runs/2026-12-24/scripts/g_trace_steps.py (xperf -a dumper, CSwitch, Interrupt, DPC lines); the clocks are lined up the same way.
The overlap test looks only at the first interval ending inside or after a window, so a long interrupt or DPC behind a shorter one is missed, in the steps and the moved windows alike.
Args: j_steps.txt, ev_all.txt, the thread id the test printed, its CPU."""
import sys, bisect, collections
steps = [(float(p[0]), float(p[1])) for p in (l.split() for l in open(sys.argv[1])) if p and p[0] != 'call']
tid, cpu = sys.argv[3], sys.argv[4]
away, pend = [], None
sw = collections.defaultdict(list)      # CPU -> switch times
kern = collections.defaultdict(list)    # CPU -> (start, end) of ISRs and DPCs
idle_in = collections.defaultdict(list)  # CPU -> times a non-idle thread was switched in after Idle
names = collections.defaultdict(collections.Counter)
for l in open(sys.argv[2], encoding='utf-8', errors='replace'):
    f = [c.strip() for c in l.split(',')]
    if f[0] == 'CSwitch':
        if len(f) < 17 or not f[1].isdigit(): continue
        t = int(f[1]); sw[f[16]].append((t, f[2].split('(')[0].strip(), f[8].split('(')[0].strip()))
        if f[9] == tid: pend = t
        elif f[3] == tid and pend is not None: away.append((pend, t)); pend = None
    elif f[0] in ('Interrupt', 'DPC', 'DPCTmr') and f[1].isdigit():
        ts, el = int(f[1]), int(f[2]); kern[f[3]].append((ts - el, ts, f[0] + ' ' + f[-1].split('!')[0]))
big = sorted(away, key=lambda a: a[0] - a[1])[:40]
votes = collections.Counter()
for o, i in big:
    for e, d in steps:
        if abs(d - (i - o)) < 25: votes[round((i - e) / 10)] += 1
b, n = votes.most_common(1)[0]
offs = sorted(i - e for o, i in big for e, d in steps if abs(d - (i - o)) < 25 and abs((i - e) / 10 - b) <= 1.5)
off = offs[len(offs) // 2]
TOL = 4.0
def has(starts_sorted, ends_sorted, s, e):  # any interval [a, b] with a <= e+TOL and b >= s-TOL (intervals short, sorted by end)
    j = bisect.bisect_left(ends_sorted, s - TOL)
    return j < len(ends_sorted) and starts_sorted[j] <= e + TOL
away.sort(); own_k = sorted(kern[cpu], key=lambda k: k[1])
a_s, a_e = [a[0] for a in away], [a[1] for a in away]
k_s, k_e = [k[0] for k in own_k], [k[1] for k in own_k]
neither = [(e - d + off, e + off) for e, d in steps if not has(a_s, a_e, e - d + off, e + off) and not has(k_s, k_e, e - d + off, e + off)]
ends = [x[1] for x in neither]
per = [x for x, g in zip(neither[1:], (b - a for a, b in zip(ends, ends[1:]))) if 2000 <= g < 2100]
print(f'offset {off:.1f} us; late steps {len(steps)}; holding nothing of CPU {cpu}: {len(neither)}, of which {len(per)} come 2.0 to 2.1 ms after the one before')
def share(ws, ts_s, ts_e, shift):
    return 100.0 * sum(has(ts_s, ts_e, s + shift, e + shift) for s, e in ws) / max(len(ws), 1)
print('CPU: events (switches, interrupts and DPCs); % of the unnamed steps with a switch of that CPU inside, the same 700 us later, 700 us earlier; then with an interrupt or DPC, later, earlier; then the 2 ms ones alone: switch, later; interrupt or DPC, later')
for c in sorted(set(sw) | set(kern), key=int):
    st = sorted(t for t, _, _ in sw[c]); ks = sorted(kern[c], key=lambda k: k[1])
    q_s, q_e = [k[0] for k in ks], [k[1] for k in ks]
    row = [share(neither, st, st, x) for x in (0, 700, -700)] + [share(neither, q_s, q_e, x) for x in (0, 700, -700)]
    row2 = [share(per, st, st, 0), share(per, st, st, 700), share(per, q_s, q_e, 0), share(per, q_s, q_e, 700)]
    print(f'  {c:>2}: {len(st):>7} {len(ks):>7};  ' + ' '.join(f'{x:5.1f}' for x in row) + ';  ' + ' '.join(f'{x:5.1f}' for x in row2))
# the other CPU of the core: what was switched in during an unnamed step, and how its events sit against the step's end
sib = str(int(cpu) ^ 1)
st = sorted(sw[sib]); tt = [x[0] for x in st]
who = collections.Counter(); lead = collections.Counter()
for s, e in per:
    lo, hi = bisect.bisect_left(tt, s - TOL), bisect.bisect_right(tt, e + TOL)
    for x in st[lo:hi]: who[f'{x[2]} -> {x[1]}'] += 1
    j = bisect.bisect_right(tt, e)
    if j: lead[min(int((e - tt[j - 1]) / 100), 20)] += 1
print(f'CPU {sib}, switches inside the 2 ms steps, old -> new thread (top 8): ' + '; '.join(f'{v} {k}' for k, v in who.most_common(8)))
print(f'CPU {sib}: time from its last switch to the end of each 2 ms step, by 100 us (last = 2 ms or more): {[lead.get(i, 0) for i in range(21)]}')
idle = sum(1 for x in st if x[1] == 'Idle'); print(f'CPU {sib}: {len(st)} switches in the trace, {idle} of them to Idle')
ks = sorted(kern[sib], key=lambda k: k[1]); kw = collections.Counter()
q_s, q_e = [k[0] for k in ks], [k[1] for k in ks]
for s, e in per:
    j = bisect.bisect_left(q_e, s - TOL)
    while j < len(ks) and ks[j][0] <= e + TOL: kw[ks[j][2]] += 1; j += 1
print(f'CPU {sib}, interrupts and DPCs inside the 2 ms steps (top 8): ' + '; '.join(f'{v} {k}' for k, v in kw.most_common(8)))
