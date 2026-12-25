"""The traced thread's context switches by time away (zz_e_d under a kernel trace; session item i2, 2026-12-24).
Trace: profile.ps1 -Mode xperf -Exe <run folder>/probe.exe -ExeArgs zz_e_d,--nocapture -Out trace2.etl; then
xperf -i trace2.etl -a dumper | grep "^ *CSwitch," | grep " <tid>," with commas turned to spaces > cs.txt.
Args: cs.txt, the thread id the test printed, the test's seconds (the window is that long, ending at the last event)."""
import re, sys
tid = sys.argv[2]
pat = re.compile(r'CSwitch\s+(\d+)\s+(.*?)\(\s*(\d+)\)\s+(\d+)\s+\S+\s+\S+\s+\S+\s+\S+\s+(.*?)\(\s*(\d+)\)\s+(\d+)\s+\S+\s+\S+\s+(\S+)\s+(\S+)')
ev = []
for l in open(sys.argv[1], encoding='utf-8', errors='replace'):
    m = pat.search(l)
    if m: ev.append((int(m.group(1)), m.group(2).strip(), m.group(4), m.group(5).strip(), m.group(7), m.group(8), m.group(9)))
print('events', len(ev))
end = ev[-1][0]; t0 = end - int(float(sys.argv[3]) * 1e6)
outs = []; pend = None; by_state = {}; who = {}
for ts, nname, ntid, oname, otid, ostate, reason in ev:
    if ts < t0: continue
    if otid == tid:
        pend = (ts, ostate, nname); by_state[ostate] = by_state.get(ostate, 0) + 1
    elif ntid == tid and pend:
        outs.append((ts - pend[0], pend[1], pend[2])); pend = None
print('window s', (end - t0) / 1e6, 'switch-outs by old state', by_state, 'paired', len(outs))
edges = [3, 30, 300, 1000]; names = ['under 3', '3-30', '30-300', '300-1000', 'over 1000']
h = [0] * 5; tot = [0] * 5
for d, st, nn in outs:
    k = sum(d >= e for e in edges); h[k] += 1; tot[k] += d
    who[nn] = who.get(nn, 0) + 1
print('time away (us) per switch-out:', ', '.join(f'{n} {c} ({t/1e3:.1f} ms)' for n, c, t in zip(names, h, tot)))
print('total away ms', sum(tot) / 1e3)
print('who ran next, top:', sorted(who.items(), key=lambda kv: -kv[1])[:8])
