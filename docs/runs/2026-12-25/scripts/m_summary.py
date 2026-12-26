"""The timed probe from outside, by round (zz_m_outside's "M round" lines; session item r2, 2026-12-25): for each neighbour and gap, all spins, what the plain probe, the timed probe from outside (outer), its own total (inner) and its entry gain over no gap in the same round (medians, ns; the entry's mean too), with the fixed work's time before and after each case and, where the run has it, right after each probe.
Args: m.txt files."""
import sys, re
for path in sys.argv[1:]:
    rows = {}
    for l in open(path, encoding='utf-8', errors='replace'):
        m = re.match(r'M round (\d) neighbour (\w+) (\d+)us all: plain (\d+)/(\d+) \(n \d+\); outer (\d+)/(\d+) \(n \d+\); inner (\d+)/(\d+); entry (\d+)/(\d+); exit \d+/\d+; work (\d+) then (\d+)(?:, each (\d+)/(\d+))?', l)
        if m: rows[(int(m[1]), m[2], int(m[3]))] = [int(x) if x else None for x in m.groups()[3:]]
    print('==', path.replace(chr(92), '/').split('/')[-2])
    print('round neighbour gap: plain outer inner entry(median/mean) | gain over no gap: plain outer inner entry(median/mean) outer/plain | work before, after, each')
    for (r, nb, us), v in sorted(rows.items(), key=lambda k: (k[0][1], k[0][0], k[0][2])):
        z = rows[(r, nb, 0)]
        g = '' if us == 0 else f' | {v[0]-z[0]:6d} {v[2]-z[2]:6d} {v[4]-z[4]:6d} {v[6]-z[6]:4d}/{v[7]-z[7]:<4d} {(v[2]-z[2])/max(v[0]-z[0],1):5.2f}'
        print(f'{r} {nb:6s} {us:5d}: {v[0]:6d} {v[2]:6d} {v[4]:6d} {v[6]:4d}/{v[7]:<4d}{g} | {v[8]} {v[9]} {v[10] if v[10] else "-"}')
