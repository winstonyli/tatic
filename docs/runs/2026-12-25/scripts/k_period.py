"""The time from one late step to the next in the traced spin: the steps that come about 2 ms apart and their median interval and its spread (zz_j_trace8; session item p2, 2026-12-25).
Args: j_steps.txt."""
import sys
st = [(float(a), float(b)) for a, b in (l.split() for l in open(sys.argv[1]))]
ends = [e for e, d in st]
g = sorted(b - a for a, b in zip(ends, ends[1:]) if 1900 <= b - a < 2200)
print('n', len(g), 'median', g[len(g)//2], 'p10', g[len(g)//10], 'p90', g[len(g)*9//10])
