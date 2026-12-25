"""Sampled-profile tally of one thread in a kernel trace (zz_e_d; session item j3, 2026-12-24): samples by image and, outside probe.exe, by function.
Input: xperf -tle -tti -i trace2.etl -symbols -a dumper (kernel symcache built first, as in SAMPLY.md) | grep "^ *SampledProfile," | grep " <tid>," > prof.txt.
Args: prof.txt, the test's seconds (the window ends at the last sample; only samples on CPU 4 count)."""
import sys, collections
rows = [[c.strip() for c in l.split(',')] for l in open(sys.argv[1], encoding='utf-8', errors='replace')]
rows = [r for r in rows if len(r) >= 8]
end = max(int(r[1]) for r in rows); t0 = end - int(float(sys.argv[2]) * 1e6)
w = [r for r in rows if int(r[1]) >= t0 and r[5] == '4']
print('samples of the thread on CPU 4 in the window', len(w), 'of', len(rows))
img = collections.Counter(r[7].split('!')[0] for r in w)
print('by image', img.most_common(8))
fn = collections.Counter(r[7] for r in w if not r[7].startswith('probe.exe'))
print('not in probe.exe:', sum(fn.values()))
for k, v in fn.most_common(25): print(' ', v, k)
