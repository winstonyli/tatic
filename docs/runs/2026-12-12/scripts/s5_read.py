"""s5_read.py ERR_LOG OUT_LOG: per probe row of `probe_terms` under s45-counters.patch, the work and time inside
re-walked subtrees (the outermost repeats of a pair the walk has met) against the walk and the whole `prove`;
rows with equal counters are counted once in the total. Times are of a debug build."""
import io, re, sys
err = io.open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\n')
names = [l.split('\t')[0].split('... ')[-1] for l in io.open(sys.argv[2], encoding='utf-8', errors='replace') if '\tbuild ' in l]
rows = []; prove = None
for l in err:
    m = re.match(r'REPT rewalk-work (\d+) rewalk-ns (\d+) outermost (\d+) walk-ns (\d+) prove-ns (\d+)', l)
    if m: cur = list(map(int, m.groups()))
    m = re.match(r'PROVE (\d+)', l)
    if m: rows.append(cur + [int(m.group(1))])
print(len(rows), len(names))
seen = set(); tot = [0]*6
for n, r in zip(names, rows):
    key = tuple(r[:1] + r[2:3] + r[5:])
    dup = key in seen; seen.add(key)
    print(f"{n:22} rewalk work {r[0]:7} of prove {r[5]:8} = {r[0]/r[5]:.3f}; time {r[1]/1e6:7.2f} ms of walk {r[3]/1e6:7.2f}, prove {r[4]/1e6:7.2f} = {r[1]/r[4]:.3f}; outermost {r[2]}{' (dup)' if dup else ''}")
    if not dup:
        for i in range(6): tot[i] += r[i]
print(f"distinct rows: rewalk work {tot[0]} of {tot[5]} = {tot[0]/tot[5]:.4f}; time {tot[1]/1e6:.1f} of prove {tot[4]/1e6:.1f} ms = {tot[1]/tot[4]:.4f}; walk time share of prove {tot[3]/tot[4]:.3f}")
