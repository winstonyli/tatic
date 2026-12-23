# c3 analysis: per-arm best/median ns/iter, A/A halves, new-old difference. usage: analyze.py times.txt [d]
import sys, statistics as st
d = int(sys.argv[2]) if len(sys.argv) > 2 else 20000000
rows = [l.split() for l in open(sys.argv[1]) if l.strip()]
arms = {'old': [], 'new': []}
for a, rep, n, ns in rows:
    arms[a].append((int(rep), int(n), int(ns) / d))
def summ(name, xs):
    v = [x[2] for x in xs]
    print(f"{name}: n={len(v)} best={min(v):.3f} median={st.median(v):.3f} max={max(v):.3f} ns/iter")
    return min(v), st.median(v)
res = {}
for a in arms:
    res[a] = summ(a, arms[a])
    reps = max(r for r, _, _ in arms[a])
    h1 = [x for x in arms[a] if x[0] <= reps // 2]
    h2 = [x for x in arms[a] if x[0] > reps // 2]
    b1, m1 = summ(a + " first half", h1)
    b2, m2 = summ(a + " second half", h2)
    print(f"  {a} A/A spread: best {abs(b1-b2)/min(b1,b2)*100:.2f}%  median {abs(m1-m2)/min(m1,m2)*100:.2f}%")
    # warm applies only (n>=1), the first apply of a process pays page faults for 160 MB
    w = [x[2] for x in arms[a] if x[1] >= 1]
    print(f"  {a} warm(n>=1): best={min(w):.3f} median={st.median(w):.3f}")
    res[a + 'w'] = (min(w), st.median(w))
for k, lab in ((0, 'best'), (1, 'median')):
    o, n = res['old'][k], res['new'][k]
    print(f"{lab} all: new-old = {n-o:+.3f} ns/iter = {(n-o)/o*100:+.2f}%")
    o, n = res['oldw'][k], res['neww'][k]
    print(f"{lab} warm: new-old = {n-o:+.3f} ns/iter = {(n-o)/o*100:+.2f}%")
# paired per-rep medians
po = {r: st.median([x[2] for x in arms['old'] if x[0] == r]) for r in set(x[0] for x in arms['old'])}
pn = {r: st.median([x[2] for x in arms['new'] if x[0] == r]) for r in po}
diffs = [(pn[r] - po[r]) / po[r] * 100 for r in sorted(po)]
print("paired per-rep median diff % :", " ".join(f"{x:+.1f}" for x in diffs))
print(f"paired median {st.median(diffs):+.2f}%  new faster in {sum(1 for x in diffs if x<0)}/{len(diffs)} reps")
