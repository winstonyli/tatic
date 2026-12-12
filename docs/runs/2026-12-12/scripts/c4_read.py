# c4_read.py: per probe row, ok / build / check / total of three runs' out.log side by side (base sp1-phases3, th3 s2-th3-b1,
# c4 head scope), with their sums and the ratio of c4 to each; reads the three out.logs under claude-runs\tatic.
import io, re, os
root = os.path.expandvars(r'%LOCALAPPDATA%\claude-runs\tatic')
runs = ['2026-12-12-sp1-phases3', '2026-12-12-s2-th3-b1', '2026-12-12-c4-head-scope']
def rd(r):
    d = {}
    for l in io.open(os.path.join(root, r, 'out.log'), encoding='utf-8', errors='replace'):
        m = re.search(r'(\w+)\t(?:pipe|direct)\t.*?ok (\w+)\tbuild (\d+)\tcheck (\d+)\ttotal (\d+)', l)
        if m: d[m[1]] = (m[2], int(m[3]), int(m[4]), int(m[5]))
    return d
D = [rd(r) for r in runs]
assert len(set(map(len, D))) == 1, [len(d) for d in D]
print(f"{'row':20} ok(b/t/c) | build base th3 c4 | check base th3 c4 | total base th3 c4")
S = [[0] * 3 for _ in range(3)]
for n in D[0]:
    v = [d[n] for d in D]
    for i in range(3):
        for j in range(3): S[j][i] += v[i][1 + j]
    print(f"{n:20} {'/'.join(x[0] for x in v):14} | " + ' | '.join(' '.join(f"{x[1 + j]:7}" for x in v) for j in range(3)))
for j, nm in enumerate(['build', 'check', 'total']):
    print(f"SUM {nm}: base {S[j][0]} th3 {S[j][1]} c4 {S[j][2]}  c4/base {S[j][2] / S[j][0]:.3f} c4/th3 {S[j][2] / S[j][1]:.3f}")
