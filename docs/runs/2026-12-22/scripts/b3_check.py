# b3 check: every Ok row of new_points*.txt against the closed form K*d*(d+1)/2 (K = 9, 10, 3 for terms 0, 1, 2); prints counts and any mismatch.
import sys, os, re
D = os.path.dirname(os.path.abspath(__file__)); K = {0: 9, 1: 10, 2: 3}
ok = bad = err = 0
for f in ("new_points.txt", "new_points2.txt"):
    for l in open(os.path.join(D, f), encoding="utf-8", errors="replace"):
        p = l.rstrip("\n").split("\t")
        if p[0] != "Q5R": continue
        t, d = int(p[2]), int(p[3]); m = re.match(r"Ok\((-?\d+)\)", p[4])
        if not m: err += 1; continue
        if int(m.group(1)) == K[t] * d * (d + 1) // 2: ok += 1
        else: bad += 1; print("WRONG", l)
print("ok", ok, "wrong", bad, "trap", err)
