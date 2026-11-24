"""floor_test.py <d> <M> [<d> <M> ...]: b1 and i1 (2026-11-23), the count floor's discriminating arms against z1's fits.

Takes each new fresh arm's distinct laws per loop d and held-out M (its 9-loop sum over gate salts 1-3), in run order.
All but the last pair join z1's seven arms first (i1: b1's 39600 arm, d 5828, M 4322); then it prints, for the last arm,
the log law's and each fixed floor's prediction at its d (fitted to the arms so far, fresh slicing), its residual against
each in units of the two-arm noise (sigma 100 each, so 141), and the M_inf profile refitted with it (delta chi2 < 3.84 is
consistent at about 95%). Reuses count_floor_fit.py's arms and fits, which it imports, so z1's printout comes first.
Run: python -P floor_test.py <d> <M> [...] < /dev/null
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "2026-11-22", "scripts"))
import count_floor_fit as z  # noqa: E402

pairs = [(float(sys.argv[i]), float(sys.argv[i + 1])) for i in range(1, len(sys.argv) - 1, 2)]
for d, m in pairs[:-1]:
    z.ARMS.append((f"fresh {d:.0f}", d, 1, m))
z.ys = [m for *_, m in z.ARMS]


def fits(label):
    n = len(z.ARMS)
    (a, nb, c), rss = z.lstsq([[1, math.log(d), f] for _, d, f, _ in z.ARMS], z.ys)
    prof = [(m, z.floor_fit(m)) for m in range(-6000, 4600, 50)]
    prof = [(m, f) for m, f in prof if f]
    mb, fb = min(prof, key=lambda t: t[1][0])
    ok = [m for m, f in prof if f[0] - fb[0] < 3.84]
    print(f"{label} ({n} arms), log law: M = {a:.0f} - {-nb:.0f} ln d + {c:.0f} f, chi2 {rss / z.SIGMA**2:.2f} (dof {n - 3})")
    print(f"{label} ({n} arms), floor model best: M_inf {mb}, p {fb[1]:.2f}, chi2 {fb[0]:.2f} (dof {n - 4}); "
          f"M_inf consistent {min(ok)} .. {max(ok)}")
    return a, nb, c


if len(pairs) > 1:
    a, nb, c = fits("before")
else:
    a, nb, c = z.a, z.nb, z.c
d_new, m_new = pairs[-1]
print(f"\nnew arm: fresh, d {d_new:.0f}, held-out M {m_new:.0f}")
two = math.sqrt(2) * z.SIGMA
pred = a + nb * math.log(d_new) + c
print(f"log law predicts {pred:.0f}: residual {m_new - pred:+.0f} ({(m_new - pred) / two:+.1f} two-arm sigma)")
for m in (0, 1800, 2000, 3000, 3400, 3500, 3650, 4000):
    f = z.floor_fit(m)
    if f:
        p = m + f[2] * d_new ** -f[1] + f[3]
        print(f"  floor {m}: predicts {p:.0f}, residual {m_new - p:+.0f} ({(m_new - p) / two:+.1f} two-arm sigma)")

z.ARMS.append(("fresh new", d_new, 1, m_new))
z.ys = [m for *_, m in z.ARMS]
fits("with it")
