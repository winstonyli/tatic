"""ladder100_fit.py: m1 (2026-11-24), the count floor refitted on the ladder rerun at the mines' join budget of 100.

Arms: run 2026-11-24-ladder100 (held-out M per arm, the 9-loop sum over gate salts 1-3), with each arm's d taken from
the budget-1000 run (d is set by the extras generator, not the mines). Prints, for both budgets, the log law and the floor
model's profile over M_inf on the same nine arms, then for budget 100 the residual of the 79200 arm against fits to the
other eight (the i1 test). Reuses count_floor_fit.py's lstsq and floor_fit, which it imports (z1's printout comes first).
Run: python -P ladder100_fit.py < /dev/null
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "2026-11-22", "scripts"))
import count_floor_fit as z  # noqa: E402

D = [("shared 1650", 190, 0), ("shared 3300", 399, 0), ("fresh 4950 f.08", 638, 1), ("shared 4950", 638, 0),
     ("fresh 4950 f.16", 1276, 1), ("fresh 9900 f.08", 1375, 1), ("shared 9900", 1375, 0),
     ("fresh 39600 f.08", 5828, 1), ("fresh 79200 f.08", 11656, 1)]
M = {1000: [6112, 5564, 5291, 5167, 4885, 4690, 4567, 4322, None],  # 79200 at 1000: stopped by the commit guard
     100: [5943, 5366, 5180, 4998, 4579, 4408, 4435, 4094, 3965]}


def use(ms):
    z.ARMS = [(n, d, f, m) for (n, d, f), m in zip(D, ms) if m is not None]
    z.ys = [m for *_, m in z.ARMS]


def fits(label):
    n = len(z.ARMS)
    (a, nb, c), rss = z.lstsq([[1, math.log(d), f] for _, d, f, _ in z.ARMS], z.ys)
    prof = [(m, z.floor_fit(m)) for m in range(-6000, 4600, 50)]
    prof = [(m, f) for m, f in prof if f]
    mb, fb = min(prof, key=lambda t: t[1][0])
    ok = [m for m, f in prof if f[0] - fb[0] < 3.84]
    print(f"{label} ({n} arms), log law: M = {a:.0f} - {-nb:.0f} ln d + {c:.0f} f, chi2 {rss / z.SIGMA**2:.2f} (dof {n - 3})")
    print(f"{label} ({n} arms), floor best: M_inf {mb}, p {fb[1]:.2f}, fresh {fb[3]:+.0f}, chi2 {fb[0]:.2f} (dof {n - 4}); "
          f"M_inf consistent {min(ok)} .. {max(ok)}")
    return a, nb, c


print("\nbudget 1000 vs 100, arm by arm:")
for (n, d, _), a, b in zip(D, M[1000], M[100]):
    print(f"  {n:17} d {d:5}: {a if a else '-':>5} -> {b}" + (f" ({b - a:+})" if a else ""))
print()
use(M[1000])
fits("budget 1000")
use(M[100])
fits("budget 100")
use(M[100][:-1])
a, nb, c = fits("budget 100 without 79200")
d_new, m_new = D[-1][1], M[100][-1]
two = math.sqrt(2) * z.SIGMA
pred = a + nb * math.log(d_new) + c
print(f"79200 arm, held-out M {m_new}: log law predicts {pred:.0f}, residual {m_new - pred:+.0f} "
      f"({(m_new - pred) / two:+.1f} two-arm sigma)")
for m in (0, 1800, 2000, 3000, 3400, 3500, 3650, 3800):
    f = z.floor_fit(m)
    if f:
        p = m + f[2] * d_new ** -f[1] + f[3]
        print(f"  floor {m}: predicts {p:.0f}, residual {m_new - p:+.0f} ({(m_new - p) / two:+.1f} two-arm sigma)")
