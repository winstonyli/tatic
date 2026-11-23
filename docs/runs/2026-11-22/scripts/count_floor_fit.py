"""count_floor_fit.py: does held-out M against distinct laws per loop d show a floor? (z1, 2026-11-22)

Data: the seven arms of docs/tier-cycle/11-the-frontier-and-v0-5.md, "Count and slicing" (runs 2026-10-27-xgrid-*,
gate salts 1-3, budget 1000). Models, each with a fresh-slicing offset c:
  log:   M = a - b ln d + c f
  floor: M = M_inf + A d^-p + c f      (p > 0: M approaches M_inf as d grows)
Arm noise sigma = 100 (one 9-loop arm sum, same section). Prints the log law's chi2, the floor model's best fit, and the
profile of chi2 over M_inf (min over p, A, c): the M_inf values with delta chi2 < 3.84 are consistent at about 95%.
Pure Python (no numpy). Run: python -P count_floor_fit.py < /dev/null
"""
import math

ARMS = [  # (name, distinct laws per loop d, fresh slicing, held-out M)
    ("shared 1650", 190, 0, 6112), ("shared 3300", 399, 0, 5564), ("fresh 4950 f.08", 638, 1, 5291),
    ("shared 4950", 638, 0, 5167), ("fresh 4950 f.16", 1276, 1, 4885), ("fresh 9900 f.08", 1375, 1, 4690),
    ("shared 9900", 1375, 0, 4567),
]
SIGMA = 100.0


def lstsq(rows, ys):
    """Least squares by normal equations (small k); returns (coefficients, residual sum of squares)."""
    k = len(rows[0])
    a = [[sum(r[i] * r[j] for r in rows) for j in range(k)] for i in range(k)]
    b = [sum(r[i] * y for r, y in zip(rows, ys)) for i in range(k)]
    for i in range(k):  # Gauss-Jordan
        piv = max(range(i, k), key=lambda r: abs(a[r][i]))
        a[i], a[piv], b[i], b[piv] = a[piv], a[i], b[piv], b[i]
        for r in range(k):
            if r != i and a[i][i]:
                f = a[r][i] / a[i][i]
                a[r] = [x - f * y for x, y in zip(a[r], a[i])]
                b[r] -= f * b[i]
    x = [b[i] / a[i][i] for i in range(k)]
    rss = sum((y - sum(c * v for c, v in zip(x, r))) ** 2 for r, y in zip(rows, ys))
    return x, rss


ys = [m for *_, m in ARMS]
(a, nb, c), rss = lstsq([[1, math.log(d), f] for _, d, f, _ in ARMS], ys)
print(f"log law: M = {a:.0f} - {-nb:.0f} ln d + {c:.0f} f, chi2 {rss / SIGMA**2:.2f} (dof 4)")

PS = [i / 100 for i in range(2, 301)]


def floor_fit(m_inf):
    """Best (chi2, p, A, c) for a fixed floor, A >= 0."""
    best = None
    for p in PS:
        (A, c), rss = lstsq([[d ** -p, f] for _, d, f, _ in ARMS], [m - m_inf for m in ys])
        if A >= 0 and (best is None or rss < best[0]):
            best = (rss, p, A, c)
    return (best[0] / SIGMA**2, *best[1:]) if best else None


prof = [(m, floor_fit(m)) for m in range(-6000, 4600, 50)]
prof = [(m, f) for m, f in prof if f]
mbest, fbest = min(prof, key=lambda t: t[1][0])
print(f"floor model best: M_inf {mbest}, p {fbest[1]:.2f}, chi2 {fbest[0]:.2f} (dof 3)")
ok = [m for m, f in prof if f[0] - fbest[0] < 3.84]
print(f"M_inf consistent (delta chi2 < 3.84): {min(ok)} .. {max(ok)}; grid {prof[0][0]} .. {prof[-1][0]}")
for m in (0, 2000, 3000, 3500, 4000, 4200, 4400):
    f = floor_fit(m)
    if f:
        print(f"  M_inf {m}: chi2 {f[0]:.2f}, p {f[1]:.2f}, predicted shared M at d 2752 / 5504 / 13760: "
              + " / ".join(f"{m + f[2] * d ** -f[1]:.0f}" for d in (2752, 5504, 13760)))
loglaw = lambda d: a + nb * math.log(d)
print("log law predicted shared M at d 2752 / 5504 / 13760: " + " / ".join(f"{loglaw(d):.0f}" for d in (2752, 5504, 13760)))
