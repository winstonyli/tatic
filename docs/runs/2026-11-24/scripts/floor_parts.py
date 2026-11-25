"""floor_parts.py: q1 (2026-11-24), held-out M split into its parts, and the count floor fitted per part.

Reads a floor_parts.sh run folder: per arm, salt, loop and band one check output with MACHINE <n> <law>, NOTPROVED <law>
and EXHAUSTED <law> lines and the CHECKED line. Per check, M = MACHINE laws + NOTPROVED laws (checked against the
CHECKED line's proved - free + none). Parts: machine (proved, but needing a whole-term machine proof) and not proved,
the latter split into laws with and without shr1; and band 11 against bands 13-17. Each part's noise is estimated from
the salt sums (three independent salts per arm; the loops of one salt share rules): the variance of an arm's 9-loop sum is
3 x the variance of its salt sums, pooled over the ten arms. The floor fits reuse count_floor_fit.py (log law against
M = M_inf + A d^-p + c f), with that part's sigma. With a second folder (the same checks at another JOIN_VISIT, q2, or on ablated rules, q3),
prints both side by side for the arms it has, and the laws that moved.
Run: python -P floor_parts.py <run folder> [<q2 run folder>] < /dev/null
"""
import math
import os
import re
import statistics
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "2026-11-22", "scripts"))
import count_floor_fit as z  # noqa: E402

D = {"S1650": (190, 0), "S3300": (399, 0), "F4950h": (638, 1), "S4950": (638, 0), "F4950": (1276, 1),
     "F9900h": (1375, 1), "S9900": (1375, 0), "F39600h": (5828, 1), "F79200h": (11656, 1)}
LADDER = {"R": 6400, "S1650": 5943, "S3300": 5366, "F4950h": 5180, "S4950": 4998, "F4950": 4579, "F9900h": 4408,
          "S9900": 4435, "F39600h": 4094, "F79200h": 3965}  # held-out M of run 2026-11-24-ladder100
BANDS = (11, 13, 15, 17)


def read(folder):
    """{arm: {(salt, loop, band): (machine set, notproved set, exhausted set)}}"""
    out = {}
    for arm in sorted(os.listdir(folder)):
        p = os.path.join(folder, arm)
        if not os.path.isdir(p):
            continue
        for f in os.listdir(p):
            m = re.match(r"s(\d)_l(\d)_(\d+)\.txt$", f)
            if not m:
                continue
            mach, nonep, exh, checked = set(), set(), set(), None
            for line in open(os.path.join(p, f), encoding="utf8", errors="replace"):
                line = line.rstrip("\r\n")
                if (g := re.match(r"MACHINE \d+ (.*)$", line)):
                    mach.add(g.group(1))
                elif line.startswith("NOTPROVED "):
                    nonep.add(line[10:])
                elif line.startswith("EXHAUSTED "):
                    exh.add(line[10:])
                elif (g := re.match(r"CHECKED (\d+) .*?\((\d+) with.*\), (\d+) not proved", line)):
                    checked = tuple(map(int, g.groups()))
            if checked is None:
                sys.exit(f"no CHECKED line in {arm}/{f}")
            pr, fr, no = checked
            assert (len(mach), len(nonep)) == (pr - fr, no), (arm, f, len(mach), len(nonep), checked)
            out.setdefault(arm, {})[tuple(map(int, m.groups()))] = (mach, nonep, exh)
    return out


PARTS = {  # part name -> count of one check (band b, machine set, notproved set)
    "M": lambda b, m, n: len(m) + len(n),
    "machine": lambda b, m, n: len(m),
    "not proved": lambda b, m, n: len(n),
    "not proved, shr1": lambda b, m, n: sum("shr1" in x for x in n),
    "not proved, no shr1": lambda b, m, n: sum("shr1" not in x for x in n),
    "band 11": lambda b, m, n: (len(m) + len(n)) * (b == 11),
    "bands 13-17": lambda b, m, n: (len(m) + len(n)) * (b != 11),
    "machine, bands 13-17": lambda b, m, n: len(m) * (b != 11),
    "pure boolean": lambda b, m, n: sum(not ARITH.search(x) for x in m | n),
}
ARITH = re.compile(r"(add|sub|shl1|shr1)\(")


def sums(arm_data, part):
    """(arm 9-loop sum, [salt sums])"""
    salts = [sum(PARTS[part](b, m, n) for (s, _, b), (m, n, _) in arm_data.items() if s == salt) for salt in (1, 2, 3)]
    return sum(salts), salts


def fit(part, data):
    arms = [a for a in D if a in data]
    tot = {a: sums(data[a], part) for a in data}
    sigma = math.sqrt(statistics.mean(3 * statistics.variance(s) for _, s in tot.values()))
    z.SIGMA = sigma
    z.ARMS = [(a, *D[a], tot[a][0]) for a in arms]
    z.ys = [m for *_, m in z.ARMS]
    n = len(arms)
    (a0, nb, c), rss = z.lstsq([[1, math.log(d), f] for _, d, f, _ in z.ARMS], z.ys)
    lo, hi = -2 * max(z.ys), min(z.ys)
    step = max(1, (hi - lo) // 300)
    prof = [(m, z.floor_fit(m)) for m in range(int(lo), int(hi), int(step))]
    prof = [(m, f) for m, f in prof if f]
    mb, fb = min(prof, key=lambda t: t[1][0])
    ok = [m for m, f in prof if f[0] - fb[0] < 3.84]
    r = tot["R"][0] if "R" in tot else None
    print(f"{part:22} R {r:5}  arms " + " ".join(f"{tot[a][0]:5}" for a in arms) + f"   sigma {sigma:5.0f}")
    print(f"{'':22} log law chi2 {rss / sigma**2:6.2f} (dof {n - 3}); floor M_inf {mb} (p {fb[1]:.2f}), chi2 {fb[0]:6.2f} "
          f"(dof {n - 4}), consistent {min(ok)} .. {max(ok)}" + (f"; floor/R {mb / r:.2f}" if r else ""))


def main():
    data = read(sys.argv[1])
    print("arm totals against the ladder run's held-out M:")
    for a in data:
        t = sums(data[a], "M")[0]
        print(f"  {a:8} {t:5}  ladder {LADDER.get(a)}  {'ok' if t == LADDER.get(a) else 'DIFFERS'}  "
              f"exhausted {sum(len(e) for _, _, e in data[a].values())}")
    print("\narms in d order: " + " ".join(a for a in D if a in data) + "\n")
    for part in PARTS:
        fit(part, data)
    for a in ("R", "F79200h"):
        if a in data:
            nonep = [x for (_, _, b), (_, n, _) in data[a].items() for x in n]
            print(f"\n{a}: not proved {len(nonep)}, with shr1 {sum('shr1' in x for x in nonep)}; without shr1, by band: "
                  + ", ".join(f"{b} {sum('shr1' not in x for (s, l, bb), (_, n, _) in data[a].items() if bb == b for x in n)}" for b in BANDS))
    if len(sys.argv) > 2:
        q2 = read(sys.argv[2])
        print(f"\nagainst: {sys.argv[2]}")
        for a in q2:
            for part in ("M", "machine", "not proved", "pure boolean"):
                base, lift = sums(data[a], part)[0], sums(q2[a], part)[0]
                print(f"  {a:8} {part:11} {base:5} -> {lift:5} ({lift - base:+})")
            for b in BANDS:
                base = sum(PARTS["M"](bb, m, n) for (_, _, bb), (m, n, _) in data[a].items() if bb == b)
                lift = sum(PARTS["M"](bb, m, n) for (_, _, bb), (m, n, _) in q2[a].items() if bb == b)
                print(f"  {a:8} band {b:2}     {base:5} -> {lift:5} ({lift - base:+})")
            gone = [(k, x) for k, (m, n, _) in data[a].items() for x in m | n if x not in q2[a][k][0] | q2[a][k][1]]
            new = [(k, x) for k, (m, n, _) in q2[a].items() for x in m | n if x not in data[a][k][0] | data[a][k][1]]
            print(f"  {a:8} laws freed {len(gone)}, newly hard {len(new)}; freed from not proved "
                  f"{sum(x in data[a][k][1] for k, x in gone)}")


main()
