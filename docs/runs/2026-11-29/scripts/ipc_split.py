"""ipc_split.py <ipc_A.tsv> <ipc_B.tsv>: from two tallies (ipc_nosym.sh, or ipc_tally.awk before a1), total cycles per
instruction (CPI) of each arm and B - A split exactly into mix (instruction shares moving between functions at A's
per-function CPI) and rate (each function's CPI changing, at B's shares): sum (sB - sA) * cA + sum sB * (cB - cA). A function with no instruction samples
in an arm takes that arm's total CPI. Then the top contributors to each term and the largest functions by B's cycles."""
import sys


def load(path):
    rows = {}
    with open(path, encoding="utf-8") as f:
        head = f.readline().split()
        for line in f:
            i, c, name = line.rstrip("\n").split("\t", 2)
            rows[name] = (int(i), int(c))
    return int(head[3]), int(head[5]), rows


ia, ca, a = load(sys.argv[1])
ib, cb, b = load(sys.argv[2])
cpia, cpib = ca / ia, cb / ib
names = set(a) | set(b)


def share(rows, tot, n):
    return rows.get(n, (0, 0))[0] / tot


def cpi(rows, n, fallback):
    i, c = rows.get(n, (0, 0))
    return c / i if i else fallback


mix = {n: (share(b, ib, n) - share(a, ia, n)) * cpi(a, n, cpia) for n in names}
rate = {n: share(b, ib, n) * (cpi(b, n, cpib) - cpi(a, n, cpia)) for n in names}
print(f"A: instr {ia} cycles {ca} CPI {cpia:.4f} | B: instr {ib} cycles {cb} CPI {cpib:.4f} | B/A instr {ib / ia:.4f} cycles {cb / ca:.4f}")
print(f"CPI B - A {cpib - cpia:+.4f} = mix {sum(mix.values()):+.4f} + rate {sum(rate.values()):+.4f}")
for label, d in (("mix", mix), ("rate", rate)):
    print(f"top {label} contributors (CPI):")
    for n in sorted(d, key=lambda n: -abs(d[n]))[:12]:
        print(f"  {d[n]:+.4f}  {n}")
print("largest by B's cycles: cycles% A B | instr% A B | IPC A B | function")
for n in sorted(names, key=lambda n: -b.get(n, (0, 0))[1])[:25]:
    (xa, ya), (xb, yb) = a.get(n, (0, 0)), b.get(n, (0, 0))
    ipc = lambda i, c: f"{i / c:.2f}" if c else "-"
    print(f"  {100 * ya / ca:5.2f} {100 * yb / cb:5.2f} | {100 * xa / ia:5.2f} {100 * xb / ib:5.2f} | {ipc(xa, ya)} {ipc(xb, yb)} | {n}")
