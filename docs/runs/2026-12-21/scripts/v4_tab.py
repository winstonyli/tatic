# Tabulate icount results: per tag/mode/term, best and median at N=1e6 and 5e6 and instructions per call. Usage: tab.py <dir> <tag>...
import sys, re, os
d = sys.argv[1]
def get(tag, m, t, n):
    p = os.path.join(d, f"ic-{tag}-{m}-{t}-{n}.txt")
    s = open(p, encoding="utf-16" if open(p, "rb").read(2) in (b"\xff\xfe", b"\xfe\xff") else "utf-8").read()
    mm = re.search(r"best ([\d,]+)\s+median ([\d,]+)\s+\(median-best\)/best ([\d.]+)", s)
    return int(mm.group(1).replace(",", "")), int(mm.group(2).replace(",", "")), float(mm.group(3))
print("tag mode term best1M best5M ipc_best median1M median5M ipc_med spread1M spread5M")
for tag in sys.argv[2:]:
    for m in ("big", "small"):
        for t in ("inc", "fact"):
            b1, m1, s1 = get(tag, m, t, 1000000)
            b5, m5, s5 = get(tag, m, t, 5000000)
            print(tag, m, t, b1, b5, f"{(b5-b1)/4e6:.2f}", m1, m5, f"{(m5-m1)/4e6:.2f}", s1, s5)
