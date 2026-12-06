# ltrecount_table.py <raw run dir of ltrecount.sh>: A vs U vs B per salt and summed, from U.log, B.log and the arms' files.
# Prints markdown: held_lt M (cut % against A), control held-out M (change %), walk, match, op (ratio to A), job cpu, rules.
# Run as: python -P ltrecount_table.py <dir> < /dev/null
import glob, os, re, sys

d = sys.argv[1]

def rules(arm):
    n = lt = 0
    for f in glob.glob(os.path.join(arm, "cold*", "rules.txt")):
        for line in open(f, encoding="utf-8", errors="replace"):
            if line.strip():
                n += 1
                lt += "lt(" in line
    return n, lt

def work(s):
    return {k: int(v) for k, v in re.findall(r"(walk|match|op)=(\d+)", s)}

def num(path):
    try:
        return int(open(path).read().split()[0])
    except OSError:
        return None

data = {}  # arm -> salt -> dict
for gate, B in (("U", "U"), ("B", "B")):
    for line in open(os.path.join(d, gate + ".log"), encoding="utf-8", errors="replace"):
        m = re.match(r"salt (\d+): M A (\d+) B (\d+); held A (\d+) B (\d+); jobcpu A ([\d.]+) B ([\d.]+); work A (.*?) B (walk=.*)$", line)
        if not m:
            continue
        s = int(m[1])
        for arm, mi, h, cpu, w, g in (("A", m[2], m[4], m[6], m[8], "A"), (B, m[3], m[5], m[7], m[9], "B")):
            if arm == "A" and s in data.get("A", {}):
                continue
            arm_dir = os.path.join(d, gate, "s%d_%s" % (s, g))
            r = rules(arm_dir)
            data.setdefault(arm, {})[s] = dict(M=int(mi), held=int(h), cpu=float(cpu), w=work(w), lt=num(os.path.join(arm_dir, "held_lt_total.txt")), rules=r)

arms = [a for a in ("A", "U", "B") if a in data]
salts = sorted(data["A"])
def tot(a):
    t = dict(M=0, held=0, cpu=0.0, lt=0, w={"walk": 0, "match": 0, "op": 0}, rules=[0, 0])
    for s in salts:
        x = data[a][s]
        t["M"] += x["M"]; t["held"] += x["held"]; t["cpu"] += x["cpu"]; t["lt"] += x["lt"] or 0
        for k in t["w"]: t["w"][k] += x["w"][k]
        t["rules"][0] += x["rules"][0]; t["rules"][1] += x["rules"][1]
    return t
data_tot = {a: tot(a) for a in arms}
def pct(x, a): return "%+.1f%%" % (100.0 * (x - a) / a) if a else "-"
def row(label, a, s):
    x = data[a][s] if s != "all" else data_tot[a]
    base = data["A"][s] if s != "all" else data_tot["A"]
    w, bw = x["w"], base["w"]
    rat = lambda k: "%.2f G (%.2fx)" % (w[k] / 1e9, w[k] / bw[k])
    cut = "" if a == "A" else " (%s)" % pct(x["lt"], base["lt"])
    chg = "" if a == "A" else " (%s)" % pct(x["held"], base["held"])
    return "| %s | %s | %s%s | %s%s | %s | %s | %s | %.0f s (%.2fx) | %d / lt %d |" % (
        s, a, x["lt"], cut, x["held"], chg, rat("walk"), rat("match"), rat("op"), x["cpu"], x["cpu"] / base["cpu"], x["rules"][0], x["rules"][1])
print("| salt | arm | held_lt M | control M | walk | match | op | job cpu | rules (3 loops) |")
print("|---|---|---|---|---|---|---|---|---|")
for s in salts + ["all"]:
    for a in arms:
        print(row(s, a, s))
