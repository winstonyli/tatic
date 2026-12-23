# e2 mutant summary: reads mut_<name>.txt (E2T rows) in the dir argv[1]; per mutant counts terms by gate verdict layer, flags any term Accepted whose ungated answers DIFF from eval (a wrong value accepted), and Accepted terms whose WAT differs from the unmutated d2 (the mutant took effect).
import sys, os, glob, re
D = sys.argv[1]
def load(p):
    r = {}
    for l in open(p, encoding="utf-8", errors="replace"):
        m = re.match(r"E2T (\S+) (.*)", l.strip())
        if m: r[m.group(1)] = m.group(2)
    return r
base = load(os.path.join(D, "mut_base.txt"))
def verdict(s):
    m = re.search(r"gate=(Accepted|NotCovered|Rejected\((\w+)\))", s)
    if m: return m.group(1)
    return "DECLINED" if "DECLINED" in s else ("PANIC" if "PANIC" in s else "?")
def wat(s):
    m = re.search(r"wat=(\w+)", s); return m.group(1) if m else None
for f in sorted(glob.glob(os.path.join(D, "mut_*.txt"))):
    name = os.path.basename(f)[4:-4]
    if name == "base": continue
    r = load(f)
    counts, accepted_changed, accepted_wrong = {}, [], []
    for t, s in r.items():
        v = verdict(s); counts[v] = counts.get(v, 0) + 1
        if v == "Accepted" and wat(s) != wat(base.get(t, "")): accepted_changed.append(t)
        if v == "Accepted" and "DIFF" in s: accepted_wrong.append(t)
    verdict_changed = [t for t in r if verdict(r[t]) != verdict(base.get(t, ""))]
    print(f"{name}: terms {len(r)} verdicts {counts} | verdict moved vs base on {len(verdict_changed)} | Accepted with a changed WAT: {accepted_changed} | Accepted with a DIFF vs eval: {accepted_wrong}")
