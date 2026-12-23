# e2 gate table: joins terms_ctl.txt, terms_d1.txt, terms_d2.txt (E2T rows) in the dir argv[1] into one table of verdict, gate work (and percent over the unchanged tree), tables, WAT equality to the unchanged tree, and the ungated-vs-eval row status.
import sys, os, re
D = sys.argv[1]
def load(t):
    r = {}
    for l in open(os.path.join(D, f"terms_{t}.txt"), encoding="utf-8", errors="replace"):
        m = re.match(r"E2T (\S+) (.*)", l.strip())
        if not m: continue
        s = m.group(2)
        v = re.search(r"gate=(Accepted|NotCovered|Rejected\(\w+\))", s)
        w = re.search(r"work=(\d+)", s); tb = re.search(r"tables=(\d+)", s); wt = re.search(r"wat=(\w+)", s)
        r[m.group(1)] = dict(v=v.group(1) if v else ("DECLINED" if "DECLINED" in s else "?"), w=int(w.group(1)) if w else None, t=int(tb.group(1)) if tb else None, wat=wt.group(1) if wt else None, diff="DIFF" in s)
    return r
c, d1, d2 = load("ctl"), load("d1"), load("d2")
print("term | verdict ctl/d1/d2 | work ctl d1 d2 | d1% d2% | tables ctl d1 d2 | wat==ctl d1 d2 | any DIFF vs eval (ctl d1 d2)")
for k in c:
    a, b, e = c[k], d1[k], d2[k]
    pc = lambda x: "-" if not (x["w"] and a["w"]) else "%+.1f" % (100 * (x["w"] - a["w"]) / a["w"])
    print(k, "|", a["v"], b["v"], e["v"], "|", a["w"], b["w"], e["w"], "|", pc(b), pc(e), "|", a["t"], b["t"], e["t"], "|", a["wat"] == b["wat"], a["wat"] == e["wat"], "|", a["diff"], b["diff"], e["diff"])
