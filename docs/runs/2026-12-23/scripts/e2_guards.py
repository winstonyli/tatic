# e2 guard count: for each term, from wat_<name>_d2.txt and wat_<name>_ctl.txt (dir argv[1]) counts the guards (extend, const, i64.eq, if) and the call_indirects, the tables (table lines) and the lines of WAT; joins with gate work from terms_ctl.txt / terms_d2.txt.
import sys, os, re, glob
D = sys.argv[1]
def work(tag):
    r = {}
    for l in open(os.path.join(D, f"terms_{tag}.txt"), encoding="utf-8", errors="replace"):
        m = re.match(r"E2T (\S+) gate=Accepted work=(\d+)", l)
        if m: r[m.group(1)] = int(m.group(2))
    return r
wc, wd = work("ctl"), work("d2")
print("term guards call_indirect tables_ctl tables_d2 wat_lines_ctl wat_lines_d2 work_ctl work_d2 delta delta_per_guard")
for f in sorted(glob.glob(os.path.join(D, "wat_*_d2.txt"))):
    name = os.path.basename(f)[4:-7]
    if name.startswith("t2_cps") is False and not re.match(r"(t|n|q|nt)\d", name): continue
    d2 = open(f, encoding="utf-8").read(); ctl = open(f.replace("_d2.txt", "_ctl.txt"), encoding="utf-8").read()
    g = len(re.findall(r"i64\.extend_i32_u\s+i64\.const \d+\s+i64\.eq", d2))
    ci = d2.count("call_indirect")
    tc, td = len(re.findall(r"^\s*\(table ", ctl, re.M)), len(re.findall(r"^\s*\(table ", d2, re.M))
    a, b = wc.get(name), wd.get(name)
    dl = (b - a) if a and b else None
    print(name, g, ci, tc, td, ctl.count("\n"), d2.count("\n"), a, b, dl, (round(dl / g) if g and dl is not None else "-"))
