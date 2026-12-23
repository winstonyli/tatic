# e3 helper: per named mutation category, count (verdict, wasm validity) over all matrix outputs
import sys, collections
rows = []
for f in sys.argv[1:]:
    for l in open(f, encoding="utf-8", errors="replace").read().replace("\r", "").split("\n"):
        i = l.find("E3M\t")
        if i >= 0:
            rows.append(l[i:].split("\t"))


def cat(r):
    op, ins = r[5].split("(")[0], r[4].split(":")[0]
    if op == "Del" and ins in ("wrap", "extend"):
        return "drop " + ins
    if op in ("WrapToExtend", "ExtendToWrap"):
        return "swap wrap<->extend"
    if op == "GetTo":
        return "local.get slot swapped"
    if op == "GetToI32Const":
        return "local.get -> i32.const 0"
    if op == "SetTo":
        return "local.set slot swapped"
    if op == "ConstToI32":
        return "const -> i32.const"
    if op == "I32ToConst":
        return "i32.const -> const"
    if op == "InsWrap":
        return "insert wrap after any"
    if op == "InsExtend":
        return "insert extend after any"
    if op == "InsWrapExtend":
        return "insert wrap+extend after any"
    if op == "Del":
        return "drop other instr"
    return op


c = collections.defaultdict(collections.Counter)
for r in rows:
    c[cat(r)][(r[6], "valid" if r[7] == "valid" else "invalid")] += 1
for k in sorted(c):
    t = c[k]
    rej = sum(v for (g, w), v in t.items() if g.startswith("Rejected"))
    print(f"{k:32s} total={sum(t.values()):5d} acc+valid={t[('Accepted','valid')]:4d} acc+invalid={t[('Accepted','invalid')]:4d} rejected={rej:5d} notcovered={sum(v for (g, w), v in t.items() if g == 'NotCovered')}")
