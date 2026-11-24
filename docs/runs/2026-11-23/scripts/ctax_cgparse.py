"""g2: instructions per instantiation tick from a callgrind file (ctax_cg.sh, --compress-strings=no, Ir only).

Usage: python -P ctax_cgparse.py <file.cg> <instantiation ticks> [<work> [<sites> <unread> <S> <frontier>]] < /dev/null
An outermost instantiation is a call edge into tatic_kernel::subst::inst_rec (or hc::inst_put) whose caller's name does
not contain "inst_rec" (the go closure, map_kids over it and inst_rec's own grow closures all do); an edge's cost is the
callee's inclusive Ir for those calls. Their sum over the instantiation ticks (mode 5's count) is Ir per tick.
"""
import collections, re, sys

path, ticks = sys.argv[1], int(sys.argv[2])
work = int(sys.argv[3]) if len(sys.argv) > 3 else None
fn = cfn = None
pending = False
total = None
edge = collections.Counter()   # (caller, callee) -> inclusive Ir
calls = collections.Counter()
self_ir = collections.Counter()
for line in open(path, encoding="utf-8", errors="replace"):
    if line.startswith("fn="):
        fn = line[3:].strip()
    elif line.startswith("cfn="):
        cfn = line[4:].strip()
    elif line.startswith("calls="):
        calls[fn, cfn] += int(line[6:].split()[0])
        pending = True
    elif line.startswith(("summary:", "totals:")):
        total = int(line.split()[1])
    elif line[:1].isdigit() or line[:1] in "+-*":
        parts = line.split()
        if len(parts) >= 2:
            ir = int(parts[1])
            if pending:
                edge[fn, cfn] += ir
                pending = False
            else:
                self_ir[fn] += ir

def strip(n):
    return re.sub(r"::h[0-9a-f]{16}$", "", n)

def is_(n, name):
    return re.fullmatch(re.escape(name) + r"(::h[0-9a-f]{16})?", n) is not None

print(f"total Ir {total}" + (f", per tick of work {total / work:.0f}" if work else ""))
out = {"inst_rec": 0, "inst_put": 0}
for (a, b), ir in edge.items():
    for k, name in (("inst_rec", "tatic_kernel::subst::inst_rec"), ("inst_put", "tatic_kernel::hc::inst_put")):
        if is_(b, name) and "inst_rec" not in a:
            out[k] += ir
            print(f"  outermost {k} from {strip(a)[:100]}: calls {calls[a, b]} Ir {ir}")
# the tax harness itself: mode 0 still calls tax::site at each nested site (go, inside inst_rec), so its inclusive Ir is
# taken out of the span (review of g2: about 35 Ir per site, 3% of the span)
harness = sum(ir for (a, b), ir in edge.items() if is_(b, "tatic_kernel::tax::site") and "inst_rec" in a)
print(f"harness: tax::site inside inst_rec {harness} Ir over {sum(n for (a, b), n in calls.items() if is_(b, 'tatic_kernel::tax::site') and 'inst_rec' in a)} calls")
span = out["inst_rec"] + out["inst_put"] - harness
print(f"outermost inst_rec {out['inst_rec']} ({100 * out['inst_rec'] / total:.2f}%), its inst_put {out['inst_put']}, less the harness; "
      f"span {span} ({100 * span / total:.2f}%) over {ticks} ticks: {span / ticks:.0f} Ir per instantiation tick "
      f"(inst_rec alone {out['inst_rec'] / ticks:.0f})")
for name in ("tatic_kernel::subst::instantiate_n", "tatic_kernel::subst::inst_rec"):
    inc = sum(ir for (a, b), ir in edge.items() if is_(b, name) and "inst_rec" not in a and "instantiate_n" not in a)
    print(f"edges into {name} from outside: {inc} ({100 * inc / total:.2f}%)")
print("top self Ir:")
for n, v in self_ir.most_common(12):
    print(f"  {100 * v / total:5.2f}% {strip(n)[:110]}")

# Optional (g2's c on one build): <file> ends in -0.cg and its -1/-2/-3.cg siblings exist; trailing args
# <sites> <unread> <S> <frontier> give the tax per site from the totals and c = (create + force * read) / Ir per tick.
if len(sys.argv) > 7:
    sites, unread, S, F = map(int, sys.argv[4:8])
    def tot(m):
        for l in open(path.replace("-0.cg", f"-{m}.cg"), encoding="utf-8", errors="replace"):
            if l.startswith(("summary:", "totals:")):
                return int(l.split()[1])
    I = [tot(m) for m in range(4)]
    k = span / ticks
    create, memo, force = (I[1] - I[0]) / sites, (I[2] - I[1]) / sites, (I[3] - I[2]) / sites
    read = (S - F) / S
    print(f"totals {I}; per site Ir: create {create:.0f} memo {memo:.0f} force {force:.0f}; suspension {create + force * read:.0f}")
    for name, cost in (("c_real", create + force * read), ("c_prereg", create + memo + force * read)):
        c = cost / k
        print(f"{name} {c:.3f}: net {100 * (unread - c * S) / work:.1f}% of ticks")
