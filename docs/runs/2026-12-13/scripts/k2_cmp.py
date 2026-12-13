# k2_cmp.py: compare the K2PROBE lines of two lib-suite runs of `curry` (before = pre-i4 specialise.rs, after = HEAD).
# usage: python -P k2_cmp.py <before_err.log> <after_err.log>   (stdin not read)
import re, sys
pat = re.compile(r'K2PROBE test=(\S+) base=Hash\("(\w+)"\) (?:none|check=(\S+) term=Hash\("(\w+)"\) trace=\[(.*)\])\s*$')
st = re.compile(r'Step \{ kind: (\w+), redex: Hash\("(\w+)"\) \}')

def load(path):
    d = {}; tests = {}; bad = 0; n = 0
    for l in open(path, encoding="utf-8", errors="replace"):
        if "K2PROBE" not in l: continue
        m = pat.search(l.strip())
        if not m: bad += 1; print("UNPARSED", l[:200]); continue
        n += 1
        t, b, ck, term, tr = m.groups()
        v = ("none",) if term is None else (ck, term, tuple(st.findall(tr)))
        d.setdefault(b, set()).add(v)
        tests.setdefault(b, set()).add(t)
    return d, tests, bad, n

a, ta, ba, na = load(sys.argv[1]); b, tb, bb, nb = load(sys.argv[2])
print("lines", na, nb, "unparsed", ba, bb, "distinct bases", len(a), len(b))
print("none bases", sum(v == {("none",)} for v in a.values()), sum(v == {("none",)} for v in b.values()))
print("multi-valued bases", sum(len(v) > 1 for v in a.values()), sum(len(v) > 1 for v in b.values()))
oa = sorted(set(a) - set(b)); ob = sorted(set(b) - set(a))
print("only before", len(oa), "only after", len(ob))
for k in oa: print("  only-before", k[:12], sorted(ta[k]), a[k] == {("none",)} and "none" or "curried")
for k in ob: print("  only-after", k[:12], sorted(tb[k]), b[k] == {("none",)} and "none" or "curried")
for nm, d in (("before", a), ("after", b)):
    ref = sum(1 for v in d.values() for x in v if x[0] == "REFUSED" or (x[0] not in ("none", "ok") and x[0].startswith("REFUSED")))
    nonok = [(k[:12], x[0]) for k, v in d.items() for x in v if x[0] not in ("none", "ok")]
    print("checker refusals", nm, len(nonok), nonok[:10])
same = 0; dec_b = []; dec_a = []; termdiff = []; order = []; hashdiff = []; other = []
for k in sorted(set(a) & set(b)):
    if a[k] == b[k]: same += 1; continue
    if len(a[k]) != 1 or len(b[k]) != 1: other.append((k, "multi")); continue
    x = next(iter(a[k])); y = next(iter(b[k]))
    if x[0] == "none": dec_b.append(k); continue      # declined before, curried after
    if y[0] == "none": dec_a.append(k); continue      # curried before, declined after
    if x[1] != y[1]: termdiff.append(k)
    xs, ys = x[2], y[2]
    if xs == ys: other.append((k, "check-status only")); continue
    if sorted(xs) == sorted(ys): order.append(k)
    else: hashdiff.append(k)
print("common bases", len(set(a) & set(b)), "identical", same)
print("declined BEFORE, curried AFTER:", len(dec_b))
for k in dec_b: print("   ", k[:12], sorted(tb[k]), "after", next(iter(b[k]))[0])
print("curried BEFORE, declined AFTER:", len(dec_a))
for k in dec_a: print("   ", k[:12], sorted(ta[k]))
print("result term differs:", len(termdiff), [k[:12] for k in termdiff])
print("trace differs, same multiset other order:", len(order))
for k in order: print("   ", k[:12], sorted(ta[k]))
print("trace differs, different redex hashes:", len(hashdiff))
for k in hashdiff:
    xs = next(iter(a[k]))[2]; ys = next(iter(b[k]))[2]
    kinds = lambda t: [s[0] for s in t]
    print("   ", k[:12], sorted(ta[k]), "kinds", kinds(xs) == kinds(ys), len(xs), len(ys),
          "BetaV same", [s for s in xs if s[0] == "BetaV"] == [s for s in ys if s[0] == "BetaV"],
          "Eta count", sum(s[0] == "Eta" for s in xs), sum(s[0] == "Eta" for s in ys))
print("other", other)
# detail: the Eta tails of every base whose trace differs (short hashes), and the one-sided base
print("--- detail")
for k in order + hashdiff:
    xs = next(iter(a[k]))[2]; ys = next(iter(b[k]))[2]
    f = lambda t: [s[0] + ":" + s[1][:6] for s in t if s[0] == "Eta"]
    print(k[:12], "BetaV same:", [s for s in xs if s[0] == "BetaV"] == [s for s in ys if s[0] == "BetaV"])
    print("   before Eta", f(xs)); print("   after  Eta", f(ys))
    print("   same set of Eta hashes:", set(f(xs)) == set(f(ys)), "| after = sorted-by-?:", f(ys) == f(xs)[::-1])
for k in ob:
    print("only-after", k[:12], [(s[0], s[1][:6]) for s in next(iter(b[k]))[2]], next(iter(b[k]))[0])
