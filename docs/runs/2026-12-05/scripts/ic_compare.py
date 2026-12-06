# ic_compare.py A.tsv B.tsv: compare two install censuses (docs/superpowers/spikes/2026-12-02-rc1-install-census.patch
# and 2026-12-05-install-census-after-stage3.patch; columns hash, verdict, reason, prover, arity, test, term).
# A is the stage-2 census, B the one after stage 3. A term was installed in A if the gate accepted it or a model prover
# proved it (NotCovered with a prover other than none/calls_a_parameter); in B only if the gate accepted it.
import sys
from collections import Counter, defaultdict

def load(p):
    d = defaultdict(lambda: {"rows": [], "tests": set()})
    for line in open(p, encoding="utf-8"):
        f = line.rstrip("\n").split("\t")
        if len(f) < 7:
            continue
        h, v, r, pr, ar, t, term = f[0], f[1], f[2], f[3], f[4], f[5], f[6]
        d[h]["rows"].append((v, r, pr))
        d[h]["tests"].add(t)
    return d

def installed(v, pr, after):
    if v == "Accepted":
        return "gate"
    if not after and v == "NotCovered" and pr not in ("", "none", "calls_a_parameter"):
        return pr
    return None

A, B = load(sys.argv[1]), load(sys.argv[2])
def inst(d, h, after):
    ps = {installed(v, pr, after) for v, r, pr in d[h]["rows"]}
    ps.discard(None)
    return sorted(ps)[0] if ps else None
def mixed(d, h, after):
    return len({installed(v, pr, after) is not None for v, r, pr in d[h]["rows"]}) > 1

print(f"distinct hashes: A {len(A)}  B {len(B)}  both {len(set(A)&set(B))}  only A {len(set(A)-set(B))}  only B {len(set(B)-set(A))}")
print("rows: A", sum(len(x['rows']) for x in A.values()), "B", sum(len(x['rows']) for x in B.values()))
print("mixed-installed hashes (some rows installed, some not): A", sum(mixed(A,h,False) for h in A), "B", sum(mixed(B,h,True) for h in B))
print("installed distinct: A", sum(inst(A,h,False) is not None for h in A), "by", Counter(inst(A,h,False) for h in A))
print("installed distinct: B", sum(inst(B,h,True) is not None for h in B), "by", Counter(inst(B,h,True) for h in B))
both = set(A) & set(B)
lost = sorted(h for h in both if inst(A,h,False) and not inst(B,h,True))
gain = sorted(h for h in both if not inst(A,h,False) and inst(B,h,True))
print(f"\nLOST install (in both censuses): {len(lost)}")
print(" by stage-2 prover:", dict(Counter(inst(A,h,False) for h in lost)))
def reason(h):
    return Counter((v, r) for v, r, pr in B[h]["rows"] if installed(v, pr, True) is None)
print(" by gate verdict+reason now:", dict(Counter(k for h in lost for k in reason(h))))
tc = Counter(t for h in lost for t in A[h]["tests"])
print(" by test (stage-2 rows' test):")
for t, n in tc.most_common():
    print(f"   {n:4d} {t}")
other = [h for h in lost if not all(v == "NotCovered" and r.startswith("over the work budget") for v, r in reason(h).elements())]
print(f"\nLOST for ANOTHER reason (not NotCovered over the work budget): {len(other)}")
for h in other:
    print("  ", h, sorted(A[h]["tests"]), dict(reason(h)), "stage2 prover", inst(A,h,False))
print(f"\nINSTALLED NOW, NOT BEFORE (in both): {len(gain)}")
for h in gain:
    print("  ", h, sorted(B[h]["tests"]), "stage2", A[h]["rows"][0][:2])
onlyA = sorted(set(A) - set(B)); onlyB = sorted(set(B) - set(A))
print(f"\nONLY IN A: {len(onlyA)}  installed in A: {sum(inst(A,h,False) is not None for h in onlyA)}")
print(" tests of those:", dict(Counter(t for h in onlyA for t in A[h]['tests'])))
print(f"ONLY IN B: {len(onlyB)}  installed in B: {sum(inst(B,h,True) is not None for h in onlyB)}")
print(" tests of those:", dict(Counter(t for h in onlyB for t in B[h]['tests'])))
tA = {t for x in A.values() for t in x["tests"]}; tB = {t for x in B.values() for t in x["tests"]}
print("\ntests only in A:", sorted(tA - tB))
print("tests only in B:", sorted(tB - tA))
