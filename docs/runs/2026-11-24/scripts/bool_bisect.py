"""bool_bisect.py: r2 (2026-11-24), which rules decide how many of the 221 pure-boolean held-out laws a loop misses.

Q3 ("What the floor is made of", docs/tier-cycle/) found the 79200 arm missing 58-68 of the 221 held-out laws with only
and/or/xor in six of its nine loops and 0 in three, and the loss survived dropping every rule with a pure-boolean left
side. This runs the held-out check (CHK.exe, as floor_parts.sh does) on those 221 laws alone, under subsets of one loop's
rules, and delta-debugs (ddmin) to a 1-minimal subset K that keeps a test ("geN": misses(K) >= N, the rules that cost
laws; "leN": misses(K) <= N, the rules that prove them): removing any one rule of K fails it. A miss is a MACHINE or
NOTPROVED line. Prints every test and K, and checks K's complement too.
Run: python -P bool_bisect.py <exe> <rules.txt> <held dir> <work dir> <geN or leN> < /dev/null
"""
import os
import re
import subprocess
import sys

EXE, RULES, HELD, WORK = sys.argv[1:5]
OP, N = {"ge": ">=", "le": "<="}[sys.argv[5][:2]], int(sys.argv[5][2:])
ARITH = re.compile(r"(add|sub|shl1|shr1)\(")
os.makedirs(WORK, exist_ok=True)
laws = [l.rstrip("\n") for b in (11, 13, 15, 17) for l in open(os.path.join(HELD, f"held_{b}.txt"), encoding="utf8")
        if "=" in l and not ARITH.search(l)]
lawfile = os.path.join(WORK, "bool_laws.txt")
open(lawfile, "w", encoding="utf8").write("pure-boolean held laws of sizes 11-17\n" + "\n".join(laws) + "\n")
rules = [l.rstrip("\n") for l in open(RULES, encoding="utf8") if l.strip()]
seen = {}


def misses(idx):
    key = tuple(sorted(idx))
    if key in seen:
        return seen[key]
    rf = os.path.join(WORK, "rules.txt")
    open(rf, "w", encoding="utf8").write("".join(rules[i] + "\n" for i in key))
    env = dict(os.environ, MACHINE_STATE="0", CHECK_FAST="1", CHECK_RULES=rf, CHECK_LAWFILE=lawfile)
    out = subprocess.run([EXE, "rule_set_kernel_check", "--ignored", "--nocapture"], env=env, stdin=subprocess.DEVNULL,
                         capture_output=True, text=True, encoding="utf8", errors="replace").stdout
    if "CHECKED " not in out:
        sys.exit("no CHECKED line:\n" + out[-2000:])
    n = sum(1 for l in out.splitlines() if l.startswith(("MACHINE ", "NOTPROVED ")))
    seen[key] = n
    print(f"  {len(key):3} rules: {n} misses", flush=True)
    return n


full = list(range(len(rules)))
print(f"{len(laws)} pure-boolean laws, {len(rules)} rules in {RULES}")
print(f"all rules: {misses(full)}; no rules: {misses([])}")


def keeps(idx):
    return misses(idx) >= N if OP == ">=" else misses(idx) <= N


if not keeps(full) or keeps([]):
    sys.exit(f"misses {OP} {N} must hold for all rules and fail for none")
k, n = full, 2
while len(k) >= 2:  # ddmin: shrink k while keeps(k)
    parts = [k[i * len(k) // n:(i + 1) * len(k) // n] for i in range(n)]
    for p in parts:
        if keeps(p):
            k, n = p, 2
            break
    else:
        for p in parts:
            rest = [i for i in k if i not in p]
            if keeps(rest):
                k, n = rest, max(n - 1, 2)
                break
        else:
            if n >= len(k):
                break
            n = min(len(k), 2 * n)
print(f"\n1-minimal K ({len(k)} rules, {misses(k)} misses; {len(seen)} checks):")
for i in k:
    print(f"  {rules[i]}   (without it: {misses([j for j in k if j != i])})")
print(f"all rules but K: {misses([i for i in full if i not in k])} misses")
