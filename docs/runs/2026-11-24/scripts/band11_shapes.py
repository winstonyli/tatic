"""band11_shapes.py: r3 (2026-11-24), what holds band 11's held-out misses near R's level in every arm.

Reads q1's outputs (floor_parts.sh, run 2026-11-24-q1-floor-parts: <run>/<arm>/s<salt>_l<loop>_11.txt) and the
ladder's rules (2026-11-24-ladder100). Per band-11 law: in how many of an arm's 9 loops it is missed (MACHINE or
NOTPROVED), split by shape (operators, shr1, constants). A law missed in all 9 loops of every arm is held by something
the mined rules never supply; one missed in only some loops is the miner's variance. Also prints the largest rule side
per arm, against the class table's size cap (9, the held files' header).
With a third argument, writes the always-missed laws there as a law file (s3 checks them with a larger table).
Run: python -P band11_shapes.py <q1 run dir> <ladder dir> [<law file out>] < /dev/null
"""
import collections
import os
import re
import sys

RUN, LAD = sys.argv[1:3]
OUT = sys.argv[3] if len(sys.argv) > 3 else None
ARMS = ["R", "S1650", "S3300", "F4950h", "S4950", "F4950", "F9900h", "S9900", "F39600h", "F79200h"]
LOOPS = [(s, l) for s in (1, 2, 3) for l in (1, 2, 3)]
OPS = ("add", "sub", "shl1", "shr1", "and", "or", "xor")


def size(t):  # operators plus leaves
    return len(re.findall(r"[a-z0-9]+\(", t)) + len(re.findall(r"(?<![a-z0-9])(?:[xyzu]|-?\d+)(?![a-z0-9(])", t))


def shape(law):
    ops = [o for o in OPS if o + "(" in law]
    arith = [o for o in ops if o in ("add", "sub", "shl1", "shr1")]
    return ("shr1 " if "shr1" in ops else "") + ("mixed" if arith and len(ops) > len(arith) else "arith" if arith
                                                  else "bool")


miss = {a: collections.Counter() for a in ARMS}
kind = {}
for a in ARMS:
    for s, l in LOOPS:
        for line in open(os.path.join(RUN, a, f"s{s}_l{l}_11.txt"), encoding="utf8", errors="replace"):
            m = re.match(r"(MACHINE \d+|NOTPROVED) (.*)", line.rstrip("\n"))
            if m:
                miss[a][m.group(2)] += 1
                kind.setdefault(m.group(2), set()).add(m.group(1).split()[0])
laws = set().union(*miss.values())
print(f"{len(laws)} band-11 laws missed somewhere; misses per arm: " +
      ", ".join(f"{a} {sum(miss[a].values())}" for a in ARMS))
always = {w for w in laws if all(miss[a][w] == 9 for a in ARMS)}
print(f"missed in all 9 loops of all 10 arms: {len(always)} laws = {9 * len(always)} misses per arm")
if OUT:
    open(OUT, "w", encoding="utf8").write("band-11 laws missed in every loop of every arm\n" +
                                          "".join(w + "\n" for w in sorted(always)))
by = collections.Counter(shape(w) for w in always)
print("  by shape: " + ", ".join(f"{k} {v}" for k, v in sorted(by.items())))
print("  by kind: " + ", ".join(f"{k} {v}" for k, v in sorted(collections.Counter(
    "/".join(sorted(kind[w])) for w in always).items())))
rest = laws - always
print(f"the other {len(rest)} laws: misses per arm " + ", ".join(f"{a} {sum(miss[a][w] for w in rest)}" for a in ARMS))
by = collections.Counter(shape(w) for w in rest)
print("  by shape: " + ", ".join(f"{k} {v}" for k, v in sorted(by.items())))
for a in ARMS:
    per = collections.Counter()
    for w in rest:
        per[shape(w)] += miss[a][w]
    print(f"  {a:8} misses by shape: " + ", ".join(f"{k} {v}" for k, v in sorted(per.items())))
for a in ARMS:
    src, side = ("S1650", "A") if a == "R" else (a, "B")
    sides = [size(x) for s, l in LOOPS
             for r in open(os.path.join(LAD, src, f"s{s}_{side}", f"cold_streams_streams_{l}_none", "rules.txt"),
                           encoding="utf8") if "->" in r for x in r.split("->")]
    print(f"{a}: largest rule side {max(sides)}, sides over 9: {sum(x > 9 for x in sides)} of {len(sides)}")
print("\nsample of the always-missed laws:")
for w in sorted(always, key=len)[:12]:
    print(f"  {shape(w):10} {'/'.join(sorted(kind[w])):17} {w}")
