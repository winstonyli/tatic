"""floor8x_hot.py <stacks.txt> <load base hex> <traced exe> <exe with line tables>: l1 (2026-11-23), self and inclusive
shares of the floor8x arm's sampled time by function, from floor8x_sample.sh's trace.

stacks.txt holds "S <ts> <tid> <ip>" for each sample of the arm's processes and "K <ts> <tid> <depth> <addr>" for each
frame in the exe (xperf -a dumper, filtered by awk; see the doc section). The traced exe has no debug info, and a rebuild
with line tables differs in .text by a few KB, so functions are matched between the two by their .pdata ranges: the
size sequences are aligned (difflib), a match needs equal sizes, and an address keeps its offset into its function.
Samples in unmatched functions are counted and named by RVA. A function's inclusive share counts a sample once however
often the function recurs in its stack. Run: python -P floor8x_hot.py <stacks.txt> <base> <exe> <lt exe> < /dev/null
"""
import bisect
import collections
import difflib
import re
import struct
import subprocess
import sys

path, base, traced, exe = sys.argv[1], int(sys.argv[2], 16), sys.argv[3], sys.argv[4]
PREF = 0x140000000


def pdata(f):
    """Sorted unique (begin, end) RVAs of the exe's RUNTIME_FUNCTION entries."""
    b = open(f, "rb").read()
    pe = struct.unpack_from("<I", b, 0x3C)[0]
    nsec, optsz = struct.unpack_from("<H", b, pe + 6)[0], struct.unpack_from("<H", b, pe + 20)[0]
    for i in range(nsec):
        s = pe + 24 + optsz + 40 * i
        if b[s:s + 8].rstrip(b"\0") == b".pdata":
            vsize, _, rsize, roff = struct.unpack_from("<IIII", b, s + 8)
            raw = b[roff:roff + min(vsize, rsize)]
            return sorted({(x, y) for x, y, _ in struct.iter_unpack("<III", raw[:len(raw) // 12 * 12]) if x})
    raise SystemExit(f"no .pdata in {f}")


A, B = pdata(traced), pdata(exe)
sm = difflib.SequenceMatcher(None, [e - s for s, e in A], [e - s for s, e in B], autojunk=False)
match = {}
for blk in sm.get_matching_blocks():
    for k in range(blk.size):
        match[blk.a + k] = blk.b + k
starts = [s for s, _ in A]
print(f"functions: traced {len(A)}, line-table build {len(B)}, matched by size {len(match)}")


def to_lt(rva):
    i = bisect.bisect_right(starts, rva) - 1
    if i < 0 or rva >= A[i][1]:
        return None, f"(rva {rva:#x}, no function)"
    if i not in match:
        return None, f"(unmatched function at rva {A[i][0]:#x}, {A[i][1] - A[i][0]} bytes)"
    return B[match[i]][0] + (rva - A[i][0]), None
samples = {}  # (ts, tid) -> [leaf ip, frames]
for line in open(path):
    p = line.split()
    if p[0] == "S":
        samples.setdefault((p[1], p[2]), [None, []])[0] = int(p[3], 16)
    else:
        samples.setdefault((p[1], p[2]), [None, []])[1].append(int(p[4], 16))
samples = {k: v for k, v in samples.items() if v[0] is not None}
tot = len(samples)
in_exe = lambda a: base <= a < base + 0x400000
rvas = sorted({a - base for v in samples.values() for a in [v[0], *v[1]] if in_exe(a)})
lt = {r: to_lt(r) for r in rvas}
addrs = sorted({x for x, _ in lt.values() if x is not None})
r = subprocess.run(["llvm-symbolizer", "--obj=" + exe, "--functions=linkage", "--demangle"],
                   input="\n".join(hex(a + PREF) for a in addrs) + "\n", capture_output=True, text=True)
blocks = r.stdout.strip("\n").split("\n\n")
assert len(blocks) == len(addrs), (len(blocks), len(addrs))
name = {a: re.sub(r"::h[0-9a-f]{16}$", "", b.split("\n")[0]) for a, b in zip(addrs, blocks)}


def nm(a):
    if not in_exe(a):
        return "(outside the exe)"
    x, why = lt[a - base]
    return why if x is None else name[x]
self_c, incl = collections.Counter(), collections.Counter()
for leaf, frames in samples.values():
    self_c[nm(leaf)] += 1
    for f in {nm(a) for a in [leaf, *frames]}:
        incl[f] += 1
print(f"samples {tot} (about 1 ms each)")
print("self:")
for n, v in self_c.most_common(25):
    print(f"  {100 * v / tot:5.1f}% {n[:140]}")
print("inclusive:")
for n, v in incl.most_common(45):
    print(f"  {100 * v / tot:5.1f}% {n[:140]}")
