# p1 (2026-11-25): a copy of docs/runs/2026-10-18/scripts/prof_named.py that names every function (not only church_bv/tatic) for
# inclusive counts and writes counts.json ({tot, self, incl}) and cut.json (stacks cut at MAX_FRAMES) beside the profile.
# Usage: python -P prof_dump.py <dir> <exe> [key ...] < /dev/null
import collections, gzip, json, re, subprocess, sys

D, EXE = sys.argv[1], sys.argv[2]
p = json.load(gzip.open(f"{D}/pcs.json.gz"))
libs = p["libs"]
# the profiled exe's own frames: the library whose module file is <exe>'s (its PDB name can differ: bv_prof.exe is a
# renamed copy of church_bv-<hash>.exe)
EXE_LIBS = {l["debugName"] for l in libs if l.get("name", "").lower() == __import__("os").path.basename(EXE).lower()}
assert EXE_LIBS, f"no library in the profile is {EXE}"
threads = list(p["threads"]) + [t for sp in p.get("processes", []) for t in sp["threads"]]
# PROF_THREAD=<name or tid>[,...]: only threads of those names (e.g. search::rule_miner) or tids (unnamed threads, such as
# one build's `build_sequence` workers), the table in named_<PROF_THREAD>.txt
ONLY = __import__("os").environ.get("PROF_THREAD")
threads = [t for t in threads if ONLY is None or {t.get("name"), str(t.get("tid"))} & set(ONLY.split(","))]
IDLE = ("NtWaitFor", "NtDelayExecution", "NtWaitForWorkViaWorkerFactory", "ZwWaitFor", "NtRemoveIoCompletion", "NtWaitForAlertByThreadId")
syms = json.load(open(f"{D}/pcs.json.syms.json"))
ST = syms["string_table"]
import bisect
tables = {lib["debug_name"]: sorted((e["rva"], e["size"], ST[e["symbol"]]) for e in lib["symbol_table"]) for lib in syms["data"]}

# per sample: list of frames, each (lib debugName, rva) or a name
samples = []
MAX_FRAMES = 256  # samply's stack depth limit: a stack this deep was cut off
roots = collections.Counter()
for t in threads:
    S, ft, fu, stt, rt = t["stringArray"], t["frameTable"], t["funcTable"], t["stackTable"], t.get("resourceTable")
    cache = {}

    def frame(fr):
        if fr in cache:
            return cache[fr]
        f = ft["func"][fr]
        res = fu["resource"][f]
        lib = libs[rt["lib"][res]]["debugName"] if rt is not None and res is not None and res >= 0 else None
        addr = ft["address"][fr] if "address" in ft else None
        n = S[fu["name"][f]]
        m = re.match(r"^(?:fun_|0x)([0-9a-f]+)$", n)
        out = None
        if lib in EXE_LIBS:
            rva = addr if addr is not None and addr >= 0 else (int(m.group(1), 16) if m else None)
            out = ("exe", rva)
        else:
            rows = tables.get(lib)
            if m and rows:
                rva = int(m.group(1), 16)
                i = bisect.bisect_right(rows, (rva, 1 << 62, "")) - 1
                if i >= 0 and rva < rows[i][0] + max(rows[i][1], 1):
                    n = rows[i][2]
            out = ("name", n)
        cache[fr] = out
        return out

    for s in t["samples"]["stack"]:
        if s is None:
            continue
        chain = []
        while s is not None:
            chain.append(frame(stt["frame"][s]))
            s = stt["prefix"][s]
        if chain[0][0] == "name" and chain[0][1].startswith(IDLE):
            continue
        samples.append(chain)
        # where the stack walk ended: a stack cut at samply's frame limit, or rooted anywhere but the thread's start
        # (a stacker fiber, say), never reaches its callers, so their inclusive shares below read low
        root = chain[-1][1] if chain[-1][0] == "name" else "exe frame"
        roots["(cut at the frame limit)" if len(chain) >= MAX_FRAMES else root] += 1

addrs = sorted({f[1] for c in samples for f in c if f[0] == "exe" and f[1] is not None})
inp = "\n".join(hex(0x140000000 + a) for a in addrs) + "\n"
r = subprocess.run(["llvm-symbolizer", "--obj=" + EXE, "--functions=linkage", "--demangle", "--inlining", "--no-untag-mte-tags"],
                   input=inp, capture_output=True, text=True)
if r.returncode != 0:
    r = subprocess.run(["llvm-symbolizer", "--obj=" + EXE, "--functions=linkage", "--demangle", "--inlining"], input=inp, capture_output=True, text=True)
blocks = r.stdout.strip("\n").split("\n\n")
assert len(blocks) == len(addrs), (len(blocks), len(addrs))


def short(s):
    while True:
        s2 = re.sub(r"<[^<>]*>", "", s)
        if s2 == s:
            break
        s = s2
    s = re.sub(r"::h[0-9a-f]{16}$", "", s)
    s = re.sub(r"\{\{closure\}\}", "{closure}", s)
    return s[:120]


# each address: its function names, innermost first (inlined frames expanded)
names = {}
for a, b in zip(addrs, blocks):
    ls = b.split("\n")
    names[a] = [short(ls[i]) for i in range(0, len(ls), 2)]

tot = len(samples)
selfc, incl = collections.Counter(), collections.Counter()
for c in samples:
    flat = []
    for f in c:
        if f[0] == "exe":
            flat.extend(names.get(f[1], [f"exe:{f[1]}"]))
        else:
            flat.append(f[1])
    selfc[flat[0]] += 1
    for n in set(flat):
        if True:
            incl[n] += 1
lines = [f"busy samples {tot}", "== stack roots (only stacks rooted at the thread's start reach every caller; doc 28's cold paragraph)"]
lines += [f"  {100*v/tot:5.1f}% {n}" for n, v in roots.most_common(6)]
lines += ["== self (leaf, inlined frames expanded)"]
lines += [f"  {100*v/tot:5.1f}% {n}" for n, v in selfc.most_common(40)]
lines += ["== inclusive (church_bv/tatic frames)"]
lines += [f"  {100*v/tot:5.1f}% {n}" for n, v in incl.most_common(60)]
# PROF_FRAMES=<frame>,<frame>: these frames' inclusive shares whatever their rank (two decimals, to compare builds)
for key in filter(None, __import__("os").environ.get("PROF_FRAMES", "").split(",")):
    lines += [f"== inclusive {key}: {100*incl[key]/tot:.2f}%"]
# optional leaf substrings: for samples whose leaf contains one, the first two church_bv/tatic frames above it
for key in sys.argv[3:]:
    by = collections.Counter()
    for c in samples:
        flat = []
        for f in c:
            flat.extend(names.get(f[1], [f"exe:{f[1]}"]) if f[0] == "exe" else [f[1]])
        if key in flat[0]:
            up = [n for n in flat[1:] if re.match(r"^(church_bv|tatic)::", n) and key not in n][:2]
            by[" < ".join(up)] += 1
    lines += [f"== callers of leaves matching {key!r}"] + [f"  {100*v/tot:5.1f}% {n}" for n, v in by.most_common(8)]
# PROF_PARENTS=<frame>,<frame>: for samples under each named frame, the church_bv/tatic frame directly inside it (what a
# numbered closure calls, to tell closures apart)
for key in filter(None, __import__("os").environ.get("PROF_PARENTS", "").split(",")):
    by = collections.Counter()
    for c in samples:
        flat = []
        for f in c:
            flat.extend(names.get(f[1], [f"exe:{f[1]}"]) if f[0] == "exe" else [f[1]])
        if key in flat:
            inner = [n for n in flat[: flat.index(key)] if re.match(r"^(church_bv|tatic)::", n)]
            by[inner[-1] if inner else "(leaf)"] += 1
    lines += [f"== inside {key}"] + [f"  {100*v/tot:5.1f}% {n}" for n, v in by.most_common(6)]
open(f"{D}/named" + (f"_{ONLY.replace(':', '_')}" if ONLY else "") + ".txt", "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
json.dump({"tot": tot, "self": selfc, "incl": incl}, open(f"{D}/counts.json", "w"))
cut = collections.Counter(); cutin = collections.Counter()
for c in samples:
    if len(c) >= MAX_FRAMES:
        flat = []
        for f in c:
            flat.extend(names.get(f[1], [f"exe:{f[1]}"]) if f[0] == "exe" else [f[1]])
        cut[flat[0]] += 1
        for n in set(flat):
            if re.match(r"^(church_bv|tatic)", n): cutin[n] += 1
json.dump({"cut_self": cut.most_common(8), "cut_incl": cutin.most_common(12)}, open(f"{D}/cut.json", "w"))
