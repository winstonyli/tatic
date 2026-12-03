# tp_flat.py (2026-12-03, cleanup throughput survey TP): prof_dump.py's front half (symbolise a samply profile's sampled addresses with
# llvm-symbolizer, inlined frames expanded) that writes every busy sample as a leaf-first chain of function ids to flat.pkl
# beside the profile, for tp_query.py. Usage: python -P tp_flat.py <dir> <exe> < /dev/null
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
spid = []
stime = []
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

    for s, tm in zip(t["samples"]["stack"], t["samples"]["time"]):
        if s is None:
            continue
        chain = []
        while s is not None:
            chain.append(frame(stt["frame"][s]))
            s = stt["prefix"][s]
        if chain[0][0] == "name" and chain[0][1].startswith(IDLE):
            continue
        samples.append(chain)
        spid.append(t.get('pid'))
        stime.append(tm)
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
lines_of = {}
for a, b in zip(addrs, blocks):
    ls = b.split("\n")
    names[a] = [short(ls[i]) for i in range(0, len(ls), 2)]
    lines_of[a] = [re.sub(r"^.*[\/]", "", ls[i + 1]).rsplit(":", 1)[0] if i + 1 < len(ls) else "?" for i in range(0, len(ls), 2)]

import pickle
ids, chains, lids, lchains = {}, [], {}, []
for c in samples:
    flat, fl = [], []
    for f in c:
        if f[0] == "exe":
            flat.extend(names.get(f[1], [f"exe:{f[1]}"]))
            fl.extend(lines_of.get(f[1], ["?"]))
        else:
            flat.append(f[1])
            fl.append("?")
    chains.append([ids.setdefault(n, len(ids)) for n in flat])
    lchains.append([lids.setdefault(n, len(lids)) for n in fl])
pickle.dump({"names": list(ids), "chains": chains, "roots": dict(roots), "locs": list(lids), "lchains": lchains, "pids": spid, "times": stime}, open(f"{D}/flat.pkl", "wb"))
print(len(chains), "samples,", len(ids), "names")
