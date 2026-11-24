"""g2: the share of a samply profile's busy main-thread samples spent instantiating, for the cost of an instantiation tick.

Usage: python -P ctax_prof.py <dir> <exe> < /dev/null   (<dir> holds pcs.json.gz and pcs.json.syms.json, as profile.ps1 writes)
Frames are named as prof_named.py (docs/runs/2026-10-18/scripts) names them: llvm-symbolizer against <exe>'s PDB, inlined
frames expanded. A sample is "in inst_rec" if any frame's name contains subst::inst_rec (its closures included, so a stacker
segment entered by inst_rec's own `grow` still counts), "in instantiate_n" likewise; stack roots are printed, since a sample
whose walk ends below an instantiation it sits in (a fiber started elsewhere, a stack cut at 256 frames) reads as outside.
"""
import bisect, collections, gzip, json, os, re, subprocess, sys

D, EXE = sys.argv[1], sys.argv[2]
p = json.load(gzip.open(f"{D}/pcs.json.gz"))
libs = p["libs"]
EXE_LIBS = {l["debugName"] for l in libs if l.get("name", "").lower() == os.path.basename(EXE).lower()}
assert EXE_LIBS, f"no library in the profile is {EXE}"
syms = json.load(open(f"{D}/pcs.json.syms.json"))
ST = syms["string_table"]
tables = {lib["debug_name"]: sorted((e["rva"], e["size"], ST[e["symbol"]]) for e in lib["symbol_table"]) for lib in syms["data"]}
IDLE = ("NtWaitFor", "NtDelayExecution", "NtWaitForWorkViaWorkerFactory", "ZwWaitFor", "NtRemoveIoCompletion", "NtWaitForAlertByThreadId")
threads = list(p["threads"]) + [t for sp in p.get("processes", []) for t in sp["threads"]]

per_thread = []
for t in threads:
    S, ft, fu, stt, rt = t["stringArray"], t["frameTable"], t["funcTable"], t["stackTable"], t.get("resourceTable")
    cache, chains = {}, []

    def frame(fr):
        if fr in cache:
            return cache[fr]
        f = ft["func"][fr]
        res = fu["resource"][f]
        lib = libs[rt["lib"][res]]["debugName"] if rt is not None and res is not None and res >= 0 else None
        addr = ft["address"][fr] if "address" in ft else None
        n = S[fu["name"][f]]
        m = re.match(r"^(?:fun_|0x)([0-9a-f]+)$", n)
        if lib in EXE_LIBS:
            out = ("exe", addr if addr is not None and addr >= 0 else (int(m.group(1), 16) if m else None))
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
        chains.append(chain)
    per_thread.append((t.get("name"), t.get("tid"), chains))

per_thread.sort(key=lambda x: -len(x[2]))
print("busy samples by thread:", [(n, tid, len(c)) for n, tid, c in per_thread[:4]])
samples = per_thread[0][2]  # the busiest thread: proof-cost-split runs its checks on one thread

addrs = sorted({f[1] for c in samples for f in c if f[0] == "exe" and f[1] is not None})
inp = "\n".join(hex(0x140000000 + a) for a in addrs) + "\n"
r = subprocess.run(["llvm-symbolizer", "--obj=" + EXE, "--functions=linkage", "--demangle", "--inlining"], input=inp, capture_output=True, text=True)
blocks = r.stdout.strip("\n").split("\n\n")
assert len(blocks) == len(addrs), (len(blocks), len(addrs))
names = {a: [l for l in b.split("\n")[0::2]] for a, b in zip(addrs, blocks)}

tot = len(samples)
roots, cnt, rooted = collections.Counter(), collections.Counter(), collections.Counter()
leaf_in = collections.Counter()
for c in samples:
    flat = []
    for f in c:
        flat.extend(names.get(f[1], [f"exe:{f[1]}"]) if f[0] == "exe" else [f[1]])
    root = "(cut at the frame limit)" if len(c) >= 256 else (c[-1][1] if c[-1][0] == "name" else "exe frame")
    roots[root] += 1
    ir = any("subst::inst_rec" in n for n in flat)
    inn = any("subst::instantiate_n" in n for n in flat)
    cnt["inst_rec"] += ir
    cnt["instantiate_n"] += inn
    cnt["either"] += ir or inn
    rooted[root, ir or inn] += 1
    if ir:
        leaf = re.sub(r"::h[0-9a-f]{16}$", "", flat[0])
        leaf_in[re.sub(r"<[^<>]*>", "", leaf)[:100]] += 1
print(f"busy samples {tot}")
for k in ("inst_rec", "instantiate_n", "either"):
    print(f"in {k}: {cnt[k]} = {100 * cnt[k] / tot:.2f}%")
print("stack roots (share of all; share of them in an instantiation):")
for n, v in roots.most_common(6):
    print(f"  {100 * v / tot:6.2f}% {n[:90]}  in-inst {100 * rooted[n, True] / v:.1f}%")
print("leaves of the inst_rec samples:")
for n, v in leaf_in.most_common(15):
    print(f"  {100 * v / cnt['inst_rec']:5.1f}% {n}")
