# tp_query.py (2026-12-03, cleanup throughput survey TP): queries tp_flat.py's flat.pkl (leaf-first chains of function names).
# Usage: python -P tp_query.py <dir> top|incl|child|self|caller|stage [args] < /dev/null (see the modes below)
import collections, pickle, re, sys

D, mode, *a = sys.argv[1:]
P = pickle.load(open(f"{D}/flat.pkl", "rb"))
N, C = P["names"], P["chains"]
tot = len(C)
pct = lambda v: f"{100 * v / tot:6.2f}%"
OWN = re.compile(r"^(church_bv|tatic|tatic_kernel|tatic_wasm|tatic_rng)::")


def rows(c, n=40, f=None):
    for k, v in c.most_common(n):
        print(pct(v), k if f is None else f(k))


def fid(pat):  # ids of the names matching a regex
    r = re.compile(pat)
    return {i for i, n in enumerate(N) if r.search(n)}


if mode == "top":  # top <n>: self top n, then church_bv/tatic/kernel inclusive top n
    n = int(a[0]) if a else 40
    s = collections.Counter(N[c[0]] for c in C)
    print("== self"); rows(s, n)
    inc = collections.Counter()
    for c in C:
        for i in set(c):
            if OWN.match(N[i]) and "closure" not in N[i]:
                inc[N[i]] += 1
    print("== inclusive (own crates, closures left out)"); rows(inc, n)
elif mode == "incl":  # incl <regex>...: inclusive share of the samples with a frame matching each regex
    for pat in a:
        ids = fid(pat)
        print(pct(sum(1 for c in C if ids & set(c))), pat)
elif mode == "child":  # child <regex> [n]: for samples under a frame matching the regex, the own-crate frame just inside it
    ids = fid(a[0]); n = int(a[1]) if len(a) > 1 else 15
    by = collections.Counter(); under = 0
    for c in C:
        pos = [k for k, i in enumerate(c) if i in ids]
        if not pos:
            continue
        under += 1
        k = pos[-1]  # the outermost match
        j = next((x for x in range(k - 1, -1, -1) if OWN.match(N[c[x]]) and "closure" not in N[c[x]]), None)
        by[N[c[j]] if j is not None else "(self)"] += 1
    print(f"under {a[0]}: {pct(under)}"); rows(by, n)
elif mode == "self":  # self <regex> [n]: leaf self shares among samples under a frame matching the regex
    ids = fid(a[0]); n = int(a[1]) if len(a) > 1 else 15
    by = collections.Counter(); under = 0
    for c in C:
        if ids & set(c):
            under += 1; by[N[c[0]]] += 1
    print(f"under {a[0]}: {pct(under)}"); rows(by, n)
elif mode == "caller":  # caller <regex> [n]: for samples whose leaf matches, the nearest own-crate frame above it
    ids = fid(a[0]); n = int(a[1]) if len(a) > 1 else 10
    by = collections.Counter(); k0 = 0
    for c in C:
        if c[0] in ids:
            k0 += 1
            j = next((x for x in c[1:] if OWN.match(N[x]) and "closure" not in N[x]), None)
            by[N[j] if j is not None else "(none)"] += 1
    print(f"leaf {a[0]}: {pct(k0)}"); rows(by, n)
elif mode == "stage":  # stage: samples classified by the first matching stage frame, outermost-first order below
    print("busy", tot, "roots", P["roots"])
elif mode == "part":  # part <regex>...: each sample goes to the first regex (in the order given) matching any of its frames; the rest
    pats = [(p, fid(p)) for p in a]
    by = collections.Counter(); rest = []
    for c in C:
        s = set(c)
        for p, ids in pats:
            if ids & s:
                by[p] += 1; break
        else:
            by["(rest)"] += 1; rest.append(c)
    rows(by, 50)
    if rest:
        print("-- rest: outermost own-crate frames")
        o = collections.Counter(next((N[i] for i in reversed(c) if OWN.match(N[i]) and "closure" not in N[i]), "(none)") for c in rest)
        rows(o, 12)
        print("-- rest: leaves"); rows(collections.Counter(N[c[0]] for c in rest), 12)
elif mode == "selfown":  # selfown [n] [regex]: leaf samples (under a frame matching regex, default all) charged to the innermost own-crate frame
    n = int(a[0]) if a else 40; ids = fid(a[1]) if len(a) > 1 else None
    by = collections.Counter(); k0 = 0
    for c in C:
        if ids is not None and not ids & set(c):
            continue
        k0 += 1
        j = next((x for x in c if OWN.match(N[x]) and "closure" not in N[x] and "::_::" not in N[x]), None)
        by[N[j] if j is not None else "(no own frame) " + N[c[0]]] += 1
    print(f"charged {pct(k0)}"); rows(by, n)
elif mode == "split":  # split <regex> <stage regex>...: of the samples under <regex>, each goes to the first stage regex matching a frame
    ids = fid(a[0]); st = [(p, fid(p)) for p in a[1:]]
    by = collections.Counter(); under = 0
    for c in C:
        s = set(c)
        if not ids & s:
            continue
        under += 1
        for p, i2 in st:
            if i2 & s:
                by[p] += 1; break
        else:
            by["(other)"] += 1
    print(f"under {a[0]}: {pct(under)}"); rows(by, 20)
elif mode == "line":  # line <regex> [n]: samples charged to the innermost own-crate frame matching regex, by that frame's file:line (the line it is at, an inlined callee's cost included)
    r = re.compile(a[0]); n = int(a[1]) if len(a) > 1 else 15
    L = P["locs"]; LC = P["lchains"]; by = collections.Counter(); k0 = 0
    for c, lc in zip(C, LC):
        j = next((x for x, i in enumerate(c) if OWN.match(N[i]) and "closure" not in N[i] and "::_::" not in N[i]), None)
        if j is not None and r.search(N[c[j]]):
            k0 += 1; by[re.sub(r"^.*church-bv.src.", "", L[lc[j]]).replace("\\", "/")] += 1
    print(f"charged {pct(k0)}"); rows(by, n)
elif mode == "proc":  # proc [regex]...: busy samples per process id, and per regex the share of each process's samples under it
    pr = collections.Counter(P["pids"]); ps = [(p, fid(p)) for p in a]
    for pid, v in pr.most_common():
        print(pid, pct(v), *[f"{p}: {100 * sum(1 for c, q in zip(C, P['pids']) if q == pid and ids & set(c)) / v:.1f}%" for p, ids in ps])
elif mode == "up":  # up <regex> [n]: for samples with a frame matching regex (innermost match), the nearest own-crate frame outside it
    ids = fid(a[0]); n = int(a[1]) if len(a) > 1 else 10; by = collections.Counter(); k0 = 0
    for c in C:
        pos = [k for k, i in enumerate(c) if i in ids]
        if pos:
            k0 += 1; k = pos[-1]  # the outermost match, so recursion counts once
            j = next((x for x in c[k + 1:] if OWN.match(N[x]) and "closure" not in N[x] and not (ids & {x})), None)
            by[N[j] if j is not None else "(none)"] += 1
    print(f"under {a[0]}: {pct(k0)}"); rows(by, n)
elif mode == "util":  # util [bin seconds]: busy samples per time bin, per process, and the interval (ms) between samples of a thread as the cores' scale
    b = float(a[0]) if a else 5.0; T = P["times"]; t0 = min(T)
    bins = collections.defaultdict(collections.Counter)
    for t, p in zip(T, P["pids"]):
        bins[int((t - t0) / (1000 * b))][p] += 1
    print("sampling interval assumed 1 ms: cores busy = samples / (bin ms)")
    for k in sorted(bins):
        print(f"{k * b:6.0f}s", " ".join(f"{p}:{v / (1000 * b):5.2f}" for p, v in sorted(bins[k].items())), f"total {sum(bins[k].values()) / (1000 * b):5.2f}")
