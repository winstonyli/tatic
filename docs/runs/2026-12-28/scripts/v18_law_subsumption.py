"""Count accepted SUBST laws whose left side holds an instance of another accepted law's left side when a law variable may bind a compound term."""
import sys, io, re
def parse(s):
    toks = re.findall(r"\(|\)|[^\s()]+", s); pos = [0]
    def go():
        t = toks[pos[0]]; pos[0] += 1
        if t != "(": return t
        out = []
        while toks[pos[0]] != ")": out.append(go())
        pos[0] += 1
        return tuple(out)
    return go()
def isvar(t): return isinstance(t, str) and re.fullmatch(r"v\d+", t)
def match(p, t, b):
    if isvar(p):
        if p in b: return b[p] == t
        b[p] = t; return True
    if isinstance(p, str) or isinstance(t, str): return p == t
    return len(p) == len(t) and all(match(x, y, b) for x, y in zip(p, t))
def subs(t):
    yield t
    if not isinstance(t, str):
        for c in t[1:]: yield from subs(c)
def size(t): return 1 if isinstance(t, str) else sum(size(c) for c in t[1:]) + 1
laws = []
for line in io.open(sys.argv[1], encoding="utf-8"):
    f = line.rstrip("\n").split("\t")
    if f[0] == "OFFER" and f[1] == sys.argv[2] and f[4].startswith("Ok"):
        laws.append((parse(f[2])[2], parse(f[3])[2]))
n = len(laws); red_any = red_root = red_leafonly = 0; used = {}
for i, (l, _) in enumerate(laws):
    hit = root = leaf = False
    for j, (p, _) in enumerate(laws):
        if i == j or isinstance(p, str): continue
        for k, s in enumerate(subs(l)):
            if isinstance(s, str): continue
            b = {}
            if match(p, s, b):
                compound = any(not isinstance(v, str) for v in b.values())
                if k == 0 and not compound and all(isvar(v) for v in b.values()) and len(set(b.values())) == len(b):
                    continue  # a renaming of the same law
                hit = True; root |= (k == 0); leaf |= (not compound)
                used[j] = used.get(j, 0) + 1
                break
    red_any += hit; red_root += root; red_leafonly += leaf
print("accepted laws", n)
print("left side reducible by another law (compound binding allowed)", red_any)
print("  of which at the root", red_root, "; by leaf binding alone somewhere", red_leafonly)
print("irreducible (a basis under compound binding)", n - red_any)
top = sorted(used.items(), key=lambda kv: -kv[1])[:10]
print("laws that reduce others:", len(used), "; top 10 cover counts", [c for _, c in top])
for j, c in top[:6]: print(c, laws[j][0], "=>", laws[j][1])
sz = sorted(size(l) for l, _ in laws); print("lhs size min/median/max", sz[0], sz[n//2], sz[-1])
