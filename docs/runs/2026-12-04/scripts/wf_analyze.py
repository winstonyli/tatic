"""wf_analyze.py BASE_RUN ARM_RUN [--label TEXT]: P1 spike (freach5, 2026-12-04). Compares two replays of one input (BASE: an unshared-arm run
of the earlier spike; ARM: the same input with TATIC_WD_CI, optionally with TATIC_QUOTIENT) from <run>/replay.tsv (hash, verdict, reason,
work, ms) and <run>/pos.tsv (S rows: positions of the module, entry included). Prints: verdict counts, every hash whose verdict differs (with
reasons), work over the terms Accepted in both (total, ratio, per-term quantiles), how many terms are Accepted under 2^21, 2^22, 2^23 and
2^24 in each arm, and the quadratic fit work = a + b*p + c*p^2 on the positions p of each arm (all terms, and those with p under 160).
Pure python; reads no stdin. The RUN names are folders under %LOCALAPPDATA%/claude-runs/tatic."""
import os, sys, collections

R = os.path.join(os.environ["LOCALAPPDATA"], "claude-runs", "tatic")


def rd(run):
    d = {}
    for l in open(os.path.join(R, run, "replay.tsv"), encoding="utf-8"):
        f = l.rstrip("\n").split("\t")
        d[f[0]] = (f[1], f[2], int(f[3]), int(f[4]))
    return d


def positions(run):
    d = collections.Counter()
    with open(os.path.join(R, run, "pos.tsv"), encoding="utf-8") as fh:
        for l in fh:
            if l.startswith("S\t"):
                d[l.split("\t", 3)[1]] += 1
    return d


def ols(X, y):
    k = len(X[0])
    A = [[sum(r[i] * r[j] for r in X) for j in range(k)] + [sum(r[i] * v for r, v in zip(X, y))] for i in range(k)]
    for i in range(k):
        p = max(range(i, k), key=lambda r: abs(A[r][i]))
        A[i], A[p] = A[p], A[i]
        for r in range(k):
            if r != i:
                f = A[r][i] / A[i][i]
                A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return [A[i][k] / A[i][i] for i in range(k)]


def quad(pw):
    """pw: [(p, work)] -> (a, b, c, R2) of work = a + b p + c p^2."""
    if len(pw) < 4:
        return None
    X = [[1.0, p, p * p] for p, _ in pw]
    y = [w for _, w in pw]
    b = ols(X, y)
    m = sum(y) / len(y)
    sst = sum((v - m) ** 2 for v in y) or 1
    sse = sum((v - sum(c * x for c, x in zip(b, r))) ** 2 for r, v in zip(X, y))
    return b + [1 - sse / sst]


def pct(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def main():
    a = [x for x in sys.argv[1:] if not x.startswith("--")]
    base, arm = a[0], a[1]
    B, A = rd(base), rd(arm)
    PB, PA = positions(base), positions(arm)
    hs = [h for h in B if h in A]
    print(f"base {base} ({len(B)} terms), arm {arm} ({len(A)} terms), common {len(hs)}")
    print("verdicts base", dict(collections.Counter(B[h][0] for h in hs)), "arm", dict(collections.Counter(A[h][0] for h in hs)))
    diff = [h for h in hs if B[h][0] != A[h][0]]
    print(f"verdict changes: {len(diff)}; Accepted in base and not in arm: {sum(1 for h in diff if B[h][0] == 'Accepted')}; the reverse: {sum(1 for h in diff if A[h][0] == 'Accepted')}")
    for h in diff:
        print(f"   {h[:10]} base {B[h][0]} {B[h][1][:80]!r} -> arm {A[h][0]} {A[h][1][:120]!r} (work {B[h][2]} -> {A[h][2]})")
    ok = [h for h in hs if B[h][0] == "Accepted" and A[h][0] == "Accepted"]
    WB, WA = sum(B[h][2] for h in ok), sum(A[h][2] for h in ok)
    print(f"work over the {len(ok)} terms Accepted in both: base {WB/1e6:.2f} M, arm {WA/1e6:.2f} M, ratio {WA/WB:.4f}")
    rs = [A[h][2] / B[h][2] for h in ok if B[h][2]]
    if rs:
        print(f"  per term ratio: min {min(rs):.3f} p10 {pct(rs,.1):.3f} median {pct(rs,.5):.3f} p90 {pct(rs,.9):.3f} max {max(rs):.3f}; arm dearer on {sum(1 for r in rs if r > 1)} terms")
    for e in (21, 22, 23, 24, 25):
        b = 1 << e
        print(f"  Accepted with work <= 2^{e}: base {sum(1 for h in hs if B[h][0]=='Accepted' and B[h][2] <= b)}, arm {sum(1 for h in hs if A[h][0]=='Accepted' and A[h][2] <= b)} of {len(hs)}")
    if PB and PA:
        print(f"  positions (S rows) base {sum(PB[h] for h in hs)} arm {sum(PA[h] for h in hs)}; terms whose position count differs: {sum(1 for h in hs if PB[h] != PA[h])}")
        for lab, pool in (("all", ok), ("p<160", [h for h in ok if PB[h] < 160])):
            fb = quad([(PB[h], B[h][2]) for h in pool])
            fa = quad([(PA[h], A[h][2]) for h in pool])
            if fb and fa:
                print(f"  quadratic fit ({lab}, n={len(pool)}): base {fb[0]:.0f} + {fb[1]:.0f} p + {fb[2]:.1f} p^2 (R2 {fb[3]:.3f}); arm {fa[0]:.0f} + {fa[1]:.0f} p + {fa[2]:.1f} p^2 (R2 {fa[3]:.3f})")
        w = max(ok, key=lambda h: PB[h]) if ok else None
        if w:
            print(f"  largest term {w[:10]}: p {PB[w]}, work {B[w][2]} -> {A[w][2]}")
    print("  time (ms, shared machine, upper bounds): base %.0f s total, arm %.0f s total" % (sum(B[h][3] for h in hs) / 1e3, sum(A[h][3] for h in hs) / 1e3))


if __name__ == "__main__":
    main()
