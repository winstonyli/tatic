"""t5 predict: from the hypothesis (a store traps iff an $alloc record straddles 2^32; every slot of a record is stored), find for an
iteration's alloc sequence the first straddling alloc: its lap, iteration (1-based), index in the sequence, and the hp after it.
Usage: python -P t5_predict.py <sizes comma list per iteration, e.g. 8,24,24>   (also prints a table for the depth-k family)"""
import sys

W = 1 << 32

def straddle_exact(seq):
    """Direct simulation by laps with arbitrary-precision positions: returns (lap, iteration 1-based, alloc index, size, bytes before boundary, hp after)."""
    per = sum(seq)
    n = len(seq)
    # logical stream position of each alloc start: s(i) = (i // n) * per + prefix[i % n]; find the first alloc whose [start,end) contains a multiple of W strictly inside
    prefix = [0]
    for s in seq: prefix.append(prefix[-1] + s)
    # laps: multiples m*W; alloc containing m*W: iteration q = (m*W)//per, offset r = (m*W) % per
    for m in range(1, 100000):
        q, r = divmod(m * W, per)
        if r in prefix:  # boundary hit exactly
            continue
        k = max(i for i in range(n) if prefix[i] < r)
        # but the logical stream is the stream of allocs; wraps with need==0 do not shift it (hp restarts at 0 exactly at the boundary)
        return m, q + 1, k, seq[k], r - prefix[k], seq[k] - (r - prefix[k])
    return None

if __name__ == "__main__":
    seq = [int(x) for x in sys.argv[1].split(",")]
    print("seq", seq, "per", sum(seq), "->", "lap m, iteration(1-based), alloc idx, size, bytes before boundary in the alloc, hp after:", straddle_exact(seq))
    print("depth family 8 + k*24 (term shape (rec f (n) ...) k, one selfref call per iteration):")
    for k in range(0, 12):
        s = [8] + [24] * k
        print(k, sum(s), straddle_exact(s))
