"""t5m predict: term 4 of terms.txt (g held at heap start, a fresh 8 B closure h per iteration, carried to the next iteration).
Closed form F(x) = 2x^2 + 2x - 1 (x>=1). Stale-read model: the 2^29-th 8 B alloc after g (iteration 2^29) lands at address 0
(hp wraps to exactly 0) and overwrites g's captured x with s = i at that iteration = d-2^29+1. Every later `g i` returns s+i, not x+i.
Usage: python -P t5m_predict.py <d>   prints F(d) and the stale-model values for both evaluation orders."""
import sys
d = int(sys.argv[1]); W = 1 << 29
F = lambda x: 2*x*x + 2*x - 1
if d < W:
    print("d", d, "F", F(d), "no wrap")
else:
    s = d - W + 1
    for name, n in (("stale from iteration 2^29+1", d - W), ("stale from iteration 2^29", d - W + 1)):
        print(name, "n", n, "value", F(d) - n * (d - s))
    print("d", d, "F", F(d))
