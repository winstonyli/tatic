"""t5 held check: expected result of q5_terms2 term 4 (g = (lam (a) (add x a)) held across iterations, x = d, plus an 8 B/iter block)
against the measured wasm answer at d = 600000000, and the stale-read model: the first alloc after the 2^32 wrap lands on address 0 (g's
record, word 0 = x) in iteration k0 = 536870912 (1-based; g's own record is the first 8 bytes), storing that iteration's i = d-k0+1; later g calls read it.
Usage: python -P t5_held_check.py"""
d = 600_000_000; x = d
exp = d*d + d*(d+1)//2 + d
meas = 506107829914840832
k0 = 2**32 // 8 - 1 + 1  # allocs: g (8 B), then 8 B per iteration: the alloc number 2^29 (1-based) is the first at address 0 -> iteration 2^29 (g is alloc 1)
k0 = 2**29              # iteration index of the first post-wrap alloc: alloc #(2^29+1) = iteration 2^29
s = d - k0 + 1
for name, n in (("g read after the block's alloc", d - k0 + 1), ("g read before it", d - k0)):
    print(name, "n stale =", n, "model result", exp + n * (s - x))
print("expected (no overwrite)", exp, "measured", meas, "measured - expected", meas - exp)
