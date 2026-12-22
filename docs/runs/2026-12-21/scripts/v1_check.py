"""check.py <matrix_*.tsv>...: for each MX row of the t5m matrices, print the expected closed-form answer (term 4: 2d^2+2d-1; term 5: sum below) next to the measured Ok(..) or trap, and a verdict.
Term 4 expected F4(d)=2d^2+2d-1 (d>=1). Term 5 (16 B/iter carried closure capturing i and x, x=d): acc = sum_{i=1..d}(x+i) + 1 + sum_{i=1..d-1}(x+i+2).
Verdict: RIGHT (Ok equals expected), TRAP (no answer), WRONG (Ok differs).
Cap cap_pages=65535: the largest d that fits is stated by the allocator model, bytes needed = 8(d+1) (term 4), 8 + 16 d (term 5)."""
import re, sys

def f4(d): return 2*d*d + 2*d - 1
def f5(d): return sum_(d)
def sum_(d):
    s = d*d + d*(d+1)//2 + 1
    s += (d-1)*d + (d-1)*d//2 + 2*(d-1) if d >= 1 else 0
    return s if d >= 1 else 0

CAP = 65535 * 65536
for path in sys.argv[1:]:
    for line in open(path):
        if not line.startswith("MX"): continue
        p = line.rstrip("\n").split("\t")
        label, which, term, d = p[1], p[2], int(p[3]), int(p[4])
        rest = "\t".join(p[5:])
        m = re.search(r"Ok\((-?\d+)\)", rest)
        exp = f4(d) if term == 4 else f5(d)
        need = 8*(d+1) if term == 4 else 8 + 16*d
        if m:
            got = int(m.group(1)); v = "RIGHT" if got == exp else "WRONG"
        else:
            got = None; v = "TRAP" if ("Trap" in rest or "trap" in rest) else "?"
        print(f"{label}\t{which}\tterm{term}\td={d}\tneeds_bytes={need}\tcap_ok={need <= CAP}\tanswer={got}\texpected={exp}\t{v}")
