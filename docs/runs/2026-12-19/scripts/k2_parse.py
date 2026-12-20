"""Parse the k2 spike harness's per-term lines (a record: read by k2_an_mut.py from the scratch folder as parse.py)."""
import glob, re, sys
def load(pattern):
    """k -> dict(kind, line, src, declines[])"""
    out = {}
    for f in sorted(glob.glob(pattern)):
        cur = None; decl = []
        for raw in open(f, encoding="utf-8", errors="replace"):
            raw = raw.rstrip("\n")
            m = re.match(r"STAGE start (\d+) ", raw)
            if m:
                cur = int(m.group(1)); decl = []; continue
            if raw.startswith("DECLINE"):
                decl.append(raw); continue
            if raw.startswith("SPIKE ") and "\t" in raw:
                p = raw.split("\t")
                k = int(p[0].split()[1])
                out[k] = dict(kind=p[1], line=p[2], src=p[3] if len(p) > 3 else "", decl=decl)
                decl = []
    return out
def cat(line):
    for c in ["Accepted", "NotCovered", "Rejected", "declined-by-compiler", "BUILDER-BUG", "parse-error"]:
        if line.startswith(c): return c
    return "other"
def caps(line):
    m = re.search(r"caps=(-?\d+)", line); return int(m.group(1)) if m else None
def sub(line):
    if line.startswith("Accepted BOTH-DIVERGE"): return "diverge"
    if line.startswith("Accepted eval-equal"): return "equal"
    if line.startswith("Accepted EVAL-DISAGREES"): return "DISAGREE"
    if line.startswith("Accepted NOGRID"): return "nogrid"
    return ""
