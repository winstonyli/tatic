"""Tables for the report from results.tsv (8 jobs), rerun.tsv (the timeouts again, 1 job) and repo/repo_eval.tsv."""
import os, statistics, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -P drops the script dir
import smt

HERE = os.path.dirname(os.path.abspath(__file__))
laws = smt.read_laws(os.path.join(HERE, "..", "..", "crates", "church-bv", "data", "held_15.txt"))
def rows(name):
    p = os.path.join(HERE, name)
    if not os.path.exists(p):
        return []
    return [l.split("\t") for l in open(p, encoding="utf-8").read().splitlines()[1:]]
res = [(int(r[0]), int(r[1]), r[2], float(r[3]), r[4] if len(r) > 4 else "") for r in rows("results.tsv")]
rerun = {(int(r[0]), int(r[1])): (r[2], float(r[3]), r[4] if len(r) > 4 else "") for r in rows("rerun.tsv")}
repo = [l.split("\t") for l in open(os.path.join(HERE, "repo", "repo_eval.tsv"), encoding="utf-8").read().splitlines() if l.startswith("law\t")]
P = print
P("screen fails (repo Term::refute, k = 3):")
for r in repo:
    if r[2] != "true":
        P(f"  law {r[1]} (line {int(r[1]) + 2}): refuted at {r[3]}; all 4096 width-4 inputs agree: {r[4]}\n    {r[6]}")
P(f"repo exhaustive width-4 check: {sum(r[4] == 'true' for r in repo)} / {len(repo)} laws hold on all 4096 inputs")
P(f"\nruns: {len(res)}; laws: {len({r[0] for r in res})}")
P("W   unsat  sat  timeout  other  median_ms  max_ms")
for w in sorted({r[1] for r in res}):
    rs = [r for r in res if r[1] == w]
    c = lambda v: sum(r[2] == v for r in rs)
    other = len(rs) - c("unsat") - c("sat") - c("timeout")
    ms = [r[3] for r in rs]
    P(f"{w:<3} {c('unsat'):>5} {c('sat'):>4} {c('timeout'):>8} {other:>6} {statistics.median(ms):>10.1f} {max(ms):>7.1f}")
others = [r for r in res if r[2] not in ("unsat", "sat", "timeout")]
for r in others:
    P(f"  other: law {r[0]} W {r[1]}: {r[2]}")
w4 = {r[0]: r[2] for r in res if r[1] == 4}
P(f"\nwidth-4 agreement with the repo's exhaustive check: {sum(v == 'unsat' for v in w4.values())} unsat of {len(w4)}")
sats = sorted((r for r in res if r[2] == "sat" and r[1] >= 8), key=lambda r: (r[0], r[1]))
P(f"\nsat at W >= 8: {len(sats)} runs, {len({r[0] for r in sats})} laws")
seen = set()
for r in sats:
    if r[0] in seen:
        continue
    seen.add(r[0])
    ws = sorted(s[1] for s in sats if s[0] == r[0])
    P(f"  law {r[0]} sat at W {ws}; first counterexample W={r[1]}: {r[4]}\n    {' = '.join(laws[r[0]])}")
touts = sorted((r for r in res if r[2] == "timeout"), key=lambda r: (r[0], r[1]))
P(f"\ntimeouts (8 jobs): {len(touts)} runs, {len({r[0] for r in touts})} laws")
by = {}
for r in touts:
    by.setdefault(r[0], []).append(r[1])
for i, ws in sorted(by.items()):
    again = ", ".join(f"W{w}: {rerun[(i, w)][0]} {rerun[(i, w)][1]:.0f} ms" for w in ws if (i, w) in rerun)
    P(f"  law {i}: W {ws}; rerun alone: {again or 'not rerun'}")
if rerun:
    P(f"rerun alone: {len(rerun)} runs; still timeout {sum(v[0] == 'timeout' for v in rerun.values())}; "
      f"unsat {sum(v[0] == 'unsat' for v in rerun.values())}; sat {sum(v[0] == 'sat' for v in rerun.values())}")
