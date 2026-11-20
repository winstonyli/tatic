"""Full run: every screened band-15 law at each width, one Bitwuzla process per (law, width), 10 s limit.
Usage: run.py <out.tsv> <jobs> [first_n_laws] [widths,comma,separated]. Rows: law, W, verdict, ms, counterexample."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -P drops the script dir
import smt

HERE = os.path.dirname(os.path.abspath(__file__))
BW = os.path.join(HERE, "bitwuzla", "Bitwuzla-Win64-x86_64-static", "bin", "bitwuzla.exe")
LIMIT_MS = 10000
out_path, jobs = sys.argv[1], int(sys.argv[2])
first_n = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3] else None
widths = [int(w) for w in sys.argv[4].split(",")] if len(sys.argv) > 4 else [4, 8, 16, 32, 64]
laws = smt.read_laws(os.path.join(HERE, "..", "..", "crates", "church-bv", "data", "held_15.txt"))
assert len(laws) == 1000, len(laws)
screen = {int(r[1]): r[2] == "true" for r in (l.split("\t") for l in open(os.path.join(HERE, "repo", "repo_eval.tsv"), encoding="utf-8")) if r[0] == "law"}
todo = [(i, w) for i in range(len(laws)) if screen[i] for w in widths][: None if first_n is None else first_n * len(widths)]
if os.environ.get("SMT_ONLY"):  # a TSV with columns law, W (header skipped): rerun just those pairs
    todo = [(int(r[0]), int(r[1])) for r in (l.split("\t") for l in open(os.environ["SMT_ONLY"], encoding="utf-8").read().splitlines()[1:])]
sdir = os.path.join(HERE, "smt2")
os.makedirs(sdir, exist_ok=True)


def one(job):
    i, w = job
    path = os.path.join(sdir, f"law{i:03d}_w{w}.smt2")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(smt.law_script(*laws[i], w))
    t0 = time.perf_counter()
    try:
        res = subprocess.run([BW, f"--time-limit={LIMIT_MS}", path], capture_output=True, text=True,
                             stdin=subprocess.DEVNULL, timeout=LIMIT_MS / 1000 + 20,
                             creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        ms = (time.perf_counter() - t0) * 1000
        first = res.stdout.split("\n", 1)[0].strip()
    except subprocess.TimeoutExpired:
        ms, first, res = (time.perf_counter() - t0) * 1000, "killed", None
    verdict = {"unsat": "unsat", "sat": "sat", "unknown": "timeout"}.get(first, "error:" + first + (res.stderr.strip()[:200] if res else ""))
    cex = ""
    if verdict == "sat":
        vals = dict(re.findall(r"\((x|y|z) #b([01]+)\)", res.stdout))
        cex = " ".join(f"{v}={int(vals[v], 2)}" for v in smt.VARS if v in vals)
    return i, w, verdict, ms, cex


t_all = time.perf_counter()
with ThreadPoolExecutor(jobs) as ex, open(out_path, "w", encoding="utf-8") as out:
    out.write("law\tW\tverdict\tms\tcex\n")
    for n, (i, w, v, ms, cex) in enumerate(ex.map(one, todo), 1):
        out.write(f"{i}\t{w}\t{v}\t{ms:.1f}\t{cex}\n")
        out.flush()
        if n % 500 == 0:
            print(f"{n}/{len(todo)} done, {time.perf_counter() - t_all:.0f} s", flush=True)
print(f"total {len(todo)} runs, wall {time.perf_counter() - t_all:.1f} s, jobs {jobs}", flush=True)
