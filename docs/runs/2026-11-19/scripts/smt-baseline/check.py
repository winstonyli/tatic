"""Converter check: Bitwuzla's values of both sides at W=4 against the repo's own evaluator (`Term::interp`, dumped
to repo/repo_eval.tsv by a throwaway test), on the first 10 screened laws x 64 inputs. Writes check.txt."""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -P drops the script dir
import smt

HERE = os.path.dirname(os.path.abspath(__file__))
BW = os.path.join(HERE, "bitwuzla", "Bitwuzla-Win64-x86_64-static", "bin", "bitwuzla.exe")
laws = smt.read_laws(os.path.join(HERE, "..", "..", "crates", "church-bv", "data", "held_15.txt"))
rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(HERE, "repo", "repo_eval.tsv"), encoding="utf-8")]
screen = {int(r[1]): r[2] == "true" for r in rows if r[0] == "law"}
vals = {}
for r in rows:
    if r[0] == "val":
        vals.setdefault(int(r[1]), []).append(tuple(int(x) for x in r[2:7]))
picked = [i for i in sorted(vals) if screen[i]][:10]
out, bad = [], 0
for i in picked:
    lhs, rhs = laws[i]
    inputs = [v[:3] for v in vals[i]]
    path = os.path.join(HERE, "check", f"law{i}.smt2")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w", encoding="utf-8", newline="\n").write(smt.eval_script(lhs, rhs, 4, inputs))
    res = subprocess.run([BW, path], capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=60)
    got = [(int(a, 2), int(b, 2)) for a, b in re.findall(r"\(lv #b([01]+)\)\s*\(rv #b([01]+)\)", res.stdout)]
    want = [v[3:] for v in vals[i]]
    diff = [(inp, g, w) for inp, g, w in zip(inputs, got, want) if g != w]
    if len(got) != len(want) or diff:
        bad += 1
    out.append(f"law {i}: {len(got)}/{len(want)} inputs read, {len(diff)} disagreements{(' first ' + str(diff[0])) if diff else ''}")
out.append(f"laws checked {len(picked)}, laws with a disagreement {bad}")
open(os.path.join(HERE, "check.txt"), "w", encoding="utf-8").write("\n".join(out) + "\n")
print("\n".join(out))
sys.exit(1 if bad else 0)
