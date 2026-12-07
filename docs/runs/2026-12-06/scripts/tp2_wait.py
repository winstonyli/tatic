# tp2_wait.py (2026-12-06, y1): from xperf dumper CSwitch lines of church-bv.exe, the time its threads are running, ready (preempted
# or waiting for a core) and blocked, the blocked time by wait reason and by length. Usage: python -P tp2_wait.py <cs.txt> < /dev/null
import collections, sys

out = {}  # tid -> (ts of switch-out, state, reason)
inn = {}  # tid -> ts of switch-in
run = ready = 0
blocked = collections.Counter(); nblocked = collections.Counter()
hist = collections.defaultdict(collections.Counter)  # reason -> bucket -> microseconds
BUCKETS = [(100, "<0.1ms"), (1000, "0.1-1ms"), (10000, "1-10ms"), (100000, "10-100ms"), (10**12, ">=100ms")]
for line in open(sys.argv[1], encoding="latin-1"):
    f = [x.strip() for x in line.split(",")]
    if f[0] != "CSwitch" or len(f) < 14:
        continue
    ts, new, ntid, ready_us, old, otid, ostate, reason = int(f[1]), f[2], f[3], int(f[7]), f[8], f[9], f[12], f[13]
    if old.startswith("church-bv.exe"):
        if otid in inn:
            run += ts - inn.pop(otid)
        out[otid] = (ts, ostate, reason)
        if ostate == "Terminated":  # the id may be reused by a later thread
            del out[otid]
    if new.startswith("church-bv.exe"):
        inn[ntid] = ts
        if ntid in out:
            t0, st, rs = out.pop(ntid)
            gap = ts - t0
            r = min(ready_us, gap)
            ready += r
            if st == "Waiting":
                b = gap - r
                blocked[rs] += b; nblocked[rs] += 1
                hist[rs][next(n for lim, n in BUCKETS if b < lim)] += b
            else:
                ready += gap - r
tot = run + ready + sum(blocked.values())
s = lambda us: f"{us / 1e6:8.2f} s {100 * us / tot:5.1f}%"
print(f"thread time {tot / 1e6:.1f} s: running {s(run)}, ready {s(ready)}, blocked {s(sum(blocked.values()))}")
for rs, us in blocked.most_common():
    print(f"  {rs:22} {s(us)}  {nblocked[rs]:8} waits  " + "  ".join(f"{n} {hist[rs][n] / 1e6:.2f}s" for _, n in BUCKETS))
