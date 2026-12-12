# fold_compare.py BASE NEW: two pipeline census replays (run folders holding replay.tsv), row by row: verdict counts
# and moves, each term that costs more gate work in NEW (hash prefix and ratio), total and median gate-work and wasm
# ratios over the terms accepted in both (all, and those whose work changed), the forms installed and their moves,
# and, where NEW has a trace-length cell (the eighth), the longest certificate and how many reach MAX_STEPS (256).
import io, sys, collections, statistics
def load(d):
    rows = [l.rstrip('\n').split('\t') for l in io.open(d + '/replay.tsv', encoding='utf-8') if l.strip()]
    wide = max(len(r) for r in rows)
    # a row that did not compile is short: pad its form with '-' and its counts with 0
    return [r + ['-', '0', '0', '0'][len(r) - 5:wide - 5] for r in rows]
base, new = load(sys.argv[1]), load(sys.argv[2])
assert len(base) == len(new) and all(a[0] == b[0] for a, b in zip(base, new))
print('verdicts', dict(collections.Counter(r[1] for r in base)), '->', dict(collections.Counter(r[1] for r in new)))
print('verdict moves', dict(collections.Counter((a[1], b[1]) for a, b in zip(base, new) if a[1] != b[1])))
both = [(int(a[3]), int(b[3]), int(a[4]), int(b[4]), a[0]) for a, b in zip(base, new) if a[1] == b[1] == 'Accepted']
ch = [x for x in both if x[0] != x[1]]
print('accepted both', len(both), 'work changed', len(ch))
print('costlier', sorted((x[4][:10], round(x[1] / x[0], 3)) for x in ch if x[1] > x[0]))
for name, xs in (('all', both), ('changed', ch)) if ch else ():
    print(name, 'work ratio %.4f' % (sum(x[1] for x in xs) / sum(x[0] for x in xs)), 'median %.3f' % statistics.median(x[1] / x[0] for x in xs), 'least %.3f' % min(x[1] / x[0] for x in xs), 'wasm %.3f' % (sum(x[3] for x in xs) / sum(x[2] for x in xs)))
if len(new[0]) > 5:
    print('forms', dict(collections.Counter((r[1], r[5]) for r in new)))
    if len(base[0]) > 5:
        print('form moves', dict(collections.Counter((a[1], a[5], b[1], b[5]) for a, b in zip(base, new) if (a[1], a[5]) != (b[1], b[5]))))
if len(new[0]) > 7:
    steps = [int(r[7]) for r in new]
    print('longest certificate', max(steps), 'at MAX_STEPS:', sum(s >= 256 for s in steps), 'all steps', sum(steps))
