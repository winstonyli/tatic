# r1_compare.py DIR_A DIR_B: compares two census replays row by row (replay.tsv of each run folder, same row order):
# verdict counts, verdict changes, gate work and wasm bytes over the rows Accepted in both, and rows over 2^21 work.
import io, sys
from collections import Counter
def rows(d):
    return [l.rstrip('\n').split('\t') for l in io.open(d + '/replay.tsv', encoding='utf-8') if l.strip()]
a, b = rows(sys.argv[1]), rows(sys.argv[2])
assert len(a) == len(b), (len(a), len(b))
print('rows', len(a))
print('verdicts A', dict(Counter(r[1] for r in a)))
print('verdicts B', dict(Counter(r[1] for r in b)))
print('changes', dict(Counter((x[1], y[1]) for x, y in zip(a, b) if x[1] != y[1])))
both = [(int(x[3]), int(y[3]), int(x[4]), int(y[4])) for x, y in zip(a, b) if x[1] == y[1] == 'Accepted']
wa, wb = sum(r[0] for r in both), sum(r[1] for r in both)
print('accepted in both', len(both), 'work A', wa, 'work B', wb, 'B/A %.4f' % (wb / wa))
print('wasm bytes A', sum(r[2] for r in both), 'B', sum(r[3] for r in both), 'B/A %.4f' % (sum(r[3] for r in both) / sum(r[2] for r in both)))
ratios = sorted(r[1] / r[0] for r in both)
print('per-row work ratio: min %.3f median %.3f max %.3f; rows with less work %d, equal %d, more %d' % (
    ratios[0], ratios[len(ratios) // 2], ratios[-1], sum(r[1] < r[0] for r in both), sum(r[1] == r[0] for r in both), sum(r[1] > r[0] for r in both)))
cap = 1 << 21
print('Accepted over 2^21 work: A', sum(1 for x in a if x[1] == 'Accepted' and int(x[3]) > cap), 'B', sum(1 for y in b if y[1] == 'Accepted' and int(y[3]) > cap))
print('NotCovered reasons B', dict(Counter(y[2][:60] for y in b if y[1] == 'NotCovered').most_common(4)))
