# dist_accept.py DIR_A DIR_B [MAX_RATIO]: the distribute step's acceptance over two census replays (replay.tsv of each
# run folder, same row order): rows Accepted in A and not in B (lost), rows Accepted in both with more work in B
# (costlier), and total gate work B/A over the rows Accepted in both whose work changed. Exits 1 on a lost or costlier
# row, or a ratio over MAX_RATIO.
import io, sys
def rows(d):
    return [l.rstrip('\n').split('\t') for l in io.open(d + '/replay.tsv', encoding='utf-8') if l.strip()]
a, b = rows(sys.argv[1]), rows(sys.argv[2])
assert len(a) == len(b) and all(x[0] == y[0] for x, y in zip(a, b)), 'the replays are not of the same rows'
lost = [x[0] for x, y in zip(a, b) if x[1] == 'Accepted' and y[1] != 'Accepted']
both = [(int(x[3]), int(y[3]), x[0]) for x, y in zip(a, b) if x[1] == y[1] == 'Accepted']
costlier = [h for wa, wb, h in both if wb > wa]
changed = [(wa, wb) for wa, wb, _ in both if wb != wa]
ratio = sum(wb for _, wb in changed) / max(1, sum(wa for wa, _ in changed))
print('rows', len(a), 'lost', len(lost), 'costlier', len(costlier), 'changed', len(changed), 'work ratio over changed %.4f' % ratio)
for h in lost + costlier:
    print('miss', h)
over = len(sys.argv) > 3 and ratio > float(sys.argv[3])
sys.exit(1 if lost or costlier or over else 0)
