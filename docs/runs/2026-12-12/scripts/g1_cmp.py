"""g1_cmp.py BASE_LOG AFTER_LOG [BASE_HAND_LOG] S1_LOG: step (3) of task g1, the census gate replay before and after.

Reads the `g1` rows of probe `g1_probe` (gate/tests/gate_reach.rs; one row per term: form, curried, verdict, work, build,
check, tables, positions, wide flat sites, installed, disagreements/samples, answers hash, extra) from the run logs
BASE_LOG (today's tree) and AFTER_LOG (the g1 tree); BASE_HAND_LOG, if given, supplies the base rows for `g1:` ids
(the hand modules) in place of BASE_LOG's. S1_LOG is run 2026-12-12-s1-grouping-spike's out.log, whose `spike` rows say
which reading the occurrence rule gave each census term: 0 flat (367), 1 nested by the first walk (1303), 2 nested by the
second walk (136): the groups of the work totals. Prints: verdict flips, answers (installed flag, disagreements with
eval, answers hash) per term before and after, terms that went through the curry before and after, and the sums of
gate work (total, build, check; accepted before and after) per group, with the ratio after/before."""
import collections, io, sys

def rows(path, only=None, skip=None):
    out = {}
    for line in io.open(path, encoding='utf-8', errors='replace'):
        if line.startswith('test ') and 'g1\t' in line:  # the first row shares cargo's "test NAME ... " line
            line = line[line.index('g1\t'):]
        if not line.startswith('g1\t'):
            continue
        c = line.rstrip('\n').split('\t')
        if len(c) < 4 or (only and not c[1].startswith(only)) or (skip and c[1].startswith(skip)):
            continue
        out[c[1]] = c
    return out

args = sys.argv[1:]
if len(args) == 3:
    base_log, after_log, s1_log = args
    base = rows(base_log)
else:
    base_log, after_log, hand_log, s1_log = args
    base = rows(base_log, skip='g1:')
    base.update(rows(hand_log, only='g1:'))
after = rows(after_log)
group = {}
for line in io.open(s1_log, encoding='utf-8', errors='replace'):
    if line.startswith('spike\t'):
        c = line.rstrip('\n').split('\t')
        if c[3] != 'none':
            group[c[1]] = {'0': 'flat367', '1': 'nested1303', '2': 'second136'}[c[4].strip('[').split(',')[0]]
G = lambda i: group.get(i, 'hand/other')

print(f'rows: base {len(base)}, after {len(after)}, common {len(set(base) & set(after))}')
ids = [i for i in after if i in base]
V = lambda r: r[4] if len(r) > 4 else r[2]
flips = [(i, V(base[i]), V(after[i])) for i in ids if V(base[i]) != V(after[i])]
print('verdict flips (base -> after):', len(flips))
for f in flips[:40]:
    print('  ', f)
print('verdicts before', dict(collections.Counter(V(base[i]) for i in ids)), 'after', dict(collections.Counter(V(after[i]) for i in ids)))

# answers: installed flag, disagreements, hash
inst_b = {i for i in ids if len(base[i]) > 11 and base[i][11] == 'true'}
inst_a = {i for i in ids if len(after[i]) > 11 and after[i][11] == 'true'}
print('installed before', len(inst_b), 'after', len(inst_a), '; installed before and not after', sorted(inst_b - inst_a)[:20], '; after and not before', sorted(inst_a - inst_b)[:20])
bad_b = [i for i in ids if len(base[i]) > 12 and not base[i][12].startswith('0/')]
bad_a = [i for i in ids if len(after[i]) > 12 and not after[i][12].startswith('0/')]
print('terms with answers differing from eval before:', [(i, base[i][12]) for i in bad_b], 'after:', [(i, after[i][12]) for i in bad_a])
same_hash = [i for i in ids if len(base[i]) > 13 and len(after[i]) > 13 and base[i][13] == after[i][13]]
diff_hash = [i for i in ids if len(base[i]) > 13 and len(after[i]) > 13 and base[i][13] != after[i][13]]
print('answer hash (jit-or-eval results over the sample battery) equal before and after:', len(same_hash), 'different:', len(diff_hash), diff_hash[:20])

# the curry
cb = {i for i in ids if base[i][3] == '1'}
ca = {i for i in ids if after[i][3] == '1'}
print('through the curry (compile_curried) before:', len(cb), 'after:', len(ca), '; before and not after:', len(cb - ca), '; after and not before:', len(ca - cb), sorted(ca - cb))
print('  after, still through it:', sorted(ca))
fc = collections.Counter((base[i][2], after[i][2]) for i in ids)
print('forms (before, after):', dict(fc))
# of those no longer curried: how many compile with grouped values or flat calls
def extra(r, k):
    for p in (r[14] if len(r) > 14 else '').split():
        if p.startswith(k + '='):
            return int(p.split('=')[1])
    return 0
freed = sorted(cb - ca)
print('no longer curried:', len(freed), '; of them with a grouped closure value (gv>0):', sum(extra(after[i], 'gv') > 0 for i in freed),
      '; with a flat call of 2+ arguments (wide sites):', sum(len(after[i]) > 10 and after[i][10] not in ('0',) for i in freed),
      '; with a call of 2+ arguments read one hop per argument is not countable here')
print('  by group:', dict(collections.Counter(G(i) for i in freed)))

# gate work
def tot(sel, k):
    return sum(int(base[i][k]) for i in sel), sum(int(after[i][k]) for i in sel)
acc = [i for i in ids if V(base[i]) == 'Accepted' and V(after[i]) == 'Accepted']
print(f'accepted before and after: {len(acc)}')
names = ['flat367', 'nested1303', 'second136', 'hand/other']
for gname in names + ['all census (1806)', 'all rows']:
    sel = [i for i in acc if (G(i) == gname if gname in names else (gname == 'all rows' or G(i) != 'hand/other'))]
    if not sel:
        continue
    out = []
    for lab, k in (('total', 5), ('build', 6), ('check', 7)):
        b, a = tot(sel, k)
        out.append(f'{lab} {b} -> {a} ({a / b:.3f})')
    print(f'  {gname:18s} n={len(sel):5d}  ' + '; '.join(out))
# unchanged form (neither curried): the same installed term, only the reading changed
same_form = [i for i in acc if base[i][2] == after[i][2] and base[i][3] == '0' and after[i][3] == '0']
for gname in names:
    sel = [i for i in same_form if G(i) == gname]
    if sel:
        out = []
        for lab, k in (('total', 5), ('build', 6), ('check', 7)):
            b, a = tot(sel, k)
            out.append(f'{lab} {b} -> {a} ({a / b:.3f})')
        print(f'  same form, no curry, {gname:12s} n={len(sel):5d}  ' + '; '.join(out))
cur = [i for i in acc if base[i][3] == '1' and after[i][3] == '0']
if cur:
    out = []
    for lab, k in (('total', 5), ('build', 6), ('check', 7)):
        b, a = tot(cur, k)
        out.append(f'{lab} {b} -> {a} ({a / b:.3f})')
    print(f'  curried before, not now n={len(cur)}  ' + '; '.join(out))
tb = sum(int(base[i][8]) for i in ids if len(base[i]) > 8 and base[i][8].isdigit())
ta = sum(int(after[i][8]) for i in ids if len(after[i]) > 8 and after[i][8].isdigit())
pb = sum(int(base[i][9]) for i in ids if len(base[i]) > 9 and base[i][9].isdigit())
pa = sum(int(after[i][9]) for i in ids if len(after[i]) > 9 and after[i][9].isdigit())
print(f'tables {tb} -> {ta}; positions {pb} -> {pa}')
worse = sorted(acc, key=lambda i: -(int(after[i][5]) - int(base[i][5])))[:5]
better = sorted(acc, key=lambda i: int(after[i][5]) - int(base[i][5]))[:5]
print('largest increases (id base after):', [(i, base[i][5], after[i][5]) for i in worse])
print('largest decreases:', [(i, base[i][5], after[i][5]) for i in better])
