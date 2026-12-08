"""h3 (2026-12-08): the laws a respelled eight-operator table leaves unclosed that the base table closes, under the loops'
rules and under the table alone, from the outputs of xnor_demand.sh (docs/runs/2026-12-07/scripts) in the runs
h3-table-<mode> under %LOCALAPPDATA%/claude-runs/tatic. Usage: python -P respell_diff.py < /dev/null"""
import collections
import glob
import os
import re

root = os.path.join(os.environ['LOCALAPPDATA'], 'claude-runs', 'tatic')


def run(m):
    return glob.glob(os.path.join(root, f'2026-12-0?-h3-table-{m}'))[0]


def un(path):
    out = set()
    for x in open(path, encoding='utf-8').read().splitlines():
        if x.startswith('MACHINE '):
            out.add(x.split(' ', 2)[2])
        elif x.startswith('NONE '):
            out.add(x.split(' ', 1)[1])
    return out


B = run('base')
for m in ('rev', 'swap', 'flip', 'bit'):
    R = run(m)
    lost = gained = lost_tbl_too = lost_base_tbl_open = 0
    ops, distinct = collections.Counter(), collections.Counter()
    tl = tg = 0
    for b in (11, 13, 15, 17):
        tb, tr = un(f'{B}/table_{b}.txt'), un(f'{R}/table_{b}.txt')
        tl += len(tr - tb)
        tg += len(tb - tr)
        for s in (1, 2, 3):
            for l in (1, 2, 3):
                e, r = un(f'{B}/s{s}_l{l}_{b}.txt'), un(f'{R}/s{s}_l{l}_{b}.txt')
                lo = r - e
                lost += len(lo)
                gained += len(e - r)
                lost_tbl_too += len(lo & (tr - tb))
                lost_base_tbl_open += len(lo & tb)
                for x in lo:
                    distinct[(b, x)] += 1
                    for o in set(re.findall(r'([a-z0-9_]+)\(', x)):
                        ops[o] += 1
    print(m, 'loops: lost', lost, 'gained', gained, '| table alone: lost', tl, 'gained', tg)
    print('  of the lost scorings:', lost_tbl_too, 'are laws the table alone also loses;', lost_base_tbl_open, 'are laws the base table alone leaves open (rules closed them)')
    print('  distinct', len(distinct), 'lost in all 9 loops', sum(1 for v in distinct.values() if v == 9))
    print('  shares', ' '.join(f'{o} {ops[o] / lost:.2f}' for o in sorted(ops)))
