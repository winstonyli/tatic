"""s1_read.py OUT_LOG: tallies the grouping spike's rows (`spike_grouping`, patch s1-grouping-spike.patch).

A row is: spike, id, today's compile, then for the occurrence rule and for always-unary either `none` or the base
read (`sp`, `h`, with `+eta` when only its Rec expansion reads) and [which reading (0 flat, 1 nested by the first
walk, 2 by the second), classes, closure-call sites of 2+ arguments, closure values of 2+ binders, known non-Rec
callees of 2+ parameters, positions]. Prints the census rows (10-hex ids) and the other rows apart."""
import ast, collections, io, sys

def parse(cells):
    if cells[0] == 'none':
        return None, cells[1:]
    return (cells[0], ast.literal_eval(cells[1])), cells[2:]

groups = {'census': [], 'other': []}
for line in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    i = line.find('spike\t')
    if i < 0:
        continue
    c = line[i:].rstrip('\n').split('\t')
    ident, today = c[1], c[2]
    if today == 'parse-error':
        continue
    new, rest = parse(c[3:])
    q3, _ = parse(rest)
    groups['other' if ':' in ident else 'census'].append((ident, today, new, q3))

WHICH = {0: 'flat', 1: 'nested-first', 2: 'nested-second'}
for name, rows in groups.items():
    print(f'== {name}: {len(rows)} rows')
    cross = collections.Counter()
    for _, today, new, _ in rows:
        cross[(today, 'none' if new is None else WHICH[new[1][0]] + ('+eta' if '+eta' in new[0] else ''))] += 1
    for k in sorted(cross):
        print(f'  today {k[0]:24} rule {k[1]:20} {cross[k]}')
    ok = [r for r in rows if not r[1].startswith('declined')]
    print('  compiles today, not read by the rule:', [r[0] for r in ok if r[2] is None])
    print('  declined today, read by the rule:', collections.Counter(r[1] for r in rows if r[1].startswith('declined') and r[2] is not None))
    print('  bad expansion trace:', sum(1 for r in rows if r[2] and '!trace' in r[2][0]))
    print('  today needs an expansion (curried+eta):', sum(1 for r in rows if r[1] == 'curried+eta'),
          '; rule needs one:', sum(1 for r in rows if r[2] and '+eta' in r[2][0]))
    read = [r for r in rows if r[2]]
    print('  max classes: rule', max((r[2][1][1] for r in read), default=0), '; always unary', max((r[3][1][1] for r in rows if r[3]), default=0))
    print('  compiles today, not read always-unary:', sum(1 for r in ok if r[3] is None))
    flat = [r[2][1] for r in read if r[2][1][0] == 0]
    wide = [f for f in flat if f[2] or f[3]]
    print(f'  flat by the rule: {len(flat)} terms; with a closure call of 2+ arguments or a closure value of 2+ binders: {len(wide)}'
          f' (sites {sum(f[2] for f in flat)}, values {sum(f[3] for f in flat)})')
    known = [r[2][1] for r in read if r[2][1][4]]
    print(f'  terms with a known non-Rec callee of 2+ parameters (always unary splits it): {len(known)} (callees {sum(k[4] for k in known)})')
    both = [(r[2][1], r[3][1]) for r in rows if r[2] and r[3]]
    print('  positions: rule', sum(a[5] for a, _ in both), '; always unary', sum(b[5] for _, b in both), f'({len(both)} terms read by both)')
    print('  classes: rule', sum(a[1] for a, _ in both), '; always unary', sum(b[1] for _, b in both))
