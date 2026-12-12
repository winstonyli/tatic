"""c3_read.py OUT_LOG: reads the `spike_grouping` rows of patch c3-arity-check.patch (spike, id, today, then per mode
(occurrence rule, always unary): read without the arity check, with it, the refusal) and prints, per group (census ids
and the other rows), the terms the check newly leaves unread per mode, with the refusal (site, hop, dead or live)."""
import collections, io, sys

rows = {'census': [], 'other': []}
for line in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    i = line.find('spike\t')
    if i < 0:
        continue
    c = line[i:].rstrip('\n').split('\t')
    if c[2] == 'parse-error':
        continue
    rows['other' if ':' in c[1] else 'census'].append(c[1:])

for name, rs in rows.items():
    print(f'== {name}: {len(rs)} rows')
    for label, k in (('occurrence rule', 2), ('always unary', 5)):
        read_off = [r for r in rs if r[k] != 'none']
        new = [r for r in rs if r[k] != 'none' and r[k + 1] == 'none']
        odd = [r for r in rs if r[k] == 'none' and r[k + 1] != 'none']
        print(f'  {label}: read without check {len(read_off)}; newly not read with it {len(new)}; (read only with the check, impossible) {len(odd)}')
        print('    refusals', collections.Counter(r[k + 2].split('(')[-1].rstrip(')') for r in new))
        print('    by today', collections.Counter(r[1] for r in new))
        for r in new[:10]:
            print('    ', r[0], r[1], r[k + 2])
