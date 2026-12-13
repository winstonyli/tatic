"""g1_read.py SCAN_OUT_LOG CENSUS_TSV: step (1) of task g1: how many modules are mixed under mode 6 of the e1 spike.

Reads the `scan` rows of spike e1's `spike_scan` (patch e1-scan-before-the-walk.patch; run g1-count-scan): per row
`scan, id`, then four readings (modes 1, 4, 5, 6) of three cells each (base, [which, classes, sites of 2+ arguments,
values of 2+ chain binders kept grouped, wide known callees, positions], detail). Only mode 6 (the last reading) is used.
Per term: F = closure-call sites of 2+ arguments read flat (sites_w_flat), N = those read one hop per argument
(sites_w - sites_w_flat), G = values of a chain of 2+ binders kept grouped (kept_used + kept_unused + partial),
U = such values read with one parameter (vw - G; the remainder values `rem` are not counted).
mixed = (F>0 and N>0) or (G>0 and U>0); all-flat = (F>0 or G>0) and not (N>0 or U>0); all-nested = the rest, split
into 'no wide thing' and 'wide things, none flat'. Prints counts for the census ids (10-hex) and for the other rows,
then five mixed examples (smallest source text, by kind) from CENSUS_TSV for census ids."""
import collections, io, sys

rows = {'census': [], 'other': []}
for line in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    if line.startswith('test ') and 'scan\t' in line:  # the first row shares cargo's "test NAME ... " line
        line = line[line.index('scan\t'):]
    if not line.startswith('scan\t'):
        continue
    c = line.rstrip('\n').split('\t')
    cid = c[1]
    cells = c[2:]
    if len(cells) < 12 or cells[0] == 'parse-error':
        continue
    base, mid, detail = cells[9], cells[10], cells[11]
    d = {'id': cid, 'base': base}
    if base == 'none':
        rows['other' if ':' in cid else 'census'].append(d)
        continue
    parts = detail.split(';')
    for p in parts[1:]:
        k, v = p.split('=')
        d[k] = int(v)
    d['F'] = d['sites_w_flat']
    d['N'] = d['sites_w'] - d['sites_w_flat']
    d['G'] = d['kept_used'] + d['kept_unused'] + d['partial']
    d['U'] = d['vw'] - d['G']
    a = d['F'] > 0 and d['N'] > 0
    b = d['G'] > 0 and d['U'] > 0
    d['mixed'] = a or b
    d['mixed_sites'] = a
    d['mixed_values'] = b
    flat = d['F'] > 0 or d['G'] > 0
    nest = d['N'] > 0 or d['U'] > 0
    d['kind'] = 'mixed' if d['mixed'] else ('all-flat' if flat and not nest else ('all-nested/wide-none-flat' if nest else 'all-nested/no-wide-thing'))
    rows['other' if ':' in cid else 'census'].append(d)

for name, rs in rows.items():
    read = [r for r in rs if r['base'] != 'none']
    print(f'== {name}: {len(rs)} rows, {len(read)} read')
    print('  ', dict(collections.Counter(r['kind'] for r in read)))
    print('   mixed by sites (F>0,N>0):', sum(r['mixed_sites'] for r in read), ' mixed by values (G>0,U>0):', sum(r['mixed_values'] for r in read),
          ' both:', sum(r['mixed_sites'] and r['mixed_values'] for r in read))
    print('   sites of 2+ args: flat', sum(r['F'] for r in read), 'nested', sum(r['N'] for r in read),
          '; wide values grouped', sum(r['G'] for r in read), 'ungrouped', sum(r['U'] for r in read))
    unread = [r['id'] for r in rs if r['base'] == 'none']
    print('   not read by mode 6:', unread)

if len(sys.argv) > 2:
    text = {}
    for line in io.open(sys.argv[2], encoding='utf-8'):
        f = line.rstrip('\n').split('\t')
        text[f[0][:10]] = f[-1]
    mixed = [r for r in rows['census'] if r.get('mixed')]
    mixed.sort(key=lambda r: len(text.get(r['id'], '')))
    print('== mixed census terms:', len(mixed), '; five examples (shortest text first, two by sites, two by values, one more)')
    pick = [r for r in mixed if r['mixed_sites']][:2] + [r for r in mixed if r['mixed_values'] and not r['mixed_sites']][:2]
    pick += [r for r in mixed if r not in pick][:5 - len(pick)]
    for r in pick[:5]:
        print(f"-- {r['id']} F={r['F']} N={r['N']} G={r['G']} U={r['U']}")
        print('   ', text.get(r['id']))

print('== other rows that are mixed or all-flat or have nested wide sites:')
for r in rows['other']:
    if r['base'] != 'none' and (r['kind'] in ('mixed', 'all-flat') or r['N'] > 0):
        print('  ', r['id'], r['kind'], 'F', r['F'], 'N', r['N'], 'G', r['G'], 'U', r['U'])
print('== census rows with nested wide sites (N>0):', [(r['id'], r['kind'], r['N']) for r in rows['census'] if r.get('N', 0) > 0])
