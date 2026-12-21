"""k tables 2: golden-style tallies per (j, k) combination, K2 disagreeing terms, attempt-cause spread. Usage: python -P k_tab2.py <k dir>"""
import sys, pickle, collections, re
C = collections.Counter
d = sys.argv[1]
rows = pickle.load(open(d + '/rows.pkl', 'rb'))
exec(open(d + '/k_tab.py', encoding='utf-8').read().split('# ---- K2')[1].split("print('\\n== K2")[0].replace('\n', '\n'), globals()) if False else None
src = open(d + '/k_tab.py', encoding='utf-8').read()
start = src.index('def parse(s):'); end = src.index("print('\\n== K2")
exec(src[start:end], globals())

def coarse(s): return 'NotCovered' if s.startswith('NC:') else s
def tally(name, f):
    t = C()
    for r in rows.values(): t[f(r)] += 1
    print(name, 'Accepted', t['Accepted'], dict(sorted(((k, v) for k, v in t.items() if k != 'Accepted'), key=lambda x: -x[1])))
    return t
# main (k0): A as written, Awr wrapped (no spike); the wrapped column of i3 is the main behaviour on the wrapped source
tally('j1 k0 (two sources, main)      ', lambda r: coarse(r['Awr'] if r['n'] != r['w'] else r['A']))
tally('j2 k0 (one source, main)       ', lambda r: coarse(r['Awr']))
tally('j0 k0 (as written, main today) ', lambda r: coarse(r['A']))
tally('j0 k1 (as written, spike)      ', lambda r: coarse(r['Bs']))
tally('j1 k1 (two sources, spike)     ', lambda r: coarse(r['Cs']))
tally('j1 k1+retry (D)                ', lambda r: coarse(r['Ds']))
for ix, nm in [(0, 'P_eq'), (2, 'P_lvl'), (4, 'P_lvl2')]:
    def pick(r, ix=ix):
        if r['root'] == 'rec':
            wrap = r['n'] != r['w'] or preds(r['src'])[ix]
        else:
            wrap = r['n'] != r['w']
        return coarse(r['Es'] if wrap else r['Bs'])
    tally('j1 k1+predicate %s            ' % nm, pick)
tally('j2 k1 (one source, spike) (E)  ', lambda r: coarse(r['Es']))
print()
print('terms where D differs from E:', [(k, r['root'], r['Ds'], r['Es']) for k, r in rows.items() if coarse(r['Ds']) != coarse(r['Es'])])
print('terms where C differs from D:', len([1 for r in rows.values() if coarse(r['Cs']) != coarse(r['Ds'])]), C((coarse(r['Cs']), coarse(r['Ds'])) for r in rows.values() if coarse(r['Cs']) != coarse(r['Ds'])))
print('k0 vs k1 under j2:', C((coarse(r['Awr']), coarse(r['Es'])) for r in rows.values() if coarse(r['Awr']) != coarse(r['Es'])))
print()
print('== K2 disagreements (root recs): P true and B not OwnName; P false and B OwnName; P_eq and P_lvl')
for k, r in rows.items():
    if r['root'] != 'rec': continue
    p = r['P'] if 'P' in r else preds(r['src'])
    b_own = coarse(r['Bs']) == 'OwnName'
    if (p[0] != b_own) or (p[4] != b_own):
        print(k, 'w=%d n=%d' % (r['w'], r['n']), 'P_eq=%s P_ge=%s P_lvl=%s uses=%d P_lvl2=%s' % (p[0], p[1], p[2], p[3], p[4]), 'B=%s E=%s' % (r['Bs'], r['Es']), r['Blog'], '|', r['src'][:330])
print()
print('== wrapped (E) declines: reported cause vs last attempt cause')
c = C()
for k, r in rows.items():
    if r['Es'] != 'Accepted' and not r['Es'].startswith('NC:') and r['Elog']:
        last = r['Elog'].split(',')[-1]
        c[(r['Es'], last.replace('Outside(', '').rstrip(')'))] += 1
print(dict(c))
print('terms whose E decline is NotCovered (no attempt log):', sum(1 for r in rows.values() if r['Es'].startswith('NC:')))
print('E decl by n-w:', C((r['n'] - r['w'], coarse(r['Es'])) for r in rows.values() if r['Es'] != 'Accepted'))
print('E decl by root:', C((r['root'], coarse(r['Es'])) for r in rows.values() if r['Es'] != 'Accepted'))
