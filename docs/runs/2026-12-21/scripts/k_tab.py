"""k1/k2/k4 tables from the probe's output. Usage: python -P k_tab.py <out_k1.txt> <i3_applied.tsv> <golden typed_family.txt> <out dir>
Writes <out dir>/k1_arms.tsv (one row per term) and prints the tallies, the cross tables, the k2 predicate crossing and k4 groups."""
import sys, re, collections
C = collections.Counter
out_k1, i3p, goldp, od = sys.argv[1:5]

def short(a, reasons=True):
    if a == 'Accepted' or a.startswith('PANIC'): return a.split(' ')[0] if a.startswith('PANIC') else a
    if a.startswith('declined Outside('): return a[len('declined Outside('):].rstrip(')')
    if a.startswith('declined '): return a[len('declined '):]
    if a.startswith('NotCovered'):
        if not reasons: return 'NotCovered'
        r = a[len('NotCovered: '):].strip()
        return 'NC:' + re.sub(r'\s+', ' ', r)[:70]
    if a.startswith('compiled, not typed'): return 'notTyped'
    return a[:40]

rows = {}
for l in open(out_k1, encoding='utf-8', errors='replace'):
    if l.startswith('K1\t'):
        f = l.rstrip('\r\n').split('\t')
        k = int(f[1]); rows[k] = dict(k=k, root=f[2], w=int(f[3]), n=int(f[4]), tc=int(f[5]), B=f[6], Blog=f[7], E=f[8], Elog=f[9], src=f[10])
i3 = {}
for l in list(open(i3p, encoding='utf-8'))[1:]:
    f = l.rstrip('\n').split('\t'); i3[int(f[0])] = dict(w=int(f[1]), n=int(f[2]), tc=int(f[3]), A=f[4], Awr=f[5])
assert rows.keys() == i3.keys(), (len(rows), len(i3))
for k, r in rows.items():
    t = i3[k]
    assert (r['w'], r['n'], r['tc']) == (t['w'], t['n'], t['tc']), k
    r['A'] = t['A']; r['Awr'] = t['Awr']
    Bs, Es = short(r['B']), short(r['E'])
    r['Bs'], r['Es'] = Bs, Es
    r['Cs'] = Es if r['n'] != r['w'] else Bs
    r['Ds'] = Es if (r['root'] == 'rec' and r['n'] == r['w'] and Bs == 'OwnName') else r['Cs']
    # the attempts' causes (K_LOG) in order, for the decline reported
print(len(rows), 'terms; checked k, written count, least typed count and typed-count size equal i3_applied.tsv')

def coarse(s): return 'NotCovered' if s.startswith('NC:') else s
arms = ['A', 'Bs', 'Cs', 'Ds', 'Es']
names = {'A': 'A main as written', 'Bs': 'B spike as written', 'Cs': 'C spike two-source', 'Ds': 'D C + retry of root rec at OwnName', 'Es': 'E spike one-source (all wrapped)'}
tal = {a: C() for a in arms}
for r in rows.values():
    for a in arms: tal[a][r[a] if a == 'A' else r[a]] += 1
# A's NotCovered reasons come from the golden (as written, main)
print('\n== K1 tallies (reasons for NotCovered shown as NC:..; A has no reasons in i3_applied.tsv: see golden below)')
for a in arms:
    t = C()
    for k, v in tal[a].items(): t[k] += v
    print(names[a], sum(t.values()), dict(sorted(t.items(), key=lambda x: -x[1])))
print('\n== A golden (main, as written, with NotCovered reasons):')
print(open(goldp, encoding='utf-8').read())
print('== by root kind and own count (A, B, C, D, E Accepted counts)')
grp = collections.defaultdict(list)
for r in rows.values(): grp[(r['root'], r['w'])].append(r)
for key in sorted(grp):
    rs = grp[key]
    print(key, len(rs), {a: sum(1 for r in rs if (r[a] == 'Accepted')) for a in arms})
print('n minus w:', dict(sorted(C(r['n'] - r['w'] for r in rows.values()).items())), '; typed count n:', dict(sorted(C(r['n'] for r in rows.values()).items())), '; no typed count:', sum(1 for r in rows.values() if r['tc'] == 0))
sel = [r for r in rows.values() if r['A'] == 'OwnName' or r['Awr'] == 'OwnName']
print('\n== cross table A -> B -> C -> D -> E for terms OwnName in A (%d) or in wrapped_on (%d); union %d' % (
    sum(1 for r in rows.values() if r['A'] == 'OwnName'), sum(1 for r in rows.values() if r['Awr'] == 'OwnName'), len(sel)))
cr = C((r['root'], r['A'], r['Bs'] if r['Bs'].startswith(('Accepted', 'OwnName')) else coarse(r['Bs']), coarse(r['Cs']), coarse(r['Ds']), coarse(r['Es'])) for r in sel)
for k, v in sorted(cr.items(), key=lambda x: -x[1]): print(v, k)
print('\n== pairs of arms: how many terms differ')
for x, y in [('A', 'Bs'), ('Bs', 'Cs'), ('Cs', 'Ds'), ('Ds', 'Es'), ('Bs', 'Es'), ('Cs', 'Es')]:
    d = C((coarse(r[x]), coarse(r[y])) for r in rows.values() if coarse(r[x]) != coarse(r[y]))
    print(x, '->', y, sum(d.values()), dict(sorted(d.items(), key=lambda z: -z[1])))

# ---- K2: a syntactic predicate over the source text
def parse(s):
    toks = re.findall(r'\(|\)|[^\s()]+', s)
    pos = 0
    def go():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == '(':
            l = []
            while toks[pos] != ')': l.append(go())
            pos += 1
            return l
        return t
    return go()

LET_BINDS = False

def uses(node, name, m, depth_binder, acc):
    """Records every occurrence of `name`: ('call', nargs, under_inner_binder) or ('value',)."""
    if isinstance(node, str):
        if node == name: acc.append(('value',))
        return
    if not node: return
    head = node[0]
    if head == name:
        acc.append(('call', len(node) - 1, depth_binder))
        for a in node[1:]: uses(a, name, m, depth_binder, acc)
        return
    if head == 'lam':
        uses(node[2], name, m, depth_binder + 1, acc); return
    if head == 'rec':
        uses(node[3], name, m, depth_binder + 1, acc); return
    if head == 'let':
        uses(node[1][1], name, m, depth_binder, acc); uses(node[2], name, m, depth_binder + (1 if LET_BINDS else 0), acc); return
    for a in node: uses(a, name, m, depth_binder, acc)

def preds(src):
    t = parse(src)
    assert t[0] == 'rec'
    name, params, body = t[1], t[2], t[3]
    m = len(params)
    acc = []
    uses(body, name, m, 0, acc)
    p_eq = any(u[0] == 'value' or u[1] != m for u in acc)
    p_ge = any(u[0] == 'value' or u[1] < m for u in acc)
    p_lvl = any(u[0] == 'value' or u[1] != m or u[2] > 0 for u in acc)
    global LET_BINDS
    LET_BINDS = True
    acc2 = []
    uses(body, name, m, 0, acc2)
    LET_BINDS = False
    p_lvl2 = any(u[0] == 'value' or u[1] != m or u[2] > 0 for u in acc2)
    return p_eq, p_ge, p_lvl, len(acc), p_lvl2

print('\n== K2: root-rec terms; predicate P = the body uses the rec own name other than as head of a call with all its binders arguments')
rr = [r for r in rows.values() if r['root'] == 'rec']
print(len(rr), 'root-rec terms; ', sum(1 for r in rr if r['n'] == r['w']), 'with n == written count')
for r in rr: r['P'] = preds(r['src'])
for label, ix in [('P_eq (exactly m args, any depth)', 0), ('P_ge (at least m args)', 1), ('P_lvl (exactly m args and not under an inner lam/rec)', 2), ('P_lvl2 (as P_lvl, a let body counts as an inner binder)', 4)]:
    cross = C((r['P'][ix], coarse(r['Bs']) == 'OwnName') for r in rr)
    print(label, ' (P, B declines at OwnName): count', dict(cross))
    d = C(coarse(r['Bs']) for r in rr if r['P'][ix])
    e = C(coarse(r['Bs']) for r in rr if not r['P'][ix])
    print('   B outcomes where P true :', dict(sorted(d.items(), key=lambda z: -z[1])))
    print('   B outcomes where P false:', dict(sorted(e.items(), key=lambda z: -z[1])))
    # replace D's decline-then-retry by the predicate: wrap iff n != w or P
    miss = [r for r in rr if r['n'] == r['w'] and not r['P'][ix] and coarse(r['Bs']) == 'OwnName']
    extra = [r for r in rr if r['n'] == r['w'] and r['P'][ix] and coarse(r['Bs']) != 'OwnName']
    lost = [r for r in extra if r['Bs'] == 'Accepted' and r['Es'] != 'Accepted']
    gain = [r for r in extra if r['Bs'] != 'Accepted' and r['Es'] == 'Accepted']
    print('   predicate picks: wrap iff (n != w or P). Among n==w root recs: P false but B OwnName (retry would have helped, predicate misses):', len(miss),
          '; P true but B not OwnName:', len(extra), '(of which B Accepted and E not:', len(lost), ', B not Accepted and E Accepted:', len(gain), ')')
    sel_ok = C()
    for r in rr:
        wrap = r['n'] != r['w'] or r['P'][ix]
        res = r['Es'] if wrap else r['Bs']
        sel_ok[res == 'Accepted'] += 1
    print('   Accepted under predicate-pick of all root recs:', sel_ok[True], ' under D:', sum(1 for r in rr if r['Ds'] == 'Accepted'), ' under C:', sum(1 for r in rr if r['Cs'] == 'Accepted'), ' under E:', sum(1 for r in rr if r['Es'] == 'Accepted'))
    # all terms
    tot = sum((1 if (r['Es'] if (r['root'] == 'rec' and (r['n'] != r['w'] or r['P'][ix])) or (r['root'] == 'lam' and r['n'] != r['w']) else r['Bs']) == 'Accepted' else 0) for r in rows.values())
    print('   whole family Accepted under predicate-pick:', tot, ' under D:', sum(1 for r in rows.values() if r['Ds'] == 'Accepted'))
# lam-root terms
lam = [r for r in rows.values() if r['root'] == 'lam']
print('lam-root terms:', len(lam), ' B OwnName:', sum(1 for r in lam if r['Bs'] == 'OwnName'), ' E OwnName:', sum(1 for r in lam if r['Es'] == 'OwnName'))

# ---- K4: terms still declined in E, grouped by cause
print('\n== K4: terms declined (not Accepted) in E, by cause (reported outcome); attempt causes in order in brackets for the first term')
g = collections.defaultdict(list)
for r in rows.values():
    if r['Es'] != 'Accepted': g[r['Es']].append(r)
for k, v in sorted(g.items(), key=lambda x: -len(x[1])):
    print(len(v), k)
with open(od + '/k1_arms.tsv', 'w', encoding='utf-8', newline='\n') as h:
    h.write('k\troot\twritten\tn\ttyped_counts\tA\tB\tC\tD\tE\tB_attempts\tE_attempts\tsrc\n')
    for k in sorted(rows):
        r = rows[k]
        h.write('\t'.join([str(k), r['root'], str(r['w']), str(r['n']), str(r['tc']), r['A'], r['Bs'], r['Cs'], r['Ds'], r['Es'], r['Blog'], r['Elog'], r['src']]) + '\n')
import pickle
pickle.dump(rows, open(od + '/rows.pkl', 'wb'))
