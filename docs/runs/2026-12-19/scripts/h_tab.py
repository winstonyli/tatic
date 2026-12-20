"""h2, h3, h4 tables: reads an h-probe sweep's out.log (grouping-h-probe.patch). Per corpus, the distinct terms by
typing class and outcome; the well-typed declined terms by the first decline of their own reading, else by the
compiler's decline point; how a nested `rec`'s own name is used in the terms declined there, by the seeded reading's
result; and the eta attempts. Usage: python -P h_tab.py <out.log> [<file for the sources of own-name terms>] < /dev/null"""
import sys, io, collections

TAB = chr(9)
C = collections.Counter


def parse(src):
    toks = src.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0

    def go():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t != '(':
            return t
        out = []
        while toks[pos] != ')':
            out.append(go())
        pos += 1
        return out
    return go()


def own_uses(src):
    """How each nested rec's own name is used other than as an exact call at its own level: the set of
    value (an argument, a result, a bound value), under, over (a head given fewer or more arguments than binders),
    captured (any use under a binder inside the rec's body)."""
    out = set()

    def walk(e, recs, top):
        # recs: name -> [binder count, depth of binders entered since]
        if isinstance(e, str):
            if e in recs:
                out.add('captured' if recs[e][1] else 'value')
            return
        if not e:
            return
        h = e[0]
        if h == 'rec' and len(e) == 4:
            inner = {n: [k, d + 1] for n, (k, d) in recs.items()}
            for p in e[2]:
                inner.pop(p, None)
            if not top:
                inner[e[1]] = [len(e[2]), 0]
            else:
                inner.pop(e[1], None)
            walk(e[3], inner, False)
        elif h == 'lam' and len(e) == 3:
            inner = {n: [k, d + 1] for n, (k, d) in recs.items()}
            for p in e[1]:
                inner.pop(p, None)
            walk(e[2], inner, False)
        elif h == 'let' and len(e) == 3:
            walk(e[1][1], recs, False)
            inner = dict(recs)
            inner.pop(e[1][0], None)
            walk(e[2], inner, False)
        elif isinstance(h, str) and h in recs:
            k, d = recs[h]
            n = len(e) - 1
            if d:
                out.add('captured')
            elif n < k:
                out.add('under')
            elif n > k:
                out.add('over')
            for a in e[1:]:
                walk(a, recs, False)
        else:
            for a in (e if isinstance(h, list) else e[1:]):
                walk(a, recs, False)
    e = parse(src)
    walk(e, {}, True)
    return ' '.join(sorted(out)) or 'none seen'


def main(path, srcout):
    corpus = '-'
    terms = {}
    cur = None
    last = None
    inside = False
    eev = []
    eta = {}
    selfs = {}
    src = None
    with io.open(path, 'r', encoding='utf-8', errors='replace') as f:
        for raw in f:
            line = raw.rstrip(chr(10)).rstrip(chr(13))
            f_ = line.split(TAB)
            if line.startswith('### '):
                corpus = line.split()[2].split('=')[1]
            elif 'draws' + TAB in line and ('t3draws' in line or 't4draws' in line):
                print(corpus, line[line.index('draws') - 2:], sep=TAB)
            elif f_[0] == 'h2term':
                src = f_[1]
            elif f_[0] == 'veta':
                inside = f_[1] == 'begin'
                if inside:
                    eev = []
                else:
                    eta.setdefault(f_[2], (corpus, f_[7], eev[-1] if eev else 'none'))
            elif inside:
                if f_[0] == 'vdecl':
                    eev.append(f_[4])
                elif f_[0] == 'vfail':
                    eev.append('sites-fail')
            elif f_[0] == 'vself':
                selfs.setdefault(f_[1], f_[2].split(':')[0] + (':' + f_[2].split(':')[1] if f_[2].startswith('decl') else ''))
            elif f_[0] == 'vpipe' and f_[1] == 'begin':
                cur = {'h': f_[2], 'wt': f_[3] == 'wt=true', 'wta': f_[4].split('=')[1], 'c': corpus, 'own': [], 'tc': [], 'src': src}
            elif f_[0] == 'vpipe' and f_[1] == 'end' and cur is not None:
                cur['out'] = 'declined' if f_[3] == 'declined' else f_[4]
                cur['wtf'] = f_[3] != 'declined' and f_[7] == 'wtf=true'
                last = cur
                terms.setdefault(cur['h'], cur)
                cur = None
            elif cur is not None and f_[0] == 'vdecl':
                if f_[3] == cur['h']:
                    cur['own'].append(f_[4])
            elif cur is not None and f_[0] == 'vfail':
                if f_[4] == cur['h']:
                    cur['own'].append('sites-fail')
            elif cur is not None and f_[0] == 'vtc':
                cur['tc'].append((f_[1], f_[3] if len(f_) > 3 else ''))
            elif f_[0] == 'vgate' and last is not None and 'gate' not in last:
                last['gate'] = f_[2]

    def cls(t):
        if t['out'] == 'declined':
            return 'declined, ' + ('well typed at own count' if t['wt'] else 'typed only at a higher count' if t['wta'] != '-' else 'ill typed')
        return ('well typed ' if t['wtf'] else 'ill typed ') + t.get('gate', 'no gate line')

    def cause(t):
        if t['own']:
            return 'reading: ' + t['own'][0]
        own = [w for h, w in t['tc'] if h == t['h'] and w]
        anyw = [w for h, w in t['tc'] if w]
        return 'compiler: ' + (own[0] if own else anyw[0] + ' (a later form)' if anyw else 'unnamed')

    print('== distinct terms by corpus, class and outcome')
    for k, v in sorted(C((t['c'], cls(t)) for t in terms.values()).items()):
        print(*k, v, sep=TAB)
    print('== accepted well-typed terms by corpus and path')
    for k, v in sorted(C((t['c'], t['out']) for t in terms.values() if t['wtf'] and t.get('gate') == 'Accepted').items()):
        print(*k, v, sep=TAB)
    print('== declined, well typed at own count: by corpus and cause')
    for k, v in sorted(C((t['c'], cause(t)) for t in terms.values() if cls(t) == 'declined, well typed at own count').items()):
        print(*k, v, sep=TAB)
    print('== declined at a nested own name, well typed at own count: seeded reading, how the name is used')
    rows = C()
    keep = []
    for t in terms.values():
        if cls(t) == 'declined, well typed at own count' and cause(t) == 'reading: var-self':
            u = own_uses(t['src']) if t['src'] else '?'
            rows[(t['c'], selfs.get(t['h'], '?'), u)] += 1
            keep.append((t['c'], selfs.get(t['h'], '?'), u, t['src']))
    for k, v in sorted(rows.items()):
        print(*k, v, sep=TAB)
    print('== the same by corpus and seeded reading')
    for k, v in sorted(C(k[:2] for k in rows.elements()).items()):
        print(*k, v, sep=TAB)
    if srcout:
        with io.open(srcout, 'w', encoding='utf-8', newline=chr(10)) as o:
            for r in sorted(keep, key=lambda r: (r[0], r[1], len(r[3]))):
                o.write(TAB.join(r) + chr(10))
    print('== eta attempts by corpus and result; then the declined ones by last decline inside')
    for k, v in sorted(C((c, r) for c, r, _ in eta.values()).items()):
        print(*k, v, sep=TAB)
    for k, v in sorted(C((c, e) for c, r, e in eta.values() if r != 'Accepted').items()):
        print(*k, v, sep=TAB)


main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
