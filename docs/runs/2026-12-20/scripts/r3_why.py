"""r3 step 5: a static reading of the sources by arm-b outcome (an inference, not a compiler log): how the rec's own name is
used once the entry is wrapped (as h_tab.py's own_uses with the entry counted as nested), an under-applied literal `rec` head, a
comparison outside an `if` condition, and the binder count. Usage: python -P r3_why.py <r3_wrap.tsv> < /dev/null"""
import sys, io, collections

TAB = chr(9)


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


def feats(src):
    own, flags = set(), set()

    def walk(e, recs, cond):
        if isinstance(e, str):
            if e in recs:
                own.add('captured' if recs[e][1] else 'value')
            return
        if not e:
            return
        h = e[0]
        if h in ('lt', 'le', 'eq') and not cond:
            flags.add('cmp-as-value')
        if h == 'rec' and len(e) == 4:
            inner = {n: [k, d + 1] for n, (k, d) in recs.items()}
            for p in e[2]:
                inner.pop(p, None)
            inner[e[1]] = [len(e[2]), 0]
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
        elif h == 'if' and len(e) == 4:
            walk(e[1], recs, True)
            walk(e[2], recs, False)
            walk(e[3], recs, False)
        elif isinstance(h, str) and h in recs:
            k, d = recs[h]
            n = len(e) - 1
            if d:
                own.add('captured')
            elif n < k:
                own.add('under')
            elif n > k:
                own.add('over')
            for a in e[1:]:
                walk(a, recs, False)
        else:
            if isinstance(h, list) and h and h[0] == 'rec' and len(h) == 4 and len(e) - 1 < len(h[2]):
                flags.add('under-applied rec head')
            for a in (e if isinstance(h, list) else e[1:]):
                walk(a, recs, False)
    walk(parse(src), {}, False)
    return ' '.join(sorted(own)) or 'none', ' '.join(sorted(flags)) or '-'


rows = [l.rstrip('\n').split(TAB) for l in io.open(sys.argv[1], encoding='utf-8')][1:]
tab = collections.Counter()
for r in rows:
    k, h, ar, src, a, b, c, route, ev, sr, log = (r + [''] * 11)[:11]
    grp = 'Accepted' if b == 'Accepted' else b + (' [cmp-as-value build decline]' if 'build:cmp-as-value' in log else ' [reach::closures only]' if b.startswith('declined') else '')
    own, fl = feats(src)
    tab[(grp, 'own=' + own, fl)] += 1
for k, v in sorted(tab.items()):
    print(v, *k, sep=TAB)
