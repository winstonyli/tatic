"""j: tables for the Decide j probes. Usage: python -P j_tab.py j1 <raw.txt> <j1_sizes.tsv> | j2 <raw.txt> <j2_modules.tsv> | j3 <raw_on.txt> <raw_off.txt> <j3_b2.tsv> | j4 <j4_counts.tsv>"""
import sys, io, collections, statistics
C = collections.Counter
def lines(p, tag):
    for l in io.open(p, encoding='utf-8', errors='replace'):
        if l.startswith(tag + '\t'): yield l.rstrip('\r\n').split('\t')
def j1(raw, out):
    rows = list(lines(raw, 'J1'))
    H = 'corpus name kind own written typed_counts n has_typed open h_tree h_dist a_tree a_dist'.split()
    with io.open(out, 'w', encoding='utf-8', newline='\n') as h:
        h.write('\t'.join(H) + '\n')
        for r in rows: h.write('\t'.join(r[1:]) + '\n')
    by = collections.defaultdict(list)
    for r in rows: by[r[1]].append(dict(zip(H, r[1:])))
    by['templates_b2'] = [d for d in by['templates_all'] if d['name'] in {l.split('\t')[0] for l in io.open(sys.argv[4], encoding='utf-8')}] if len(sys.argv) > 4 else []
    for c, ds in by.items():
        if not ds: continue
        g = lambda k: [int(d[k]) for d in ds]
        ht, hd, at, ad = g('h_tree'), g('h_dist'), g('a_tree'), g('a_dist')
        print(f'== {c}: {len(ds)} terms; root kinds {dict(C(d["kind"] for d in ds))}; own counts {dict(sorted(C(int(d["own"]) for d in ds).items()))}; typed at some count {sum(d["has_typed"]=="true" for d in ds)}; open {sum(d["open"]=="true" for d in ds)}; n!=own {sum(d["n"]!=d["own"] for d in ds)}')
        print(f'   max tree h {max(ht)} applied {max(at)}; max distinct h {max(hd)} applied {max(ad)}; median tree h {statistics.median(ht)}, distinct h {statistics.median(hd)}')
        print(f'   distinct>4096: h {sum(x>4096 for x in hd)} applied {sum(x>4096 for x in ad)}; tree in 4096..16384: h {sum(4096<x<=16384 for x in ht)} applied {sum(4096<x<=16384 for x in at)}; tree>16384: h {sum(x>16384 for x in ht)} applied {sum(x>16384 for x in at)}')
        print(f'   crossing (h within cap, applied over): distinct {sum(a<=4096<b for a,b in zip(hd,ad))}, tree {sum(a<=16384<b for a,b in zip(ht,at))}; largest h distinct under cap {max([x for x in hd if x<=4096], default=0)}, largest h tree under cap {max([x for x in ht if x<=16384], default=0)}')
def short(a): return a.split(':')[0][:30] if not a.startswith('declined') else a.replace('declined ', '')
def j2(raw, out):
    H = 'k kind written own n w_ok w_why w_arity w_spec w_verdict w_work w_bytes a_ok a_why a_arity a_spec a_verdict a_work a_bytes w_watlen a_watlen w_watlines a_watlines wat_same'.split()
    rows = [dict(zip(H, r[1:])) for r in lines(raw, 'J2')]
    with io.open(out, 'w', encoding='utf-8', newline='\n') as h:
        h.write('\t'.join(H) + '\n')
        for d in rows: h.write('\t'.join(d[k] for k in H) + '\n')
    print(len(rows), 'terms in all')
    for label, sel in (('own count (leading lam chain, or the root rec) = n', lambda d: d['own'] == d['n']), ('own count != n', lambda d: d['own'] != d['n']), ('text-counted first binder list = n (i3 definition, 1444)', lambda d: d['written'] == d['n'])):
        ds = [d for d in rows if sel(d)]
        print(f'== {label}: {len(ds)}')
        for kind in ('lam', 'rec', 'all'):
            es = [d for d in ds if kind in ('all', d['kind'])]
            if not es: continue
            both = [d for d in es if d['w_ok'] == 'true' and d['a_ok'] == 'true']
            ident = [d for d in both if d['wat_same'] == 'true']; diff = [d for d in both if d['wat_same'] != 'true']
            print(f' {kind}: {len(es)}; written compiles {sum(d["w_ok"]=="true" for d in es)}, applied compiles {sum(d["a_ok"]=="true" for d in es)}; both compile {len(both)}: identical WAT {len(ident)}, differ {len(diff)}; written only {sum(d["w_ok"]=="true" and d["a_ok"]!="true" for d in es)}, applied only {sum(d["w_ok"]!="true" and d["a_ok"]=="true" for d in es)}, neither {sum(d["w_ok"]!="true" and d["a_ok"]!="true" for d in es)}')
            print(f'   spec Some (written/applied) among both: {C((d["w_spec"], d["a_spec"]) for d in both)}; verdicts written/applied: {dict(C((d["w_verdict"], d["a_verdict"]) for d in both))}')
            if ident: print(f'   identical: specialised flags {dict(C((d["w_spec"], d["a_spec"]) for d in ident))}, bytes equal {sum(d["w_bytes"]==d["a_bytes"] for d in ident)}, work equal {sum(d["w_work"]==d["a_work"] for d in ident)}')
            for nm in ('bytes', 'work'):
                rs = [int(d['a_' + nm]) / int(d['w_' + nm]) for d in diff if int(d['w_' + nm]) > 0 and int(d['a_' + nm]) > 0]
                if rs: print(f'   differ, {nm} ratio applied/written: n {len(rs)}, median {statistics.median(rs):.3f}, min {min(rs):.3f}, max {max(rs):.3f}')
            if not both: continue
            print(f'   written decline causes {dict(C(short(d["w_why"]) for d in es if d["w_ok"]!="true"))}; applied decline causes {dict(C(short(d["a_why"]) for d in es if d["a_ok"]!="true"))}')
def j3(on, off, out):
    def rows(p):
        d = {}
        for r in lines(p, 'J3'): d[r[1]] = r[2:]
        return d
    a, b = rows(on), rows(off)
    assert a.keys() == b.keys()
    cls = lambda x: 'Accepted' if x == 'Accepted' else ('NotCovered' if x.startswith('NotCovered') else ('declined' if x.startswith('declined') else x.split(':')[0][:20]))
    mv = C(); ch = []
    with io.open(out, 'w', encoding='utf-8', newline='\n') as h:
        h.write('name\town\tn\ttyped_counts\twritten_on\twrapped_on\twritten_off\twrapped_off\n')
        for k in a:
            own, n, tl, w1, a1 = a[k]; own2, n2, tl2, w0, a0 = b[k]
            assert (own, n, tl) == (own2, n2, tl2)
            h.write('\t'.join([k, own, n, tl, short(w1), short(a1), short(w0), short(a0)]) + '\n')
            mv[(short(w1), short(a1), short(w0), short(a0))] += 1
            if cls(a1) != cls(a0): ch.append((k, a1, a0))
    print(len(a), 'templates; (written_on, wrapped_on, written_off, wrapped_off):')
    for k, v in sorted(mv.items(), key=lambda x: -x[1]): print(v, k)
    print('wrapped verdict class differs between arms:', ch)
    for nm, i in (('written on', 0), ('wrapped on', 1), ('written off', 2), ('wrapped off', 3)):
        print(nm, dict(C(k[i] for k in mv.elements())) if False else dict(C(x for k, v in mv.items() for x in [k[i]] * v)))
if __name__ == '__main__':
    {'j1': lambda: j1(sys.argv[2], sys.argv[3]), 'j2': lambda: j2(sys.argv[2], sys.argv[3]), 'j3': lambda: j3(sys.argv[2], sys.argv[3], sys.argv[4])}[sys.argv[1]]()
