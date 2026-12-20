"""f2, f3 tables: reads a g-probe sweep's out.log (grouping-g-probe.patch). Writes <out.log>.flt, the log without the
eta attempts (the input e_tab.py takes), and prints the typed corpus's yield and, per declined term typed only at a
higher count, what its eta-expanded form ends as. Usage: python -P g_tab.py <out.log> < /dev/null"""
import sys, io, collections

TAB = chr(9)
C = collections.Counter


def main(path):
    corpus = '-'
    first = {}    # term -> {'corpus', 'ev': decline events of its first pipeline call}
    cur = None
    eta = {}      # term -> fields of its first `veta end` line
    inside = False
    eev = []
    with io.open(path, 'r', encoding='utf-8', errors='replace') as f, io.open(path + '.flt', 'w', encoding='utf-8', newline='') as out:
        for raw in f:
            line = raw.rstrip(chr(10)).rstrip(chr(13))
            f_ = line.split(TAB)
            if f_[0] == 'veta':
                inside = f_[1] == 'begin'
                if inside:
                    eev = []
                if f_[1] == 'end':
                    eta.setdefault(f_[2], f_[3:] + [eev[-1] if eev else 'none'])
                continue
            if inside:
                if f_[0] == 'vdecl':
                    eev.append(f_[4] if len(f_) > 4 else '?')
                elif f_[0] == 'vfail':
                    eev.append('sites-fail')
                continue
            out.write(raw)
            if line.startswith('### '):
                p = line.split()
                corpus = p[1] + ':' + (p[2].split('=')[1] or '-')
            elif 't3draws' in line:
                print(line[line.index('t3draws'):])
            elif f_[0] == 'vpipe' and f_[1] == 'begin':
                cur = {'h': f_[2], 'corpus': corpus, 'ev': []}
            elif f_[0] == 'vpipe' and f_[1] == 'end' and cur is not None:
                first.setdefault(cur['h'], cur)
                cur = None
            elif cur is not None and f_[0] == 'vdecl':
                cur['ev'].append(f_[4] if len(f_) > 4 else '?')
            elif cur is not None and f_[0] == 'vfail':
                cur['ev'].append('sites-fail')
    print('== eta attempts (distinct declined terms typed only at a higher count):', len(eta))
    rows = C()
    for h, e in eta.items():
        t = first.get(h, {'corpus': '?', 'ev': []})
        res = e[4] if len(e) > 4 else '?'
        rows[(t['corpus'], t['ev'][0] if t['ev'] else 'none', res)] += 1
    print('corpus', 'first event of the term as written', 'eta form ends as', 'terms', sep=TAB)
    for (c, ev, res), n in sorted(rows.items()):
        print(c, ev, res, n, sep=TAB)
    print('== by corpus and result')
    for (c, res), n in sorted(C((k[0], k[2]) for k in rows.elements()).items()):
        print(c, res, n, sep=TAB)
    print('== by typed count (own -> typed) and result')
    for k, n in sorted(C((e[0], e[1], e[4]) for e in eta.values()).items()):
        print(*k, n, sep=TAB)
    print('== eta forms not Accepted, by result and the last decline event inside the attempt')
    for k, n in sorted(C((e[4], e[5]) for e in eta.values() if e[4] != 'Accepted').items()):
        print(*k, n, sep=TAB)


main(sys.argv[1])
