"""e1, e2 tables: reads an e-probe sweep's out.log (grouping-e-probe.patch) and joins each declined reading to the
pipeline call it belongs to, that call's result and the gate's verdict. Usage: python -P e_tab.py <out.log> < /dev/null"""
import sys, io, collections

TAB = chr(9)
C = collections.Counter


def gate_class(line):
    f = line.split(TAB)
    if f[2] == 'Accepted':
        return 'Accepted'
    msg = f[-1]
    if 'cycle' in msg:
        return f[2] + ':cycle'
    if 'budget' in msg:
        return f[2] + ':budget'
    return f[2] + ':' + ' '.join(msg.split()[:4])


def main(path):
    corpus = '-'
    pipes = []      # dicts: h, wt, sp, trace, wtsp, tcs, decls, end, path, pt, wtpt, gate, corpus
    cur = None      # the open pipeline call
    last = None     # the last closed one, waiting for its gate line
    direct = []     # decline events outside any pipeline call: (corpus, entry, why, info, index of next pipeline or None)
    counts = C()
    selfs = {}      # entry -> vself result
    kinds = C()
    decl_rows = []  # (corpus, entry, why, info, stage, tries, pipe index or None, inside)
    waiting = []    # indices into decl_rows of direct declines waiting for a pipeline call of the same hash
    with io.open(path, 'r', encoding='utf-8', errors='replace') as f:
        for raw in f:
            line = raw.rstrip(chr(10)).rstrip(chr(13))
            if line.startswith('### '):
                p = line.split()
                fam = p[2].split('=')[1] or '-'
                corpus = p[1] + ':' + (p[3].split('=')[1].replace(chr(92), '/').split('/')[-1] if fam == 'file' else fam)
                waiting = []
                continue
            i = line.find('vread')
            if i >= 0 and line.endswith('vread'):
                counts['vread'] += 1
                continue
            if not line.startswith('v'):
                continue
            f_ = line.split(TAB)
            k = f_[0]
            if k in ('vok', 'vretry', 'vfail'):
                counts[k] += 1
                if cur is not None:
                    cur['reads'] += 1
                if k == 'vfail':
                    row = (corpus, f_[4], 'sites-fail', '', 'sites', f_[1], len(pipes) if cur is not None else None, cur is not None)
                    decl_rows.append(row)
                    if cur is None:
                        waiting.append(len(decl_rows) - 1)
            elif k == 'vdecl':
                counts['vdecl'] += 1
                if cur is not None:
                    cur['reads'] += 1
                why = f_[4] if len(f_) > 4 else f_[1]
                info = f_[5] if len(f_) > 5 else ''
                row = (corpus, f_[3], why or f_[1], info, f_[1], f_[2], len(pipes) if cur is not None else None, cur is not None)
                decl_rows.append(row)
                if cur is None:
                    waiting.append(len(decl_rows) - 1)
            elif k == 'vself':
                selfs[f_[1]] = (f_[2], f_[3] if len(f_) > 3 else '')
            elif k == 'vkinds':
                kinds[f_[1]] += 1
                counts['vkinds'] += 1
            elif k == 'vpipe' and f_[1] == 'begin':
                cur = dict(h=f_[2], own=f_[3] == 'wt=true', wt=f_[3] == 'wt=true', hi=len(f_) > 4 and f_[4] != 'wta=-', sp=None, trace=0, wtsp=None, tcs=[], reads=0, end=None, path=None, pt=None, wtpt=None, gate='nogate', corpus=corpus)
                keep = []
                for di in waiting:
                    r = decl_rows[di]
                    if r[1] == cur['h']:
                        decl_rows[di] = r[:6] + (len(pipes), False)
                    else:
                        keep.append(di)
                waiting = keep
            elif k == 'vsp' and cur is not None:
                cur['sp'], cur['trace'], cur['wtsp'] = f_[2], int(f_[3].split('=')[1]), f_[4] == 'wt=true'
            elif k == 'vtc' and cur is not None:
                cur['tcs'].append((f_[1], f_[2]))
            elif k == 'vpipe' and f_[1] == 'end' and cur is not None:
                if f_[3] == 'ok':
                    cur['end'], cur['path'], cur['pt'], cur['wtpt'] = 'ok', f_[4], f_[5], f_[6] == 'wt=true'
                    cur['wt'] = f_[7] == 'wtf=true'
                else:
                    cur['end'] = 'declined:' + f_[4]
                pipes.append(cur)
                last, cur = cur, None
            elif k == 'vgate':
                if last is not None and last['pt'] == f_[1] and last['gate'] == 'nogate':
                    last['gate'] = gate_class(line)
    def outcome(p):
        if p['end'] != 'ok':
            return p['end'] + (' (typed at a higher count)' if p['hi'] and not p['own'] else '')
        form = 'as-written' if p['path'] == 'h' else 'rewritten(' + p['path'] + ')'
        return form + ' ' + p['gate']
    print('totals', dict(counts), 'pipeline calls', len(pipes), 'distinct pipeline terms', len({p['h'] for p in pipes}))
    # one outcome per distinct term: the first in sort order, so a gated call's outcome goes before an ungated one's (nogate)
    by_h = collections.defaultdict(set)
    for p in pipes:
        by_h[p['h']].add((outcome(p), p['wt']))
    print('terms whose calls disagree', sum(1 for v in by_h.values() if len(v) > 1))
    pat = C(' | '.join(o + (' wt' if w else ' ill') for o, w in sorted(v)) for v in by_h.values() if len(v) > 1)
    for k, n in pat.most_common(12):
        print('', n, k, sep=TAB)
    term_out = {h: sorted(v)[0] for h, v in by_h.items()}
    print()
    print('== all pipeline terms by outcome (distinct terms; wt = well typed as the engine checks it, at the fragment arity, for a compiled term; at its own parameter count for a declined one)')
    print('typed at own count but not wt', sum(1 for p in {p['h']: p for p in pipes}.values() if p['own'] and not p['wt']), 'wt but not at own count', sum(1 for p in {p['h']: p for p in pipes}.values() if p['wt'] and not p['own']))
    t = C((o, wt) for o, wt in term_out.values())
    for (o, wt), n in sorted(t.items(), key=lambda x: -x[1]):
        print(n, 'wt' if wt else 'ill', o, sep=TAB)
    # T1: the as-written reading's first decline, per distinct term
    first = {}
    for (cp, e, why, info, stage, tries, pi, inside) in decl_rows:
        if pi is None or pi >= len(pipes):
            continue
        p = pipes[pi]
        if e == p['h'] and e not in first:
            first[e] = (why, info, cp)
    print()
    print('== T1: terms whose own reading declines, by cause, then outcome (distinct terms)')
    t1 = collections.defaultdict(C)
    for e, (why, info, cp) in first.items():
        o, wt = term_out[e]
        t1[why][(o, 'wt' if wt else 'ill')] += 1
    for why, c in sorted(t1.items(), key=lambda x: -sum(x[1].values())):
        tot = sum(c.values())
        inst = sum(n for (o, w), n in c.items() if o.endswith('Accepted') and w == 'wt')
        print(why, 'terms', tot, 'installable (Accepted and well typed)', inst, sep=TAB)
        for (o, w), n in sorted(c.items(), key=lambda x: -x[1]):
            print('', n, w, o, sep=TAB)
    # T2: every declined reading, by cause, own reading or an intermediate form, outcome of its pipeline call
    print()
    print('== T2: declined readings by cause (readings, distinct entries; of them with no pipeline call; of an intermediate form)')
    t2 = collections.defaultdict(lambda: [0, set(), 0, 0])
    for (cp, e, why, info, stage, tries, pi, inside) in decl_rows:
        r = t2[why]
        r[0] += 1
        r[1].add(e)
        if pi is None or pi >= len(pipes):
            r[2] += 1
        elif pipes[pi]['h'] != e:
            r[3] += 1
    for why, r in sorted(t2.items(), key=lambda x: -x[1][0]):
        print(why, r[0], len(r[1]), r[2], r[3], sep=TAB)
    # T3: own-name reads with the own name seeded as its closure
    print()
    print('== T3: var-self entries under the seeded reading (distinct entries), then by the outcome of the term when it is a pipeline term')
    t3 = C()
    t3o = collections.defaultdict(C)
    for e, (res, extra) in selfs.items():
        t3[res] += 1
        if e in term_out:
            o, wt = term_out[e]
            t3o[res][(o, 'wt' if wt else 'ill')] += 1
        else:
            t3o[res][('intermediate form', '-')] += 1
    for res, n in sorted(t3.items(), key=lambda x: -x[1]):
        print(n, res, sep=TAB)
        for (o, w), m in sorted(t3o[res].items(), key=lambda x: -x[1]):
            print('', m, w, o, sep=TAB)
    # T4: a Rec with no lambda under it
    print()
    print('== T4: failed peels (distinct entries) by what is under the Rec; then wt of the term and corpus')
    t4 = collections.defaultdict(lambda: [set(), C(), C()])
    for (cp, e, why, info, stage, tries, pi, inside) in decl_rows:
        if why in ('scan-peel', 'scan-lambda-peel', 'add-peel', 'oc-rec-chain0'):
            r = t4[(why, info)]
            if e not in r[0]:
                r[0].add(e)
                r[2][cp] += 1
                if e in term_out:
                    r[1][('wt' if term_out[e][1] else 'ill') + ' ' + term_out[e][0]] += 1
                else:
                    r[1]['not a pipeline term'] += 1
    for (why, info), r in sorted(t4.items(), key=lambda x: -len(x[1][0])):
        print(len(r[0]), why, info, dict(r[1]), dict(r[2]), sep=TAB)
    # T5: causes by corpus (distinct entries per corpus)
    print()
    print('== T5: distinct declined entries by cause and corpus')
    t5 = collections.defaultdict(lambda: collections.defaultdict(set))
    for (cp, e, why, *_r) in decl_rows:
        t5[why][cp].add(e)
    for why, d in sorted(t5.items()):
        print(why, {k: len(v) for k, v in sorted(d.items())}, sep=TAB)
    # T6: readings per pipeline call, by outcome path, for terms whose own reading declines on an under-applied Rec
    print()
    print('== T6: pipeline calls: readings and compile attempts per call, by first cause of the own reading')
    t6 = collections.defaultdict(lambda: [0, 0, 0])
    for p in pipes:
        why = first.get(p['h'], ('(own reading ok)',))[0]
        r = t6[(why, p['path'] or p['end'])]
        r[0] += 1
        r[1] += p['reads']
        r[2] += len(p['tcs'])
    for (why, path), r in sorted(t6.items()):
        print(why, path, 'calls', r[0], 'readings', r[1], 'attempts', r[2], sep=TAB)

    print()
    print('== T7: well-typed terms whose own reading declines and that are not Accepted: cause, corpus, outcome, attempts, declines inside the call')
    seen = set()
    for pi, p in enumerate(pipes):
        h = p['h']
        if h in seen or h not in first or not p['wt'] or term_out[h][0].endswith('Accepted'):
            continue
        seen.add(h)
        inside = [(r[2], r[1][:8]) for r in decl_rows if r[6] == pi and r[7]]
        print(first[h][0], p['corpus'], term_out[h][0], h[:8], 'sp=' + str(p['sp'])[:8] + ' trace=' + str(p['trace']), [(t[:8], r) for t, r in p['tcs']], inside, selfs.get(h, ''), sep=TAB)

main(sys.argv[1])
