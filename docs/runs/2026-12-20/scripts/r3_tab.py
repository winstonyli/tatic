"""r3 steps 5-6: reads the three arms' shard outputs (r3_run.sh: <dir>/arm_<a|b|c>_<shard>.txt) and the term list, writes the
per-term table (r3_wrap.tsv) and prints the counts. Usage: python -P r3_tab.py <arm dir> <r3_terms.tsv> <r3_wrap.tsv> < /dev/null"""
import sys, io, re, glob, collections

TAB = chr(9)
C = collections.Counter


def load(d, arm):
    out = {}
    for f in sorted(glob.glob(d + '/arm_' + arm + '_?.txt')):
        for raw in io.open(f, encoding='utf-8', errors='replace'):
            raw = raw.rstrip('\n').rstrip('\r')
            if raw.startswith('SPIKE ') and TAB in raw:
                p = raw.split(TAB)
                k = int(p[0].split()[1])
                line = p[2]
                m = re.search(r' \{log=(.*)\}$', line)
                log = m.group(1) if m else ''
                if m:
                    line = line[:m.start()]
                out[k] = (line, log)
    return out


def outcome(line):
    if line.startswith('Accepted'):
        if 'EVAL-DISAGREES' in line:
            return 'Accepted', 'DISAGREE: ' + line
        if 'BOTH-DIVERGE' in line:
            m = re.search(r'diverges at (\d+) of (\d+)', line)
            c = re.search(r'confirmed diverging in a child: (\d+)', line)
            return 'Accepted', 'agree; wasm and eval both diverge/trap at %s of %s points (child-confirmed %s), the rest equal' % (m.group(1), m.group(2), c.group(1))
        m = re.search(r'eval-equal\((\d+)\)', line)
        return 'Accepted', 'equal at %s of %s points' % (m.group(1), m.group(1)) if m else line
    if line.startswith('NotCovered'):
        return 'NotCovered:' + re.sub(r' \[.*', '', line[len('NotCovered:'):]).strip(), ''
    if line.startswith('Rejected'):
        return 'Rejected:' + line.split(':')[1], ''
    if line.startswith('declined-by-compiler'):
        return 'declined:' + line.split(':', 1)[1].strip(), ''
    return line[:60], ''


def main(d, terms, outp):
    rows = [l.rstrip('\n').split(TAB) for l in io.open(terms, encoding='utf-8')]
    A, B, Cc = load(d, 'a'), load(d, 'b'), load(d, 'c')
    out = [TAB.join(['k', 'hash', 'arity', 'source', 'a_wrap_off', 'b_wrap_on', 'c_wrap_on_mut1', 'b_route', 'b_eval', 'b_selfref', 'b_log'])]
    cnt = {x: C() for x in 'abc'}
    ev = C()
    for k, (h, src) in enumerate(rows):
        r = []
        for name, T in (('a', A), ('b', B), ('c', Cc)):
            line, log = T.get(k, ('MISSING', ''))
            o, e = outcome(line)
            cnt[name][o.split(':')[0] if o.startswith(('Rejected', 'declined')) else o] += 1
            r.append((o, e, line, log))
        ar = len(re.match(r'\(rec \S+ \(([^)]*)\)', src).group(1).split())
        lb, logb = B.get(k, ('', ''))[0], B.get(k, ('', ''))[1]
        route = 'wrapped-as-is' if 'compiled-as-is' in logb else 'wrapped+compile_expanded' if 'compiled-via-expanded' in logb else 'ETA-CHECK-FAILED' if 'ETA-CHECK-FAILED' in logb else 'not compiled'
        if route.startswith('wrapped') and '[spec]' in logb:
            route += ' (on specialised base)'
        sr = re.search(r'selfref=(\w+)', lb)
        if r[1][0] == 'Accepted':
            ev[r[1][1].split(';')[0].split(' at ')[0]] += 1
        out.append(TAB.join([str(k), h, str(ar), src, r[0][0], r[1][0], r[2][0], route, r[1][1], sr.group(1) if sr else '', logb]))
    with io.open(outp, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(out) + '\n')
    for n in 'abc':
        print('arm', n, dict(cnt[n]))
    print('b eval', dict(ev))
    # step 5 classification of what b leaves
    left = C()
    for k in range(len(rows)):
        line, log = B.get(k, ('', ''))
        if line.startswith('Accepted'):
            continue
        whys = re.findall(r'build:([^|]*)', log)
        left[(outcome(line)[0], whys[-1] if whys else '-', 'asis:' + re.search(r'as-is-declined-(\w+)', log).group(1) if 'as-is-declined' in log else '')] += 1
    print('b not Accepted: (outcome, last build decline, as-is result)')
    for k, v in sorted(left.items(), key=lambda x: -x[1]):
        print(v, k)
    dis = [k for k in range(len(rows)) if 'DISAGREE' in outcome(B.get(k, ('', ''))[0])[1] or 'DISAGREE' in outcome(Cc.get(k, ('', ''))[0])[1]]
    print('disagreeing terms (b or c):', dis)
    # c vs b on accepted
    acc_b = {k for k in range(len(rows)) if B.get(k, ('',))[0].startswith('Accepted')}
    print('c on b-Accepted:', dict(C(outcome(Cc[k][0])[0] for k in acc_b)))


main(*sys.argv[1:4])
