# rc1_classes.py: RC1 follow-up spike. Classifies the census terms the installation gate declines ("calls form a cycle",
# "outside what the source reading takes") into shape classes derived from the gate's own conditions
# (crates/tatic/src/proof/gate.rs#build, #parse; crates/tatic/src/jit/compile.rs#build; crates/tatic-wasm/src/machine/statement.rs#call_cycle).
# It re-parses each census term, emulates the compiler's registry (compile.rs#build) and the gate's reading, and checks its
# own verdict, first failing position and cycle position against the census line. Usage (python -P, no stdin):
#   python -P rc1_classes.py <census dir> [--examples]
import sys, os, collections, threading, re

sys.setrecursionlimit(1_000_000)
threading.stack_size(64 * 1024 * 1024)

OPS = {'add', 'sub', 'mul', 'div', 'mod', 'lt', 'le', 'eq'}
CMP = {'lt', 'le', 'eq'}
RESERVED = OPS | {'lam', 'rec', 'if', 'let'}

# ---- term store: hash-consed nodes (ids), like TermStore ----
NODES = []
IDS = {}


def mk(*n):
    i = IDS.get(n)
    if i is None:
        i = len(NODES)
        NODES.append(n)
        IDS[n] = i
    return i


def tokenize(s):
    return re.findall(r'\(|\)|[^\s()]+', s)


def parse(text):
    toks = tokenize(text)
    pos = [0]

    def term(env):
        t = toks[pos[0]]
        pos[0] += 1
        if t != '(':
            if re.fullmatch(r'-?[0-9]+', t):
                return mk('lit', int(t))
            return mk('var', env[::-1].index(t))
        head = toks[pos[0]]
        if head == 'lam':
            pos[0] += 1
            ps = params()
            b = term(env + ps)
            for _ in ps:
                b = mk('abs', b)
            close()
            return b
        if head == 'rec':
            pos[0] += 1
            f = toks[pos[0]]
            pos[0] += 1
            ps = params()
            b = term(env + [f] + ps)
            for _ in ps:
                b = mk('abs', b)
            close()
            return mk('rec', b)
        if head == 'if':
            pos[0] += 1
            c = term(env)
            a = term(env)
            e = term(env)
            close()
            return mk('if', c, a, e)
        if head == 'let':
            pos[0] += 1
            assert toks[pos[0]] == '('
            pos[0] += 1
            x = toks[pos[0]]
            pos[0] += 1
            v = term(env)
            close()
            b = term(env + [x])
            close()
            return mk('app', mk('abs', b), v)
        if head in OPS:
            pos[0] += 1
            a = term(env)
            b = term(env)
            close()
            return mk('prim', head, a, b)
        f = term(env)
        args = []
        while toks[pos[0]] != ')':
            args.append(term(env))
        close()
        for a in args:
            f = mk('app', f, a)
        return f

    def params():
        assert toks[pos[0]] == '('
        pos[0] += 1
        ps = []
        while toks[pos[0]] != ')':
            ps.append(toks[pos[0]])
            pos[0] += 1
        pos[0] += 1
        return ps

    def close():
        assert toks[pos[0]] == ')', (toks[pos[0]], pos[0])
        pos[0] += 1

    r = term([])
    assert pos[0] == len(toks)
    return r


# ---- shape.rs ----
def peel_abs(h):
    k = 0
    while NODES[h][0] == 'abs':
        k += 1
        h = NODES[h][1]
    return k, h


def peel(h):
    n = NODES[h]
    if n[0] == 'rec':
        k, body = peel_abs(n[1])
        return (k, body, True) if k > 0 else None
    k, body = peel_abs(h)
    return (k, body, False)


def spine(h):
    args = []
    while NODES[h][0] == 'app':
        args.append(NODES[h][2])
        h = NODES[h][1]
    args.reverse()
    return h, args


def match_self_call(h, arity, self_idx):
    if self_idx is None:
        return None
    args = []
    cur = h
    for _ in range(arity):
        n = NODES[cur]
        if n[0] != 'app':
            return None
        args.append(n[2])
        cur = n[1]
    n = NODES[cur]
    if n[0] == 'var' and n[1] == self_idx:
        args.reverse()
        return args
    return None


def classify(h, arity, self_idx):
    a = match_self_call(h, arity, self_idx)
    if a is not None:
        return ('self', a)
    n = NODES[h]
    k = n[0]
    if k == 'if':
        return ('if', n[1], n[2], n[3])
    if k == 'app':
        root, args = spine(h)
        rn = NODES[root]
        if rn[0] == 'var':
            return ('varcall', rn[1], args)
        if rn[0] in ('abs', 'rec'):
            p = peel(root)
            if p and p[0] > 0:
                return ('combcall', root, p[0], args)
        return ('other',)
    if k == 'var':
        return ('var', n[1])
    if k == 'lit':
        return ('lit', n[1])
    if k == 'prim':
        return ('prim', n[1], n[2], n[3])
    return ('comb', k == 'rec')


def free_vars(body, own_arity, is_rec):
    found = set()

    def go(h, depth):
        n = NODES[h]
        k = n[0]
        if k == 'var':
            i = n[1]
            if i < depth:
                return
            rel = i - depth
            if rel < own_arity:
                return
            if is_rec and rel == own_arity:
                return
            found.add(rel - (own_arity + 1 if is_rec else own_arity))
        elif k == 'lit':
            pass
        elif k in ('abs', 'rec'):
            go(n[1], depth + 1)
        elif k == 'app':
            go(n[1], depth)
            go(n[2], depth)
        elif k == 'prim':
            go(n[2], depth)
            go(n[3], depth)
        elif k == 'if':
            go(n[1], depth)
            go(n[2], depth)
            go(n[3], depth)
    go(body, 0)
    return sorted(found)


# ---- compile.rs#build emulation: registry order, IR nodes ----
class NoCompile(Exception):
    pass


class Reg:
    def __init__(self):
        self.index = {}
        self.pending = []
        self.hashes = []
        self.arities = []

    def register(self, h):
        if h in self.index:
            return self.index[h]
        p = peel(h)
        if p is None or p[0] == 0:
            raise NoCompile('register')
        idx = len(self.hashes)
        self.index[h] = idx
        self.hashes.append(h)
        self.arities.append(p[0])
        self.pending.append(h)
        return idx


def build_fn(arity, body, is_rec, reg):
    self_idx = arity if is_rec else None

    def node(h):
        s = classify(h, arity, self_idx)
        t = s[0]
        if t == 'if':
            c = NODES[s[1]]
            if c[0] != 'prim' or c[1] not in CMP:
                raise NoCompile('cond')
            a, b, th, el = node(c[2]), node(c[3]), node(s[2]), node(s[3])
            return ('if', a, b, th, el)
        if t == 'self':
            return ('self', [node(x) for x in s[1]])
        if t == 'varcall':
            return ('unknown', ('read',), [node(x) for x in s[2]])
        if t == 'combcall':
            idx = reg.register(s[1])
            ra = reg.arities[idx]
            args = s[3]
            if len(args) == ra:
                return ('known', idx, [node(x) for x in args])
            if len(args) > ra:
                sat = ('known', idx, [node(x) for x in args[:ra]])
                return ('unknown', sat, [node(x) for x in args[ra:]])
            raise NoCompile('underapplication')
        if t == 'other':
            raise NoCompile('other')
        if t == 'var':
            return ('read',)
        if t == 'lit':
            return ('lit',)
        if t == 'prim':
            if s[1] in CMP:
                raise NoCompile('cmp value')
            return ('arith', s[1], node(s[2]), node(s[3]))
        if t == 'comb':
            return ('closure', reg.register(h))
        raise NoCompile(t)
    return node(body)


def nest(n):
    k = n[0]
    if k == 'if':
        return ('if',) + tuple(nest(x) for x in n[1:])
    if k == 'self':
        return ('self', [nest(x) for x in n[1]])
    if k == 'known':
        return ('known', n[1], [nest(x) for x in n[2]])
    if k == 'arith':
        return ('arith', n[1], nest(n[2]), nest(n[3]))
    if k == 'unknown':
        callee, args = nest(n[1]), [nest(x) for x in n[2]]
        for a in args:
            callee = ('unknown', callee, [a])
        return callee
    return n


def walk(n, f):
    f(n)
    k = n[0]
    if k == 'if':
        for x in n[1:]:
            walk(x, f)
    elif k in ('self',):
        for x in n[1]:
            walk(x, f)
    elif k == 'known':
        for x in n[2]:
            walk(x, f)
    elif k == 'arith':
        walk(n[2], f)
        walk(n[3], f)
    elif k == 'unknown':
        walk(n[1], f)
        for x in n[2]:
            walk(x, f)


def build(h):
    p = peel(h)
    if p is None:
        raise NoCompile('entry')
    arity, body, is_rec = p
    reg = Reg()
    entry = build_fn(arity, body, is_rec, reg)
    lifted = {}
    while reg.pending:
        hc = reg.pending.pop()
        idx = reg.index[hc]
        a, b, r = peel(hc)
        lifted[idx] = build_fn(a, b, r, reg)
    n = len(reg.hashes)
    funcs = [lifted[i] for i in range(n)] + [entry]
    bare = set()
    for f in funcs:
        walk(f, lambda x: bare.add(x[1]) if x[0] == 'closure' else None)
    unary = all(reg.arities[i] == 1 for i in bare)
    if unary:
        funcs = [nest(f) for f in funcs]
    return reg, funcs, bare, unary


# ---- gate.rs emulation ----
def closure_call_arities(h):
    p = peel(h)
    out = set()
    if not p:
        return out
    arity, body, is_rec = p
    self_idx = arity if is_rec else None
    seen = set()

    def w(x):
        if x in seen:
            return
        seen.add(x)
        s = classify(x, arity, self_idx)
        t = s[0]
        if t == 'self':
            kids = s[1]
        elif t == 'varcall':
            out.add(len(s[2]) + 1)
            kids = s[2]
        elif t == 'combcall':
            if len(s[3]) > s[2]:
                out.add(len(s[3]) - s[2] + 1)
            kids = s[3]
        elif t == 'if':
            kids = [s[1], s[2], s[3]]
        elif t == 'prim':
            kids = [s[2], s[3]]
        else:
            kids = []
        for k in kids:
            w(k)
    w(body)
    return out


def gate_reading(h):
    """Returns dict: reason ('outside'|'cycle'|'none'), position, constructs failing, plus module facts."""
    reg, funcs, bare, unary = build(h)
    n = len(reg.hashes)
    srcs = reg.hashes + [h]
    nested = unary  # all Pointer records have width 2  <=>  every bare combinator has arity 1
    widths_ptr = {i: 1 + reg.arities[i] for i in bare}
    arities = set(widths_ptr.values())
    for t in srcs:
        ks = closure_call_arities(t)
        if nested and ks:
            ks = {2}
        arities |= ks
    raw = [False]
    for f in funcs:
        walk(f, lambda x: raw.__setitem__(0, True) if (x[0] == 'arith' and x[1] == 'div') else None)
    raw = raw[0]
    fast = (not raw) and len(arities) <= 1
    facts = dict(n=n, nested=nested, fast=fast, raw=raw, widths=sorted(arities), bare=sorted(bare),
                 bare_arities=sorted({reg.arities[i] for i in bare}))
    # parse each position (entry last): first failing construct
    fails = {}
    for p, t in enumerate(srcs):
        pk = peel(t)
        arity, body, is_rec = pk
        self_idx = arity if is_rec else None
        bad = []

        def pr(x):
            s = classify(x, arity, self_idx)
            ty = s[0]
            if ty == 'if':
                c = NODES[s[1]]
                pr(c[2]); pr(c[3]); pr(s[2]); pr(s[3])
            elif ty == 'prim':
                if s[1] == 'div':
                    bad.append('div')
                pr(s[2]); pr(s[3])
            elif ty == 'self':
                for a in s[1]:
                    pr(a)
            elif ty == 'varcall':
                if not fast:
                    bad.append('closure call')
                for a in s[2]:
                    pr(a)
            elif ty == 'combcall':
                for a in s[3]:
                    pr(a)
                if len(s[3]) > s[2] and not fast:
                    bad.append('over-application')
            elif ty == 'comb':
                if not fast:
                    bad.append('closure value')
        pr(body)
        if bad:
            fails[p] = bad
    if fails:
        p = min(fails)
        return dict(reason='outside', pos=p, bad=fails[p], allbad=fails, **facts), reg, funcs
    # cycle
    dyn = {}
    for i in bare:
        dyn.setdefault(1 + reg.arities[i], []).append(i)
    for k in dyn:
        dyn[k].sort()
    edges = []
    for k, f in enumerate(funcs):
        es = set()

        def c(x):
            if x[0] == 'known':
                es.add(x[1])
            elif x[0] == 'unknown':
                es.update(dyn.get(len(x[2]) + 1, []))
        walk(f, c)
        es.discard(k)
        edges.append(sorted(es))
    state = [0] * len(funcs)

    def visit(k):
        state[k] = 1
        for j in edges[k]:
            if state[j] == 1:
                return j
            if state[j] == 0:
                r = visit(j)
                if r is not None:
                    return r
        state[k] = 2
        return None
    cyc = None
    for k in range(len(funcs)):
        if state[k] == 0:
            cyc = visit(k)
            if cyc is not None:
                break
    facts['edges'] = edges
    if cyc is not None:
        return dict(reason='cycle', pos=cyc, **facts), reg, funcs
    return dict(reason='none', pos=None, **facts), reg, funcs


def load(cdir):
    files = ['tests.tsv', 'benches-main.tsv', 'repl.tsv', 'ignored.tsv']
    seen = {}
    for f in files:
        for line in open(os.path.join(cdir, f), encoding='utf-8', errors='replace'):
            p = line.rstrip('\n').split('\t')
            if len(p) >= 7:
                seen.setdefault(p[0], []).append(p)
    return seen


def main():
    cdir = sys.argv[1]
    seen = load(cdir)
    rows = []
    for h, ps in seen.items():
        # one row per distinct (hash): prefer a NotCovered record
        nc = [p for p in ps if p[1] == 'NotCovered']
        p = nc[0] if nc else ps[0]
        rows.append(p)
    print('distinct hashes', len(rows))
    gate = collections.Counter(p[1] for p in rows)
    print('gate verdict (distinct hashes)', dict(gate))
    nc = [p for p in rows if p[1] == 'NotCovered']
    pv = lambda p: 'interpreted' if p[3] == 'none' else 'prover-only'
    print('declined', len(nc), 'prover-only', sum(pv(p) == 'prover-only' for p in nc), 'interpreted', sum(pv(p) == 'interpreted' for p in nc))
    rc = collections.Counter(re.sub(r'\d+', 'N', p[2]) for p in nc)
    print('reasons', dict(rc))
    out = []
    mism = []
    for p in nc:
        reason = p[2]
        if 'work budget' in reason:
            out.append((p, dict(reason='work'), None, None))
            continue
        h = parse(p[6])
        try:
            res, reg, funcs = gate_reading(h)
        except NoCompile as e:
            mism.append((p, 'nocompile ' + str(e)))
            continue
        m = re.search(r'position (\d+)', reason)
        cpos = int(m.group(1)) if m else None
        want = 'cycle' if 'cycle' in reason else 'outside'
        if res['reason'] != want or res['pos'] != cpos:
            mism.append((p, f"emulated {res['reason']} @ {res['pos']} census {want} @ {cpos}"))
        out.append((p, res, reg, funcs))
    print('emulation mismatches', len(mism))
    for p, m in mism[:20]:
        print('  MISMATCH', m, p[6][:200])
    return out, mism, pv


# ---- classes ----
from collections import deque


def shortest_cycle(edges):
    best = None
    for s0 in range(len(edges)):
        dist, prev, q, found = {s0: 0}, {}, deque([s0]), None
        while q and found is None:
            x = q.popleft()
            for y in edges[x]:
                if y == s0:
                    found = x
                    break
                if y not in dist:
                    dist[y] = dist[x] + 1
                    prev[y] = x
                    q.append(y)
        if found is not None:
            path = [found]
            while path[-1] != s0:
                path.append(prev[path[-1]])
            path.reverse()
            if best is None or len(path) < len(best):
                best = path
    return best


def static_targets(funcs):
    out = []
    for f in funcs:
        s = set()
        walk(f, lambda x: s.add(x[1]) if x[0] == 'known' else None)
        out.append(s)
    return out


MISMATCH = []
HIDDEN = collections.defaultdict(list)


def classify_term(p, text):
    """Class name for one declined census term (p: the census row)."""
    if 'work budget' in p[2]:
        return 'W   over the work budget (MAX_GATE_WORK)'
    h = parse(text)
    res, reg, funcs = gate_reading(h)
    # self-check against the census line: same reason, same position
    m = re.search(r'position (\d+)', p[2])
    want = 'cycle' if 'cycle' in p[2] else 'outside'
    if res['reason'] != want or res['pos'] != int(m.group(1)):
        MISMATCH.append(text)
    if res['reason'] == 'outside':
        # would a cycle sit behind it? (the dynamic graph of the same module, as call_cycle builds it)
        dyn = {}
        for i in res['bare']:
            dyn.setdefault(1 + reg.arities[i], []).append(i)
        edges = []
        for k, f in enumerate(funcs):
            es = set()
            def c(x, es=es):
                if x[0] == 'known':
                    es.add(x[1])
                elif x[0] == 'unknown':
                    es.update(dyn.get(len(x[2]) + 1, []))
            walk(f, c)
            es.discard(k)
            edges.append(sorted(es))
        HIDDEN[('div' if '(div ' in text else 'mixed')].append(shortest_cycle(edges) is not None)
        if '(div ' in text:
            return 'O1  outside: a `div` (no table row; Raw line)'
        return 'O2  outside: closure widths {2,3} in one flat module (not `fast`)'
    bare = set(res['bare'])
    cyc = shortest_cycle(res['edges'])
    st = static_targets(funcs)
    kinds = ''.join(sorted(('P' if k in bare else 'D') for k in cyc))
    if len(cyc) == 2 and kinds == 'PP':
        return 'C1  cycle: two closure values each call a closure (shortest cycle P-P)'
    if len(cyc) == 2 and kinds == 'DP':
        return 'C2  cycle: a closure value and a known-called combinator that calls a closure (P-D)'
    return f'C3  cycle: longer ({len(cyc)} nodes {kinds})'


def main2():
    seen = load(sys.argv[1])
    rows = []
    for h, ps in seen.items():
        nc = [p for p in ps if p[1] == 'NotCovered']
        if nc:
            rows.append(nc[0])
    ex = '--examples' in sys.argv
    byc = collections.defaultdict(list)
    bad = 0
    for p in rows:
        try:
            c = classify_term(p, p[6])
        except NoCompile:
            c = 'X   emulator could not compile (bug)'
            bad += 1
        byc[c].append(p)
    sub = lambda p: 'interpreted' if p[3] == 'none' else ('closure_expr' if p[3] == 'prove_closure_expr' else 'tail_recursive')
    tot = 0
    tp = ti = 0
    for c in sorted(byc):
        items = byc[c]
        k = collections.Counter(sub(p) for p in items)
        po = k['closure_expr'] + k['tail_recursive']
        tp += po
        ti += k['interpreted']
        print(f"{c}: {len(items)}  prover-only {po} (closure_expr {k['closure_expr']}, tail_recursive {k['tail_recursive']})  interpreted {k['interpreted']}")
        tot += len(items)
        if ex:
            for p in sorted(items, key=lambda x: len(x[6]))[:3]:
                print('     ', len(p[6]), p[6][:400])
    print('emulation vs census (reason, position) mismatches:', len(MISMATCH))
    print('outside terms with a call cycle behind the first verdict:', {k: sum(v) for k, v in HIDDEN.items()}, 'of', {k: len(v) for k, v in HIDDEN.items()})
    print('total', tot, 'prover-only', tp, 'interpreted', ti, 'emulator failures', bad)
    # the cross-check: emulation vs census reason and position (see main in the first version): reasons per class
    # tests.tsv-only totals, the plan's 961
    tonly = set()
    for line in open(os.path.join(sys.argv[1], 'tests.tsv'), encoding='utf-8', errors='replace'):
        q = line.rstrip(chr(10)).split(chr(9))
        if len(q) >= 7 and q[1] == 'NotCovered':
            tonly.add(q[0])
    print('tests.tsv-only subset:', len(tonly))
    c2 = collections.Counter()
    for c, items in byc.items():
        for p in items:
            if p[0] in tonly:
                c2[c.split()[0]] += 1
    print(dict(sorted(c2.items())))


if __name__ == '__main__':
    t = threading.Thread(target=main2)
    t.start()
    t.join()
