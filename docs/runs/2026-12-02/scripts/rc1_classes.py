# rc1_classes.py: RC1 follow-up spike. Classifies the census terms the installation gate declines ("calls form a cycle",
# "outside what the source reading takes") into shape classes derived from the gate's own conditions
# (crates/tatic/src/proof/gate.rs#build, #parse; crates/tatic/src/jit/compile.rs#build; crates/tatic-wasm/src/machine/statement.rs#call_cycle).
# It re-parses each census term, emulates the compiler's registry (compile.rs#build) and the gate's reading, and checks its
# own verdict, first failing position and cycle position against the census line. Usage (python -P, no stdin):
#   python -P rc1_classes.py <census dir> [--examples]
#   python -P rc1_classes.py <census dir> --narrow [--unshared] [--entry-top] [--examples]
# --narrow (RC1's flow spike) rebuilds each cyclic term's IR with its reads and environments (build_ir, checked equal to the
# emulator's build), and redoes the cycle check with each CallIndirect's edges narrowed to the closures that can reach its callee,
# under two analyses over closure identities: flow_sets (monovariant 0-CFA) and flow_sets_ctx (1-CFA on known calls); their rules
# are in the docstrings. Per class (C1, C2, C3, O2c = the O2 terms whose full dynamic graph cycles) it prints how many terms
# become acyclic, stay cyclic or needed the fallback (TOP: any closure of the width), the shortest-cycle shapes that remain, and
# soundness evidence: each term is run on small int arguments (run_ir on the IR, cross-checked against run_src on the source) and
# every indirect call's callee must lie in its narrowed set; a run that re-enters a position still on the call stack is a real
# cycle and must stay cyclic. --unshared gives every occurrence of a lambda value its own position (the real registry shares one
# per hash-consed term). --entry-top lets the entry's parameters hold any closure (default: ints, as the host passes). The
# default mode's output is unchanged by the --narrow code. Usage (python -P, no stdin).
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


# ---- --narrow: the cycle check with an indirect call's edges narrowed by value flow ----
# The IR below mirrors compile.rs#build_node with the reads and environments kept (the emulator above drops them):
#   ('lit',) ('read','param',i) ('read','env',k) ('arith',op,a,b) ('if',cmp,a,b,then,els) ('self',[args])
#   ('known',f,[reads],[args]) ('unknown',callee,[args]) ('make',f,[reads])
# A read is ('read','param'|'env',i); a call's env is a list of reads.
class Reg2(Reg):
    """The registry with each combinator's captures. unshared=True gives every occurrence of a lambda value its own position
    (the real registry shares one position per hash-consed term); pending holds (hash, position) pairs."""
    def __init__(self, unshared=False):
        Reg.__init__(self)
        self.captures = []
        self.unshared = unshared

    def register(self, h):
        if not self.unshared and h in self.index:
            return self.index[h]
        p = peel(h)
        if p is None or p[0] == 0:
            raise NoCompile('register')
        idx = len(self.hashes)
        if not self.unshared:
            self.index[h] = idx
        self.hashes.append(h)
        self.arities.append(p[0])
        self.captures.append(free_vars(p[1], p[0], p[2]))
        self.pending.append((h, idx))
        return idx


def build_ir(h, unshared=False):
    p = peel(h)
    if p is None:
        raise NoCompile('entry')
    reg = Reg2(unshared)

    def fn(arity, body, is_rec, caps):
        self_idx = arity if is_rec else None

        def rd(v):
            if v < arity:
                return ('read', 'param', arity - 1 - v)
            base = arity + 1 if is_rec else arity
            if v < base:
                raise NoCompile('self as value')
            rel = v - base
            if rel not in caps:
                raise NoCompile('capture')
            return ('read', 'env', caps.index(rel))

        def node(x):
            s = classify(x, arity, self_idx)
            t = s[0]
            if t == 'if':
                c = NODES[s[1]]
                if c[0] != 'prim' or c[1] not in CMP:
                    raise NoCompile('cond')
                return ('if', c[1], node(c[2]), node(c[3]), node(s[2]), node(s[3]))
            if t == 'self':
                return ('self', [node(a) for a in s[1]])
            if t == 'varcall':
                return ('unknown', rd(s[1]), [node(a) for a in s[2]])
            if t == 'combcall':
                idx = reg.register(s[1])
                ra = reg.arities[idx]
                env = [rd_cap(c) for c in reg.captures[idx]]
                args = s[3]
                if len(args) == ra:
                    return ('known', idx, env, [node(a) for a in args])
                if len(args) > ra:
                    return ('unknown', ('known', idx, env, [node(a) for a in args[:ra]]), [node(a) for a in args[ra:]])
                raise NoCompile('underapplication')
            if t == 'other':
                raise NoCompile('other')
            if t == 'var':
                return rd(s[1])
            if t == 'lit':
                return ('lit', s[1])
            if t == 'prim':
                if s[1] in CMP:
                    raise NoCompile('cmp value')
                return ('arith', s[1], node(s[2]), node(s[3]))
            if t == 'comb':
                idx = reg.register(x)
                return ('make', idx, [rd_cap(c) for c in reg.captures[idx]])
            raise NoCompile(t)

        def rd_cap(rel):
            # build_env: a capture `rel` of the callee is a variable of THIS scope (build_read on the absolute index)
            return rd(rel)
        return node(body)

    arity, body, is_rec = p
    entry = fn(arity, body, is_rec, [])
    lifted = {}
    while reg.pending:
        hc, idx = reg.pending.pop()
        a, b, r = peel(hc)
        lifted[idx] = fn(a, b, r, reg.captures[idx])
    n = len(reg.hashes)
    funcs = [lifted[i] for i in range(n)] + [entry]
    bare = set()
    for f in funcs:
        walk_ir(f, lambda x: bare.add(x[1]) if x[0] == 'make' else None)
    unary = all(reg.arities[i] == 1 for i in bare)
    if unary:
        funcs = [nest_ir(f) for f in funcs]
    return reg, funcs, bare, unary, arity


def ir_kids(n):
    k = n[0]
    if k == 'if':
        return [n[2], n[3], n[4], n[5]]
    if k == 'self':
        return n[1]
    if k == 'known':
        return n[3]
    if k == 'arith':
        return [n[2], n[3]]
    if k == 'unknown':
        return [n[1]] + n[2]
    return []


def walk_ir(n, f):
    f(n)
    for c in ir_kids(n):
        walk_ir(c, f)


def nest_ir(n):
    k = n[0]
    if k == 'if':
        return ('if', n[1], nest_ir(n[2]), nest_ir(n[3]), nest_ir(n[4]), nest_ir(n[5]))
    if k == 'self':
        return ('self', [nest_ir(x) for x in n[1]])
    if k == 'known':
        return ('known', n[1], n[2], [nest_ir(x) for x in n[3]])
    if k == 'arith':
        return ('arith', n[1], nest_ir(n[2]), nest_ir(n[3]))
    if k == 'unknown':
        callee = nest_ir(n[1])
        for a in n[2]:
            callee = ('unknown', callee, [nest_ir(a)])
        return callee
    return n


def strip_ir(n):
    """The IR as the emulator's `funcs` node shapes (reads and environments dropped), to check the two builds agree."""
    k = n[0]
    if k == 'if':
        return ('if', strip_ir(n[2]), strip_ir(n[3]), strip_ir(n[4]), strip_ir(n[5]))
    if k == 'self':
        return ('self', [strip_ir(x) for x in n[1]])
    if k == 'known':
        return ('known', n[1], [strip_ir(x) for x in n[3]])
    if k == 'arith':
        return ('arith', n[1], strip_ir(n[2]), strip_ir(n[3]))
    if k == 'unknown':
        return ('unknown', strip_ir(n[1]), [strip_ir(x) for x in n[2]])
    if k == 'make':
        return ('closure', n[1])
    if k == 'read':
        return ('read',)
    if k == 'lit':
        return ('lit',)
    return n


TOP = -1  # "any closure": the fallback value


def flow_sets(funcs, arities, bare, entry_arity, entry_top):
    """0-CFA over the IR. Returns {id(call node): (set of callee positions, used fallback)} for every `unknown` call.
    Values: sets of bare combinator positions (a closure made by that `make`), or TOP. Ints carry nothing.
    Rules (each a sound over-approximation of a run-time movement of a closure pointer, see the report):
      make f env      -> value {f}; each env read flows into E[f][k]
      known f env args-> each arg flows into P[f][i], each env read into E[f][k]; value R[f]
      self args       -> each arg flows into P[fi][i]; value R[fi]
      unknown c args  -> S = value(c); targets = {g in S : g bare, 1 + arity(g) == len(args) + 1} (all of the dynamic set
                         of that width if TOP in S); each arg flows into P[g][i]; value = union of R[g]
      if              -> union of the two branches; a function's body value flows into its R
      read param/env  -> P[fi][i] / E[fi][k];   lit, arith -> {} (ints)
    The entry's parameters start as {} (the host passes ints), or {TOP} with entry_top."""
    n = len(funcs) - 1
    ar = list(arities) + [entry_arity]
    dyn = {}
    for i in bare:
        dyn.setdefault(1 + arities[i], set()).add(i)
    P = {(f, i): set() for f in range(n + 1) for i in range(ar[f])}
    E = {}
    R = [set() for _ in range(n + 1)]
    sites = {}
    if entry_top:
        for i in range(entry_arity):
            P[(n, i)].add(TOP)
    changed = [True]

    def add(dst, src):
        if not src <= dst:
            dst |= src
            changed[0] = True

    def envslot(f, k):
        return E.setdefault((f, k), set())

    def ev(fi, x):
        k = x[0]
        if k == 'lit':
            return set()
        if k == 'read':
            return set(P[(fi, x[2])] if x[1] == 'param' else envslot(fi, x[2]))
        if k == 'arith':
            ev(fi, x[2]); ev(fi, x[3])
            return set()
        if k == 'if':
            ev(fi, x[2]); ev(fi, x[3])
            return ev(fi, x[4]) | ev(fi, x[5])
        if k == 'self':
            for i, a in enumerate(x[1]):
                add(P[(fi, i)], ev(fi, a))
            return set(R[fi])
        if k == 'known':
            f = x[1]
            for i, a in enumerate(x[3]):
                add(P[(f, i)], ev(fi, a))
            for j, r in enumerate(x[2]):
                add(envslot(f, j), ev(fi, r))
            return set(R[f])
        if k == 'make':
            f = x[1]
            for j, r in enumerate(x[2]):
                add(envslot(f, j), ev(fi, r))
            return {f}
        if k == 'unknown':
            s = ev(fi, x[1])
            avs = [ev(fi, a) for a in x[2]]
            w = len(x[2]) + 1
            fb = TOP in s
            tg = set(dyn.get(w, set())) if fb else {g for g in s if g in bare and 1 + arities[g] == w}
            if fb:
                tg |= {g for g in s if g != TOP and g in bare and 1 + arities[g] == w}
            old = sites.get(id(x))
            sites[id(x)] = (tg, fb)
            if old != sites[id(x)]:
                changed[0] = True
            res = set()
            for g in tg:
                for i, av in enumerate(avs):
                    add(P[(g, i)], av)
                res |= R[g]
            return res
        raise AssertionError(k)

    while changed[0]:
        changed[0] = False
        for fi, f in enumerate(funcs):
            add(R[fi], ev(fi, f))
    return sites


def narrow_edges(funcs, bare, sites, narrowed):
    """Per position: {target: 'k' (a static Call) or 'i' (only through a CallIndirect)}. narrowed False = the gate's dynamic sets."""
    dyn = {}
    for i in bare:
        dyn.setdefault(1 + RA[0][i], set()).add(i)
    out = []
    for k, f in enumerate(funcs):
        es = {}

        def c(x):
            if x[0] == 'known':
                es[x[1]] = 'k'
            elif x[0] == 'unknown':
                tg = sites[id(x)][0] if narrowed else dyn.get(len(x[2]) + 1, set())
                for g in tg:
                    es.setdefault(g, 'i')
        walk_ir(f, c)
        es.pop(k, None)
        out.append(es)
    return out


RA = [None]


def cycle_with_labels(edges, kinds):
    """The shortest cycle (BFS from every node) as a shape string, e.g. 'P0 -i-> P1 -i-> P0', or None."""
    e2 = [sorted(e) for e in edges]
    cyc = shortest_cycle(e2)
    if cyc is None:
        return None
    parts = []
    for a, b in zip(cyc, cyc[1:] + cyc[:1]):
        parts.append(f"{kinds(a)}{a} -{edges[a][b]}->")
    return ' '.join(parts) + f" {kinds(cyc[0])}{cyc[0]}"


def narrow_edges_ctx(funcs, bare, sites, reached):
    """narrow_edges for the context analysis: a position's edges are the union over its reached instances (known targets from every
    reached instance, indirect targets from the site sets, which are already unions over instances)."""
    out = []
    live = {f for f, _ in reached}
    for k, f in enumerate(funcs):
        es = {}
        if k in live:
            def c(x):
                if x[0] == 'known':
                    es[x[1]] = 'k'
                elif x[0] == 'unknown':
                    for g in sites.get(id(x), (set(), False))[0]:
                        es.setdefault(g, 'i')
            walk_ir(f, c)
        es.pop(k, None)
        out.append(es)
    return out


def flow_sets_ctx(funcs, arities, bare, entry_arity, entry_top):
    """The same analysis with one level of call-site context (1-CFA on CallKnown): a combinator called by a `known` node runs as
    its own instance (f, id(node)), so a shared helper such as the identity a `let` lowers to keeps its call sites apart.
    A closure made in an instance with context c is named (g, c); its body is the instance (g, c) (its parameters, environment
    slots and return are its own). A self call stays in the instance. TOP (entry_top) targets every closure name of the width
    made so far, plus (g, 'T') instances of every position of the width. Returns {id(unknown node): (set of positions, fallback)}."""
    n = len(funcs) - 1
    ar = list(arities) + [entry_arity]
    dyn = {}
    for i in bare:
        dyn.setdefault(1 + arities[i], set()).add(i)
    P, E, R = {}, {}, {}
    reached = set()
    names = set()  # every closure name (g, c) made so far
    sites = {}
    changed = [True]

    def slot(d, key):
        return d.setdefault(key, set())

    def add(dst, src):
        if not src <= dst:
            dst |= src
            changed[0] = True

    def reach(inst):
        if inst not in reached:
            reached.add(inst)
            changed[0] = True

    def ev(inst, x):
        fi = inst[0]
        k = x[0]
        if k == 'lit':
            return set()
        if k == 'read':
            return set(slot(P, (inst, x[2])) if x[1] == 'param' else slot(E, (inst, x[2])))
        if k == 'arith':
            ev(inst, x[2]); ev(inst, x[3])
            return set()
        if k == 'if':
            ev(inst, x[2]); ev(inst, x[3])
            return ev(inst, x[4]) | ev(inst, x[5])
        if k == 'self':
            for i, a in enumerate(x[1]):
                add(slot(P, (inst, i)), ev(inst, a))
            return set(slot(R, inst))
        if k == 'known':
            callee = (x[1], id(x))
            reach(callee)
            for i, a in enumerate(x[3]):
                add(slot(P, (callee, i)), ev(inst, a))
            for j, r in enumerate(x[2]):
                add(slot(E, (callee, j)), ev(inst, r))
            return set(slot(R, callee))
        if k == 'make':
            name = (x[1], inst[1])
            if name not in names:
                names.add(name)
                changed[0] = True
            for j, r in enumerate(x[2]):
                add(slot(E, (name, j)), ev(inst, r))
            return {name}
        if k == 'unknown':
            s = ev(inst, x[1])
            avs = [ev(inst, a) for a in x[2]]
            w = len(x[2]) + 1
            fb = TOP in s
            tg = {t for t in s if t != TOP and t[0] in bare and 1 + arities[t[0]] == w}
            if fb:
                tg |= {t for t in names if t[0] in bare and 1 + arities[t[0]] == w}
                tg |= {(g, 'T') for g in dyn.get(w, ())}
            old = sites.get(id(x), (set(), False))
            new = (old[0] | {t[0] for t in tg}, old[1] or fb)
            if new != old:
                sites[id(x)] = new
                changed[0] = True
            res = set()
            for t in tg:
                reach(t)
                for i, av in enumerate(avs):
                    add(slot(P, (t, i)), av)
                res |= slot(R, t)
            return res
        raise AssertionError(k)

    reach((n, None))
    if entry_top:
        for i in range(entry_arity):
            slot(P, ((n, None), i)).add(TOP)
    while changed[0]:
        changed[0] = False
        for inst in list(reached):
            add(slot(R, inst), ev(inst, funcs[inst[0]]))
    return sites, reached


# ---- the run-time evaluators (soundness evidence) ----
class Stuck(Exception):
    pass


class Fuel(Exception):
    pass


def i64(v):
    v &= (1 << 64) - 1
    return v - (1 << 64) if v >> 63 else v


def prim(op, a, b):
    if not (isinstance(a, int) and isinstance(b, int)):
        raise Stuck('prim on a closure')
    if op == 'add':
        return i64(a + b)
    if op == 'sub':
        return i64(a - b)
    if op == 'mul':
        return i64(a * b)
    if op in ('div', 'mod'):
        if b == 0:
            return 0
        q = abs(a) // abs(b)
        q = q if (a < 0) == (b < 0) else -q
        return i64(q if op == 'div' else a - b * q)
    return 1 if {'lt': a < b, 'le': a <= b, 'eq': a == b}[op] else 0


FUEL = 40000


def run_ir(funcs, arities, entry_arity, args, seen, edges_seen, rec_seen):
    """Evaluates the IR module on int arguments. Records, for each `unknown` node (by id), every callee position seen, and
    the observed call edges (caller position, callee position), and in rec_seen every call that re-enters a position other than
    the caller while it is still on the call stack (a real run-time call cycle through two or more positions; a tail self-call
    is not one). Raises Stuck / Fuel; what was seen before stays recorded."""
    n = len(funcs) - 1
    fuel = [FUEL]
    stack = []

    def call(fi, params, env):
        if stack and fi != stack[-1] and fi in stack:
            rec_seen.add(tuple(stack[stack.index(fi):]) + (fi,))
        stack.append(fi)
        try:
            return ev(fi, funcs[fi], params, env)
        finally:
            stack.pop()

    def ev(fi, x, ps, env):
        fuel[0] -= 1
        if fuel[0] < 0:
            raise Fuel()
        k = x[0]
        if k == 'lit':
            return x[1]
        if k == 'read':
            return ps[x[2]] if x[1] == 'param' else env[x[2]]
        if k == 'arith':
            return prim(x[1], ev(fi, x[2], ps, env), ev(fi, x[3], ps, env))
        if k == 'if':
            c = prim(x[1], ev(fi, x[2], ps, env), ev(fi, x[3], ps, env))
            return ev(fi, x[4] if c else x[5], ps, env)
        if k == 'self':
            return call(fi, [ev(fi, a, ps, env) for a in x[1]], env)
        if k == 'known':
            av = [ev(fi, a, ps, env) for a in x[3]]
            edges_seen.add((fi, x[1]))
            return call(x[1], av, tuple(ev(fi, r, ps, env) for r in x[2]))
        if k == 'make':
            return ('clo', x[1], tuple(ev(fi, r, ps, env) for r in x[2]))
        if k == 'unknown':
            cv = ev(fi, x[1], ps, env)
            av = [ev(fi, a, ps, env) for a in x[2]]
            if not (isinstance(cv, tuple) and cv[0] == 'clo'):
                raise Stuck('call of an int')
            g = cv[1]
            if len(av) != arities[g]:
                raise Stuck('width trap')
            seen.setdefault(id(x), set()).add(g)
            edges_seen.add((fi, g))
            return call(g, av, cv[2])
        raise AssertionError(k)

    return call(n, list(args), ())


def run_src(h, args):
    """Call-by-value evaluation of the source term applied to int args (curried closures); independent of the IR."""
    fuel = [FUEL * 4]

    def ev(t, env):
        fuel[0] -= 1
        if fuel[0] < 0:
            raise Fuel()
        n = NODES[t]
        k = n[0]
        if k == 'lit':
            return n[1]
        if k == 'var':
            return env[-1 - n[1]]
        if k == 'abs':
            return ('c', t, env)
        if k == 'rec':
            e = list(env) + [None]
            c = ('c', n[1], e)
            e[-1] = c
            return c
        if k == 'prim':
            return prim(n[1], ev(n[2], env), ev(n[3], env))
        if k == 'if':
            c = ev(n[1], env)
            if not isinstance(c, int):
                raise Stuck('if on a closure')
            return ev(n[2] if c else n[3], env)
        if k == 'app':
            f = ev(n[1], env)
            a = ev(n[2], env)
            if not (isinstance(f, tuple) and f[0] == 'c'):
                raise Stuck('call of an int')
            body = NODES[f[1]][1]
            e2 = list(f[2]) + [a]
            if NODES[body][0] == 'abs':
                return ('c', body, e2)
            return ev(body, e2)
        raise AssertionError(k)
    v = ev(h, [])
    for a in args:
        if not (isinstance(v, tuple) and v[0] == 'c'):
            raise Stuck('call of an int')
        body = NODES[v[1]][1]
        e2 = list(v[2]) + [a]
        v = ('c', body, e2) if NODES[body][0] == 'abs' else ev(body, e2)
    return v


def arg_tuples(arity):
    pool = [0, 1, 2, 3, 5, -1, 7]
    out, s = [], 12345 + arity
    for _ in range(8):
        t = []
        for _ in range(arity):
            s = (s * 1103515245 + 12345) & 0x7fffffff
            t.append(pool[(s >> 8) % len(pool)])
        if t not in out:
            out.append(t)
    return out


ANALYSES = ('full', '0cfa', '1cfa')
DESC = {'full': "no narrowing (the gate's dynamic sets)", '0cfa': 'monovariant 0-CFA (flow_sets)', '1cfa': '1-CFA on known calls (flow_sets_ctx)'}


def main3():
    cdir = sys.argv[1]
    entry_top = '--entry-top' in sys.argv
    unshared = '--unshared' in sys.argv
    ex = '--examples' in sys.argv
    seen = load(cdir)
    rows = []
    for h, ps in seen.items():
        nc = [p for p in ps if p[1] == 'NotCovered']
        if nc:
            rows.append(nc[0])
    results = {a: collections.defaultdict(list) for a in ANALYSES}  # analysis -> class -> [(row, outcome, info)]
    soundness = {a: dict(terms=0, sites=0, obs=0, viol=0) for a in ANALYSES if a != 'full'}
    runs = dict(runs=0, stuck=0, fuel=0, src_checked=0, src_mismatch=0)
    viol_list = []
    sizes = []  # (positions shared, positions unshared) per term, --unshared only
    for p in rows:
        if 'work budget' in p[2]:
            continue
        text = p[6]
        cl = classify_term(p, text).split()[0]
        if cl == 'O1':
            continue
        h = parse(text)
        res, reg0, funcs0 = gate_reading(h)
        reg, funcs, bare, unary, entry_arity = build_ir(h)
        assert reg.hashes == reg0.hashes and [strip_ir(f) for f in funcs] == funcs0, 'IR build differs from the emulator'
        arities = reg.arities
        RA[0] = arities
        n = len(funcs) - 1
        kinds = lambda a: 'E' if a == n else ('P' if a in bare else 'D')
        full = narrow_edges(funcs, bare, None, False)
        full_cyc = cycle_with_labels(full, kinds)
        gate_full = full
        if cl == 'O2':
            if full_cyc is None:
                for a in ANALYSES:
                    results[a]['O2 acyclic already'].append((p, 'acyclic-already', None))
                continue
            cl = 'O2c'
        else:
            assert full_cyc is not None, 'cycle class without a cycle in the rebuilt graph'
            assert [sorted(e) for e in full] == res['edges'], 'rebuilt graph differs'
        if unshared:
            # the same term with a position per occurrence of a lambda value; the class above is still the shared module's
            sizes.append((len(funcs), None))
            reg, funcs, bare, unary, entry_arity = build_ir(h, True)
            sizes[-1] = (sizes[-1][0], len(funcs))
            arities = reg.arities
            RA[0] = arities
            n = len(funcs) - 1
            full = narrow_edges(funcs, bare, None, False)
            full_cyc = cycle_with_labels(full, kinds)
        # the run-time evidence: one set of runs, checked against each analysis below
        obs, eseen, rseen = {}, set(), set()
        for args in arg_tuples(entry_arity):
            runs['runs'] += 1
            try:
                v_ir = run_ir(funcs, arities, entry_arity, args, obs, eseen, rseen)
            except (Stuck, Fuel) as e:
                runs['stuck' if isinstance(e, Stuck) else 'fuel'] += 1
                continue
            if isinstance(v_ir, int):
                runs['src_checked'] += 1
                try:
                    if run_src(h, args) != v_ir:
                        runs['src_mismatch'] += 1
                except (Stuck, Fuel):
                    runs['src_mismatch'] += 1
        witness = min(rseen, key=len) if rseen else None
        per = {'full': (None, full)}
        s0 = flow_sets(funcs, arities, bare, entry_arity, entry_top)
        per['0cfa'] = (s0, narrow_edges(funcs, bare, s0, True))
        s1, reached = flow_sets_ctx(funcs, arities, bare, entry_arity, entry_top)
        per['1cfa'] = (s1, narrow_edges_ctx(funcs, bare, s1, reached))
        for a in ANALYSES:
            sites, nar = per[a]
            for k in range(len(funcs)):
                assert set(nar[k]) <= set(full[k]), (a, k)
            ncyc = cycle_with_labels(nar, kinds)
            fb = any(v[1] for v in (sites or {}).values())
            results[a][cl].append((p, 'cyclic' if ncyc else 'acyclic', dict(fb=fb, cyc=ncyc, full=full_cyc, wit=witness)))
            if a == 'full':
                continue
            sd = soundness[a]
            if obs:
                sd['terms'] += 1
            for sid, gs in obs.items():
                sd['sites'] += 1
                sd['obs'] += len(gs)
                bad = gs - sites.get(sid, (set(), False))[0]
                if bad:
                    sd['viol'] += len(bad)
                    viol_list.append((a, text[:200], bad))
        # a run that re-entered a position proves a cycle in the position graph: no sound narrowing may remove it
        if witness and not unshared:
            assert all(results[x][cl][-1][1] == 'cyclic' for x in ANALYSES), 'a real run-time cycle was narrowed away'
        assert all(set(per['1cfa'][1][k]) <= set(per['0cfa'][1][k]) for k in range(len(funcs))), '1-CFA is not tighter than 0-CFA'
    order = ['C1', 'C2', 'C3', 'O2c', 'O2 acyclic already']
    print(f"entry parameters are {'TOP (any closure)' if entry_top else 'ints (the host passes ints)'}; lambda values: {'one position per occurrence' if unshared else 'one position per hash-consed term (the real registry)'}")
    for a in ANALYSES:
        print(f"\n== {DESC[a]} ==")
        print(f"{'class':20}{'terms':>6}{'acyclic':>9}{'cyclic':>8}{'fallback':>10}{'cyclic, run took a cycle':>26}")
        tot = collections.Counter()
        for cl in order:
            its = results[a].get(cl, [])
            ac = sum(o == 'acyclic' for _, o, _ in its)
            cy = sum(o == 'cyclic' for _, o, _ in its)
            fb = sum(1 for _, o, i in its if i and i['fb'])
            wr = sum(1 for _, o, i in its if o == 'cyclic' and i['wit'])
            print(f"{cl:20}{len(its):>6}{ac:>9}{cy:>8}{fb:>10}{wr:>26}")
            tot['n'] += len(its); tot['a'] += ac; tot['c'] += cy; tot['f'] += fb; tot['w'] += wr
        print(f"{'all':20}{tot['n']:>6}{tot['a']:>9}{tot['c']:>8}{tot['f']:>10}{tot['w']:>26}")
        for cl in order[:4]:
            its = results[a].get(cl, [])
            po = collections.Counter((o, 'interpreted' if p[3] == 'none' else 'prover-only') for p, o, _ in its)
            print(f"  {cl}: " + ', '.join(f"{o}/{k} {v}" for (o, k), v in sorted(po.items())))
        for cl in order[:4]:
            its = results[a].get(cl, [])
            sel = sorted([x for x in its if x[1] == 'cyclic'], key=lambda x: len(x[0][6]))
            shapes = collections.Counter(x[2]['cyc'].split(' ')[0][0] + ':' + re.sub(r'\d+', 'N', x[2]['cyc']) for x in sel)
            print(f"  {cl} stays cyclic: shortest-cycle shapes (n = {len(sel)}): " + '; '.join(f"{v}x {s.split(':', 1)[1]}" for s, v in shapes.most_common(5)))
            if ex:
                for oc in ('acyclic', 'cyclic'):
                    for x in sorted([x for x in its if x[1] == oc], key=lambda x: len(x[0][6]))[:3]:
                        extra = f"\n        narrowed cycle {x[2]['cyc']}; full-graph cycle {x[2]['full']}; run-time re-entry {x[2]['wit']}" if oc == 'cyclic' else ''
                        print(f"  [{a} {cl} {oc}] len {len(x[0][6])}: {x[0][6][:320]}{extra}")
                for x in sorted([x for x in its if x[2]['fb']], key=lambda x: len(x[0][6]))[:3]:
                    print(f"  [{a} {cl} fallback] {x[0][6][:300]}")
    if sizes:
        print(f"\npositions per term, shared -> unshared: total {sum(a for a, _ in sizes)} -> {sum(b for _, b in sizes)}, mean {sum(a for a, _ in sizes) / len(sizes):.1f} -> {sum(b for _, b in sizes) / len(sizes):.1f}, max ratio {max(b / a for a, b in sizes):.1f}, max unshared {max(b for _, b in sizes)}")
    print('\nsoundness (every indirect call observed in a run on small int arguments must have its callee in the narrowed set):')
    print('  runs:', runs)
    for a in soundness:
        print(f"  {a}: {soundness[a]}")
    for a, t, b in viol_list[:5]:
        print('  VIOLATION', a, b, t)


if __name__ == '__main__':
    t = threading.Thread(target=main3 if '--narrow' in sys.argv else main2)
    t.start()
    t.join()
