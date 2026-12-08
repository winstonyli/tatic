"""d1 (2026-12-07), count 1: of the held-out laws a loop's rules leave unclosed (the MACHINE and NONE lines kept by
xnor_demand.sh), how many hold an xnor. Two counters at width 4 over x, y, z: V, a subterm of exactly two variables
equal in value to xnor of them (the spec's demand definition, no size cap); G, a subterm equal in value to xnor(A, B)
for two of its own proper subterms A and B, neither constant in value (covers compound operands). G is the generous
one: a ceiling. Usage: python -P xnor_demand.py <dir of xnor_demand.sh's outputs> [held files dir] < /dev/null
With --self-test as the only argument it checks the counters on six terms."""
import itertools
import re
import sys

MASK = 15
VARS = 'xyz'
ENVS = list(itertools.product(range(16), repeat=3))
OPS = {
    'add': lambda a, b: (a + b) & MASK, 'sub': lambda a, b: (a - b) & MASK, 'and': lambda a, b: a & b,
    'or': lambda a, b: a | b, 'xor': lambda a, b: a ^ b, 'shl1': lambda a, b: (a << 1) & MASK,
    'shr1': lambda a, b: a >> 1, 'lt': lambda a, b: MASK if a < b else 0,
}
TOKEN = re.compile(r'\s*([a-z0-9_]+\(|-?[0-9]+|[a-z]|,|\))')


def parse(text):
    """A term as nested tuples: ('var', i), ('const', v) or (op, a, b)."""
    toks = TOKEN.findall(text)
    assert ''.join(toks) == text.replace(' ', ''), text
    pos = 0

    def term():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t.endswith('('):
            a = term()
            assert toks[pos] == ','
            pos += 1
            b = term()
            assert toks[pos] == ')'
            pos += 1
            return (t[:-1], a, b)
        if t in VARS:
            return ('var', VARS.index(t))
        return ('const', int(t) & MASK)

    out = term()
    assert pos == len(toks), text
    return out


def packed(t, memo):
    """The term's value at every assignment, as one int of 4 bits each; memo also ends up holding every subterm."""
    if t in memo:
        return memo[t]
    if t[0] == 'var':
        vals = [e[t[1]] for e in ENVS]
    elif t[0] == 'const':
        vals = [t[1]] * len(ENVS)
    else:
        a, b, f = unpack(packed(t[1], memo)), unpack(packed(t[2], memo)), OPS[t[0]]
        vals = [f(p, q) for p, q in zip(a, b)]
    v = 0
    for x in reversed(vals):
        v = (v << 4) | x
    memo[t] = v
    return v


def unpack(v):
    return [(v >> (4 * i)) & MASK for i in range(len(ENVS))]


ALL = (1 << (4 * len(ENVS))) - 1
CONSTS = {sum(c << (4 * i) for i in range(len(ENVS))) for c in range(16)}


def proper(t, acc):
    if t[0] not in ('var', 'const'):
        for c in t[1:]:
            acc.add(c)
            proper(c, acc)
    return acc


def variables(t, acc):
    if t[0] == 'var':
        acc.add(t[1])
    elif t[0] != 'const':
        variables(t[1], acc)
        variables(t[2], acc)
    return acc


def holds(side_terms):
    """(V, G) for a law given as its two parsed sides."""
    memo = {}
    for t in side_terms:
        packed(t, memo)
    var = {i: packed(('var', i), memo) for i in range(3)}
    v_hit = g_hit = False
    for s, sv in list(memo.items()):
        if s[0] in ('var', 'const'):
            continue
        vs = sorted(variables(s, set()))
        if len(vs) == 2 and sv == (var[vs[0]] ^ var[vs[1]]) ^ ALL:
            v_hit = True
        subs = {memo[p] for p in proper(s, set())} - CONSTS
        want = sv ^ ALL
        if any((a ^ want) in subs and (a ^ want) != a for a in subs):
            g_hit = True
    return v_hit, g_hit


def law(text):
    l, r = text.split(' = ')
    return holds([parse(l), parse(r)])


def self_test():
    cases = [
        ('xor(xor(x, y), -1) = x', (True, True)),
        ('xor(x, xor(y, -1)) = x', (True, True)),
        ('or(and(x, y), and(xor(x, -1), xor(y, -1))) = x', (True, True)),
        ('xor(add(x, z), xor(shl1(y, 0), -1)) = x', (False, True)),
        ('xor(x, -1) = and(x, y)', (False, False)),
        ('add(x, xor(y, z)) = sub(x, or(y, -1))', (False, False)),
    ]
    for text, want in cases:
        assert law(text) == want, (text, law(text), want)
    print('xnor_demand self-test: ok')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    d = sys.argv[1]
    data = sys.argv[2] if len(sys.argv) > 2 else 'crates/church-bv/data'
    cache = {}

    def flag(text):
        if text not in cache:
            cache[text] = law(text)
        return cache[text]

    print('all held laws: band laws V G')
    for b in (11, 13, 15, 17):
        laws = [x.strip() for x in open(f'{data}/held_{b}.txt', encoding='utf-8').read().splitlines()[1:] if x.strip()]
        f = [flag(x) for x in laws]
        print(f'  {b} {len(laws)} {sum(v for v, _ in f)} {sum(g for _, g in f)}')
    def unclosed(path):
        lines = open(path, encoding='utf-8').read().splitlines()
        assert any(x.startswith('CHECKED ') for x in lines), path
        return [x.split(' ', 2)[2] for x in lines if x.startswith('MACHINE ')] + [x.split(' ', 1)[1] for x in lines if x.startswith('NONE ')]

    import os
    if os.path.exists(f'{d}/table_11.txt'):
        print('the table alone: band unclosed V G')
        tt = [0, 0, 0]
        for b in (11, 13, 15, 17):
            un = unclosed(f'{d}/table_{b}.txt')
            f = [flag(x) for x in un]
            row = [len(un), sum(v for v, _ in f), sum(g for _, g in f)]
            print(f'  {b} {row[0]} {row[1]} {row[2]}')
            tt = [p + q for p, q in zip(tt, row)]
        print(f'table alone: unclosed {tt[0]}, V {tt[1]}, G {tt[2]}')
    print('unclosed laws: salt loop band unclosed V G')
    tot = [0, 0, 0]
    per_salt = {}
    for s in (1, 2, 3):
        for l in (1, 2, 3):
            for b in (11, 13, 15, 17):
                un = unclosed(f'{d}/s{s}_l{l}_{b}.txt')
                f = [flag(x) for x in un]
                row = [len(un), sum(v for v, _ in f), sum(g for _, g in f)]
                print(f'  {s} {l} {b} {row[0]} {row[1]} {row[2]}')
                for i in range(3):
                    tot[i] += row[i]
                    per_salt.setdefault(s, [0, 0, 0])[i] += row[i]
    for s, r in per_salt.items():
        print(f'salt {s}: unclosed {r[0]}, V {r[1]}, G {r[2]}')
    print(f'total: unclosed {tot[0]}, holding an xnor V {tot[1]}, G {tot[2]}; 3% of unclosed is {0.03 * tot[0]:.0f}')


main()
