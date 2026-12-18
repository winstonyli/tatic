"""r1: make every lambda occurrence of each term textually unique, keeping its value: per `lam`, `rec` and `let`
occurrence, the first integer literal or primitive node inside it becomes `(sub (add E K) K)` with a fresh K; a
body with neither becomes `(if (eq K K) BODY BODY)` (counted as untagged; a dead `let` would not do: its head
lambda holds no K, so two of them over equal bodies are one hash).
Usage: python -P tag_occurrences.py in.tsv out.tsv (rows `name<TAB>term`); prints per term the occurrences left untagged."""
import sys, re

def parse(src):
    toks = re.findall(r'[()]|[^\s()]+', src)
    pos = 0
    def go():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t != '(':
            return t
        out = []
        while toks[pos] != ')':
            out.append(go())
        pos += 1
        return out
    e = go()
    assert pos == len(toks)
    return e

def show(e):
    return e if isinstance(e, str) else '(' + ' '.join(show(x) for x in e) + ')'

LIT = re.compile(r'-?\d+$')
ARITH = {'add', 'sub', 'mul', 'div', 'lt', 'le', 'eq'}
counter = [100000]
untagged = [0]

def exprs(e):
    """The index list of e's sub-expressions (binder lists and names left out)."""
    if isinstance(e, str) or not e:
        return []
    h = e[0]
    if h == 'lam':
        return [2]
    if h == 'rec':
        return [3]
    if h == 'let':
        return ['bind', 2]
    return list(range(1 if isinstance(h, str) and not LIT.match(h) and h in KEYWORDS else 0, len(e)))

KEYWORDS = {'if', 'add', 'sub', 'mul', 'div', 'lt', 'le', 'eq'}

def kids(e):
    out = []
    for i in exprs(e):
        if i == 'bind':
            out.append((e[1], 1))
        else:
            out.append((e, i))
    return out

def tag_first(holder, idx):
    """Wrap the first literal or arithmetic node at or under holder[idx]; True when one was found."""
    e = holder[idx]
    if isinstance(e, str):
        if LIT.match(e):
            counter[0] += 1
            holder[idx] = ['sub', ['add', e, str(counter[0])], str(counter[0])]
            return True
        return False
    if e and isinstance(e[0], str) and e[0] in ARITH:
        counter[0] += 1
        holder[idx] = ['sub', ['add', e, str(counter[0])], str(counter[0])]
        return True
    return any(tag_first(h, i) for h, i in kids(e))

def walk(holder, idx):
    e = holder[idx]
    if isinstance(e, str):
        return
    # children first, so a tag put for an outer occurrence wraps what the inner ones left
    for h, i in kids(e):
        walk(h, i)
    if e and e[0] in ('lam', 'rec', 'let'):
        body = 2 if e[0] in ('lam', 'let') else 3
        if not tag_first(e, body):
            untagged[0] += 1
            counter[0] += 1
            e[body] = ['if', ['eq', str(counter[0]), str(counter[0])], e[body], e[body]]

for line in open(sys.argv[1], encoding='utf-8'):
    line = line.rstrip('\r\n')
    if not line:
        continue
    name, src = line.split('\t', 1)
    root = [parse(src)]
    untagged[0] = 0
    walk(root, 0)
    print(name, 'untagged', untagged[0])
    with open(sys.argv[2], 'a', encoding='utf-8', newline='\n') as f:
        f.write(name + '-tagged\t' + show(root[0]) + '\n')
