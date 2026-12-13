# i2_lines.py G1_RS I2_RS: lines of the scan in reach.rs (blank and comment lines counted apart) before and after
import io, re, sys
def span(path, starts, ends=None):
    L = io.open(path, encoding='utf-8').read().split('\n')
    return L
def count(text_lines):
    code = sum(1 for l in text_lines if l.strip() and not l.strip().startswith('//'))
    com = sum(1 for l in text_lines if l.strip().startswith('//'))
    return len(text_lines), code, com
def grab(path, pats):
    L = io.open(path, encoding='utf-8').read().split('\n')
    out = []
    for start_pat in pats:
        i = next(k for k, l in enumerate(L) if re.search(start_pat, l))
        # include preceding doc comments
        s = i
        while s > 0 and L[s-1].strip().startswith(('///', '#[')):
            s -= 1
        # end: first line == indentation + '}' matching the item's indentation
        ind = len(L[i]) - len(L[i].lstrip())
        e = i
        while not (L[e].startswith(' ' * ind + '}') and len(L[e]) - len(L[e].lstrip()) == ind):
            e += 1
        out += L[s:e+1]
    return out
g1 = ['^struct Uses', r'fn scan_arg', r'fn scan_result', r'fn scan_uses']
i2 = ['^struct UseCounts', r'^impl UseCounts', r'^const TOP', r'^enum Ctx', r'^enum Binder', r'fn scan\(', r'fn scan_args', r'fn scan_lambda', r'fn unknown', r'^fn binder', r'^fn resolve']
for name, path, pats in (('g1', sys.argv[1], g1), ('i2', sys.argv[2], i2)):
    lines = []
    for p in pats:
        try:
            if p.startswith('^const'):
                lines += [l for l in io.open(path, encoding='utf-8').read().split('\n') if re.match(r'(///.*|const (TOP|RESULT|UNKNOWN).*)$', l) and ('const' in l)]
            else:
                lines += grab(path, [p])
        except StopIteration:
            pass
    print(name, 'total/code/comment lines', count(lines))
