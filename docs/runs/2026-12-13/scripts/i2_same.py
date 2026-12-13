# i2_same.py A_LOG B_LOG: check two g1_probe logs agree on columns 1..13 (everything but the extra column)
import io, sys
def rows(p):
    out = {}
    for line in io.open(p, encoding='utf-8', errors='replace'):
        if line.startswith('test ') and 'g1\t' in line:
            line = line[line.index('g1\t'):]
        if line.startswith('g1\t'):
            c = line.rstrip('\n').split('\t'); out[c[1]] = c
    return out
a, b = rows(sys.argv[1]), rows(sys.argv[2])
diff = [i for i in a if i in b and a[i][2:14] != b[i][2:14]]
print(len(a), len(b), 'common', len(set(a) & set(b)), 'differ in cols 2..13:', len(diff), diff[:10])
