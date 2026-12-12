# k_probe_in.py AFTER_LOG BEFORE_LOG CENSUS OUT: the input of the k1 and k2 ablations (finding "The fold step (2026-12-11)"):
# name, mode and term per row, built from the installed terms that runs 2026-12-11-fold-costlier-after2 (AFTER_LOG) and
# -before2 (BEFORE_LOG) printed in their out.log, and from the census file CENSUS. The built file is ../k-probe-in.tsv.
import io, sys
after = io.open(sys.argv[1], encoding='utf-8').read().split('\n')
before = io.open(sys.argv[2], encoding='utf-8').read().split('\n')
census = {l.split('\t', 1)[0][:10]: l.rstrip('\r\n').rsplit('\t', 1)[1] for l in io.open(sys.argv[3], encoding='utf-8') if l.strip()}
def inst(lines, n):
    l = lines[n - 1]
    assert l.startswith('installed: '), l[:40]
    return l[len('installed: '):].strip()
def once(t, old, new, count=1):
    assert t.count(old) == count, (t.count(old), old)
    return t.replace(old, new)
def match(t, i):
    d = 0
    for j in range(i, len(t)):
        if t[j] == '(': d += 1
        elif t[j] == ')':
            d -= 1
            if d == 0: return j + 1
    raise Exception('unbalanced')
rows = []
# k1: 31007a8141
TA, TB = inst(after, 10), inst(before, 10)
A = '((let (v1 (lam (v1) 38)) (let (v2 (lam (v2) (v1 v2))) v2)) (mul v0 v0))'
assert TA.count(A) == 2 and TB.count(A) == 1
i1 = TA.index(A); i2 = TA.index(A, i1 + 1)
rows += [('31_src', 'pipe', census['31007a8141']), ('31_after', 'direct', TA), ('31_before', 'direct', TB)]
rows.append(('31_after_A1_lit', 'direct', TA[:i1] + '5' + TA[i1 + len(A):]))
rows.append(('31_after_A2_lit', 'direct', TA[:i2] + '5' + TA[i2 + len(A):]))
rows.append(('31_after_both_lit', 'direct', TA.replace(A, '5')))
rows.append(('31_before_A_lit', 'direct', TB.replace(A, '5')))
k = TA.index('(if (eq 28'); e = match(TA, k); E = TA[k:e]
assert E.count(A) == 2
rows.append(('31_after_hoisted', 'direct', TA[:k] + '(let (w ' + A + ') ' + E.replace(A, 'w') + ')' + TA[e:]))
# k2: 7d83c31dce
UA, UB = inst(after, 663), inst(before, 701)
L1, L2 = '(lam (v3) (if (le v1 v1) 25 v1))', '(lam (v3) -32)'
W = lambda l: '(let (v3 ' + l + ') v3)'
PB = '(lam (v2) (if (le -1 (if (lt 49 49) 24 24)) ' + L1 + ' ' + L2 + '))'
PA = '(lam (v2) ' + W(L1) + ')'
assert once(UB, PB, PA) == UA
P = lambda c, t, e: '(lam (v2) (if ' + c + ' ' + t + ' ' + e + '))'
C = '(le -1 24)'
rows += [('7d_src', 'pipe', census['7d83c31dce']), ('7d_before', 'direct', UB), ('7d_after', 'direct', UA)]
for name, p in [('7d_inner_folded', P(C, L1, L2)), ('7d_wrap_live', P(C, W(L1), L2)), ('7d_wrap_dead', P(C, L1, W(L2))),
                ('7d_wrap_both', P(C, W(L1), W(L2))), ('7d_same_arms', P(C, L1, L1)), ('7d_cond_v2', P('(le v2 v2)', L1, L2)),
                ('7d_cond_v2_wrap_live', P('(le v2 v2)', W(L1), L2))]:
    rows.append((name, 'direct', once(UB, PB, p)))
io.open(sys.argv[4], 'w', encoding='utf-8', newline='\n').write(''.join('\t'.join(r) + '\n' for r in rows))
print(len(rows), 'rows')
