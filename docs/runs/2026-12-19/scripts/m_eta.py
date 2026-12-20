"""m2: the eta attempts of a probe log (h2_arms, TATIC_G_ETA=1) that still decline, by the last decline inside the
attempt and the compiler's decline point, then, for those ending at an own name, the seeded reading's answer.
Usage: python -P m_eta.py <out.log>"""
import sys, io, collections
TAB = chr(9); inside = False; blk = []; seen = set()
last_c = collections.Counter(); seeded = collections.Counter()
for raw in io.open(sys.argv[1], 'r', encoding='utf-8', errors='replace'):
    f = raw.rstrip(chr(10)).rstrip(chr(13)).split(TAB)
    if f[0] == 'veta' and f[1] == 'begin':
        inside = True; blk = [f]; continue
    if not inside:
        continue
    blk.append(f)
    if f[0] != 'veta' or f[1] != 'end':
        continue
    inside = False
    if blk[0][2] in seen:
        continue
    seen.add(blk[0][2])
    if 'Accepted' in f:
        continue
    decl = [x[4] for x in blk if x[0] == 'vdecl' and len(x) > 4]
    fails = [x for x in blk if x[0] == 'vfail']
    tcs = [x[3] for x in blk if x[0] == 'vtc' and len(x) > 3 and x[3]]
    last = decl[-1] if decl else ('sites-fail' if fails else 'none')
    last_c[(last, tcs[-1] if tcs else '-')] += 1
    if last == 'var-self':
        vs = [x[2] for x in blk if x[0] == 'vself']
        seeded[vs[-1] if vs else 'no seeded reading logged'] += 1
print('== eta attempts not Accepted: last decline inside, compiler decline point')
for k, v in sorted(last_c.items(), key=lambda t: -t[1]):
    print(v, *k, sep=TAB)
print('== those ending at an own name: seeded reading')
for k, v in sorted(seeded.items(), key=lambda t: -t[1]):
    print(v, k, sep=TAB)
