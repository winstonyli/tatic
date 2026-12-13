"""e1_read.py SCAN_OUT_LOG [S1_OUT_LOG]: tallies spike e1's rows (`spike_scan`, patch e1.patch).

A row is `scan, id, <rule>, <scan>`; each reading is three cells: base (`sp`, `h`, `+eta`, or `none`), the reading's
[which (0 flat, 1 nested by the first walk, 2 by the second, 4 scan), classes, closure-call sites of 2+ arguments,
closure values of 2+ binders, known non-Rec callees of 2+ parameters, positions] (for `none`, the fail codes per base
tried), and a detail string (`arity of each position;name=value;...`). S1_OUT_LOG is run 2026-12-12-s1-grouping-spike's,
for always-unary's positions. Prints the census rows (10-hex ids) and the other rows apart."""
import ast, collections, io, sys

NAMES = ["vw", "kept_used", "kept_unused", "partial", "l_mixed", "l_over", "l_one", "l_esc_unknown", "l_esc_let",
         "l_esc_ret", "l_esc_other", "c_unknown", "c_ret", "c_body", "c_over", "c_other", "c_rechead", "rem",
         "sites_w", "sites_w_flat", "sites_w_empty", "scan_steps", "priv_viol", "rec_unread"]
LOST = ["l_mixed", "l_over", "l_one", "l_esc_unknown", "l_esc_let", "l_esc_ret", "l_esc_other", "c_unknown", "c_ret",
        "c_body", "c_over", "c_other", "c_rechead"]


def reading(cells):
    base, mid, detail = cells[0], cells[1], cells[2]
    if base == 'none':
        return {'base': None, 'fails': mid}
    d = {'base': base, 'last': ast.literal_eval(mid)}
    parts = detail.split(';')
    d['sig'] = parts[0]
    for p in parts[1:]:
        k, v = p.split('=')
        d[k] = int(v)
    return d


rows = {'census': [], 'other': []}
for line in io.open(sys.argv[1], encoding='utf-8', errors='replace'):
    i = line.find('scan\t')
    if i < 0:
        continue
    c = line[i:].rstrip('\n').split('\t')
    if len(c) < 14:
        continue
    rows["other" if ":" in c[1] else "census"].append((c[1], reading(c[2:5]), reading(c[5:8]), reading(c[8:11]), reading(c[11:14])))

unary = {}
if len(sys.argv) > 2:
    for line in io.open(sys.argv[2], encoding='utf-8', errors='replace'):
        i = line.find('spike\t')
        if i < 0:
            continue
        c = line[i:].rstrip('\n').split('\t')
        if c[2] == 'parse-error':
            continue
        rest = c[3:]
        k = 2 if rest[0] != 'none' else 1
        q3 = rest[k:]
        unary[c[1]] = None if q3[0] == 'none' else ast.literal_eval(q3[1])[5]


def tally(rs):
    t = collections.Counter()
    for _, r, s in rs:
        for n in NAMES:
            t[n] += s.get(n, 0) if s['base'] else 0
    return t


def show_values(label, rs):
    t = tally([r for r in rs if r[2]['base']])
    kept = t['kept_used'] + t['kept_unused']
    lost = sum(t[k] for k in LOST)
    print(f'  {label}: wide values (scan) {t["vw"]}: kept whole {kept} (used {t["kept_used"]}, unused {t["kept_unused"]}),'
          f' partial {t["partial"]}, lost {lost}; check {kept + t["partial"] + lost}')
    print('    lost by reason: ' + ', '.join(f'{k}={t[k]}' for k in LOST if t[k]))


VARIANTS = [(n, vi, lab) for n in ('census', 'other') for vi, lab in (
    (2, 'scan (mode 4)'), (3, 'scan through an If in argument position (mode 5)'),
    (4, 'mode 5 plus the result of an over-applied literal head (mode 6)'))]
for name, vi, vlabel in VARIANTS:
    rs = [(r[0], r[1], r[vi]) for r in rows[name]]
    print(f'== {name}, {vlabel}: {len(rs)} terms')
    rule_read = [r for r in rs if r[1]['base']]
    scan_read = [r for r in rs if r[2]['base']]
    print(f'  rule reads {len(rule_read)}, scan reads {len(scan_read)}')
    which = collections.Counter(r[1]['last'][0] for r in rule_read)
    print('  rule reading (0 flat, 1 nested first walk, 2 nested second walk):', dict(sorted(which.items())))
    # (d) terms the rule reads and the scan does not (and the reverse)
    lost = [(i, s['fails']) for i, r, s in rs if r['base'] and not s['base']]
    print(f'  (d) rule reads, scan does not: {len(lost)}', lost[:20])
    print('      scan reads, rule does not:', [i for i, r, s in rs if s['base'] and not r['base']][:20])
    print('      scan privacy violations:', sum(1 for _, _, s in scan_read if s['priv_viol']))
    print('      scan reads a different base than the rule:', [(i, r['base'], s['base']) for i, r, s in rs if r['base'] and s['base'] and r['base'] != s['base']][:20])
    # (a) the terms the rule reads flat
    flat = [r for r in rule_read if r[1]['last'][0] == 0]
    f_read = [r for r in flat if r[2]['base']]
    print(f'  (a) rule-flat terms: {len(flat)}; scan reads {len(f_read)}')
    if flat:
        rsites = sum(r[1]['last'][2] for r in flat)
        rvals = sum(r[1]['last'][3] for r in flat)
        print(f'      the rule\'s closure-call sites of 2+ arguments {rsites}, closure values of 2+ binders {rvals}')
        t = tally(f_read)
        print(f'      scan: sites of 2+ args {t["sites_w"]}: flat {t["sites_w_flat"]}, nested with an empty class {t["sites_w_empty"]},'
              f' nested split {t["sites_w"] - t["sites_w_flat"] - t["sites_w_empty"]}')
        show_values('scan values', flat)
        whole = lambda s: s['vw'] == s['kept_used'] + s['kept_unused']
        sites_ok = lambda s: s['sites_w'] == s['sites_w_flat']
        sites_ok2 = lambda s: s['sites_w'] == s['sites_w_flat'] + s['sites_w_empty']
        same = lambda r, s: r['sig'] == s['sig']
        print(f'      terms entirely flat: values all whole {sum(1 for r in f_read if whole(r[2]))};'
              f' and every wide site flat {sum(1 for r in f_read if whole(r[2]) and sites_ok(r[2]))};'
              f' and every wide site flat or empty-class {sum(1 for r in f_read if whole(r[2]) and sites_ok2(r[2]))};'
              f' same position arities as the rule {sum(1 for r in f_read if same(r[1], r[2]))};'
              f' all three (flat or empty-class sites) {sum(1 for r in f_read if whole(r[2]) and sites_ok2(r[2]) and same(r[1], r[2]))}')
        print('      terms with no lost wide value (whole or partial):', sum(1 for r in f_read if r[2]['vw'] == r[2]['kept_used'] + r[2]['kept_unused'] + r[2]['partial']))
    # reasons over all
    show_values('all terms', rs)
    for lab, sel in (('nested first walk', 1), ('nested second walk', 2)):
        grp = [r for r in rule_read if r[1]['last'][0] == sel]
        if grp:
            show_values(lab + f' ({len(grp)} terms)', grp)
    # (b) positions
    both = [r for r in rs if r[1]['base'] and r[2]['base']]
    print(f'  (b) terms read by both: {len(both)}; positions: rule {sum(r[1]["last"][5] for r in both)}, scan {sum(r[2]["last"][5] for r in both)}')
    print(f'      classes: rule {sum(r[1]["last"][1] for r in both)}, scan {sum(r[2]["last"][1] for r in both)}; max classes in a term: rule {max((r[1]["last"][1] for r in both), default=0)}, scan {max((r[2]["last"][1] for r in both), default=0)}')
    print(f'      all rule-read terms: rule positions {sum(r[1]["last"][5] for r in rule_read)}; all scan-read: {sum(r[2]["last"][5] for r in scan_read)}')
    if unary:
        ids = [i for i, r, s in both if unary.get(i)]
        print(f'      always unary over the same {len(ids)} terms: {sum(unary[i] for i in ids)}; scan over them {sum(s["last"][5] for i, r, s in both if unary.get(i))}; rule {sum(r["last"][5] for i, r, s in both if unary.get(i))}')
    print(f'      steps: rule total {sum(r[1]["total_steps"] for r in both)}, scan total {sum(r[2]["total_steps"] for r in both)} (scan\'s own {sum(r[2]["scan_steps"] for r in both)});'
          f' rule final walk {sum(r[1]["steps"] for r in both)}')
    print(f'      remainder values (scan) {sum(r[2]["rem"] for r in both)}')
    # (c) the terms read by a second walk
    second = [r for r in rule_read if r[1]['last'][0] == 2]
    if second:
        sr = [r for r in second if r[2]['base']]
        same = [r for r in sr if r[1]['sig'] == r[2]['sig']]
        fewer = [r for r in sr if r[1]['sig'] != r[2]['sig'] and r[2]['last'][5] < r[1]['last'][5]]
        more = [r for r in sr if r[1]['sig'] != r[2]['sig'] and r[2]['last'][5] > r[1]['last'][5]]
        other = [r for r in sr if r[1]['sig'] != r[2]['sig'] and r[2]['last'][5] == r[1]['last'][5]]
        print(f'  (c) second-walk terms: {len(second)}; scan reads {len(sr)}; identical per-position arities {len(same)};'
              f' differ: fewer positions {len(fewer)}, more {len(more)}, equal count but other arities {len(other)}')
        print(f'      with a wide value kept (whole or partial) by the scan: {sum(1 for r in sr if r[2]["kept_used"] + r[2]["kept_unused"] + r[2]["partial"])};'
              f' with a wide site read flat: {sum(1 for r in sr if r[2]["sites_w_flat"])}')
        show_values('second-walk terms, scan values', second)
        print('      same base:', sum(1 for r in sr if r[1]['base'] == r[2]['base']))
    same_sig = [r for r in both if r[1]['sig'] == r[2]['sig']]
    print(f'  terms read by both with identical per-position arities: {len(same_sig)}; of them identical class count {sum(1 for r in same_sig if r[1]["last"][1] == r[2]["last"][1])},'
          f' identical wide-callee count {sum(1 for r in same_sig if r[1]["last"][4] == r[2]["last"][4])}')
    # the rule's other nested terms: positions with the same signature?
    n1 = [r for r in rule_read if r[1]['last'][0] == 1 and r[2]['base']]
    if n1:
        print(f'  nested-first terms read by scan: {len(n1)}; identical arities {sum(1 for r in n1 if r[1]["sig"] == r[2]["sig"])}')
