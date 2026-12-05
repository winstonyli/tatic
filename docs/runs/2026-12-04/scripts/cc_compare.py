# cc_compare.py: stage 2 of callee classes (plan 2026-12-03-callee-classes, Task 5). Compares per hash the census replay
# of the base build (stage 1's tables, shared positions; 2^21) with the stage-2 replay at 2^23 and the stage-2 verdict at
# 2^21 derived from it (its verdict where work <= 2^21, else NotCovered). Usage:
#   python -P cc_compare.py CENSUS_TSV BASE21_TSV S2_23_TSV [S2_21_FIRST20_TSV]
# CENSUS_TSV: the install census (hash, verdict, reason, prover, arity, thread, source...); the others are replay tsvs
# (hash, verdict, reason, work, wasm_bytes). The base replay, not the census, is the reference (a census hash can carry
# both Accepted and Rejected rows from mutant tests). Prints the pass conditions, the shortfalls by hash and exits 0.
import collections, statistics, sys

B21 = 1 << 21


def load(path):
    rows = {}
    for line in open(path, encoding='utf-8', errors='replace'):
        p = line.rstrip('\n').split('\t')
        if len(p) < 2:
            continue
        rows.setdefault(p[0], []).append(p)
    return rows


def replay(path):
    out, dup = {}, 0
    for h, ps in load(path).items():
        r = [(p[1], p[2], int(p[3]), int(p[4])) for p in ps if len(p) >= 5]
        if len(set(r)) > 1:
            dup += 1
        out[h] = r[0]
    return out, dup


def derive21(row):
    v, why, work, size = row
    if v in ('Accepted',) or v.startswith('Rejected'):
        if work > B21:
            return ('NotCovered', 'work budget (derived)', work, size)
    return row


def call_cycle(row):
    return row[0] == 'NotCovered' and 'calls form a cycle' in row[1]


def main():
    census = load(sys.argv[1])
    base, d0 = replay(sys.argv[2])
    s23, d1 = replay(sys.argv[3])
    s21 = {h: derive21(r) for h, r in s23.items()}
    print(f"rows: base {len(base)} hashes ({d0} with disagreeing duplicates), s2@23 {len(s23)} ({d1})")
    cen = {h: collections.Counter(p[1] for p in ps) for h, ps in census.items()}
    cen_acc = {h for h, c in cen.items() if c['Accepted']}
    print(f"census: {len(census)} hashes, {len(cen_acc)} with an Accepted row")
    print("base verdicts:", dict(collections.Counter(r[0] for r in base.values())))
    keep = sorted(h for h, r in base.items() if r[0] == 'Accepted')
    print(f"the kept set: {len(keep)} hashes Accepted in the base replay; {len(set(keep) & cen_acc)} of them Accepted in the census")
    cyc = sorted(h for h, r in base.items() if call_cycle(r))
    print(f"the call-cycle set: {len(cyc)} hashes call cycle in the base replay")
    short = []
    for name, s in (('2^21 (derived)', s21), ('2^23', s23)):
        print(f"\n== stage 2 at {name}")
        print("verdicts:", dict(collections.Counter(r[0] for r in s.values())))
        print(f"Accepted: {sum(r[0] == 'Accepted' for r in s.values())} hashes (stage 0: {435 if '21' in name else 643})")
        moved = [h for h in keep if s[h][:2] != base[h][:2]]
        print(f"kept set: {len(keep) - len(moved)} of {len(keep)} keep (verdict, reason)")
        for h in moved:
            short.append((name, 'kept term moved', h, base[h][:2], s[h][:2]))
        bad = [h for h in cyc if s[h][0] != 'Accepted']
        rej = [h for h in cyc if s[h][0].startswith('Rejected')]
        cc = [h for h in cyc if call_cycle(s[h])]
        print(f"call-cycle set: {len(cyc) - len(bad)} Accepted, {len(bad)} not; Rejected {len(rej)}, still call cycle {len(cc)}")
        print("  not Accepted by reason:", dict(collections.Counter((s[h][0], s[h][1][:60]) for h in bad)))
        for h in bad:
            short.append((name, 'call-cycle term not Accepted', h, base[h][:2], s[h][:2]))
        # costs over the kept set (work and bytes at the budget's own level)
        ratios_w = [s[h][2] / base[h][2] for h in keep if base[h][2] and s[h][0] == 'Accepted']
        ratios_b = [s[h][3] / base[h][3] for h in keep if base[h][3] and s[h][0] == 'Accepted']
        mw = statistics.median(s[h][2] for h in keep if s[h][0] == 'Accepted') / statistics.median(base[h][2] for h in keep)
        mb = statistics.median(s[h][3] for h in keep if s[h][0] == 'Accepted') / statistics.median(base[h][3] for h in keep)
        print(f"kept set work: median of per-hash ratios {statistics.median(ratios_w):.3f}, ratio of medians {mw:.3f}, max {max(ratios_w):.3f}, total {sum(s[h][2] for h in keep) / sum(base[h][2] for h in keep):.3f}")
        print(f"kept set bytes: median of per-hash ratios {statistics.median(ratios_b):.3f}, ratio of medians {mb:.3f}, max {max(ratios_b):.3f}, total {sum(s[h][3] for h in keep) / sum(base[h][3] for h in keep):.3f}")
        print(f"bound 1.2: work {'ok' if statistics.median(ratios_w) <= 1.2 and mw <= 1.2 else 'MISS'}, bytes {'ok' if statistics.median(ratios_b) <= 1.2 and mb <= 1.2 else 'MISS'}")
    rest = sorted(h for h in base if h not in set(keep) | set(cyc))
    print(f"\n== the other {len(rest)} base hashes (neither kept nor call cycle): base -> stage 2 at 2^23")
    for h in rest:
        print('\t'.join([h, str(base[h][:2]), str(s23[h][:2]), ','.join(sorted({p[5] for p in census[h] if len(p) > 5}))[:80]]))
    nc = [h for h, r in s23.items() if r[0] == 'NotCompiled']
    print(f"\nNotCompiled at stage 2: {len(nc)} ({sum(h in set(keep) for h in nc)} in the kept set, {sum(h in set(cyc) for h in nc)} in the call-cycle set)")
    for h in nc:
        print('\t'.join([h, str(base[h][:2]), ','.join(sorted({p[5] for p in census[h] if len(p) > 5}))[:120]]))
    if len(sys.argv) > 4:
        f20, _ = replay(sys.argv[4])
        print(f"\n== the tool's check: the census's first {len(f20)} rows replayed at 2^21 by the stage-2 build, against the census")
        agree = [h for h, r in f20.items() if r[0] in cen[h]]
        print(f"verdict equals a census verdict of the hash: {len(agree)} of {len(f20)}")
        der = [h for h in f20 if h in s23 and f20[h][0] == s21[h][0]]
        print(f"direct 2^21 verdict equals the derived one: {len(der)} of {len([h for h in f20 if h in s23])}")
        for h, r in f20.items():
            if r[0] not in cen[h] or (h in s21 and r[0] != s21[h][0]):
                print('  differs', h, 'direct', r[:2], 'census', dict(cen[h]), 'derived', s21.get(h, ('-',))[:2])
    print("\n== shortfalls by hash")
    for x in short:
        print('\t'.join(str(i) for i in x))
    print(f"({len(short)} shortfall rows)")


main()
