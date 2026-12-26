"""Tables from the "N b" and "N c" lines of n.txt (zz_n_b_cycles, zz_n_c_code; session items s2 to s4, 2026-12-25).
Speed: per case, the core's cycles a reference cycle, the fixed work before and after the case in ns and in cycles, and how busy the two other CPUs were.
Gains: per round, neighbour and gap, what the plain probe and the timed probe (from outside) gain over the same arm's no-gap case, in ns and in cycles the core ran, and the timed gain as a share of the plain one; medians, then means.
Code: per neighbour and gap kind, quiet spins, medians over the rounds: the probe and the work's first and second run, the probe first and the work first.
Args: n.txt [all|quiet]."""
import re, sys, collections, statistics
kind = sys.argv[2] if len(sys.argv) > 2 else 'all'
num = r'(-?[0-9.]+|NaN)'
rb = re.compile(rf'N b round (\d) neighbour (\w+) (\d+)us (\w+): plain {num}/{num} ns {num}/{num} cycles \(n (\d+)\); outer {num}/{num} ns {num}/{num} cycles \(n (\d+)\); inner {num}; work {num}/{num} then {num}/{num}, each {num}/{num}')
rs = re.compile(rf'N b round (\d) neighbour (\w+) (\d+)us speed: {num} cycles a reference cycle; {num} reference cycles a tick; CPU \d+ busy {num}%, CPU \d+ busy {num}%;.*?; {num} ms; work ns \[(.*?)\] cycles \[(.*?)\] n \[(.*?)\]')
rc = re.compile(rf'N c round (\d) neighbour (\w+) gap (.+?) (all|quiet): probe first: probe {num}/{num}, work {num}/{num} then {num}/{num} \(n (\d+)\); work first: work {num}/{num} then {num}/{num}, probe {num}/{num} \(n (\d+)\)')
f = lambda x: float(x)
B, S, C = {}, {}, collections.defaultdict(list)
order = []
for l in open(sys.argv[1], encoding='utf-8', errors='replace'):
    m = rb.match(l)
    if m:
        g = m.groups()
        B[(g[0], g[1], g[2], g[3])] = dict(pn=f(g[4]), pnm=f(g[5]), pc=f(g[6]), pcm=f(g[7]), n=int(g[8]), on=f(g[9]), onm=f(g[10]), oc=f(g[11]), ocm=f(g[12]), w0n=f(g[15]), w0c=f(g[16]), w1n=f(g[17]), w1c=f(g[18]), en=f(g[19]), ec=f(g[20]))
        if (g[0], g[1]) not in order: order.append((g[0], g[1]))
    m = rs.match(l)
    if m:
        g = m.groups()
        S[(g[0], g[1], g[2])] = dict(sp=f(g[3]), ref=f(g[4]), sib=f(g[5]), oth=f(g[6]), ms=f(g[7]), wn=g[8], wc=g[9], cn=g[10])
    m = rc.match(l)
    if m and m.group(4) == 'quiet':
        g = m.groups()
        C[(g[1], g[2])].append([f(x) for x in g[4:10]] + [int(g[10])] + [f(x) for x in g[11:17]] + [int(g[17])])
if S:
    print('speed: round neighbour gap | cycles a reference cycle | work before -> after the case, ns (cycles) | work after each probe ns (cycles) | other CPU of the core busy % | neighbour CPU busy % | case ms')
    for (r, nb) in order:
        for us in ('0', '1000', '5000'):
            s, b = S[(r, nb, us)], B[(r, nb, us, 'all')]
            print(f'  {r} {nb:6} {us:>4} | {s["sp"]:.3f} | {b["w0n"]:.0f} ({b["w0c"]:.0f}) -> {b["w1n"]:.0f} ({b["w1c"]:.0f}) | {b["en"]:.0f} ({b["ec"]:.0f}) | {s["sib"]:.1f} | {s["oth"]:.1f} | {s["ms"]:.1f}')
    print('the work after each probe by ms since the case began (under 0.25, 0.25-0.5, 0.5-1, 1-2, 2-4, 4-8, 8-16, 16-32, 32-64, 64-128, 128-256, 256-512, 512 or more): ns, then cycles, then count')
    for (r, nb) in order:
        for us in ('0', '1000'):
            s = S[(r, nb, us)]
            print(f'  {r} {nb:6} {us:>4} | {s["wn"]} | {s["wc"]} | {s["cn"]}')
    print(f'gains ({kind} spins): round neighbour gap | plain ns, cycles | timed ns, cycles | timed as a share of plain: ns, cycles | the same from means | n')
    for (r, nb) in order:
        z = B[(r, nb, '0', 'all')]
        for us in ('1000', '5000'):
            b = B[(r, nb, us, kind)]
            d = lambda k: b[k] - z[k]
            sh = lambda a, c: f'{a / c:.2f}' if c > 0 else 'n/a'
            print(f'  {r} {nb:6} {us:>4} | {d("pn"):.0f}, {d("pc"):.0f} | {d("on"):.0f}, {d("oc"):.0f} | {sh(d("on"), d("pn"))}, {sh(d("oc"), d("pc"))} | plain {d("pnm"):.0f}, {d("pcm"):.0f}; timed {d("onm"):.0f}, {d("ocm"):.0f}; share {sh(d("onm"), d("pnm"))}, {sh(d("ocm"), d("pcm"))} | {b["n"]}')
if C:
    print('code (quiet spins; medians of the rounds\' medians, then of their means; ns): neighbour gap | probe first: probe, work, work again | work first: work, work again, probe | spins')
    med = statistics.median
    for (nb, gap), rows in C.items():
        rows = [x for x in rows if x[6] and x[13]]
        if not rows: continue
        c = lambda i: f'{med([x[i] for x in rows]):.0f}/{med([x[i + 1] for x in rows]):.0f}'
        print(f'  {nb:6} {gap:9} | {c(0)}, {c(2)}, {c(4)} | {c(7)}, {c(9)}, {c(11)} | {sum(x[6] for x in rows)} + {sum(x[13] for x in rows)}')
