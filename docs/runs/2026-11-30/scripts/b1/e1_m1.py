"""E1: M1 = lazy levelled Scott BDD apply, kernel node memo as computed table. ticks vs BDD nodes."""
import time, sys
import kern as K, church as ch, bddc, bddsize
rules = {nm:(l,r) for nm,l,r in ch.RULES.load_rules()}
lim = int(float(sys.argv[3]))
print('rule n eq ticks beta allocs sec | qr_both red_both | ticks/qr  ratio_vs_prev')
for nm in sys.argv[2].split(','):
    prev=None
    for n in [int(x) for x in sys.argv[1].split(',')]:
        ok,d,t = bddc.big(bddc.check_rule, *rules[nm], n, lim)
        sz = bddsize.sizes(*rules[nm], n)
        tk = d['tick']
        ratio = (tk/prev) if (prev and ok) else None
        print(nm,n,ok,tk,d['beta'],d['nodes'],round(t,2),'|',sz['qr_both'],sz['red_both'],'|',round(tk/sz['qr_both'],1), round(ratio,2) if ratio else '-',flush=True)
        prev = tk if ok else None
