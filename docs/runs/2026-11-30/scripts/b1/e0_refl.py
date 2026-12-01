"""E0: model work (ticks) of the 17 Refl rules at widths 4..64; compare with x1's 'under 125 ms at width 64'."""
import time, sys
import kern as K, church as ch
rules = {nm:(l,r) for nm,l,r in ch.RULES.load_rules()}
REFL = ['shldist','shldistsub','shldistand','shldistor','shldistxor','subnot','shrzero','shrdistand','shrdistor','shrdistxor','shlzero','p05','p06','p08','p09','p24','p30']
widths = [int(x) for x in sys.argv[1].split(',')]
print('rule n ok ticks beta nodes sec')
for n in widths:
    for nm in REFL:
        l,r = rules[nm]
        t=time.time(); ok,d = ch.refl_check(l,r,n)
        print(nm,n,ok,d['tick'],d['beta'],d['nodes'],round(time.time()-t,2),flush=True)
