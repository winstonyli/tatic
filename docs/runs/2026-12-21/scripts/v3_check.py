# v3: check every Ok answer in v3_out.txt against the closed form and list every non-Ok result (kind, rc).
import re,sys
f=sys.argv[1]
bad=0
for l in open(f,encoding='utf-8',errors='replace'):
    if not l.startswith('RUN'): continue
    m=re.match(r'RUN term=(\d) thread=(\w+) which=(\w+) d=(\d+) rc=(\d+)\s*(.*)',l)
    t,th,w,d,rc,rest=m.groups(); d=int(d)
    parts=rest.split('\t')
    res=parts[4] if len(parts)>4 else ''
    exp=d*(d+1)//2 if t=='3' else d
    mm=re.match(r'Ok\((-?\d+)\)',res)
    if mm:
        ok=int(mm.group(1))==exp
        if not ok: bad+=1; print('WRONG',l.strip())
    else:
        print('NONOK',t,th,w,d,'rc='+rc,res or '(no output)')
print('wrong answers:',bad)
