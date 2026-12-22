"""q3: best and median ns per call per arm and term from the timed A/B rows. Usage: python -P q3_an.py <q3_timed.tsv>"""
import re,sys,statistics as st
f=sys.argv[1]
d={}
ans={}
for l in open(f):
    p=l.rstrip('\n').split('\t')
    r,arm,res=p[0],p[1],p[2]
    m=re.match(r'RESULT (\S+) ns_best=\S+ rounds=\[(.*?)\] answer=(\S+) compiled=(\d)',res)
    t=m.group(1); rounds=[float(x) for x in m.group(2).split(',')]
    d.setdefault((t,arm),[]).extend(rounds)
    ans.setdefault(t,set()).add((arm,m.group(3),m.group(4)))
print("term arm n best median max spread(max/min) | ratio B/A best, median")
for t in ['factorial','fib','gcd','sum','straight_line','inc']:
    a=d[(t,'A')];b=d[(t,'B')]
    for arm,x in (('A',a),('B',b)):
        print(t,arm,len(x),"best %.2f med %.2f max %.2f spread %.1f%%"%(min(x),st.median(x),max(x),(max(x)/min(x)-1)*100))
    print(t,"ratio best %.3f median %.3f"%(min(b)/min(a),st.median(b)/st.median(a)), sorted(ans[t]))
