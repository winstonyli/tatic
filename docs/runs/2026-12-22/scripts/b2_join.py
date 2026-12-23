# join d23_family.tsv (older tree attempts) with z3_typed_out.txt (41b082bc skips) per term; print diffs
import re,collections
R="docs/runs/"  # run from the repo root
d={}
pos=0
for l in open(R+"2026-12-21/d23_family.tsv").read().split("\n")[1:]:
    if not l: continue
    f=l.split("\t")
    att=[a.strip() for a in f[5].split("|")] if len(f)>5 and f[5] else []
    pos+=1
    d[pos]=(f[1],f[2:5]+[f[0]],att)
z={}
for l in open(R+"2026-12-22/z3_typed_out.txt"):
    if l.startswith("Z3T\t"):
        f=l.rstrip("\n").split("\t"); z[int(f[1])]=f[2] if len(f)>2 else ""
print(len(d),len(z))
tot_d=sum(len(a) for _,_,a in d.values()); print("d23 attempts",tot_d)
nonk=sum(1 for _,_,a in d.values() for x in a if not x.startswith("Outside(Kind)"))
print("d23 nonKind attempts",nonk)
zs=sum(v.split().count("SKIP") for v in z.values()); print("z3 SKIP",zs)
print("d23 terms w/ attempts",sum(1 for _,_,a in d.values() if a),"z3 terms w/ ENTRY",sum(1 for v in z.values() if "ENTRY" in v))
diff=[]
for k in sorted(d):
    ds=sum(1 for x in d[k][2] if not x.startswith("Outside(Kind)"))
    s=z[k].split().count("SKIP")
    if ds!=s: diff.append((k,ds,s,d[k][0],d[k][2],z[k]))
print(len(diff),"terms differ; sum d",sum(x[1] for x in diff),"sum z",sum(x[2] for x in diff))
print("--- diffs with columns written,typed_at,extra,k")
for x in diff:
    k=x[0]; print(k, d[k][1], x[1]-x[2])
ex=collections.Counter()
for k in d:
    ds=sum(1 for a in d[k][2] if not a.startswith("Outside(Kind)")); s=z[k].split().count("SKIP")
    e=d[k][1][2]; ex[(e!="0", ds==s)]+=1
print("(extra>0, equal) counts",dict(ex))
