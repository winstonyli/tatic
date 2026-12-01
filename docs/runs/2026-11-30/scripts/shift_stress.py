"""y2 stress: BDD size of terms outside the 54 rules: add(shl_k x, y), assoc/comm of add, shift-add multiplier. Interleaved order unless noted."""
import sys, time
from rules_bdd import *

def shl(t,k):
    for _ in range(k): t=("shl1",t,("0",))
    return t
def shr(t,k):
    for _ in range(k): t=("shr1",t,("0",))
    return t
X,Y,Z=("v",0),("v",1),("v",2)

def size_of(t,n,order="il",k=None,limit=3_000_000,tl=120):
    m=Mgr(limit,tl); kk=k or (max(nvars(t))+1)
    t0=time.time()
    try:
        r=evalt(m,t,n,kk,order,{})
    except Blowup:
        return None, time.time()-t0
    return m.size(r), time.time()-t0

def eqsize(a,b,n,order="il",limit=3_000_000,tl=120):
    kk=max(nvars(a)|nvars(b))+1
    m=Mgr(limit,tl); t0=time.time(); c={}
    try:
        A=evalt(m,a,n,kk,order,c); B=evalt(m,b,n,kk,order,c)
    except Blowup: return "BLOWUP", None, time.time()-t0
    return A==B, m.size(A)+m.size(B), time.time()-t0

print("== A. add(shl_k x, y) vs add(y, shl_k x), interleaved bit-major order; n=32 and 64: nodes(l+r), time")
for n in (32,64):
    for k in (0,1,2,3,4,6,8,10,12,14,16):
        if k>=n: continue
        r=eqsize(("add",shl(X,k),Y),("add",Y,shl(X,k)),n)
        print(f"n={n} k={k}: equal={r[0]} nodes={r[1]} {r[2]:.1f}s", flush=True)
print("== A2. same, but the variable order is shifted to suit k (x bit j placed with y bit j+k): shows the order is term-dependent")
def run_shifted(n,k):
    t=("add",shl(X,k),Y); m=Mgr(3_000_000,120)
    # x_j gets level 2*(j+k)+0 ; y_j gets level 2*j+1
    X_=[m.ithvar(2*(j+k)) for j in range(n)]; Y_=[m.ithvar(2*j+1) for j in range(n)]
    a=[0]*k+X_[:n-k]; c=0; r=[]
    for x,y in zip(a,Y_):
        p=m.xor(x,y); r.append(m.xor(p,c)); c=m.or_(m.and_(x,y),m.and_(p,c))
    return m.size(r)
for n,k in ((32,8),(32,12),(32,16)):
    print(f"n={n} k={k}: shifted-order nodes={run_shifted(n,k)}", flush=True)
print("== B. add(add(x,y),z) vs add(x,add(y,z)) (3 vars interleaved)")
for n in (8,16,32,64):
    r=eqsize(("add",("add",X,Y),Z),("add",X,("add",Y,Z)),n); print(f"n={n}: {r[0]} nodes={r[1]} {r[2]:.1f}s",flush=True)
print("== C. shift-add multiplier x*y built from the 8 ops (bit j of y -> mask via sub(0, shr_{n-1}(shl_{n-1-j} y)); and with shl_j x)")
def mul(n):
    acc=("0",)
    for j in range(n):
        bit=shr(shl(Y,n-1-j),n-1)            # y_j as a 0/1 word
        mask=("sub",("0",),bit)               # all-ones if y_j
        acc=("add",acc,("and",mask,shl(X,j)))
    return acc
for n in (4,5,6,7,8,9,10,11,12):
    s,dt=size_of(mul(n),n,limit=6_000_000,tl=150)
    print(f"n={n}: nodes={s} {dt:.1f}s",flush=True)
