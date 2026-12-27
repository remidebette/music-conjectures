# Checks for the write-up: (1) the pairing lemma on small groups, (2) the odd-order construction end to end,
# (3) the exponent of the odd-order bound.
import itertools, math, sys
from math import log

def is_bs_sidon(S, mods):
    """Babai-Sos: a+b=c+d forces {a,b}={c,d} or (a=b and c=d)."""
    S = list(S); seen = {}; doubles = set()
    add = lambda x, y: tuple((u+v) % m for u, v, m in zip(x, y, mods))
    for x in S: doubles.add(add(x, x))
    for i in range(len(S)):
        for j in range(i+1, len(S)):
            s = add(S[i], S[j])
            if s in doubles or s in seen: return False
            seen[s] = 1
    return True

# --- finite fields F_{p^e} as tuples over Z/p (small) ---
IRR = {(2,1):[1,1],(2,2):[1,1,1],(2,3):[1,1,0,1],(3,1):[1,1],(3,2):[1,0,1],(3,3):[1,2,0,1],(5,1):[1,1],(5,2):[2,0,1],(2,4):[1,1,0,0,1],(3,4):[2,1,0,0,1]}
class GF:
    def __init__(s,p,e): s.p=p; s.e=e; s.irr=IRR[(p,e)]; s.els=list(itertools.product(range(p),repeat=e))
    def add(s,x,y): return tuple((a+b)%s.p for a,b in zip(x,y))
    def mul(s,x,y):
        r=[0]*(2*s.e-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y): r[i+j]=(r[i+j]+a*b)%s.p
        for d in range(2*s.e-2,s.e-1,-1):
            c=r[d]
            if c:
                for t in range(s.e+1): r[d-s.e+t]=(r[d-s.e+t]-c*s.irr[t])%s.p
        return tuple(r[:s.e])
    def neg(s,x): return tuple((-a)%s.p for a in x)

def field_sidon(p,u):
    """{(y,y^2)} (p odd) or {(y,y^3)} (p=2) in F_{p^u}^2, as tuples over Z/p of length 2u."""
    F=GF(p,u)
    if p==2: return [y+F.mul(y,F.mul(y,y)) for y in F.els]
    return [y+F.mul(y,y) for y in F.els]

def int_sidon(N):
    """greedy Sidon set of integers below N (any Sidon set does for a check)"""
    A=[]; diffs=set()
    for x in range(N):
        d={x-a for a in A}
        if d & diffs: continue
        A.append(x); diffs|=d
    return A

def box_sidon(ds):
    """Sidon set in prod Z/d_i from integers below prod ceil(d_i/2), written in mixed radix."""
    L=[(d+1)//2 for d in ds]; N=math.prod(L); out=[]
    for x in int_sidon(N):
        v=[]
        for l in L: v.append(x%l); x//=l
        out.append(tuple(v))
    return out

def pairing(X, Y, p, c, half=False):
    """points (x, y, i(x) j(y)) with i, j injective into F_{p^c}; half: j avoids pairs {z,-z}."""
    F=GF(p,c); I=F.els[:len(X)]
    if half:
        J=[]; 
        for z in F.els:
            if F.neg(z) not in J or z==F.neg(z): J.append(z)   # keeps 0 and one of each pair
        J=[z for z in J]
    else: J=F.els
    assert len(X)<=len(F.els) and len(Y)<=len(J), (len(X),len(Y),len(J))
    return [x+y+F.mul(i,j) for x,i in zip(X,I) for y,j in zip(Y,J)]

print("== pairing lemma, small cases ==")
# odd: (Z/5)^2 x (Z/3)^2 x Z/5
X=field_sidon(5,1); Y=field_sidon(3,1); S=pairing(X,Y,5,1); mods=[5,5,3,3,5]
print("(Z/5)^3 x (Z/3)^2:", len(S), is_bs_sidon(S,mods), "product alone:", is_bs_sidon([x+y for x in X for y in Y],[5,5,3,3]))
# mixed 2 and 3, pairing in the 3-part: (Z/2)^4 x (Z/3)^2 x (Z/3)^2
X=field_sidon(2,2); Y=field_sidon(3,1); mods=[2]*4+[3]*2+[3]*2
S=pairing(X,Y,3,2,half=True); print("(Z/2)^4 x (Z/3)^4, j without opposite pairs:", len(S), is_bs_sidon(S,mods))
S=pairing(X,Y,3,2,half=False); print("   same with j = 0, 1, 2 (opposite pair 1, 2):", len(S), is_bs_sidon(S,mods))
# pairing in the 2-part: (Z/3)^2 x (Z/2)^2 x (Z/2)^2
X=field_sidon(3,1); Y=field_sidon(2,1); S=pairing(X,Y,2,2); print("(Z/3)^2 x (Z/2)^4:", len(S), is_bs_sidon(S,[3,3,2,2,2,2]))
# m = 3 of the mixed family: (Z/2)^6 x (Z/3)^6: X in (Z/2)^6 (8), Y in (Z/3)^2 (3), M = F_81
X=field_sidon(2,3); Y=field_sidon(3,1); S=pairing(X,Y,3,4,half=True); print("(Z/2)^6 x (Z/3)^6:", len(S), is_bs_sidon(S,[2]*6+[3]*6))

print("== odd order, end to end ==")
def odd_construct(factors):
    """factors: odd prime powers. Returns (mods, S, case)."""
    threes=[q for q in factors if q==3]; cop=sorted(q for q in factors if q%3); pw=[q for q in factors if q%3==0 and q>3]
    merged=[]; a=len(threes)
    while a and cop: merged.append(3*cop.pop()); a-=1
    K=merged+cop+pw
    if a==0:
        return K, box_sidon(K), "A"
    best=None
    # E: all box
    mods=K+[3]*a; S=box_sidon(mods); best=(mods,S,"E")
    # F: field in (Z/3)^(2u)
    u=a//2
    if u>=1 and u<=3:
        S=[tuple([0]*len(K))+y+tuple([0]*(a-2*u)) for y in field_sidon(3,u)]
        if len(S)>len(best[1]): best=(K+[3]*a,S,"F")
    # P: pairing
    X0=box_sidon(K) if K else [()]
    for u in range(0,4):
        for c in range(max(u,1),5):
            if 2*u+c>a or (3,c) not in IRR or (u and (3,u) not in IRR): continue
            Y=field_sidon(3,u) if u else [()]
            X=X0[:3**c]
            S=[s+tuple([0]*(a-2*u-c)) for s in pairing(X,Y,3,c)]
            if len(S)>len(best[1]): best=(K+[3]*(2*u)+[3]*c+[3]*(a-2*u-c),S,"P u=%d c=%d"%(u,c))
    return best
eta=0.34095
tests=[[3,3,3,5],[3,3,3,3,9],[3,3,3,9,9],[3,3,3,3,3,9],[3,3,5,7],[3]*5+[9],[3,3,3,27],[3,3,3,3,25],[3]*4+[9,9],[3,3,3,5,5,5],[3]*6+[9],[3]*5+[9,9],[9,9,9],[5,5,5,5],[3]*4+[5,9],[3]*7]
for f in tests:
    mods,S,case=odd_construct(f); n=math.prod(f)
    ok=is_bs_sidon(S,mods) if len(S)<1500 else None
    print(f, "n=%d"%n, "case",case, "|S|=%d"%len(S), "Sidon",ok, "n^(1/3)=%.1f"%n**(1/3), "n^eta/18=%.2f"%(n**eta/18))

print("== exponent ==")
al=log(2)/(2*log(3)); be=log(5)/(2*log(9)); worst=(1,None)
for i in range(1,100001):
    t=i/100000; x=be*(1-t)
    E=al*t+x; F=t/2; K=x
    P=(t+x)/2 if t/3<=x<=t else (x+t/3 if x<t/3 else 0)
    f=max(E,F,K,P)
    if f<worst[0]: worst=(f,t)
print("alpha=%.6f beta=%.6f min over t of the best exponent: %.5f at t=%.4f; case A exponent %.5f"%(al,be,worst[0],worst[1],log(3)/(2*log(5))))

# --- forced pairing cases and the mixed family ---
# forced pairing case of the odd-order construction: (Z/9)^2 x (Z/3)^4 and (Z/15)^2 x (Z/3)^5
for K,a,u,c in [([9,9],4,1,2),([15,15],5,1,3),([9,9,9],5,1,3),([9,27],6,2,2)]:
    X0=box_sidon(K); Y=field_sidon(3,u); X=X0[:3**c]
    S=[s+tuple([0]*(a-2*u-c)) for s in pairing(X,Y,3,c)]
    mods=K+[3]*a; n=math.prod(mods)
    print(K,"x (Z/3)^%d"%a,"n=%d"%n,"|X|=%d |Y|=%d |S|=%d"%(len(X),len(Y),len(S)),"Sidon",is_bs_sidon(S,mods),"n^(1/3)=%.1f"%n**(1/3))
# sizes of the general construction for (Z/2)^(2m) x (Z/3)^(2m)
for m in range(1,13):
    u=-(-2*m//3)-1; c=2*m-2*u
    assert 3**u<=(3**c+1)//2 and 2**m<=3**c
    n=36**m; s=2**m*3**u
    print("m=%d size %d  n^(1/3)=%.0f  exponent %.4f"%(m,s,n**(1/3),math.log(s)/math.log(n)))
