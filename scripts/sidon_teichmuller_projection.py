"""Projections of a Teichmuller set onto a smaller power of `Z/8`.

Usage: python scripts/sidon_teichmuller_projection.py M TRIALS      (M = 3 or 6; M = 6 with 120 trials: minutes)

The Teichmuller set `T` of the Galois ring `R` of `8^M` elements (the `2^M` roots of
`x^(2^M) = x`, written as vectors of `(Z/8)^M`) is a Sidon set of `R`: the script checks it. For a
free submodule `K` of rank `M/3`, the image of `T` in `R / K = (Z/8)^(2M/3)` has `2^M` elements,
the square root of the order of that group, when the projection is injective on `T`. The script
counts, for many `K`, the pairs of pairs of `T` (doubles included) whose sums agree modulo `K`:
zero would mean a Sidon set of `sqrt(n)` elements. `K` is drawn at random (type 0), or as the
multiples of one unit by the Teichmuller elements of the subring with `8^(M/3)` elements (type 1).
It prints the count expected for a random set, the best count, and the least, median and largest
count of each type. With seed 1: `3 400` gives best 4 (4, 6, 14 for both types, about 10 expected);
`6 120` gives 440, 482, 594 (type 0) and 414, 474, 954 (type 1), about 528 expected.
Section "More attempts" of notes/problems/green31-above-cube-root.md.
"""
import sys, random, itertools
from collections import Counter
m=int(sys.argv[1]); trials=int(sys.argv[2])
F={3:[1,1,0,1],6:[1,1,0,0,0,0,1],9:[1,0,0,0,1,0,0,0,0,1]}[m]  # x^3+x+1, x^6+x+1, x^9+x^4+1 (irreducible mod 2), low->high
def mul(a,b):
    r=[0]*(2*m-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%8
    for d in range(2*m-2,m-1,-1):
        c=r[d]
        if c:
            for i in range(m+1): r[d-m+i]=(r[d-m+i]-c*F[i])%8
    return tuple(r[:m])
def pw(a,e):
    res=tuple([1]+[0]*(m-1)); b=a
    while e:
        if e&1: res=mul(res,b)
        b=mul(b,b); e>>=1
    return res
q=1<<m
T=set()
for bits in range(q):
    a=tuple((bits>>i)&1 for i in range(m))
    T.add(pw(a,q*q))
T=sorted(T); assert len(T)==q
add=lambda a,b: tuple((x+y)%8 for x,y in zip(a,b))
sums=[add(T[i],T[j]) for i in range(q) for j in range(i,q)]
assert len(set(sums))==len(sums)  # T is Sidon in R (doubles included)
def span(gens):
    K={tuple([0]*m)}
    for g in gens:
        new=set()
        for k in K:
            cur=k
            for _ in range(8):
                new.add(cur); cur=add(cur,g)
        K=new
    return K
def collisions(K):
    Kl=list(K); c=Counter()
    for s in sums: c[min(add(s,k) for k in Kl)]+=1
    return sum(v*(v-1)//2 for v in c.values())
rank=m//3
npairs=len(sums); print('m',m,'|T|',q,'target order',8**(m-rank),'pairs(with doubles)',npairs,'random ~',npairs*npairs//(2*8**(m-rank)))
random.seed(1); best=None; hist=Counter()
def rand_unit_vec(): 
    while True:
        v=tuple(random.randrange(8) for _ in range(m))
        if any(x&1 for x in v): return v
# structured: K = R0*w, R0 = span of Teichmuller elements of the subfield of size 2^(m/3)
T0=[t for t in T if pw(t,1<<rank)==t]
for it in range(trials):
    if it%2==0:
        gens=[rand_unit_vec() for _ in range(rank)]
    else:
        w=random.choice(T[1:]); w=add(w, tuple(2*random.randrange(4) for _ in range(m)))
        gens=[mul(w,t) for t in T0 if any(t)]
    K=span(gens)
    if len(K)!=8**rank: continue
    c=collisions(K); hist[(it%2,c)]+=1
    if best is None or c<best[0]: best=(c,it%2,gens)
print('best',best[:2]); 
for typ in (0,1):
    cs=sorted(c for (t,c) in hist.elements() if t==typ)
    if cs: print('type',typ,'min/median/max',cs[0],cs[len(cs)//2],cs[-1],'n',len(cs))
