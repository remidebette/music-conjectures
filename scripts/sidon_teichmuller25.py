"""The Teichmüller set of the Galois ring GR(25, m) and Sidon sets in the sense of Babai and Sós.

Witt vectors of length two over F_{5^m}: the lifts (x, 0) add as (a + b, C(a, b)), with the carry
C(a, b) = (a^5 + b^5 - (a + b)^5) / 5 = -s P (s^2 - P), where s = a + b and P = a b. For each m
this prints how many sums of two lifts are shared, the largest Sidon subset that a random greedy
choice finds, and whether the half set (one element of each pair {x, -x}) is a Sidon set.
For p = 3 the half set is a Sidon set for every m (MusicConjectures/Chords/SidonClocksOfNine.lean).
Search, not proof. Used for notes/problems/green31-sidon-open-region.md.

Use: python3 scripts/sidon_teichmuller25.py
"""
import itertools, random, sys
p=5
def field(m, mod):  # mod: coefficients of monic poly, low to high, length m
    els=list(itertools.product(range(p),repeat=m))
    def add(a,b): return tuple((x+y)%p for x,y in zip(a,b))
    def mul(a,b):
        r=[0]*(2*m-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
        for d in range(2*m-2,m-1,-1):
            c=r[d]; r[d]=0
            for i in range(m): r[d-m+i]=(r[d-m+i]-c*mod[i])%p
        return tuple(r[:m])
    return els,add,mul
def run(m,mod):
    els,add,mul=field(m,mod)
    def sc(c,a):
        r=tuple([0]*m)
        for _ in range(c%p): r=add(r,a)
        return r
    def pw(a,e):
        r=tuple([1]+[0]*(m-1))
        for _ in range(e): r=mul(r,a)
        return r
    def carry(a,b):
        t=add(add(mul(pw(a,4),b),sc(2,mul(pw(a,3),pw(b,2)))),add(sc(2,mul(pw(a,2),pw(b,3))),mul(a,pw(b,4))))
        return sc(p-1,t)
    n=len(els); idx={e:i for i,e in enumerate(els)}
    sums={}
    for i in range(n):
        for j in range(i,n):
            s=(add(els[i],els[j]),carry(els[i],els[j]))
            sums.setdefault(s,[]).append((i,j))
    coll=[L for L in sums.values() if len(L)>1]
    print(f"m={m}: Teichmüller set {n} elements, sums with collisions {len(coll)}, largest class {max(map(len,sums.values()))}")
    # conflicts: a subset S is Sidon iff no class has two pairs inside S
    # local search for the largest Sidon subset
    pairs_by_el=[[] for _ in range(n)]
    for L in coll:
        for (i,j) in L: pairs_by_el[i].append(L); pairs_by_el[j].append(L)
    best=[]
    for rep in range(300 if n<200 else 40):
        order=list(range(n)); random.shuffle(order); S=set()
        for x in order:
            S.add(x); ok=True
            for L in pairs_by_el[x]:
                if sum(1 for (i,j) in L if i in S and j in S)>1: ok=False;break
            if not ok: S.discard(x)
        if len(S)>len(best): best=sorted(S)
    print(f"   largest Sidon subset found by greedy: {len(best)} (sqrt of group order = {p**m})")
    # half set: x with first nonzero coordinate in 1..2
    half=[i for i,e in enumerate(els) if all(c==0 for c in e) or next(c for c in reversed(e) if c)<=2]
    bad=sum(1 for L in coll if sum(1 for (i,j) in L if i in half and j in half)>1)
    print(f"   half set {len(half)} elements: classes with two pairs inside: {bad}")
random.seed(1)
run(1,[0])        # F_5 = F_5[x]/(x)
run(2,[2,1])      # x^2+x+2
run(3,[1,1,0])    # x^3+x+1
