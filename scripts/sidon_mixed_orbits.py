"""Unions of orbits of the units of the field F of 2^k elements in W2(F) x F = (Z/4)^k x (Z/2)^k
(Witt coordinates (c0, c1) for the first factor), for the actions
t . (c0, c1, x) = (t c0, t^2 c1, t^w x), w = 0, ..., 2^k - 2: the largest union that is a Sidon
set in the sense of Babai and Sos, by a depth-first search over the orbits.

Usage: python3 scripts/sidon_mixed_orbits.py K        (K = 3 takes a few minutes)
"""
import sys
from itertools import combinations
IRR={2:0b111,3:0b1011,4:0b10011,5:0b100101}
k=int(sys.argv[1]); q=1<<k; m=IRR[k]
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a&q: a^=m
    return r
def pw(a,e):
    r=1
    for _ in range(e): r=mul(r,a)
    return r
def add(u,v): return (u[0]^v[0], u[1]^v[1]^mul(u[0],v[0]), u[2]^v[2])
def sidon_add(S,P,D,o):
    # try to add orbit o; return undo list or None
    newP=[]; newD=[]; ok=True
    cur=list(S)
    for x in o:
        dx=add(x,x)
        if dx in P: ok=False;break
        for b in cur:
            s=add(x,b)
            if s in P or s in D: ok=False;break
            P.add(s); newP.append(s)
        if not ok: break
        D[dx]=D.get(dx,0)+1; newD.append(dx); cur.append(x)
    if not ok:
        for s in newP: P.discard(s)
        for d in newD:
            D[d]-=1
            if D[d]==0: del D[d]
        return None
    return (newP,newD)
for w in range(0,q-1):
    seen=set(); orbs=[]
    for c0 in range(q):
        for c1 in range(q):
            for x in range(q):
                e=(c0,c1,x)
                if e in seen: continue
                o=[]; 
                for t in range(1,q):
                    f=(mul(t,c0),mul(mul(t,t),c1),mul(pw(t,w),x))
                    if f not in seen: seen.add(f); o.append(f)
                orbs.append(o)
    best=[0,None]
    def dfs(i0,S,P,D,chosen):
        if len(S)>best[0]: best[0]=len(S); best[1]=list(chosen)
        for i in range(i0,len(orbs)):
            u=sidon_add(S,P,D,orbs[i])
            if u is None: continue
            S.extend(orbs[i]); chosen.append(i)
            dfs(i+1,S,P,D,chosen)
            chosen.pop(); del S[len(S)-len(orbs[i]):]
            for s in u[0]: P.discard(s)
            for d in u[1]:
                D[d]-=1
                if D[d]==0: del D[d]
    dfs(0,[],set(),{},[])
    print(f"k={k} w={w}: orbits {len(orbs)}, best union {best[0]}:", [orbs[i][0] for i in best[1]], [len(orbs[i]) for i in best[1]], flush=True)
