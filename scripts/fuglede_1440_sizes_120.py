# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""Pair counts for 120 onsets on 1440 pulses, with the sizes of the classes modulo 5 given on both sides.

The same as `fuglede_1440_sizes_60.py` for 120 onsets. Used by `fuglede_1440_all_120.py`.

Floating point: nothing here is trusted, and nothing is proved by it. Method and results: "1440 pulses" in
`notes/problems/fuglede-single-prime.md`.

    uv run scripts/fuglede_1440_sizes_120.py 600      # seconds for each pattern, 16 workers

reads out/pair_clauses_1440_120.json (`fuglede_pair_clauses.py 1440 120`), writes out/p120_*.json.
"""
import sys, json, time, random
from math import gcd
import numpy as np
import fuglede_pair_clauses as F
from pathlib import Path
N,K,p,c=1440,120,5,24
def parts(n,k,mx):
    if k==1:
        if 1<=n<=mx: yield (n,)
        return
    for a in range(min(mx,n-k+1),0,-1):
        if a*k<n: break
        for r in parts(n-a,k-1,a): yield (a,)+r
def patterns(kind='none'):
    from functools import reduce
    from collections import defaultdict
    P=list(parts(K,p,72)); by=defaultdict(list); out=set()
    for b in P: by[reduce(gcd,b)].append(b)
    for a in P:
        for g,B in by.items():
            if any(((x-a[0])*g)%K for x in a): continue
            for b in B:
                t=a[0]*b[0]%K
                if t%c or any(((y-b[0])*a[0])%K for y in b): continue
                for m in range((t//c)or p,c+1,p):
                    if min(a)*min(b)>=c*m and not all(x*y==c*m for x in a for y in b): out.add(tuple(sorted((a,b))))
    e=(c,)*p
    if kind=='equal': return [(e,e)]
    return sorted(x for x in out if (e in x)==(kind=='one') and x!=(e,e))
R=None
def start(a,b):
    global R
    R=F.Rows(N,K); q=R.p
    def ev(v,s): x,y=divmod(v,s); return y*(x+1)**2+(s-y)*x*x
    cc,c0=q.agree[p]
    R.extra={}
    for side,z in(('A',a),('B',b)):
        rows=[(cc,sum(x*x for x in z)-c0,True)]
        for s in q.divisors:
            if s%p==0 and s>p:
                m,m0=q.agree[s]; rows.append((m,sum(ev(x,s//p) for x in z)-m0,False))
        R.extra[side]=rows
    from itertools import combinations
    def ls(K_,s_,M_,c_):
        """least sum of squares of s_ numbers >= 0, all = c_ modulo M_, with sum K_"""
        y=K_-c_*s_
        if y<0 or y%M_: return None
        x,y=divmod(y//M_,s_); return y*(c_+M_*(x+1))**2+(s_-y)*(c_+M_*x)**2
    for q_,e_ in q.f.items():
        for s in q.orders:
            if s%q_==0: continue
            for t in range(1,e_+1):
                for T in combinations(range(1,e_+1),t):
                    gr=[[d*q_**i] for d in q.divisors if s%d==0 and d>1 for i in T]; M_=q_**t; m,m0=q.agree[s]
                    vals=[v for v in (ls(K,s,M_,c_) for c_ in range(M_)) if v is not None]
                    if t>1: R.rows.append((('level',q_,s,T),0*m if not vals else np.array(m,int),1 if not vals else min(vals)-m0,False,(),tuple(map(tuple,gr)),False))
                    if s%p==0 and s>p:
                        for side,z in(('A',a),('B',b)):
                            vals=[sum(v) for v in ([ls(x,s//p,M_,c_) for x in z] for c_ in range(M_)) if None not in v]
                            R.rows.append((('pat',side),0*m if not vals else np.array(m,int),1 if not vals else int(min(vals)-m0),False,(),tuple(map(tuple,gr)),False))
    n0=len(R.rows)
    for side in 'AB':
        for m,b0,eq in R.extra[side]: R.rows.append((('pat',side),np.array(m,int),int(b0),eq,(),(),False))
    R.scale=np.array([max(1,abs(r[1]).max()) for r in R.rows],float)
    R.matrix=np.array([r[1] for r in R.rows])/R.scale[:,None]; R.low=np.array([r[2] for r in R.rows])/R.scale
    old=R.active
    def active(state,side,only):
        return [i for i in old(state,side,only) if R.rows[i][0][0]!='pat' or R.rows[i][0][1]==side]
    R.active=active; F.R=R
def go(arg):
    (a,b),lim=arg; start(a,b); q=R.p; t=time.time()
    raw=json.loads(Path('out/pair_clauses_1440_120.json').read_text())
    cl={tuple((s,d,v) for s,d,v in x):1 for x,_,_ in raw}   # true without a pattern
    n0=len(cl); r=0
    for w in (('A',False),('B',False),('A',True)):
        if R.bad([],*w): return a,b,'closed at once',0,0
    while True:
        r+=1; ch=F.sat(q,cl,random.randrange(10**6),1)
        if ch is None: return a,b,'closed',len(cl)-n0,round(time.time()-t)
        for _ in range(3):
            f=F.core((ch,random.randrange(10**9)))
            if f is None: return a,b,'NOT REFUTED '+str([(s,d) for s,d,v in ch if v]),len(cl)-n0,round(time.time()-t)
            cl[f[0]]=1
        if r%50==0: Path('out/p120_'+'_'.join(map(str,a+b))+'.json').write_text(json.dumps(list(cl)[n0:]))
        if time.time()-t>lim: return a,b,'time',len(cl)-n0,round(time.time()-t)
if __name__=='__main__':
    from multiprocessing import Pool
    P=patterns(); print(len(P),'patterns',flush=True)
    with Pool(16) as pool:
        for x in pool.imap_unordered(go,[(z,float(sys.argv[1])) for z in P]): print(*x,flush=True)
