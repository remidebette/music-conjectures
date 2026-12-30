# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""EqualThirds720 (60 onsets on 720 pulses, one side with equal classes modulo 3): the contradictory sets of orders.

A solver chooses which orders occur, under the rules that a pair with a side that does not tile obeys; a linear
program on the numbers of pairs by class and by order refutes the choice; a smallest contradictory part of it becomes a
clause; and so on until no choice is left. Then clauses that are not needed are dropped. Floating point: nothing
here is trusted. `fuglede_equal_thirds.py` finds exact certificates and writes the Lean files.

    uv run scripts/fuglede_equal_thirds_search.py 33 600 500     (pattern 33, 35 or 37; seconds for each part)

writes out/equal_thirds_33.json, a list of clauses: pairs of ((side, order), occurs).
"""
import json
import random
import sys
import time
from math import gcd
from multiprocessing import Pool

import highspy
import numpy as np
from ortools.sat.python import cp_model

D=[1,2,4,5,8,10,16,20,40,80]
def mu(n):
    r,p=1,2
    while n>1:
        if n%p==0:
            n//=p
            if n%p==0: return 0
            r=-r
        p+=1
    return r
def ram(q,m):
    g=gcd(q,m); return sum(mu(q//e)*e for e in range(1,g+1) if g%e==0)
R={(d,e):ram(d,80//e) for d in D for e in D}
PH={d:sum(1 for i in range(1,d+1) if gcd(i,d)==1) for d in D}
FAM=['S0','S1','S2','C0','C1','C2','X01','X02','X12','B1','B3','B9']
NOONE={'S0','S1','S2','X01','X02','X12','B1','B3'}
V=[(f,d) for f in FAM for d in D if not(d==1 and f in NOONE)]
I={v:i for i,v in enumerate(V)}
class Prob:
    def __init__(self,idx):
        self.c={33:(4,4,12),35:(4,8,8),37:(5,5,10)}[idx];
        c=self.c; a=self.a=[3*x for x in c]
        n=len(V); self.n=n
        def lin(f,d):
            z=np.zeros(n,int)
            for e in D:
                if (f,e) in I: z[I[f,e]]=R[d,e]
            return z
        self.base=[]; self.cond={}
        def al(z,b,eq,tag): self.base.append((z,int(b),eq,tag))
        def cd(lit,z,b,eq,tag): self.cond.setdefault(lit,[]).append((z,int(b),eq,tag))
        def tot(f,v):
            z=np.zeros(n,int)
            for d in D:
                if (f,d) in I: z[I[f,d]]=1
            al(z,v,True,'T'+f)
        for s in range(3): tot(f'S{s}',3*c[s]*(c[s]-1)); tot(f'C{s}',6*c[s]**2)
        for s,q in((0,1),(0,2),(1,2)): tot(f'X{s}{q}',2*a[s]*a[q])
        z=np.zeros(n,int)
        for d in D[1:]: z[I['B1',d]]=1; z[I['B3',d]]=1
        al(z,1140,True,'TB'); tot('B9',2400)
        for d in D:
            S=[lin(f'S{s}',d) for s in range(3)]; C=[lin(f'C{s}',d) for s in range(3)]
            for s in range(3):
                k=a[s]*PH[d]
                al(S[s],-k,False,f'pS{s}_{d}'); al(2*S[s]-C[s],-2*k,False,f'cu{s}_{d}'); al(C[s]+S[s],-k,False,f'cl{s}_{d}')
                cd(('B9',d),2*S[s]-C[s],-2*k,True,f'cu{s}_{d}')
            h=[S[s]+C[s] for s in range(3)]; hk=[a[s]*PH[d] for s in range(3)]
            x={(s,q):lin(f'X{s}{q}',d) for s,q in((0,1),(0,2),(1,2))}
            X2=lambda s,q:x[min(s,q),max(s,q)]
            for s,q in((0,1),(0,2),(1,2)):
                al(h[s]+h[q]-X2(s,q),-hk[s]-hk[q],False,f'xm{s}{q}_{d}'); al(h[s]+h[q]+X2(s,q),-hk[s]-hk[q],False,f'xp{s}{q}_{d}')
                if d>1:
                    cd(('B3',d),h[s]-h[q],hk[q]-hk[s],True,f'he{s}{q}_{d}')
                    cd(('B3',d),h[s]+h[q]-X2(s,q),-hk[s]-hk[q],True,f'xm{s}{q}_{d}')
            for s in range(3):
                q,w=[i for i in range(3) if i!=s]
                if d>1: cd(('B1',d),2*h[s]+X2(s,q)+X2(s,w),-2*hk[s],True,f'z{s}_{d}')
            al(sum(h)+sum(x.values()),-sum(hk),False,f'pA{d}'); al(2*sum(h)-sum(x.values()),-2*sum(hk),False,f'pA{3*d}')
            b1,b3,b9=lin('B1',d),lin('B3',d),lin('B9',d); k=60*PH[d]
            al(b1,-k,False,f'pb{d}'); al(2*b1-b3,-2*k,False,f'pB{9*d}'); al(b1+b3,-k,False,f'pg{d}')
            al(2*(b1+b3)-b9,-2*k,False,f'pB{3*d}'); al(b1+b3+b9,-k,False,f'pB{d}')
            for s in range(3):
                cd((f'C{s}',d),2*(b1+b3)-b9,-2*k,True,f'pB{3*d}')
                if d>1: cd((f'S{s}',d),b1+b3+b9,-k,True,f'pB{d}')
            for f in('X01','X02','X12'):
                if d>1: cd((f,d),2*b1-b3,-2*k,True,f'pB{9*d}')
            if d==1:
                al(2*(b1+b3)-b9,-2*k,True,'pB3eq')
                for s in range(3): al(2*S[s]-C[s],-2*a[s],True,f'cu{s}_1eq')
occ={}
for f,d in V:
    side='B' if f[0]=='B' else 'A'; o=d*(1 if f[0]=='S' or f=='B1' else 3 if f[0]=='C' or f=='B3' else 9)
    occ.setdefault((side,o),[]).append((f,d))
INF=highspy.kHighsInf
ST=list(occ)
def rows(p,st):
    rs=list(p.base)
    for v,val in st.items():
        z=np.zeros(p.n,int)
        for w in occ[v]: z[I[w]]=1
        if val:
            rs.append((z,2,False,f'u{v[0]}{v[1]}'))
            seen=set()
            for w in occ[v]:
                for r in p.cond.get(w,[]):
                    if r[3] not in seen: seen.add(r[3]); rs.append(r)
        else: rs.append((z,0,True,f'z{v[0]}{v[1]}'))
    return rs
def solve(p,rs):
    """maximum t<=1 such that the present orders have at least 2t pairs; <1 (or infeasible) is a contradiction"""
    n=p.n; m=len(rs)
    sc=[max(1,int(np.abs(r[0]).max())) for r in rs]
    M=np.zeros((m,n+1)); lo=np.zeros(m); hi=np.full(m,INF)
    for i,((c,b,eq,tag),s) in enumerate(zip(rs,sc)):
        M[i,:-1]=c/s
        if tag[0]=='u': M[i,-1]=-b/s; lo[i]=0
        else: lo[i]=b/s
        if eq: hi[i]=b/s
    lp=highspy.HighsLp(); lp.num_col_,lp.num_row_=n+1,m
    lp.col_cost_=np.r_[np.zeros(n),-1.0]; lp.col_lower_=np.zeros(n+1); lp.col_upper_=np.r_[np.full(n,INF),1.0]
    lp.row_lower_,lp.row_upper_=lo,hi
    nz=[np.nonzero(r)[0] for r in M]
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_=np.r_[0,np.cumsum([len(j) for j in nz])]; lp.a_matrix_.index_=np.concatenate(nz); lp.a_matrix_.value_=np.concatenate([M[i,j] for i,j in enumerate(nz)])
    h=highspy.Highs(); h.setOptionValue("output_flag",False); h.setOptionValue("threads",1); h.passModel(lp); h.run()
    s=h.getModelStatus()
    if s==highspy.HighsModelStatus.kInfeasible:
        return -1.0
    elif s==highspy.HighsModelStatus.kOptimal:
        return -h.getInfo().objective_function_value
    return 1.0
PB={}
def bad(p,lits):
    return solve(p,rows(p,dict(lits)))<1-1e-6
def core(a):
    idx,lits,seed=a
    if idx not in PB: PB[idx]=Prob(idx)
    p=PB[idx]; r=random.Random(seed); L=list(lits)
    if not bad(p,L): return None
    r.shuffle(L)
    # false literals first or not, at random
    m=r.random()
    if m<.4: L.sort(key=lambda x:x[1])
    elif m<.6: L.sort(key=lambda x:not x[1])
    k=8; i=0
    while i<len(L):
        k=min(k,len(L)-i)
        c=L[:i]+L[i+k:]
        if bad(p,c): L=c; k=min(8,k*2)
        elif k>1: k=k//2
        else: i+=1; k=4
    return tuple(sorted(L))
def sat(cls,seed):
    m=cp_model.CpModel(); x={v:m.new_bool_var(f'{v[0]}{v[1]}') for v in ST}
    F=lambda s,o:x[s,o] if (s,o) in x else 0
    lit=lambda v,b:x[v] if b else x[v].Not()
    for s in 'AB':
        for M,q in((80,(1,3,9)),(144,(1,5))):
            t=[]
            for d in range(2,M+1):
                if M%d==0:
                    y=m.new_bool_var(''); t.append(y)
                    for p in q:
                        if (s,d*p) in x: m.add_implication(y,x[s,d*p].Not())
            m.add_bool_or(t)
        for p,e,k in((2,4,2),(3,2,1),(5,1,1)): m.add(sum(F(s,p**i) for i in range(1,e+1))<=k)
    for i in(3,4): m.add_bool_or([x['A',2**i*o] for o in(1,3,5,9,15,45) if ('A',2**i*o) in x])
    t=[];u=[]
    for d in D[1:]:
        y=m.new_bool_var(''); t.append(y); m.add_implication(y,x['B',9*d].Not()); m.add_bool_or([y.Not(),x['B',d],x['B',3*d]])
        z=m.new_bool_var(''); u.append(z); m.add_implication(z,x['A',3*d].Not()); m.add_implication(z,x['A',d])
    m.add_bool_or(t); m.add_bool_or(u)
    for c in cls: m.add_bool_or([lit(v,not b) for v,b in c])
    s=cp_model.CpSolver(); s.parameters.random_seed=seed; s.parameters.num_workers=4; s.parameters.randomize_search=True
    r=s.solve(m)
    if r==cp_model.INFEASIBLE: return None
    return [(v,bool(s.value(x[v]))) for v in ST]
def search(idx,lim):
    t0=time.time(); cls=set(); it=0; W=6
    with Pool(W) as po:
        while True:
            M=sat(cls,it); it+=1
            if M is None: print(idx,'no choice left',len(cls),'clauses, %.0fs'%(time.time()-t0),flush=True); return cls
            if time.time()-t0>lim: raise SystemExit(f'{len(cls)} clauses, choices are left')
            r=po.map(core,[(idx,M,it*100+j) for j in range(2*W)],chunksize=1)
            if None in r: raise SystemExit(f'not refuted: {[v for v,b in M if b]}')
            cls|=set(r)
def shorten(cls,lim):
    t0=time.time(); S={frozenset(c) for c in cls}
    S=sorted((c for c in S if not any(d<c for d in S)),key=len,reverse=True); k=len(S)//4; i=0
    while time.time()-t0<lim and i<len(S):
        k=min(k,len(S)-i); c=S[:i]+S[i+k:]
        if sat(c,1) is None: S=c
        elif k>1: k//=2
        else: i+=1
    return [sorted(c) for c in S]
if __name__=='__main__':
    idx=int(sys.argv[1]); S=shorten(search(idx,float(sys.argv[2])),float(sys.argv[3]))
    json.dump(S,open(f'out/equal_thirds_{idx}.json','w')); print(len(S),'clauses kept')
