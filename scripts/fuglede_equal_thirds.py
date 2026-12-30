# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26"]
# ///
"""Writes KnownResultsPaperLib/Combinatorics/Additive/SpectralEqualThirds/ (Sides.lean, Pat33, Pat35 and Pat37.lean).

From the clauses of `fuglede_equal_thirds_search.py` (out/equal_thirds_33.json, _35, _37): an exact certificate for
each, in natural numbers, as a combination of the inequalities of `SpectralClassRows.lean`; then a case tree on the orders
that occur, whose repeated parts are steps of their own. Nothing here is trusted: the kernel checks the files.

    uv run scripts/fuglede_equal_thirds.py
"""
import json
import sys
import time
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from multiprocessing import Pool

import highspy
import numpy as np

O=[1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,30,36,40,45,48,60,72,80,90,120,144,180,240,360,720]
IX={o:i for i,o in enumerate(O)}
D8=[2,4,5,8,10,16,20,40,80]
def P(s,o): return (0 if s=='A' else 60)+IX[o]
def N(s,o): return P(s,o)+30
ROOT=[N('A',9),N('B',3),P('B',9)]
def rules():
    R=[]
    for s in 'AB': R.append([[P(s,d*p) for p in(1,3,9)] for d in D8])
    for s in 'AB': R.append([[P(s,d*p) for p in(1,5)] for d in range(2,145) if 144%d==0])
    for s in 'AB':
        t=[2,4,8,16]; R.append([[P(s,a),P(s,b)] for i,a in enumerate(t) for b in t[i+1:]])
    for s in 'AB': R.append([[P(s,3)],[P(s,9)]])
    for e in(16,8): R.append([[N('A',e*o)] for o in(1,3,5,9,15,45)])
    R.append([x for d in D8 for x in([P('B',9*d),N('B',d)],[P('B',9*d),N('B',3*d)])])
    R.append([[P('A',3*d),N('A',d)] for d in D8])
    return R
RU=rules()
RM=[[sum(1<<k for k in c) for c in r] for r in RU]
def mask(ls): return sum(1<<k for k in ls)
def neg(k): return k+30 if k%60<30 else k-30
def bits(m):
    while m: b=m&-m; yield b.bit_length()-1; m^=b
def size(t): return 1 if t[0] in 'cr' else size(t[2])+size(t[3])
def used(t,c,r):
    if t[0]=='c': c[t[1]]=c.get(t[1],0)+1
    elif t[0]=='r': r[t[1]]=r.get(t[1],0)+1
    else: used(t[2],c,r); used(t[3],c,r)
O80=[1,2,4,5,8,10,16,20,40,80]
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
RAM=[[ram(q,80//k) for k in O80] for q in O80]
one=lambda l:[int(i==l) for i in range(9)]
th=lambda s:[int(i//3==s) for i in range(9)]
sub=lambda a,b:[x-y for x,y in zip(a,b)]
add=lambda a,b:[x+y for x,y in zip(a,b)]
ONE=[1]*9
famA=lambda l,k: l//3 if l==k else 3+l//3 if l//3==k//3 else 5+l//3+k//3
famB=lambda l,k: 0 if l==k else 1 if l//3==k//3 else 2
def shape(W,fam,sq,null,tot,n):
    g=[None]*n
    for l in range(9):
        for k in range(9):
            v=sum(a[l]*b[k] for a,b in W); f=fam(l,k)
            assert g[f] in(None,v),(W,f); g[f]=v
    if sq: assert all(a==b for a,b in W)
    return dict(W=W,g=g,sq=sq,null=null,tot=tot)
QS=((0,1),(0,2),(1,2)); sq=lambda *v:[(x,x) for x in v]
SA=[shape(sq(one(3*s),one(3*s+1),one(3*s+2)),famA,True,[],True,9) for s in range(3)]
SA+=[shape(sq(sub(one(3*s),one(3*s+1)),sub(one(3*s),one(3*s+2)),sub(one(3*s+1),one(3*s+2))),famA,True,[2],False,9) for s in range(3)]
SA+=[shape(sq(th(s)),famA,True,[],True,9) for s in range(3)]
SA+=[shape(sq(sub(th(s),th(q))),famA,True,[1],False,9) for s,q in QS]
SA+=[shape(sq(add(th(s),th(q))),famA,True,[],False,9) for s,q in QS]
SA+=[shape([(sub(th(s),th(q)),add(th(s),th(q))),(add(th(s),th(q)),sub(th(s),th(q)))],famA,False,[1],False,9) for s,q in QS]
SA+=[shape([(ONE,th(s)),(th(s),ONE)],famA,False,[0],False,9) for s in range(3)]
SA+=[shape(sq(ONE),famA,True,[0],False,9),shape(sq(*[sub(th(s),th(q)) for s,q in QS]),famA,True,[1],False,9)]
SA+=[shape([(th(s),th(q)),(th(q),th(s))],famA,False,[],True,9) for s,q in QS]
SB=[shape(sq(*map(one,range(9))),famB,True,[],False,3),
 shape(sq(*[sub(one(3*s+a),one(3*s+b)) for s in range(3) for a,b in QS]),famB,True,[2],False,3),
 shape(sq(*map(th,range(3))),famB,True,[],True,3),
 shape(sq(*[sub(th(s),th(q)) for s,q in QS]),famB,True,[1],False,3),
 shape(sq(ONE),famB,True,[0],True,3)]
CC={33:(4,4,12),35:(4,8,8),37:(5,5,10)}
class Side:
    def __init__(s,side,idx):
        s.side=side; s.sh=SA if side=='A' else SB; s.fam=famA if side=='A' else famB
        s.part=[1,1,1,3,3,3,9,9,9] if side=='A' else [1,3,9]
        s.mass=[CC[idx][l//3] for l in range(9)] if side=='A' else [20,0,0]*3
        s.rows=[]  # (name, vec91, cond)
        S=lambda w: sum(m*x for m,x in zip(s.mass,w))
        for i,h in enumerate(s.sh):
            g=h['g']; diag=sum(s.mass[l]*g[s.fam(l,l)] for l in range(9))
            def vec(q,sg): 
                v=np.zeros(91,int); v[0]=sg*RAM[q][0]*diag
                for f in range(len(g)):
                    for k in range(10): v[1+10*f+k]=sg*g[f]*RAM[q][k]
                return v
            for q in range(10):
                if h['sq']: s.rows.append((('square',i,q),vec(q,1),None))
                for k in h['null']:
                    if k==0 and q==0: continue
                    c=None if side=='B' and k==1 and q==0 else ('B' if side=='A' else 'A',3**k*O80[q])
                    for neg in ((1,) if h['sq'] else (0,1)): s.rows.append((('null',neg,k,i,q),vec(q,-1 if neg else 1),c))
            if h['tot']:
                t=sum(S(a)*S(b) for a,b in h['W'])
                for neg in(0,1):
                    v=vec(0,-1 if neg else 1); v[0]=(-1 if neg else 1)*(diag-t); s.rows.append((('total',neg,i),v,None))
        for i in range(1,30):
            v=np.zeros(91,int); v[0]=-2
            for f in range(len(s.part)):
                for k in range(10): v[1+10*f+k]=int(s.part[f]*O80[k]==O[i])
            s.rows.append((('present',i),v,(side,O[i])))
        assert all(abs(r[1]).max()<=16384 for r in s.rows)
        s.M=np.array([r[1] for r in s.rows]); s.ord=[None]+[s.part[(c)//10]*O80[c%10] if c//10<len(s.part) else 0 for c in range(90)]
def lits(c): return {(v[0],v[1]):b for v,b in c}
rootst={('A',9):False,('B',3):False,('B',9):True}
INF=highspy.kHighsInf
def lp(A,cost,lo,hi,clo,chi):
    m,n=A.shape; L=highspy.HighsLp(); L.num_col_,L.num_row_=n,m
    L.col_cost_=cost; L.col_lower_=clo; L.col_upper_=chi; L.row_lower_=lo; L.row_upper_=hi
    nz=[np.nonzero(r)[0] for r in A]
    L.a_matrix_.format_=highspy.MatrixFormat.kRowwise; L.a_matrix_.start_=np.r_[0,np.cumsum([len(j) for j in nz])]
    L.a_matrix_.index_=np.concatenate(nz); L.a_matrix_.value_=np.concatenate([A[i,j] for i,j in enumerate(nz)]).astype(float)
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); h.passModel(L); h.run()
    if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None
    return np.array(h.getSolution().col_value),h.getInfo().objective_function_value
def cert(S,st,allowed=None,cheap=None):
    ix=[i for i,r in enumerate(S.rows) if (r[2] is None or st.get(r[2]) is True) and (allowed is None or i in allowed)]
    free=[j for j in range(1,91) if S.ord[j] and not(S.ord[j]==1 or st.get((S.side,S.ord[j])) is False)]
    M=S.M[ix].astype(object)[:, [0]+free]
    sc=np.array([max(1,abs(r).max()) for r in M],float); F=(M.astype(float)/sc[:,None])
    m,n=F.shape
    def ok(y):
        t=[sum(int(a)*int(b) for a,b in zip(y,M[:,j])) for j in range(n)] if False else y@M
        return t[0]<0 and all(v<=0 for v in t[1:])
    def fin(y):
        g=0
        for v in y: g=gcd(g,int(v))
        y=[int(v)//g for v in y]
        return [(ix[i],v) for i,v in enumerate(y) if v]
    # sparse
    r=lp(F.T,np.ones(m) if cheap is None else np.array([.001 if i in cheap else 1. for i in ix]),np.full(n,-INF),np.r_[-1.0,np.zeros(n-1)],np.zeros(m),np.full(m,INF))
    if r is None: return None
    y=r[0]; best=None
    for lim in (12,60,1000):
        big=y.max()
        fr=[Fraction(float(v/k/ (big))).limit_denominator(lim*int(k)) if v>1e-9*big else Fraction(0) for v,k in zip(y,sc)]
        fr=[Fraction(float(v/big)).limit_denominator(lim)/int(k) if v>1e-9*big else Fraction(0) for v,k in zip(y,sc)]
        L=lcm(*(f.denominator for f in fr)); Y=np.array([int(f*L) for f in fr],dtype=object)
        if Y.any() and ok(Y):
            c=fin(Y)
            if sum(v for _,v in c)<2**24: return c
    if cheap is not None: return ('hard',0)
    # slack: max t, F^T y + t*e <= 0, sum y/sc = 1
    sup=None
    for rows in ((y>1e-9*y.max()).nonzero()[0],None):
        G=F if rows is None else F[rows]; ss=sc if rows is None else sc[rows]
        A=np.r_[np.c_[G.T,np.ones(n)],[np.r_[1/ss,0]]]
        # integer multiplier y/sc ; error of rounding per column <= sum |M|/2
        r=lp(A,np.r_[np.zeros(len(G)),-1.0],np.r_[np.full(n,-INF),0.0],np.r_[np.zeros(n),1.0],np.zeros(len(G)+1),np.full(len(G)+1,INF))
        if r is None or r[1]>-1e-9: continue
        z=r[0][:-1]/ss
        for b in (10,12,14,16,18,20,22,23.9):
            Y=np.zeros(m,dtype=object); q=np.rint(z*2**b)
            for i,v in enumerate(q): Y[i if rows is None else rows[i]]=int(v)
            if Y.any() and ok(Y) and sum(Y)<2**24: return fin(Y)
    return ('hard',float(-r[1]) if r else None)
SD={}
def job(a):
    idx,c,al=a
    if idx not in SD: SD[idx]={s:Side(s,idx) for s in 'AB'}
    st={**lits(c),**rootst}; out={}
    for s in 'AB':
        r=cert(SD[idx][s],st,al and al[s])
        if r is not None: out[s]=r
    return out
def exact(S,st):
    ix=[i for i,r in enumerate(S.rows) if (r[2] is None or st.get(r[2]) is True)]
    free=[j for j in range(1,91) if S.ord[j] and not(S.ord[j]==1 or st.get((S.side,S.ord[j])) is False)]
    M=S.M[ix][:, [0]+free].astype(object); m,n=M.shape; sc=np.array([max(1,abs(r).max()) for r in M],float)
    F=M.astype(float)/sc[:,None]; res=[]
    rng=np.random.default_rng(0)
    for t in range(60):
        cost=1/sc if t==0 else (1/sc)*rng.uniform(.2,3,m)
        r=lp(F.T,cost,np.full(n,-INF),np.r_[-1.0,np.zeros(n-1)],np.zeros(m),np.full(m,INF))
        if r is None: continue
        y=r[0]; sup=[i for i in range(m) if y[i]>1e-9*y.max()]; v=y@F
        J=[j for j in range(n) if abs(v[j]-(-1 if j==0 else 0))<1e-7]
        # solve sum_i x_i M[i,j] = -e0 on J
        A=[[Fraction(int(M[i,j])) for i in sup]+[Fraction(-1 if j==0 else 0)] for j in J]
        piv=[]; row=0
        for c in range(len(sup)):
            p=next((k for k in range(row,len(A)) if A[k][c]),None)
            if p is None: break
            A[row],A[p]=A[p],A[row]; q=A[row][c]; A[row]=[x/q for x in A[row]]
            for k in range(len(A)):
                if k!=row and A[k][c]:
                    q=A[k][c]; A[k]=[x-q*z for x,z in zip(A[k],A[row])]
            piv.append(c); row+=1
        else:
            x=[A[k][-1] for k in range(len(sup))]
            if min(x)<=0: continue
            L=lcm(*(f.denominator for f in x)); Y=[int(f*L) for f in x]; g=gcd(*Y); Y=[a//g for a in Y]
            w=[sum(a*M[i,j] for a,i in zip(Y,sup)) for j in range(n)]
            res.append((sum(Y),len(Y),w[0]<0 and max(w[1:])<=0,[(ix[i],a) for i,a in zip(sup,Y)]))
    return min((r for r in res if r[2]),default=None)
def solve(cl0,minsz=3,cap=300000,rest=None,seed=0,LIM=1e9,ACT=0.0):
    sys.setrecursionlimit(10000)
    base=len(cl0); cl=list(cl0); lem={}   # index -> tree
    n=[0]; t0=time.time(); rt=mask(ROOT); act_w={}
    inc=[1.0]; score=[0.0]*120
    def rec(st,act,seen):
        # new lemmas since
        if seen<len(cl):
            act=act+[(i,cl[i]&~st) for i in range(seen,len(cl)) if not any(cl[i]>>neg(k)&1 for k in bits(st))]
            seen=len(cl)
        for i,m in act:
            if m==0: 
                n[0]+=1; 
                for k in bits(cl[i]): score[k]+=inc[0]
                inc[0]*=1.02
                return ('c',i),cl[i]|0,1
        for j,r in enumerate(RM):
            if all(m&st for m in r):
                n[0]+=1; u=0
                for m in r:
                    if not m&u: x=m&st; u|=x&-x
                for k in bits(u): score[k]+=inc[0]
                return ('r',j),u,1
        if n[0]>cap or time.time()-t0>LIM: raise OverflowError
        mn=min((m.bit_count() for _,m in act),default=9)
        k=None
        if mn==1:
            c={}
            for i,m in act:
                if m.bit_count()==1: c.setdefault(m,i)
            m=max(c,key=lambda m:score[m.bit_length()-1]); x=m.bit_length()-1; first=x
        else:
            w={}
            for _,m in act:
                c=m.bit_count()
                if c<=mn+3:
                    q=5.0**(-c)
                    for b in bits(m): w[b]=w.get(b,0)+q
            for r in RM:
                op=[m for m in r if not m&st]
                if any(all((st>>neg(k))&1 for k in bits(m)) for m in op): continue
                for m in op:
                    for b in bits(m):
                        if not (st>>neg(b))&1: w[b]=w.get(b,0)+5.0**(-len(op)-0.3*(m.bit_count()-1))
            if not w: raise ValueError('open')
            best=None
            for b in {b if b%60<30 else b-30 for b in w}:
                p,q=w.get(b,0),w.get(b+30,0)
                s=(p*q*1000+p+q)*(1+ACT*(score[b]+score[b+30])/inc[0])
                if best is None or s>best[0]: best=(s,b)
            k=best[1]; first=k if w.get(k,0)>=w.get(k+30,0) else k+30
        out={}; us=0; sz=0
        for x in (first,neg(first)):
            nx=neg(x); st2=st|1<<x
            a2=[(i,m&~(1<<x)) for i,m in act if not m>>nx&1]
            t,u,s=rec(st2,a2,seen)
            if not u>>x&1: return t,u,s
            out[x]=t; us|=u&~(1<<x); sz+=s
        k=min(first,neg(first))
        t=('s',k,out[k],out[k+30])
        if sz>=minsz and (us&~rt):
            cl.append(us|rt); lem[len(cl)-1]=t
            return ('c',len(cl)-1),us|rt,1
        return t,us,sz
    act=[(i,m&~rt) for i,m in enumerate(cl) if not any(m>>neg(k)&1 for k in ROOT)]
    t,u,s=rec(rt,act,len(cl))
    # keep the lemmas used
    keep={}; 
    need=set(); 
    def mark(t):
        c,r={},{}; used(t,c,r); return [i for i in c]
    todo=mark(t); 
    while todo:
        i=todo.pop()
        if i in need: continue
        need.add(i)
        if i>=base: todo+=mark(lem[i])
    L=sorted(i for i in need if i>=base); C=sorted(i for i in need if i<base)
    tot=size(t)+sum(size(lem[i]) for i in L)
    return dict(tree=t,lem={i:lem[i] for i in L},cl=cl,C=C,total=tot,time=time.time()-t0,n=n[0])
DIR='KnownResultsPaperLib/Combinatorics/Additive/SpectralEqualThirds/'
SZ=121; pos=lambda j:40*j+39
occ=lambda i:1<<pos(SZ+1+i)
mark=lambda s:1<<pos(2*SZ if s=='A' else 2*SZ+1)
def pack(v): return sum(int(x)<<(40*j) for j,x in enumerate(v))
def rowlean(S,r):
    n,v,_=r; w=[int(v[0])]+[0]*30+[int(x) for x in v[1:]]
    val=pack([x+16384 for x in w])+(1<<(40*SZ)); need=mark(S.side); an=[]
    b=lambda x:'true' if x else 'false'
    if n[0]=='present': need|=occ(n[1]); t=f'.present {n[1]}'
    elif n[0]=='square': t=f'.square {n[1]} {n[2]}'
    elif n[0]=='total': t=f'.total {b(n[1])} {n[2]}'
    else:
        t=f'.null {b(n[1])} {n[2]} {n[3]} {n[4]}'
        if not(S.side=='B' and n[2]==1 and n[4]==0): an=[occ(O.index(3**n[2]*O80[n[4]]))]
    return f'(.one ({t})\n⟨{hex(val)},\n{hex(need)}, [{", ".join(map(hex,an))}], false⟩)'
def bt(xs,lo,leaf):
    if len(xs)==1: return leaf(xs[0])
    m=len(xs)//2
    return f'(.node {lo+m}\n{bt(xs[:m],lo,leaf)}\n{bt(xs[m:],lo+m,leaf)})'
PARTA=[1,1,1,3,3,3,9,9,9]; PARTB=[1,3,9]
def absent(part,i):
    x=0 if i==0 else 1<<pos(i+1)
    for c in range(90):
        p=part[c//10] if c//10<len(part) else 0
        if p*O80[c%10]==O[i]: x|=1<<pos(31+c)
    return x
def litbits(k): return occ(k%30) if k%60<30 else absent(PARTA if k<60 else PARTB,k%30)
RL=[37,92,67]
def start(s):
    x=mark(s)|absent(PARTA if s=='A' else PARTB,0)
    for k in RL:
        if (k<60)==(s=='A'): x|=litbits(k)
    return x
def tl(t): return f'(.cert {t[1]})' if t[0]=='c' else f'(.rule {t[1]})' if t[0]=='r' else f'(.split {t[1]} {tl(t[2])}\n{tl(t[3])})'
def ls(x): return '['+', '.join(map(str,x))+']'
def shapel(h): 
    b=lambda x:'true' if x else 'false'
    return f'⟨[{", ".join(f"({ls(a)}, {ls(c)})" for a,c in h["W"])}],\n  {ls(h["g"])}, {b(h["sq"])}, {ls(h["null"])}, {b(h["tot"])}⟩'
HEAD='module\n\n'
def certificates(idx):
    cl=json.load(open(f'out/equal_thirds_{idx}.json'))
    with Pool(8) as po: R=po.map(job,[(idx,c,None) for c in cl],chunksize=8)
    return cl,[min((v for v in r.items() if v[1][0]!='hard'),key=lambda v:len(v[1]),default=None) for r in R]
def write_sides(rows):
    B=Side('B',33); assert len(rows)<=256
    s=HEAD+'''public import KnownResultsPaperLib.Combinatorics.Additive.SpectralClassTree

/-!
# The two sides of `EqualThirds720`, and the rules of the case trees

Generated by `scripts/fuglede_equal_thirds.py`. `A` has the classes modulo `9` of sizes `x, x, x, y, y, y, z, z, z`,
by class modulo `3`, and `B` has 20 onsets in each class modulo `3`.

* `TilingCanons.ClassPairs.sideA`, `sideB`: the sums of products of weights that the certificates use.
* `TilingCanons.ClassPairs.rules720`: what a pair without the two tilings cannot do, as lists of literals.
-/

@[expose] public section

namespace TilingCanons.ClassPairs

open PackedFarkas

/-- The side with different classes. -/
def sideA (x y z : ℤ) : Side where
  fam := famA
  part := [1, 1, 1, 3, 3, 3, 9, 9, 9]
  mass := [x, x, x, y, y, y, z, z, z]
  fine := true
  thirds := false
  shapes := [
'''+',\n'.join('  '+shapel(h) for h in SA)+''']

/-- The side with equal classes. -/
def sideB : Side where
  fam := famB
  part := [1, 3, 9]
  mass := [20, 0, 0, 20, 0, 0, 20, 0, 0]
  fine := false
  thirds := true
  shapes := [
'''+',\n'.join('  '+shapel(h) for h in SB)+''']

/-- The two sides. -/
def sides (x y z : ℤ) (s : Bool) : Side := Bool.rec sideB (sideA x y z) s

/-- The literals known at the start: `A` lacks the order `9`, `B` lacks `3` and has `9`. -/
def root720 : List ℕ := '''+ls(RL)+'''

/-- The rules. -/
def rules720 : List (List (List ℕ)) := [
'''+',\n'.join('  ['+', '.join(map(ls,r))+']' for r in RU)+''']

/-- What each literal says of the unknowns. -/
def bits720 : List ℕ := [
'''+',\n'.join(hex(litbits(k)) for k in range(120))+''']

/-- What is known at the start. -/
def start720 (s : Bool) : ℕ := Bool.rec
  '''+hex(start('B'))+'\n  '+hex(start('A'))+''' s

/-- The inequalities for `B`. -/
def rowsB : Table CFact :=
'''+bt([B.rows[i] for i in rows],0,lambda r:rowlean(B,r))+'''

theorem rowsB_ok : RowsOk sideB false rowsB := by decide +kernel

/-- The data for some inequalities. -/
def data720 (rows : Table CFact) : Data CFact where
  base := '''+hex(1<<(40*SZ))+'\n  half := '+hex(pack([1<<39]*SZ))+'\n  off := '+hex(pack([16384]*SZ))+'''
  moves := []
  rows := rows

/-- The checkers for three lists of inequalities for `A`. -/
def checker720 (r₁ r₂ r₃ : Table CFact) (r : ℕ) : Checker where
  data := fun s => Bool.rec (data720 rowsB) (data720 (match r with | 0 => r₁ | 1 => r₂ | _ => r₃)) s
  bits := bits720
  start := start720

theorem bits720_ok : ∀ k < 120, bits720.getD k 0 = litBits (sides 0 0 0) k := by decide +kernel

theorem start720_ok : ∀ s, start720 s = known bits720 s (mark s ||| absentBits (sides 0 0 0 s) 0) root720 := by
  decide +kernel

theorem data720_ok : (data720 rowsB).base = 2 ^ (40 * size) ∧ (data720 rowsB).half = pack (fun _ => 2 ^ 39) size ∧
    (data720 rowsB).off = pack (fun _ => 16384) size := by decide +kernel

theorem checker720_ok {x y z : ℤ} {r₁ r₂ r₃ : Table CFact} (h₁ : RowsOk (sideA x y z) true r₁)
    (h₂ : RowsOk (sideA x y z) true r₂) (h₃ : RowsOk (sideA x y z) true r₃) (r : ℕ) :
    (checker720 r₁ r₂ r₃ r).Ok (sides x y z) root720 := by
  refine ⟨fun s => ?_, fun k hk => (bits720_ok k hk).trans ?_, by decide, fun s => (start720_ok s).trans ?_⟩
  · cases s
    · exact ⟨data720_ok.1, data720_ok.2.1, data720_ok.2.2, rfl, rowsB_ok⟩
    · refine ⟨data720_ok.1, data720_ok.2.1, data720_ok.2.2, rfl, ?_⟩
      rcases r with _ | _ | r
      exacts [h₁, h₂, h₃]
  · unfold litBits absentBits
    cases litSide k <;> rfl
  · cases s <;> rfl

end TilingCanons.ClassPairs
'''
    open(DIR+'Sides.lean','w',encoding='utf8',newline='\n').write(s)
def plan(idx):
  c=CC[idx]; SD={s:Side(s,idx) for s in 'AB'}
  cl,good=certificates(idx); L=[]
  for x,g in zip(cl,good):
    d=lits(x)
    if any(d.get(k,v)!=v for k,v in rootst.items()): continue
    if not g or sum(v for _,v in g[1])>2**20:
        rs=[(s,exact(SD[s],{**d,**rootst})) for s in 'AB']; rs=[(s,r) for s,r in rs if r and r[0]<2**24]
        if rs: s,r=min(rs,key=lambda q:q[1][0]); g=(s,r[3])
    assert g,x
    L.append((mask([P(*v) if b else N(*v) for v,b in x]),g,d))
  best=None
  for sz,act in ((3,0),(6,.2),(4,0.),(3,1),(6,1),(9,.2),(5,.05)):
    r=solve([m for m,_,_ in L],sz,LIM=60,ACT=act)
    if best is None or r['total']<best['total']: best=r
  r=best; print(idx,'certs',len(r['C']),'lemmas',len(r['lem']),'leaves',r['total'])
  use=[L[i] for i in r['C']]
  # rows of A in two tables
  cnt=Counter(i for _,g,_ in use if g[0]=='A' for i,_ in g[1]); t1={i for i,_ in cnt.most_common(256)}; rest=[]; out=[]
  for m,g,d in use:
    if g[0]=='B': out.append((m,True,g)); continue
    if all(i in t1 for i,_ in g[1]): out.append((m,True,g)); continue
    q=cert(SD['A'],{**d,**rootst},t1)
    if q and q[0]!='hard': out.append((m,True,('A',q))); continue
    out.append((m,False,g,d)); rest.append(g)
  orig=[(k,e) for k,e in enumerate(out) if len(e)==4]; ok=False
  for top in (225,210,195,180,160,140,120,100):
    c2=Counter(i for g in rest for i,_ in g[1]); al={i for i,_ in c2.most_common(top)}; new=[None]*len(orig); left=[]
    for j,(k,(m,_,g,d)) in enumerate(orig):
      if not all(i in al for i,_ in g[1]):
        q=cert(SD['A'],{**d,**rootst},al)
        if not q or q[0]=='hard': left.append(j); continue
        g=('A',q)
      new[j]=g
    for j in left:
      k,(m,_,g,d)=orig[j]; q=cert(SD['A'],{**d,**rootst},None,al)
      if q and q[0]!='hard' and len({i for i,_ in q}-al)<len({i for i,_ in g[1]}-al): g=('A',q)
      al|={i for i,_ in g[1]}; new[j]=g
    print('top',top,'left',len(left),'size',len(al))
    if len(al)<=256: break
  t2=set(); t3=set(); fin={}
  for j,g in sorted(enumerate(new),key=lambda e:len(e[1][1])):
    u={i for i,_ in g[1]}
    if len(al)<=256 or len(t2|u)<=256: t2|=u; fin[j]=1
    else: t3|=u; fin[j]=2
  for j,((k,(m,_,_,d)),g) in enumerate(zip(orig,new)): out[k]=(m,fin[j],g)
  out=[(m,0 if f is True else f,g) for m,f,g in out]
  t1=sorted({i for m,f,g in out if f==0 and g[0]=='A' for i,_ in g[1]}); t2=sorted(t2); t3=sorted(t3)
  print('tables',len(t1),len(t2),len(t3),'second',len(rest)); assert max(map(len,(t1,t2,t3)))<=256
  return idx,r,out,t1,t2,t3,SD,{int(i) for _,_,g in out if g[0]=='B' for i,_ in g[1]}
def write_pattern(rows,idx,r,out,t1,t2,t3,SD,_):
  c=CC[idx]; use=r['C']
  num={('A',0):{i:k for k,i in enumerate(t1)},('A',1):{i:k for k,i in enumerate(t2)},('A',2):{i:k for k,i in enumerate(t3)},('B',0):{i:k for k,i in enumerate(rows)}}
  steps=[]; ren={}
  for k,(i,(m,f,g)) in enumerate(zip(r['C'],out)):
    ren[i]=k; w=max(int(v).bit_length() for _,v in g[1]); code=0
    # a zero code ends the list: row 0 with multiplier > 0 is not zero
    for a,v in reversed(g[1]): code=code<<(w+8)|int(v)<<8|num[g[0],f][a]
    assert len(g[1])<=127
    steps.append(f'(.cert {hex(m)} {f} ⟨{ls(bits(m))}, {"true" if g[0]=="A" else "false"}, {w}, {hex(code)}⟩)')
  rt=mask(ROOT)
  def rn(t): return ('c',ren[t[1]]) if t[0]=='c' else t if t[0]=='r' else ('s',t[1],rn(t[2]),rn(t[3]))
  for i in sorted(r['lem']):
    t=rn(r['lem'][i]); ren[i]=len(steps); steps.append(f'(.tree {hex(r["cl"][i]&~rt)} {tl(t)})')
  steps.append(f'(.tree 0 {tl(rn(r["tree"]))})')
  n=len(steps); K=32; cut=[n*j//K for j in range(K+1)]
  R3=R4=''; r3='rows₂'
  if t3:
    r3='rows₃'; R3="\n/-- The third list of inequalities for `A`. -/\ndef rows₃ : Table CFact :=\n"+bt([SD['A'].rows[i] for i in t3],0,lambda r:rowlean(SD['A'],r))+"\n"
    R4=f"\ntheorem rows₃_ok : RowsOk (sideA {c[0]} {c[1]} {c[2]}) true rows₃ := by decide +kernel\n"
  s=HEAD+f'''public import KnownResultsPaperLib.Combinatorics.Additive.SpectralEqualThirds.Sides

/-!
# `EqualThirds720`, classes modulo 9 of sizes {c[0]}, {c[1]}, {c[2]}

Generated by `scripts/fuglede_equal_thirds.py`: {len(use)} certificates, then {len(r['lem'])+1} case trees with {r['total']} leaves.
The kernel checks them in {K} parts.
-/

@[expose] public section

namespace TilingCanons.ClassPairs.Pat{idx}

open PackedFarkas

/-- The first list of inequalities for `A`. -/
def rows₁ : Table CFact :=
{bt([SD['A'].rows[i] for i in t1],0,lambda r:rowlean(SD['A'],r))}

/-- The second list of inequalities for `A`. -/
def rows₂ : Table CFact :=
{bt([SD['A'].rows[i] for i in t2],0,lambda r:rowlean(SD['A'],r))}
{R3}
theorem rows₁_ok : RowsOk (sideA {c[0]} {c[1]} {c[2]}) true rows₁ := by decide +kernel

theorem rows₂_ok : RowsOk (sideA {c[0]} {c[1]} {c[2]}) true rows₂ := by decide +kernel
{R4}
'''
  for j in range(K): s+=f'/-- Part {j} of the steps. -/\ndef part{j} : Steps :=\n{bt(steps[cut[j]:cut[j+1]],cut[j],lambda x:x)}\n\n'
  def nd(a,b): 
    if b-a==1: return f'part{a}'
    m=(a+b)//2; return f'(.node {cut[m]} {nd(a,m)} {nd(m,b)})'
  s+=f'/-- The steps. -/\ndef steps : Steps :=\n  {nd(0,K)}\n\n'
  for j in range(K): s+=f'theorem part{j}_ok : part{j}.check (checker720 rows₁ rows₂ {r3}) steps rules720 (maskOf root720) {cut[j]} = true := by\n  decide +kernel\n\n'
  s+=f'''theorem steps_ok : steps.check (checker720 rows₁ rows₂ {r3}) steps rules720 (maskOf root720) 0 = true := by
  unfold steps
  simp only [Steps.check_node, Bool.and_eq_true]
  exact {'⟨'*0}{(lambda f:f(f,0,K))(lambda f,a,b: f'part{a}_ok' if b-a==1 else f'⟨{f(f,a,(a+b)//2)}, {f(f,(a+b)//2,b)}⟩')}

theorem mask_last : steps.mask {n-1} = 0 := by decide +kernel

end TilingCanons.ClassPairs.Pat{idx}
'''
  open(DIR+f'Pat{idx}.lean','w',encoding='utf8',newline='\n').write(s); print(len(s))
if __name__=='__main__':
    plans=[plan(i) for i in (33,35,37)]; rows=sorted(set().union(*(p[-1] for p in plans)))
    write_sides(rows)
    for p in plans: write_pattern(rows,*p)
