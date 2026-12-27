"""Checks a tree of scripts/backbite_induction.cpp, sharing no code with it.

python scripts/backbite_induction.py 1 4 1 out/a1.txt
python scripts/backbite_induction.py 1 4 4 out/a4.txt win=rail
python scripts/backbite_induction.py 2 3 3 out/b3.txt
python scripts/backbite_induction.py 2 3 2 out/b2.txt win=jump tb2
python scripts/backbite_induction.py 2 3 2 out/b2p.txt win=jump tb end=3        (and end=-3)

Every answer to every question is there or impossible; the backbites do what is claimed; and each case used as an
induction hypothesis has one marked note after which less of the row is left each time it is used. The notes are read as
integers, so a tree is good when n is larger than the span of its notes, with room for two more steps on each side. A
computation, not a Lean proof.
"""
import sys
from collections import Counter
sys.setrecursionlimit(100000)
A1,B,rt,fn=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; WIN='win=jump' in sys.argv and 2 or 'win=rail' in sys.argv and 1 or 0; TBK='tb' in sys.argv; TB2='tb2' in sys.argv; EN=[int(a[4:]) for a in sys.argv if a.startswith('end=')]
N=(A1,-A1,B,-B); isr=lambda a,b: abs(a-b)==A1
def parse(t):
    end=t.rstrip().endswith('END'); r=[]
    for f in t.replace('END','').split(']'):
        if f.strip(): r+=[int(x) for x in f.strip().strip('[').split()]+['*']
    return tuple(r[:-1] if end else r)
T={}
for l in open(fn):
    a,b=l.rstrip('\n').split('|'); T[parse(a)]=b.split()
PAT=[parse(x) for x in('[0 2] [-4 -2 -5 -7] [-1 -3] END','[0 2] [-7 -5 -2 -4] [-1 -3] END','[0 2] [-4 -2 1 -1] [5 3] END','[0 2] [-1 1 -2 -4] [5 3] END')]
def move(P,x,e): return tuple(v if v=='*' else x+e*v for v in P)
def refines(r,P):
    """every row that fits r fits P (stars of P swallow anything)"""
    # greedy on blocks of P
    def blocks(P):
        b=[[]]
        for v in P:
            if v=='*': b.append([])
            else: b[-1].append(v)
        return b
    b=blocks(P); i=0
    for k,g in enumerate(b):
        if not g: continue
        if g[0] not in r: return False
        j=r.index(g[0])
        if j<i or list(r[j:j+len(g)])!=g: return False
        if k==0 and j!=0: return False
        if k==len(b)-1 and j+len(g)!=len(r): return False
        i=j+len(g)
    return True
def noturn(r):
    x=r[0]; pr={r[0]:None}; nx={}
    for a,b in zip(r,r[1:]):
        if a!='*' and b!='*': nx[a]=b; pr[b]=a
    if r[-1]!='*': nx[r[-1]]=None
    for P in PAT:
        for e in(1,-1):
            Q=move(P,x,e); c=False
            for a,b in zip(Q,Q[1:]):
                if a!='*' and b!='*' and (nx.get(a,b)!=b or pr.get(b,a)!=a): c=True
            t=Q[-1]
            if nx.get(t,None) is not None or (r[-1]!='*' and r[-1]!=t): c=True
            if not c: return False
    return True
C=Counter(); back=[]
def win(s,mv,path):
    r=list(s); d=0; far=0  # far: from which place of s on nothing moved
    L=len(s)
    for m in mv:
        if m=='F': assert r[-1]!='*'; r=r[::-1]; far=None; continue
        y=int(m); x=r[0]; assert x-y in N; i=r.index(y); u=r[i-1]; assert i>=2 and u!='*'
        d+=(not isr(x,y))-(not isr(u,y)); r=r[:i][::-1]+r[i:]
        if far is not None: far=max(far,i)
    if d<0: return 'fall'
    assert d==0,(s,mv)
    if r[-1]!='*' and isr(r[0],r[-1]): return 'closed'
    if WIN and r[1]!='*' and isr(r[0],r[1])==(WIN==1): return 'other kind'
    if (TB2 or TBK and not mv) and any(refines(tuple(r),move(P,r[0],e)) for P in PAT for e in(1,-1)): return 'turn-back'
    assert far is not None and mv and (not TBK or noturn(r)),(s,mv)
    opt=[]
    for k,A in enumerate(path):
        for e in(1,-1):
            Q=move(A,r[0],e)
            if refines(tuple(r),Q):
                marks=frozenset(v for v in A if v!='*' and r.index(r[0]+e*v)>=far and s.index(r[0]+e*v)>s.index(v))
                if marks: opt.append((A,marks))
    assert opt,(s,mv); back.append(opt); return 'induction'
def cand(r,i,side):
    v=r[i]; g=i+side; o=g+side
    c=[('new',v+q) for q in N if v+q not in r]
    if 0<=o<len(r) and r[o]-v in N: c.append(('join',r[o]))
    return c
def tidy(r):
    r=list(r)
    if r[-1]=='*' and not cand(r,len(r)-2,1): r=r[:-1]
    for i,v in enumerate(r):
        if v=='*': continue
        if i and r[i-1]=='*' and not cand(r,i,-1): return None
        if i<len(r)-2 and r[i+1]=='*' and not cand(r,i,1): return None
    ends=int(r[-1]!='*')
    free=lambda i:(i>0 and r[i-1]=='*') or (i<len(r)-1 and r[i+1]=='*')
    for w in {v+q for v in r if v!='*' for q in N}-set(r):
        k=sum(1 for q in N if (w+q not in r) or free(r.index(w+q)))
        if k==0: return None
        if k==1:
            ends+=1
            if ends>1: return None
    return tuple(r)
def kids(r,t,v):
    r=list(r); K=[]
    if t==0:
        assert v not in r
        for i,a in enumerate(r):
            if a=='*': K.append(r[:i]+['*',v,'*']+r[i+1:])
    else:
        i=r.index(v); s=-1 if t==1 else 1; assert r[i+s]=='*'; g=i+s
        for k,u in cand(r,i,s): K.append(r[:g]+r[g+1:] if k=='join' else r[:g]+(['*',u] if s<0 else [u,'*'])+r[g+1:])
        if s>0 and g==len(r)-1: K.append(r[:g])
    return K
W=[0,0]
def go(r,path):
    a=T[r]; C['nodes']+=1; z=[v for v in r if v!='*']; W[0]=min(W[0],min(z)); W[1]=max(W[1],max(z)); path=path+[r]
    if a[0]=='W': C[win(r,a[1:],path)]+=1; return
    for k in kids(r,int(a[1]),int(a[2])):
        k=tidy(k)
        if k is not None: go(k,path)
go(parse('[0 %d]'%rt if not EN else '[0 %d] [%d] END'%(rt,EN[0])),[])
# one mark for each case used as an induction hypothesis
use={}
def pick(i):
    if i==len(back): return True
    for A,m in back[i]:
        old=use.get(A); new=m if old is None else old&m
        if new:
            use[A]=new
            if pick(i+1): return True
            if old is None: del use[A]
            else: use[A]=old
    return False
ok=pick(0)
print('ends',EN,'rail',A1,'other',B,'first step',rt,dict(C),'notes',W,'induction decreases:',ok)
for A,m in use.items(): print('    hypothesis',A,'mark',sorted(m))
