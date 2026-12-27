"""Steps 1 and 3 on n notes: checks of the argument in notes/problems/arxiv-2610.05068.md, "Steps 1 and 3".

python scripts/backbite_slide.py tree out/tree.txt   the tree of cases written by scripts/backbite_slide.cpp: every
    answer to every question is there or impossible, and the backbites do what is claimed. It shares no code with it.
    It reads the notes as integers: good for n >= 27, since no note past 16 is looked at and none past 10 is placed.
python scripts/backbite_slide.py rows 20             every row of 9 to 20 notes: the slide lemma, carried out, and
    whether 4 backbites and a slide are enough. Uses neither the tree nor the search.

A second check, written before the Lean proof (MusicConjectures/Paths/BackbiteOneThree.lean) and apart from it.
"""
import sys
from collections import Counter

N=(1,-1,3,-3)
def parse(t):
    end=t.rstrip().endswith('END'); fr=[list(map(int,a.strip().strip('[').split())) for a in t.replace('END','').split(']') if a.strip()]
    return row(fr,end)
def row(fr,end):
    r=[]
    for f in fr: r+=f+['*']
    return tuple(r[:-1] if end else r)
T={}
def jump(a,b): return abs(a-b)!=1
def check_win(r,mv):
    r=list(r); d=0
    for m in mv:
        if m=='F':
            assert r[-1]!='*'; r=r[::-1]; continue
        y=int(m); x=r[0]; assert abs(x-y) in(1,3); i=r.index(y); u=r[i-1]; assert i>=2 and u!='*'
        d+=jump(x,y)-jump(u,y); r=r[:i][::-1]+r[i:]
    if d<0: return 'fall'
    assert d==0,(r,mv,d)
    x=r[0]
    if r[-1]!='*' and abs(r[-1]-x)==1: return 'closed'
    for e in(1,-1):
        if r[1]!='*' and r[1]!=x-3*e and all(x+k*e in r for k in(1,2,4)):
            a=r.index(x+e)
            if r.index(x+2*e)<a and r.index(x+4*e)<a and ((x-e in r and r.index(x-e)>a) or (x-2*e in r and r.index(x-2*e)<a)): return 'slide'
    raise AssertionError((r,mv))
def cand(r,i,side):  # notes that may stand next to r[i] in the gap on that side
    v=r[i]; g=i+side; o=g+side
    c=[('new',v+q) for q in N if v+q not in r]
    if 0<=o<len(r) and abs(r[o]-v) in(1,3): c.append(('join',r[o]))
    return c
def tidy(r):
    """None if no row can contain r; else r with a forced end marked"""
    r=list(r)
    if r[-1]=='*' and not cand(r,len(r)-2,1): r=r[:-1]
    for i,v in enumerate(r):
        if v=='*': continue
        if i and r[i-1]=='*' and not cand(r,i,-1): return None
        if i<len(r)-1 and r[i+1]=='*' and i<len(r)-2 and not cand(r,i,1): return None
    ends=1 if r[-1]!='*' else 0
    def free(i): return (i>0 and r[i-1]=='*')+(i<len(r)-1 and r[i+1]=='*')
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
        for k,u in cand(r,i,s):
            K.append(r[:g]+r[g+1:] if k=='join' else r[:g]+(['*',u] if s<0 else [u,'*'])+r[g+1:])
        if s>0 and g==len(r)-1: K.append(r[:g])
    return K

C=Counter(); W=[0]
def go(r):
    a=T[r]; C['nodes']+=1; W[0]=max(W[0],max(abs(v) for v in r if v!='*'))
    if a[0]=='W': C[check_win(r,a[1:])]+=1; C['moves %d'%sum(m!='F' for m in a[1:])]+=1; return
    for k in kids(r,int(a[1]),int(a[2])):
        k=tidy(k)
        if k is None: C['impossible']+=1; continue
        go(k)
def tree(name):
    for l in open(name):
        a,b=l.rstrip('\n').split('|'); T[parse(a)]=b.split()
    for root in ('[0 1]','[0 3]'):
        C.clear(); W[0]=0; go(parse(root)); print(root,dict(C),'notes within',W[0])

def run(n):
    lem=bad=rows=0; mx=0
    def jumps(r): return sum((a-b)%n not in(1,n-1) for a,b in zip(r,r[1:]))
    def slides(r):
        p={v:i for i,v in enumerate(r)}; x=r[0]
        return [e for e in(1,-1) if p[(x+2*e)%n]<p[(x+e)%n]>p[(x+4*e)%n] and p[(x-3*e)%n]!=1 and (p[(x-e)%n]>p[(x+e)%n] or p[(x-2*e)%n]<p[(x+e)%n])]
    def ok(r):
        """slides, checked by carrying them out: moves until the ends are a rail apart"""
        for e in slides(r):
            q=list(r); J=jumps(q); k=0
            while (q[0]-q[-1])%n not in(1,n-1):
                y=(q[0]-e)%n; i=q.index(y); assert (q[i-1]-y)%n in(1,n-1),(n,r,q); q=q[:i][::-1]+q[i:]; k+=1
                assert k<=n and jumps(q)==J,(n,r,q)
            return k
        return None
    def rule(r):
        nonlocal mx
        J=jumps(r); S=[tuple(r)]
        for t in range(5):
            T=set()
            for q in S:
                Jq=jumps(q); q=tuple(q)
                if Jq<J: return True
                if Jq==J and (q[0]-q[-1])%n in(1,n-1): return True
                if Jq==J:
                    k=ok(q); k=ok(q[::-1]) if k is None else k
                    if k is not None: mx=max(mx,k); return True
                if t<4:
                    for w in (q,q[::-1]):
                        for s in N:
                            y=(w[0]+s)%n; i=w.index(y)
                            if i>1: T.add(w[:i][::-1]+w[i:])
            S=T
        return False
    r=[0]; used=[0]*n; used[0]=1
    def go():
        nonlocal lem,bad,rows
        if len(r)==n:
            rows+=1
            if slides(r): lem+=1; ok(r)
            if jumps(r) and not rule(r): bad+=1
            return
        for s in N:
            y=(r[-1]+s)%n
            if not used[y]:
                used[y]=1; r.append(y); go(); r.pop(); used[y]=0
    go(); print(n,'rows from 0:',rows,'sliding rows:',lem,'longest slide',mx,'rows the rule misses:',bad,flush=True)

if sys.argv[1]=='tree': tree(sys.argv[2])
else:
    for n in range(9,int(sys.argv[2])+1): run(n)
