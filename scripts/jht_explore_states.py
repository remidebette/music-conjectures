"""Test bench, second version (see jht_explore.py; same inputs, needs numpy, proves nothing).

A symbol's context is a state, and a rule sends each child to a state that may depend on the
parent's own state, so a cost can see two rules above. Costs are fitted by (class, rule kind) in
each state, backed off to the one-level context, then to all contexts.

  python scripts/jht_explore_states.py rules.txt jht_lines.txt "<variant name>"

The variants (VARIANTS below) were fixed before any was run.
"""
import sys, math, numpy as np, collections, itertools
RULES=sys.argv[1]; LINES=sys.argv[2]
INF=10**9; NS=228; NCLS=19; NL=20; NK=NCLS*NL
rules=[]
for l in open(RULES,encoding='utf-8'):
    x,c,s,items,_=l.rstrip('\n').split('|'); rules.append((int(x),int(c),int(s),items.split(' ')))
def label(x,s,it):
    if s!=17: return s
    if len(it)==2:
        y,z=int(it[0][1:]),int(it[1][1:])
        if y==x: return 18
        if z==x: return 19
    return 17
B=sorted((x,int(it[0][1:]),int(it[1][1:]),label(x,s,it),c) for x,c,s,it in rules if len(it)==2)
U=sorted((x,int(it[0][1:]),label(x,s,it),c) for x,c,s,it in rules if len(it)==1 and it[0][0]=='n')
T=[(x,it[0][1:],label(x,s,it),c) for x,c,s,it in rules if len(it)==1 and it[0][0]=='t']
bX=np.array([b[0] for b in B]); bY=np.array([b[1] for b in B]); bZ=np.array([b[2] for b in B])
bL=np.array([b[3] for b in B]); bK=np.array([b[4]*NL+b[3] for b in B])
uX=np.array([u[0] for u in U]); uY=np.array([u[1] for u in U]); uL=np.array([u[2] for u in U])
uK=np.array([u[3]*NL+u[2] for u in U])
def starts(a):
    idx=np.flatnonzero(np.r_[True,a[1:]!=a[:-1]]); return idx,a[idx]
bS,bSX=starts(bX); uS,uSX=starts(uX)
Tby=collections.defaultdict(list)
for x,t,L,c in T: Tby[t].append((x,c*NL+L))
tunes=[]
for l in open(LINES,encoding='utf-8'):
    p=l.strip().split('|')
    if len(p)!=4: continue
    t,m=p[1].split(' ')
    tunes.append(dict(id=int(p[0]),root=int(t)*2+int(m),ch=p[2].split(' '),
        spans=set(tuple(map(int,s.split(','))) for s in p[3].split(' ') if s)))
class Machine:
    """states 0..n-1 (0 the root); nxt[c,L,pos] the state of a child."""
    def __init__(self,states,step):
        self.states=states; self.ix={s:i for i,s in enumerate(states)}; self.n=len(states)
        self.nxt=np.zeros((self.n,NL,3),dtype=np.int64)
        for s in states:
            for L in range(NL):
                for pos in range(3): self.nxt[self.ix[s],L,pos]=self.ix[step(s,L,pos)]
def parse(tune,C,M,allowed=None):
    ch=tune['ch']; n=len(ch); NC=M.n
    IN={}; LV={}; RV={}
    CB=C[bK]; CU=C[uK]
    nB0=M.nxt[:,bL,0].T; nB1=M.nxt[:,bL,1].T      # (R,NC)
    nU=M.nxt[:,uL,2].T
    def close(cell):
        for _ in range(40):
            v=cell[uY[:,None],nU]
            red=np.minimum.reduceat(np.minimum(CU+v,INF),uS,axis=0)
            new=np.minimum(cell[uSX],red)
            if (new==cell[uSX]).all(): break
            cell[uSX]=new
    def finish(i,j,cell):
        close(cell); IN[i,j]=cell
        LV[i,j]=cell[bY[:,None],nB0]; RV[i,j]=cell[bZ[:,None],nB1]
    for i in range(n):
        cell=np.full((NS,NC),INF,dtype=np.int64)
        for x,K in Tby.get(ch[i],[]): cell[x]=np.minimum(cell[x],C[K])
        finish(i,i+1,cell)
    for ln in range(2,n+1):
        for i in range(n-ln+1):
            j=i+ln
            if allowed is not None and (i,j) not in allowed: continue
            val=None
            for k in range(i+1,j):
                if (i,k) in IN and (k,j) in IN:
                    v=LV[i,k]+RV[k,j]
                    val=v if val is None else np.minimum(val,v)
            if val is None: continue
            cell=np.full((NS,NC),INF,dtype=np.int64)
            cell[bSX]=np.minimum.reduceat(np.minimum(CB+val,INF),bS,axis=0)
            finish(i,j,cell)
    if (0,n) not in IN or IN[0,n][tune['root'],0]>=INF: return None
    def back(X,c,i,j):
        tgt=IN[i,j][X,c]
        if j==i+1:
            for x,K in Tby.get(ch[i],[]):
                if x==X and C[K,c]==tgt: return (X,c,i,j,K,[])
        lo=np.searchsorted(bX,X); hi=np.searchsorted(bX,X,side='right')
        for k in range(i+1,j):
            if (i,k) in IN and (k,j) in IN:
                v=CB[lo:hi,c]+LV[i,k][lo:hi,c]+RV[k,j][lo:hi,c]
                r=np.flatnonzero(v==tgt)
                if len(r):
                    r=lo+r[0]
                    return (X,c,i,j,bK[r],[back(bY[r],M.nxt[c,bL[r],0],i,k),back(bZ[r],M.nxt[c,bL[r],1],k,j)])
        lo=np.searchsorted(uX,X); hi=np.searchsorted(uX,X,side='right')
        for r in range(lo,hi):
            cc=M.nxt[c,uL[r],2]; v=IN[i,j][uY[r],cc]
            if v<tgt and CU[r,c]+v==tgt: return (X,c,i,j,uK[r],[back(uY[r],cc,i,j)])
        raise Exception('backtrace')
    return int(IN[0,n][tune['root'],0]), back(tune['root'],0,0,n)
def spans(t,acc):
    if t[3]-t[2]>=2: acc.add((t[2],t[3]))
    for c in t[5]: spans(c,acc)
    return acc
def steps(t,M,c,acc):
    K=int(t[4]); L=K%NL; acc.append((K,c))
    kids=t[5]
    for i,ch in enumerate(kids):
        steps(ch,M,int(M.nxt[c,L,2 if len(kids)==1 else i]),acc)
    return acc
def mb(p): return max(1,int(round(-math.log2(p)*1000)))
def fit(trees,M,fK,proj,alpha=5.0):
    """cost[K,state]; counts by (fK(K),state), backed off to (fK(K),proj(state)), then to fK(K)."""
    c2=collections.Counter(); n2=collections.Counter(); c1=collections.Counter(); n1=collections.Counter()
    c0=collections.Counter(); tot=0
    for t in trees:
        for K,c in steps(t,M,0,[]):
            k=fK(K); p=proj(M.states[c])
            c2[k,c]+=1; n2[c]+=1; c1[k,p]+=1; n1[p]+=1; c0[k]+=1; tot+=1
    nk=len(set(fK(K) for K in range(NK)))
    C=np.zeros((NK,M.n),dtype=np.int64)
    for K in range(NK):
        k=fK(K); q=(c0[k]+1)/(tot+nk)
        for c in range(M.n):
            p=proj(M.states[c])
            p1=(c1[k,p]+alpha*q)/(n1[p]+alpha)
            C[K,c]=mb((c2[k,c]+alpha*p1)/(n2[c]+alpha))
    return C
# ---- the variants, fixed in advance
def grp(L): return 0 if L==0 else 1 if L==1 else 2 if L==5 else 3     # prolong, fifth, applied, other
ROOT=('root',)
def one(g):   # one level: (pos, g(parent label))
    st=[ROOT]+[(pos,a) for pos in range(3) for a in sorted(set(g(L) for L in range(NL)))]
    return Machine(st,lambda s,L,pos:(pos,g(L))), (lambda s:s)
def two(g1,g2):  # two levels: (pos, g1(parent), pos of parent, g2(grandparent)); the parent of the root's children has no parent
    A1=sorted(set(g1(L) for L in range(NL))); A2=sorted(set(g2(L) for L in range(NL)))
    st=[ROOT]+[(pos,a,None,None) for pos in range(3) for a in A1]+\
       [(pos,a,p2,b) for pos in range(3) for a in A1 for p2 in range(3) for b in A2]
    def step(s,L,pos):
        if s==ROOT: return (pos,g1(L),None,None)
        return (pos,g1(L),s[0],g2_of(s))
    def g2_of(s): return s[4] if len(s)>4 else None
    # the state must remember its own parent's label under g2: keep it as a fifth field
    st=[ROOT]+[(pos,a,None,None,b) for pos in range(3) for a in A1 for b in A2]+\
       [(pos,a,p2,b0,b) for pos in range(3) for a in A1 for p2 in range(3) for b0 in A2 for b in A2]
    def step(s,L,pos):
        if s==ROOT: return (pos,g1(L),None,None,g2(L))
        return (pos,g1(L),s[0],s[4],g2(L))
    return Machine(st,step), (lambda s: s if s==ROOT else (s[0],s[1]))
pro=lambda L:L==0
cls_=lambda K:K
VARIANTS={
 'base: position, prolongation above': lambda: one(pro),
 'V1: position, kind above in four groups': lambda: one(grp),
 'V2: two levels of (position, prolongation)': lambda: two(pro,pro),
 'V3: (position, four groups) above, (position, prolongation) above that': lambda: two(grp,pro),
}
if __name__=='__main__':
    name=sys.argv[3]
    M,proj=VARIANTS[name]()
    uni=np.ones((NK,M.n),dtype=np.int64)*1000
    gold={}
    for t in tunes:
        r=parse(t,uni,M,allowed=t['spans'])
        if r: gold[t['id']]=r[1]
    h=n=0
    for f in range(5):
        C=fit([gold[t['id']] for t in tunes if t['id']%5!=f and t['id'] in gold],M,cls_,proj)
        for t in tunes:
            if t['id']%5!=f: continue
            r=parse(t,C,M)
            if r:
                s=spans(r[1],set()); h+=len(s&t['spans']); n+=len(s)
        print(f'  {name} after fold {f}: {h} of {n}',flush=True)
    print(f'{name} ({M.n} states): {h} of {n} = {100*h/n:.1f}%',flush=True)
