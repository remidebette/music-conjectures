"""Compare cost models for the extended 2020 grammar against the Jazz Harmony Treebank, quickly.

A test bench, not a result: it needs numpy, proves nothing, and what it finds is run again in Lean
(scripts/TreebankContext.lean), where the tree scored is certified the cheapest.

  lake env lean --run scripts/GrammarDump.lean > rules.txt
  python scripts/jht_explore.py rules.txt jht_lines.txt ["model;model" [iterations [alpha]]]

It reads the grammar's rules from GrammarDump.lean and the tunes from jht_convert.py (the treebank
stays outside the repository), and prints totals only: for each model, over five folds, the share
of the spans of the cheapest tree that are spans of the experts' tree. A model says what a rule's
cost depends on: the rule's kind (schema), the class of the symbol, and the symbol's context (the
kind of the rule above and the symbol's place in it). With iterations > 1 the training trees are
chosen again under the fitted costs.
"""
import sys, math, numpy as np, collections
RULES=sys.argv[1]; LINES=sys.argv[2]
INF=10**9
NS=228; NCLS=19
# ---- grammar
rules=[]
for l in open(RULES,encoding='utf-8'):
    x,c,s,items,_=l.rstrip('\n').split('|')
    rules.append((int(x),int(c),int(s),items.split(' ')))
clsOf={x:c for x,c,_,_ in rules}
def label(x,s,it):
    if s!=17: return s
    if len(it)==2:
        y,z=int(it[0][1:]),int(it[1][1:])
        if y==x: return 18            # X -> X dim   (dimAfter)
        if z==x: return 19            # dim -> Y dim (dimHead / dimCommon)
    return 17
NL=20
NCTX=1+NL*3
def ctx(L,pos): return 1+L*3+pos     # pos 0 left, 1 right, 2 unary child
B=[(x,int(it[0][1:]),int(it[1][1:]),label(x,s,it),c) for x,c,s,it in rules if len(it)==2]
U=[(x,int(it[0][1:]),label(x,s,it),c) for x,c,s,it in rules if len(it)==1 and it[0][0]=='n']
T=[(x,it[0][1:],label(x,s,it),c) for x,c,s,it in rules if len(it)==1 and it[0][0]=='t']
B.sort(); U.sort()
bX=np.array([b[0] for b in B]); bY=np.array([b[1] for b in B]); bZ=np.array([b[2] for b in B])
bL=np.array([b[3] for b in B]); bK=np.array([b[4]*NL+b[3] for b in B])
uX=np.array([u[0] for u in U]); uY=np.array([u[1] for u in U]); uL=np.array([u[2] for u in U])
uK=np.array([u[3]*NL+u[2] for u in U])
def starts(a):
    idx=np.flatnonzero(np.r_[True,a[1:]!=a[:-1]]); return idx,a[idx]
bS,bSX=starts(bX); uS,uSX=starts(uX)
Tby=collections.defaultdict(list)
for x,t,L,c in T: Tby[t].append((x,c*NL+L))
NK=NCLS*NL
# ---- tunes
tunes=[]
for l in open(LINES,encoding='utf-8'):
    p=l.strip().split('|')
    if len(p)!=4: continue
    t,m=p[1].split(' ')
    spans=set(tuple(map(int,s.split(','))) for s in p[3].split(' ') if s)
    tunes.append(dict(id=int(p[0]),root=int(t)*2+int(m),ch=p[2].split(' '),spans=spans))
# ---- parser
def parse(tune,C,allowed=None):
    """C: int array (NK,NCTX) of costs. Returns (cost, tree) or None. tree=(X,ctx,i,j,K,children)"""
    ch=tune['ch']; n=len(ch)
    IN={}; LV={}; RV={}
    CB=C[bK]; CU=C[uK]
    def close(cell):
        for _ in range(40):
            v=cell[uY,ctx(uL,2)]
            cand=np.minimum(CU+v[:,None],INF)
            red=np.minimum.reduceat(cand,uS,axis=0)
            new=np.minimum(cell[uSX],red)
            if (new==cell[uSX]).all(): break
            cell[uSX]=new
    def finish(i,j,cell):
        close(cell); IN[i,j]=cell
        LV[i,j]=cell[bY,ctx(bL,0)]; RV[i,j]=cell[bZ,ctx(bL,1)]
    for i in range(n):
        cell=np.full((NS,NCTX),INF,dtype=np.int64)
        for x,K in Tby.get(ch[i],[]): cell[x]=np.minimum(cell[x],C[K])
        finish(i,i+1,cell)
    for ln in range(2,n+1):
        for i in range(n-ln+1):
            j=i+ln
            if allowed is not None and (i,j) not in allowed: continue
            ks=[k for k in range(i+1,j) if (i,k) in IN and (k,j) in IN]
            if not ks: continue
            val=np.min(np.stack([LV[i,k]+RV[k,j] for k in ks]),axis=0)
            cand=np.minimum(CB+val[:,None],INF)
            cell=np.full((NS,NCTX),INF,dtype=np.int64)
            cell[bSX]=np.minimum.reduceat(cand,bS,axis=0)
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
                v=CB[lo:hi,c]+LV[i,k][lo:hi]+RV[k,j][lo:hi]
                r=np.flatnonzero(v==tgt)
                if len(r):
                    r=lo+r[0]
                    return (X,c,i,j,bK[r],[back(bY[r],ctx(bL[r],0),i,k),back(bZ[r],ctx(bL[r],1),k,j)])
        lo=np.searchsorted(uX,X); hi=np.searchsorted(uX,X,side='right')
        for r in range(lo,hi):
            cc=ctx(uL[r],2); v=IN[i,j][uY[r],cc]
            if v<tgt and CU[r,c]+v==tgt: return (X,c,i,j,uK[r],[back(uY[r],cc,i,j)])
        raise Exception('backtrace')
    return int(IN[0,n][tune['root'],0]), back(tune['root'],0,0,n)
def spans(t,acc):
    if t[3]-t[2]>=2: acc.add((t[2],t[3]))
    for c in t[5]: spans(c,acc)
    return acc
def steps(t,acc):
    acc.append((int(t[4]),int(t[1])))
    for c in t[5]: steps(c,acc)
    return acc
def mb(p): return max(1,int(round(-math.log2(p)*1000)))
# ---- models: fK maps K->k', fC maps ctx->c'
def fit(trees,fK,fC,alpha=5.0):
    cnt=collections.Counter(); ck=collections.Counter(); cc=collections.Counter(); tot=0
    for t in trees:
        for K,c in steps(t,[]):
            k,cx=fK(K),fC(c); cnt[k,cx]+=1; ck[k]+=1; cc[cx]+=1; tot+=1
    nk=len(set(fK(K) for K in range(NK)))
    C=np.zeros((NK,NCTX),dtype=np.int64)
    for K in range(NK):
        k=fK(K); q=(ck[k]+1)/(tot+nk)
        for c in range(NCTX):
            cx=fC(c)
            C[K,c]=mb((cnt[k,cx]+alpha*q)/(cc[cx]+alpha))
    return C
lab=lambda K:K%NL
def cpos(c): return 0 if c==0 else 1+(c-1)%3            # root,left,right,unary
def cpar(c): return -1 if c==0 else (c-1)//3
MODELS={
 'schemas': (lab, lambda c:0),
 'per class': (lambda K:K, lambda c:0),
 'schema|position': (lab, cpos),
 'schema|parent schema': (lab, cpar),
 'schema|parent,position': (lab, lambda c:c),
 'schema|prolong-parent,position': (lab, lambda c:(cpos(c), cpar(c)==0)),
 'class|position': (lambda K:K, cpos),
 'class|parent,position': (lambda K:K, lambda c:c),
 'class|parent': (lambda K:K, cpar),
 'class|prolong-parent,position': (lambda K:K, lambda c:(cpos(c), cpar(c)==0)),
}
if __name__=='__main__':
    uni=np.ones((NK,NCTX),dtype=np.int64)*1000
    gold={}
    for t in tunes:
        r=parse(t,uni,allowed=t['spans'])
        if r: gold[t['id']]=r[1]
    print('covered',len(gold),'of',len(tunes),flush=True)
    names=sys.argv[3].split(';') if len(sys.argv)>3 and sys.argv[3] else list(MODELS)
    iters=int(sys.argv[4]) if len(sys.argv)>4 else 1
    alpha=float(sys.argv[5]) if len(sys.argv)>5 else 5.0
    for name in names:
        fK,fC=MODELS[name]
        H=[0]*iters; N=[0]*iters
        for f in range(5):
            train=[t for t in tunes if t['id']%5!=f and t['id'] in gold]
            trees=[gold[t['id']] for t in train]
            for it in range(iters):
                C=fit(trees,fK,fC,alpha)
                for t in tunes:
                    if t['id']%5!=f: continue
                    r=parse(t,C)
                    if r:
                        s_=spans(r[1],set()); H[it]+=len(s_&t['spans']); N[it]+=len(s_)
                if it+1<iters:
                    trees=[parse(t,C,allowed=t['spans'])[1] for t in train]
        for it in range(iters):
            print(f'{name} a={alpha} iter {it}: {H[it]} of {N[it]} = {100*H[it]/N[it]:.1f}%',flush=True)
