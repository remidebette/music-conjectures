"""Certificates for MusicConjectures/Paths/BackbiteThirdsRules.lean, from trees of cases found by search.

A tree has one case per line: number, parent, the partial row (its strands in brackets, END when the last note is known), then
W rank to moves (closed: backbites lead to the case `to`, or to what is wanted when it is negative) or Q kind note rank
(a question; the children are the answers). A case that others refer to, or a root, becomes an entry of the book; the
questions below it, down to the next entries, are its list of operations (Backbite.Share.run). The search also drops
cases by an argument (a missing note with too few neighbours left); here further questions replace it. Everything is
run here before it is printed, and nothing here is trusted: the kernel checks the result.

    python scripts/backbite_thirds_cert.py books DIR OUT                  the two general books, and 25 to 43 notes
    python scripts/backbite_thirds_cert.py rings DIR OUT 5-14 15-19 ...   one file for each range of 5 to 24 notes

DIR has the output of scripts/backbite_thirds.cpp: start, sweep, last, restart25, ..., resweep25, ... for the first, ring5, ... for
the second.
"""
import sys
sys.setrecursionlimit(1000000)
S=(3,-3,4,-4); C=30; RING=0     # C: the number of the note 0; RING: the number of notes, 0 for a line
nb=lambda a:[(a+d)%RING if RING else a+d for d in S]
rail=lambda a,b: (a-b)%RING in (3,RING-3) if RING else abs(a-b)==3
def seen(s,x,a):
    """the note a, seen from x, upwards for 0, downwards for 1"""
    v=x-a if s else x+a; return v%RING if RING else v
def parse(t):
    end=t.rstrip().endswith('END'); r=[]
    for g in t.replace('END','').split(']'):
        if g.strip(): r+=[int(x) for x in g.strip().strip('[').split()]+[None]
    return tuple(r[:-1] if end else r)
def kids(r,q,W=None):
    k,v=q
    if W is not None: W.update([v] if k==1 else nb(v))
    if k==1: return [r[:i]+(None,v,None)+r[i+1:] for i,a in enumerate(r) if a is None]
    i=r.index(v); meet=lambda b: b is None or b in nb(v)
    if k==2:
        assert r[i+1] is None; o=[r[:i+1]+r[i+2:]] if i+2>=len(r) or meet(r[i+2]) else []
        return o+[r[:i+1]+(w,)+r[i+1:] for w in nb(v) if w not in r]
    assert r[i-1] is None; o=[r[:i-1]+r[i:]] if i<2 or meet(r[i-2]) else []
    return o+[r[:i]+(w,)+r[i:] for w in nb(v) if w not in r]
def play(r,ms,cut):
    """the row after the backbites, the joints made and taken away"""
    a=b=0
    for v in ms:
        if v==999: r=r[::-1]; continue
        i=r.index(v); x=r[0]; u=r[i-1]; assert x is not None and u is not None and v in nb(x) and cut(u,v),(r,v)
        a+=not rail(x,v); b+=not rail(u,v); r=r[:i][::-1]+r[i:]
    return r,a,b
def con(r,a,b): return any((c==a and d==b) or (c==b and d==a) for c,d in zip(r,r[1:]))
def emb(r,s,f=lambda a:a):
    """emb of BackbiteShare"""
    def go(i,free,j):
        while True:
            if i==len(r): return j==len(s) or (j==len(s)-1 and s[j] is None)
            if j==len(s): return free
            if s[j] is None:
                if j+1==len(s): return True
                free=True; j+=1
            if r[i] is not None and r[i]==f(s[j]): i+=1; j+=1; free=False
            elif not free: return False
            else: i+=1
    return go(0,False,0)
def lacks(r,known,hi=99,more={}):
    """lacks of BackbiteShare: a note without a neighbour it is known to have"""
    for i,a in enumerate(r):
        if a is None: continue
        need=[w for w,k in ((a+3,known(a)),(a-3,known(a-3))) if k and w<=hi]+more.get(a,[])
        x=r[i-1] if i else 'end'; y=r[i+1] if i+1<len(r) else 'end'
        if x is not None and y is not None and any(w not in (x,y) for w in need): return True
        if (x is not None or y is not None) and len(need)==2 and not set(need)&{x,y}: return True
    return False
def questions(r):
    for i,v in enumerate(r):
        if v is None: continue
        if i+1<len(r) and r[i+1] is None: yield (2,v)
        if i and r[i-1] is None: yield (3,v)
def tight(r):
    z=set(r)-{None}; free=lambda u: u not in z or any(0<=j<len(r) and r[j] is None for j in (r.index(u)-1,r.index(u)+1))
    return [w for w in sorted({w for v in z for w in nb(v)}-z) if sum(map(free,nb(w)))<=1]
def refute(r,bad,W):
    """questions that show that no row has the shape r"""
    def go(r,d,dead):
        if bad(r): return [('bad',r)],set()
        if (r,d) in dead: return None
        c=[]
        for q in list(questions(r))+[(1,w) for w in tight(r)]:
            k=kids(r,q)
            if not k: w=set(); kids(r,q,w); return [('ask',)+q],w
            c.append((sum(not bad(x) for x in k),q[0]==1,q,k))
        if d>0:
            for _,_,q,k in sorted(c)[:8]:
                out=[('ask',)+q]; w=set(); kids(r,q,w)
                for x in k:
                    z=go(x,d-1,dead)
                    if z is None: break
                    out+=z[0]; w|=z[1]
                else: return out,w
        dead.add((r,d)); return None
    for d in range(12):
        z=go(r,d,set())
        if z: W|=z[1]; return z[0]
    raise ValueError(r)
# ---- 5 to 24 notes: one book for each number
def code(ms):
    """backbites as pairs of digits (play of BackbiteShare)"""
    z=0
    for v in reversed(ms): z=100*z+(99 if v==999 else v+C+1)
    return z
def load(lines):
    N=[]
    for l in lines:
        a,b=l.rstrip('\n').split('|'); h=a.split('[',1); i,par=map(int,h[0].split()); assert i==len(N); N.append((par,parse('['+h[1]),b.split()))
    K=[{} for _ in N]
    for i,(par,r,_) in enumerate(N):
        if par>=0: K[par][r]=i
    return N,K
def tree(N,K):
    """the entries of the book of a tree: (partial row, operations), those needed first; and their numbers"""
    ref={int(w[2]) for _,_,w in N if w[0]=='W' and int(w[2])>=0}|{i for i,x in enumerate(N) if x[0]==-1}; E=[]; num={}
    def go(i,top,need):
        _,r,w=N[i]
        if i in ref and not top: need.add(i); return [('ref',i,(),r,0,0)]
        if w[0]=='W':
            ms=[int(x) for x in w[3:]]; q,a,b=play(r,ms,lambda u,v: True); to=int(w[2])
            if to>=0: need.add(to); return [('ref',to,ms,q,a,b)]
            return [('win',to,ms,q,a,b)]
        q=({'0':1,'1':3,'2':2}[w[1]],int(w[2])); out=[('ask',)+q]
        for x in kids(r,q): out+=child(i,x,need)
        return out
    def child(i,x,need):
        if x in K[i]: return go(K[i][x],False,need)
        if x[-1] is None and x[:-1] in K[i]:
            q=(2,x[-2]); out=[('ask',)+q]
            for y in kids(x,q): out+=go(K[i][y],False,need) if y==x[:-1] else refute(y,lambda r: False,set())
            return out
        return refute(x,lambda r: False,set())
    memo={}; active=set()
    for i in sorted(ref):
        stack=[i]
        while stack:
            j=stack[-1]
            if j in num: stack.pop(); continue
            active.add(j)
            if j not in memo: need=set(); memo[j]=(go(j,True,need),need)
            ops,need=memo[j]; need=[k for k in need if k not in num]
            if need: assert not active&set(need),'circle'; stack+=need; continue
            out=[]
            for o in ops:
                if o[0]=='ask': out.append(10*(o[2]+C)+o[1]); continue
                _,to,ms,q,a,b=o
                if o[0]=='win': k=99 if to==-1 else plain_seen(q); assert k!=99 or a<b
                else:
                    e=E[num[to]]; assert a<=b; k=100+2*num[to]+[s for s in (0,1) if emb(q,e[0],lambda a: seen(s,q[0],a))][0]
                assert k<10000; out.append(10*(k+10000*code(ms)))
            num[j]=len(E); E.append((N[j][1],out)); active.discard(j); stack.pop()
    return E,num
def plain(n):
    """the plain row: by rails from 0, one ring or three, each from the note above the last start"""
    k=n if n%3 else n//3; return tuple((3*i+i//k)%n for i in range(n))
def plain_seen(q): return [s for s in (0,1) if emb(q,plain(RING),lambda a: seen(s,q[0],a))][0]
# ---- the general books, and what is done again for 25 to 43 notes
def setring(n):
    global RING,C
    RING=n; C=0 if n else 30
class Node:
    """a case of a tree: parent, partial row, words of its line, `fam` (read), children by row, the case it leads to"""
    __slots__='par row w fam kids to base'.split()
def read(lines,base,fam,out):
    """put the nodes of one tree in `out`, numbered from `base`; `fam`: the number of free notes it is for, or None"""
    ns=[]
    for l in lines:
        a,b=l.rstrip('\n').split('|'); h=a.split('[',1); i,par=map(int,h[0].split()); x=Node(); x.par=par+base if par>=0 else -1; x.row=parse('['+h[1]); x.w=b.split(); x.fam=fam; x.kids={}; x.base=base; x.to=None
        if x.w[0]=='W':
            t=x.w[2]; x.to=int(t[1:]) if t[0]=='M' else int(t)+base if int(t)>=0 else int(t)
        out[base+i]=x; ns.append(x)
    for i,x in enumerate(ns):
        if x.par>=0: out[x.par].kids[x.row]=base+i
    return len(ns)
def moves(x): return [int(v) for v in x.w[3:]]
def quest(x): return ({'0':1,'1':3,'2':2}[x.w[1]],int(x.w[2]))
def grown(r,m,t,n):
    """how many notes longer; m: rails above are known (t), the number of free notes"""
    M=(lambda v: v%n) if n else (lambda v: v); b=0
    while b<60 and con(r,M(b-2),M(b+1)): b+=1
    assert all(con(r,M(v),M(v+3)) for v in range(-11,b-2)),r
    near=lambda b: r[0] is not None and ((r[0]-b+2)%n<=6 if n else b-2<=r[0]<=b+4)
    if t and b>=m: return b if near(b) else m
    assert b>=1 and near(b),(r,b); return b
def shape(q,n):
    """the number of a block (start of BackbiteThirdsRules)"""
    x=q[0]; M=(lambda v: v%n) if n else (lambda v: v)
    for s in (0,1):
        for e in range(-2,5):
            g=lambda v: M(x+e-v if s else x-e+v)
            if all(con(q,g(v),g(v+3)) for v in range(-11,-2)): return 10*s+e+2
    raise ValueError(q)
def lacksn(r,m,n):
    """lacks, modulo n: the rails from the notes m+1 to n-12 are known"""
    kr=lambda v: m<v<=n-12
    for i,a in enumerate(r):
        if a is None: continue
        need=([a+3] if kr(a) else [])+([a-3] if a>=3 and kr(a-3) else [])
        x=r[i-1] if i else 'end'; y=r[i+1] if i+1<len(r) else 'end'
        if x is not None and y is not None and any(w not in (x,y) for w in need): return True
        if (x is not None or y is not None) and len(need)==2 and not set(need)&{x,y}: return True
    return False
class General:
    """a general book: the entries, those needed first; num gives the entry of a node, ref has the nodes that become entries"""
    def __init__(s,mode,nodes,ref): s.mode=mode; s.nodes=nodes; s.ref=ref; s.num={}; s.E=[]
    def ops(s,i,view=lambda x:x,bad=None,n=0):
        """the operations of the node i, down to the next entries, its rows seen through view (modulo n); what the backbites
        take away; the notes of the questions"""
        W=set(); out=[]; X=s.nodes; bad=bad or (lambda r: False); cut=[]
        def ref(j,ms,r):
            q,a,b=play(r,ms,lambda u,v: cut.append((u,v)) or True); out.append(['ref',j,ms,q,a,b])
        def go(i,top):
            x=X[i]; r=view(x.row)
            if i in s.ref and not top: ref(i,[],r); return
            if x.w[0]=='W':
                if x.to>=0: ref(x.to,moves(x) if not n else [v if v==999 else v%n for v in moves(x)],r)
                else:
                    q,a,b=play(r,moves(x) if not n else [v if v==999 else v%n for v in moves(x)],lambda u,v: cut.append((u,v)) or True); out.append(['win',x.to,[v if v==999 or not n else v%n for v in moves(x)],q,a,b])
                return
            k,v=quest(x); v=v%n if n else v; K={}
            for y,j in x.kids.items(): K[view(y)]=j
            out.append(['ask',k,v])
            def child(y):
                if y in K: return go(K[y],False)
                if y[-1] is None and y[:-1] in K:
                    out.append(['ask',2,y[-2]])
                    for z in kids(y,(2,y[-2]),W):
                        if z==y[:-1]: go(K[z],False)
                        else: out.extend(refute(z,bad,W))
                    return
                out.extend(refute(y,bad,W))
            for y in kids(r,(k,v),W): child(y)
        go(i,True)
        for o in out:
            if o[0]=='ask': W|={o[2]}|(set(nb(o[2])) if o[1]>1 else set())
        return out,cut,W
    def add(s,i):
        """the entry of the node i, after those it needs"""
        st=[i]; memo={}
        while st:
            j=st[-1]
            if j in s.num: st.pop(); continue
            x=s.nodes[j]
            if j not in memo:
                fam=x.fam; bad=(lambda r: lacks(r,lambda v: v>fam)) if fam is not None else None
                memo[j]=s.ops(j,bad=bad)
            out,cut,W=memo[j]; need=[o[1] for o in out if o[0]=='ref' and o[1] not in s.num]
            if need: assert not any(k in memo and k!=j and k in st for k in need),'circle'; st+=need; continue
            lam=max([-1]+[min(u,v) for u,v in cut if rail(u,v)]+[s.E[s.num[o[1]]]['lim'] for o in out if o[0]=='ref']) if s.mode=='sweep' else -30
            if x.fam is not None: assert lam<=x.fam,(lam,x.fam); lam=x.fam
            s.enter(j,x.row,lam,int(x.fam is not None),out,W); st.pop()
        return s.num[i]
    def enter(s,j,row,lam,t,out,W):
        """lo, hi: the stretch of notes of the entry; L: the least number of notes for which it holds, with all it needs"""
        A=[a for a in row if a is not None]+list(W); lo,hi=min(A+[0]),max(A+[0]); assert lo<=-4 or s.mode=='start'
        if t:
            for o in out:
                if o[0]=='bad':
                    while not lacks(o[1],lambda v: v>lam,hi+3): hi+=1; assert hi<60
        else: assert all(o[0]!='bad' for o in out)
        code_=[encode(o,s,0,lam,t) for o in out]; refs=[s.num[o[1]] for o in out if o[0]=='ref']
        L=max([hi-lo+5]+[s.E[k]['L'] for k in refs]); s.E.append(dict(row=row,lim=lam,t=t,ops=code_,lo=lo,hi=hi,L=L,refs=refs,node=j)); s.num[j]=len(s.E)-1; return len(s.E)-1
def encode(o,G,n,lam,t,ringnum=None):
    """an operation as a number (run of BackbiteShare); the reasons are those of BackbiteThirdsRules, or for n notes of
    BackbiteThirdsWrap, whose own entries are in ringnum"""
    if o[0]=='ask': return 10*(o[2]+C)+o[1]
    if o[0]=='bad': return 4
    ms,q=o[2],o[3]
    if o[0]=='win':
        if G.mode=='sweep': k=grown(q,lam,t,n)
        elif o[1]==-1: assert o[4]<o[5]; k=99
        else: k=shape(q,n)
        assert k<100
    else:
        kind=0; j=o[1]
        if ringnum is not None and j in ringnum: kind=1; e=ringnum[j]; idx=e['idx']; row=e['row']; tr=lambda a:a
        else: idx=G.num[j]; e=G.E[idx]; row=e['row']; tr=(lambda a:a%n) if n else (lambda a:a)
        if G.mode=='sweep':
            assert emb(q,row,tr) and e['lim']<=lam and (not e['t'] or (t and e['lim']==lam)),(q,row,e['lim'],lam); k=100+(2*idx+kind if n else idx)
        else:
            x=q[0]; assert o[4]<=o[5]; g=[z for z in (0,1) if emb(q,row,lambda a: seen(z,x,tr(a)))]; assert g,(q,row); k=100+((4*idx+2*kind if n else 2*idx)+g[0])
    assert k<10000,k; return 10*(k+10000*code(ms))
def load_all(d):
    """the trees of DIR: start; sweep with the last notes after it; and, for each number of notes, what is done again"""
    setring(0); S={}; ns=read(open(d+'/start'),0,None,S)
    X={}; gE=read(open(d+'/sweep'),0,None,X); F={}
    for l in open(d+'/last'):
        if l[0]=='#': c=F.setdefault(int(l.split()[1]),[])
        else: c.append(l)
    famroot={}
    for r in range(21,0,-1):
        k=read(F[r],gE,r,X); famroot[r]={X[i].row:i for i in range(gE,gE+k) if X[i].par<0}; gE+=k
    P={}
    for n in range(25,44):
        for m,G in (('restart',ns),('resweep',gE)):
            Y={}; root={}; t=[]; imp={}; cur=None
            def flush():
                if cur is not None: read(t,cur[1],None,Y); root[cur[0]]=cur[1]
            for l in open(d+'/%s%d'%(m,n)):
                if l[0]=='#':
                    flush(); t=[]; w=l.split(); cur=None
                    if w[2]=='impossible': imp[int(w[3])]=int(w[1])
                    else: cur=(int(w[1]),int(w[2]))
                else: t.append(l)
            flush(); P[m,n]=(Y,root,imp)
            for x in Y.values(): x.to=imp.get(x.to,x.to)
    # a case that is an earlier one, as it stands
    def alias(i):
        while X[i].w[0]=='W' and X[i].to>=0 and len(X[i].w)==3: i=X[i].to
        return i
    for x in X.values():
        if x.to is not None and x.to>=0: x.to=alias(x.to)
    for (m,n),(Y,root,_) in P.items():
        if m=='resweep':
            to={v:alias(g) for g,v in root.items() if alias(g)!=g}
            for x in Y.values(): x.to=to.get(x.to,x.to)
            for x in Y.values():
                if x.to is not None and 0<=x.to<gE: x.to=alias(x.to)
    for r in famroot: famroot[r]={k:alias(i) for k,i in famroot[r].items()}
    return S,ns,X,gE,famroot,P
class At:
    """the book for n notes: Y has the trees found for n, root the node of Y that does a general case again"""
    def __init__(s,n,G,Y,root): s.n=n; s.G=G; s.Y=Y; s.root=root; s.E=[]; s.ring={}; s.active=set(); s.ref={x.to for x in Y.values() if x.to is not None and x.to>=0}|set(root.values()); s.byring={v:k for k,v in root.items()}
    def need(s,g):
        """the general case of the node g, when it does not hold"""
        k=s.G.num[g]; e=s.G.E[k]
        if e['L']<=s.n or g in s.ring: return
        if g in s.root: s.redo(s.root[g]); s.ring[g]=s.ring[s.root[g]]; assert emb(s.view(e['row']),s.ring[g]['row'])
        else: s.fallback(g,e)
    def view(s,r): return tuple(None if a is None else a%s.n for a in r)
    def bad(s,lam,t):
        n=s.n; dup=lambda r: len({a for a in r if a is not None})<sum(a is not None for a in r)
        return lambda r: dup(r) or (t and lacksn(r,lam,n))
    def finish(s,key,row,lam,t,out):
        for o in out:
            if o[0]=='ref':
                if o[1] in s.Y: s.redo(o[1])
                else: s.need(o[1])
        setring(s.n); ops=[encode(o,s.G,s.n,lam,t,s.ring) for o in out]
        s.ring[key]=dict(idx=len(s.E),row=row,lim=lam,t=t); s.E.append((row,lam,t,ops))
    def redo(s,i):
        if i in s.ring: return
        assert i not in s.active,'circle'; s.active.add(i); j=i
        while s.Y[j].par>=0: j=s.Y[j].par
        e=s.G.E[s.G.num[s.byring[j]]]; lam=e['lim']; t=e['t']; setring(s.n)
        out,cut,W=General(s.G.mode,s.Y,s.ref).ops(i,bad=s.bad(lam,t),n=s.n); s.check(cut,lam); s.finish(i,s.Y[i].row,lam,t,out)
    def check(s,cut,lam):
        if s.G.mode=='sweep':
            for u,v in cut:
                if rail(u,v): z=v if (u-v)%s.n==3 else u; assert (z+11)%s.n<=lam+11,(u,v,lam)
    def fallback(s,g,e):
        """no tree was found for n: the general one, read modulo n, or questions that show that no row has this shape"""
        assert ('g',g) not in s.active,'circle'; s.active.add(('g',g)); setring(s.n); lam=e['lim']; t=e['t']; bad=s.bad(lam,t); row=s.view(e['row'])
        if bad(row): out=[('bad',)]
        elif isinstance(g,tuple): out=refute(row,bad,set())
        else: out,cut,W=s.G.ops(g,view=s.view,bad=bad,n=s.n); s.check(cut,lam)
        s.finish(g,row,lam,t,out)
def general(d):
    """the general books, start and sweep, with what each entry is used for, and the table of the sweep: for r free notes, the entry
    of each way to begin"""
    S,ns,X,gE,famroot,P=load_all(d)
    def refs(X,m,gE,roots):
        R=set(roots)|{x.to for x in X.values() if x.to is not None and x.to>=0}
        for (k,n),(Y,_,_) in P.items():
            if k==m: R|={x.to for x in Y.values() if x.to is not None and 0<=x.to<gE}
        return R
    setring(0)
    RS=refs(S,'restart',ns,[i for i in S if S[i].par<0]); G=General('start',S,RS)
    for i in sorted(RS): G.add(i)
    XR=refs(X,'resweep',gE,[i for i in X if X[i].par<0 and X[i].fam is None]+[i for r in famroot for i in famroot[r].values()]); H=General('sweep',X,XR)
    for i in sorted(XR): H.add(i)
    mainroot={X[i].row:i for i in X if X[i].par<0 and X[i].fam is None}
    R=roots(); assert set(mainroot)==set(R)
    # the table: for r free notes, the entry of each way to begin
    table={}
    for r in range(1,23):
        row=[]
        for x in R:
            i=H.num[mainroot[x]]
            if H.E[i]['lim']<=r: row.append(i); continue
            assert r<22
            if x in famroot[r]: row.append(H.num[famroot[r][x]]); continue
            W=set(); out=refute(x,lambda q: lacks(q,lambda v: v>r),W); key=('refute',r,x)
            for o in out:
                if o[0]=='ask': W|={o[2]}|(set(nb(o[2])) if o[1]>1 else set())
            row.append(H.enter(key,x,r,1,out,W))
        table[r]=row
    used_=[99]*len(H.E)
    for r in range(22,0,-1):
        for j in table[r]: used_[j]=r
    sroots=[G.num[i] for i in S if S[i].par<0]; sused=[0 if j in sroots else 99 for j in range(len(G.E))]
    return G,H,sused,used_,table,sroots,P
def again(n,mode,P,g,us):
    """the book for n notes, and the entries that stand for the general ones that are used and do not hold"""
    Y,root,_=P[mode,n]; u=0 if mode=='restart' else min(n-12,22); A=At(n,g,Y,root); heads=[]
    for k,e in enumerate(g.E):
        if e['L']>n and us[k]<=u: A.need(e['node']); heads.append(A.ring[e['node']]['idx'])
    setring(0); return A,heads
def roots():
    import itertools
    R=[]
    for e in range(-2,5):
        first=(e,e-3,e-6,e-9) if e<=0 else (e,); ru=[tuple(c-3*k for k in range(4)) for c in (-2,-1,0) if c!=e]
        for o in itertools.permutations(ru):
            for z in itertools.product((0,1),repeat=len(ru)):
                r=first+(None,)
                for g,b in zip(o,z): r+=(g[::-1] if b else g)+(None,)
                R.append(r)
    return R
def split(R):
    """for each first note, questions that bring a row with a block to one of the 216 ways to begin"""
    known=lambda v: -11<=v<=-3; bad=lambda r: lacks(r,known)
    def go(r):
        if bad(r): return [4]
        for k,x in enumerate(R):
            if emb(r,x): return [10*k]
        for c in (-2,-1,0):
            if c not in r: q=(1,c); break
            q=None
            for v in (c,c-3,c-6):
                if con(r,v,v-3): continue
                i=r.index(v); q=(2,v) if i+1<len(r) and r[i+1] is None else (3,v); break
            if q: break
        if not q: print("STUCK",r)
        out=[10*(q[1]+C)+q[0]]
        for x in kids(r,q): out+=go(x)
        return out
    return [go((e,None)) for e in range(-2,5)]
def last():
    """nothing left free, and the two joints known: questions, then backbites that bring the row to one of the same kind,
    seen from the next note"""
    jt={-2:[2],2:[-2],-1:[3],3:[-1]}
    bad=lambda r: lacks(r,lambda v: v<=-3 or v>=1,99,jt)
    good=lambda q: all(con(q,v,v+3) for v in range(-6,7) if not -1<=v<=1)
    def moves(r):
        from collections import deque
        D={r:()}; Q=deque([r])
        while Q:
            q=Q.popleft()
            if good(q): return D[q]
            if len(D[q])==9: continue
            N=[(999,q[::-1])]
            for y in nb(q[0]) if q[0] is not None else ():
                if y in q and q.index(y)>1 and q[q.index(y)-1] is not None:
                    u=q[q.index(y)-1]
                    if not rail(u,y) or -6<=min(u,y)<=6: N.append((y,play(q,[y],lambda u,v: True)[0]))
            for m,z in N:
                if z not in D: D[z]=D[q]+(m,); Q.append(z)
        raise ValueError(r)
    # the end nearer the seam first
    want=[(v+3,v) if v<-1 else (v,v+3) for v in (-3,1,2,3,-4,-5,4,5,6,-6)]+[(-2,2),(-1,3)]
    def go(r):
        if bad(r): return [4]
        q=None
        for v in (-2,-1,0,1):
            if v not in r: q=(1,v); break
        for a,b in want:
            if q: break
            for v,w in ((a,b),(b,a)):
                if q or v not in r or con(r,a,b): continue
                i=r.index(v); q=(2,v) if i+1<len(r) and r[i+1] is None else (3,v)
        for v in (0,1):
            if q: break
            i=r.index(v)
            if i+1<len(r) and r[i+1] is None: q=(2,v)
            elif i and r[i-1] is None: q=(3,v)
        if not q:
            return [100000*code(moves(r))]
        out=[10*(q[1]+C)+q[0]]
        for x in kids(r,q): out+=go(x)
        return out
    return go((None,))
# ---- printing
def enc(r):
    z=0
    for a in reversed(r): z=100*z+(1 if a is None else a+C+2)
    return z
def array(E,a=0):
    """the entries as a tree for fast reading"""
    if len(E)==1: return '(.leaf %d)'%E[0]
    k=len(E)//2; return '(.branch %d %s %s)'%(a+k,array(E[:k],a),array(E[k:],a+k))
def wrap(s,ind='  '):
    import textwrap
    return '\n'.join(textwrap.wrap(s,100,initial_indent=ind,subsequent_indent=ind,break_long_words=False,break_on_hyphens=False))
HEAD="""module

public import Init.Data.RArray
public import Mathlib.Data.Nat.Notation

/-!
# Steps 3 and 4: the certificates of the %s

Printed by `scripts/backbite_thirds_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds. Nothing here is trusted: `BackbiteThirds%sOk` has the kernel
check them. How to read an entry and its operations: `BackbiteThirdsRules`.
-/

@[expose] public noncomputable section

namespace Backbite.Thirds
"""
def chunks(L):
    P=[]; cur=[]; w=0
    for e in L:
        cur.append(e); w+=len(e)
        if w>=2000: P.append(cur); cur=[]; w=0
    return P+[cur] if cur else P
def num(e,u):
    r,lo,hi,L=e['row'],e['lo']+30,e['hi']+30,e['L']; assert all(0<=x<100 for x in (u,L,lo,hi,e['lim']+30)) and hi-lo+4<L and len(r)<60 and lo<=30<=hi
    return enc(r)*10**11+u*10**9+L*10**7+lo*10**5+hi*10**3+(e['lim']+30)*10+e['t']
def book(E,u,name,what,extra=()):
    o=[HEAD%(what,name.capitalize()),'/-- The %d entries of the %s. -/\ndef %sBook : Lean.RArray ℕ :='%(len(E),what,name),wrap(array([num(e,x) for e,x in zip(E,u)])),'']
    P=chunks([e['ops'] for e in E]); a=0
    for i,c in enumerate(P): o+=['/-- The operations of the entries from %d on. -/\ndef %sOps%d : List (List ℕ) :='%(a,name,i),wrap('['+', '.join(map(str,c))+']'),'']; a+=len(c)
    return '\n'.join(o+list(extra)+['end Backbite.Thirds','']),list(map(len,P))
def allok(name,ok,ln,at):
    """the proof that all entries pass, from the parts"""
    h=lambda i: 'h%d'%i if i else '(Nat.zero_le _)'; k=len(at)-2; o=[]
    for i in range(k): o+=['  rcases Nat.lt_or_ge i %d with h%d | h%d'%(at[i+1],i+1,i+1),'  · exact passAll_spec %s%d %s (by rw [%s%d]; omega)'%(ok,i,h(i),ln,i)]
    return o+['  exact passAll_spec %s%d %s (by rw [%s%d]; omega)'%(ok,k,h(k),ln,k)]
def checks(name,sizes):
    Name=name.capitalize(); at=[sum(sizes[:i]) for i in range(len(sizes)+1)]
    o=["""module

public import MusicConjectures.Paths.BackbiteThirdsRules
public import MusicConjectures.Paths.BackbiteThirds%s

/-!
# Steps 3 and 4: the kernel checks the certificates of the %s

Printed by `scripts/backbite_thirds_cert.py`. The entries are checked in %d parts, so that no check
needs much memory; `%sBook_ok` puts them together.
-/

@[expose] public section

namespace Backbite.Thirds

/-- The entries from `a` on pass. -/
abbrev %sPasses (L : List (List ℕ)) (a : ℕ) : Prop :=
  passAll (%ss %sBook) L a = true
"""%(Name,name,len(sizes),name,Name,name,name)]
    for i,s in enumerate(sizes):
        o+=['theorem %s_ok%d : %sPasses %sOps%d %d := by decide +kernel'%(name,i,Name,name,i,at[i]),'theorem %s_len%d : %sOps%d.length = %d := by decide +kernel'%(name,i,name,i,s)]
    o+=['','/-- Every entry of the %s passes. -/'%name,'theorem %sBook_ok : ∀ i < %d, ∃ ops, %ss %sBook i ops = true := by'%(name,at[-1],name,name),'  intro i hi']
    return '\n'.join(o+allok(name,name+'_ok',name+'_len',at)+['','end Backbite.Thirds',''])
def numbers(lo,hi,Z,NS,NW):
    """the file for lo to hi notes"""
    global C
    o=["""module

public import MusicConjectures.Paths.BackbiteThirdsLinked
public import MusicConjectures.Paths.BackbiteThirdsWrap

/-!
# Steps 3 and 4: %s notes

Printed by `scripts/backbite_thirds_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds for each number of notes: the cases that go round the ring
(`BackbiteThirdsWrap`). Nothing here is trusted: the kernel checks it.
-/

@[expose] public section

namespace Backbite.Thirds
"""%('%d to %d'%(lo,hi) if lo<hi else lo)]
    for n in range(lo,hi+1):
        for (A,H),name,N in zip(Z[n],('start','sweep'),(NS,NW)):
            E=A.E; C=0; q='%s%d'%(name,n); L=[1000*enc(r)+10*(lam+30)+t for r,lam,t,_ in E]; C=30; assert all(len(r)<60 for r,*_ in E)
            o+=['/-- The %d cases of the %s for %d notes. -/\nnoncomputable def %s : Lean.RArray ℕ :='%(len(E),name,n,q),wrap(array(L or [0])),'']
            P=chunks([e[3] for e in E]); at=[0]
            for i,c in enumerate(P): o+=['noncomputable def %sOps%d : List (List ℕ) :='%(q,i),wrap('['+', '.join(map(str,c))+']'),'']
            for i,c in enumerate(P):
                o+=['theorem %s_ok%d : passAll (%ssAt %d %d %sBook %s) %sOps%d %d = true := by\n  decide +kernel'%(q,i,name,n,N,name,q,q,i,at[-1]),'theorem %s_len%d : %sOps%d.length = %d := by decide +kernel'%(q,i,q,i,len(c))]; at.append(at[-1]+len(c))
            u=0 if name=='start' else min(n-12,22)
            o+=['theorem %s_ok : ∀ i < %d, ∃ ops, %ssAt %d %d %sBook %s i ops = true := by'%(q,len(E),name,n,N,name,q),'  intro i hi']+(allok(q,q+'_ok',q+'_len',at) if P else ['  omega'])
            o+=['theorem %s_stands : stands %d %d %d %sBook %s %d 0'%(q,n,u,len(E),name,q,N),wrap(str(H)+' = true := by','    '),'  decide +kernel','']
        o+=['/-- Backbites link all rows of the steps 3 and 4 on %d notes. -/'%n,'theorem linked%d : BackbiteLinked (Tree.steps %d 3 4) :='%(n,n),
            '  linked_of_books (by norm_num)','    (started_used (by norm_num) (started startBook_ok) start%d_ok start%d_stands)'%(n,n),
            '    (swept_used (by norm_num) (swept sweepBook_ok) sweep%d_ok sweep%d_stands)'%(n,n),'']
    return '\n'.join(o+['end Backbite.Thirds',''])
def shift(n):
    """backbites from the plain row to the plain row seen from another note; the shift is prime to n"""
    from collections import deque
    from math import gcd
    p=plain(n); D={p:()}; Q=deque([p]); goal={tuple((a+t)%n for a in p):t for t in range(1,n) if gcd(t,n)==1}
    while Q:
        q=Q.popleft()
        if q in goal: return goal[q],D[q]
        if len(D[q])<9:
            for m,z in [(999,q[::-1])]+[(y,play(q,[y],lambda u,v: True)[0]) for y in nb(q[0]) if q.index(y)>1]:
                if z not in D: D[z]=D[q]+(m,); Q.append(z)
    raise ValueError(n)
RINGS="""module

public import MusicConjectures.Paths.BackbiteThirdsRing

/-!
# Steps 3 and 4: %s notes

Printed by `scripts/backbite_thirds_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds for each number of notes. Nothing here is trusted: the kernel
checks it (`ringPasses`).
-/

@[expose] public section

namespace Backbite.Thirds
"""
def rings(d,out,sizes):
    """one file for each range of numbers of notes"""
    global C,RING
    C=0
    for z in sizes:
        lo,hi=map(int,z.split('-')); o=[RINGS%(('%d to %d'%(lo,hi)) if lo<hi else lo)]
        for n in range(lo,hi+1):
            RING=n; N,K=load(open(d+'/ring%d'%n)); E,num=tree(N,K); assert N[0][1]==(0,3,None) and N[1][1]==(0,4,None)
            t,m=shift(n); x=plain(n)[-1]; ops=[e[1] for e in E]; P=chunks(ops); print(n,'cases',len(N),'entries',len(E),'operations',sum(map(len,ops)),flush=True)
            o+=['/-- The %d cases for %d notes. -/\nnoncomputable def ring%d : Lean.RArray ℕ :='%(len(ops),n,n),wrap(array([1000*enc(e[0]) for e in E])),'']
            for i,c in enumerate(P): o+=['noncomputable def ring%dOps%d : List (List ℕ) :='%(n,i),wrap('['+', '.join(map(str,c))+']'),'']
            a=0; at=[]
            for i,c in enumerate(P): o+=['theorem ring%d_ok%d : ringPasses %d ring%d ring%dOps%d %d = true := by decide +kernel'%(n,i,n,n,n,i,a),'theorem ring%d_len%d : ring%dOps%d.length = %d := by decide +kernel'%(n,i,n,i,len(c))]; at.append(a); a+=len(c)
            o+=['','/-- Backbites link all rows of the steps 3 and 4 on %d notes. -/'%n,'theorem linked%d : BackbiteLinked (Tree.steps %d 3 4) := by'%(n,n),'  refine backbiteLinked_ring (B := ring%d) (N := %d) (i₃ := %d) (i₄ := %d) (t := %d) (x := %d)'%(n,a,num[0],num[1],t,x),'    (ms := %d) (by norm_num) (by norm_num) (fun i hi => ?_)'%code(m),'    (by decide +kernel)']
            o+=allok('ring%d'%n,'ring%d_ok'%n,'ring%d_len'%n,at+[a])+['']
        open(out+'/BackbiteThirdsRing%s.lean'%(('%dTo%d'%(lo,hi)) if lo<hi else lo),'w',encoding='utf-8',newline='\n').write('\n'.join(o+['end Backbite.Thirds','']))
def books(d,out):
    """the two general books, the lists that go with them, and 25 to 43 notes"""
    G,H,us,uw,table,sroots,P=general(d); assert [G.E[i]['row'] for i in sroots]==[(0,3,None),(0,4,None)]
    for g in (G,H): print(g.mode,'entries',len(g.E),'operations',sum(len(e['ops']) for e in g.E),'from',max(e['L'] for e in g.E),'notes on')
    print('entries of the start that are used',sroots)
    Z={n:(again(n,'restart',P,G,us),again(n,'resweep',P,H,uw)) for n in range(25,44)}; setring(0); R=roots()
    for n,z in Z.items(): print(n,'notes: entries, operations',*[(len(a.E),sum(len(e[3]) for e in a.E)) for a,_ in z])
    extra=['/-- Nothing left free: the row, and the backbites to the next one. -/\ndef lastOps : List ℕ :=',wrap(str(last())),'','/-- The questions that lead to one of these, for a first note from `-2` to `4`. -/\ndef sweepSplit : List (List ℕ) :=',wrap('['+', '.join(map(str,split(R)))+']'),'',
 '/-- The 216 ways to begin the sweep. -/\ndef sweepRoots : List ℕ :=',wrap('['+', '.join(str(enc(r)) for r in R)+']'),'',
 '/-- For `m + 1` notes free, `m` from 0 on: the entry for each way to begin. -/\ndef sweepLast : List (List ℕ) :=',wrap('['+', '.join(str(table[r]) for r in range(1,23))+']'),'']
    def write(name,x): open(out+'/BackbiteThirds%s.lean'%name,'w',encoding='utf-8',newline='\n').write(x)
    for g,u,name,more in ((G,us,'start',()),(H,uw,'sweep',extra)):
        x,sizes=book(g.E,u,name,name,more); write(name.capitalize(),x); write(name.capitalize()+'Ok',checks(name,sizes))
    for a,b in ((25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,33),(34,37),(38,43)): write('Few%s'%('%dTo%d'%(a,b) if a<b else a),numbers(a,b,Z,len(G.E),len(H.E)))
if __name__=='__main__': (rings if sys.argv[1]=='rings' else books)(*sys.argv[2:4],*([sys.argv[4:]] if sys.argv[1]=='rings' else []))
