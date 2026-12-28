"""Certificates for MusicConjectures/Paths/BackbiteThirdsRules.lean, from trees of cases found by search.

A tree has one case per line: number, parent, the partial row (its strands in brackets, END when the last note is known), then
W rank to moves (closed: backbites lead to the case `to`, or to what is wanted when it is negative) or Q kind note rank
(a question; the children are the answers). A case that others refer to, or a root, becomes an entry of the book; the
questions below it, down to the next entries, are its list of operations (Backbite.Share.run). The search also drops
cases by an argument (a missing note with too few neighbours left); here further questions replace it. Everything is
run here before it is printed, and nothing here is trusted: the kernel checks the result.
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
        if bad(r): return [('bad',)],set()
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
def load(lines):
    N=[]
    for l in lines:
        a,b=l.rstrip('\n').split('|'); h=a.split('[',1); i,par=map(int,h[0].split()); assert i==len(N); N.append((par,parse('['+h[1]),b.split()))
    K=[{} for _ in N]
    for i,(par,r,_) in enumerate(N):
        if par>=0: K[par][r]=i
    return N,K
class Book:
    """entries: the partial row, m and t (BackbiteThirdsRules), and its operations"""
    def __init__(s): s.E=[]; s.W=set()
    def add(s,row,m,t,ops): s.E.append((row,m,t,ops)); return len(s.E)-1
def grown(r,m,t):
    b=0
    while con(r,b-2,b+1): b+=1
    assert all(con(r,v,v+3) for v in range(-11,b-2)),r
    if t and b>=m: return m if r[0] is None or not m-2<=r[0]<=m+4 else b
    assert b>=1 and b-2<=r[0]<=b+4,(r,b); return b
def tree(book,N,K,mode,m=None,main=None,also=()):
    """put the cases of a tree in the book; mode 'sweep' (m: what may be taken away; with m, the rails above are known)
    or 'start'. main: the numbers in the book of the cases of the sweep; also: more cases to make entries. Returns the numbers of its own cases."""
    fam=m is not None; ref={int(w[2]) for _,_,w in N if w[0]=='W' and w[2][0]!='M' and int(w[2])>=0}|{i for i,x in enumerate(N) if x[0]==-1}|set(also)
    num={}; bad=(lambda r: lacks(r,lambda v: v>m)) if fam else (lambda r: False)
    def go(i,top,st):
        """operations of the case i; st: the entries it needs, and what it takes away"""
        par,r,w=N[i]
        if i in ref and not top: st[0].add(i); return [('ref',i,(),r,r)]
        if w[0]=='W':
            ms=[int(x) for x in w[3:]]; cuts=st[1]
            def cut(u,v):
                if rail(u,v): cuts.append(min(u,v)); assert not fam or min(u,v)<=m
                return True
            q,a,b=play(r,ms,cut); to=w[2]
            if to[0]=='M': return [('main',int(to[1:]),ms,r,q)]
            to=int(to)
            if to>=0: st[0].add(to); return [('ref',to,ms,r,q,a,b)]
            return [('win',to,ms,r,q,a,b)]
        q=({'0':1,'1':3,'2':2}[w[1]],int(w[2])); out=[('ask',)+q]
        for x in kids(r,q,book.W): out+=child(i,x,st)
        return out
    def child(i,x,st):
        if x in K[i]: return go(K[i][x],False,st)
        if x[-1] is None and x[:-1] in K[i]:
            q=(2,x[-2]); out=[('ask',)+q]
            for y in kids(x,q,book.W): out+=go(K[i][y],False,st) if y==x[:-1] else refute(y,bad,book.W)
            return out
        return refute(x,bad,book.W)
    # entries in order: first what they need
    memo={}; active=set()
    def visit(i):
        stack=[i]
        while stack:
            j=stack[-1]
            if j in num: stack.pop(); continue
            active.add(j)
            if j not in memo: st=(set(),[]); memo[j]=(go(j,True,st),st)
            ops,st=memo[j]; need=[k for k in st[0] if k not in num]
            if need: assert not active&set(need),'circle'; stack+=need; continue
            r=N[j][1]; lam=max([-C]+st[1]+[book.E[num[k]][1] for k in st[0]]); lam=m if fam else lam; out=[]
            for o in ops:
                if o[0]=='ask': out.append(10*(o[2]+C)+o[1]); continue
                if o[0]=='bad': out.append(4); continue
                ms=o[2]; q=o[4]
                if o[0]=='win' and mode=='sweep': k=grown(q,m,fam)
                elif o[0]=='win': k=99 if o[5]>o[6]-1 and False or o[1]==-1 else block(q); assert k!=99 or o[5]<o[6]
                elif mode=='sweep':
                    k=main[o[1]] if o[0]=='main' else num[o[1]]; e=book.E[k]; assert emb(q,e[0]) and e[1]<=lam and (not e[2] or (fam and e[1]==m)),(q,e); k+=100
                else:
                    e=book.E[num[o[1]]]; x=q[0]; assert len(o)<6 or o[5]<=o[6]; g=[s for s in (0,1) if emb(q,e[0],lambda a: seen(s,x,a))]; k=100+2*num[o[1]]+g[0]
                z=0
                for v in reversed(ms): z=100*z+(99 if v==999 else v+C+1)
                assert k<10000; out.append(10*(k+10000*z))
            num[j]=book.add(r,lam,int(fam),out); active.discard(j); stack.pop()
    for i in sorted(ref): visit(i)
    return num
def plain(n):
    """the plain row: by rails from 0, one ring or three, each from the note above the last start"""
    k=n if n%3 else n//3; return tuple((3*i+i//k)%n for i in range(n))
def block(q):
    x=q[0]
    if RING: return [s for s in (0,1) if emb(q,plain(RING),lambda a: seen(s,x,a))][0]
    for s in (0,1):
        for e in range(-2,5):
            g=lambda v: (x+e-v if s else x-e+v)
            if all(con(q,g(v),g(v+3)) for v in range(-11,-2)): return 10*s+e+2
    raise ValueError(q)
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
def last(top=13):
    """nothing left free, and the two joints known: questions, then backbites that bring the row to one of the same kind,
    seen from the next note"""
    W=set(); rows={}; jt={-2:[2],2:[-2],-1:[3],3:[-1]}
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
    want=[(v,v+3) for v in range(-9,9) if not -2<=v<=0]+[(-2,2),(-1,3)]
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
            rows[r]=m=moves(r); z=0
            for v in reversed(m): z=100*z+(99 if v==999 else v+C+1)
            return [100000*z]
        out=[10*(q[1]+C)+q[0]]
        for x in kids(r,q,W): out+=go(x)
        return out
    z=go((None,)); print('last row: operations',len(z),'notes',min(W),max(W),'rows',len(rows),'most backbites',max(map(len,rows.values()))); return z
def enc(r):
    z=0
    for a in reversed(r): z=100*z+(1 if a is None else a+C+2)
    return z
def families(book,main,N0,lines):
    """the last notes: for m free ones, the rails above m are known and stay. For each m from 0 to 22 and each root, the
    entry that settles it"""
    F={}; 
    for l in lines:
        if l[0]=='#': c=F.setdefault(int(l.split()[1]),[])
        else: c.append(l)
    R=roots(); T=[]; at={}
    for i,(par,r,_) in enumerate(N0):
        if par<0: at[r]=main[i]
    assert set(at)==set(R),(len(at),len(set(R)))
    for m in range(1,23):
        if m==22: T.append([at[r] for r in R]); assert all(book.E[at[r]][1]<=22 for r in R); continue
        N,K=load(F[m]); D={i:main[int(w[2][1:])] for i,(a,_,w) in enumerate(N) if a<0 and w[0]=='W' and w[2][0]=='M' and len(w)==3}
        for i in D: N[i]=(-2,)+N[i][1:]
        num={**D,**tree(book,N,K,'sweep',m,main)}; own={N[i][1]:k for i,k in num.items() if N[i][0]<0}; row=[]
        for r in R:
            if book.E[at[r]][1]<=m: row.append(at[r])
            elif r in own: row.append(own[r])
            else: row.append(book.add(r,m,1,[4 if o[0]=='bad' else 10*(o[2]+C)+o[1] for o in refute(r,lambda x: lacks(x,lambda v: v>m),book.W)]))
        T.append(row)
    return R,T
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
def printed(what,name,book,part,extra=()):
    o=[HEAD%(what,name.capitalize()),'/-- The %d entries of the %s. -/\ndef %sBook : Lean.RArray ℕ :='%(len(book.E),what,name),wrap(array([1000*enc(r)+10*(m+C)+t for r,m,t,_ in book.E])),'']
    P=[]; cur=[]; w=0
    for e in book.E:
        cur.append(e[3]); w+=len(e[3])
        if w>=part: P.append(cur); cur=[]; w=0
    if cur: P.append(cur)
    a=0
    for i,c in enumerate(P):
        o+=['/-- The operations of the entries from %d on. -/\ndef %sOps%d : List (List ℕ) :='%(a,name,i),wrap('['+', '.join(map(str,c))+']'),'']; a+=len(c)
    return '\n'.join(o+list(extra)+['end Backbite.Thirds','']),list(map(len,P))
OKS="""module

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
  passAll (passes (par %s) (%s) %sBook) L a = true
"""
def checks(name,par,rules,sizes):
    Name=name.capitalize(); at=[sum(sizes[:i]) for i in range(len(sizes)+1)]; k=len(sizes)-1
    o=[OKS%(Name,name,len(sizes),name,Name,par,rules,name)]
    for i,s in enumerate(sizes):
        o+=['theorem %s_ok%d : %sPasses %sOps%d %d := by decide +kernel'%(name,i,Name,name,i,at[i]),'theorem %s_len%d : %sOps%d.length = %d := by decide +kernel'%(name,i,name,i,s)]
    o+=['','/-- Every entry of the %s passes. -/'%name,'theorem %sBook_ok : ∀ i < %d, ∃ ops,'%(name,at[-1]),'    passes (par %s) (%s) %sBook i ops = true := by'%(par,rules,name),'  intro i hi']
    h=lambda i: 'h%d'%i if i else '(Nat.zero_le _)'
    for i in range(k): o+=['  rcases Nat.lt_or_ge i %d with h%d | h%d'%(at[i+1],i+1,i+1),'  · exact passAll_spec %s_ok%d %s (by rw [%s_len%d]; omega)'%(name,i,h(i),name,i)]
    o+=['  exact passAll_spec %s_ok%d %s (by rw [%s_len%d]; omega)'%(name,k,h(k),name,k),'','end Backbite.Thirds','']
    return '\n'.join(o)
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
def code(ms):
    z=0
    for v in reversed(ms): z=100*z+(99 if v==999 else v+C+1)
    return z
def rings(d,out,sizes):
    """python scripts/backbite_thirds_cert.py rings DIR OUT 9-16 17-20 ...: one file for each range"""
    global C,RING
    C=0
    for z in sizes:
        lo,hi=map(int,z.split('-')); o=[RINGS%(('%d to %d'%(lo,hi)) if lo<hi else lo)]
        for n in range(lo,hi+1):
            RING=n; B=Book(); N,K=load(open(d+'/ring%d'%n)); num=tree(B,N,K,'start'); assert N[0][1]==(0,3,None) and N[1][1]==(0,4,None)
            ops=[e[3] for e in B.E]; t,m=shift(n); x=plain(n)[-1]; print(n,'cases',len(N),'entries',len(B.E),'operations',sum(map(len,ops)),'most',max(map(len,ops)),'shift',t,m,flush=True)
            P=[]; c=[]; w=0
            for e in ops:
                c.append(e); w+=len(e)
                if w>=2000: P.append(c); c=[]; w=0
            if c: P.append(c)
            o+=['/-- The %d cases for %d notes. -/\nnoncomputable def ring%d : Lean.RArray ℕ :='%(len(ops),n,n),wrap(array([1000*enc(e[0]) for e in B.E])),'']
            for i,c in enumerate(P): o+=['noncomputable def ring%dOps%d : List (List ℕ) :='%(n,i),wrap('['+', '.join(map(str,c))+']'),'']
            a=0; at=[]
            for i,c in enumerate(P): o+=['theorem ring%d_ok%d : ringPasses %d ring%d ring%dOps%d %d = true := by decide +kernel'%(n,i,n,n,n,i,a),'theorem ring%d_len%d : ring%dOps%d.length = %d := by decide +kernel'%(n,i,n,i,len(c))]; at.append(a); a+=len(c)
            o+=['','/-- Backbites link all rows of the steps 3 and 4 on %d notes. -/'%n,'theorem linked%d : BackbiteLinked (Tree.steps %d 3 4) := by'%(n,n),'  refine backbiteLinked_ring (B := ring%d) (N := %d) (i₃ := %d) (i₄ := %d) (t := %d) (x := %d)'%(n,a,num[0],num[1],t,x),'    (ms := %d) (by norm_num) (by norm_num) (fun i hi => ?_)'%code(m),'    (by decide +kernel)']
            k=len(P)-1; h=lambda i: 'h%d'%i if i else '(Nat.zero_le _)'
            for i in range(k): o+=['  rcases Nat.lt_or_ge i %d with h%d | h%d'%(at[i+1],i+1,i+1),'  · exact passAll_spec ring%d_ok%d %s (by rw [ring%d_len%d]; omega)'%(n,i,h(i),n,i)]
            o+=['  exact passAll_spec ring%d_ok%d %s (by rw [ring%d_len%d]; omega)'%(n,k,h(k),n,k),'']
        open(out+'/BackbiteThirdsRing%s.lean'%(('%dTo%d'%(lo,hi)) if lo<hi else lo),'w',encoding='utf-8',newline='\n').write('\n'.join(o+['end Backbite.Thirds','']))
def main():
    """python scripts/backbite_thirds_cert.py DIR OUT: DIR holds the trees `start`, `sweep` and `last`"""
    d,out=sys.argv[1:]
    st=Book(); N,K=load(open(d+'/start')); ns=tree(st,N,K,'start')
    say=lambda what,N,b: print(what,'cases',N,'entries',len(b.E),'operations',sum(len(e[3]) for e in b.E),'notes',min([a for e in b.E for a in e[0] if a is not None]+list(b.W)),max([a for e in b.E for a in e[0] if a is not None]+list(b.W)))
    say('start',len(N),st); print('roots',ns[0],ns[1]); assert N[0][1]==(0,3,None) and N[1][1]==(0,4,None)
    sw=Book(); N,K=load(open(d+'/sweep')); L=list(open(d+'/last'))
    main=tree(sw,N,K,'sweep',also={int(l.split('|')[1].split()[2][1:]) for l in L if '|W' in l and l.split('|')[1].split()[2][0]=='M'}); say('sweep',len(N),sw); R,T=families(sw,main,N,L); say('sweep and last notes',len(N)+len(L)-22,sw)
    Z=split(R); print('split',list(map(len,Z)))
    ex=['/-- Nothing left free: the row, and the backbites to the next one. -/\ndef lastOps : List ℕ :=',wrap(str(last())),'','/-- The questions that lead to one of these, for a first note from `-2` to `4`. -/\ndef sweepSplit : List (List ℕ) :=',wrap('['+', '.join(map(str,Z))+']'),'',
      '/-- The 216 ways to begin the sweep. -/\ndef sweepRoots : List ℕ :=',wrap('['+', '.join(str(enc(r)) for r in R)+']'),'',
      '/-- For `m + 1` notes free, `m` from 0 on: the entry for each way to begin. -/\ndef sweepLast : List (List ℕ) :=',wrap('['+', '.join(map(str,T))+']'),'']
    def write(name,x): open(out+'/BackbiteThirds%s.lean'%name,'w',encoding='utf-8',newline='\n').write(x)
    x,sizes=printed('start','start',st,2000); write('Start',x); write('StartOk',checks('start','9 51','start startBook',sizes))
    x,sizes=printed('sweep','sweep',sw,2000,ex); write('Sweep',x); write('SweepOk',checks('sweep','19 60','sweep (par 19 60) sweepBook',sizes))
if __name__=='__main__': rings(sys.argv[2],sys.argv[3],sys.argv[4:]) if sys.argv[1]=='rings' else main()
