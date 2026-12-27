"""Certificates of MusicConjectures/Paths/BackbiteOneThreeData.lean, from the trees of scripts/backbite_slide.cpp.

python scripts/backbite_slide_cert.py DIR > MusicConjectures/Paths/BackbiteOneThreeData.lean
    DIR/tree.txt: the tree on integers;  DIR/tree9.txt ... DIR/tree16.txt: the trees on 9 to 16 notes (MOD=9 ...).

A certificate is a list of operations read by a machine that keeps a stack of partial rows: `win` closes the top one by
backbites (`none` reads the row backwards), `loc v` asks where v is, `suc v` and `pre v` what follows or precedes it; the
children with a repeated note or a pair of neighbours that is not a step are dropped. The trees also drop children by an
argument (a missing note with too few neighbours left); here that argument is replaced by further questions. The same
machine is run here before printing. Nothing in it is trusted: the kernel checks the result.
"""
import sys
sys.setrecursionlimit(100000)
MD=0
def M(v): return v%MD if MD else v
D=(1,-1,3,-3)
def nb(a): return [M(a+d) for d in D]
def rail(a,b): return b in (M(a+1),M(a-1))
def parse(t):
    end=t.rstrip().endswith('END'); r=[]
    for f in t.replace('END','').split(']'):
        if f.strip(): r+=[int(x) for x in f.strip().strip('[').split()]+[None]
    return tuple(r[:-1] if end else r)
def bad(r):
    s=[v for v in r if v is not None]
    return len(set(s))<len(s) or any(a is not None and b is not None and b not in nb(a) for a,b in zip(r,r[1:]))
def kids(r,q):
    t,v=q
    if t=='loc': k=[r[:i]+(None,v,None)+r[i+1:] for i,a in enumerate(r) if a is None]
    else:
        i=r.index(v)
        if t=='suc': assert r[i+1] is None; k=[r[:i+1]+r[i+2:]]+[r[:i+1]+(w,)+r[i+1:] for w in nb(v)]
        else: assert r[i-1] is None; k=[r[:i-1]+r[i:]]+[r[:i]+(w,)+r[i:] for w in nb(v)]
    return [x for x in k if not bad(x)]
def questions(r):
    for i,v in enumerate(r):
        if v is None: continue
        if i+1<len(r) and r[i+1] is None: yield ('suc',v)
        if i and r[i-1] is None: yield ('pre',v)
def tight(r):
    """missing notes with at most one neighbour left: every row that contains r ends there, or there is none"""
    s=set(r)-{None}; free=lambda u: u not in s or any(0<=j<len(r) and r[j] is None for j in (r.index(u)-1,r.index(u)+1))
    return [w for w in sorted({w for v in s for w in nb(v)}-s) if sum(free(u) for u in set(nb(w)))<=1]
def refute(r,depth):
    if bad(r): return []
    best=None
    for q in list(questions(r))+[('loc',w) for w in tight(r)]:
        k=kids(r,q)
        if best is None or len(k)<best[0]: best=(len(k),q,k)
        if not k: break
    if best is None or depth==0: raise Exception(r)
    out=[best[1]]
    for x in best[2]: out+=refute(x,depth-1)
    return out
def certificate(T,roots):
    def go(r):
        if r in T:
            a=T[r]
            if a[0]=='W': return [('win',[None if m=='F' else int(m) for m in a[1:]])]
            q=({'0':'loc','1':'pre','2':'suc'}[a[1]],int(a[2])); out=[q]
            for x in kids(r,q): out+=go(x)
            return out
        if r[-1] is None and r[:-1] in T and len(kids(r,('suc',r[-2])))==1: return [('suc',r[-2])]+go(r[:-1])
        return refute(r,12)
    return [o for r in roots for o in go(r)]
def slide(r):
    x=r[0]
    if len(r)<2 or r[1] is None: return False
    for e in (1,-1):
        n=lambda k: M(x+k*e)
        if n(1) not in r: continue
        i=r.index(n(1)); P=r[:i]; Q=r[i+1:]
        if n(2) in P and n(4) in P and (n(-2) in P or (n(-1) in Q and r[1]!=n(-3))): return True
    return False
def win(r,ms):
    r=list(r); a=b=0
    for m in ms:
        if m is None: r=r[::-1]; continue
        i=r.index(m); x=r[0]; u=r[i-1]; assert x is not None and u is not None and m in nb(x)
        a+=not rail(x,m); b+=not rail(u,m); r=r[:i][::-1]+r[i:]
    return a<b or (a==b and ((r[0] is not None and r[-1] is not None and rail(r[0],r[-1])) or slide(tuple(r))))
def run(ops,st):
    W=set()
    for o in ops:
        r=st.pop(0)
        if o[0]=='win':
            assert win(r,o[1]),(r,o)
        else: st=kids(r,o)+st; W|={v for k in kids(r,o) for v in k}|({o[1]} if o[0]=='loc' else set())
    assert not st
    return W-{None}
def lean(o):
    if o[0]!='win': return '.%s %s'%(o[0],o[1] if o[1]>=0 else '(%d)'%o[1])
    return '.win [%s]'%', '.join('none' if m is None else 'some (%d)'%m if m<0 else 'some %d'%m for m in o[1])
HEAD='''module

public import MusicConjectures.Paths.BackbiteOneThreeCheck

/-!
# Steps 1 and 3: the certificates

Printed by `scripts/backbite_slide_cert.py` from the trees of cases that
`scripts/backbite_slide.cpp` finds. Nothing here is trusted: `BackbiteOneThree` has the kernel check them.
-/

@[expose] public section

namespace Backbite.OneThree
'''
def main():
    global MD
    print(HEAD)
    for n in [0]+list(range(9,17)):
        MD=n; T={}
        for l in open('%s/tree%s.txt'%(sys.argv[1],n or '')):
            a,b=l.rstrip('\n').split('|'); T[parse(a)]=b.split()
        roots=[(0,1,None),(0,M(3),None)]
        ops=certificate(T,roots); W=run(ops,list(roots))
        print('/-- %s. -/\ndef %s : List Op := ['%(('On %d notes'%n) if n else 'On the integers, for 17 notes or more','cert%d'%n if n else 'cert'))
        line='  '
        for i,o in enumerate(ops):
            s=lean(o)+(', ' if i+1<len(ops) else ']')
            if len(line+s.rstrip())>100: print(line.rstrip()); line='  '
            line+=s
        print(line+'\n'); print(n,len(ops),'notes',min(W),max(W),file=sys.stderr)
    print('end Backbite.OneThree')
main()
