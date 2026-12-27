"""Certificates for MusicConjectures/Paths/BackbiteTree.lean, from the trees of scripts/backbite_induction.cpp.

certificate(file, n, p, q, first, marks, known, signed) gives the list of operations and the notes used.

An operation is a number; its last digit is its kind: 0, backbites that close the case (the other digits, two by two from
the right: note + 1, or 99 to read the row backwards); 1, in which gap is the note; 2, what follows it; 3, what comes
before it. The trees also drop cases by an argument (a missing note with too few neighbours left); here that argument is
replaced by further questions. The machine of BackbiteTree.lean is run here before anything is printed. Nothing in this
file is trusted: the kernel checks the result.
"""
import sys
sys.setrecursionlimit(100000)

class Tree:
    def __init__(s,n,p,q,first,marks,known,signed=False,tb=0,last=None):
        """n notes; signed: notes above n/2 are read below zero, and the result holds on the integers;
        tb: turn-backs close a case, 1 the row itself, 2 after backbites; last: the last note, if given;
        no marks: no induction"""
        s.tb,s.last=tb,last
        s.n,s.p,s.q,s.k,s.marks,s.known,s.signed=n,p,q,first,marks,known,signed; s.W=set()
    def m(s,v): return v if s.signed else v%s.n
    def nb(s,a): return [s.m(a+d) for d in (s.p,-s.p,s.q,-s.q)]
    def rail(s,a,b): return b in s.nb(a)[:2]
    def parse(s,t):
        end=t.rstrip().endswith('END'); r=[]
        f=lambda v: v-s.n if s.signed and 2*v>s.n else v
        for g in t.replace('END','').split(']'):
            if g.strip(): r+=[f(int(x)) for x in g.strip().strip('[').split()]+[None]
        return tuple(r[:-1] if end else r)
    def kids(s,r,q):
        t,v=q
        if t=='loc': s.W.add(v); return [r[:i]+(None,v,None)+r[i+1:] for i,a in enumerate(r) if a is None]
        i=r.index(v); s.W|=set(s.nb(v)); meet=lambda a,b: b is None or b in s.nb(a)
        if t=='suc':
            assert r[i+1] is None; k=[r[:i+1]+r[i+2:]] if i+2>=len(r) or meet(v,r[i+2]) else []
            return k+[r[:i+1]+(w,)+r[i+1:] for w in s.nb(v) if w not in r]
        assert r[i-1] is None; k=[r[:i-1]+r[i:]] if meet(v,r[i-2]) else []
        return k+[r[:i]+(w,)+r[i:] for w in s.nb(v) if w not in r]
    def questions(s,r):
        for i,v in enumerate(r):
            if v is None: continue
            if i+1<len(r) and r[i+1] is None: yield ('suc',v)
            if i and r[i-1] is None: yield ('pre',v)
    def tight(s,r):
        """missing notes with at most one neighbour left: every row that contains r ends there, or there is none"""
        z=set(r)-{None}; free=lambda u: u not in z or any(0<=j<len(r) and r[j] is None for j in (r.index(u)-1,r.index(u)+1))
        return [w for w in sorted({w for v in z for w in s.nb(v)}-z) if sum(free(u) for u in set(s.nb(w)))<=1]
    def refute(s,r,depth):
        best=None; W=set(s.W)
        for q in list(s.questions(r))+[('loc',w) for w in s.tight(r)]:
            k=s.kids(r,q)
            if best is None or len(k)<len(best[1]): best=(q,k)
            if not k: break
        s.W=W; assert best and depth,r
        out=[best[0]]
        for x in s.kids(r,best[0]): out+=s.refute(x,depth-1)
        return out
    def less(s,r0,Q,w1,w2):
        u1,u2=map(s.m,s.marks); bf=lambda u,w: u in r0 and w in r0 and r0.index(u)<r0.index(w)
        return all(w1 in q for q in Q) and (bf(u1,w1) or (u1==w1 and w1 in r0 and all(w2 in q for q in Q) and bf(u2,w2)))
    def turned(s,r):
        """a turn-back at the ends of the row (steps 2 and 3)"""
        x,t=r[0],r[-1]; con=lambda a,b: any({c,d}=={a,b} and None not in (c,d) for c,d in zip(r,r[1:]))
        if x is None or t is None: return False
        for e in (1,-1):
            f=lambda k: s.m(x+e*k)
            if con(x,f(2)) and con(f(-2),f(-4)):
                if t==f(-3) and con(f(-1),f(-3)) and con(f(-2),f(-5)) and con(f(-5),f(-7)): return True
                if t==f(3) and con(f(3),f(5)) and con(f(-1),f(1)) and con(f(-2),f(1)): return True
        return False
    def win(s,r0,ms):
        r=r0; a=b=0; Q=[]
        for v in ms:
            if v is None: r=r[::-1]; Q.append(()); continue
            i=r.index(v); x=r[0]; u=r[i-1]; assert x is not None and u is not None and v in s.nb(x)
            a+=not s.rail(x,v); b+=not s.rail(u,v); Q.append(r[i:]); r=r[:i][::-1]+r[i:]
        if a<b: return True
        if a>b: return False
        x,y=r[0],r[1]; t=r[-1]
        if x is not None and t is not None and s.rail(x,t): return True
        if s.tb==1 and s.turned(r0) or s.tb==2 and s.turned(r): return True
        if x is None or y is None: return False
        o=s.p+s.q-s.k
        if s.known and y in (s.m(x+o),s.m(x-o)): return True
        return bool(s.marks) and any(y==s.m(x+e*s.k) and s.less(r0,Q,*(s.m(x+e*m) for m in s.marks)) for e in (1,-1))
    def certificate(s,fn):
        T={}
        for l in open(fn):
            a,b=l.rstrip('\n').split('|'); T[s.parse(a)]=b.split()
        f=lambda v: v-s.n if s.signed and 2*v>s.n else v
        def go(r):
            if r in T:
                a=T[r]
                if a[0]=='W':
                    ms=[None if m=='F' else f(int(m)) for m in a[1:]]; assert s.win(r,ms),(r,ms); return [('win',ms)]
                q=({'0':'loc','1':'pre','2':'suc'}[a[1]],f(int(a[2]))); out=[q]
                for x in s.kids(r,q): out+=go(x)
                return out
            if r[-1] is None and r[:-1] in T and len(s.kids(r,('suc',r[-2])))==1: return [('suc',r[-2])]+go(r[:-1])
            return s.refute(r,14)
        return go((0,s.m(s.k),None)+(() if s.last is None else (s.m(s.last),)))
def code(ops,c):
    out=[]
    for t,v in ops:
        if t=='win':
            z=0
            for m in reversed(v): z=100*z+(99 if m is None else m+c+1)
            out.append(10*z)
        else: out.append(10*(v+c)+{'loc':1,'suc':2,'pre':3}[t])
    return out

HEAD='''module

public import Mathlib.Data.Nat.Notation

/-!
# Steps %d and %d: the certificates

Printed by `scripts/backbite_tree_cert.py` from the trees of cases that
`scripts/backbite_induction.cpp` finds. Nothing here is trusted: `%s` has the kernel
check them. How to read an operation: `Backbite.Tree.run`.
-/

@[expose] public noncomputable section

namespace Backbite.%s
'''
# the steps; then for each family: name, first step, marks, the other first step is settled, the first and last n with lists
# of their own, and for steps 2 and 3 what a turn-back closes (tb of Tree) and the last note
SPECS={'BackbiteOneThree':(1,3,[('a',3,(-1,-1),False,9,9),('b',1,(-1,-1),True,9,16)]),
  'BackbiteOneFour':(1,4,[('a',1,(-1,-5),False,8,25),('b',4,(-1,-1),True,8,17)]),
  'BackbiteTwoThree':(2,3,[('a',3,(-1,-2),False,12,12),('b',2,(-1,-2),True,12,18,2),('c',2,(),True,12,13,1,3),('d',2,(),True,12,13,1,-3)])}
# the steps 1 and q on n notes, for a few n; no induction
FEW=[(12,5),(14,6),(15,5),(16,7),(18,6),(18,8)]
def lean(doc,name,z):
    print('/-- %s. -/\ndef %s : List ℕ := ['%(doc,name)); line='  '
    for i,x in enumerate(z):
        s=str(x)+(', ' if i+1<len(z) else ']')
        if len(line+s.rstrip())>100: print(line.rstrip()); line='  '
        line+=s
    print(line+'\n')
def few(d):
    print(HEAD.replace('# Steps %d and %d: the certificates','# Steps 1 and q on a few numbers of notes: the certificates')%('BackbiteFew','Few'))
    for n,q in FEW:
        for l,k in (('a',1),('b',q)):
            t=Tree(n,1,q,k,(),l=='b'); lean('Steps 1 and %d on %d notes, first step %d'%(q,n,k),'%s%d_%d'%(l,n,q),code(t.certificate('%s/1%d%s%d.txt'%(d,q,l,n)),0))
    print('end Backbite.Few')
def main():
    '''python scripts/backbite_tree_cert.py DIR MODULE > MusicConjectures/Paths/MODULEData.lean

    MODULE is BackbiteFew or one of SPECS; DIR/14a20.txt is the tree of the family a for the steps 1 and 4 on 20 notes, and 60 stands for
    the integers.'''
    d,mod=sys.argv[1:]
    if mod=='BackbiteFew': return few(d)
    p,q,fam=SPECS[mod]
    print(HEAD%(p,q,mod,mod.replace('Backbite','')))
    for l,k,mk,kn,n0,n1,*o in fam:
        for n in [60]+list(range(n0,n1+1)):
            t=Tree(n,p,q,k,mk,kn,n==60,*o)
            z=code(t.certificate('%s/%d%d%s%d.txt'%(d,p,q,l,n)),40 if n==60 else 0)
            lean('First step %s%s, %s'%(k,', last note %d'%o[1] if o[1:] else '','on the integers' if n==60 else 'on %d notes'%n),l+('' if n==60 else str(n)),z)
            print(p,q,l,n,len(z),min(t.W),max(t.W),file=sys.stderr)
    print('end Backbite.%s'%mod.replace('Backbite',''))
if __name__=='__main__': main()
