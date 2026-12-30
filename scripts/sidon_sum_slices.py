"""Sets X = {x + 2 y + 4 g(x, y)} of about sqrt(n) elements of the Galois ring GR(8, k) = (Z/8)^k, k even
(x, y, g Teichmuller elements, (x, y) in a set D of q^(3/2) pairs, q = 2^k): do they have a rule that removes
every coincidence a + b = c + d at the cost of a constant factor, as the trace of x^2 does in (Z/25)^m?

  slices K RUNS [SEED]   for D = points and lines of the plane over the subfield, r orbits of the Teichmuller
                         units, a Hermitian curve, and g = 0 or x y: the number of coincidences of X, and for the
                         slices {Tr(beta * F) = c mod 8 or 4} (F a power of the element or a monomial in x, y;
                         RUNS random beta each) the lowest ratio of their coincidences to those of a random subset
                         of the same size. A rule that works would give 0 on slices of full size.
  parity K               for seven sets D and g = x^i y^j: the largest number of ways to write a sum, and, when it
                         is 2 and no sum of two is a double, whether a rule l : X -> Z/2 has l(a) + l(b) + l(c) + l(d) = 1
                         on every coincidence (then both halves of X are Sidon sets).
"""
import sys
import numpy as np
from collections import Counter
POLYS={2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,7:0b10000011,8:0b100011101,10:0b10000001001}
class Ring:
    def __init__(s,k):
        s.k=k; s.q=2**k; s.f=[(POLYS[k]>>i)&1 for i in range(k)]
        s.HB=sum(4<<(3*i) for i in range(k)); s.LB=(8**k-1)^s.HB; s.w=8**np.arange(k,dtype=np.int64)
        x=np.zeros(k,dtype=np.int64); x[1]=1; t=x
        for _ in range(2*k): t=s.mul(t,t)
        T=[np.zeros(k,dtype=np.int64)]; p=np.zeros(k,dtype=np.int64); p[0]=1
        for _ in range(s.q-1): T.append(p); p=s.mul(p,t)
        s.T=np.array(T); bits=(s.T%2*(2**np.arange(k))).sum(1)
        assert len(set(bits))==s.q
        s.Tidx=np.zeros(s.q,dtype=np.int64); s.Tidx[bits]=np.arange(s.q); s.bits=bits
        # trace of x^j = trace of the matrix of multiplication by x^j
        e=np.eye(k,dtype=np.int64); s.trb=np.zeros(k,dtype=np.int64); pw=e[0]
        for j in range(k):
            M=s.mul(pw[None,:],e); s.trb[j]=np.trace(M)%8; pw=s.mul(pw,x)
    def mul(s,A,B):
        k=s.k; A=np.asarray(A); B=np.asarray(B); shp=np.broadcast(A[...,0],B[...,0]).shape
        r=np.zeros(shp+(2*k-1,),dtype=np.int64)
        for i in range(k):
            for j in range(k): r[...,i+j]+=A[...,i]*B[...,j]
        for d in range(2*k-2,k-1,-1):
            c=r[...,d]%8
            for i in range(k):
                if s.f[i]: r[...,d-k+i]-=c
        return r[...,:k]%8
    def tr(s,A): return (np.asarray(A)@s.trb)%8
    def pack(s,A): return (np.asarray(A)%8)@s.w
    def padd(s,a,b): return ((a&s.LB)+(b&s.LB))^((a^b)&s.HB)
    def fmul(s,i,j):
        i=np.asarray(i);j=np.asarray(j); return np.where((i==0)|(j==0),0,((i-1)+(j-1))%(s.q-1)+1)
    def fpow(s,i,e):
        i=np.asarray(i); return np.where(i==0,0,((i-1)*e)%(s.q-1)+1)
    def fadd(s,i,j): return s.Tidx[s.bits[i]^s.bits[j]]
    def clashes(s,P):
        P=np.asarray(P); n=len(P)
        if n<2: return 0
        tot=0; seen=[]
        i0,i1=np.triu_indices(n,1); ps=s.padd(P[i0],P[i1]); u,c=np.unique(ps,return_counts=True)
        d=np.unique(s.padd(P,P)); return int((c*(c-1)//2).sum()+np.isin(u,d).sum())


def slices():
    k=int(sys.argv[2]); nb=int(sys.argv[3]); R=Ring(k); q=R.q; r=2**(k//2); rng=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 1)
    assert R.clashes(R.pack(R.T))==0
    E=np.array([0]+[1+((q-1)//(r-1))*i for i in range(r-1)]); om=next(i for i in range(1,q) if i not in set(E.tolist()))
    a,b,m=[v.ravel() for v in np.meshgrid(E,E,E,indexing='ij')]
    sets={}
    x=R.fadd(a,R.fmul(b,om)); y=R.fadd(m,R.fmul(R.fadd(b,R.fmul(m,a)),om)); sets['plane']=(x,y)        # points and lines of the plane over the subfield
    t,e,_=[v.ravel() for v in np.meshgrid(np.arange(1,q),E,[0],indexing='ij')]; sets['orbits']=(t,R.fmul(R.fmul(t,t),e))   # t(1+2e'): second digit t^2*e
    xx,ee,_=[v.ravel() for v in np.meshgrid(np.arange(q),E,[0],indexing='ij')]
    N1=R.fpow(xx,r+1); sets['herm']=(xx,R.fadd(R.fmul(N1,om),ee))   # y + y^r = const*x^(r+1): y = N(x)*c + e
    lift=lambda i:R.T[i]
    for name,(x,y) in sets.items():
      for gname in ('0','xy'):
        g=np.zeros_like(x) if gname=='0' else R.fmul(x,y)
        A=(lift(x)+2*lift(y)+4*lift(g))%8; P=R.pack(A); assert len(np.unique(P))==len(P)
        E0=R.clashes(P); n=len(P)
        out=[]
        feats={'a':A,'a2':R.mul(A,A),'a3':R.mul(A,R.mul(A,A)),'x2':lift(R.fmul(x,x)),'x3':lift(R.fpow(x,3)),'xy':lift(R.fmul(x,y)),'y2':lift(R.fmul(y,y)),'y3':lift(R.fpow(y,3)),'x5':lift(R.fpow(x,5))}
        for fn,F in feats.items():
          for mod in (8,4):
            lo=(9.0,0,0)
            for _ in range(nb):
                beta=rng.integers(0,8,size=k); tv=R.tr(R.mul(beta[None,:],F))%mod
                for c in range(mod):
                    S=P[tv==c]
                    if len(S)>=0.5*n/mod:
                        cl=R.clashes(S); ex=E0*(len(S)/n)**4; lo=min(lo,(cl/ex,cl,len(S)))
            out.append('%s/%d: %.2f (%d at %d)'%(fn,mod,lo[0],lo[1],lo[2]))
        print(name,gname,'size',n,'clashes',E0,'random level',n**4//(8*8**k),'| lowest ratio to a random subset of the same size:',' ; '.join(out),flush=True)


def parity():
    k=int(sys.argv[2]); R=Ring(k); q=R.q; r=2**(k//2)
    E=np.array([0]+[1+((q-1)//(r-1))*i for i in range(r-1)]); om=next(i for i in range(1,q) if i not in set(E.tolist()))
    a,b,m=[v.ravel() for v in np.meshgrid(E,E,E,indexing='ij')]
    sets={}
    sets['plane']=(R.fadd(a,R.fmul(b,om)), R.fadd(m,R.fmul(R.fadd(b,R.fmul(m,a)),om)))
    t,e,_=[v.ravel() for v in np.meshgrid(np.arange(1,q),E,[0],indexing='ij')]; sets['orbits']=(t,R.fmul(R.fmul(t,t),e))
    xx,ee,_=[v.ravel() for v in np.meshgrid(np.arange(q),E,[0],indexing='ij')]; sets['herm']=(xx,R.fadd(R.fmul(R.fpow(xx,r+1),om),ee))
    sets['xE']=(xx,ee); sets['xEom']=(xx,R.fmul(ee,om)); sets['x,ex']=(xx,R.fmul(ee,xx)); sets['x,ex3']=(xx,R.fmul(ee,R.fpow(xx,3)))
    def analyse(P):
        n=len(P); i0,i1=np.triu_indices(n,1); ps=R.padd(P[i0],P[i1]); o=np.argsort(ps,kind='stable'); ps=ps[o]; i0=i0[o]; i1=i1[o]
        u,st,c=np.unique(ps,return_index=True,return_counts=True); mx=int(c.max()); dbl=np.isin(u,R.padd(P,P)).sum()
        if mx>2 or dbl: return mx,int(dbl),None,int((c==2).sum())
        basis={}; ok=True
        for s in st[c==2]:
            v=(1<<int(i0[s]))^(1<<int(i1[s]))^(1<<int(i0[s+1]))^(1<<int(i1[s+1]))^(1<<n)
            while v:
                h=v.bit_length()-1
                if h==n and v==(1<<n): ok=False; break
                if h==n: h=(v^(1<<n)).bit_length()-1
                if h in basis: v^=basis[h]
                else: basis[h]=v; break
            if not ok: break
        return mx,0,ok,int((c==2).sum())
    res=[]
    exps=[0,1,2,3,4,5,6,7,8,9,10,12,16]
    for name,(x,y) in sets.items():
        for i in exps:
            for j in exps:
                g=R.fmul(R.fpow(x,i) if i else np.ones_like(x), R.fpow(y,j) if j else np.ones_like(y)) if (i or j) else np.zeros_like(x)
                P=np.unique(R.pack((R.T[x]+2*R.T[y]+4*R.T[g])%8))
                mx,dbl,ok,c2=analyse(P); res.append((mx,dbl,name,i,j,len(P),ok,c2))
    res.sort(key=lambda t:(t[0],t[1]))

    print('k',k,'sets tested',len(res),'| largest number of ways to write a sum:',sorted(Counter(t[0] for t in res).items()))
    for t in res[:8]: print('  ',t)
    print('  parity splits found:',[t for t in res if t[6]])


if __name__ == '__main__':
    {'slices': slices, 'parity': parity}[sys.argv[1]]()
