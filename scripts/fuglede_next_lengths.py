# /// script
# requires-python = ">=3.11"
# ///
"""Fuglede on n pulses, any number of primes: the sizes of a spectral rhythm that the theorems settle, and the patterns left.

A plan check, not a proof: each step is a Lean theorem, but its hypotheses are tested here, not in Lean. For each size
k the first step that applies is named. The steps give one complement for all the sets with a common spectrum (`CC`):

* `two primes`, `p^a squarefree`, `prime_pow_mul_of_lt`: whole lengths (`SpectralSharedComplement`,
  `SpectralPrimePowMulSquarefree`);
* `none`: no spectral rhythm has this size (`card_le_of_not_pow_dvd`, `SpectralCoprimeFactor`);
* `cofactor`, `unused`: n = p^e r and r divides k; or p odd does not divide k (`SpectralSharedComplement`);
* `digits`: k = p^v c, r < p c (`SpectralDigitTiling`); `one digit`: k = p c (`SpectralOneDigit`);
* `three`, `saturated`, `odd`: `SpectralThreePrimeSize`, `SpectralSaturatedPower`, `SpectralTwoPowOddPrimeSq`;
* `interleaving`: `hasCommonComplement_of_isTiling` (`SpectralSharedComplement`).

Others only say that the rhythm tiles: `odd size` (`SpectralOddSize`, `SpectralOddSizePow`), and `case trees`
(60 onsets on 720 pulses, `MusicConjectures/Metre/SevenTwenty/`), and `pair steps` (84 on 1008, 90 on 1080, 105 on 1260,
`SpectralOneSizeLeft`).

    python scripts/fuglede_next_lengths.py --upto 1500        lengths with an open size
    python scripts/fuglede_next_lengths.py 1008 1200          every size of a length
    python scripts/fuglede_next_lengths.py --patterns 1008 84

`--patterns` counts the sizes of the classes modulo 3 and 9 that the equation of `notes/problems/fuglede-720.md`
leaves, for n = 9 b and k = 3 c, 3 dividing neither b nor c. That equation is proved in Lean for 720 pulses only.
"""
import sys
from functools import lru_cache
from math import prod


@lru_cache(None)
def fac(n):
    f,d={},2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def vp(p,k):
    v=0
    while k%p==0: k//=p; v+=1
    return v
sqf=lambda m: all(e==1 for e in fac(m).values())
oddrad=lambda m: prod(p for p in fac(m) if p>2)
def unitary(n):
    ds=[1]
    for p,e in fac(n).items(): ds+= [d*p**e for d in ds]
    return ds

@lru_cache(None)
def HC(n):
    """name of a theorem: Z/n has common complements, or None"""
    f=fac(n)
    if len(f)<=2: return 'two primes'
    if sum(e>1 for e in f.values())<=1: return 'p^a squarefree'
    for p,e in f.items():
        b=n//p**e
        if p>2 and b<p*oddrad(b) and all(HC(d) for d in unitary(b)): return f'prime_pow_mul_of_lt {p}'
    if all(CC(n,k) for k in range(1,n)): return 'sizes'
    return None

@lru_cache(None)
def CC0(n,k):
    """common complement for spectra of size k, without interleaving"""
    f=fac(n)
    if len(f)<=2: return 'two primes'
    if k==n: return 'full'
    if sum(e>1 for e in f.values())<=1: return 'p^a squarefree'
    for p,e in f.items():
        r=n//p**e
        if k>r*p**min(e,vp(p,k)): return f'none (bound {p})'
    for p,e in f.items():
        if k%(n//p**e)==0: return f'cofactor {p}'
    for p,e in f.items():
        if p>2 and k%p and HC(n//p**e): return f'unused {p}'
    for p,e in f.items():
        r=n//p**e; c=k//p**vp(p,k)
        if p>2 and r<p*c and HC(r): return f'digits {p}'
    P=sorted(f)
    if len(P)==3:
        if k==prod(P): return 'three'
        for u in P:
            q,r=[x for x in P if x!=u]
            if f[q]==2 and k==q*r**f[r]: return f'saturated {q},{r}'
        if P[0]==2:
            for p,q in((P[1],P[2]),(P[2],P[1])):
                if f[p]==1 and f[q]>=2 and k==p*q**(f[q]-1): return f'odd {q}'
    for p,e in f.items():
        if p>2 and vp(p,k)==1:
            c=k//p
            if all(c<p*s for s in fac(c)) and (e>1) and CC(p*(n//p**e),k): return f'one digit {p}'
    return None

@lru_cache(None)
def T0(n,k):
    if (n,k)==(720,60): return 'case trees'
    if (n,k) in ((1008,84),(1080,90),(1260,105)): return 'pair steps'
    x=CC0(n,k)
    if x: return x
    f=fac(n)
    for q,b in f.items():
        for s,a in f.items():
            if s!=q:
                r=n//(q**b*s**a)
                if r<q and k==r*q**(b-1): return f'odd size {q}'
    if len(f)==3 and 2 in f:
        for p in f:
            for q in f:
                if 2<p<q and f[q]==1 and k==p**(f[p]-1)*q: return f'odd size {p}'
    return None

@lru_cache(None)
def CC(n,k):
    x=CC0(n,k)
    if x: return x
    f=fac(n)
    if sum(e>1 for e in f.values())<=2 and T0(n,k) and all(T0(p*n,p*k) for p,e in f.items() if e>1 and k%p==0): return 'interleaving'
    return None
def T(n,k): return CC(n,k) or T0(n,k)


def cwr3(s,mx):
    for x in range(0,min(s,mx)+1):
        for y in range(x,min(s-x,mx)+1):
            z=s-x-y
            if y<=z<=mx: yield (x,y,z)
def patterns(n,k):
    c=k//3; b=n//9; f=fac(b)
    mx=min(b//p**e*p**vp(p,k) for p,e in f.items()); mx=min(mx,b)
    tops=[t for t in cwr3(k,3*mx) if t[0]>0]
    memo={}
    def side(tops,o):
        out=[]
        for s in tops:
            key=(s,o)
            if key not in memo:
                memo[key]=[(ch,m) for ch in cwr3(s,mx) for m in range(0,3*mx+1)
                  if all(x*y>=c*m and (x*y-c*m)%(3*c)==0 for x in ch for y in o)]
            out.append(memo[key])
        return out
    pats=[];nine=0
    for A in tops:
        for B in tops:
            if A>B or any(a*y%k for a in A for y in B): continue
            ca,cb=side(A,B),side(B,A)
            if all(ca) and all(cb) and any(m for o in ca for _,m in o) and any(m for o in cb for _,m in o):
                pats.append((A,B)); nine+=prod(len(o) for o in ca)*prod(len(o) for o in cb)
    eq=[(A,B) for A,B in pats if A==(c,c,c) or B==(c,c,c)]
    D=prod(e+1 for e in fac(n).values())
    print(f'{n}@{k}: orders {D}, class mod 9 <= {mx}, patterns {len(pats)}, choices with sizes mod 9 {nine}, one side equal thirds {len(eq)}: {eq}',flush=True)

def main():
    a = sys.argv[1:]
    if a[:1] == ["--upto"]:
        for n in range(2, int(a[1]) + 1):
            o = [k for k in range(1, n + 1) if not T(n, k)]
            if o:
                print(n, fac(n), "open:", o, flush=True)
    elif a[:1] == ["--patterns"]:
        patterns(int(a[1]), int(a[2]))
    else:
        for n in map(int, a):
            steps = {}
            for k in range(1, n + 1):
                steps.setdefault((T(n, k) or "OPEN").split(" (")[0], []).append(k)
            print(n, fac(n))
            for step, ks in steps.items():
                print("  ", step, len(ks), ks[:30], "..." if len(ks) > 30 else "")


if __name__ == "__main__":
    main()
