# /// script
# requires-python = ">=3.11"
# ///
"""Test the conjecture of MusicConjectures/Paths/SymmetricChords.lean on candidate chords.

    node scripts/symmetric_chords.js 7 8 30 > candidates.txt
    python scripts/symmetric_chords.py candidates.txt

For each prime number of notes p, prints how many symmetric chords are the orbit of an affine map,
the other symmetric chords (with their n), and the n that the conjecture allows for them. An
enumeration, not a proof.
"""

import sys
from collections import Counter
from math import gcd


# is the cyclic Haar graph of S on n notes arc-transitive? (a search by colour refinement for an
# automorphism that fixes 0 and carries the first neighbour to each other one)
def arctrans(n,S):
    N=2*n
    A=[set(n+(i+s)%n for s in S) for i in range(n)]+[set((i-s)%n for s in S) for i in range(n)]
    f=n+S[0]
    def ref(c1,c2):
        while True:
            k1=[(c1[v],tuple(sorted(c1[w] for w in A[v]))) for v in range(N)]
            k2=[(c2[v],tuple(sorted(c2[w] for w in A[v]))) for v in range(N)]
            if sorted(k1)!=sorted(k2): return None
            ids={k:i for i,k in enumerate(sorted(set(k1)))}
            d1=[ids[k] for k in k1]; d2=[ids[k] for k in k2]
            if len(ids)==len(set(c1)): return d1,d2
            c1,c2=d1,d2
    def iso(c1,c2):
        r=ref(c1,c2)
        if r is None: return False
        c1,c2=r
        C=Counter(c1); big=[c for c in C if C[c]>1]
        if not big: return all((c2.index(c1[w]) in A[c2.index(c1[v])]) for v in range(N) for w in A[v])
        c=min(big,key=lambda x:C[x]); v=c1.index(c)
        for w in range(N):
            if c2[w]==c:
                d1=list(c1);d2=list(c2);d1[v]=N+1;d2[w]=N+1
                if iso(d1,d2): return True
        return False
    for s in S[1:]:
        c1=[0]*N;c2=[0]*N
        c1[0]=1;c2[0]=1;c1[f]=2;c2[n+s]=2
        if not iso(c1,c2): return False
    return True


# does an affine map of order p go round the notes of S?
def cyc(n,S,p):
    s0=set(S)
    for r in range(1,n+1):
        if gcd(r,n)!=1 or pow(r,p,n)!=1%n: continue
        for t in S:              # image of S[0]
            c=(t-r*S[0])%n; x=S[0]; o=set()
            while x not in o and x in s0: o.add(x); x=(r*x+c)%n
            if len(o)==p and x==S[0]: return True
    return False


# the exceptional numbers of notes for p
def pred(p):
    R={(p+1)*r for r in range(1,p) if (p-1)%r==0}
    for q in range(2,p+1):
        f=[d for d in range(2,q+1) if q%d==0 and all(d%e for e in range(2,d))]
        if len(f)!=1: continue
        s=1+q;m=2
        while s<p: s=s*q+1;m+=1
        if s==p: R.add(s*q+1)
    return sorted(R)


if __name__ == "__main__":
    found = {}
    for path in sys.argv[1:]:
        for line in open(path):
            if line.startswith("#"):
                continue
            p, n, *S = map(int, line.split())
            row = found.setdefault(p, {"affine": 0, "others": []})
            if cyc(n, S, p):
                row["affine"] += 1
            elif arctrans(n, S):
                row["others"].append((n, tuple(S)))
    for p, row in sorted(found.items()):
        print(p, "notes: affine", row["affine"], "others", sorted(row["others"]), "allowed n", pred(p))
