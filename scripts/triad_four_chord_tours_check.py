"""Independent check on the 24 triads of 12 notes (P, L, R): all closed tours, and which
progressions of 4 to 8 different triads lie on one. Also prints, for some equal tunings of N
notes, N² times the error of the fifth (in octaves) and N^1.5 times the worse of the fifth and
major-third errors (notes/known/openai-math.md, family 382).

Usage:
    python scripts/triad_four_chord_tours_check.py
"""
import math
import sys

sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from triad_four_chord_tours import graph  # noqa: E402

n=12;adj=graph(n,4,3)
# independent check by enumerating ALL Hamiltonian cycles through M_0 and collecting 3-edge paths, closed under transposition
N=24; cyc=[]; used=[0]*N
def rec(p):
    v=p[-1]
    if len(p)==N:
        if 0 in adj[v] and p[1]<p[-1]: cyc.append(p[:])
        return
    for w in adj[v]:
        if not used[w]:
            used[w]=1;p.append(w);rec(p);p.pop();used[w]=0
used[0]=1;rec([0])
cov=set()
for c in cyc:
    for i in range(N):
        q=tuple(c[(i+j)%N] for j in range(4)); cov.add(min(q,q[::-1]))
allp=set()
for a in range(N):
  for b in adj[a]:
    for c in adj[b]:
      for d in adj[c]:
        if len({a,b,c,d})==4: q=(a,b,c,d); allp.add(min(q,q[::-1]))
print('Hamiltonian cycles',len(cyc),'3-edge paths',len(allp),'covered',len(allp&cov))
# longer progressions
for L in (5,6,7,8):
    cv=set()
    for c in cyc:
        for i in range(N):
            q=tuple(c[(i+j)%N] for j in range(L)); cv.add(min(q,q[::-1]))
    ap=set()
    def ext(p):
        if len(p)==L: q=tuple(p); ap.add(min(q,q[::-1])); return
        for w in adj[p[-1]]:
            if w not in p: ext(p+[w])
    for a in range(N): ext([a])
    print(L,'chords:',len(ap),'covered',len(ap&cv))
f=math.log2(1.5);t=math.log2(1.25)
for N in (5,7,12,19,22,31,41,53,306,665,15601):
    d1=abs(f-round(N*f)/N);d2=abs(t-round(N*t)/N); print(N,'fifth err cents %.4f  N^2*err %.3f | max(fifth,third) N^1.5*err %.3f'%(1200*d1,N*N*d1,N**1.5*max(d1,d2)))
