# Which triad graphs under three moves are closed ladders (Paths/BackbiteLadder.lean, `IsLadder`). Enumeration, not proof.
# Rungs are looked for in every way, not only as one of the moves: a symmetry of the graph that is its own inverse and
# sends every triad to a neighbour. The triples 0, b, c are taken up to units and translations of the note clock.
# Prints for each n: the number of connected triples, the ladders with their rails in one or two rings, the equally spaced triples.
# Use: python scripts/backbite_ladders.py     (3 to 40 notes, a few seconds)
from math import gcd
def kinds(n):
    seen=set(); out=[]
    U=[u for u in range(1,n) if gcd(u,n)==1]
    for b in range(1,n):
        for c in range(b+1,n):
            if gcd(gcd(b,c),n)!=1: continue
            T=(0,b,c)
            if T in seen: continue
            for u in U:
                for t in T:
                    seen.add(tuple(sorted(((x-t)*u)%n for x in T)))
            out.append(T)
    return out
def ladder(n,T):
    N=2*n
    adj=[set() for _ in range(N)]
    for x in range(n):
        for r in T:
            y=n+(r-x)%n; adj[x].add(y); adj[y].add(x)
    # rho determined by rho(0)=w: rails at 0 go to rails at w: propagate with backtracking
    def ext(rho,todo):
        while todo:
            v=todo.pop(); w=rho[v]
            A=[x for x in adj[v] if x!=w]; B=[x for x in adj[w] if x!=v]
            un=[a for a in A if a not in rho]
            for a in A:
                if a in rho and rho[a] not in B: return None
            if not un: continue
            a=un[0]
            used={rho[x] for x in A if x in rho}
            for b in B:
                if b in used or b in rho or b not in adj[a]: continue
                r=dict(rho); r[a]=b; r[b]=a
                z=ext(r,todo+[v,a,b])
                if z: return z
            return None
        return rho
    for w in adj[0]:
        z=ext({0:w,w:0},[0,w])
        if z and len(z)==N:
            assert all(z[y] in adj[z[x]] for x in range(N) for y in adj[x]) and all(z[z[x]]==x and z[x] in adj[x] for x in range(N))
            # rails: rings
            seen={0}; st=[0]
            while st:
                v=st.pop()
                for u in adj[v]:
                    if u!=z[v] and u not in seen: seen.add(u); st.append(u)
            return 'one ring' if len(seen)==N else 'two rings'
    return None
tot=0; lad=0
for n in range(3,41):
    K=kinds(n); L=[(T,ladder(n,T)) for T in K]; L=[x for x in L if x[1]]
    def ap(T):
        return any((2*T[i]-T[(i+1)%3]-T[(i+2)%3])%n==0 for i in range(3))
    A=[T for T in K if ap(T)]
    assert n<5 or [x[0] for x in L]==A,(n,L,A)
    if 5<=n<=31:  # the notes counted by scripts/backbite_steps.cpp
        tot+=len(K); lad+=len(L)
    print(n,len(K),L,A)
print(tot,lad)
