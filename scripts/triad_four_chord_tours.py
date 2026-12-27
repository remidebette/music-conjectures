"""Four-chord progressions in triad graphs, and whether they lie on a closed tour of all triads.

Triad graph of an n-note clock with thirds a and b: the major triad M_x is joined to the minor
triads m_x, m_{x+a}, m_{x-b} (on 12 notes with a = 4, b = 3: the P, L, R moves). For each graph
listed below: is it 3-connected; does every path of four triads (three moves) lie on a Hamiltonian
cycle; is the graph Pfaffian (n <= 14). The question comes from openai/math family 180,
Cor. 7.2 (notes/known/openai-math.md), which proves the four-vertex property for cubic bipartite
3-connected Pfaffian graphs.

Usage:
    python scripts/triad_four_chord_tours.py
"""
import sys

sys.stdout.reconfigure(encoding="utf-8")
sys.setrecursionlimit(10000)
def graph(n,a,b):
    adj=[[] for _ in range(2*n)]
    for x in range(n):
        for s in (0,a,-b):
            y=n+(x+s)%n; adj[x].append(y); adj[y].append(x)
    return adj
def simple(adj): return all(len(set(v))==3 for v in adj)
def conn3(adj):
    N=len(adj)
    from itertools import combinations
    for k in (0,1,2):
        for cut in combinations(range(N),k):
            c=set(cut); s=next(v for v in range(N) if v not in c); seen={s}; st=[s]
            while st:
                v=st.pop()
                for w in adj[v]:
                    if w not in c and w not in seen: seen.add(w); st.append(w)
            if len(seen)!=N-k: return False
    return True
def extend(adj,path):
    N=len(adj); used=[False]*N
    for v in path: used[v]=True
    start=path[0]
    def rec(v,k):
        if k==N: return start in adj[v]
        for w in adj[v]:
            if not used[w]:
                used[w]=True
                # prune: unused vertices need >=2 available neighbours
                ok=True
                for u in adj[v]:
                    if not used[u]:
                        if sum(1 for t in adj[u] if not used[t] or t==w or t==start)<2: ok=False;break
                if ok and rec(w,k+1): return True
                used[w]=False
        return False
    return rec(path[-1],len(path))
def p4(adj,n):
    bad=[];tot=0
    # transposition x->x+1 is an automorphism: middle edge starting at M_0 suffices
    for v in adj[0]:
        for u in adj[0]:
            if u==v: continue
            for w in adj[v]:
                if w==0 or w==u: continue
                tot+=1
                if not extend(adj,[u,0,v,w]): bad.append((u,0,v,w))
    return tot,bad
def has_pm(adj,rem,n):
    match={}
    def aug(x,seen):
        for y in adj[x]:
            if y in rem or y in seen: continue
            seen.add(y)
            if y not in match or aug(match[y],seen): match[y]=x; return True
        return False
    return all(aug(x,set()) for x in range(n) if x not in rem)
def pfaffian(adj,n):
    N=2*n; idx={}
    for x in range(n):
        for y in adj[x]: idx[(x,y)]=len(idx)
    basis={}   # pivot -> vector (bit E = rhs)
    E=len(idx); ncyc=0
    ok=True
    def add(vec):
        while vec & ((1<<E)-1):
            p=(vec&((1<<E)-1)).bit_length()-1
            if p in basis: vec^=basis[p]
            else: basis[p]=vec; return True
        return vec==0
    def rec(path,on):
        nonlocal ncyc,ok
        if not ok: return
        v=path[-1]
        for w in adj[v]:
            if w==path[0] and len(path)>=4 and path[1]<path[-1]:
                if has_pm(adj,set(path),n):
                    ncyc+=1
                    # orient all edges M->m; reversed iff variable=1. Going round, half the edges are along.
                    vec=0
                    for i in range(len(path)):
                        p,q=path[i],path[(i+1)%len(path)]
                        vec^=1<<idx[(p,q) if p<n else (q,p)]
                    # number along = L/2 + sum(vars) mod 2 must be 1
                    if (len(path)//2+1)%2: vec|=1<<E
                    if not add(vec): ok=False; return
            elif w>path[0] and w not in on:
                on.add(w); path.append(w); rec(path,on); path.pop(); on.discard(w)
                if not ok: return
    for s in range(N): rec([s],{s})
    return ok,ncyc
if __name__=='__main__':
    for n,a,b in [(3,1,1),(4,1,1),(4,1,2),(5,1,1),(6,1,1),(6,2,1),(7,2,2),(7,1,2),(7,2,1),(8,2,3),(8,1,2),(9,2,3),(10,3,3),(10,2,3),(11,3,3),(12,4,3),(12,3,4),(12,1,1),(13,4,3),(14,4,4),(15,4,5),(16,5,4),(19,6,5),(24,7,7),(24,8,6)]:
        adj=graph(n,a,b)
        if not simple(adj): print(n,a,b,'not simple');continue
        c=conn3(adj)
        t,bad=p4(adj,n) if c else (None,None)
        pf=pfaffian(adj,n) if n<=14 else 'not run'
        print(n,(a,b),'3-conn',c,'P4 paths up to transposition',t,'failing',bad,'Pfaffian',pf,flush=True)
