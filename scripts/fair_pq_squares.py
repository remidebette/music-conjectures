"""Squares of cosets: a weaker target than a turning order, for the open case of order pq.

G = Z_p x| Z_q, elements (a, k), n = (1, 0), c = (0, 1), so that c sends (a, k) to (a, k+1) and n
sends (a, k) to (a + r^k, k). The cosets of <c> are p cycles of length q. For q >= 5 the open case
(notes/problems/gillibert-fair-traversal.md, "One line outside N") only needs a Hamiltonian path
of Cay(G; n, c) with at most 2(pq-1)/(q+1) edges of n, for every r of order q.

Such a path is built here by joining the p cycles:
  - a square: the cosets a, a + r^k, a + r^k + r^(k+1), a + r^(k+1). Translations at levels k and
    k+1 commute, so the c-edges between levels k and k+1 of these four cosets and four edges of n
    form a cycle of length 8; exchanging its c-edges for its n-edges joins four cycles into one
    when they were four different cycles;
  - one open path that alternates c-edges and n-edges through the cycles that remain.
Squares are chosen at random, and when the choice is stuck a few are dropped and chosen again,
so a failure of this search says nothing. It finds a path for every prime below 260 (q = 5, 7)
and below 340 (q = 11). No rule that works for every p is known.

Usage:
    python3 scripts/fair_pq_squares.py            # q = 5 and 7, p < 100, each path checked
    python3 scripts/fair_pq_squares.py Q PMAX     # with the drop-and-refill search (slow)
"""
import sys, random, time
def order_q(p,q):
    for g in range(2,p):
        r=pow(g,(p-1)//q,p)
        if r!=1: return r
def build(p,q,r,rng):
    R=[pow(r,k,p) for k in range(q)]
    par=list(range(p))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    used=[set() for _ in range(p)]   # c-edge types removed at coset
    adj={}                            # n-edges added
    nedges=[]
    cands=[(a,k,s1,s2) for a in range(p) for k in range(q) for s1 in (1,-1) for s2 in (1,-1)]
    rng.shuffle(cands)
    comps=p
    for a,k,s1,s2 in cands:
        if comps<4: break
        k1=(k+1)%q
        x1=a; x2=(a+s1*R[k])%p; x3=(x2+s2*R[k1])%p; x4=(a+s2*R[k1])%p
        xs=[x1,x2,x3,x4]
        if any(k in used[x] for x in xs): continue
        fs={f(x) for x in xs}
        if len(fs)<4: continue
        for x in xs: used[x].add(k)
        for x in xs[1:]: par[f(x)]=f(x1)
        nedges+=[((x1,k),(x2,k)),((x2,k1),(x3,k1)),((x3,k),(x4,k)),((x4,k1),(x1,k1))]
        comps-=3
    return comps,used,nedges,f,R
def endgame(p,q,comps,used,f,R,budget=200000):
    cnt=[0]
    def dfs(x,k,seen,path):
        # at coset x, arrived (or starting) at level k; path = list of n-edges
        if len(seen)==comps: return path
        cnt[0]+=1
        if cnt[0]>budget: return None
        # leave x at level k2 = k±1 (interior: c-edge between k,k2 must be unused); for the start any level
        for k2 in ((k+1)%q,(k-1)%q):
            t = k if k2==(k+1)%q else k2
            if t in used[x]: continue
            for s in (1,-1):
                y=(x+s*R[k2])%p
                fy=f(y)
                if fy in seen: continue
                # y entered at level k2; if y is last it needs a free c-edge at level k2
                seen.add(fy)
                if len(seen)==comps:
                    if any(t2 not in used[y] for t2 in ((k2-1)%q,k2)):
                        return path+[((x,k2),(y,k2),x,t)]
                else:
                    r_=dfs(y,k2,seen,path+[((x,k2),(y,k2),x,t)])
                    if r_: return r_
                seen.discard(fy)
        return None
    for x in range(p):
        for k in range(q):
            r_=dfs(x,k,{f(x)},[])
            if r_ is not None: return r_
            if cnt[0]>budget: return None
    return None
def verify(p,q,used,nedges,path,R):
    cut=[set(u) for u in used]; extra=[]
    if path:
        first=True
        for (u,v,x,t) in path:
            extra.append((u,v))
            if first: first=False   # start coset: its c-edge type t removed too (keeps it a path end)
            cut[x].add(t)
        # last coset: remove one free c-edge at the arrival level
        (u,v,x,t)=path[-1]; y,k2=v
        t2=next(t2 for t2 in ((k2-1)%q,k2) if t2 not in cut[y]); cut[y].add(t2)
    else:
        cut[0].add(next(k for k in range(q) if k not in cut[0]))
    g={(a,k):[] for a in range(p) for k in range(q)}
    for a in range(p):
        for k in range(q):
            if k not in cut[a]:
                g[(a,k)].append((a,(k+1)%q)); g[(a,(k+1)%q)].append((a,k))
    for u,v in nedges+extra: g[u].append(v); g[v].append(u)
    deg=[len(v) for v in g.values()]
    if deg.count(1)!=2 or any(d not in (1,2) for d in deg): return None
    s=next(u for u in g if len(g[u])==1); prev=None; n=1; cur=s
    while True:
        nx=[w for w in g[cur] if w!=prev]
        if not nx: break
        prev,cur=cur,nx[0]; n+=1
    return len(nedges)+len(extra) if n==p*q else None
def solve(p,q,r,rng,tries=30):
    for tr in range(tries):
        comps,used,nedges,f,R=build(p,q,r,rng)
        path=[] if comps==1 else endgame(p,q,comps,used,f,R)
        if path is None: continue
        res=verify(p,q,used,nedges,path,R)
        if res is not None and res*(q+1)<=2*(p*q-1): return res
    return None
def squares_of(p,q,R):
    out=[]
    for a in range(p):
        for k in range(q):
            k1=(k+1)%q
            for s1 in (1,-1):
                for s2 in (1,-1):
                    x2=(a+s1*R[k])%p; x3=(x2+s2*R[k1])%p; x4=(a+s2*R[k1])%p
                    out.append((k,(a,x2,x3,x4)))
    # dedupe by vertex set and type
    seen={}; 
    for k,xs in out: seen.setdefault((k,frozenset(xs)),(k,xs))
    return list(seen.values())
def state(p,q,chosen):
    par=list(range(p))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    used=[set() for _ in range(p)]; ned=[]
    for k,xs in chosen:
        k1=(k+1)%q; x1,x2,x3,x4=xs
        for x in xs: used[x].add(k)
        for x in xs[1:]: par[f(x)]=f(x1)
        ned+=[((x1,k),(x2,k)),((x2,k1),(x3,k1)),((x3,k),(x4,k)),((x4,k1),(x1,k1))]
    return par,f,used,ned
def fill(p,q,chosen,allsq,rng):
    par,f,used,ned=state(p,q,chosen)
    nedset=set(frozenset(e) for e in ned)
    comps=p-3*len(chosen)
    order=allsq[:]; rng.shuffle(order)
    for k,xs in order:
        if comps<4: break
        if any(k in used[x] for x in xs): continue
        if len({f(x) for x in xs})<4: continue
        k1=(k+1)%q; x1,x2,x3,x4=xs
        es=[frozenset(((x1,k),(x2,k))),frozenset(((x2,k1),(x3,k1))),frozenset(((x3,k),(x4,k))),frozenset(((x4,k1),(x1,k1)))]
        if any(e in nedset for e in es): continue
        chosen.append((k,xs)); nedset.update(es)
        for x in xs: used[x].add(k)
        for x in xs[1:]: par[f(x)]=f(x1)
        comps-=3
    return comps
def solve_local(p,q,r,rng,tlimit=20):
    R=[pow(r,k,p) for k in range(q)]
    allsq=squares_of(p,q,R); chosen=[]; t0=time.time()
    comps=fill(p,q,chosen,allsq,rng)
    while time.time()-t0<tlimit:
        if comps<=6:
            par,f,used,ned=state(p,q,chosen)
            path=[] if comps==1 else endgame(p,q,comps,used,f,R,budget=20000)
            if path is not None:
                res=verify(p,q,used,ned,path,R)
                if res is not None and res*(q+1)<=2*(p*q-1): return res
        # kick
        trial=chosen[:]; rng.shuffle(trial); trial=trial[rng.randint(1,4):]
        c2=fill(p,q,trial,allsq,rng)
        if c2<=comps: chosen,comps=trial,c2
    return None

def main():
    args = sys.argv[1:]
    cases = [(int(args[0]), int(args[1]))] if args else [(5, 100), (7, 100)]
    rng = random.Random(1)
    for q, pmax in cases:
        worst = 0.0
        for p in range(q + 1, pmax):
            if p % q != 1 or any(p % d == 0 for d in range(2, int(p ** .5) + 1)):
                continue
            r0 = order_q(p, q)
            for j in range(1, (q + 1) // 2):  # r and 1/r give the same graph
                r = pow(r0, j, p)
                res = solve(p, q, r, rng, tries=400) if not args else solve_local(p, q, r, rng)
                assert res is not None, f"no path found for p={p}, q={q}, r={r}"
                worst = max(worst, res * (q + 1) / (2 * (p * q - 1)))
        print(f"q={q}, p<{pmax}: a path within the bound for every r; largest share of the bound {worst:.3f}")


if __name__ == "__main__":
    main()
