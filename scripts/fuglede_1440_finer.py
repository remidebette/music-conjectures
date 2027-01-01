# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""1440 pulses, finer classes: whole numbers n(x), x modulo S, the sizes of the classes of one side.

Given: its sizes modulo 5, the orders that occur on the other side (each gives linear equations between the n(x))
and the orders that do not occur on this side (two classes with only such orders between them cannot both have
points). `refuted` asks a solver (CP-SAT, one worker) whether such sizes exist. The conditions are exact; the
solver's answer is not a proof. K is the number of onsets, 60 unless the caller changes it.
Method and results: "1440 pulses" in `notes/problems/fuglede-single-prime.md`.

    uv run scripts/fuglede_1440_finer.py      # the choices left in out/pool60_state3.json, both sides, level by level
"""
import sys,json,time,random,pickle
from math import gcd
from itertools import product
from functools import lru_cache
from pathlib import Path
from ortools.sat.python import cp_model
N,K=1440,60
DIV=[d for d in range(1,N+1) if N%d==0]
OTHER={'A':'B','B':'A'}
def primes(d): return [p for p in(2,3,5) if d%p==0]
@lru_cache(None)
def cubes(d):
    """Phi_d | f for f on Z/d: alternating sums over cuboids, phi(d) of them"""
    ps=primes(d); rad=1
    for p in ps: rad*=p
    out=[]
    for x in range(d//rad):
        for cs in product(*[range(1,p) for p in ps]):
            out.append([((x+sum(e*c*(d//p) for e,c,p in zip(es,cs,ps)))%d,(-1)**sum(es)) for es in product((0,1),repeat=len(ps))])
    return out
@lru_cache(None)
def lifts(S,t):
    """orders in Z/N of the lifts of a difference of order t in Z/S"""
    g=S//t; return frozenset(N//gcd(g+S*j,N) for j in range(N//S))if t>1 else frozenset()
def refuted(S,sizes,zero,absent,sec=20):
    """True if no sizes mod S exist; False if some do; None if time ran out"""
    m=cp_model.CpModel(); cap=N//S; n=[m.new_int_var(0,cap,f'n{x}') for x in range(S)]
    m.add(sum(n)==K)
    if sizes and S%5==0:
        # the order of the classes mod 5 is not known: a permutation
        b=[[m.new_bool_var('') for _ in range(5)] for _ in range(5)]
        for i in range(5):
            m.add_exactly_one(b[i]); m.add_exactly_one(b[j][i] for j in range(5))
            m.add(sum(n[x] for x in range(i,S,5))==sum(sizes[j]*b[i][j] for j in range(5)))
    for d in zero:
        if d>1 and S%d==0:
            proj=[sum(n[x] for x in range(r,S,d)) for r in range(d)]
            for c in cubes(d): m.add(sum(e*proj[r] for r,e in c)==0)
    bad=[g for g in range(1,S//2+1) if lifts(S,S//gcd(g,S))<=absent]
    if bad and len(bad)*S<=150000:
        if cap==1: o=n
        else:
            o=[m.new_bool_var('') for _ in range(S)]
            for x in range(S): m.add(n[x]<=cap*o[x])
        for g in bad:
            for x in range(S): m.add_bool_or(o[x].Not(),o[(x+g)%S].Not())
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=sec; r=s.solve(m)
    return True if r==cp_model.INFEASIBLE else False if r in(cp_model.OPTIMAL,cp_model.FEASIBLE) else None
def facts(lits,side):
    o=OTHER[side]
    return [d for s,d,v in lits if s==o and v],frozenset(d for s,d,v in lits if s==side and not v)
LEVELS=(60,90,120,180,360,720,1440)
if __name__=='__main__':
    # the surviving choices, both sides, level by level
    import fuglede_1440_unequal_60 as pool60x
    while pool60x.free_gb()<16.5: time.sleep(20)
    st=json.loads(Path('out/pool60_state3.json').read_text())
    for k,v in st.items():
        if not v.startswith('NOT'): continue
        a,b=eval(k); on={(s,d) for s,d in json.loads(v[12:])}
        lits=[(s,d,(s,d) in on) for s in'AB' for d in DIV[1:]]
        for side,z in(('A',a),('B',b)):
            for S in LEVELS:
                t=time.time(); r=refuted(S,z,*facts(lits,side),60); print(a,b,side,z,'mod',S,{True:'REFUTED',False:'possible',None:'time'}[r],round(time.time()-t,1),flush=True)
                if r: break
