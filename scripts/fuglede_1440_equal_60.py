# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""60 onsets on 1440 pulses: the patterns of class sizes modulo 5 with a side (12, 12, 12, 12, 12), with the test on
finer classes (`fuglede_1440_finer.py`) added to the pair counts.

The pattern with both sides equal is the one still open. A choice of the orders that occur is drawn, refuted, and a
small contradictory part of it is kept for the next draws.

Floating point: nothing here is trusted, and nothing is proved by it. Method and results: "1440 pulses" in
`notes/problems/fuglede-single-prime.md`.

    uv run scripts/fuglede_1440_equal_60.py SECONDS WORKERS      # for example 3600 4

goes on from out/pool60z.pkl (or out/pool60x.pkl, of `fuglede_1440_unequal_60.py`) and out/pool60z_state.json.
It starts new work only while 16.5 GB of memory are free (`free_gb`, Windows only).
"""
import sys,json,time,random,pickle
from pathlib import Path
from multiprocessing import Pool
from ortools.sat.python import cp_model
import fuglede_1440_unequal_60 as X, fuglede_1440_finer as fine, fuglede_pair_clauses as F
U=(12,)*5; V=(24,24,4,4,4); W=(28,8,8,8,8)
OUT=Path('out/pool60z_state.json'); DB=Path('out/pool60z.pkl')
PR=None
def setup(a,b):
    global PR
    if PR!=(a,b): F.R=X.setup(a,b); PR=(a,b)
def fcore(ch,side,z,rng,levels,sec):
    for S in levels:
        if not fine.refuted(S,z,*fine.facts(ch,side),sec): continue
        o=fine.OTHER[side]; todo=[l for l in ch if (l[0]==o and l[2] and S%l[1]==0) or (l[0]==side and not l[2])]
        pos=[l for l in todo if l[2]]
        if fine.refuted(S,z,*fine.facts(pos,side),sec): todo=pos
        rng.shuffle(todo); i,k=0,8
        while i<len(todo):
            k=min(k,len(todo)-i); rest=todo[:i]+todo[i+k:]
            if fine.refuted(S,z,*fine.facts(rest,side),.5 if S<360 else 5): todo=rest
            elif k>1: k//=2
            else: i+=1
        return tuple(sorted(todo)),S
def work(t):
    a,b,ch,seed=t; setup(a,b); rng=random.Random(seed); out=[]; nf=0
    def levels(ls,sec):
        nonlocal nf
        for side,z in(('A',a),('B',b)):
            g=fcore(ch,side,z,rng,ls,sec)
            if g: out.append((z,X.norm(g[0],side),False,g[1])); nf+=1
    levels((60,90),1)
    if not out: levels((120,180),2)
    for _ in range(2):
        f=F.core((ch,rng.randrange(10**9)))
        if f is None: break
        c,side,only=f; out.append(('all' if X.certify(F.R,c,side,only) else (a if side=='A' else b),X.norm(c,side),only,0))
    if not out: levels((360,720,1440),120)
    return ch,out
def main(lim,jobs):
    db=pickle.loads((DB if DB.exists() else X.DB).read_bytes()); st=json.loads(OUT.read_text()) if OUT.exists() else {}
    with Pool(jobs) as pool:
        for a,b in((V,U),(W,U),(U,V),(U,W),(U,U)):
            if str((a,b)) in st: continue
            t0=time.time(); rng=random.Random(11); R=X.setup(a,b); p=R.p
            base=X.clauses(db,a,b)|X.extra(a,b)
            if a!=b: base|={tuple(sorted([(o,d,True) for d in two+(80,160)])) for z,o in((a,'B'),(b,'A')) if min(z)<12 for two in((2,4),(2,8),(4,8))}
            m=cp_model.CpModel(); x={(s,d):m.new_bool_var('') for s in'AB' for d in p.orders}; n={k:v.Not() for k,v in x.items()}; have=set()
            for s in'AB':
                for q,e in p.f.items(): m.add(sum(x[s,q**i] for i in range(1,e+1))<=p.v[q])
            def put(cs):
                for c in cs:
                    if c not in have: have.add(c); m.add_bool_or([n[s,d] if v else x[s,d] for s,d,v in c])
            put(base); running=[]; rounds=0; res=None; cnt={}
            def choice():
                so=cp_model.CpSolver(); q=so.parameters; q.random_seed=rng.randrange(10**6); q.num_workers=1; q.cp_model_presolve=False; q.randomize_search=True
                r=so.solve(m); assert r in(cp_model.OPTIMAL,cp_model.FEASIBLE,cp_model.INFEASIBLE)
                return None if r==cp_model.INFEASIBLE else [(s,d,bool(so.value(v))) for (s,d),v in x.items()]
            while res is None:
                if time.time()-t0>lim: res='time'; break
                while X.free_gb()<16.5: time.sleep(10)
                if len(running)<jobs+1:
                    ch=choice(); rounds+=1
                    if ch is None: res='closed'; break
                    running.append(pool.apply_async(work,((a,b,ch,rng.randrange(10**9)),)))
                done=[r for r in running if r.ready()]
                if not done and len(running)>jobs: time.sleep(.05)
                for r in done:
                    running.remove(r); ch,out=r.get()
                    if not out: res='NOT REFUTED '+json.dumps([(s,d) for s,d,v in ch if v])
                    for key,c,only,S in out: db.setdefault(key,set()).add((c,only)); cnt[S]=cnt.get(S,0)+1
                    for key,c,only,S in out: put(X.clauses({key:{(c,only)}},a,b))
                if rounds%20==0 and done: DB.write_bytes(pickle.dumps(db)); print(round(time.time()-t0),'s',rounds,'rounds',len(have),'learned by level',cnt,flush=True)
            for r in running: r.wait()
            DB.write_bytes(pickle.dumps(db)); print(a,b,res,round(time.time()-t0),'s',rounds,'rounds',cnt,flush=True)
            if res!='time': st[str((a,b))]=res; OUT.write_text(json.dumps(st))
if __name__=='__main__': main(float(sys.argv[1]),int(sys.argv[2]))
