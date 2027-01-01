# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""120 onsets on 1440 pulses: every pattern of class sizes modulo 5 with an unequal side, in the two orders; the
contradictions found are shared between the patterns that have a side in common.

A contradiction found again without the class sizes holds for every pattern.

Floating point: nothing here is trusted, and nothing is proved by it. Method and results: "1440 pulses" in
`notes/problems/fuglede-single-prime.md`.

    uv run scripts/fuglede_1440_all_120.py SECONDS WORKERS

goes on from out/pool120.pkl and out/pool120_state.json; without the first, it starts from
out/pair_clauses_1440_120.json and out/p120_*.json.
It starts new work only while 16.5 GB of memory are free (`free_gb`, Windows only).
"""
import sys, json, time, random, pickle, os
import numpy as np
from pathlib import Path
from multiprocessing import Pool
import fuglede_pair_clauses as F
import fuglede_1440_sizes_120 as P
DB=Path('out/pool120.pkl')   # key (sizes or 'all') -> set of (clause with own side 'S' and other side 'O', only)
SW={'A':{'S':'A','O':'B'},'B':{'S':'B','O':'A'}}
INV={'A':{'A':'S','B':'O'},'B':{'B':'S','A':'O'}}
BASE=None; NB=None
def setup(a,b):
    global BASE
    P.start(a,b); return P.R
def norm(cl,side): return tuple(sorted((INV[side][s],d,v) for s,d,v in cl))
def certify(R,cl,side,only):
    """is the refutation there without the class sizes?"""
    old=R.active; R.active=lambda st,s,o:[i for i in old(st,s,o) if R.rows[i][0][0]!='pat']
    g=R.bad(cl,side,only); R.active=old
    return g
def clauses(db,a,b):
    out=set()
    for key,sides in((a,'A'),(b,'B'),('all','AB')):
        for cl,only in db.get(key,()):
            for side in sides:
                if only and side=='B': continue
                out.add(tuple(sorted((SW[side][s],d,v) for s,d,v in cl)))
    return out
def extra(a,b):
    """if t of the orders 5 q^i occur on one side, the class sizes of the other agree modulo q^t; if t of the i
    have both q^i and 5 q^i, q^t divides each class size"""
    from itertools import combinations
    out=set()
    for sz,o in((a,'B'),(b,'A')):
        for q,e in((2,5),(3,2)):
            def val(xs):
                t=0
                while t<e and all(x%q**(t+1)==0 for x in xs): t+=1
                return t
            t=val([x-sz[0] for x in sz]); u=val(sz)
            for c in combinations(range(1,e+1),t+1): out.add(tuple(sorted((o,5*q**i,True) for i in c)))
            for c in combinations(range(1,e+1),u+1): out.add(tuple(sorted((o,f*q**i,True) for i in c for f in(1,5))))
    return out
def work(t):
    a,b,sec=t; t0=time.time(); R=setup(a,b); db=pickle.loads(DB.read_bytes()); cl=clauses(db,a,b)|extra(a,b); new=[]; F.R=R
    def add(c,side,only):
        key='all' if certify(R,c,side,only) else (a if side=='A' else b)
        new.append((key,norm(c,side),only))
        cl.add(c)
        if key=='all' and not only: cl.add(tuple(sorted((F.OTHER[s],d,v) for s,d,v in c)))
    st='open'
    while time.time()-t0<sec:
        ch=F.sat(R.p,cl,random.randrange(10**6),1)
        if ch is None: st='closed'; break
        f=[F.core((ch,random.randrange(10**9))) for _ in range(8)]
        if None in f: st='NOT REFUTED '+json.dumps([(s,d) for s,d,v in ch if v]); break
        for c,s,o in f: add(c,s,o)
    return a,b,st,new,len(cl)
def old(t):
    """certify again the clauses saved by the first run, side by side"""
    a,b,cs=t; R=setup(a,b); out=[]
    for c in cs:
        c=tuple((s,d,v) for s,d,v in c)
        for side,only in(('A',False),('B',False),('A',True)):
            if R.bad(c,side,only):
                out.append(('all' if certify(R,c,side,only) else (a if side=='A' else b),norm(c,side),only)); break
    return out
def free_gb():
    import ctypes
    class M(ctypes.Structure): _fields_=[('l',ctypes.c_ulong),('p',ctypes.c_ulong)]+[(f'x{i}',ctypes.c_ulonglong) for i in range(7)]
    m=M(); m.l=ctypes.sizeof(M); ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)); return m.x1/2**30
def save(db):
    q=DB.with_suffix('.tmp'); q.write_bytes(pickle.dumps(db))
    for _ in range(100):
        try: os.replace(q,DB); return
        except PermissionError: time.sleep(.2)
    raise SystemExit('cannot save')
def main():
    lim,jobs=float(sys.argv[1]),int(sys.argv[2]); rnd=random.Random(1); pats=[x for kind in('none','one') for x in P.patterns(kind)]; rnd.shuffle(pats); print(len(P.patterns('none')),len(P.patterns('one')),pats[:3],flush=True); t0=time.time()
    st=Path('out/pool120_state.json'); state=json.loads(st.read_text()) if st.exists() else {}
    with Pool(jobs) as pool:
        if not DB.exists():
            db={'all':set()}; tasks=[]
            for a,b in pats:
                q=Path('out/p120_'+'_'.join(map(str,a+b))+'.json')
                if q.exists():
                    c=json.loads(q.read_text()); tasks+=[(a,b,c[i:i+150]) for i in range(0,len(c),150)]
            raw=json.loads(Path('out/pair_clauses_1440_120.json').read_text())
            for c,side,only in raw: db['all'].add((norm([tuple(x) for x in c],side),only))
            print(len(tasks),'blocks of old clauses',flush=True)
            for r in pool.imap_unordered(old,tasks):
                for k,c,o in r: db.setdefault(k,set()).add((c,o))
            save(db); print('old clauses',{str(k):len(v) for k,v in db.items()},round(time.time()-t0),'s',flush=True)
        db=pickle.loads(DB.read_bytes())
        todo=[(x,y) for a,b in pats for x,y in dict.fromkeys([(a,b),(b,a)]) if state.get(str((x,y)),'open')=='open']
        running=[]; k=0
        while (todo or running):
            while todo and len(running)<jobs and time.time()-t0<lim and free_gb()>16.5:
                a,b=todo.pop(0)
                if str((a,b)) in state: continue
                running.append(pool.apply_async(work,((a,b,120),)))
            if not running:
                if todo and time.time()-t0<lim: time.sleep(5); continue
                break
            done=[r for r in running if r.ready()]
            if not done: time.sleep(.3); continue
            running=[r for r in running if r not in done]
            for r in done:
                a,b,s,new,n=r.get()
                for key,c,o in new: db.setdefault(key,set()).add((c,o))
                k+=1
                if str((a,b)) in state: continue
                if s=='open': todo.append((a,b))
                else: state[str((a,b))]=s; st.write_text(json.dumps(state)); print(round(time.time()-t0),a,b,s[:60],n,flush=True)
                if k%8==0: print(round(time.time()-t0),'s, open',len(todo)+len(running),'all',len(db['all']),'last',a,b,n,flush=True)
            save(db)
    print('end',round(time.time()-t0),'open',len(todo),flush=True)
if __name__=='__main__': main()
