"""Unions of orbits of the Teichmuller unit y (order q-1) on GR(8,k)=Z8[y]/(g) that are Sidon sets in
the sense of Babai and Sos. Iterated greedy over orbits. usage: sidon_babai_sos_orbits.py k seconds seed"""
import sys, itertools, random, time
k=int(sys.argv[1]); secs=float(sys.argv[2]); random.seed(int(sys.argv[3])); q=1<<k; n=8**k
prim={2:[1,1,1],3:[1,1,0,1],4:[1,1,0,0,1],5:[1,0,1,0,0,1]}[k]   # f = sum prim[i] x^i, primitive mod 2
def mulx(v,g):  # v: list of k coeffs mod 8 ; times y mod g (monic, g[k]=1)
    c=v[-1]; w=[0]+v[:-1]
    return [(w[i]-c*g[i])%8 for i in range(k)]
def order_ok(g):
    v=[1]+[0]*(k-1)
    for i in range(q-1): v=mulx(v,g)
    return v==[1]+[0]*(k-1)
g=None
for lift in itertools.product(range(0,8,2),repeat=k):
    cand=[(prim[i]+lift[i])%8 for i in range(k)]+[1]
    if order_ok(cand): g=cand;break
assert g
enc=lambda v: sum(c<<(3*i) for i,c in enumerate(v))
dec=lambda x: [(x>>(3*i))&7 for i in range(k)]
def add(a,b):
    r=0
    for i in range(k): r|=((((a>>(3*i))&7)+((b>>(3*i))&7))&7)<<(3*i)
    return r
seen=[False]*n; orbits=[]
for x in range(n):
    if not seen[x]:
        o=[];v=dec(x)
        while not seen[enc(v)]: seen[enc(v)]=True;o.append(enc(v));v=mulx(v,g)
        orbits.append(o)
def isbs(S):
    P={};D=set(add(a,a) for a in S)
    for a,b in itertools.combinations(S,2):
        s=add(a,b)
        if s in P or s in D: return False
        P[s]=1
    return True
good=[o for o in orbits if isbs(o)]
print("k",k,"g",g,"orbits",len(orbits),"self-Sidon",len(good),flush=True)
# incremental structure
P={};D={};S=[];chosen=[]
def can_add(o):
    # check o against S and itself
    newP=set()
    for a in o:
        da=add(a,a)
        if da in P or da in newP: return False
    for a in o:
        for b in S:
            s=add(a,b)
            if s in P or s in D or s in newP: return False
            newP.add(s)
    for a,b in itertools.combinations(o,2):
        s=add(a,b)
        if s in P or s in D or s in newP: return False
        newP.add(s)
    Dn=set(add(a,a) for a in o)
    if newP & Dn: return False
    for s in Dn:
        if s in P: return False
    return True
def ins(o):
    for a in o:
        for b in S: P[add(a,b)]=1
    for a,b in itertools.combinations(o,2): P[add(a,b)]=1
    for a in o: D[add(a,a)]=D.get(add(a,a),0)+1
    S.extend(o)
def rebuild(ch):
    global P,D,S
    P={};D={};S=[]
    for i in ch: ins(good[i])
best=[];t0=time.time();idx=list(range(len(good)))
while time.time()-t0<secs:
    keep=[i for i in chosen if random.random()>0.3] if chosen and random.random()<0.9 else []
    rebuild(keep); cur=keep[:]; random.shuffle(idx)
    for i in idx:
        if i not in cur and can_add(good[i]): ins(good[i]);cur.append(i)
    if len(S)>=sum(len(good[i]) for i in chosen): chosen=cur
    if sum(len(good[i]) for i in chosen)>sum(len(good[i]) for i in best):
        best=chosen[:]; print("size",sum(len(good[i]) for i in best),"orbit sizes",[len(good[i]) for i in best],flush=True)
rebuild(best); assert isbs(S)
print("BEST",len(S)," ".join("".join(map(str,dec(x))) for x in S))
