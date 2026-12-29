"""Sidon sets (Babai and Sos) of size N in (Z/8)^k as a SAT problem.
Needs the python-sat package. Usage: python3 scripts/sidon_sat.py K N   (0 is put in the set: translation)"""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k, N = int(sys.argv[1]), int(sys.argv[2])
n = 8 ** k
def dig(g): return [(g // 8 ** i) % 8 for i in range(k)]
D = [dig(g) for g in range(n)]
def add(a, b): return sum(((D[a][i] + D[b][i]) % 8) * 8 ** i for i in range(k))
x = lambda g: g + 1
top = n
clauses = [[x(0)]]
pairs = [[] for _ in range(n)]; dbl = [[] for _ in range(n)]
for a in range(n):
    dbl[add(a, a)].append(a)
    for b in range(a + 1, n):
        top += 1; clauses.append([-x(a), -x(b), top]); pairs[add(a, b)].append(top)
for s in range(n):
    ys = pairs[s]
    for c in dbl[s]:
        for y in ys: clauses.append([-y, -x(c)])
    # at most one y: sequential counter
    if len(ys) > 1:
        prev = None
        for i, y in enumerate(ys):
            if prev is not None: clauses.append([-prev, -y])
            if i < len(ys) - 1:
                top += 1; clauses.append([-y, top])
                if prev is not None: clauses.append([-prev, top])
                prev = top
card = CardEnc.atleast(lits=[x(g) for g in range(n)], bound=N, top_id=top, encoding=EncType.totalizer)
clauses += card.clauses
print("vars", card.nv, "clauses", len(clauses), flush=True)
t = time.time(); s = Cadical153(bootstrap_with=clauses); r = s.solve()
print("result", r, "time %.1f" % (time.time() - t))
if r:
    m = s.get_model(); print(" ".join("".join(map(str, D[g])) for g in range(n) if m[g] > 0))
