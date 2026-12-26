# /// script
# requires-python = ">=3.10"
# ///
"""Three closed tours that share out the edges of a note graph with six neighbours.

Alspach's conjecture (Research problem 59, Discrete Math. 50 (1984) p. 115) with six neighbours:
does the connected Cayley graph of a finite abelian group A with steps ±a, ±b, ±c (six different
elements) always split into three Hamiltonian cycles? Here A is a note clock Z_n, or a product
Z_m x Z_k. For every choice of steps, up to automorphisms that multiply Z_n by a unit, this script

1. says which theorem of the literature covers it (`covered`, the hypotheses as printed):
   - odd: |A| odd. M. Dean, J. Combin. Des. 15 (2007) 91-97 (cyclic); E. E. Westlund, J. Liu and
     D. L. Kreher, Discrete Math. 309 (2009) 5106-5110 (abelian).
   - dean: some step goes round the whole group. M. Dean, Graphs Combin. 22 (2006) 331-340,
     Main Theorem p. 331.
   - liu: twice a step is never in the subgroup of the two others. J. Liu, J. Combin. Theory Ser. B
     88 (2003) 305-321, as restated by Westlund 2014, Theorem 2.1 p. 118.
   - liu-min: no step is in the subgroup of the two others, every step of odd index. The same,
     Westlund 2014, Theorem 2.2 p. 118.
   - w12: a step of index two, the two others generate. E. E. Westlund, Discrete Math. 312 (2012)
     3228-3235, Main result p. 3229.
   - w14: with c one of the steps, 2a and 2b not in <c>, and c of index at least four, or of index
     three with a and b of even index. E. E. Westlund, Discrete Math. 331 (2014) 117-132,
     Theorem 3.4 p. 119.
2. finds three such cycles by a random walk of colour switches: colour the edges by step; on a
   square v, v+s, v+s+t, v+t whose opposite edges have the same colour, exchange the two colours;
   every vertex keeps two edges of each colour, and the walk stops when each colour is one cycle.
   Each decomposition found is checked again from scratch (`check`).

Computation, not proof. Usage:
    python scripts/alspach_six.py 60             # all note clocks up to 60 notes, and the products
    python scripts/alspach_six.py 60 --music     # also print tours for the cases named in the notes
"""
import argparse
import random
from itertools import combinations
from math import gcd
from multiprocessing import Pool


class Group:
    """Z_m x Z_k, elements numbered x*k + y; Z_n is Z_n x Z_1."""

    def __init__(self, m: int, k: int = 1) -> None:
        self.m, self.k, self.n = m, k, m * k

    def add(self, u: int, v: int) -> int:
        k = self.k
        return ((u // k + v // k) % self.m) * k + (u % k + v % k) % k

    def neg(self, u: int) -> int:
        k = self.k
        return ((-(u // k)) % self.m) * k + (-(u % k)) % k

    def span(self, *gens: int) -> frozenset[int]:
        seen, todo = {0}, [0]
        while todo:
            u = todo.pop()
            for g in gens:
                w = self.add(u, g)
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        return frozenset(seen)


def step_sets(g: Group) -> list[tuple[int, int, int]]:
    """Connected choices of three steps, one per orbit of the units of Z_n when A is Z_n."""
    n = g.n
    half = [s for s in range(1, n) if s < g.neg(s)]
    units = [u for u in range(1, n) if gcd(u, n) == 1] if g.k == 1 else []
    seen: set[tuple[int, ...]] = set()
    out = []
    for t in combinations(half, 3):
        if t in seen:
            continue
        for u in units:
            seen.add(tuple(sorted(min(s * u % n, -s * u % n) for s in t)))
        if (gcd(gcd(*t[:2]), gcd(t[2], n)) == 1) if g.k == 1 else len(g.span(*t)) == n:
            out.append(t)
    return out


def covered(g: Group, t: tuple[int, int, int]) -> list[str]:
    n, out = g.n, []
    span = {s: g.span(s) for s in t}
    index = {s: n // len(span[s]) for s in t}
    rest = {s: g.span(*(r for r in t if r != s)) for s in t}
    if n % 2:
        return ["odd"]
    if 1 in index.values():
        out.append("dean")
    if all(g.add(s, s) not in rest[s] for s in t):
        out.append("liu")
    if all(s not in rest[s] and index[s] % 2 for s in t):
        out.append("liu-min")
    if any(index[s] == 2 and len(rest[s]) == n for s in t):
        out.append("w12")
    for c in t:
        a, b = (s for s in t if s != c)
        if g.add(a, a) not in span[c] and g.add(b, b) not in span[c] and (
                index[c] >= 4 or index[c] == 3 and index[a] % 2 == 0 == index[b] % 2):
            out.append("w14")
            break
    return out


def search(args: tuple[int, int, tuple[int, int, int], int]) -> list[list[int]] | None:
    """Three Hamiltonian cycles, as lists of vertices, or None after the allowed number of moves."""
    m, k, t, moves = args
    g, rng = Group(m, k), random.Random(repr(args))
    n = g.n
    plus = [[g.add(v, s) for v in range(n)] for s in t]
    # adj[c][v]: the two neighbours of v in colour c
    adj = [[[g.add(v, s), g.add(v, g.neg(s))] for v in range(n)] for s in t]
    colour = [[i] * n for i in range(3)]  # colour[i][v]: colour of the edge v, v + t[i]

    def cycles(c: int) -> int:
        a, seen, count = adj[c], bytearray(n), 0
        for v in range(n):
            if not seen[v]:
                count += 1
                prev, cur = -1, v
                while not seen[cur]:
                    seen[cur] = 1
                    x, y = a[cur]
                    prev, cur = cur, (y if x == prev else x)
        return count

    def swap(i: int, j: int, v: int) -> tuple[int, int] | None:
        x, y = plus[i][v], plus[j][v]
        z = plus[i][y]
        p, q = colour[i][v], colour[j][v]
        if p == q or colour[i][y] != p or colour[j][x] != q:
            return None
        for c, d, u, w in ((p, q, v, x), (p, q, y, z), (q, p, v, y), (q, p, x, z)):
            adj[c][u].remove(w)
            adj[c][w].remove(u)
        for c, d, u, w in ((p, q, v, x), (p, q, y, z), (q, p, v, y), (q, p, x, z)):
            adj[d][u].append(w)
            adj[d][w].append(u)
        colour[i][v] = colour[i][y] = q
        colour[j][v] = colour[j][x] = p
        return p, q

    count = [cycles(c) for c in range(3)]
    for _ in range(moves):
        if sum(count) == 3:
            break
        i, j = rng.sample(range(3), 2)
        v = rng.randrange(n)
        changed = swap(i, j, v)
        if changed is None:
            continue
        p, q = changed
        new = cycles(p), cycles(q)
        delta = sum(new) - count[p] - count[q]
        if delta <= 0 or rng.random() < 0.06 ** delta:
            count[p], count[q] = new
        else:
            swap(i, j, v)
    if sum(count) != 3:
        return None
    tours = []
    for c in range(3):
        tour, prev = [0], -1
        while True:
            x, y = adj[c][tour[-1]]
            nxt = y if x == prev else x
            if nxt == 0:
                break
            prev = tour[-1]
            tour.append(nxt)
        tours.append(tour)
    return tours


def check(g: Group, t: tuple[int, int, int], tours: list[list[int]]) -> bool:
    want = {frozenset((v, g.add(v, s))) for s in t for v in range(g.n)}
    used = [frozenset(e) for tour in tours for e in zip(tour, tour[1:] + tour[:1])]
    return all(sorted(tour) == list(range(g.n)) for tour in tours) \
        and len(used) == len(set(used)) == len(want) and set(used) == want


def tonnetz_type(n: int, t: tuple[int, int, int]) -> bool:
    a, b, c = t
    return any((x + y) % n in (z, n - z) for x, y, z in ((a, b, c), (a, n - b, c)))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("max_order", type=int)
    ap.add_argument("--product-order", type=int, default=36)
    ap.add_argument("--moves", type=int, default=20000)
    ap.add_argument("--list-products", action="store_true")
    ap.add_argument("--music", action="store_true")
    a = ap.parse_args()
    jobs, info = [], []
    for n in range(7, a.max_order + 1):
        g = Group(n)
        for t in step_sets(g):
            jobs.append((n, 1, t, a.moves))
            info.append(covered(g, t))
    for m in range(2, a.product_order // 2 + 1):
        for k in range(m, a.product_order // m + 1, m):
            g = Group(k, m)
            for t in step_sets(g):
                jobs.append((k, m, t, a.moves))
                info.append(covered(g, t))
    with Pool() as pool:
        found = pool.map(search, jobs, chunksize=8)
        for r in range(1, 6):  # the walk is random: more moves for the ones not finished
            left = [i for i, f in enumerate(found) if f is None]
            for i, f in zip(left, pool.map(search, [(*jobs[i][:3], a.moves * 4 ** r) for i in left],
                                           chunksize=1)):
                found[i] = f
    for name, cyclic in (("note clocks Z_n", True), ("products Z_m x Z_k", False)):
        sel = [i for i, j in enumerate(jobs) if (j[1] == 1) == cyclic]
        ok = sum(found[i] is not None and check(Group(*jobs[i][:2]), jobs[i][2], found[i]) for i in sel)
        print(f"\n{name}: {len(sel)} step sets, {ok} decomposed and checked")
        counts: dict[str, int] = {}
        for i in sel:
            for c in info[i] or ["none"]:
                counts[c] = counts.get(c, 0) + 1
        print("  covered by:", counts)
        open_per_group: dict[tuple[int, int], int] = {}
        for i in sel:
            if not info[i]:
                open_per_group[jobs[i][:2]] = open_per_group.get(jobs[i][:2], 0) + 1
        print("  not covered, per group (m, k):", open_per_group)
        for i in sel:
            if not info[i] and (cyclic or a.list_products) or found[i] is None:
                g = Group(*jobs[i][:2])
                steps = jobs[i][2] if cyclic else tuple(divmod(s, g.k) for s in jobs[i][2])
                print("  ", "not covered" if not info[i] else info[i], jobs[i][:2], steps,
                      "decomposed" if found[i] else "NOT FOUND")
        if cyclic:
            tt = [i for i in sel if tonnetz_type(jobs[i][0], jobs[i][2])]
            print(f"  Tonnetz type (steps a, b, a+b): {len(tt)}, not covered:",
                  [jobs[i][::2] for i in tt if not info[i]])
    if a.music:
        for n, t in ((12, (3, 4, 5)), (24, (3, 4, 7)), (24, (3, 4, 6))):
            print(n, t, covered(Group(n), t), search((n, 1, t, 10 ** 6)))


if __name__ == "__main__":
    main()
