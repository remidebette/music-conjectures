# /// script
# requires-python = ">=3.10"
# ///
"""Two steps equal to their own opposite, 4 n elements, n even: three tours for the choices that no theorem settles.

Kept as a record: MusicConjectures/Paths/SquareBundleAll.lean now settles every group with two such steps. The Lean files
FibreCorner, FibreDirect, FibreEven, FibreSquare, FibreOpposite, FibreStairs, OwnOppositeLayers, OwnPattern and OwnSheets
that this family of scripts names are in the git history only.

K is 0, a, b, a + b. The graph of s and r on the quotient by K splits into two Hamilton cycles C0, C1, which lift to
the group. A run of switches along the fibres joins the lifts of one, single switches those of the other, and the
switches form a tree on the fibres (FibreOdd.lean, FibreEven.lean). Two ways are tried for each choice:

- `square`: C0 starts from the edges of s and C1 from those of r. The switches leave one tour of one colour and two of
  the other. Then the edges of one square z, z + s, z + s + r, z + r that alternate between the two are exchanged.
- `swap`: the same start, but s and r change colours along one class of the multiples of s - r, or of s + r. The
  switches alone then leave three tours.

`python scripts/alspach_fibre_left.py 104 120` lists the choices left by `alspach_involutions.py`, with the indices of
s and r modulo K, and which way gave three tours. The three tours are counted on the group itself.

Found by random search, choice by choice: "none" means only that the search stopped. It is not a proof in Lean.
"""
import json
import random
import sys
from collections import Counter

from alspach_involutions import choices, kind
from alspach_lattices import BLOCKS, DATA
from alspach_own_patterns import DATA as PATTERNS
from alspach_walk_patterns import DATA as WALKS

K = range(4)  # 0, a, b, a + b; the sum is the exclusive or


class Quotient:
    """The quotient by K; a step from a class gives a class and the part of K gained."""

    def __init__(self, relations):
        (self.m, self.k), rows = relations
        self.rows = {(x, y): i + 2 * j for x, y, i, j in rows}
        self.base = sorted({self.step((x, y), 0, 0)[0] for x in range(self.m) for y in range(self.k)})

    def step(self, p, x, y):
        q = (p[0] + x) % self.m, (p[1] + y) % self.k
        x, y, part = min(((q[0] + u) % self.m, (q[1] + v) % self.k, part) for (u, v), part in self.rows.items())
        return (x, y), part

    def walk(self, x, y) -> list:
        """The multiples of x s + y r."""
        out = [self.base[0]]
        while (p := self.step(out[-1], x, y)[0]) != out[0]:
            out.append(p)
        return out


def pieces(size: int, edges) -> int:
    near = [[] for _ in range(size)]
    for x, y in edges:
        near[x].append(y)
        near[y].append(x)
    seen, found = bytearray(size), 0
    for z in range(size):
        if not seen[z]:
            found, seen[z], stack = found + 1, 1, [z]
            while stack:
                for y in near[stack.pop()]:
                    if not seen[y]:
                        seen[y] = 1
                        stack.append(y)
    return found


def cycles(q: Quotient, sign: int, rng: random.Random):
    """Two Hamilton cycles of the quotient, as a colour for each edge (class, step). Sign 0: from the edges of s and of
    r; 1 or -1: with the colours changed along one class of the multiples of s - sign r."""
    name = {v: i for i, v in enumerate(q.base)}
    to = [[(name[w], part) for w, part in (q.step(v, *g) for v in q.base)] for g in ((1, 0), (0, 1))]
    n = len(q.base)
    colour = {(v, g): g for v in range(n) for g in (0, 1)}
    if sign:
        for v in q.walk(1, -sign):
            colour[name[v], 0] = 1
            colour[name[v] if sign == 1 else name[q.step(v, 0, -1)[0]], 1] = 0
    count = lambda: sum(pieces(n, [(v, to[g][v][0]) for (v, g), c in colour.items() if c == k]) for k in (0, 1))
    now = count()
    for _ in range(20000):
        if now == 2:
            return to, colour
        v = rng.randrange(n)
        square = [(v, 0), (to[0][v][0], 1), (to[1][v][0], 0), (v, 1)]
        c = [colour[e] for e in square]
        if c[0] == c[2] != c[1] == c[3]:
            for e in square:
                colour[e] ^= 1
            then = count()
            if then <= now or rng.random() < .02:
                now = then
            else:
                for e in square:
                    colour[e] ^= 1
    return None


def attempt(to, start, square: bool, rng: random.Random) -> dict | None:
    """Lift, switch at random, exchange one square if asked: the colour of each edge if there are three tours."""
    n = len(to[0])
    edge = lambda x, y: (min(x, y), max(x, y))
    colour, tours = {}, []
    for c in (0, 1):
        near = [[] for _ in range(n)]
        for (v, g), k in start.items():
            if k == c:
                w, part = to[g][v]
                near[v].append((w, part, (v, g)))
                near[w].append((v, part, (v, g)))
        tour, last = [(rng.randrange(n), 0)], None
        for _ in range(n):
            v, k = tour[-1]
            w, part, last = rng.choice([e for e in near[v] if e[2] != last])
            tour.append((w, k ^ part))
        tours.append(tour)
        for (v, k), (w, l) in zip(tour, tour[1:]):
            colour |= {edge(4 * v + (k ^ x), 4 * w + (l ^ x)): c for x in K}
    colour |= {edge(4 * v + k, 4 * v + (k ^ d)): 2 for v in range(n) for k in K for d in (1, 2)}

    def switch(c: int, i: int, d: int) -> bool:
        (v, k), (w, l), x = tours[c][i], tours[c][i + 1], rng.choice(K)
        old = [edge(4 * v + (k ^ y), 4 * w + (l ^ y)) for y in (x, x ^ d)]
        new = [edge(4 * u + (h ^ x), 4 * u + (h ^ x ^ d)) for u, h in ((v, k), (w, l))]
        if any(colour[e] != c for e in old) or any(colour[e] != 2 for e in new):
            return False
        colour.update({e: 2 for e in old} | {e: c for e in new})
        return True

    c, m = rng.randrange(2), n - rng.choice([2, 3, 4])
    if not all(switch(c, i, 1 + i % 2) for i in range(m)):
        return None
    inside = {v for v, _ in tours[c][:m + 1]}
    if not all(switch(1 - c, i, rng.choice([1, 2])) for i in range(n) if tours[1 - c][i][0] not in inside):
        return None
    count = lambda: [pieces(4 * n, [e for e, k in colour.items() if k == c]) for c in range(3)]
    now = count()
    if not square:
        return colour if now == [1, 1, 1] else None
    if sorted(now[:2]) != [1, 2] or now[2] != 1:
        return None
    for v in range(n):
        (vs, x), (vr, y) = to[0][v], to[1][v]
        w, z = to[1][vs]
        for k in K:
            four = [4 * v + k, 4 * vs + (k ^ x), 4 * w + (k ^ x ^ z), 4 * vr + (k ^ y)]
            e = [edge(four[i], four[i - 1]) for i in K]
            e = [e[1], e[2], e[3], e[0]]
            if [colour[f] for f in e] in ([0, 1, 0, 1], [1, 0, 1, 0]):
                for f in e:
                    colour[f] ^= 1
                if count() == [1, 1, 1]:
                    return colour
                for f in e:
                    colour[f] ^= 1
    return None


def way(q: Quotient, rng: random.Random) -> str:
    for _ in range(40):
        for sign in (0, 1, -1):
            if (found := cycles(q, sign, rng)) and any(attempt(*found, not sign, rng) for _ in range(60)):
                return "swap" if sign else "square"
    return "none"


def main() -> None:
    low, high = map(int, sys.argv[1:3])
    data = [json.loads(p.read_text()) for p in (DATA, BLOCKS, WALKS, PATTERNS)]
    rng, table = random.Random(1), Counter()
    for size in range(low + -low % 8, high + 1, 8):
        for relations in choices(size):
            if kind(size, relations, *data).endswith("left"):
                q = Quotient(relations)
                index = [len(q.base) // len(q.walk(*g)) for g in ((1, 0), (0, 1))]
                found = way(q, rng)
                table["even" if not sum(index) % 2 and not index[0] % 2 else "odd" if not sum(index) % 2 else "one odd",
                      found] += 1
                print(size, "elements, indices of s and r modulo K", *index, found, flush=True)
    for (parity, found), number in sorted(table.items()):
        print(f"indices {parity}, {found}: {number}")


if __name__ == "__main__":
    main()
