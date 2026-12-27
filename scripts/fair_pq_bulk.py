"""A fixed repeating pattern laid over the crystal for q = 5, and what is left to repair at the fold.

The setting is that of scripts/fair_pq_crystal.py: the cosets are the points of
A = Z^5 / (1, 1, 1, 1, 1) modulo a lattice K of index p. scripts/fair_pq_tiles.py finds trees of four
squares (13 cosets) whose copies under a lattice M cover A once, with a square that joins each
copy to the next one in a row. That pattern does not depend on p. Here it is laid in a cell of K:

    cell      each coset is given its shortest representative in A (length of the representative
              of sum 0; the first in a fixed order when there are several);
    bulk      the copies of the tile whose 13 points are all such representatives, and the row
              squares between two such copies that follow one another;
    repair    squares that fit and lower the number of loops, the smallest loop first, those that
              join four loops before the others. What a square does is read off the loops
              themselves, so nothing is asked of the pieces.

The repair is a free search, not a fixed list of moves: ties are broken by a number, the orders 0, 1, ... are tried in turn.

Usage:
    python3 scripts/fair_pq_bulk.py cover LO HI [STEP]
        for every STEP-th case (p, r) with q = 5 and LO <= p < HI (one of r, 1/r): the share of
        the cosets that have a neighbour outside the cell (they lie on the fold), the largest
        number of steps from a coset to these, and the share that the bulk covers.
    python3 scripts/fair_pq_bulk.py lay LO HI [STEP] [ORDERS]
        the same cases: the bulk before repair (copies, squares between copies, pieces, cosets
        left and their numbers of steps to the fold), then the repair, and the same repair with
        nothing laid; ORDERS orders at most (5 when left out). The final loop is counted again
        by fair_pq_crystal.py, and its edges of n compared with 2(pq - 1)/(q + 1).

What it shows:
    cover, one p near each of 1000, 10000, 100000 and 1000000: on the fold 0.71, 0.49, 0.30 and
                       0.18 of the cosets; covered 0.19, 0.46, 0.65 and 0.80
    lay 11 1000        80 cases: one loop in 79 with the tile laid, and in 79 with nothing laid (not
                       p = 11, r = 3); 66 and 76 of them with the order 0
    lay 1000 5000 12   21 cases (16 minutes): one loop in 16 with the tile laid, 10 with the order 0; the
                       other five, all above 3000, stop at 3 to 18 loops. With nothing laid one
                       loop in 21, all with the order 0
In every case at most 0.89 of the bound is used (0.84 above 1000), so the edges of n are not what
stops the repair: no square is left that fits and makes one loop of those it meets. The pattern
laid in advance makes the repair harder, not easier, at these sizes.
"""

import sys
from collections import Counter, deque

from fair_pq_crystal import Factor, cases

Q = 5
STEP = [tuple(int(j == k) for j in range(4)) for k in range(4)] + [(-1, -1, -1, -1)]
# One tile, as (base, level); the lattice of its copies (w . x = 0 modulo 13); and the squares that
# join a copy to others, each with the places of the two copies that hold its two other cosets.
TILE = [((0, 0, 0, 0), 0), ((0, 1, 0, 1), 2), ((1, 0, 0, 0), 2), ((1, 2, 1, 1), 3)]
LATTICE = (1, 6, 7, 9)
JOINS = [
    ((0, 0, 0, 1), 0, [(0, -1, -1, 0), (0, -1, -1, 0)]),
    ((0, 0, 1, 1), 0, [(0, 1, 1, 0), (-1, -2, 0, 0)]),
]


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def corners(b, k):
    e, f = STEP[k], STEP[(k + 1) % Q]
    return [b, add(b, e), add(add(b, e), f), add(b, f)]


def length(x):
    """Five times the square of the length of the representative of sum 0."""
    return 5 * sum(v * v for v in x) - sum(x) ** 2


def cell(p, r):
    """The shortest representative of each coset."""
    powers = [pow(r, k, p) for k in range(4)]
    best = {0: (0, (0, 0, 0, 0))}
    queue = deque([(0, 0, 0, 0)])
    while queue:
        x = queue.popleft()
        a = sum(u * v for u, v in zip(x, powers)) % p
        if best[a][1] != x:
            continue
        for step in STEP:
            for y in (add(x, step), sub(x, step)):
                key = (length(y), y)
                b = sum(u * v for u, v in zip(y, powers)) % p
                if b not in best or key < best[b]:
                    best[b] = key
                    queue.append(y)
    return {best[a][1]: a for a in best}


OWN = sorted({c for b, k in TILE for c in corners(b, k)})


def copies(points):
    """The places of the copies of the tile that lie in the cell."""
    places = (sub(x, OWN[0]) for x in points)
    return sorted(m for m in places if sum(u * v for u, v in zip(m, LATTICE)) % 13 == 0
                  and all(add(c, m) in points for c in OWN))


def steps_to_fold(points):
    """For each point of the cell, the steps to the nearest with a neighbour outside."""
    away = {x: 0 for x in points if any(y not in points for s in STEP for y in (add(x, s), sub(x, s)))}
    queue = deque(away)
    while queue:
        x = queue.popleft()
        for s in STEP:
            for y in (add(x, s), sub(x, s)):
                if y in points and y not in away:
                    away[y] = away[x] + 1
                    queue.append(y)
    return away


class Loops:
    """The loops, walked again after each square; every loop is made of whole cosets."""

    def __init__(self, p, r):
        self.factor = Factor(p, Q, r)
        self.p = p
        self.walk()

    def walk(self):
        """The loop of each coset, and whether it passes each edge of c upwards."""
        f, p = self.factor, self.p
        near = [[] for _ in range(p * Q)]
        for a in range(p):
            for k in range(Q):
                if not f.cut[a][k]:
                    near[a * Q + k].append(a * Q + (k + 1) % Q)
                    near[a * Q + (k + 1) % Q].append(a * Q + k)
        for a, k in f.taken:
            u, v = a * Q + k, (a + f.powers[k]) % p * Q + k
            near[u].append(v)
            near[v].append(u)
        self.loop, self.up, self.members = [-1] * p, [[None] * Q for _ in range(p)], {}
        seen = bytearray(p * Q)
        for start in range(0, p * Q, Q):
            if seen[start]:
                continue
            name, before, here = start // Q, -1, start
            while not seen[here]:
                seen[here] = 1
                x, y = near[here]
                before, here = here, (x if x != before else y)
                a, k = divmod(before, Q)
                assert self.loop[a] in (-1, name)
                self.loop[a] = name
                if here // Q == a:
                    if here % Q == (k + 1) % Q:
                        self.up[a][k] = True
                    else:
                        self.up[a][here % Q] = False
        assert all(seen)
        for a, i in enumerate(self.loop):
            self.members.setdefault(i, []).append(a)

    def gain(self, b, k):
        """How many loops fewer after the square of level k and base b, 0 unless it makes one loop of
        all those it meets."""
        cs = self.factor.corners(b, k)
        ids = [self.loop[c] for c in cs]
        if len(set(ids)) == 4:
            return 3
        # the paths left when the four edges are taken out, from the way each loop passes them
        order = {}
        for i, c in enumerate(cs):
            order.setdefault(ids[i], []).append(i)
        if len(order) == 1:
            return 0
        link = {}
        for group in order.values():
            if len(group) == 1:
                link["L", group[0]] = ("U", group[0])
                link["U", group[0]] = ("L", group[0])
            elif len(group) == 2:
                i, j = group
                same = self.up[cs[i]][k] == self.up[cs[j]][k]
                for x, y in ([(("U", i), ("L", j)), (("U", j), ("L", i))] if same
                             else [(("L", i), ("L", j)), (("U", i), ("U", j))]):
                    link[x], link[y] = y, x
            else:
                return 0  # three on one loop: not used
        new = {}
        for x, y in ((("L", 0), ("L", 1)), (("U", 1), ("U", 2)), (("L", 2), ("L", 3)), (("U", 3), ("U", 0))):
            new[x], new[y] = y, x
        seen, count = set(), 0
        for x in link:
            if x not in seen:
                count += 1
                while x not in seen:
                    seen.add(x)
                    x = link[x]
                    seen.add(x)
                    x = new[x]
        return len(order) - 1 if count == 1 else 0

    def repair(self, order, most=10**9):
        """Squares that lower the number of loops, until one loop is left or none does."""
        f, used, stuck = self.factor, Counter(), set()
        while len(self.members) > 1 and sum(used.values()) < most:
            found = None
            for i in sorted(self.members, key=lambda i: (len(self.members[i]), i)):
                if i in stuck:
                    continue
                best = None
                for a in self.members[i]:
                    for b, k in f.through(a):
                        if not f.fits(b, k):
                            continue
                        gain = self.gain(b, k)
                        if gain < 1:
                            continue
                        size = sum(len(self.members[j]) for j in {self.loop[c] for c in f.corners(b, k)})
                        tie = (b * 7919 + k * 104729 + order * 15485863) % 1000003
                        key = (-gain, size, tie, b, k)
                        if best is None or key < best:
                            best = key
                if best:
                    found = best
                    break
                stuck.add(i)
            if found is None:
                break
            f.exchange(found[3], found[4])
            used[-found[0]] += 1
            self.walk()
            stuck = set()
        return used


def bulk(p, r, points, places):
    """The loops after the bulk, and the number of squares put between copies."""
    loops = Loops(p, r)
    for m in places:
        for b, k in TILE:
            loops.factor.exchange(points[add(b, m)], k)
    loops.walk()
    assert len(loops.members) == p - 12 * len(places)
    between, here = 0, set(places)
    for m in places:
        for b, k, others in JOINS:
            if all(add(m, d) in here for d in others):
                base = points[add(b, m)]
                if loops.factor.fits(base, k) and loops.gain(base, k):
                    loops.factor.exchange(base, k)
                    loops.walk()
                    between += 1
    return loops, between


def cover(chosen):
    for p, r in chosen:
        points = cell(p, r)
        away = steps_to_fold(points)
        on = sum(v == 0 for v in away.values())
        print(f"{p} {r}: on the fold {on / p:.2f}, at most {max(away.values())} steps from it, "
              f"covered {13 * len(copies(points)) / p:.2f}", flush=True)


def lay(chosen, orders):
    one, most, total = [0, 0], [0, 0], 0
    first = [0, 0]
    for p, r in chosen:
        points = cell(p, r)
        away, places = steps_to_fold(points), copies(points)
        covered = {add(c, m) for m in places for c in OWN}
        left = Counter(away[x] for x in points if x not in covered)
        total += 1
        for n, laid in enumerate((places, [])):
            for order in range(orders):
                loops, between = bulk(p, r, points, laid)
                if n == 0 and order == 0:
                    pieces = len(loops.members) - (p - 13 * len(places))
                    print(f"{p} {r}: {len(places)} copies, {between} squares between them, {pieces} pieces, "
                          f"{sum(left.values())} cosets left {dict(sorted(left.items()))}", end="")
                used = loops.repair(order)
                if len(loops.members) == 1:
                    break
            taken = len(loops.factor.taken)
            share = taken * (Q + 1) / (2 * (p * Q - 1))
            if len(loops.members) == 1:
                assert loops.factor.loops() == 1
                one[n] += 1
                first[n] += order == 0
                most[n] = max(most[n], share)
            print(f"; {'repaired' if n == 0 else 'nothing laid'}: {len(loops.members)} loop(s), order "
                  f"{order}, squares by loops saved {dict(sorted(used.items()))}, {share:.3f} of the bound", end="")
        print(flush=True)
    for n, name in enumerate(("laid and repaired", "nothing laid")):
        print(f"{name}: one loop in {one[n]} of {total} cases, {first[n]} with the order 0, at most "
              f"{most[n]:.3f} of the bound")


if __name__ == "__main__":
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    chosen = list(cases(Q, lo, hi))[::int(sys.argv[4]) if len(sys.argv) > 4 else 1]
    if sys.argv[1] == "cover":
        cover(chosen)
    else:
        lay(chosen, int(sys.argv[5]) if len(sys.argv) > 5 else 5)
