"""Cay(Z_p x| Z_q; n, c) as one crystal folded by a lattice, and trees of squares grown in it.

The setting is that of notes/problems/gillibert-fair-traversal.md ("Groups of order pq"): the
elements are (a, k), a in Z/p, k in Z/q, with c: (a, k) -> (a, k + 1) and n: (a, k) -> (a + r^k, k),
r of order q modulo p. The conjugates of n by the powers of c are the translations by r^k: they
commute and their product is 1, since the powers of r add up to 0. So the group is a quotient of
A x| Z/q, where A = Z^q / (1, ..., 1) and c shifts the coordinates, by the lattice

    K = { x in A : sum of x_k r^k = 0 modulo p },

of index p in A, and the Cayley graph is the Cayley graph of A x| Z/q (the crystal: the same for
every p and r) folded by K. The cosets of <c> are the points of A/K = Z/p.

A *square* of level k and base b is the closed walk through the cosets b, b + r^k,
b + r^k + r^(k+1), b + r^(k+1) that alternates an edge of c between the levels k and k + 1 and
an edge of n. Exchanging its edges of c for its edges of n joins the loops it meets, when they
are four different loops ("A weaker target" in the note). A tree of squares, each new one
meeting exactly one coset already taken, lifts to the crystal, and its cosets are then points of
A in different classes of K.

Usage:
    python3 scripts/fair_pq_crystal.py minima Q LO HI
        for every prime p = 1 mod Q with LO <= p < HI and every r of order Q (one of r, 1/r):
        the length of a shortest vector of K, for the usual length of the representative whose
        coordinates add up to 0, divided by p^(1/(Q-1)). By enumeration, so for small cases.
    python3 scripts/fair_pq_crystal.py grow Q LO HI
        the same cases: a tree of squares grown outwards from the coset 0 (the cosets are taken
        in the order of their distance from 0 in steps of n; a coset not yet in takes, among
        the squares through it with exactly one coset in, the one whose cosets are nearest to
        0), then any square that lowers the number of loops, until none does. The loops are
        counted on the edges themselves.

What it shows:
    minima 5 11 3000   206 cases, the ratio lies between 0.89 and 0.94
    grow 5 11 1000     80 cases: the tree leaves 5.3% of the cosets out on average (9.9% at
                       most); one loop at the end in 53 cases, 2 or 3 loops in the others; the
                       53 cycles have at most 1.52 p edges of n, within 2(pq - 1)/(q + 1)
    grow 7 29 700      60 cases: 6.1% left out on average (14.1% at most); one loop in 41, at
                       most 1.58 p edges of n, within the bound
    minima 7 29 130    15 cases, between 0.95 and 1.00
The rule is not a proof of anything: it is the plainest one, and it shows how much is left to
the place where the growth meets itself.
"""

import itertools
import math
import sys
from collections import deque

from fair_pq_arith import elements_of_order, primes_with_q


def cases(q, lo, hi):
    for p in primes_with_q(q, lo, hi):
        for r in elements_of_order(p, q):
            if pow(r, -1, p) >= r:
                yield p, r


def shortest(p, q, r):
    """The length of a shortest vector of K other than 0."""
    powers = [pow(r, k, p) for k in range(q)]
    bound = int(math.sqrt(2) * p ** (1 / (q - 1))) + 1
    while True:
        best = None
        # The representative with last coordinate 0; two coordinates of a vector of sum 0 and
        # length l differ by at most sqrt(2) l, so a box of that half-width holds the shortest.
        for x in itertools.product(range(-bound, bound + 1), repeat=q - 1):
            if not any(x) or sum(a * b for a, b in zip(x, powers)) % p:
                continue
            mean = sum(x) / q
            square = sum((a - mean) ** 2 for a in x) + mean * mean
            if best is None or square < best:
                best = square
        if best is not None and bound >= math.sqrt(2 * best):
            return math.sqrt(best)
        bound *= 2


class Factor:
    """The edges of c given up and the edges of n taken; every element keeps two edges."""

    def __init__(self, p, q, r):
        self.p, self.q = p, q
        self.powers = [pow(r, k, p) for k in range(q)]
        self.cut = [[False] * q for _ in range(p)]  # cut[a][k]: the edge (a, k) -- (a, k + 1)
        self.taken = set()  # (a, k): the edge (a, k) -- (a + r^k, k)

    def corners(self, b, k):
        x, y, p = self.powers[k], self.powers[(k + 1) % self.q], self.p
        return [b, (b + x) % p, (b + x + y) % p, (b + y) % p]

    def edges(self, b, k):
        c, up = self.corners(b, k), (k + 1) % self.q
        return [(c[0], k), (c[3], k), (c[1], up), (c[0], up)]

    def fits(self, b, k):
        return not any(self.cut[c][k] for c in self.corners(b, k)) and not any(
            e in self.taken for e in self.edges(b, k)
        )

    def exchange(self, b, k, on=True):
        for c in self.corners(b, k):
            self.cut[c][k] = on
        for e in self.edges(b, k):
            (self.taken.add if on else self.taken.discard)(e)

    def loops(self):
        p, q = self.p, self.q
        near = [[] for _ in range(p * q)]
        for a in range(p):
            for k in range(q):
                if not self.cut[a][k]:
                    u, v = a * q + k, a * q + (k + 1) % q
                    near[u].append(v)
                    near[v].append(u)
        for a, k in self.taken:
            u, v = a * q + k, ((a + self.powers[k]) % p) * q + k
            near[u].append(v)
            near[v].append(u)
        assert all(len(x) == 2 for x in near)
        seen = bytearray(p * q)
        count = 0
        for start in range(p * q):
            if seen[start]:
                continue
            count += 1
            before, here = -1, start
            while not seen[here]:
                seen[here] = 1
                a, b = near[here]
                before, here = here, (a if a != before else b)
        return count

    def through(self, a):
        """The squares through the coset a, as (base, level)."""
        for k in range(self.q):
            x, y = self.powers[k], self.powers[(k + 1) % self.q]
            for off in (0, x, y, x + y):
                yield (a - off) % self.p, k


def tree(p, q, r):
    """The tree of squares grown outwards from the coset 0: (the factor, its squares in order)."""
    f = Factor(p, q, r)
    distance = [-1] * p
    distance[0] = 0
    queue, order = deque([0]), []
    while queue:
        a = queue.popleft()
        order.append(a)
        for k in range(q):
            for step in (f.powers[k], p - f.powers[k]):
                b = (a + step) % p
                if distance[b] < 0:
                    distance[b] = distance[a] + 1
                    queue.append(b)
    inside = [False] * p
    inside[0] = True
    squares = []
    moved = True
    while moved:
        moved = False
        for a in order:
            if inside[a]:
                continue
            best = None
            for b, k in f.through(a):
                corners = f.corners(b, k)
                if sum(inside[c] for c in corners) != 1 or not f.fits(b, k):
                    continue
                cost = sum(distance[c] for c in corners)
                if best is None or cost < best[0]:
                    best = (cost, b, k)
            if best:
                f.exchange(best[1], best[2])
                squares.append(best[1:])
                for c in f.corners(best[1], best[2]):
                    inside[c] = True
                moved = True
    return f, squares


def grow(p, q, r):
    """(the factor, its squares, cosets left out by the tree, loops at the end)."""
    f, squares = tree(p, q, r)
    inside = [False] * p
    inside[0] = True
    for b, k in squares:
        for c in f.corners(b, k):
            inside[c] = True
    left = inside.count(False)
    loops = f.loops()
    assert loops == left + 1  # a tree joins what it meets, and the other cosets are loops
    moved = True
    while loops > 1 and moved:
        moved = False
        for a in range(p):
            if inside[a]:
                continue
            for b, k in f.through(a):
                if not f.fits(b, k):
                    continue
                f.exchange(b, k)
                after = f.loops()
                if after < loops:
                    loops = after
                    squares.append((b, k))
                    for c in f.corners(b, k):
                        inside[c] = True
                    moved = True
                    break
                f.exchange(b, k, on=False)
    return f, squares, left, loops


def main():
    if len(sys.argv) != 5 or sys.argv[1] not in ("minima", "grow"):
        sys.exit(__doc__)
    q, lo, hi = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if sys.argv[1] == "minima":
        ratios = [shortest(p, q, r) / p ** (1 / (q - 1)) for p, r in cases(q, lo, hi)]
        print(f"q = {q}, {lo} <= p < {hi}: {len(ratios)} cases, shortest vector / p^(1/{q - 1}) "
              f"between {min(ratios):.2f} and {max(ratios):.2f}")
        return
    total = one = 0
    shares, most = [], 0.0
    for p, r in cases(q, lo, hi):
        f, _, left, loops = grow(p, q, r)
        taken = len(f.taken)
        total += 1
        shares.append(left / p)
        if loops == 1:
            one += 1
            most = max(most, taken / p)
            assert taken - 1 <= 2 * (p * q - 1) // (q + 1)
        print(f"p = {p}, r = {r}: {left} cosets left by the tree, {loops} loops at the end, "
              f"{taken} edges of n", flush=True)
    print(f"q = {q}, {lo} <= p < {hi}: {total} cases, left by the tree {100 * sum(shares) / total:.1f}% "
          f"on average and {100 * max(shares):.1f}% at most; one loop in {one}, with at most "
          f"{most:.2f} p edges of n, all within 2(pq - 1)/(q + 1)")


if __name__ == "__main__":
    main()
