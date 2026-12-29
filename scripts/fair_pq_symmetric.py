"""Trees of squares of Cay(Z_p x| Z_q; n, c) that multiplication by r carries to themselves.

The setting and the squares are those of scripts/fair_pq_crystal.py, and a tree of squares over
all the cosets is the Hamiltonian cycle of scripts/fair_pq_join.py (`tree`). The map
(a, k) -> (r a, k + 1) is an automorphism of the graph (conjugation by c in the group, then
a translation by c): it sends the square of level k and base b to the square of level k + 1 and
base r b, and on the cosets, which are the residues modulo p, it is multiplication by r. It keeps
the coset 0, and the other cosets fall into (p - 1)/q *orbits* of q cosets.

A tree that this map carries to itself is the q images of each square of a set B of
(p - 1)/(3q) squares of level 0, so p = 1 modulo 3q. The set B gives such a tree when

    no coset lies in two squares of B (then no two squares of one level meet), and
    the squares of B, each read as the four orbits of its cosets, form a tree on the orbits
    and {0}: four different orbits in each, and all of them joined.

For then the squares can be put in an order where each has one orbit already reached and three
new ones, and the q images of a square, one after the other, each have one coset already reached
and three new ones.

The search is the rule of fair_pq_join.py on the orbits: always the square that joins the
smallest piece to three others (then the one that makes the smallest piece), ties broken by a
shuffle that depends on a number; the numbers 0, 1, ... are tried in turn. Every tree found is
then tested on the graph itself: the squares in the order above, each with one coset reached,
whose edge of c at that level is not given up, and three new ones, and the loops counted.

Usage:
    python3 scripts/fair_pq_symmetric.py search Q LO HI [ORDERS]
        for every prime p = 1 mod 3Q with LO <= p < HI and every r of order Q (one of r, 1/r):
        the number of orders tried (up to ORDERS, 40 when left out) and the bases of B.
    python3 scripts/fair_pq_symmetric.py exact Q P R
        every set B, grown from the orbit {0} one square at a time: whether one gives a tree.
        For small cases.

What it shows:
    search 5 11 2000      68 cases: a tree in 67 (not p = 31, r = 2), with at most 4 orders
    search 5 2000 10000   236 cases: a tree in 236, with at most 5 orders (45 s)
    search 7 29 5000      159 cases: a tree in 157 (not p = 43, r = 4 and p = 127, r = 2)
    search 11 23 5000     165 cases: a tree in 161 (not p = 67 and p = 199, for both r)
    search 13 53 5000     156 cases: a tree in 154 (not p = 79, for both r)
    exact                 none exists in each of these nine cases (2 or 6 squares in B)
A tree is q times shorter to write down than one found without the symmetry. No rule was found
in the sets B, and nothing here is a proof that one exists for every large p.
"""

import random
import sys

from fair_pq_crystal import Factor, cases


def orbits(p, q, r):
    """The orbit of each coset under multiplication by r, numbered from 0 for {0}."""
    orbit, count = [-1] * p, 1
    orbit[0] = 0
    for x in range(1, p):
        if orbit[x] < 0:
            for _ in range(q):
                orbit[x] = count
                x = x * r % p
            count += 1
    return orbit, count


def symmetric_tree(p, q, r, order=0):
    """A set B of bases of squares of level 0 as in the docstring, or None."""
    factor = Factor(p, q, r)
    orbit, count = orbits(p, q, r)
    shuffle = random.Random(order)
    through = [[] for _ in range(count)]
    for b in range(p):
        four = {orbit[c] for c in factor.corners(b, 0)}
        if len(four) == 4:
            for o in four:
                through[o].append(b)
    piece = list(range(count))
    members = [[o] for o in range(count)]
    used = [False] * p
    bases = []

    def find(o):
        while piece[o] != o:
            piece[o] = piece[piece[o]]
            o = piece[o]
        return o

    left = count
    while left > 1:
        roots = [o for o in range(count) if piece[o] == o]
        shuffle.shuffle(roots)
        roots.sort(key=lambda o: len(members[o]))
        for root in roots:
            best = None
            for o in members[root]:
                for b in through[o]:
                    corners = factor.corners(b, 0)
                    if any(used[c] for c in corners):
                        continue
                    pieces = {find(orbit[c]) for c in corners}
                    if len(pieces) == 4:
                        size = sum(len(members[x]) for x in pieces)
                        if best is None or size < best[0]:
                            best = size, b, pieces
            if best is not None:
                break
        else:
            return None
        _, b, pieces = best
        for c in factor.corners(b, 0):
            used[c] = True
        bases.append(b)
        large = max(pieces, key=lambda x: len(members[x]))
        for x in pieces - {large}:
            piece[x] = large
            members[large] += members[x]
            members[x] = []
        left -= 3
    return sorted(bases)


def rooted(p, q, r, bases):
    """The q images of each square, in an order where each has one coset already reached."""
    factor = Factor(p, q, r)
    orbit, _ = orbits(p, q, r)
    reached, rest, squares = {0}, list(bases), []
    while rest:
        b = next((b for b in rest if sum(orbit[c] in reached for c in factor.corners(b, 0)) == 1), None)
        if b is None:
            return None
        rest.remove(b)
        reached.update(orbit[c] for c in factor.corners(b, 0))
        squares += [(b * pow(r, k, p) % p, k) for k in range(q)]
    return squares


def is_square_tree(p, q, r, squares):
    """The test of fair_pq_join.py: one coset already reached, three new, and one loop at the end."""
    factor = Factor(p, q, r)
    reached = {0}
    for b, k in squares:
        corners = factor.corners(b, k)
        old = [c for c in corners if c in reached]
        if len(set(corners)) != 4 or len(old) != 1 or factor.cut[old[0]][k]:
            return False
        factor.exchange(b, k)
        reached.update(corners)
    return len(reached) == p and factor.loops() == 1


def exact(q, p, r):
    """Whether some set B gives a tree: every way to grow one from the orbit {0}."""
    factor = Factor(p, q, r)
    orbit, _ = orbits(p, q, r)
    corners = {b: factor.corners(b, 0) for b in range(p)}
    squares = [b for b in range(p) if len({orbit[c] for c in corners[b]}) == 4]
    size = (p - 1) // (3 * q)

    def grow(reached, used, count):
        if count == size:
            return True
        for b in squares:
            four = {orbit[c] for c in corners[b]}
            if len(four & reached) == 1 and not used.intersection(corners[b]):
                if grow(reached | four, used.union(corners[b]), count + 1):
                    return True
        return False

    print(f"p = {p}, r = {r}: {'a tree exists' if grow({0}, frozenset(), 0) else 'no tree'} ({size} squares of level 0)")


def search(q, lo, hi, orders=40):
    total = found = most = 0
    for p, r in cases(q, lo, hi):
        if p % (3 * q) != 1:
            continue
        total += 1
        for order in range(orders):
            bases = symmetric_tree(p, q, r, order)
            if bases is not None:
                break
        if bases is None:
            print(f"p = {p}, r = {r}: no tree in {orders} orders")
            continue
        squares = rooted(p, q, r, bases)
        assert squares is not None and is_square_tree(p, q, r, squares), (p, r)
        found += 1
        most = max(most, order + 1)
        print(f"p = {p}, r = {r}: {len(bases)} squares of level 0, order {order}: {bases}")
    print(f"{total} cases: a tree unchanged by multiplication by r in {found}, with at most {most} orders")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    {"search": search, "exact": exact}[sys.argv[1]](*map(int, sys.argv[2:]))
