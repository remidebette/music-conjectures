"""A search, in the crystal for q = 5, for one tile of squares that repeats and joins its copies.

The crystal is that of scripts/fair_pq_crystal.py: the cosets are the points of
A = Z^5 / (1, 1, 1, 1, 1), written with four coordinates (e_4 = (-1, -1, -1, -1)), and a square
of level k and base b has the cosets b, b + e_k, b + e_k + e_(k+1), b + e_(k+1). A *tile* is a
tree of squares (each new square meets the earlier ones in one coset, and no edge is given up
or taken twice); its cosets have two colours, which change along each side of a square
(notes/problems/gillibert-fair-traversal.md, "Joins that need no count").

A *connector* of a tile is a square that fits with it and has two opposite cosets in the tile,
with the same colour, and the other two outside: by the note it joins the tile to any loop
through the other two cosets. The tile *repeats* under a lattice M of A when its translates
by M cover A once; the connector is then asked to fit with every copy of the tile and with its
own translates. It is a *row connector* when its two other cosets lie in one copy of the tile,
at d: the copies at 0, d, 2d, ... are then joined one after the other, into one loop for any
number of them.

Usage:
    python3 scripts/fair_pq_tiles.py connectors S
        for 2, ..., S squares: the trees of squares up to translation, and how many have a
        connector.
    python3 scripts/fair_pq_tiles.py rows S
        the trees of S squares that have a connector, with every lattice M of index 3S + 1 and
        cyclic quotient under which they repeat: the pairs (tile, lattice) with a connector to
        the copies, the row connectors, and for each row connector the loops of six copies in
        a row, counted on the edges.

What it shows:
    connectors 4   120, 4490 and 200480 trees of 2, 3 and 4 squares; with a connector: none,
                   580 and 52220 (a minute and a half)
    rows 3         420 of the 580 repeat under some lattice, 3120 pairs: no connector fits the
                   copies, its level is always in use at one of the two other cosets
    rows 4         17390 of the 52220 repeat, 26340 pairs; 14540 have a connector to the
                   copies, 18860 connectors in all, at most 4 for one pair; 240 are row
                   connectors, never two for one pair, and a pair with one has at most one
                   other connector; six copies in a row give one loop for all 240 (six minutes)
So a tile of four squares can be laid in rows of any length that are one loop by a fixed rule,
and no tile of at most four squares has connectors enough to join its copies in every direction
of the crystal. Lattices with a quotient that is not cyclic do not occur for 3S + 1 = 7, 10, 13.
"""

import itertools
import sys
from collections import Counter, defaultdict
from math import gcd

Q = 5
STEP = [tuple(int(j == k) for j in range(4)) for k in range(4)] + [(-1, -1, -1, -1)]
ZERO = (0, 0, 0, 0)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def corners(b, k):
    e, f = STEP[k], STEP[(k + 1) % Q]
    return [b, add(b, e), add(add(b, e), f), add(b, f)]


def edges(b, k):
    """The edges of n a square takes: (a, l) is the edge from (a, l) to (a + e_l, l)."""
    c, up = corners(b, k), (k + 1) % Q
    return [(c[0], k), (c[3], k), (c[1], up), (c[0], up)]


def canonical(squares):
    least = min(c for b, k in squares for c in corners(b, k))
    return tuple(sorted((sub(b, least), k) for b, k in squares))


def trees(s):
    """The trees of s squares, up to translation."""
    found = {canonical([(ZERO, k)]) for k in range(Q)}
    for _ in range(s - 1):
        larger = set()
        for tree in found:
            cosets = {c for b, k in tree for c in corners(b, k)}
            cuts = {(c, k) for b, k in tree for c in corners(b, k)}
            taken = {e for b, k in tree for e in edges(b, k)}
            for a in cosets:
                for k in range(Q):
                    for c in corners(ZERO, k):
                        b = sub(a, c)
                        new = corners(b, k)
                        if sum(x in cosets for x in new) != 1:
                            continue
                        if any((x, k) in cuts for x in new) or any(e in taken for e in edges(b, k)):
                            continue
                        larger.add(canonical(list(tree) + [(b, k)]))
        found = larger
    return found


def colours(tree):
    b, k = tree[0]
    colour = {c: i & 1 for i, c in enumerate(corners(b, k))}
    waiting = list(tree[1:])
    while waiting:
        later = []
        for b, k in waiting:
            new = corners(b, k)
            known = [(i, c) for i, c in enumerate(new) if c in colour]
            if not known:
                later.append((b, k))
                continue
            i, c = known[0]
            for j, x in enumerate(new):
                colour[x] = colour[c] ^ ((i ^ j) & 1)
        waiting = later
    return colour


def connectors(tree, colour):
    """The connectors of a tile, as (base, level, i): the cosets i and i + 2 are in the tile."""
    cuts = {(c, k) for b, k in tree for c in corners(b, k)}
    taken = {e for b, k in tree for e in edges(b, k)}
    found = []
    for x in colour:
        for k in range(Q):
            for i in (0, 1):
                b = sub(x, corners(ZERO, k)[i])
                c = corners(b, k)
                if c[i + 2] not in colour or c[i + 1] in colour or c[(i + 3) % 4] in colour:
                    continue
                if colour[c[i]] != colour[c[i + 2]] or (c[i], k) in cuts or (c[i + 2], k) in cuts:
                    continue
                if not any(e in taken for e in edges(b, k)):
                    found.append((b, k, i))
    return found


def lattices(index):
    """The lattices of that index with cyclic quotient, as kernels of x -> w . x modulo index."""
    seen = set()
    for w in itertools.product(range(index), repeat=4):
        if gcd(gcd(gcd(w[0], w[1]), gcd(w[2], w[3])), index) != 1:
            continue
        key = min(tuple(u * x % index for x in w) for u in range(1, index) if gcd(u, index) == 1)
        if key not in seen:
            seen.add(key)
            yield w


def loops(cosets, cuts, taken):
    near = defaultdict(list)
    for x in cosets:
        for k in range(Q):
            if (x, k) not in cuts:
                near[x, k].append((x, (k + 1) % Q))
                near[x, (k + 1) % Q].append((x, k))
    for a, k in taken:
        near[a, k].append((add(a, STEP[k]), k))
        near[add(a, STEP[k]), k].append((a, k))
    assert len(near) == Q * len(cosets) and all(len(v) == 2 for v in near.values())
    seen = set()
    count = 0
    for start in near:
        if start in seen:
            continue
        count += 1
        before, here = None, start
        while here not in seen:
            seen.add(here)
            a, b = near[here]
            before, here = here, (a if a != before else b)
    return count


def row_is_one_loop(tree, connector, d, copies=6):
    """Copies of the tile at 0, d, ..., joined by the copies of the connector, counted on the edges."""
    b, k, _ = connector
    shifts = [tuple(j * v for v in d) for j in range(copies)]
    squares = [(add(base, m), level) for m in shifts for base, level in tree]
    squares += [(add(b, m), k) for m in shifts[:-1]]
    cosets = {c for m in shifts for base, level in tree for c in corners(add(base, m), level)}
    cuts = [(c, level) for base, level in squares for c in corners(base, level)]
    taken = [e for base, level in squares for e in edges(base, level)]
    assert len(set(cuts)) == len(cuts) and len(set(taken)) == len(taken)
    return loops(cosets, set(cuts), set(taken)) == 1


def count_connectors(most):
    for s in range(2, most + 1):
        found = trees(s)
        some = sum(bool(connectors(tree, colours(tree))) for tree in found)
        print(f"{s} squares: {len(found)} trees, {some} with a connector", flush=True)


def rows(s):
    index = 3 * s + 1
    kernels = list(lattices(index))
    counts = Counter()
    per_pair = Counter()
    for tree in sorted(trees(s)):
        colour = colours(tree)
        own = connectors(tree, colour)
        if not own:
            continue
        counts["trees with a connector"] += 1
        points = list(colour)
        cuts = {(c, k) for b, k in tree for c in corners(b, k)}
        taken = {e for b, k in tree for e in edges(b, k)}
        repeats = False
        for w in kernels:
            if len({(w[0] * a + w[1] * b + w[2] * c + w[3] * d) % index for a, b, c, d in points}) != index:
                continue
            repeats = True
            counts["pairs"] += 1
            place = {sum(u * v for u, v in zip(x, w)) % index: x for x in points}

            def home(x):  # the coset of the tile in the class of x
                return place[sum(u * v for u, v in zip(x, w)) % index]

            fitting = row = 0
            for b, k, i in own:
                c = corners(b, k)
                others = [c[i + 1], c[(i + 3) % 4]]
                if len({home(x) for x in c}) != 4:
                    continue  # two cosets in one class: it would meet its own translate
                if any((home(x), k) in cuts for x in others):
                    counts["level in use at the other cosets"] += 1
                    continue
                edge_homes = [(home(a), level) for a, level in edges(b, k)]
                if len(set(edge_homes)) != 4 or any(e in taken for e in edge_homes):
                    continue
                fitting += 1
                at = [sub(x, home(x)) for x in others]
                if at[0] == at[1]:
                    row += 1
                    counts["row connectors"] += 1
                    counts["rows with one loop"] += row_is_one_loop(tree, (b, k, i), at[0])
            counts["connectors to the copies"] += fitting
            counts["pairs with a connector"] += fitting > 0
            if fitting:
                per_pair[fitting, row] += 1
        counts["trees that repeat"] += repeats
    for name, value in sorted(counts.items()):
        print(name, value)
    print("pairs by (connectors, row connectors):", sorted(per_pair.items()))


if __name__ == "__main__":
    if sys.argv[1] == "connectors":
        count_connectors(int(sys.argv[2]))
    else:
        rows(int(sys.argv[2]))
