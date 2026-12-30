"""Order pq, the set {n, c}: loops of squares as maps with one face; two tests.

The setting and the squares are those of scripts/fair_pq_crystal.py and of the note
(notes/problems/gillibert-fair-traversal.md, "Maps with one face"). A piece is *coloured* when
its loop passes the edges of c of each of its cosets all upwards or all downwards (the colour of
the coset) and the colours change along each side of each of its squares. Two joins keep this,
and need only the pieces and the colours of the four cosets c0, c1, c2, c3 of the square:

    four    the four cosets in four different coloured pieces;
    two     c0 and c2 in one coloured piece, with the same colour, and c1 and c3 in another,
            with the same colour.

`colours` builds loops with these two joins alone, the pieces and colours kept as a forest of
parents with one bit each, and no loop followed: first every coset still alone takes a join
"four", the one that makes the smallest piece; then every square that is one of the two joins is
put in, "two" before "four", until none is left. At the end the loops are counted once from the
edges, and the count must be the number of pieces. With `pieces`, pieces of 16 cosets are laid
first, in columns: the square of level 0 at b + r^2 and the squares of level 2 at b, b + 1 + r,
b + 1 + r^2 and b + r + r^2. In the crystal their shifts by 2 in each of the directions 1, r,
r^2, r^3 are disjoint and cover it, and the square of level 0 at b + 2 r^2 is a join "two" of
the piece of b and the piece of b + 2 r^2.

`exchange` asks whether the sets of squares that fit and give one loop over all the cosets obey
the exchange rule of delta-matroids: for two such sets F and G and a square e in one of them
only, some square f in one of them only (f = e allowed) makes F with e and f each put in or
taken out such a set again. It lists the sets of SIZE squares and tries PAIRS pairs of them.

Usage:
    python3 scripts/fair_pq_maps.py colours Q LO HI STEP [pieces]
        every STEP-th case (p, r), p = 1 mod Q prime with LO <= p < HI, r of order Q, two runs
        each.
    python3 scripts/fair_pq_maps.py exchange P Q R SIZE PAIRS

What it shows (nothing here is a proof):
    colours 5 400 1500 6           14 runs: no coset left alone; between 4 and 22 loops at the
                                   end, never one; 6 joins "two" in all
    colours 5 400 1500 6 pieces    14 runs: the pieces laid cover 0.48 to 0.82 of the cosets;
                                   14 cosets left alone; between 4 and 15 loops at the end;
                                   139 joins "two"
    colours 7 400 1500 6           10 runs: between 4 and 16 loops; 2 joins "two"
    colours 17 400 1500 2          12 runs: between 3 and 11 loops; 5 joins "two"
    exchange 11 5 3 4 3000         4180 sets of 4 squares with one loop; the rule fails 17584
                                   of the 22320 times it is asked
In every run of `colours` the count at the end is the number of pieces.
"""

import random
import sys
from collections import Counter

from fair_pq_order import Loops, cases, corners


class Coloured:
    """Coloured pieces: for every coset its piece and its colour, as a forest of parents."""

    def __init__(self, p, q, r):
        self.loops = Loops(p, q, r)
        self.p, self.q, self.powers = p, q, self.loops.powers
        self.parent = list(range(p))
        self.flip = [0] * p  # the colour against the parent
        self.size = [1] * p
        self.joins = Counter()

    def find(self, x):
        path = []
        while self.parent[x] != x:
            path.append(x)
            x = self.parent[x]
        colour = 0
        for y in reversed(path):
            colour ^= self.flip[y]
            self.parent[y], self.flip[y] = x, colour
        return x

    def colour(self, x):
        self.find(x)
        return self.flip[x]

    def unite(self, x, y, differ):
        a, b = self.find(x), self.find(y)
        if a == b:
            return
        bit = self.colour(x) ^ self.colour(y) ^ differ
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b], self.flip[b] = a, bit
        self.size[a] += self.size[b]

    def kind(self, c):
        ids = [self.find(x) for x in c]
        if len(set(ids)) == 4:
            return "four"
        if (len(set(ids)) == 2 and ids[0] == ids[2] and ids[1] == ids[3]
                and self.colour(c[0]) == self.colour(c[2]) and self.colour(c[1]) == self.colour(c[3])):
            return "two"
        return None

    def join(self, level, c, kind):
        self.loops.exchange(level, c)
        self.unite(c[0], c[1], 1)
        if kind == "four":
            self.unite(c[0], c[2], 0)
            self.unite(c[0], c[3], 1)
        self.joins[kind] += 1

    def through(self, x):
        for k in range(self.q):
            a, b = self.powers[k], self.powers[(k + 1) % self.q]
            for base in (x, (x - a) % self.p, (x - a - b) % self.p, (x - b) % self.p):
                yield k, corners(self.p, self.powers, base, k)


def colours(p, q, r, seed, with_pieces):
    """The share of the cosets in the pieces laid, the cosets left alone, the loops, the joins."""
    rng = random.Random(seed)
    state = Coloured(p, q, r)
    powers, loops = state.powers, state.loops
    laid = [False] * p
    if with_pieces:
        one, r1, r2 = powers[0], powers[1], powers[2]
        starts = list(range(p))
        rng.shuffle(starts)
        for b in starts:
            while True:
                bases = [(2, b), (2, (b + one + r1) % p), (2, (b + one + r2) % p),
                         (2, (b + r1 + r2) % p), (0, (b + r2) % p)]
                squares = [(k, corners(p, powers, base, k)) for k, base in bases]
                cosets = {x for _, c in squares for x in c}
                if len(cosets) != 16 or any(laid[x] for x in cosets):
                    break
                if not all(loops.fits(k, c) for k, c in squares):
                    break
                for k, c in squares:
                    assert state.kind(c) == "four"
                    state.join(k, c, "four")
                for x in cosets:
                    laid[x] = True
                b = (b + 2 * r2) % p
    order = list(range(p))
    rng.shuffle(order)
    for x in order:
        if state.size[state.find(x)] > 1:
            continue
        best = None
        for k, c in state.through(x):
            if loops.fits(k, c) and state.kind(c) == "four":
                key = (sum(state.size[state.find(y)] for y in c), rng.random())
                if best is None or key < best[0]:
                    best = (key, k, c)
        if best:
            state.join(best[1], best[2], "four")
    alone = sum(state.size[state.find(x)] == 1 for x in range(p))
    squares = [(b, k) for b in range(p) for k in range(q)]
    changed = True
    while changed:
        changed = False
        rng.shuffle(squares)
        for wanted in ("two", "four"):
            for b, k in squares:
                c = corners(p, powers, b, k)
                if state.kind(c) == wanted and loops.fits(k, c):
                    state.join(k, c, wanted)
                    changed = True
    pieces = len({state.find(x) for x in range(p)})
    seen, counted = set(), 0
    for start in range(p * q):
        if start not in seen:
            counted += 1
            seen.update(loops.places(start))
    assert counted == pieces, (p, r, counted, pieces)
    return sum(laid) / p, alone, counted, state.joins


def exchange(p, q, r, size, pairs):
    powers = [pow(r, k, p) for k in range(q)]
    squares = [(b, k) for k in range(q) for b in range(p)]
    given, taken = [], []
    for b, k in squares:
        c = corners(p, powers, b, k)
        given.append(sum(1 << (x * q + k) for x in c))
        taken.append(sum(1 << (x * q + level % q) for x, level in
                         ((c[0], k), (c[3], k), (c[1], k + 1), (c[0], k + 1))))

    def one_loop(chosen):
        loops = Loops(p, q, r)
        for i in chosen:
            b, k = squares[i]
            loops.exchange(k, corners(p, powers, b, k))
        return len(loops.places(0)) == p * q

    known = {}

    def good(chosen):
        chosen = frozenset(chosen)
        if chosen not in known:
            cut = took = 0
            fits = True
            for i in chosen:
                if cut & given[i] or took & taken[i]:
                    fits = False
                    break
                cut |= given[i]
                took |= taken[i]
            known[chosen] = fits and one_loop(chosen)
        return known[chosen]

    found = []

    def grow(chosen, first, cut, took):
        if len(chosen) == size:
            if one_loop(chosen):
                found.append(frozenset(chosen))
            return
        for i in range(first, len(squares)):
            if not (cut & given[i] or took & taken[i]):
                grow(chosen + [i], i + 1, cut | given[i], took | taken[i])

    grow([], 0, 0, 0)
    rng = random.Random(1)
    asked = failed = 0
    for _ in range(pairs):
        f, g = rng.choice(found), rng.choice(found)
        for e in f ^ g:
            asked += 1
            failed += not any(good(f ^ {e, other}) for other in f ^ g)
    print(f"p = {p}, q = {q}, r = {r}: {len(found)} sets of {size} squares with one loop; "
          f"the exchange rule fails {failed} of the {asked} times it is asked")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    if sys.argv[1] == "exchange":
        exchange(*map(int, sys.argv[2:7]))
        return
    q, lo, hi, step = map(int, sys.argv[2:6])
    with_pieces = len(sys.argv) > 6
    runs, shares, ends, alone, joins = 0, [], [], 0, Counter()
    for p, r in cases(q, lo, hi)[::step]:
        for seed in (1, 2):
            share, left, loops, made = colours(p, q, r, seed, with_pieces)
            runs += 1
            shares.append(share)
            ends.append(loops)
            alone += left
            joins += made
    print(f"q = {q}, {runs} runs: {alone} cosets left alone; between {min(ends)} and {max(ends)} "
          f"loops at the end, one in {ends.count(1)}; joins: {dict(joins)}"
          + (f"; the pieces laid cover {min(shares):.2f} to {max(shares):.2f} of the cosets"
             if with_pieces else ""))


if __name__ == "__main__":
    main()
