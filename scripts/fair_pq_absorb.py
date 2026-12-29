"""Pieces of squares in the crystal that take in one more coset, for Cay(Z_p x| Z_q; n, c).

The crystal is that of scripts/fair_pq_crystal.py: the points are those of A = Z^q/(1, ..., 1),
written here with q - 1 coordinates (the last direction is minus the sum of the others), and a
square of level k and base b has the corners b, b + e_k, b + e_k + e_(k+1), b + e_(k+1). A
*piece* is a set of squares that can be exchanged together and hang together; it has *one loop*
when the edges of c kept and the edges of n taken on its cosets form one cycle
(scripts/fair_pq_surface.py, and "A surface whose boundary is the loops" in
notes/problems/gillibert-fair-traversal.md).

A coset left out can be taken in where the squares around it can be laid again: an *absorber*
is a pair of pieces with one loop each, one on a set V of cosets and one on V with one more
coset. Whatever is joined to V at single cosets stays one loop when the first piece is
replaced by the second, as long as the edges it uses are free in both.

Usage:
    python3 scripts/fair_pq_absorb.py pairs Q S
        every piece of at most S squares, up to translation; the sets of cosets that carry a
        piece with one loop; the pairs (V, V with one more coset) among them.
    python3 scripts/fair_pq_absorb.py trees Q S TRIALS [SEED]
        TRIALS trees of S squares drawn at random; for every coset that is the fourth corner
        of a square with three corners in the tree, whether squares on the cosets of the tree
        and that coset, at most S + 3 of them, have one loop.
    python3 scripts/fair_pq_absorb.py use Q LO HI [SEED]
        for every prime p = 1 mod Q with LO <= p < HI and every r of order Q (one of r, 1/r):
        the first absorber of `pairs Q 4` is put in Z/p, squares are added at random around
        its first piece, each meeting what is there in one coset and none the extra coset,
        and the first piece is then replaced by the second.

What it shows:
    pairs 5 3          120 and 4510 pieces of 2 and 3 squares; no absorber
    pairs 5 4          204170 pieces of 4 squares; 460 absorbers, each a twisted band of 4
                       squares on 12 cosets that becomes a tree of 4 squares on 13 (1 minute)
    trees 5 4 2000     10129 cosets next to the trees, 54 taken in (by 5 squares), in 51 trees
    trees 5 5 1000     7147 cosets, 71 taken in (by 6 squares), in 65 trees
    trees 5 6 500      4662 cosets, 69 taken in (by 7 squares), in 63 trees
    use 5 100 1000     70 cases; the squares of the second piece were free in 38, and what is
                       covered, with the extra coset, is then one loop in all 38
"""

import itertools
import random
import sys

from fair_pq_crystal import Factor, cases


class Crystal:
    def __init__(self, q):
        self.q, d = q, q - 1
        self.e = [tuple(int(i == k) for i in range(d)) for k in range(d)] + [(-1,) * d]
        self.zero = (0,) * d

    @staticmethod
    def add(x, y):
        return tuple(a + b for a, b in zip(x, y))

    @staticmethod
    def sub(x, y):
        return tuple(a - b for a, b in zip(x, y))

    def corners(self, b, k):
        x, y = self.e[k], self.e[(k + 1) % self.q]
        return [b, self.add(b, x), self.add(self.add(b, x), y), self.add(b, y)]

    def through(self, a):
        for k in range(self.q):
            x, y = self.e[k], self.e[(k + 1) % self.q]
            for off in (self.zero, x, y, self.add(x, y)):
                yield self.sub(a, off), k

    def cosets(self, squares):
        return frozenset(x for b, k in squares for x in self.corners(b, k))

    def loops(self, squares):
        """The number of loops on the cosets of the squares; None when they do not fit."""
        q = self.q
        cut, taken = set(), set()
        for b, k in squares:
            c, up = self.corners(b, k), (k + 1) % q
            for x in c:
                if (x, k) in cut:
                    return None
                cut.add((x, k))
            for edge in ((c[0], k), (c[3], k), (c[1], up), (c[0], up)):
                if edge in taken:
                    return None
                taken.add(edge)
        near = {(x, k): [] for x in self.cosets(squares) for k in range(q)}
        for x, k in near:
            if (x, k) not in cut:
                near[(x, k)].append((x, (k + 1) % q))
                near[(x, (k + 1) % q)].append((x, k))
        for x, k in taken:
            y = self.add(x, self.e[k])
            near[(x, k)].append((y, k))
            near[(y, k)].append((x, k))
        assert all(len(v) == 2 for v in near.values())
        seen, count = set(), 0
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

    def shifted(self, points):
        least = min(points)
        return frozenset(self.sub(x, least) for x in points)


def absorbers(q, most, show=print):
    """The pairs (piece with one more coset, that coset, piece without it, its shift)."""
    cr = Crystal(q)

    def canon(squares):
        least = min(b for b, _ in squares)
        return frozenset((cr.sub(b, least), k) for b, k in squares)

    level = {frozenset([(cr.zero, k)]) for k in range(q)}
    one = {}
    for size in range(1, most + 1):
        if size > 1:
            wider = set()
            for piece in level:
                for a in cr.cosets(piece):
                    for square in cr.through(a):
                        if square in piece:
                            continue
                        new = canon(list(piece) + [square])
                        if new not in wider and cr.loops(list(new)) is not None:
                            wider.add(new)
            level = wider
            show(f"pieces of {size} squares: {len(level)}")
        for piece in level:
            if cr.loops(list(piece)) == 1:
                least = min(cr.cosets(piece))
                moved = frozenset((cr.sub(b, least), k) for b, k in piece)
                one.setdefault(cr.cosets(moved), moved)
    found = []
    for points, piece in sorted(one.items(), key=lambda item: sorted(item[0])):
        for x in sorted(points):
            rest = points - {x}
            if cr.shifted(rest) in one:
                found.append((piece, x, one[cr.shifted(rest)], min(rest)))
    return found


def pairs(q, most):
    found = absorbers(q, most)
    print(f"q = {q}, at most {most} squares: {len(found)} absorbers")
    for piece, x, small, shift in found[:1]:
        print("  with the coset", x, ":", sorted(piece))
        print("  without it, moved by", shift, ":", sorted(small))


def trees(q, size, trials, seed):
    cr = Crystal(q)
    random.seed(seed)
    near = taken_in = with_one = 0
    used = {}
    for _ in range(trials):
        tree = [(cr.zero, random.randrange(q))]
        while len(tree) < size:
            a = random.choice(sorted(cr.cosets(tree)))
            square = random.choice(list(cr.through(a)))
            if square in tree or len(cr.cosets([square]) & cr.cosets(tree)) != 1:
                continue
            if cr.loops(tree + [square]) is not None:
                tree.append(square)
        points = cr.cosets(tree)
        extra = set()
        for a in points:
            for square in cr.through(a):
                out = [c for c in cr.corners(*square) if c not in points]
                if len(out) == 1:
                    extra.add(out[0])
        any_taken = False
        for x in sorted(extra):
            near += 1
            wider = points | {x}
            inside = sorted({s for a in wider for s in cr.through(a)
                             if all(c in wider for c in cr.corners(*s))})
            for n in range(size, min(len(inside), size + 3) + 1):
                if any(cr.cosets(choice) == wider and cr.loops(list(choice)) == 1
                       for choice in itertools.combinations(inside, n)):
                    taken_in += 1
                    used[n] = used.get(n, 0) + 1
                    any_taken = True
                    break
        with_one += any_taken
    print(f"q = {q}: {trials} trees of {size} squares, {near} cosets next to them, {taken_in} "
          f"taken in, in {with_one} trees; squares used: {used}")


def use(q, lo, hi, seed):
    piece, x, small, shift = absorbers(q, 4, show=lambda *_: None)[0]
    cr = Crystal(q)
    small = [(cr.add(b, shift), k) for b, k in small]
    assert cr.cosets(small) == cr.cosets(piece) - {x}
    random.seed(seed)
    total = free = one = 0
    for p, r in cases(q, lo, hi):
        f = Factor(p, q, r)

        def fold(point):
            return sum(a * f.powers[k] for k, a in enumerate(point)) % p

        first = [(fold(b), k) for b, k in small]
        second = [(fold(b), k) for b, k in piece]
        inside = {c for b, k in first for c in f.corners(b, k)}
        if len(inside) != len(cr.cosets(small)) or fold(x) in inside:
            continue
        total += 1
        for b, k in first:
            f.exchange(b, k)
        for _ in range(3 * p):
            b, k = random.choice(list(f.through(random.choice(sorted(inside)))))
            corners = set(f.corners(b, k))
            if len(corners & inside) != 1 or fold(x) in corners or not f.fits(b, k):
                continue
            f.exchange(b, k)
            inside |= corners
        assert f.loops() == p - len(inside) + 1
        for b, k in first:
            f.exchange(b, k, on=False)
        if all(f.fits(b, k) for b, k in second) and len(
                {e for b, k in second for e in f.edges(b, k)}) == 4 * len(second):
            free += 1
            for b, k in second:
                f.exchange(b, k)
            one += f.loops() == p - len(inside)
    print(f"q = {q}, {lo} <= p < {hi}: {total} cases; the second piece could be put in {free}, "
          f"and all that is covered, with the extra coset, is one loop in {one}")


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    args = [int(a) for a in sys.argv[2:]]
    if mode == "pairs" and len(args) == 2:
        pairs(*args)
    elif mode == "trees" and len(args) in (3, 4):
        trees(args[0], args[1], args[2], args[3] if len(args) == 4 else 1)
    elif mode == "use" and len(args) in (3, 4):
        use(args[0], args[1], args[2], args[3] if len(args) == 4 else 1)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
