"""Loops of Cay(Z_p x| Z_q; n, c) joined by squares whose effect needs no count of the loops.

The setting and the squares are those of scripts/fair_pq_crystal.py. A square of level k
gives up the edge of c between the levels k and k + 1 at each of its four cosets and takes
four edges of n. What it does to the loops is read off the four edges given up: each lies on
a loop, and a loop that holds two of them passes them in the same direction or in opposite
directions (notes/problems/gillibert-fair-traversal.md, "Joins that need no count").

A *plain* piece is one coset, or a tree of squares: squares put in one by one, each with its
four cosets in four different pieces. Its loop passes the edges of c of a coset all upwards
or all downwards; that is the colour of the coset, and the colour changes along each side of
a square. A square that fits (no edge given up or taken twice) is one of the *sure joins*
when its four cosets, in order around it, lie

    four      in four different pieces;
    two       two opposite ones in a plain piece, with the same colour, and the other two in
              one other piece, of any kind;
    three     two opposite ones in a plain piece, with different colours, or two neighbouring
              ones in a plain piece, with the same colour, and the other two in two other
              pieces, different from each other, of any kind.

Each makes one loop of the loops it meets. The piece made by "four" from plain pieces is
plain; the others are *mixed*: a loop of which nothing more is known.

The rule tried here: always the sure join that involves the smallest piece (then the one that
makes the smallest piece), "four" before the others, and never a second mixed piece. Ties are
broken by the place of the square, in an order that depends on a number; the orders 0, 1, ...
are tried in turn until one ends with a single piece.

Usage:
    python3 scripts/fair_pq_join.py check Q LO HI
        for every prime p = 1 mod Q with LO <= p < HI and every r of order Q (one of r, 1/r):
        the rule with the order 0, and after every join the loops counted on the edges
        themselves; fails if a count differs from what the join says.
    python3 scripts/fair_pq_join.py join Q LO HI [ORDERS]
        the same cases, up to ORDERS orders (40 when left out): the number of pieces left, the
        joins of each kind, the edges of n, and whether they are within the half share
        (pq - 1)/2 and within the bound 2(pq - 1)/(q + 1) of the line.

What it shows:
    check 5 11 200     20 cases, 646 joins, every count as the join says
    join 5 11 1000     80 cases: one piece in 79 (not p = 11, r = 3), with the order 0 in 73
                       and at most 2 orders from p = 300 on
    join 7 29 700      60 cases: one piece in 60, all with the order 0
    join 11 23 700     60 cases: one piece in 60, all with the order 0
    join 13 53 400     30 cases: one piece in 30, all with the order 0
In all 229 the cycle is a tree of squares over all the cosets when p = 1 modulo 3, and two
trees joined by one square of the kind "two" when p = 2 modulo 3: so (p - 1)/3 or (p + 1)/3
squares, four edges of n each, within the bound 2(pq - 1)/(q + 1) of the line. It is a rule
that works where it was tried, not a proof that it always does.
"""

import sys

from fair_pq_crystal import Factor, cases


class Pieces:
    """The pieces of a set of squares put in by sure joins, with the colours of the plain ones."""

    def __init__(self, p, q, r, order=0):
        self.factor = Factor(p, q, r)
        self.p, self.q, self.order = p, q, order
        self.piece = list(range(p))
        self.members = {a: [a] for a in range(p)}
        self.colour = [0] * p
        self.plain = {a: True for a in range(p)}
        self.joins = {"four": 0, "three": 0, "two": 0}

    def kind(self, corners):
        """The kind of sure join of a square with these cosets, or None."""
        piece, colour, plain = self.piece, self.colour, self.plain
        ids = [piece[c] for c in corners]
        different = len(set(ids))
        if different == 4:
            return "four"
        if different == 2 and ids[0] == ids[2] and ids[1] == ids[3]:
            for x in (0, 1):
                if plain[ids[x]] and colour[corners[x]] == colour[corners[x + 2]]:
                    return "two"
        if different == 3:
            for x in range(4):
                y, z = (x + 1) % 4, (x + 2) % 4
                if ids[x] == ids[z] and plain[ids[x]] and colour[corners[x]] != colour[corners[z]]:
                    return "three"
                if ids[x] == ids[y] and plain[ids[x]] and colour[corners[x]] == colour[corners[y]]:
                    return "three"
        return None

    def join(self, square, kind):
        piece, colour, plain, members = self.piece, self.colour, self.plain, self.members
        corners = self.factor.corners(*square)
        self.factor.exchange(*square)
        self.joins[kind] += 1
        ids = list(dict.fromkeys(piece[c] for c in corners))
        largest = max(ids, key=lambda i: len(members[i]))
        stays = kind == "four" and all(plain[i] for i in ids)
        if stays:  # the colours must change along each side of the new square
            wanted = {piece[c]: colour[c] ^ (i & 1) for i, c in enumerate(corners)}
        for i in ids:
            if i == largest:
                continue
            flip = wanted[i] ^ wanted[largest] if stays else 0
            for a in members[i]:
                colour[a] ^= flip
                piece[a] = largest
            members[largest] += members.pop(i)
            del plain[i]
        plain[largest] = stays
        return len(ids) - 1

    def next(self):
        """The sure join the rule takes, as (square, kind), or None."""
        factor, piece, members, plain = self.factor, self.piece, self.members, self.plain
        mixed = sum(not v for v in plain.values())
        best = None
        for b in range(self.p):
            for k in range(self.q):
                corners = factor.corners(b, k)
                ids = {piece[c] for c in corners}
                if len(ids) == 1:
                    continue
                kind = self.kind(corners)
                if kind is None or not factor.fits(b, k):
                    continue
                inside = sum(not plain[i] for i in ids)
                if mixed > inside and not (kind == "four" and inside == 0):
                    continue  # it would make a second mixed piece
                sizes = sorted(len(members[i]) for i in ids)
                tie = (b * 7919 + k * 104729 + self.order * 15485863) % 1000003 if self.order else 0
                key = (kind != "four", sizes[0], sum(sizes), tie)
                if best is None or key < best[0]:
                    best = (key, (b, k), kind)
        return best and best[1:]

    def run(self, check=False):
        loops = self.p
        while len(self.members) > 1 and (found := self.next()):
            loops -= self.join(*found)
            if check:
                assert self.factor.loops() == loops, (self.p, found)
        return len(self.members)


def check(q, lo, hi):
    total = joins = 0
    for p, r in cases(q, lo, hi):
        pieces = Pieces(p, q, r)
        pieces.run(check=True)
        total += 1
        joins += sum(pieces.joins.values())
    print(f"{total} cases, {joins} joins, every count as the join says")


def join(q, lo, hi, orders):
    total = one = first = tree = line = 0
    for p, r in cases(q, lo, hi):
        for order in range(orders):
            pieces = Pieces(p, q, r, order)
            left = pieces.run()
            if left == 1:
                break
        taken = len(pieces.factor.taken)
        total += 1
        if left == 1:
            assert pieces.factor.loops() == 1
            assert taken <= (p * q - 1) // 2
            one += 1
            first += order == 0
            tree += pieces.joins["two"] + pieces.joins["three"] == 0
            line += taken * (q + 1) <= 2 * (p * q - 1)
        print(p, r, "pieces left", left, "orders tried", order + 1, pieces.joins, "edges of n", taken, flush=True)
    print(f"{total} cases: one piece in {one}, with the order 0 in {first}; a tree of squares in {tree}; "
          f"within the bound of the line in {line}")


if __name__ == "__main__":
    mode, q, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if mode == "check":
        check(q, lo, hi)
    else:
        join(q, lo, hi, int(sys.argv[5]) if len(sys.argv) > 5 else 40)
