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
    python3 scripts/fair_pq_join.py cell Q LO HI
        the same cases and the order 0, with the squares that lie inside one cell of K only:
        the cell is made of the points of the crystal reached first from 0, and a square is
        inside when its four cosets are four points of the cell at the corners of a square
        of the crystal. Nothing then has to fit across the fold.
    python3 scripts/fair_pq_join.py tree Q LO HI
        the same cases with p = 1 mod 3: a tree of squares over all the cosets by "four" alone,
        the same rule working from the smallest piece, so fast enough for p in the thousands.
        Each tree is put in the order in which a square has one coset already reached and three
        new ones, tested in that order, and its loops counted.
    python3 scripts/fair_pq_join.py symmetric Q LO HI
        the same cases with p = 1 mod 3: such a tree that the map (a, k) -> (r a, k + 1) leaves
        unchanged. It is given by its squares of level 0, q times fewer.
    python3 scripts/fair_pq_join.py start Q LO HI
        Q = 5, 7, 11 or 13 and p = 2 mod 3, where no tree reaches all the cosets: the rule of
        "tree" with one piece more at the start, the loop START[Q] over 14 cosets, made of five
        squares (a tree of five has 16). It is one word in c and n, the same for all p and r; the
        cases where it is not a loop over 14 cosets are listed.
    python3 scripts/fair_pq_join.py lean Q LO HI > MusicConjectures/Paths/Data/SquareLoopFive.lean
        a loop over all the cosets for every prime p = 1 mod Q with LO <= p < HI, of one of these
        three kinds, as a Lean module (SquareLoopSeven, ... for the other Q), tested by the kernel
        in FairSquaresFive.lean (FairSquaresSeven.lean, ...).

What it shows:
    check 5 11 200     20 cases, 646 joins, every count as the join says
    join 5 11 1000     80 cases: one piece in 79 (not p = 11, r = 3), with the order 0 in 73
                       and at most 2 orders from p = 300 on
    join 7 29 700      60 cases: one piece in 60, all with the order 0
    join 11 23 700     60 cases: one piece in 60, all with the order 0
    join 13 53 400     30 cases: one piece in 30, all with the order 0
    cell 5 200 700     40 cases: less than half of the squares lie inside the cell (1484 of
                       3455 for p = 691), and between 8 and 93 pieces are left, never one
    tree 5 11 5000     160 cases: a tree over all the cosets in 160 (6 s)
    tree 7 29 1500     57 cases: in 57
    tree 11 23 5000    165 cases: in 165
    tree 13 53 5000    156 cases: in 156
    symmetric Q ..     q = 5, 7, 13 up to 5000: 159 of 160 cases, 157 of 159, 154 of 156; q = 11 up to
                       3000: 91 of 95; the ones without all have p < 200
    start Q ..         the ranges of Data/SquareLoop*.lean: one loop in every case, but for q = 11,
                       p = 419, r = 59, where START fails for r and serves for 1/r
In all 229 cases of `join` the cycle is a tree of squares over all the cosets when p = 1 modulo 3, and two
trees joined by one square of the kind "two" when p = 2 modulo 3: so (p - 1)/3 or (p + 1)/3
squares, four edges of n each, within the bound 2(pq - 1)/(q + 1) of the line. It is a rule
that works where it was tried, not a proof that it always does. `cell` shows that the squares
across the fold are needed: at these sizes a cell is mostly edge.
"""

import heapq
import math
import sys
import textwrap
from collections import deque

from fair_pq_arith import elements_of_order, primes_with_q
from fair_pq_crystal import Factor, cases


class Pieces:
    """The pieces of a set of squares put in by sure joins, with the colours of the plain ones."""

    def __init__(self, p, q, r, order=0, allowed=None):
        self.factor = Factor(p, q, r)
        self.p, self.q, self.order, self.allowed = p, q, order, allowed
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
                if len(ids) == 1 or (self.allowed is not None and (b, k) not in self.allowed):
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


def cell_squares(p, q, r):
    """The squares that lie inside one cell of K: the points of the crystal reached first from 0."""
    powers = [pow(r, k, p) for k in range(q)]
    steps = [tuple(int(j == k) for j in range(q)) for k in range(q)]
    steps += [tuple(-v for v in e) for e in steps]

    def reduced(x):  # the crystal is Z^q modulo (1, ..., 1)
        return tuple(v - x[-1] for v in x)

    def residue(x):
        return sum(a * b for a, b in zip(x, powers)) % p

    start = (0,) * q
    cell = {start: 0}
    seen = {0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for e in steps:
            y = reduced(tuple(a + b for a, b in zip(x, e)))
            if residue(y) not in seen:
                seen.add(residue(y))
                cell[y] = residue(y)
                queue.append(y)
    inside = set()
    for x, a in cell.items():
        for k in range(q):
            e, f = steps[k], steps[(k + 1) % q]
            others = [tuple(u + v for u, v in zip(x, e)), tuple(u + v for u, v in zip(x, f)),
                      tuple(u + v + w for u, v, w in zip(x, e, f))]
            if all(reduced(y) in cell for y in others):
                inside.add((a, k))
    return inside


def cell(q, lo, hi):
    total = one = 0
    least = most = None
    for p, r in cases(q, lo, hi):
        inside = cell_squares(p, q, r)
        pieces = Pieces(p, q, r, allowed=inside)
        left = pieces.run()
        total += 1
        one += left == 1
        least = left if least is None else min(least, left)
        most = left if most is None else max(most, left)
        print(p, r, "squares inside", len(inside), "of", p * q, "pieces left", left, flush=True)
    print(f"{total} cases: one piece in {one}; between {least} and {most} pieces left")


# For each q a loop over 14 cosets, from the point (0, 0): the letter c goes one level up, C one
# down, n along the edge of n out of the point, N along the one into it. It gives up the edges of
# c of five squares and has their 20 edges of n. Found by a search through sets of five squares
# that hang together, for one large p; "start" tests it for the others.
START = {
    5: "CCCCncNCCCCNcNCCncNCCCCnccccnnccnCCCnccccnCCncccNCCNccccNCCCCncNNccccN",
    7: ("CCCCCCnccccnCCCCCCncnCCCCCCNccccNCCCCnccccccNCNcnCCCCCCNccccnCCCCCCncNCCCCCCnccccNCC"
        "CCNccccccnCNcN"),
    11: ("CCCCCCCCCCnccccccccnCCCCCCCCCCncnCCCCCCCCCCNccccccccNCCCCCCCCnccccccccccNCNcnCCCCCCC"
        "CCCNccccccccnCCCCCCCCCCncNCCCCCCCCCCnccccccccNCCCCCCCCNccccccccccnCNcN"),
    13: ("CCCCCCCCCCCCncccccccccnCCCCCCCCCCCCnccnCCCCCCCCCCCCNcccccccccNCCCCCCCCCncccccccccccc"
        "NCCNccnCCCCCCCCCCCCNcccccccccnCCCCCCCCCCCCnccNCCCCCCCCCCCCncccccccccNCCCCCCCCCNccccc"
        "cccccccnCCNccN"),
}


def start_loop(p, q, r):
    """The cosets of the loop and the edges (a, k) of c it gives up; None if the word is not a
    closed walk that meets every point of its cosets once."""
    a = k = 0
    points, taken = set(), set()
    for letter in START[q]:
        if (a, k) in points:
            return None
        points.add((a, k))
        if letter == "c":
            taken.add((a, k))
            k = (k + 1) % q
        elif letter == "C":
            k = (k - 1) % q
            taken.add((a, k))
        else:
            a = (a + (1 if letter == "n" else -1) * pow(r, k, p)) % p
    cosets = {a for a, _ in points}
    if (a, k) != (0, 0) or len(points) != q * len(cosets):
        return None
    return cosets, {(a, k) for a in cosets for k in range(q)} - taken


def square_tree(p, q, r, orders=40, start=None):
    """A tree of squares over all the cosets, by the rule above with the sure join "four" only: the
    squares (b, k) in an order in which each has exactly one coset already reached from the
    coset 0. None when the first `orders` orders all fail. The pieces wait in a heap, so that
    only the squares through the smallest one are looked at. With `start`, a loop as given by
    `start_loop`, its cosets are one piece from the outset, and are the ones reached first."""
    factor = Factor(p, q, r)
    first, given = start or ({0}, set())
    for order in range(orders):
        piece, members = list(range(p)), {a: [a] for a in range(p)}
        cut = [[(a, k) in given for k in range(q)] for a in range(p)]
        for a in first - {0}:
            piece[a] = 0
            members[0] += members.pop(a)
        heap = [(len(members[a]), a) for a in members]
        aside, squares = [], []
        while heap and len(members) > 1:
            size, i = heapq.heappop(heap)
            if i not in members or len(members[i]) != size:
                continue
            best = None
            for a in members[i]:
                for b, k in factor.through(a):
                    corners = factor.corners(b, k)
                    if len({piece[c] for c in corners}) < 4 or any(cut[c][k] for c in corners):
                        continue
                    tie = (b * 7919 + k * 104729 + order * 15485863) % 1000003
                    key = (sum(len(members[piece[c]]) for c in corners), tie, b, k)
                    if best is None or key < best:
                        best = key
            if best is None:
                aside.append((size, i))
                continue
            b, k = best[2:]
            corners = factor.corners(b, k)
            ids = [piece[c] for c in corners]
            largest = max(ids, key=lambda j: len(members[j]))
            for c in corners:
                cut[c][k] = True
            for j in ids:
                if j != largest:
                    for a in members[j]:
                        piece[a] = largest
                    members[largest] += members.pop(j)
            squares.append((b, k))
            heapq.heappush(heap, (len(members[largest]), largest))
            while aside:
                heapq.heappush(heap, aside.pop())
        if len(members) == 1:
            break
    else:
        return None
    at = [[] for _ in range(p)]
    for j, square in enumerate(squares):
        for c in factor.corners(*square):
            at[c].append(j)
    reached, placed, queue, rooted = set(first), set(), deque(sorted(first)), []
    while queue:
        for j in at[queue.popleft()]:
            if j not in placed:
                placed.add(j)
                rooted.append(squares[j])
                for c in factor.corners(*squares[j]):
                    if c not in reached:
                        reached.add(c)
                        queue.append(c)
    return rooted


def symmetric_tree(p, q, r, orders=40):
    """The bases b, in an order as in `square_tree`, of the squares of level 0 of a tree of squares over
    all the cosets that the map (a, k) -> (r a, k + 1) leaves unchanged; `images` gives all its
    squares. The rule of `square_tree` on the orbits of the cosets under multiplication by r: the four
    cosets of a square lie in orbits of four different pieces, and no coset is in two squares of
    level 0. None when the first `orders` orders all fail."""
    def corners(b):
        return b, (b + 1) % p, (b + 1 + r) % p, (b + r) % p

    first, orbit = [0] * p, {0: [0]}
    for a in range(1, p):
        if not first[a]:
            orbit[a] = [a * pow(r, i, p) % p for i in range(q)]
            for x in orbit[a]:
                first[x] = a
    for order in range(orders):
        piece, members = {a: a for a in orbit}, {a: [a] for a in orbit}
        heap = [(1, a) for a in orbit]
        used, aside, bases = set(), [], []
        while heap and len(members) > 1:
            size, i = heapq.heappop(heap)
            if i not in members or len(members[i]) != size:
                continue
            best = None
            for o in members[i]:
                for a in orbit[o]:
                    for shift in (0, 1, 1 + r, r):
                        b = (a - shift) % p
                        ids = {piece[first[c]] for c in corners(b)}
                        if len(ids) < 4 or not used.isdisjoint(corners(b)):
                            continue
                        tie = (b * 7919 + order * 15485863) % 1000003
                        key = (sum(len(members[j]) for j in ids), tie, b)
                        if best is None or key < best:
                            best = key
            if best is None:
                aside.append((size, i))
                continue
            b = best[2]
            ids = [piece[first[c]] for c in corners(b)]
            largest = max(ids, key=lambda j: len(members[j]))
            used.update(corners(b))
            for j in ids:
                if j != largest:
                    for a in members[j]:
                        piece[a] = largest
                    members[largest] += members.pop(j)
            bases.append(b)
            heapq.heappush(heap, (len(members[largest]), largest))
            while aside:
                heapq.heappush(heap, aside.pop())
        if len(members) == 1:
            break
    else:
        return None
    at = {a: [] for a in orbit}
    for b in bases:
        for c in corners(b):
            at[first[c]].append(b)
    reached, placed, queue, rooted = {0}, set(), deque([0]), []
    while queue:
        for b in at[queue.popleft()]:
            if b not in placed:
                placed.add(b)
                rooted.append(b)
                for c in corners(b):
                    if first[c] not in reached:
                        reached.add(first[c])
                        queue.append(first[c])
    return rooted


def images(p, q, r, bases):
    """The squares (b r^i, i) made from squares (b, 0) by the map (a, k) -> (r a, k + 1)."""
    return [(b * pow(r, i, p) % p, i) for b in bases for i in range(q)]


def is_square_tree(p, q, r, rooted):
    """The test the Lean kernel makes: each square has one coset already reached, whose edge of c
    at that level is not given up, and three new ones; and all the cosets are reached."""
    factor = Factor(p, q, r)
    reached = {0}
    for b, k in rooted:
        corners = factor.corners(b, k)
        old = [c for c in corners if c in reached]
        if len(set(corners)) != 4 or len(old) != 1 or factor.cut[old[0]][k]:
            return False
        factor.exchange(b, k)
        reached.update(corners)
    return len(reached) == p and factor.loops() == 1


def tree(q, lo, hi, symmetric=False):
    total = one = 0
    for p, r in cases(q, lo, hi):
        if p % 3 != 1:
            continue
        rooted = symmetric_tree(p, q, r) if symmetric else square_tree(p, q, r)
        total += 1
        if rooted is None:
            print(p, r, "no tree found", flush=True)
            continue
        if symmetric:
            rooted = images(p, q, r, rooted)
        assert is_square_tree(p, q, r, rooted) and 3 * len(rooted) + 1 == p
        one += 1
    print(f"{total} cases with p = 1 mod 3: a tree of squares over all the cosets in {one}")


def is_grown(p, q, r, start, rooted):
    """The test the Lean kernel makes from a loop: as in `is_square_tree`, with its cosets reached
    and its edges given up at the outset."""
    factor = Factor(p, q, r)
    reached, given = set(start[0]), set(start[1])
    for b, k in rooted:
        corners = factor.corners(b, k)
        old = [c for c in corners if c in reached]
        if len(set(corners)) != 4 or len(old) != 1 or (old[0], k) in given:
            return False
        given.update((c, k) for c in corners)
        reached.update(corners)
    return len(reached) == p


def from_start(q, lo, hi):
    total = one = 0
    for p, r in cases(q, lo, hi):
        if p % 3 != 2:
            continue
        total += 1
        begin = start_loop(p, q, r)
        good = begin and len(begin[0]) == 14
        rooted = square_tree(p, q, r, start=begin) if good else None
        if rooted is None:
            print(p, r, "no way found" if good else "START is not a loop over 14 cosets")
            continue
        assert is_grown(p, q, r, begin, rooted) and 3 * len(rooted) + 14 == p
        one += 1
    print(f"{total} cases with p = 2 mod 3: one loop over all the cosets in {one}")


HEADER = """module

public import Mathlib.Data.Nat.Notation

/-!
# Loops made of squares over all the cosets for `q = {q}`, as data

Printed by `scripts/fair_pq_join.py lean {q} {lo} {hi}` (each loop found and tested there first);
tested by the kernel in `MusicConjectures.Paths.FairSquares{name}`. The entry `(p, A)` is for the
prime `p`: `A` has a pair `(r, T)` for each residue `r` of order `{q}` modulo `p`, one of `r`,
`1/r`. `T` lists squares in an order in which each has one coset already reached and three new ones.

* `p` is `1` modulo `3`: a tree of squares from the coset `0`. `T` has only the bases `b` of its
  squares of level `0`; the others are their images under `(a, k) ↦ (r a, k + 1)`
  (`FairOrderPQ.symTreeOk`).{plain}
* `p` is `2` modulo `3`: the squares put on the loop of the word `start`, which has 14 cosets, each
  as `b q + k` for level `k` and base `b` (`FairOrderPQ.grownOk`).

A number of `T` holds several of these, each plus `1`, as its digits in base `p + 1` for the first
kind and `p q + 1` for the second, the last first (`FairOrderPQ.unpack`).

Ours (no source): the word and the tables.
-/

@[expose] public section

namespace SquareLoop{name}

/-- The word of the starting loop: `0` is one level up, `1` one level down, `2` along the
edge of `n` out of the point, `3` along the one into it. -/
def start : List ℕ := [
  {start}]
"""
NAMES = {5: "Five", 7: "Seven", 11: "Eleven", 13: "Thirteen"}


def pack(digits, base):
    """Numbers of at most 84 hexadecimal digits and 64 digits in the base, as in the Lean `unpack`."""
    per = min(64, int(4 * 84 / math.log2(base)))
    numbers = []
    for j in range(0, len(digits), per):
        t = 0
        for d in reversed(digits[j:j + per]):
            t = t * base + d + 1
        numbers.append(f"      {t:#x}")
    return ",\n".join(numbers)


def lean(q, lo, hi, share=12):
    """The Lean module: the primes in groups of `share`, one list for each group."""
    primes = primes_with_q(q, lo, hi)
    entries, plain = [], []
    for p in primes:
        r1 = elements_of_order(p, q)[0]
        loops = []
        for i in range(1, (q + 1) // 2):
            r = pow(r1, i, p)
            if p % 3 == 2:
                begin = start_loop(p, q, r)
                if begin is None or len(begin[0]) != 14:
                    r = pow(r, -1, p)
                    begin = start_loop(p, q, r)
                rooted = square_tree(p, q, r, start=begin)
                assert len(begin[0]) == 14 and is_grown(p, q, r, begin, rooted), (p, r)
                numbers = pack([b * q + k for b, k in rooted], p * q + 1)
            else:
                bases = symmetric_tree(p, q, r)
                if bases is None:
                    plain.append(f"`({p}, {r})`")
                    rooted = square_tree(p, q, r)
                    numbers = pack([b * q + k for b, k in rooted], p * q + 1)
                else:
                    rooted = images(p, q, r, bases)
                    numbers = pack(bases, p + 1)
                assert is_square_tree(p, q, r, rooted), (p, r)
            loops.append(f"    ({r}, [\n{numbers}])")
        entries.append(f"  ({p}, [\n" + ",\n".join(loops) + "])")
    letters = ", ".join(str("cCnN".index(x)) for x in START[q])
    note = ("" if not plain else "\n  No such tree was found for `(p, r)` = " + ", ".join(plain)
            + ": there `T` has all the squares, as\n  below (`FairOrderPQ.treeOk`).")
    print(HEADER.format(q=q, lo=lo, hi=hi, name=NAMES[q], plain=note,
                        start="\n  ".join(textwrap.wrap(letters, 94))))
    for g in range(0, len(primes), share):
        print(f"/-- The primes from {primes[g]} to {primes[g:g + share][-1]}. -/")
        print(f"def loops{g // share + 1} : List (ℕ × List (ℕ × List ℕ)) := [\n"
              + ",\n".join(entries[g:g + share]) + "]\n")
    print(f"end SquareLoop{NAMES[q]}")


if __name__ == "__main__":
    mode, q, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if mode == "check":
        check(q, lo, hi)
    elif mode == "cell":
        cell(q, lo, hi)
    elif mode in ("tree", "symmetric"):
        tree(q, lo, hi, mode == "symmetric")
    elif mode == "start":
        from_start(q, lo, hi)
    elif mode == "lean":
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
        lean(q, lo, hi)
    else:
        join(q, lo, hi, int(sys.argv[5]) if len(sys.argv) > 5 else 40)
