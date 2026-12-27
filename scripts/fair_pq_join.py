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
    python3 scripts/fair_pq_join.py lean Q LO HI > MusicConjectures/Paths/Data/SquareTreeData.lean
        these trees as a Lean module, tested again by the kernel in FairSquaresFive.lean.
    python3 scripts/fair_pq_join.py start LO HI
        q = 5 and p = 2 mod 3, where no tree reaches all the cosets: the same rule with one piece
        more at the start, the loop START over 14 cosets, made of five squares (a tree of five
        has 16). It is one word in c and n, the same for all p and r; the cases where it is not
        a loop over 14 cosets are listed.
    python3 scripts/fair_pq_join.py leanstart LO HI > MusicConjectures/Paths/Data/SquareStartData.lean
        what is put on START, as a Lean module, tested by the kernel in FairSquaresFiveAll.lean.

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


# A loop over 14 cosets for q = 5, from the point (0, 0): the letter c goes one level up, C one
# down, n along the edge of n out of the point, N along the one into it. It gives up the edges of
# c of five squares and has their 20 edges of n. Found by a search through the sets of five
# squares that hang together, for one large p; "start" tests it for the others.
START = "CCCCncNCCCCNcNCCncNCCCCnccccnnccnCCCnccccnCCncccNCCNccccNCCCCncNNccccN"


def start_loop(p, r, word=START, q=5):
    """The cosets of the loop and the edges (a, k) of c it gives up; None if the word is not a
    closed walk that meets every point of its cosets once."""
    a = k = 0
    points, taken = set(), set()
    for letter in word:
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


def tree(q, lo, hi):
    total = one = 0
    for p, r in cases(q, lo, hi):
        if p % 3 != 1:
            continue
        rooted = square_tree(p, q, r)
        total += 1
        if rooted is None:
            print(p, r, "no tree found", flush=True)
            continue
        assert is_square_tree(p, q, r, rooted) and 3 * len(rooted) + 1 == p
        one += 1
    print(f"{total} cases with p = 1 mod 3: a tree of squares over all the cosets in {one}")


HEADER = """module

public import Mathlib.Data.Nat.Notation

/-!
# Trees of squares over all the cosets, as data

Printed by `scripts/fair_pq_join.py lean {q} {lo} {hi}` (each tree found and tested there first);
tested by the kernel in `MusicConjectures.Paths.FairSquaresFive`. The entry `(p, A)` is for the
prime `p`, with `q = {q}`: `A` has a pair `(r, T)` for each residue `r` of order `{q}` modulo `p`,
one of `r`, `1/r`. `T` lists the squares in an order in which each has one coset already reached and
three new ones; a number of `T` holds several squares, `b q + k + 1` for the one of level `k` and
base `b`, as its digits in base `p q + 1`, the last first (`FairOrderPQ.unpack`).

Ours (no source): the tables.
-/

@[expose] public section

namespace SquareTreeData
"""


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


def from_start(lo, hi):
    total = one = 0
    for p, r in cases(5, lo, hi):
        if p % 3 != 2:
            continue
        total += 1
        begin = start_loop(p, r)
        rooted = begin and square_tree(p, 5, r, start=begin)
        if not rooted:
            print(p, r, "START is not a loop over 14 cosets" if begin is None else "no way found")
            continue
        assert is_grown(p, 5, r, begin, rooted) and 3 * len(rooted) + 14 == p
        one += 1
    print(f"{total} cases with p = 2 mod 3: one loop over all the cosets in {one}")


START_HEADER = """module

public import Mathlib.Data.Nat.Notation

/-!
# Squares put on the starting loop, as data

Printed by `scripts/fair_pq_join.py leanstart {lo} {hi}` (each list found and tested there first);
tested by the kernel in `MusicConjectures.Paths.FairSquaresFiveAll`. The entry `(p, A)` is for the
prime `p`, `2` modulo `3`, with `q = 5`: `A` has a pair `(r, T)` for each residue `r` of order `5`
modulo `p`, one of `r`, `1/r`. `T` lists the squares put one by one on the loop of the word `start`,
which has 14 cosets, each square with one coset already reached and three new ones; the
numbers of `T` are read as in `Data/SquareTreeData.lean`.

Ours (no source): the word and the tables.
-/

@[expose] public section

namespace SquareStartData
"""


def lean(q, lo, hi, share=12, begin=False):
    """The Lean module: the primes in groups of `share`, one list for each group. With `begin`, the
    primes that are 2 modulo 3 and the squares put on START."""
    primes = [p for p in primes_with_q(q, lo, hi) if p % 3 == (2 if begin else 1)]
    print((START_HEADER if begin else HEADER).format(q=q, lo=lo, hi=hi))
    if begin:
        letters = ", ".join(str("cCnN".index(x)) for x in START)
        print("/-- The word of the starting loop: `0` is one level up, `1` one level down, `2` along the\n"
              "edge of `n` out of the point, `3` along the one into it. -/")
        print("def start : List ℕ := [\n  " + "\n  ".join(textwrap.wrap(letters, 94)) + "]\n")
    for g in range(0, len(primes), share):
        group = primes[g:g + share]
        entries = []
        for p in group:
            r1 = elements_of_order(p, q)[0]
            base = p * q + 1
            per = min(64, int(4 * 84 / math.log2(base)))
            trees = []
            for i in range(1, (q + 1) // 2):
                r = pow(r1, i, p)
                first = start_loop(p, r) if begin else None
                rooted = square_tree(p, q, r, start=first)
                assert rooted is not None, (p, r)
                assert is_grown(p, q, r, first, rooted) if begin else is_square_tree(p, q, r, rooted)
                numbers = []
                for j in range(0, len(rooted), per):
                    t = 0
                    for b, k in reversed(rooted[j:j + per]):
                        t = t * base + b * q + k + 1
                    numbers.append(f"      {t:#x}")
                trees.append(f"    ({r}, [\n" + ",\n".join(numbers) + "])")
            entries.append(f"  ({p}, [\n" + ",\n".join(trees) + "])")
        what, name = ("Squares put on the starting loop", "grown") if begin else ("Trees of squares", "trees")
        print(f"/-- {what} for the primes from {group[0]} to {group[-1]}. -/")
        print(f"def {name}{g // share + 1} : List (ℕ × List (ℕ × List ℕ)) := [\n" + ",\n".join(entries) + "]\n")
    print("end SquareStartData" if begin else "end SquareTreeData")


if __name__ == "__main__":
    if sys.argv[1] == "start":
        from_start(int(sys.argv[2]), int(sys.argv[3]))
        sys.exit()
    if sys.argv[1] == "leanstart":
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
        lean(5, int(sys.argv[2]), int(sys.argv[3]), begin=True)
        sys.exit()
    mode, q, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if mode == "check":
        check(q, lo, hi)
    elif mode == "cell":
        cell(q, lo, hi)
    elif mode == "tree":
        tree(q, lo, hi)
    elif mode == "lean":
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
        lean(q, lo, hi)
    else:
        join(q, lo, hi, int(sys.argv[5]) if len(sys.argv) > 5 else 40)
