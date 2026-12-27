# /// script
# requires-python = ">=3.10"
# ///
"""Two steps equal to their own opposite, in groups of 4 n elements with n even: which exchanges are enough?

Kept as a record: MusicConjectures/Paths/SquareBundleAll.lean now settles every group with two such steps. The Lean files
FibreCorner, FibreDirect, FibreEven, FibreSquare, FibreOpposite, FibreStairs, OwnOppositeLayers, OwnPattern and OwnSheets
that this family of scripts names are in the git history only.

K is 0, a, b, a + b. The quotient by K has four neighbours and splits into two Hamilton cycles C0, C1. Each lifts to
the group and closes after n fibres with a shift in K, written 0, 1 (a), 2 (b) or 3 (a + b). FibreOdd.lean joins
the lifts by n - 1 switches along the fibres when n is odd. For n even this script exchanges first the four edges of
one square z, z + s, z + s + r, z + r whose edges alternate between C0 and C1, then draws switches at random: a run
on one tour, one to three switches on the other.

A square is `par` for a tour when its two edges there point the same way, with the direction of each lift reversed
when its place in K is a or b, and `anti` otherwise. The two digits after it compare the lifts (0 same, 1 differ by
a or b, 2 differ by a + b).

`python scripts/alspach_fibre_squares.py shifts 60` samples for 60 seconds the pairs of shifts, for each choice.
`python scripts/alspach_fibre_squares.py search 60` samples the choices with both shifts a + b, and tells for which
kinds of squares three tours are found.

A sample by random search, not proof. "not found" means only that the search stopped.
"""
import random
import sys
import time
from collections import Counter
from itertools import product

FIBRE = range(4)


def odd(k: int) -> int:
    return (k & 1) ^ (k >> 1)


def pieces(places: list, near: dict) -> int:
    """The number of closed walks of a colour, from its edges."""
    seen, found = set(), 0
    for z in places:
        if z not in seen:
            found += 1
            stack = [z]
            while stack:
                x = stack.pop()
                if x not in seen:
                    seen.add(x)
                    stack += near[x]
    return found


def two_cycles(base: list, add, neg, s, r, rng: random.Random) -> list | None:
    """Two Hamilton cycles of the graph of s and r, by exchanges on alternating squares."""
    step, colour = (s, r), {(u, g): g for u in base for g in (0, 1)}

    def near(u, c: int) -> list:
        out = []
        for g in (0, 1):
            if colour[u, g] == c:
                out.append(add(u, step[g]))
            if colour[add(u, neg(step[g])), g] == c:
                out.append(add(u, neg(step[g])))
        return out

    def total() -> int:
        return sum(pieces(base, {u: near(u, c) for u in base}) for c in (0, 1))

    now = total()
    for _ in range(20000):
        if now == 2:
            break
        u = rng.choice(base)
        square = [(u, 0), (add(u, s), 1), (add(u, r), 0), (u, 1)]
        c = [colour[e] for e in square]
        if c[0] == c[2] != c[1] == c[3]:
            for e in square:
                colour[e] ^= 1
            then = total()
            if then <= now + (rng.random() < .3):
                now = then
            else:
                for e in square:
                    colour[e] ^= 1
    else:
        return None
    tours = []
    for c in (0, 1):
        tour, last = [base[0]], None
        while True:
            some = near(tour[-1], c)
            if last is not None:
                some.remove(last)
            last = tour[-1]
            if some[0] == base[0]:
                break
            tour.append(some[0])
        tours.append(tour)
    return tours


class Lift:
    """The two tours of the quotient, lifted to the group (Z/p) x (Z/q)."""

    def __init__(self, p: int, q: int, a, b, s, r, rng: random.Random):
        self.add = add = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % q)
        neg = self.neg = lambda x: (-x[0] % p, -x[1] % q)
        self.a, self.b, self.s, self.r, self.rng = a, b, s, r, rng
        self.K = K = [(0, 0), a, b, add(a, b)]
        self.places = list(product(range(p), range(q)))
        self.least = least = {z: min(add(z, k) for k in K) for z in self.places}
        base, plus = sorted(set(least.values())), lambda x, y: least[add(x, y)]
        self.n = n = len(base)
        back = lambda x: least[neg(x)]
        t, u = least[s], least[r]
        self.good = len({t, u, back(t), back(u)}) == 4 and (0, 0) not in (t, u)
        if not self.good:
            return
        seen, stack = set(), [(0, 0)]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack += [plus(x, t), plus(x, u)]
        cycles = two_cycles(base, plus, back, t, u, rng) if len(seen) == n else None
        self.good = cycles is not None
        if not self.good:
            return
        self.X, self.shift = [], []
        for c in cycles:
            x = [c[0]]
            for i in range(n):
                x.append(add(x[-1], next(d for d in (s, neg(s), r, neg(r)) if plus(c[i], least[d]) == c[(i + 1) % n])))
            self.shift.append(K.index(add(x[n], neg(x[0]))))
            self.X.append(x[:n])
        self.where = [{add(x[i], K[k]): (i, k) for i in range(n) for k in FIBRE} for x in self.X]

    def at(self, c: int, i: int, k: int):
        """The place of fibre i, 0 to n, on lift k of tour c."""
        return self.add(self.X[c][i], self.K[k]) if i < self.n else self.add(self.X[c][0], self.K[k ^ self.shift[c]])

    def edge(self, c: int, z, t) -> tuple[int, int] | None:
        """The direction and the lift of the edge z, z + t in tour c."""
        w = self.add(z, t)
        i, k = self.where[c][z]
        if self.at(c, i + 1, k) == w:
            return 1 ^ odd(k), k
        i, k = self.where[c][w]
        return (odd(k), k) if self.at(c, i + 1, k) == z else None

    def kinds(self) -> set[str]:
        """The kinds of alternating squares."""
        found = set()
        for z, (p, q), c in product(self.places, ((self.s, self.r), (self.r, self.s)), (0, 1)):
            here = self.edge(c, z, p), self.edge(c, self.add(z, q), p)
            other = self.edge(1 - c, z, q), self.edge(1 - c, self.add(z, p), q)
            if None not in here + other:
                name = lambda e: "par" if e[0][0] == e[1][0] else "anti"
                digit = lambda e: "0112"[e[0][1] ^ e[1][1]]
                found.add(name(here) + name(other) + digit(other) + digit(here))
        return found

    def search(self, tries: int) -> str:
        """Three tours from one square and n - 1 switches, drawn at random."""
        n, add, rng = self.n, self.add, self.rng
        edge = lambda x, y: (min(x, y), max(x, y))
        first = {edge(self.at(c, i, k), self.at(c, i + 1, k)): c for c in (0, 1) for i in range(n) for k in FIBRE}
        first |= {edge(z, add(z, t)): 2 for z in self.places for t in (self.a, self.b)}
        squares = []
        for z in self.places:
            zs, zr = add(z, self.s), add(z, self.r)
            e = [edge(z, zs), edge(zr, add(zr, self.s)), edge(z, zr), edge(zs, add(zr, self.s))]
            c = [first[x] for x in e]
            if c[0] == c[1] != c[2] == c[3]:
                squares.append(e)
        for _ in range(tries if squares else 0):
            colour = dict(first)
            for x in rng.choice(squares):
                colour[x] ^= 1

            def switch(c: int, i: int, t: int, label: int) -> bool:
                """Two edges of tour c between fibres i and i + 1 against two edges along a (t = 0) or b (t = 1)."""
                ks = [k for k in FIBRE if k >> (1 - t) & 1 == label]
                (x, y), (u, v) = ([self.at(c, j, k) for k in ks] for j in (i, i + 1))
                old, new = [edge(x, u), edge(y, v)], [edge(x, y), edge(u, v)]
                if any(colour[e] != c for e in old) or any(colour[e] != 2 for e in new):
                    return False
                for e in old:
                    colour[e] = 2
                for e in new:
                    colour[e] = c
                return True

            c, more = rng.randrange(2), rng.choice([1, 2, 3])
            begin = rng.randrange(n)
            run = [(begin + i) % n for i in range(n - 1 - more)]
            turn = rng.randrange(2)
            labels = [rng.randrange(2) for _ in run]
            if len(run) < 2 or not all(switch(c, i, (turn + j) % 2, x) or switch(c, i, (turn + j) % 2, 1 - x)
                                       for j, (i, x) in enumerate(zip(run, labels))):
                continue
            inside = {self.least[self.X[c][i]] for i in [*run, (run[-1] + 1) % n]}
            if not all(any(switch(1 - c, i, t, x) for t, x in rng.sample([(0, 0), (0, 1), (1, 0), (1, 1)], 4))
                       for i in range(n) if self.least[self.X[1 - c][i]] not in inside):
                continue
            near = [{z: [] for z in self.places} for _ in range(3)]
            for (x, y), k in colour.items():
                near[k][x].append(y)
                near[k][y].append(x)
            if all(pieces(self.places, g) == 1 for g in near):
                return "found"
        return "not found"


def main() -> None:
    what, seconds = sys.argv[1], float(sys.argv[2])
    rng, start, found = random.Random(1), time.time(), Counter()
    groups = []
    for p, q in product(range(1, 13), range(1, 97)):
        if q % p == 0 and p * q % 8 == 0 and 24 <= p * q <= 96:
            half = [z for z in product(range(p), range(q)) if z != (0, 0) and (2 * z[0] % p, 2 * z[1] % q) == (0, 0)]
            groups += [(p, q, a, b) for a in half for b in half if a < b]
    while time.time() - start < seconds:
        p, q, a, b = rng.choice(groups)
        s, r = [(rng.randrange(p), rng.randrange(q)) for _ in "sr"]
        lift = Lift(p, q, a, b, s, r, rng)
        if not lift.good:
            continue
        if what == "shifts":
            again = [x for x in (Lift(p, q, a, b, s, r, rng) for _ in range(5)) if x.good]
            found[tuple(sorted({tuple(sorted(x.shift)) for x in [lift, *again]}))] += 1
        elif lift.shift == [3, 3]:
            kinds = lift.kinds()
            only = "only anti anti" if all(k.startswith("antianti") for k in kinds) else "some par"
            found[only, lift.search(1000)] += 1
    for key, count in found.most_common():
        print(count, key)


if __name__ == "__main__":
    main()
