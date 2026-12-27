"""Order pq, the set {n, c}: what one square does to a coset left alone, and parents by an order.

The setting and the squares are those of scripts/fair_pq_crystal.py and of the note
(notes/problems/gillibert-fair-traversal.md, "One square and a coset left alone" and "Parents
given by an order"): the elements are (a, k), a in Z/p, k in Z/q; a square of level k and base b
gives up the edge of c between the levels k and k + 1 at its four cosets b, b + r^k,
b + r^k + r^(k+1), b + r^(k+1) and takes four edges of n; it *fits* when none of these edges was
given up or taken before.

`square` looks at the state after the first phase of scripts/fair_pq_random.cpp: all the squares
in a random order, one put in when it fits and its four cosets lie on four different loops. This
leaves one large loop, which is a tree of squares, and cosets left alone. For every coset left
alone and every square through it that fits and has its three other cosets on the large loop, it
gives

    the number of loops the two loops become, apart for the squares where the large loop passes
    the three edges given up in *alternating* directions (the first and the third one way, the
    second the other way) and for the others;
    for the squares that give one loop, the number of squares of the tree on the paths that join
    the three other cosets in the tree: how near to each other the three are.

`sweep` tests a parent rule. The cosets are the integers 0 to p - 1, and the *parent* of a square
is its smallest coset; the three others are its *children*. If every coset but 0 is a child of
exactly one chosen square, and the squares fit, each coset leads to 0 by parents, there are
(p - 1)/3 squares, so they form a tree of squares and the loops need not be counted. One pass
x = 1, 2, ...: a coset that is no child yet takes a square through it whose three children are
no children yet and which fits, chosen by one of four rules (the square whose largest coset is
smallest; the lowest level; the square whose cosets are nearest to each other; at random). It
gives the share of the cosets that find no such square, and where they are in the order.

Usage:
    python3 scripts/fair_pq_order.py square Q LO HI [STEP]
    python3 scripts/fair_pq_order.py sweep Q LO HI [STEP]
        every STEP-th case (p, r), p = 1 mod Q prime with LO <= p < HI, r of order Q.

What it shows (nothing here is a proof):
    square 7 400 900 4     198 cosets left alone of 2468. Alternating directions: one loop for
                           313 squares, three loops for 308, never two. Other directions: one
                           loop for 900, two for 897, never three. Of the 1213 squares that give
                           one loop, 5 have their three other cosets joined by at most 5 squares
                           of the tree, and 1085 by 12 or more.
    square 17 400 1200 4   69 cosets left alone of 1328. Alternating: one loop 416, three 425.
                           Others: one loop 1297, two 1274. Of 1713, 12 within 5 squares, 1501
                           by 12 or more.
    sweep 5 400 1500 4     between 0.09 and 0.12 of the cosets find no square, by the rule
    sweep 7 400 1500 4     between 0.07 and 0.10
    sweep 17 400 2500 4    between 0.06 and 0.07; with the first rule all of them lie in the last
                           three tenths of the order
"""

import random
import sys
from collections import Counter, deque


def cases(q, lo, hi):
    """The pairs (p, r): p prime, p = 1 mod q, lo <= p < hi, and one r of order q modulo p."""
    out = []
    for p in range(max(lo, q + 1), hi):
        if p % q != 1 or any(p % d == 0 for d in range(2, int(p**0.5) + 1)):
            continue
        r = next(x for x in (pow(g, (p - 1) // q, p) for g in range(2, p)) if x != 1)
        out.append((p, r))
    return out


def corners(p, powers, base, level):
    x, y = powers[level], powers[(level + 1) % len(powers)]
    return [base, (base + x) % p, (base + x + y) % p, (base + y) % p]


class Loops:
    """The edges kept and taken, each element with its two neighbours."""

    def __init__(self, p, q, r):
        self.p, self.q = p, q
        self.powers = [pow(r, k, p) for k in range(q)]
        self.cut = [False] * (p * q)
        self.taken = [False] * (p * q)
        self.near = [[self.at(a, k - 1), self.at(a, k + 1)] for a in range(p) for k in range(q)]

    def at(self, a, k):
        return a * self.q + k % self.q

    def fits(self, level, c):
        if len(set(c)) < 4 or any(self.cut[self.at(x, level)] for x in c):
            return False
        return not (
            self.taken[self.at(c[0], level)]
            or self.taken[self.at(c[3], level)]
            or self.taken[self.at(c[1], level + 1)]
            or self.taken[self.at(c[0], level + 1)]
        )

    def exchange(self, level, c):
        u = [self.at(x, level) for x in c]
        v = [self.at(x, level + 1) for x in c]
        for i in range(4):
            self.cut[u[i]] = True
        for x, old, new in (
            (u[0], v[0], u[1]), (u[1], v[1], u[0]), (u[3], v[3], u[2]), (u[2], v[2], u[3]),
            (v[1], u[1], v[2]), (v[2], u[2], v[1]), (v[0], u[0], v[3]), (v[3], u[3], v[0]),
        ):
            self.near[x][0 if self.near[x][0] == old else 1] = new
        self.taken[u[0]] = self.taken[u[3]] = self.taken[v[1]] = self.taken[v[0]] = True

    def places(self, start):
        """The place of every element of the loop through `start`."""
        place, before, v = {}, -1, start
        while v not in place:
            place[v] = len(place)
            a, b = self.near[v]
            before, v = v, (b if a == before else a)
        return place


def square(p, q, r, seed, counts):
    rng = random.Random(seed)
    loops = Loops(p, q, r)
    piece = list(range(p))

    def find(x):
        while piece[x] != x:
            piece[x] = piece[piece[x]]
            x = piece[x]
        return x

    order = [(b, k) for b in range(p) for k in range(q)]
    rng.shuffle(order)
    tree, through = [], [[] for _ in range(p)]
    for b, k in order:
        c = corners(p, loops.powers, b, k)
        if not loops.fits(k, c):
            continue
        pieces = [find(x) for x in c]
        if len(set(pieces)) < 4:
            continue
        loops.exchange(k, c)
        for x in pieces[1:]:
            piece[x] = pieces[0]
        for x in c:
            through[x].append(len(tree))
        tree.append(c)
    size = Counter(find(x) for x in range(p))
    large = max(size, key=size.get)
    alone = [x for x in range(p) if size[find(x)] == 1]
    counts["cosets"] += p
    counts["left alone"] += len(alone)
    root = next(x for x in range(p) if find(x) == large)
    place = loops.places(loops.at(root, 0))
    length = len(place)
    assert length == size[large] * q

    # The tree: every coset of the large loop with the coset and the square that reached it.
    parent, queue = {root: None}, deque([root])
    while queue:
        x = queue.popleft()
        for s in through[x]:
            for y in tree[s]:
                if y not in parent:
                    parent[y] = (x, s)
                    queue.append(y)

    def to_root(x):
        steps = []
        while parent[x] is not None:
            x, s = parent[x]
            steps.append((s, x))
        return steps

    def between(x, y):
        """The squares of the tree on the path from x to y."""
        a, b = to_root(x), to_root(y)
        while a and b and a[-1] == b[-1]:
            a.pop(), b.pop()
        if a and b and a[-1][0] == b[-1][0]:
            b.pop()
        return {s for s, _ in a} | {s for s, _ in b}

    for x in alone:
        for k in range(q):
            a, b = loops.powers[k], loops.powers[(k + 1) % q]
            for j, base in enumerate((x, (x - a) % p, (x - a - b) % p, (x - b) % p)):
                c = corners(p, loops.powers, base, k)
                others = [c[(j + t) % 4] for t in (1, 2, 3)]
                if not loops.fits(k, c) or any(find(y) != large for y in others):
                    continue
                low = [loops.at(y, k) for y in c]
                high = [loops.at(y, k + 1) for y in c]
                given = []  # the edges given up on the large loop: place, tail, head
                for y in others:
                    i = c.index(y)
                    up = (place[high[i]] - place[low[i]]) % length == 1
                    tail, head = (low[i], high[i]) if up else (high[i], low[i])
                    given.append((place[tail], tail, head, up))
                alternating = given[0][3] == given[2][3] != given[1][3]
                given.sort()
                rest = {low[j]: high[j], high[j]: low[j]}  # what is left of the loops
                for m in range(3):
                    head, tail = given[m][2], given[(m + 1) % 3][1]
                    rest[head], rest[tail] = tail, head
                new = {}
                for s, t in ((low[0], low[1]), (low[3], low[2]), (high[1], high[2]), (high[0], high[3])):
                    new[s], new[t] = t, s
                seen, made = set(), 0
                for s in new:
                    if s in seen:
                        continue
                    made += 1
                    while s not in seen:
                        seen.add(s)
                        seen.add(rest[s])
                        s = new[rest[s]]
                counts["alternating" if alternating else "other", made] += 1
                if made == 1:
                    joining = between(others[0], others[1]) | between(others[1], others[2])
                    counts["joined by", min(len(joining), 12)] += 1


def sweep(p, q, r, rule):
    """The cosets that find no square in one pass."""
    powers = [pow(r, k, p) for k in range(q)]
    in_level = [[False] * q for _ in range(p)]
    child = [False] * p
    taken = set()
    rng = random.Random(1)
    left = []
    for x in range(1, p):
        if child[x]:
            continue
        choice = []
        for k in range(q):
            a, b = powers[k], powers[(k + 1) % q]
            for base in (x, (x - a) % p, (x - a - b) % p, (x - b) % p):
                c = corners(p, powers, base, k)
                least = min(c)
                if len(set(c)) < 4 or least == x:
                    continue
                if any(child[y] for y in c if y != least) or any(in_level[y][k] for y in c):
                    continue
                sides = [
                    (frozenset((c[0], c[1])), k), (frozenset((c[3], c[2])), k),
                    (frozenset((c[1], c[2])), (k + 1) % q), (frozenset((c[0], c[3])), (k + 1) % q),
                ]
                if not any(side in taken for side in sides):
                    choice.append((k, c, least, sides))
        if not choice:
            left.append(x)
            continue
        if rule == "largest smallest":
            k, c, least, sides = min(choice, key=lambda z: (max(z[1]), z[0]))
        elif rule == "lowest level":
            k, c, least, sides = min(choice, key=lambda z: (z[0], max(z[1])))
        elif rule == "nearest":
            k, c, least, sides = min(choice, key=lambda z: (max(z[1]) - z[2], z[0]))
        else:
            k, c, least, sides = rng.choice(choice)
        for y in c:
            in_level[y][k] = True
            child[y] = y != least or child[y]
        taken.update(sides)
    return left


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    mode, q, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    step = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    chosen = cases(q, lo, hi)[::step]
    if mode == "square":
        counts = Counter()
        for p, r in chosen:
            square(p, q, r, 1, counts)
        print(f"q = {q}, {len(chosen)} cases: {counts['left alone']} cosets left alone of {counts['cosets']}")
        for kind in ("alternating", "other"):
            print(f"  {kind} directions:", ", ".join(
                f"{m} loop{'s' if m > 1 else ''} for {counts[kind, m]}" for m in (1, 2, 3)))
        print("  squares that give one loop, by the squares of the tree that join their three other cosets:")
        print("   ", ", ".join(
            f"{m}{' or more' if m == 12 else ''}: {counts['joined by', m]}"
            for m in range(13) if counts["joined by", m]))
    else:
        for rule in ("largest smallest", "lowest level", "nearest", "random"):
            cosets, lost, tenths = 0, 0, [0] * 10
            for p, r in chosen:
                left = sweep(p, q, r, rule)
                cosets += p
                lost += len(left)
                for x in left:
                    tenths[10 * x // p] += 1
            print(f"q = {q}, {len(chosen)} cases, rule '{rule}': {lost / cosets:.3f} of the cosets find "
                  f"no square; by tenth of the order: {tenths}")


if __name__ == "__main__":
    main()
