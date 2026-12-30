"""An independent check of the theorem on six neighbours (MusicConjectures/Paths/EvenNoteClock.lean).

Nothing here reads Lean. Two checks, for three steps below half of n that together reach every note:

1. The cases. `branch` follows the proof: it looks for a theorem whose hypotheses hold, and says
   which. It must find one for every choice of steps.
2. The tours. For steps of each branch, three closed tours are built and checked from scratch: each
   plays every note once, and every edge is used once. In the branches with lifted tours (`LIFTED`)
   they are built as the proof does: the edges of r and t are shared modulo s by two tours of the
   d classes, each is lifted to a bundle of tours, and only exchanges on squares with two edges s are
   made. The places of the exchanges are searched at random, not read off the proof. In the other
   branches the tours come from the random search of alspach_six.py.

Computation, not proof.

    python scripts/alspach_audit.py             the cases up to 120 notes, 3 examples per branch
    python scripts/alspach_audit.py 200 10      up to 200 notes, 10 examples per branch
"""

import random
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

from alspach_layers import proved
from alspach_six import Group, check, search


def layers(n, s, r, t):
    x = gcd(gcd(r, t), n)
    return x >= 3 and proved(n // x, r // x, t // x, s, x) is not None


def lifted(n, s, r, t):
    """A theorem on lifted tours modulo s whose hypotheses hold, or None."""
    d = gcd(s, n)
    m = n // d
    if r % d == 0 or t % d == 0:
        return None
    if n % 2:
        return "n odd, d >= 7" if d >= 7 else None
    if s % 2:
        odd = r % 2 + t % 2
        return f"s odd, {odd} of r, t odd" if d >= 3 + 2 * odd else None
    if d < 6 or 2 * r % d == 0 or 2 * t % d == 0:
        return None
    if (r - t) % d == 0 or (r + t) % d == 0:
        return "s even, r = t or -t modulo s"
    if m % 2:
        return "s even, order odd" if d >= 8 else None
    if (r + t) % 2:
        return "s even, order even, one bundle odd"
    return "s even, order even, both odd" if d >= 8 else None


LIFTED = ("n odd, d >= 7", "s odd, 0 of r, t odd", "s odd, 1 of r, t odd", "s odd, 2 of r, t odd",
          "s even, r = t or -t modulo s", "s even, order odd", "s even, order even, one bundle odd",
          "s even, order even, both odd")


def ways(a, b, c):
    return (a, b, c), (b, a, c), (c, a, b)


def branch(n, a, b, c):
    """The branch of the proof, and the steps (s, r, t) in the order it uses."""
    for s, r, t in ways(a, b, c):
        if gcd(s, n) == 1:
            return "a step all round", (s, r, t)
    for s, r, t in ways(a, b, c):
        if gcd(s, n) == 2 and gcd(gcd(r, t), n) == 1:
            return "index two", (s, r, t)
    for w in ways(a, b, c):
        if name := lifted(n, *w):
            return name, w
    for w in ways(a, b, c):
        if layers(n, *w):
            return "layers", w
    if n == 90 and sorted(gcd(s, n) for s in (a, b, c)) == [5, 6, 10]:
        return "90 notes", (a, b, c)
    return None, (a, b, c)


def cycles(near):
    seen, count = [False] * len(near), 0
    for v in range(len(near)):
        if not seen[v]:
            count += 1
            stack = [v]
            seen[v] = True
            while stack:
                for w in near[stack.pop()]:
                    if not seen[w]:
                        seen[w] = True
                        stack.append(w)
    return count


def walk(n, steps, colour, moves, rng, limit):
    """Switch squares at random among `moves` until each colour is one tour. colour[i][v] is the
    colour of the edge from v to v + steps[i]."""
    k = max(map(max, colour)) + 1
    near = [[[] for _ in range(n)] for _ in range(k)]
    for i, s in enumerate(steps):
        for v in range(n):
            near[colour[i][v]][v].append((v + s) % n)
            near[colour[i][v]][(v + s) % n].append(v)

    def switch(i, j, v):
        x, y = (v + steps[i]) % n, (v + steps[j]) % n
        z = (x + steps[j]) % n
        p, q = colour[i][v], colour[j][v]
        if p == q or colour[i][y] != p or colour[j][x] != q:
            return None
        for old, new, u, w in ((p, q, v, x), (p, q, y, z), (q, p, v, y), (q, p, x, z)):
            near[old][u].remove(w)
            near[old][w].remove(u)
            near[new][u].append(w)
            near[new][w].append(u)
        colour[i][v] = colour[i][y] = q
        colour[j][v] = colour[j][x] = p
        return p, q

    count = [cycles(e) for e in near]
    for _ in range(limit):
        if sum(count) == k:
            return near
        i, j = rng.choice(moves)
        v = rng.randrange(n)
        if (pq := switch(i, j, v)) is None:
            continue
        p, q = pq
        new = cycles(near[p]), cycles(near[q])
        more = sum(new) - count[p] - count[q]
        if more <= 0 or rng.random() < 0.06 ** more:
            count[p], count[q] = new
        else:
            switch(i, j, v)
    return near if sum(count) == k else None


def follow(near):
    out, before = [0], None
    while True:
        x, y = near[out[-1]]
        now = y if x == before else x
        if now == 0 and len(out) > 2:
            return out
        before = out[-1]
        out.append(now)


def build(n, s, r, t, rng):
    """Three tours by lifting: the bundles modulo s, then exchanges with the edges s only."""
    d = gcd(s, n)
    for _ in range(40):
        classes = [[0] * d, [1] * d]
        if (r - t) % d and (r + t) % d:  # else each step alone is a tour of the classes
            for _ in range(rng.randrange(2 * d)):  # another start, for another pair of shifts
                walk(d, (r % d, t % d), classes, [(0, 1)], rng, 1)
            if walk(d, (r % d, t % d), classes, [(0, 1)], rng, 4000) is None:
                continue
        colour = [[classes[i][v % d] for v in range(n)] for i in (0, 1)] + [[2] * n]
        near = walk(n, (r, t, s), colour, [(0, 2), (1, 2)], rng, 6000)
        if near:
            return [follow(e) for e in near]
    return None


def main():
    top, examples = (int(x) for x in (sys.argv[1:] + ["120", "3"][len(sys.argv) - 1:])[:2])
    count, sample, rng = Counter(), defaultdict(list), random.Random(1)
    for n in range(7, top + 1):
        for t in combinations(range(1, (n + 1) // 2), 3):
            if gcd(gcd(t[0], t[1]), gcd(t[2], n)) != 1:
                continue
            name, w = branch(n, *t)
            count[name] += 1
            if n <= 120:
                rows = sample[name]  # a uniform sample of the branch
                if len(rows) < examples:
                    rows.append((n, w))
                elif (k := rng.randrange(count[name])) < examples:
                    rows[k] = (n, w)
    print(f"{sum(count.values())} choices of three steps on 7 to {top} notes")
    if None in count:
        print("NO BRANCH:", count[None], sample[None])
    bad = count[None]
    for name in sorted(k for k in count if k):
        done = 0
        for n, w in sample[name]:
            tours = build(n, *w, rng) if name in LIFTED else None
            if name not in LIFTED:
                moves = 20000
                while tours is None and moves < 10 ** 7:
                    tours = search((n, 1, w, moves))
                    moves *= 4
            if tours and check(Group(n), w, tours):
                done += 1
            else:
                bad += 1
                print("  no tours found:", name, n, w)
        shown = "; ".join(f"{n}: {', '.join(map(str, w))}" for n, w in sample[name][:3])
        print(f"{count[name]:9} {name}: {done} of {len(sample[name])} built, such as {shown}")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
