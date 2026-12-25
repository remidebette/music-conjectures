"""Three steps on a note clock, one of them, s, making d >= 4 tours: how far exchanges alone go.

IndexTwo.lean settles d = 2 with one exchange: the two other steps r, t reach every note, two tours
share their edges (the switches of FourNeighbours.lean), and an edge of one of them is moved by s to
an edge passed the same way round; exchanging the two with the two edges s joins two tours of s and
leaves one tour. Here the same is tried d - 1 times in a row, for d >= 4, with exchanges drawn at
random: a success is checked, a failure proves nothing.

Counted: the choices that LayerStages.isHamiltonDecomposableInto_of_not_index_four leaves out (d >= 4
divides neither 2 r nor 2 t), without those of the theorems on layers, and with no step all round.

    python scripts/alspach_exchanges.py 38 72 2      from 38 to 72 notes, by steps of 2
    python scripts/alspach_exchanges.py 37 117 2
    python scripts/alspach_exchanges.py --left 37 150   what is left, by parity, without exchanges;
        and, for an even number of notes, which theorem of Paths/EvenNoteClock.lean settles it
"""

import random
import sys
from collections import Counter
from math import gcd

from alspach_layers import proved


def left_out(n, s, r, t):
    d = gcd(s, n)
    return d >= 4 and (2 * r) % d != 0 and (2 * t) % d != 0


def choices(n):
    """Steps a, b, c that reach every note, none all round, a a divisor of n."""
    half = range(1, (n + 1) // 2)
    for a in (x for x in half if x > 1 and n % x == 0):
        for b in half:
            for c in range(b + 1, (n + 1) // 2):
                if a not in (b, c) and gcd(b, n) > 1 < gcd(c, n) and gcd(gcd(a, b), gcd(c, n)) == 1:
                    yield a, b, c


def by_layers(n, a, b, c):
    for s, r, t in ((a, b, c), (b, a, c), (c, a, b)):
        x = gcd(gcd(r, t), n)
        if x >= 3 and proved(n // x, r // x, t // x, s, x):
            return True
    return False


def lifted(n, s, r, t):
    """For n even: the theorem on lifted tours whose hypotheses hold for the step s, or None."""
    d = gcd(s, n)
    if r % d == 0 or t % d == 0:
        return None
    if s % 2:
        return "an odd step" if d >= 7 - 2 * (r % 2 == 0) - 2 * (t % 2 == 0) else None
    if d < 6 or 2 * r % d == 0 or 2 * t % d == 0:
        return None
    if (r - t) % d == 0 or (r + t) % d == 0:
        return "two steps in the same class"
    if d >= 8 or n // d % 2 == 0 and (r + t) % 2:
        return "an even step"
    return None


RULES = ("an odd step", "an even step", "two steps in the same class", "90 notes")


def rule(n, a, b, c):
    """The first of RULES that settles the steps, n even, layers apart; None if none does."""
    ways = [(a, b, c), (b, a, c), (c, a, b)]
    found = {lifted(n, *w) for w in ways}
    if n == 90 and sorted(gcd(s, n) for s in (a, b, c)) == [5, 6, 10]:
        found.add("90 notes")
    return next((k for k in RULES if k in found), None)


def word(r, i):
    return i % 2 if i < 2 * r else i - 2 * r


def switches(n, a, b):
    """Switches at one height per gap between the columns (tours of a), and perhaps on the wrap."""
    gaps = gcd(a, n) - 1
    size = n // (gaps + 1)
    for up in (b, -b):
        for r in range(gaps // 2 + 1):
            open_ = {(i * up + word(r, i) * a) % n for i in range(gaps)}
            yield up, open_
            for y in range(size):
                yield up, open_ | {(gaps * up + y * a) % n}


def share(n, a, b, corner):
    """The neighbours of each note in the two colours."""
    near = [[set() for _ in range(n)] for _ in range(2)]
    for x in range(n):
        for step, other in ((a, b), (b, a)):
            turned = x in corner or (x - other) % n in corner
            colour = near[turned if step == a else not turned]
            y = (x + step) % n
            colour[x].add(y)
            colour[y].add(x)
    return near


def tour(n, near):
    if any(len(v) != 2 for v in near):
        return None
    out, before, now = [0], 0, min(near[0])
    while now:
        out.append(now)
        before, now = now, next(z for z in near[now] if z != before)
    return out if len(out) == n else None


def join(n, near, s, rng):
    """Exchanges until the steps s are one tour, or none is possible."""
    near = [[set(v) for v in k] for k in near]
    tours = [tour(n, k) for k in near]
    if None in tours:
        return False
    part, used = [x % gcd(s, n) for x in range(n)], set()
    while len(set(part)) > 1:
        possible = []
        for k, t in enumerate(tours):
            after = dict(zip(t, t[1:] + t[:1]))
            possible += [(k, u, v) for u, v in after.items() if part[u] != part[v]
                         and u not in used and v not in used
                         and after[(u + s) % n] == (v + s) % n]
        if not possible:
            return False
        k, u, v = rng.choice(possible)
        u1, v1 = (u + s) % n, (v + s) % n
        for x, old, new in ((u, v, u1), (v, u, v1), (u1, v1, u), (v1, u1, v)):
            near[k][x].remove(old)
            near[k][x].add(new)
        tours[k] = tour(n, near[k])
        assert tours[k]
        used |= {u, v}
        part = [part[u] if p == part[v] else p for p in part]
    return True


def works(n, s, r, t, rng, tries=3):
    return any(join(n, share(n, a, up, corner), s, rng)
               for a, b in ((r, t), (t, r)) for up, corner in switches(n, a, b)
               for _ in range(tries))


def main():
    args = sys.argv[1:]
    count, rng, missed = Counter(), random.Random(1), []
    if args[:1] == ["--left"]:
        for n in range(int(args[1]), int(args[2]) + 1):
            for c in choices(n):
                ways = [w for w in (c, (c[1], c[0], c[2]), (c[2], c[0], c[1])) if left_out(n, *w)]
                kind = "in Lean" if not ways else "layers" if by_layers(n, *c) else "left"
                count["odd" if n % 2 else "even", kind] += 1
                if kind == "left" and n % 2 == 0:
                    count["even", f"left, settled by: {rule(n, *c)}"] += 1
                if kind == "left":
                    count["odd" if n % 2 else "even", "left, two steps reach every note"] += any(
                        gcd(gcd(r, t), n) == 1 for _, r, t in ways)
                    count["odd" if n % 2 else "even", "left, s of order 3"] += any(
                        n // gcd(s, n) == 3 for s, _, _ in ways)
    else:
        lo, hi, by = map(int, args or (37, 60, 1))
        for n in range(lo, hi + 1, by):
            for a, b, c in choices(n):
                if by_layers(n, a, b, c):
                    continue
                ways = [w for w in ((a, b, c), (b, a, c), (c, a, b))
                        if left_out(n, *w) and gcd(gcd(w[1], w[2]), n) == 1]
                if ways:
                    ok = any(works(n, *w, rng) for w in ways)
                    count["joined" if ok else "not joined"] += 1
                    if not ok:
                        missed.append((n, a, b, c))
    for k in sorted(count):
        print(k if isinstance(k, str) else ", ".join(k), count[k])
    if missed:
        print("not joined:", missed[:20])


if __name__ == "__main__":
    main()
