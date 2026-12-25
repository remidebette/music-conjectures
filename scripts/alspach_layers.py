"""How far joining layers goes for three steps, when no step goes all round.

Two of the steps, b and c, span a proper subgroup of index x: x layers, each a note graph with four
neighbours. Split one layer into two tours, copy them, and join the copies by one exchange with the
third step a in each gap between layers, for each tour. That leaves two closed tours; the question
is whether the steps a, whose cycles the exchanges join or cut, end as one closed tour.
SixLayers.lean proves it for layers of 6 notes. Here the exchanges are chosen at random, joining
two cycles whenever possible: a success is checked, a failure proves nothing.

The rule tested: it works when x >= 3, the steps a form at most 2 x - 1 cycles, and not all of the
following hold: a layer has an even number of notes, both its steps are odd, the shift is even. (In
that last case each exchange changes the number of cycles by exactly one, so it stays even.)

    python scripts/alspach_layers.py            all layers of 5 to 14 notes, 2 to 6 of them
    python scripts/alspach_layers.py --cases 100   the uncovered choices up to 100 notes
    python scripts/alspach_layers.py --count 200   how many of them the theorems in Lean settle
    python scripts/alspach_layers.py --rule 60     the shapes, with x >= 3, that they do not settle

In Lean, for x >= 3: SmallLayers.lean (the steps a form x cycles at most, or 2 x - 1 at most with
layers of 16 notes at most), WrapLayers.lean (one exchange more, where parity is in the way) and
DoubleLayers.lean (more than x cycles). --count and --rule apply their hypotheses; they draw nothing
at random.
"""

import random
import sys
from collections import Counter
from math import gcd

from alspach_families import uncovered


def components(n, edges):
    near = [[] for _ in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)
    seen, count = [False] * n, 0
    for i in range(n):
        if not seen[i]:
            count, seen[i], stack = count + 1, True, [i]
            while stack:
                for w in near[stack.pop()]:
                    if not seen[w]:
                        seen[w] = True
                        stack.append(w)
    return count


def two_tours(n, p, q, rng):
    """Two tours that share the edges of steps p, q on n notes, by random switches of squares."""
    col = [[0] * n, [1] * n]

    def tours():
        out = [[], []]
        for i, s in enumerate((p, q)):
            for x in range(n):
                out[col[i][x]].append((x, (x + s) % n))
        return out

    cost = sum(components(n, t) for t in tours())
    for _ in range(20000):
        if cost == 2:
            return tours()
        x = rng.randrange(n)
        u, v = (x + p) % n, (x + q) % n
        if col[0][x] != col[0][v] or col[1][x] != col[1][u] or col[0][x] == col[1][x]:
            continue
        square = ((0, x), (0, v), (1, x), (1, u))
        for i, y in square:
            col[i][y] ^= 1
        new = sum(components(n, t) for t in tours())
        if new <= cost or rng.randrange(30) == 0:
            cost = new
        else:
            for i, y in square:
                col[i][y] ^= 1
    return None


def joined(n, x, s, tours, rng):
    """The number of cycles of the steps a after the exchanges, or None if one has no choice."""
    size = n * x
    near = [set() for _ in range(size)]

    def link(a, b):
        near[a].add(b)
        near[b].add(a)

    def cut(a, b):
        near[a].remove(b)
        near[b].remove(a)

    for g in range(x):
        for t in range(n):
            link(g * n + t, (g + 1) * n + t if g < x - 1 else (t + s) % n)

    def label():
        cycle, place, count = [-1] * size, [0] * size, 0
        for i in range(size):
            if cycle[i] < 0:
                before, v, k = None, i, 0
                while cycle[v] < 0:
                    cycle[v], place[v] = count, k
                    k += 1
                    before, v = v, next(w for w in near[v] if w != before)
                count += 1
        return cycle, place, count

    last = [None, None]
    for g in range(x - 1):
        used = ()
        for c in (0, 1):
            cycle, place, _ = label()

            def up(t):
                d = place[(g + 1) * n + t] - place[g * n + t]
                return d == 1 or d < -1

            kinds = ([], [], [])
            for a, b in tours[c]:
                if (a, b) != last[c] and a not in used and b not in used:
                    same = cycle[g * n + a] == cycle[g * n + b]
                    kinds[0 if not same else 1 if up(a) == up(b) else 2].append((a, b))
            choice = next((k for k in kinds if k), None)
            if choice is None:
                return None
            a, b = rng.choice(choice)
            cut(g * n + a, (g + 1) * n + a)
            cut(g * n + b, (g + 1) * n + b)
            link(g * n + a, g * n + b)
            link((g + 1) * n + a, (g + 1) * n + b)
            used = last[c] = (a, b)
    return label()[2]


def works(n, p, q, s, x, rng, tries=300):
    if x < 3 and s % n == 0:
        return False
    pool = [t for t in (two_tours(n, p, q, rng) for _ in range(6)) if t]
    return any(joined(n, x, s, pool[k % len(pool)], rng) == 1 for k in range(tries if pool else 0))


def parity(n, p, q, s):
    return n % 2 == 0 and p % 2 == q % 2 == 1 and s % 2 == 0


def layers_of(m, t):
    """The ways to cut the choice t on m notes into layers: notes in a layer, its two steps, the
    shift, the number of layers."""
    for i in range(3):
        b, c = (t[j] for j in range(3) if j != i)
        x = gcd(gcd(b, c), m)
        if x > 1:
            yield m // x, b // x, c // x, t[i] % (m // x), x


def proved(n, p, q, s, x):
    """The theorem in Lean whose hypotheses hold for a note clock with these layers, or None."""
    g = gcd(s, n)
    if x < 3:
        return None
    if g <= x:
        return "x cycles at most"
    if n <= 16:
        return "small layers" if g <= 2 * x - 1 else None
    if g % 2 == 0 and p % 2 == q % 2 == 1:
        return "one exchange more" if x % 2 and g <= x + 1 else None
    if g <= 2 * x - 1 - (g % 2 == 0) and n >= (5 if g % 2 == 0 else 3) * g:
        return "two merges in a gap"
    return None


def count(top):
    n, left = Counter(), []
    for m in range(8, top + 1, 2):
        for o in uncovered(m):
            n["all"] += 1
            ways = list(layers_of(m, min(o)))
            by = [proved(*y) for y in ways]
            if any(by):
                n[min(filter(None, by))] += 1
            elif any(y[0] == 6 for y in ways):
                n["SixLayers"] += 1
            elif m <= 36:
                n["AllLayouts"] += 1
            else:
                n["left"] += 1
                left.append((m, min(o), [(y[0], y[4], gcd(y[3], y[0])) for y in ways]))
    print(f"up to {top} notes:", ", ".join(f"{k} {v}" for k, v in n.items()))
    for m, t, ways in left:
        print(f"  {m} notes, steps {t}: (notes in a layer, layers, cycles of a) {ways}")


def rule(top):
    """Note clocks, 3 layers or more, 2 x - 1 cycles at most: what no theorem above settles."""
    left = Counter()
    for n in range(5, top + 1):
        for x in range(3, n + 1):
            for s in range(n):
                g = gcd(s, n)
                if gcd(g, x) > 1 or g > 2 * x - 1:
                    continue
                for kind, p, q in (("p, q odd", 1, 3), ("p or q even", 1, 2)):
                    if n % 2 and kind == "p, q odd":
                        continue
                    if 2 * q < n and not proved(n, p, q, s, x):
                        left[n, x, g, kind] = 1
    for n, x, g, kind in left:
        print(f"{n} notes in a layer, {x} layers, {g} cycles, {kind}")


def main():
    rng = random.Random(7)
    if "--rule" in sys.argv:
        rule(int(sys.argv[-1]))
        return
    if "--count" in sys.argv:
        count(int(sys.argv[-1]))
        return
    if "--cases" in sys.argv:
        total = done = blocked = 0
        left = []
        for m in range(8, int(sys.argv[-1]) + 1, 2):
            for o in uncovered(m):
                total += 1
                t = min(o)
                layers = []
                for i in range(3):
                    b, c = (t[j] for j in range(3) if j != i)
                    x = gcd(gcd(b, c), m)
                    if x > 1:
                        layers.append((m // x, b // x, c // x, t[i] % (m // x), x))
                if layers and all(parity(*y[:4]) for y in layers):
                    blocked += 1
                elif any(works(*y, rng, 40) for y in layers if not parity(*y[:4])):
                    done += 1
                else:
                    left.append((m, t))
        print(f"{total} uncovered choices: {done} settled, {blocked} stopped by parity,",
              f"left {left}")
        return
    total, failed = 0, []
    for n in range(5, 15):
        for q in range(2, (n + 1) // 2):
            for p in range(1, q):
                if gcd(gcd(p, q), n) > 1:
                    continue
                for s in range(n // 2 + 1):
                    for x in range(2, 7):
                        if gcd(s, n) <= 2 * x - 1 and not parity(n, p, q, s) and (s or x > 2):
                            total += 1
                            if not works(n, p, q, s, x, rng):
                                failed.append((n, p, q, s, x))
    print(f"{total} layers fit the rule; not found: {len(failed)}, with 3 layers or more: "
          f"{[f for f in failed if f[4] > 2]}")


if __name__ == "__main__":
    main()
