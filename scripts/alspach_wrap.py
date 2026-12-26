"""One exchange more, across the last gap, for the layers that parity stops.

Setting of alspach_layers.py: steps b and c span x layers of N notes, step a leads from layer to
layer, and x steps a come back to the first layer moved by s. If N is even, b and c odd in the
layer and s even, exchanges in the x - 1 gaps between layers never leave the steps a in one tour
(notes/problems/alspach-hamilton-decomposition-abelian-cayley.md, "Parity"). Here one of the two
tours of the layers also gets an exchange in the gap from the last layer back to the first one:
2 x - 1 exchanges in all. That one must leave its tour of the layers in one piece, which can happen
when x is odd. The exchanges are chosen at random, joining two cycles whenever possible. Each
answer is checked again from scratch: a success is checked, a failure proves nothing.

    python scripts/alspach_wrap.py 200   the uncovered choices up to 200 notes that parity stops
"""

import random
import sys
from collections import Counter
from math import gcd

from alspach_families import uncovered
from alspach_layers import layers_of, parity, two_tours


def cycle_of(n, near):
    """For each note, the cycle through it, and its place there; and the number of cycles."""
    cycle, place, count = [-1] * n, [0] * n, 0
    for i in range(n):
        if cycle[i] < 0:
            before, v, k = -1, i, 0
            while cycle[v] < 0:
                cycle[v], place[v] = count, k
                k += 1
                before, v = v, near[v][0] if near[v][0] != before else near[v][1]
            count += 1
    return cycle, place, count


def exchange(near, one, two, v, w, v1, w1):
    """`one` gives up v-w and v1-w1 for v-v1 and w-w1, which `two` gives up."""
    for tour, out, into in ((one, ((v, w), (v1, w1)), ((v, v1), (w, w1))),
                            (two, ((v, v1), (w, w1)), ((v, w), (v1, w1)))):
        for y, z in out:
            near[tour][y].remove(z)
            near[tour][z].remove(y)
        for y, z in into:
            near[tour][y].append(z)
            near[tour][z].append(y)


def attempt(n, a, x, tours, rng):
    size = n // x
    note = [[(k * a + t * x) % n for t in range(size)] for k in range(x)]
    near = [[[] for _ in range(n)] for _ in range(3)]
    for v in range(n):
        near[2][v] = [(v + a) % n, (v - a) % n]
    for c in (0, 1):
        for row in note:
            for y, z in tours[c]:
                near[c][row[y]].append(row[z])
                near[c][row[z]].append(row[y])
    for k in range(x):
        for c in (0, 1) if k < x - 1 else (0,):
            cycle, place, _ = cycle_of(n, near[2])
            options = ([], [])
            for y, z in tours[c]:
                v, w = note[k][y], note[k][z]
                v1, w1 = (v + a) % n, (w + a) % n
                if (w in near[c][v] and w1 in near[c][v1] and v1 in near[2][v]
                        and w1 in near[2][w]):
                    options[cycle[v] == cycle[w]].append((v, w, v1, w1))
            for some in options:
                rng.shuffle(some)
            for e in options[0] + options[1]:
                exchange(near, c, 2, *e)
                if k < x - 1 or cycle_of(n, near[c])[2] == 1:
                    break
                exchange(near, 2, c, e[0], e[2], e[1], e[3])
            else:
                return None
    return near if all(cycle_of(n, t)[2] == 1 for t in near) else None


def check(n, steps, near):
    """Three closed tours of all n notes that share out the 3 n edges."""
    seen = set()
    for tour in near:
        before, v, k = None, 0, 0
        while k == 0 or v != 0:
            w = tour[v][0] if tour[v][0] != before else tour[v][1]
            assert any((w - v - s) % n == 0 or (w - v + s) % n == 0 for s in steps)
            seen.add(frozenset((v, w)))
            before, v, k = v, w, k + 1
        assert k == n
    assert len(seen) == 3 * n


def main():
    rng, found, left = random.Random(7), Counter(), []
    for n in range(8, int(sys.argv[1]) + 1, 2):
        for orbit in uncovered(n):
            t = min(orbit)
            ways = [(*y, t[i]) for i in range(3) for y in layers_of(n, t)
                    if y[4] == gcd(gcd(*(t[j] for j in range(3) if j != i)), n)
                    and y[3] == t[i] % y[0]
                    and sorted(y[1:3]) == sorted(t[j] // y[4] for j in range(3) if j != i)]
            if not ways or not all(parity(*y[:4]) for y in ways):
                continue
            ways.sort(key=lambda y: gcd(y[3], y[0]) - 2 * y[4])
            for k in range(4000):
                size, p, q, _, x, a = ways[k // 8 % len(ways)]
                if k % 8 == 0:
                    tours = two_tours(size, p, q, rng)
                near = tours and attempt(n, a, x, tours, rng)
                if near:
                    check(n, t, near)
                    found["odd" if x % 2 else "even"] += 1
                    break
            else:
                left.append((n, t))
    print(f"stopped by parity: {sum(found.values()) + len(left)}; settled by one more exchange:",
          f"{found['odd']} with x odd, {found['even']} with x even; not found: {left}")


if __name__ == "__main__":
    main()
