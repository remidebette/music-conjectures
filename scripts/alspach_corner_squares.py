# /// script
# requires-python = ">=3.10"
# ///
"""The quotients that Paths/FibreCorner.lean does not settle: a straight walk, and squares beside the corner walk.

Kept as a record: MusicConjectures/Paths/SquareBundleAll.lean now settles every group with two such steps. The Lean files
FibreCorner, FibreDirect, FibreEven, FibreSquare, FibreOpposite, FibreStairs, OwnOppositeLayers, OwnPattern and OwnSheets
that this family of scripts names are in the git history only.

As in alspach_corner_walks.py, the quotient has 2 m places, m even, d = s - r has order m and l d + s + r = 0, l even.
The place j is j d, and m + j is j d + s. The cases are those where FibreCorner.lean does not serve, neither as it is
nor with s and r exchanged (which replaces l by m - l).

`python scripts/alspach_corner_squares.py --straight 120`: the first colour starts with the edges between an even place
and an odd one along d, the second with the others: two closed tours of the quotient. They are exchanged along a walk
of N double steps, N odd, that repeats two steps chosen among s and r, with at most one exception. Counts the cases
where some such walk leaves one cycle in each colour.

`python scripts/alspach_corner_squares.py --squares 120`, for l up to m / 2: the walk of FibreCorner.lean leaves p and
q cycles. Then max(p, q) - 1 squares (z, z + s, z + s + r, z + r), whose places z are j d or j d + s for equally
spaced j (1 or 2 apart), are exchanged too. A square comes back to its start in the group itself, so it does not
change where the tours close modulo K. Counts the cases where some such row leaves one cycle in each colour, and lists
the others.

Computation, not proof.
"""
import sys
from collections import Counter
from math import gcd

from alspach_corner_walks import cycles, exchanged


def quotient(m: int, l: int) -> list:
    return [[(m + j, 0) for j in range(m)] + [((j + 1 - l) % m, 0) for j in range(m)],
            [(m + (j - 1) % m, 0) for j in range(m)] + [((j - l) % m, 0) for j in range(m)]]


def cases(most: int):
    for m in range(8, most + 1, 2):
        for l in range(2, m - 1, 2):
            if not any(gcd(m - k, m - 1) == 1 == gcd(m - k, m + 1) for k in (l, m - l)):
                yield m, l


def straight(m: int, l: int) -> bool:
    go = quotient(m, l)
    for first in (0, 1):
        for second in (0, 1):
            for one, two in ((0, 0), (1, 0), (0, 1)):
                for times in range(1, m, 2):
                    v, taken = 0, set()
                    for i in range(times):
                        for g, change in ((first, one), (second, two)):
                            g ^= i < change
                            # the first of the two steps goes from an even place to an odd one
                            taken.add((v, g))
                            v = go[g][v][0]
                    if v or len(taken) < 2 * times:
                        continue
                    colour = {(z, g): (z >= m) ^ ((z, g) in taken) for z in range(2 * m) for g in (0, 1)}
                    if cycles(2 * m, go, colour) == [1, 1]:
                        return True
    return False


def squares(m: int, l: int) -> bool:
    go = quotient(m, l)
    corner = {(j, 0) for j in range(l + 1)} | {(j, 1) for j in range(1, l + 1)} | {(m + l, 1)}
    ends = cycles(2 * m, go, exchanged(2 * m, corner))
    assert ends == [gcd(l - 1, m - 1), max(1, gcd(l + 1, m + 1) - 1)]
    size = max(ends) - 1
    for odd in (0, m):
        for gap in (1, 2):
            for start in range(m - gap * (size - 1)):
                taken = set(corner)
                for i in range(size):
                    z = odd + start + gap * i
                    edges = {(z, 0), (z, 1), (go[1][z][0], 0), (go[0][z][0], 1)}
                    if edges & taken:
                        break
                    taken |= edges
                else:
                    if cycles(2 * m, go, exchanged(2 * m, taken)) == [1, 1]:
                        return True
    return False


def main() -> None:
    way, most = sys.argv[1], int(sys.argv[2])
    settled, some = (straight, cases(most)) if way == "--straight" else \
        (squares, (x for x in cases(most) if 2 * x[1] <= x[0]))
    seen, rest = Counter(), []
    for case in some:
        seen[found := settled(*case)] += 1
        if not found:
            rest.append(case)
    print("settled", seen[True], "of", seen.total(), "left (m, l):", rest)


if __name__ == "__main__":
    main()
