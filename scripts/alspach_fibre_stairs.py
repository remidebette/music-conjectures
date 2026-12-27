# /// script
# requires-python = ">=3.10"
# ///
"""Two steps equal to their own opposite, 4 n elements, n even: a start that serves for a step of even index.

Kept as a record: MusicConjectures/Paths/SquareBundleAll.lean now settles every group with two such steps. The Lean files
FibreCorner, FibreDirect, FibreEven, FibreSquare, FibreOpposite, FibreStairs, OwnOppositeLayers, OwnPattern and OwnSheets
that this family of scripts names are in the git history only.

K is 0, a, b, a + b. The quotient by K is laid out in C columns, the cosets of the multiples of r, with L classes each;
s goes from a column to the next one, and C s = g r. So r has index C, and s has index D = gcd(g, L). The colours start
as the columns (r) and the rows (s). One square is switched between any two neighbour columns, at the heights
0, 1, 0, 1, ..., then 0, 1, 2, ..., T - 2, where T is D or D + 1, the even one, and at least 2.

FibreStairs.lean proves, for all sizes, that this start serves. This script tried it first, and tells which squares there
are. It counts g = 0 apart, where the quotient is a product of a cycle of C classes by one of L.

`python scripts/alspach_fibre_stairs.py 12 24` takes each even C up to 12, each L up to 24, each g with D <= C, and each way
in which r and s reach a or b. It checks that the two colours are Hamilton cycles of the quotient, and that one of them
closes at a or b (FibreDirection.lean, isHamiltonDecomposableInto_of_odd_shift) or that some alternating square has the
directions and the lifts asked by FibreSquare.lean (its two edges on the second tour point the same way) or by
FibreOpposite.lean (they point opposite ways). It counts the two apart. That the corners of the square are far enough
from each other for these theorems is not checked.

A computation on these sizes, not a proof.
"""
import sys
from collections import Counter
from math import gcd


def heights(columns: int, index: int) -> list[int]:
    top = max(2, index + index % 2)
    return [i % 2 for i in range(columns - top)] + list(range(top - 1))


def steps(size: int, columns: int, g: int, es: int, er: int) -> tuple[list, list]:
    """For each class the class reached by s, by r, and 1 if the step gains a or b, for chosen representatives."""
    s, r = [], []
    for c in range(columns):
        for h in range(size):
            r.append((c * size + (h + 1) % size, er * (h == size - 1)))
            k = h + g
            s.append(((c + 1) * size + h, 0) if c < columns - 1 else (k % size, (es + er * (k // size)) % 2))
    return s, r


def tour(n: int, edges: dict) -> tuple[list, dict, int] | None:
    """The closed walk on the edges: the part gained at each class, the direction of each edge, the part at the end."""
    near = [[] for _ in range(n)]
    for e, (v, w, part) in edges.items():
        near[v].append((w, part, e, 1))
        near[w].append((v, part, e, -1))
    gained, way, v, now, last = [None] * n, {}, 0, 0, None
    for _ in range(n):
        if gained[v] is not None:
            return None
        gained[v] = now
        v, part, last, sign = next(e for e in near[v] if e[2] != last)
        now ^= part
        way[last] = sign
    return (gained, way, now) if v == 0 else None


def test(size: int, columns: int, g: int, es: int, er: int) -> str:
    go, n = steps(size, columns, g, es, er), size * columns
    colour = {(v, k): k for v in range(n) for k in (0, 1)}
    for c, h in enumerate(heights(columns, gcd(g, size))):
        v = c * size + h
        square = [(v, 0), (go[0][v][0], 1), (go[1][v][0], 0), (v, 1)]
        if [colour[e] for e in square] != [0, 1, 0, 1]:
            return "no square to switch"
        for e in square:
            colour[e] ^= 1
    tours = [tour(n, {(v, k): (v, *go[k][v]) for (v, k), c in colour.items() if c == x}) for x in (0, 1)]
    if None in tours:
        return "not two Hamilton cycles"
    if tours[0][2] or tours[1][2]:
        return "a or b at the end"
    squares = set()
    for z in range(n):
        for k in (0, 1):
            (far, up), (side, along) = go[1 - k][z], go[k][z]
            one, two, x = (z, k), (far, k), colour[z, k]
            if not x == colour[two] != colour[z, 1 - k] == colour[side, 1 - k]:
                continue
            (gained, way, _), (other, turn, _) = tours[x], tours[1 - x]
            if (way[one] == way[two]) == (gained[z] == gained[far] ^ up) and other[z] != other[side] ^ along:
                squares.add(turn[z, 1 - k] == turn[side, 1 - k])
    return ("no suitable square" if not squares else
            "a suitable square, the same way on the second tour" if True in squares else
            "a suitable square, opposite ways on the second tour")


def main() -> None:
    columns, most = map(int, sys.argv[1:3])
    found = Counter(("g = 0" if g == 0 else "g not 0", test(size, c, g, *part))
                    for c in range(2, columns + 1, 2) for size in range(4, most + 1)
                    for g in range(size) if gcd(g, size) <= c
                    for part in ((0, 1), (1, 0), (1, 1)))
    print(sum(found.values()), "cases")
    for how, n in sorted(found.items()):
        print(" ", *how, n, sep="  ")


if __name__ == "__main__":
    main()
