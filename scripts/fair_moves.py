# /// script
# requires-python = ">=3.11"
# ///
"""Fair lists of Hamiltonian paths for triads joined by ANY set of major/minor moves.

Generalises `scripts/fair_traversal.py` (three moves P, L, R) to any set S of moves that take a
major triad to a minor one: on a note clock of n notes, move s joins the major triad on r to the minor
triad on r + s. P, L, R are s = 0, 4, 9 on 12 notes; the slide S is 1 (C to C#m), N is 5 (C to
Fm), H is 8 (C to Abm). Every move that commutes with transposition and inversion and changes the
mode is of this form, so these graphs are all the "major/minor" chord graphs. As group graphs:
the Cayley graphs of the dihedral group of order 2n by reflections only (the Haar graphs of the
cyclic group). Connected when the differences of the moves generate the note clock.

**Nested snakes** (ours; the same idea as the "coset-prefix paths" of lnv-louis/math,
`programs/gillibert/RESULTS.md`, G5). Order the moves s_1, …, s_k. The first j
moves generate a subgroup whose cosets ("blocks") number c_j: c_0 = 2n, c_1 = n (single edges),
c_j = gcd(n, s_2 − s_1, …, s_j − s_1). A block of level j is entered at a minor triad and left at
a major triad: walk its level-(j − 1) blocks one after the other, each time taking the move s_j
from the major triad where one block ends to the minor triad where the next begins (the majors
of a block all lead forwards by s_j, so the blocks come in a cycle and each is met once). The
whole graph is the one block of level k. The path uses move s_j exactly c_(j−1) − c_j times.

**Fair.** These counts are the vertices of a polymatroid (rank f(A) = 2n − c_A, J. Edmonds 1970), and equal use lies in it; the script uses an explicit recursive mixture instead (the
note): for a move set S', mix "orderings ending with w", w in S', with weights proportional to
1/(m_w − e_w), where e_w = c_(S'∖w) − c_(S') is how often w is used and m_w = (2n − c_(S'∖w))/(|S'| − 1)
how often each other move is; inside, the orderings of S'∖w are mixed the same way, down to two
moves (both orders, half each). All weights are positive; the mixture uses every move equally,
and the 2n transpositions and inversions spread that over the edges.

Usage:
    uv run scripts/fair_moves.py                 # 12 notes, moves P L R S N H: one snake, the mixture
    uv run scripts/fair_moves.py 12 0 1 4 9      # a note clock and its moves (offsets)
    uv run scripts/fair_moves.py --survey 14 5   # every move set of 2..5 moves on note clocks up to 14

Proved in Lean: `FairMoves.fair_moves` in `MusicConjectures/Paths/FairDihedralMoves.lean`, as a
corollary of the dihedral result `fair_dihedral` (a direct proof with these snakes and weights
was in Lean before and was removed as a repeat).
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd, lcm

NAMES = "C Db D Eb E F Gb G Ab A Bb B".split()
MOVE_NAMES = {0: "P", 4: "L", 9: "R", 1: "S", 5: "N", 8: "H"}  # on 12 notes

Vertex = tuple[str, int]  # ("M", r) major on r, ("m", r) minor on r


def blocks(n: int, moves: list[int]) -> int:
    """How many cosets the reflections of `moves` generate: 2n, n, then a gcd."""
    if not moves:
        return 2 * n
    return reduce(gcd, [(s - moves[0]) % n for s in moves[1:]], n)


def snake(n: int, order: list[int], start: int = 0) -> list[Vertex]:
    """The nested snake for this ordering of the moves, from the minor triad on `start`."""

    def block(j: int, v: int) -> list[Vertex]:
        if j == 1:
            return [("m", v), ("M", (v - order[0]) % n)]
        out: list[Vertex] = []
        cur = v
        count = blocks(n, order[: j - 1]) // blocks(n, order[:j])
        for i in range(count):
            part = block(j - 1, cur)
            out += part
            cur = (part[-1][1] + order[j - 1]) % n  # leave the major by move s_j
        return out

    return block(len(order), start)


def profile(n: int, moves: list[int], path: list[Vertex]) -> dict[int, int]:
    assert len(path) == 2 * n == len(set(path)), "not a Hamiltonian path"
    used = {s: 0 for s in moves}
    for x, y in zip(path, path[1:]):
        major, minor = (x, y) if x[0] == "M" else (y, x)
        s = (minor[1] - major[1]) % n
        assert major[0] == "M" and minor[0] == "m" and s in used, "not an edge"
        used[s] += 1
    return used


def mixture(n: int, moves: tuple[int, ...]) -> dict[tuple[int, ...], Fraction]:
    """Orderings of the moves with positive weights summing to 1, using every move equally."""
    if len(moves) == 1:
        return {moves: Fraction(1)}
    if len(moves) == 2:
        return {moves: Fraction(1, 2), moves[::-1]: Fraction(1, 2)}
    lam = {}
    for w in moves:
        rest = [s for s in moves if s != w]
        e = blocks(n, rest) - blocks(n, list(moves))
        m = Fraction(2 * n - blocks(n, rest), len(moves) - 1)
        assert m > e
        lam[w] = 1 / (m - e)
    total = sum(lam.values())
    out: dict[tuple[int, ...], Fraction] = {}
    for w in moves:
        for order, wt in mixture(n, tuple(s for s in moves if s != w)).items():
            out[order + (w,)] = out.get(order + (w,), 0) + wt * lam[w] / total
    return out


def translate(n: int, g: Vertex, v: Vertex) -> Vertex:
    """Transposition by k (g = ("M", k)) or inversion about k (g = ("m", k)); both keep each move."""
    kind, k = g
    if kind == "M":
        return (v[0], (v[1] + k) % n)
    return ("m" if v[0] == "M" else "M", (k - v[1]) % n)


def check(n: int, moves: tuple[int, ...], edges: bool) -> int:
    """Checks every snake of the mixture, equal use, and (if asked) equal use of every edge."""
    mix = mixture(n, moves)
    total = {s: Fraction(0) for s in moves}
    for order, wt in mix.items():
        used = profile(n, list(moves), snake(n, list(order)))
        for j, s in enumerate(order):
            assert used[s] == blocks(n, list(order[:j])) - blocks(n, list(order[: j + 1]))
        assert wt > 0
        for s in moves:
            total[s] += wt * used[s]
    assert set(total.values()) == {Fraction(2 * n - 1, len(moves))}
    if edges:
        den = lcm(*(w.denominator for w in mix.values()))
        use: Counter[frozenset[Vertex]] = Counter()
        group = [("M", k) for k in range(n)] + [("m", k) for k in range(n)]
        for order, wt in mix.items():
            path = snake(n, list(order))
            for g in group:
                q = [translate(n, g, v) for v in path]
                for a, b in zip(q, q[1:]):
                    use[frozenset((a, b))] += int(wt * den)
        assert len(use) == n * len(moves) and len(set(use.values())) == 1, "not fair"
    return len(mix)


def name(n: int, v: Vertex) -> str:
    root = NAMES[v[1]] if n == 12 else str(v[1])
    return root + ("m" if v[0] == "m" else "")


def show(n: int, moves: tuple[int, ...]) -> None:
    label = (lambda s: MOVE_NAMES.get(s, str(s))) if n == 12 else str
    assert blocks(n, list(moves)) == 1, "these moves do not reach every triad"
    print(f"Note clock {n}, moves {' '.join(label(s) for s in moves)}: {2 * n} triads, {n * len(moves)} edges")
    order = list(moves)
    print("Blocks for the order " + " ".join(label(s) for s in order) + ": "
          + ", ".join(str(blocks(n, order[:j])) for j in range(len(order) + 1)))
    path = snake(n, order)
    used = profile(n, list(moves), path)
    print("Its snake:", " ".join(name(n, v) for v in path))
    print("Moves used:", ", ".join(f"{label(s)} {used[s]}" for s in moves))
    count = check(n, moves, edges=True)
    print(f"Mixture of {count} orderings: every move used {Fraction(2 * n - 1, len(moves))} times per path "
          "on average, and with the 2n transpositions and inversions every edge equally (checked)")


def survey(top: int, most: int) -> None:
    count = 0
    for n in range(3, top + 1):
        for k in range(2, min(most, n) + 1):
            for moves in combinations(range(n), k):
                if moves[0] == 0 and blocks(n, list(moves)) == 1:  # one per shift of the offsets
                    check(n, moves, edges=n <= 9)
                    count += 1
    print(f"{count} connected move sets (2 to {most} moves, note clocks 3 to {top}, offsets from 0): every snake "
          "a Hamiltonian path with the predicted counts, the mixture fair (edge by edge up to 9 notes)")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("clock", nargs="*", type=int, help="n, then the moves (offsets)")
    parser.add_argument("--survey", nargs=2, type=int, metavar=("N", "K"))
    a = parser.parse_args()
    if a.survey:
        survey(*a.survey)
    elif a.clock:
        show(a.clock[0], tuple(s % a.clock[0] for s in a.clock[1:]))
    else:
        show(12, (0, 4, 9, 1, 5, 8))


if __name__ == "__main__":
    main()
