# /// script
# requires-python = ">=3.11"
# ///
"""Fair families of Hamiltonian paths on the triad graphs of every note clock: the snakes.

Gillibert's fair traversal question (Left to Solve `gillibert-fair-traversal`; see
`notes/problems/gillibert-fair-traversal.md`): does every connected vertex-transitive graph have a
list of Hamiltonian paths that uses every edge the same number of times?

The graphs here are the triad graphs of `scripts/backbite.py`: on a note clock of n notes, the n major
and n minor triads of a shape (a major third t and a fifth f), major r joined to minor r (P),
minor r + t (L) and minor r + t - f (R). Moves are named by these labels. The graph is connected
when gcd(n, t, f) = 1. As a group graph it is the Cayley graph of the dihedral group of order 2n by
three reflections (B. Alspach and C.-Q. Zhang, Ars Combin. 28 (1989), pp. 106-107, read by our
bibliography search).

**The snake** (our construction). Fix one move w; the other two, y and z, alternate along cycles
("rings"): there are d = gcd(n, c_y - c_z) of them, each of 2n/d triads (c_x the offset of move x
above). The w-edges join the rings in a cycle of rings (Alspach and Zhang's brick product). Walk a
whole ring except one step, take one w step to the next ring, walk it, and so on: a Hamiltonian
path with d - 1 w-steps. Leaving out a y step or a z step in each ring, the path uses n - j steps
y and n - d + j steps z, for any j = 0..d.

**Fair.** Take, for each move w, the snake with j = d/2 (or the two with j = (d - 1)/2 and
(d + 1)/2, half each), weighted 1 / (2(n + 1) - 3d). These weights make the three moves equally
used; then all 2n left translations of the weighted list (which keep each move's label) use every
edge equally. `--survey` checks this on every shape of every note clock up to N, the integer family
edge by edge up to `--edges` notes.

Usage:
    uv run scripts/fair_traversal.py                  # the 24 triads: rings, snakes, the fair list
    uv run scripts/fair_traversal.py --clock 19 4 11  # another note clock and shape: n, third, fifth
    uv run scripts/fair_traversal.py --survey 150     # every shape of every note clock up to 150 notes
    uv run scripts/fair_traversal.py --exhaustive 13  # independent check: all paths, small note clocks
    uv run scripts/fair_traversal.py --wu-peng        # the 120-vertex graph of backbite_stuck.py

`--exhaustive N`: lists every Hamiltonian path from one triad (every path is a translate of one
of those) and checks that equal use of the three moves lies in the convex hull of their counts,
which is the same as fairness for these graphs (translations, as above); for N up to 13 in about
a minute. `--wu-peng`: P. Wu and Q. Peng's graph G_20 (the stuck backbite example) has two kinds
of edges; snakes give Hamiltonian paths with 1 and with 60 of its 60 swap edges, so it is fair.

Nothing here is proved in Lean. The proof on paper is in the note.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path as FilePath

sys.path.insert(0, str(FilePath(__file__).parent))

MOVES = "PLR"
NAMES = "C Db D Eb E F Gb G Ab A Bb B".split()


def offsets(n: int, third: int, fifth: int) -> tuple[int, int, int]:
    """Minor triad reached from major r by P, L, R: r + offset."""
    return (0, third % n, (third - fifth) % n)


class Triads:
    """Vertex r: major triad on r; vertex n + m: minor triad on m."""

    def __init__(self, n: int, third: int, fifth: int):
        self.n, self.c = n, offsets(n, third, fifth)

    def step(self, v: int, move: int) -> int:
        n, c = self.n, self.c[move]
        return n + (v + c) % n if v < n else (v - n - c) % n

    def name(self, v: int) -> str:
        """Note names on 12 (C = 0), numbers on other note clocks; "m" marks a minor triad."""
        root = NAMES[v % self.n] if self.n == 12 else str(v % self.n)
        return root if v < self.n else root + "m"

    def label(self, u: int, v: int) -> int:
        (move,) = [x for x in range(3) if self.step(u, x) == v]
        return move

    def rings(self, w: int) -> list[list[int]]:
        """The cycles of the two moves other than w, each listed from a minor triad."""
        y, z = [x for x in range(3) if x != w]
        seen: set[int] = set()
        out = []
        for start in range(self.n, 2 * self.n):
            if start in seen:
                continue
            ring, v, move = [start], start, y
            while True:
                v = self.step(v, move)
                move = z if move == y else y
                if v == start:
                    break
                ring.append(v)
            seen.update(ring)
            out.append(ring)
        return out

    def snake(self, w: int, omit_y: list[bool]) -> list[int]:
        """Ring after ring, each walked except one step (a y step where omit_y says so, else a
        z step), with one w step between rings."""
        y, z = [x for x in range(3) if x != w]
        d = gcd(self.c[y] - self.c[z], self.n)
        cur, path = self.n, [self.n]  # start on the minor triad on 0
        for r in range(d):
            move = z if omit_y[r] else y  # leave by the other move: the omitted step closes the ring
            for _ in range(2 * self.n // d - 1):
                cur = self.step(cur, move)
                path.append(cur)
                move = z if move == y else y
            if r < d - 1:
                cur = self.step(cur, w)
                path.append(cur)
        return path

    def profile(self, path: list[int]) -> list[int]:
        assert len(path) == 2 * self.n == len(set(path)), "not a Hamiltonian path"
        p = [0, 0, 0]
        for u, v in zip(path, path[1:]):
            p[self.label(u, v)] += 1
        return p

    def translate(self, g: int, v: int) -> int:
        """Left translation by the group element g (a vertex), as a map of triads: transposition
        by g for a major g, inversion about g for a minor g (the T/I group; it keeps P, L, R)."""
        n = self.n
        sign_g, k_g = (1, g) if g < n else (-1, g - n)
        sign_v, k_v = (1, v) if v < n else (-1, v - n)
        k = (sign_g * k_v + k_g) % n
        return k if sign_g * sign_v == 1 else n + k

    def fair_list(self) -> list[tuple[int, list[int]]]:
        """The balanced snakes, with integer weights making the three moves equally used."""
        out = []
        for w in range(3):
            y, z = [x for x in range(3) if x != w]
            d = gcd(self.c[y] - self.c[z], self.n)
            weight = Fraction(1, 2 * (2 * (self.n + 1) - 3 * d))
            for j in (d // 2, d // 2) if d % 2 == 0 else ((d - 1) // 2, (d + 1) // 2):
                out.append((weight, self.snake(w, [True] * j + [False] * (d - j))))
        den = lcm(*(f.denominator for f, _ in out))
        return [(int(f * den), p) for f, p in out]

    def check_fair(self) -> tuple[int, int]:
        """Every edge's use by the fair list and its translates; returns (edges, the common count)."""
        use: Counter[frozenset[int]] = Counter()
        for weight, path in self.fair_list():
            for g in range(2 * self.n):
                q = [self.translate(g, v) for v in path]
                for u, v in zip(q, q[1:]):
                    self.label(u, v)  # fails unless an edge
                    use[frozenset((u, v))] += weight
        edges = {frozenset((v, self.step(v, x))) for v in range(self.n) for x in range(3)}
        assert set(use) == edges and len(set(use.values())) == 1, "not fair"
        return len(edges), next(iter(use.values()))


def balanced(profiles: list[list[int]], total: int) -> bool:
    """Is (total/3, total/3, total/3) a convex combination of the profiles? (2D hull test.)"""
    pts = sorted({(3 * p[0], 3 * p[1]) for p in profiles})
    q = (total, total)

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    if len(pts) < 3:
        return False
    hull: list[tuple[int, int]] = []
    for seq in (pts, pts[::-1]):
        part: list[tuple[int, int]] = []
        for p in seq:
            while len(part) >= 2 and cross(part[-2], part[-1], p) <= 0:
                part.pop()
            part.append(p)
        hull += part[:-1]
    return all(cross(hull[i], hull[(i + 1) % len(hull)], q) >= 0 for i in range(len(hull)))


def shapes(n: int):
    """Every shape (third, fifth) of a note clock whose triad graph is simple and connected (shapes
    giving the same graph are all listed)."""
    for t in range(1, n):
        for f in range(1, n):
            c = offsets(n, t, f)
            if len(set(c)) == 3 and gcd(gcd(t, f), n) == 1:
                yield t, f


def show(n: int, third: int, fifth: int) -> None:
    g = Triads(n, third, fifth)
    print(f"Note clock {n}, third {third}, fifth {fifth}: {2 * n} triads, {3 * n} edges, each path {2 * n - 1} steps")
    for w in range(3):
        rings = g.rings(w)
        others = "".join(MOVES[x] for x in range(3) if x != w)
        print(f"\nFix {MOVES[w]}: {len(rings)} {others} ring(s) of {len(rings[0])} triads")
        for ring in rings[:4]:
            print("   ", " ".join(g.name(v) for v in ring))
        d = len(rings)
        for j in range(d + 1):
            p = g.profile(g.snake(w, [True] * j + [False] * (d - j)))
            print(f"    snake leaving out {j} {others[0]} step(s): uses P, L, R {p[0]}, {p[1]}, {p[2]} times")
    fam = g.fair_list()
    print("\nThe fair list: " + ", ".join(f"{wt} x {g.profile(p)}" for wt, p in fam))
    edges, k = g.check_fair()
    total = sum(wt for wt, _ in fam) * 2 * n
    print(f"With its {2 * n} translations: {total} paths, every one of the {edges} edges used {k} times")


def survey(top: int, edges_up_to: int) -> None:
    built = 0
    for n in range(3, top + 1):
        kinds = set()
        for t, f in shapes(n):
            g = Triads(n, t, f)
            if frozenset(g.c) in kinds:
                continue  # the same graph, moves renamed
            kinds.add(frozenset(g.c))
            prof = []
            for w in range(3):
                y, z = [x for x in range(3) if x != w]
                d = gcd(g.c[y] - g.c[z], n)
                if n <= 40:
                    for j in range(d + 1):
                        p = g.profile(g.snake(w, [True] * j + [False] * (d - j)))
                        e = [0, 0, 0]
                        e[w], e[y], e[z] = d - 1, n - j, n - d + j
                        assert p == e, (n, t, f, w, j, p)
                        built += 1
                for j in range(d + 1):
                    e = [0, 0, 0]
                    e[w], e[y], e[z] = d - 1, n - j, n - d + j
                    prof.append(e)
            assert balanced(prof, 2 * n - 1), (n, t, f)
            if n <= edges_up_to:
                g.check_fair()
    print(f"Note clocks 3 to {top}, every connected shape: equal use is in the hull of the snakes' counts")
    print(f"{built} snakes built and checked (note clocks up to 40); the integer list checked edge by edge up to {edges_up_to} notes")


def exhaustive(top: int) -> None:
    for n in range(3, top + 1):
        kinds = set()
        for t, f in shapes(n):
            g = Triads(n, t, f)
            key = tuple(sorted(g.c))
            if key in kinds:
                continue
            kinds.add(key)
            profiles: set[tuple[int, int, int]] = set()
            count = 0
            path = [0]
            seen = [False] * (2 * n)
            seen[0] = True
            used = [0, 0, 0]

            def extend() -> None:
                nonlocal count
                if len(path) == 2 * n:
                    profiles.add(tuple(used))
                    count += 1
                    return
                for x in range(3):
                    v = g.step(path[-1], x)
                    if not seen[v]:
                        seen[v] = True
                        used[x] += 1
                        path.append(v)
                        extend()
                        path.pop()
                        used[x] -= 1
                        seen[v] = False

            extend()
            ok = balanced([list(p) for p in profiles], 2 * n - 1)
            print(f"note clock {n}, offsets {key}: {count} paths from one triad, {len(profiles)} profiles, fair: {ok}")
            assert ok


def wu_peng() -> None:
    import backbite_stuck as B

    layers = B.LAYERS
    n = 6 * layers
    swap = [6 * (v // 6) + B.INDEX[B.times(B.S3[v % 6], B.SWAP)] for v in range(n)]
    up = [6 * ((v // 6 + 1) % layers) + B.INDEX[B.times(B.S3[v % 6], B.TURN)] for v in range(n)]
    down = [0] * n
    for v in range(n):
        down[up[v]] = v

    def walk(start: int, first: list[int], second: list[int], length: int) -> list[int]:
        out, v = [start], start
        for i in range(length - 1):
            v = (first if i % 2 == 0 else second)[v]
            out.append(v)
        return out

    # Few swaps: the "up" edges make two rings of 60; walk one, swap once, walk the other.
    ring = walk(0, up, up, 60)
    low = ring + walk(swap[ring[-1]], up, up, 60)
    # Many swaps: swap and up alternate along rings of 40 (three rings); join them by "down" steps.
    best = None
    for s in range(n):
        path = walk(s, swap, up, 40)
        for _ in range(2):
            path += walk(down[path[-1]], swap, up, 40)
        if len(set(path)) == n:
            best = path
            break
    adj = B.graph()
    for p in (low, best):
        assert p is not None and len(set(p)) == n and all(v in adj[u] for u, v in zip(p, p[1:]))
    count = [sum(swap[u] == v for u, v in zip(p, p[1:])) for p in (low, best)]
    print(f"G_{layers}: {n} vertices, {n // 2} swap edges and {n} other edges; equal use needs {n - 1}/3 swaps per path")
    print(f"Snakes found with {count[0]} and {count[1]} swaps: equal use lies between, so G_{layers} is fair")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--clock", nargs=3, type=int, metavar=("N", "THIRD", "FIFTH"))
    parser.add_argument("--survey", type=int, metavar="N")
    parser.add_argument("--edges", type=int, default=40, help="with --survey: check edge by edge up to this note clock")
    parser.add_argument("--exhaustive", type=int, metavar="N")
    parser.add_argument("--wu-peng", action="store_true")
    a = parser.parse_args()
    if a.survey:  # about 3 min for 150
        survey(a.survey, a.edges)
    elif a.exhaustive:
        exhaustive(a.exhaustive)
    elif a.wu_peng:
        wu_peng()
    else:
        show(*(a.clock or (12, 4, 7)))


if __name__ == "__main__":
    main()
