"""Growing an alternating order of Z/n by two rows at a time (a proof step, tested).

An alternating order of Z/n (n odd) has steps alternately +-1 and one of +-a, +-b, the steps +-1
being the dominoes {2j - 1, 2j} (`scripts/alternating_paths.cpp`, and the problem's note,
`notes/problems/gillibert-fair-traversal.md`). Read from 0 it is a walk on the dominoes
j = 1, ..., H (n = 2H + 1, N = H + 1): the walk is *up* at j when it stands on 2j and *down* when
it stands on 2j - 1, and it starts up at j = 0. Write 2A for the even one of a, n - a, and 2B for
b. A move is

- a flip: j -> j +- A (or B), inside 1..H, and the state changes;
- a turn round N places: j -> j - A + N when up and j < A, j -> j + A - N when down and
  j + A > N (state kept);
- a turn round H places: j -> j + A - H when up, j >= 1 and j + A > H, j -> j - A + H when down
  and j < A + 1 (state kept).

A *clean cut for A* at c (A - 1 <= c <= H - A) is a place between c and c + 1 such that the walk
uses every flip {j, j + A} with c - A < j <= c, no flip by B crosses it, and every turn crosses
it. Then the walk grows: push the places above c up by 2A and replace each of those flips by
j -> j + A -> j + 2A -> j + 3A. Every move stays a move (a turn round N or H places becomes a
turn round N + 2A or H + 2A places), the new places are seen once, and the cut is still clean; a
clean cut for B stays clean as well. So

    a walk for (H; A, B) with a clean cut for A and one for B gives a walk for
    (H + 2iA + 2kB; A, B), for all i, k >= 0:

an alternating order of Z/n for the jumps 2A and 2B gives one of Z/(n + 4iA + 4kB) for the same
two jumps. This is growth in two directions only: the prime case with jumps t and 1/t needs the
same step for the other representatives of the jumps (the note).

The script looks for a walk with both cuts (depth-first, exact for the sizes it runs), grows it
by random amounts, and tests each grown order of Z/n from the definition, not from the moves.

Usage:
    uv run scripts/alternating_growth.py            # A, B up to 6, a seed of each parity
    uv run scripts/alternating_growth.py 8          # A, B up to 8 (about 10 s)
"""

from __future__ import annotations

import random
import sys
from math import gcd

Walk = list[tuple[int, bool]]  # (place, up?) after each move; the start (0, up) is left out


def moves(H: int, strides: tuple[int, int], j: int, up: bool):
    """Moves from place j: (new place, new state, kind); kind 0, 1: a flip by A, B; 2: a turn."""
    N = H + 1
    for which, s in enumerate(strides):
        if j + s <= H:
            yield j + s, not up, which
        if j - s >= 1:
            yield j - s, not up, which
        if up and j - s < 0:
            yield j - s + N, True, 2
        if not up and j + s > N:
            yield j + s - N, False, 2
        if up and j >= 1 and j + s > H:
            yield j + s - H, True, 2
        if not up and j - s < 1:
            yield j - s + H, False, 2


def seed(H: int, A: int, B: int, limit: int = 200_000) -> tuple[Walk, int, int] | None:
    """A walk for (H; A, B) with a clean cut for A at cA and one for B at cB, if one is found."""
    strides = (A, B)
    for cA in range(A - 1, H - A + 1):
        for cB in range(B - 1, H - B + 1):
            if abs(cA - cB) < max(A, B):
                continue
            cuts = (cA, cB)
            seen = [False] * (H + 1)
            walk: Walk = []
            used = [0, 0]
            budget = [limit]

            def go(j: int, up: bool) -> bool:
                if len(walk) == H:
                    return used == [A, B]
                budget[0] -= 1
                if budget[0] < 0:
                    return False
                for y, state, kind in moves(H, strides, j, up):
                    if seen[y]:
                        continue
                    lo, hi = min(j, y), max(j, y)
                    over = [lo <= c < hi for c in cuts]
                    if kind == 2 and not all(over):
                        continue
                    if kind != 2 and over[1 - kind]:
                        continue
                    add = kind != 2 and over[kind]
                    seen[y] = True
                    walk.append((y, state))
                    used[kind % 2] += add
                    if go(y, state):
                        return True
                    used[kind % 2] -= add
                    walk.pop()
                    seen[y] = False
                return False

            if go(0, True):
                return walk, cA, cB
    return None


def grow(walk: Walk, stride: int, c: int) -> Walk:
    """Two more rows of `stride` places above the cut at c."""
    out: Walk = []
    j, up = 0, True
    for y, state in walk:
        if abs(y - j) == stride and state != up and min(j, y) <= c < max(j, y):
            step = stride if y > j else -stride
            base = j if j <= c else j + 2 * stride
            out += [(base + step, not up), (base + 2 * step, up)]
        out.append((y if y <= c else y + 2 * stride, state))
        j, up = y, state
    return out


def order(walk: Walk) -> list[int]:
    """The residues in the order of the walk: 0, then each domino entered and left."""
    xs = [0]
    for j, up in walk:
        xs += [2 * j - 1, 2 * j] if up else [2 * j, 2 * j - 1]
    return xs


def check(n: int, a: int, b: int, xs: list[int]) -> bool:
    """From the definition: every residue once; from 0, a jump, then the rest of a domino."""
    if sorted(xs) != list(range(n)):
        return False
    jumps = {a, n - a, b, n - b}
    for k in range(0, n - 1, 2):
        x, y, z = xs[k], xs[k + 1], xs[k + 2]
        if (y - x) % n not in jumps or {y, z} != {y, y + 1 if y % 2 else y - 1}:
            return False
    return True


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    rng = random.Random(1)
    failed = False
    for A in range(1, bound + 1):
        for B in range(A + 1, bound + 1):
            if gcd(A, B) > 1:
                continue
            seeds = {}
            for H in range(A + 2 * B - 1, 4 * (A + B)):
                if H % 2 not in seeds and gcd(gcd(2 * A, 2 * B), 2 * H + 1) == 1:
                    found = seed(H, A, B)
                    if found:
                        seeds[H % 2] = (H, *found)
                if len(seeds) == 2:
                    break
            line = f"A={A} B={B} (jumps {2 * A}, {2 * B}):"
            for parity in (0, 1):
                if parity not in seeds:
                    line += " no seed found with H " + ("even;" if parity == 0 else "odd;")
                    continue
                H0, walk0, cA0, cB0 = seeds[parity]
                tested = 0
                for _ in range(20):
                    H, walk, cA, cB = H0, walk0, cA0, cB0
                    for _ in range(rng.randint(1, 6)):
                        if rng.random() < 0.5:
                            walk, H = grow(walk, A, cA), H + 2 * A
                            cB += 2 * A if cB > cA else 0
                        else:
                            walk, H = grow(walk, B, cB), H + 2 * B
                            cA += 2 * B if cA > cB else 0
                    n = 2 * H + 1
                    ok = len(walk) == H and check(n, 2 * A, 2 * B, order(walk))
                    failed |= not ok
                    tested += ok
                line += f" seed n={2 * H0 + 1}, {tested}/20 grown orders pass;"
            print(line)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
