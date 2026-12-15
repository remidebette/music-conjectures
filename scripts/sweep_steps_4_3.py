# /// script
# requires-python = ">=3.11"
# ///
"""Steps 4 and 3 (the Tonnetz's note grid): the regions on 12 notes counted by a sweep.

The note of the cell (a, b) is 4a + 3b on the 12-note clock (`noteLattice 12 4 3`). On the
square pads a cell touches (a ± 1, b) and (a, b ± 1); on the hexagonal pads also ±(1, 1).
Give each cell the whole number f = 4a + 3b. Cells of one value are the moves of one cell by
t = (3, -4). Touching cells have values 4 or 3 apart (and 7 on hexagonal pads).

The sweep reads a region along f from its lowest cell, values 0 .. 7 * 12 - 1. Its state is a
window of the last 7 values, plus the set of notes used. For each value of the window it keeps:
- whether there is a cell;
- the cell's place, in turns of t counted from the last cell;
- which cells are already joined.

A new cell is placed at most one turn from where it would touch a window cell whose value is a
step away. It is placed at most `far` turns from the other window cells.
- The square pads need far = 1 and give 747 (`Regions/TwelveNotes`).
- The hexagonal pads need far = 3 and give 3487 (`Regions/TwelveHex`); far = 2 gives only 3463.
Those bounds are observed. With `walk` in place of a number, the bounds are proved ones: for
each gap d, the turns that walks of at most 11 touching steps can make (two cells of a region of
12 cells are joined by such a path). See `notes/problems/mo-92966.md`, "Steps 4 and 3 by a
sweep".

Usage:
    uv run scripts/sweep_steps_4_3.py sq 1
    uv run scripts/sweep_steps_4_3.py hex 3
    uv run scripts/sweep_steps_4_3.py sq walk
    uv run scripts/sweep_steps_4_3.py hex walk
"""

from __future__ import annotations

import sys
import time

HEX = sys.argv[1] == "hex"
WALK = sys.argv[2] == "walk"
M = 12
ADJ = {4: (1, 0), 3: (0, 1)}
if HEX:
    ADJ[7] = (1, 1)
W = max(ADJ)


def kof(d: int, vec: tuple[int, int]) -> int:
    """The turns k with vec = (d, -d) + k t."""
    a = vec[0] - d
    assert a % 3 == 0
    return a // 3


ADJK = {d: kof(d, v) for d, v in ADJ.items()}


def walk_ranges(length: int) -> dict[int, tuple[int, int]]:
    """For each d = 1 .. W, the least and largest k(w) - k(u) over walks of at most `length`
    steps from a value u to u + d, each step a touching step (its turns are `ADJK`)."""
    steps = {**ADJK, **{-d: -k for d, k in ADJK.items()}}
    cur = {(0, 0)}
    seen = set(cur)
    for _ in range(length):
        cur = {(e + d, s + k) for (e, s) in cur for d, k in steps.items()}
        seen |= cur
    return {d: (min(s for e, s in seen if e == d), max(s for e, s in seen if e == d))
            for d in range(1, W + 1)}


if WALK:
    RANGE = walk_ranges(M - 1)
    CAP = max(max(-lo, hi) for lo, hi in RANGE.values())
else:
    CAP = int(sys.argv[2])
    RANGE = {d: (-CAP, CAP) for d in range(1, W + 1)}


def norm(win):
    """Places counted from the last cell, pieces numbered in order."""
    k0 = [c for c in win if c][-1][0]
    ren: dict[int, int] = {}
    out = []
    for c in win:
        if c is None:
            out.append(None)
        else:
            ren.setdefault(c[1], len(ren))
            out.append((c[0] - k0, ren[c[1]]))
    return tuple(out)


cache: dict = {}


def step(s, letter):
    key = (s, letter)
    if key not in cache:
        cache[key] = _step(s, letter)
    return cache[key]


def _step(s, letter):
    if s == "D":
        return "D" if letter is None else None
    comps = {c[1] for c in s if c}
    if letter is None:
        new = s[1:] + (None,)
        left = {c[1] for c in new if c}
        if not left:
            return "D" if len(comps) == 1 else None
        return norm(new) if left == comps else None
    last = max(i for i in range(W) if s[i])
    kn = s[last][0] + letter
    fresh = max(comps) + 1
    joined = set()
    for i in range(W):
        if s[i]:
            d = W - i
            rel = kn - s[i][0]
            if d in ADJ:
                t = rel - ADJK[d]
                if abs(t) > 1:
                    return None
                if t == 0:
                    joined.add(s[i][1])
            elif not RANGE[d][0] <= rel <= RANGE[d][1]:
                return None
    pc = lambda p: fresh if p in joined else p
    new = tuple(None if c is None else (c[0], pc(c[1])) for c in s[1:]) + ((kn, fresh),)
    if {c[1] for c in new if c} != {pc(p) for p in comps} | {fresh}:
        return None
    return norm(new)


def acc(s) -> bool:
    return s == "D" or len({c[1] for c in s if c}) == 1


def main() -> None:
    t0 = time.time()
    letters = range(-CAP - 2, CAP + 3)
    start = (None,) * (W - 1) + ((0, 0),)
    cur = {(start, 1): 1}
    total = 0
    maxst = 0
    for v in range(1, W * M):
        nxt: dict = {}
        for (s, mask), c in cur.items():
            if bin(mask).count("1") == M:
                if acc(s):
                    total += c
                continue
            a = step(s, None)
            if a is not None and a != "D":
                nxt[(a, mask)] = nxt.get((a, mask), 0) + c
            bit = 1 << (v % M)
            if not mask & bit:
                for lt in letters:
                    n = step(s, lt)
                    if n is not None:
                        nxt[(n, mask | bit)] = nxt.get((n, mask | bit), 0) + c
        cur = nxt
        maxst = max(maxst, len(cur))
    for (s, mask), c in cur.items():
        if bin(mask).count("1") == M and acc(s):
            total += c
    print(sys.argv[1], "bounds", RANGE, "count", total, "largest frontier", maxst,
          f"({time.time() - t0:.1f} s)")


if __name__ == "__main__":
    main()
