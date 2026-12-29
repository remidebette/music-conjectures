# /// script
# requires-python = ">=3.10"
# ///
"""Four pieces that grow in two directions, for MusicConjectures/Paths/GridBlocks.lean.

The places are a row, a column and a note of a small note clock K. Each step stays, or goes up one row,
or goes to the next column. The pieces are a start, columns to insert beside it, rows to insert above
it, and a tile where the two cross. In the tile each strand goes straight across.

1. `python scripts/alspach_grid.py --search 4 300`: `s` goes round K = ZMod 4, `r` goes up and `t` to the
   side; looks for four pieces for 300 seconds, and adds them to scripts/alspach_grid.json.
2. `... --lean`: writes MusicConjectures/Paths/GridQuads.lean from that file.

The search starts from the tile, repeated, and exchanges the colours of the sides of a square. It keeps
the edges that leave the last row and the last column, so the four pieces fit together.

Computation; Lean checks the pieces.
"""
import json
import math
import random
import sys
import time
from pathlib import Path

DATA = Path(__file__).with_name("alspach_grid.json")
LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths" / "GridQuads.lean"
Step = tuple[int, int, int]  # rows up, columns to the side, place in K


class Sheet:
    """`rows` x `cols` places x ZMod k. Where a direction is open, the colours are strands across it."""

    def __init__(self, k: int, steps: list[Step], rows: int, cols: int, opened: tuple[int, int]) -> None:
        self.size, self.opened = rows * cols * k, opened
        self.go = [[0] * self.size for _ in range(3)]
        self.back = [[0] * self.size for _ in range(3)]
        self.across = [[False] * self.size for _ in range(3)]
        self.last = [[False] * self.size for _ in range(3)]
        for i, (up, side, e) in enumerate(steps):
            for v in range(self.size):
                r, c, q = v // (cols * k), v // k % cols, v % k
                w = ((r + up) % rows * cols + (c + side) % cols) * k + (q + e) % k
                self.go[i][v], self.back[i][w] = w, v
                self.last[i][v] = r + up == rows or c + side == cols
                self.across[i][v] = bool(r + up == rows and opened[0] or c + side == cols and opened[1])

    def follow(self, col: list, v: int, c: int, last: tuple | None) -> tuple[int, int, int]:
        for i in range(3):
            if col[i][v] == c and (i, v) != last:
                return i, v, 1
            if col[i][u := self.back[i][v]] == c and (i, u) != last:
                return i, u, -1
        raise AssertionError

    def strand(self, col: list, i: int, u: int) -> tuple[list[int], list[int], bool]:
        """From an edge that enters: the moves, the places, and whether it leaves where it enters."""
        c, v, last, moves, places = col[i][u], self.go[i][u], (i, u), [], []
        while True:
            places.append(v)
            j, x, way = self.follow(col, v, c, last)
            moves.append(2 * j + (way < 0))
            last = (j, x)
            if self.across[j][x]:
                return moves, places, way > 0 and last == (i, u)
            v = self.go[j][x] if way > 0 else x

    def cost(self, col: list, c: int) -> float:
        seen = [False] * self.size
        if not any(self.opened):
            tours = 0
            for first in range(self.size):
                if not seen[first]:
                    tours, v, last = tours + 1, first, None
                    while v != first or last is None:
                        seen[v] = True
                        i, u, way = self.follow(col, v, c, last)
                        last, v = (i, u), self.go[i][u] if way > 0 else u
            return tours - 1
        bad, some = 0, False
        for i in range(3):
            for u in range(self.size):
                if self.across[i][u] and col[i][u] == c:
                    _, places, straight = self.strand(col, i, u)
                    some, bad = True, bad + (not straight)
                    for v in places:
                        seen[v] = True
        return bad + (self.size - sum(seen)) / 2 + 5 * (not some)

    def solve(self, seconds: float, rng: random.Random, begin: list | None = None) -> list | None:
        """Exchanges on squares until each colour is one tour, or straight strands. With `begin`, keeps the
        edges that leave the last row and the last column."""
        col = [x[:] for x in begin] if begin else [[i] * self.size for i in range(3)]
        now, end = [self.cost(col, c) for c in range(3)], time.time() + seconds
        while sum(now):
            if time.time() > end:
                return None
            (i, j), v = rng.sample(range(3), 2), rng.randrange(self.size)
            y, x = self.go[j][v], self.go[i][v]
            p, q = col[i][v], col[j][v]
            if p == q or col[i][y] != p or col[j][x] != q or v in (x, y):
                continue
            if begin and (self.last[i][v] or self.last[i][y] or self.last[j][v] or self.last[j][x]):
                continue
            col[i][v] = col[i][y] = q
            col[j][v] = col[j][x] = p
            new = now[:]
            new[p], new[q] = self.cost(col, p), self.cost(col, q)
            rise = sum(new) - sum(now)
            if rise <= 0 or rng.random() < math.exp(-rise / 0.8):
                now = new
            else:
                col[i][v] = col[i][y] = p
                col[j][v] = col[j][x] = q
        return col


def repeat(col: list, k: int, rows: int, cols: int, up: int, side: int) -> list:
    return [[x[(r % rows * cols + c % cols) * k + q] for r in range(up * rows) for c in range(side * cols)
             for q in range(k)] for x in col]


def search(k: int, steps: list[Step], seconds: float) -> dict | None:
    rng, end = random.Random(1), time.time() + seconds
    while time.time() < end:
        if not (tile := Sheet(k, steps, 2, 2, (1, 1)).solve(seconds / 4, rng)):
            return None
        found = [tile]
        for rows, cols, opened in ((4, 2, (0, 1)), (2, 4, (1, 0)), (4, 4, (0, 0))):
            begin = repeat(tile, k, 2, 2, rows // 2, cols // 2)
            if not (more := Sheet(k, steps, rows, cols, opened).solve(4, rng, begin)):
                break
            found.append(more)
        else:
            return {"k": k, "steps": steps, **dict(zip("CDBS", found))}
    return None


def closed_walk(sheet: Sheet, col: list, c: int, wrap: list[bool]) -> list[int]:
    """All round the start from its first place, with 6 and 7 between the last row and the first."""
    v, last, moves = 0, None, []
    while v or last is None:
        i, u, way = sheet.follow(col, v, c, last)
        crosses = wrap[u] and sheet_up[i]
        moves += [7] * (crosses and way < 0) + [2 * i + (way < 0)] + [6] * (crosses and way > 0)
        last, v = (i, u), sheet.go[i][u] if way > 0 else u
    return moves


sheet_up = [0, 0, 0]


def quad_lean(quad: dict) -> str:
    k, steps = quad["k"], quad["steps"]
    sheet_up[:] = [s[0] for s in steps]
    name = "quad" + str(k)

    def numbers(values: list[int], indent: str) -> str:
        text, line = "", "["
        for i, x in enumerate(values):
            word = f"{x}" + (", " if i + 1 < len(values) else "]")
            if len(indent) + len(line) + len(word) > 98:
                text, line = text + line.rstrip() + "\n" + indent, " "
            line += word
        return text + line + ("]" if not values else "")

    def table(field: str, rows: int, cols: int) -> str:
        col, w = quad[field], cols * k
        return f"  {field} := [\n" + ",\n".join("      [" + ",\n       ".join(
            numbers(col[i][r * w:(r + 1) * w], " " * 7) for i in range(3)) + "]" for r in range(rows)) + "]\n"

    def walks(field: str, piece: str, rows: int, cols: int, opened: tuple[int, int], up: bool) -> str:
        """The strands that enter each place, below if `up`, else on the left."""
        sheet, out = Sheet(k, steps, rows, cols, opened), []
        for i in range(3):
            some = steps[i][0] if up else steps[i][1]
            firsts = [((rows - 1) * cols + j) * k + q for j in range(cols) for q in range(k)] if up else \
                [(r * cols + cols - 1) * k + q for r in range(rows) for q in range(k)]
            out.append([sheet.strand(quad[piece], i, u)[0] for u in firsts] if some else [])
        return f"  {field} := ![\n" + ",\n".join("      [" + ",\n       ".join(
            numbers(x, " " * 7) for x in xs) + "]" for xs in out) + "]\n"

    start = Sheet(k, steps, 4, 4, (0, 0))
    wrap = [v >= 12 * k for v in range(16 * k)]
    tours = [closed_walk(start, quad["S"], c, wrap) for c in range(3)]
    flags = lambda j: ", ".join("true" if s[j] else "false" for s in steps)
    return (f"/-- `K = ZMod {k}`: the first step goes round `K`, the second up, the third to the side. -/\n"
            f"def {name} : Quad where\n  k := {k - 1}\n  r := 3\n  m := 3\n  d' := 2\n  d := 2\n"
            f"  e := ![{', '.join(str(s[2]) for s in steps)}]\n  up := ![{flags(0)}]\n  side := ![{flags(1)}]\n"
            + table("S", 4, 4) + table("D", 4, 2) + table("B", 2, 4) + table("C", 2, 2)
            + "  tour := ![\n" + ",\n".join("      " + numbers(x, " " * 6) for x in tours) + "]\n"
            + walks("strandD", "D", 4, 2, (0, 1), False) + walks("strandB", "B", 2, 4, (1, 0), True)
            + walks("right", "C", 2, 2, (1, 1), False) + walks("above", "C", 2, 2, (1, 1), True)
            + f"\ntheorem {name}_good : {name}.Good := by decide +kernel\n")


HEAD = '''module

public import MusicConjectures.Paths.GridCheck

/-!
# Pieces for `GridBlocks.lean`

Written by `scripts/alspach_grid.py --lean` from `scripts/alspach_grid.json`; do not edit by hand.
The kernel checks each set of four pieces. By `Quad.Good.pieces` and
`Pieces.isHamiltonDecomposableInto` it gives three Hamilton cycles on `4 + 2 k` rows and `4 + 2 l`
columns.
-/

@[expose] public section

namespace GridBlocks.Quad

'''


def main() -> None:
    quads = json.loads(DATA.read_text()) if DATA.exists() else []
    if sys.argv[1] == "--lean":
        LEAN.write_text(HEAD + "\n".join(map(quad_lean, quads)) + "\nend GridBlocks.Quad\n")
        return
    k = int(sys.argv[2])
    quad = search(k, [(0, 0, 1), (1, 0, 0), (0, 1, 0)], float(sys.argv[3]))
    print(k, "found" if quad else "not found")
    if quad:
        quads = sorted([q for q in quads if q["k"] != k] + [quad], key=lambda q: q["k"])
        DATA.write_text("[\n" + ",\n".join(map(json.dumps, quads)) + "\n]\n")


if __name__ == "__main__":
    main()
