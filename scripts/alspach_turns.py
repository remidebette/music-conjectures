# /// script
# requires-python = ">=3.10"
# ///
"""Starts and blocks for MusicConjectures/Paths/TurnStocks.lean.

Six neighbours s, -s, r, -r, a, b, with 2 a = 2 b = 0 and r = s + x, x one of a, b, a + b. A layer is
0, a, b, a + b, numbered 0 to 3, where the sum is the exclusive or. s climbs one layer, r climbs and adds
x, and going round 0, a, a + b, b stays in the layer. n layers up is the first layer moved by c.

`python scripts/alspach_turns.py` finds, for each x and c, a block of 2 layers and starts of 3 and 4
layers that end with the same colours, and writes MusicConjectures/Paths/TurnStocks.lean. A few seconds.

The same for the four neighbours r, -r, a, b, with two colours and starts of 2 and 3 layers.

Computation; Lean checks each start and each block.
"""
import random
from functools import lru_cache
from itertools import product
from pathlib import Path

OUT = Path(__file__).parents[1] / "MusicConjectures" / "Paths" / "TurnStocks.lean"
ROUND = (1, 3, 0, 2)  # 0, a, a + b, b, and back
BACK = (2, 0, 3, 1)
Row = tuple[tuple[int, ...], tuple[int, ...]]  # colours of s then r at the four places, and of the cycle


@lru_cache(None)
def above(x: int, under: tuple[int, ...]) -> list[Row]:
    """The rows with two edges of each colour at each place, when `under` colours the edges from below."""
    out = []
    for t in product(range(3), repeat=4):
        choices = []
        for p in range(4):
            have = (under[p], under[4 + (p ^ x)], t[p], t[BACK[p]])
            need = [c for c in range(3) for _ in range(2 - have.count(c))]
            if len(need) != 2:
                break
            choices.append({tuple(need), tuple(need[::-1])})
        else:
            out += [(tuple(q[0] for q in o) + tuple(q[1] for q in o), t) for o in product(*choices)]
    return out


def word(x: int, first: tuple[int, ...], last: tuple[int, ...], n: int, rng: random.Random) -> list[Row] | None:
    """n rows drawn at random, above `first`, the last with the climbing colours `last`."""
    out, under = [], first
    for _ in range(n - 1):
        if not (some := above(x, under)):
            return None
        out.append(rng.choice(some))
        under = out[-1][0]
    ends = [r for r in above(x, under) if r[0] == last]
    return [*out, rng.choice(ends)] if ends else None


def edge(w: list[Row], x: int, turn: int | None, c: int, at: tuple[int, int], move: int) -> tuple[int, int] | None:
    """The end of a move: 2 i along the step i, 2 i + 1 against it, 6 through the closing and 7 back."""
    (l, p), n = at, len(w)
    if move >= 6:
        if turn is None or l != (n if move == 6 else 0):
            return None
        return (0 if move == 6 else n), p ^ turn
    i, back = divmod(move, 2)
    if i == 2:
        q = BACK[p] if back else p
        return (l, q if back else ROUND[p]) if l < n and w[l][1][q] == c else None
    q, k = p ^ (x * i), l - back
    if not 0 <= k < n or w[k][0][4 * i + (q if back else p)] != c:
        return None
    return l + 1 - 2 * back, q


def walk(w: list[Row], x: int, turn: int | None, c: int, at: tuple[int, int]) -> tuple[list[int], list]:
    """The moves along the colour c from `at`, and the places met."""
    moves, met = [], [at]
    while True:
        for m in range(8):
            if moves and m == moves[-1] ^ 1:
                continue
            b = edge(w, x, turn, c, met[-1], m)
            if b is not None and (b not in met):
                moves.append(m)
                met.append(b)
                break
        else:
            return moves, met


def tours(w: list[Row], x: int, turn: int) -> list[list[int]] | None:
    out = []
    for c in range(3):
        moves, met = walk(w, x, turn, c, (0, 0))
        if len({p for p in met if p[0] < len(w)}) < 4 * len(w):
            return None
        out.append(moves)
    return out


def strands(w: list[Row], x: int, last: tuple[int, ...]) -> list[list[list[int]]] | None:
    """For s and r and each place, the walk through the block of the edge that enters from there."""
    d, out, seen = len(w), [[], []], [set() for _ in range(3)]
    for i, p in product(range(2), range(4)):
        c, q = last[4 * i + p], p ^ (x * i)
        moves, met = walk(w, x, None, c, (0, q))
        if (d, q) not in met:
            return None
        k = met.index((d, q))
        out[i].append(moves[:k])
        seen[c] |= set(met[:k + 1])
    full = set(product(range(d), range(4)))
    return out if all(full <= s for s in seen) else None


def find(x: int, turn: int, rng: random.Random) -> tuple:
    while True:
        last = tuple(rng.randrange(3) for _ in range(8))
        if len(set(last)) < 3 or not above(x, last):
            continue
        for _ in range(400):
            block = word(x, last, last, 2, rng)
            if block and (through := strands(block, x, last)):
                break
        else:
            continue
        first = tuple(last[4 * i + (p ^ turn)] for i in range(2) for p in range(4))
        # the closing moves the places: the colour that enters by r at p is that of p + c
        starts = []
        for n in (3, 4):
            for _ in range(4000):
                w = word(x, first, last, n, rng)
                if w and (t := tours(w, x, turn)):
                    starts.append((n, w, t))
                    break
            else:
                break
        if len(starts) == 2:
            return block, through, starts


# Four neighbours r, -r, a, b: r climbs, two colours. A row holds the colours of r and those of the cycle.


def above_one(under: tuple[int, ...]) -> list[Row]:
    out = []
    for t in product(range(2), repeat=4):
        up = tuple(2 - under[p] - t[p] - t[BACK[p]] for p in range(4))
        if set(up) <= {0, 1}:
            out.append((up, t))
    return out


def words_one(first: tuple[int, ...], last: tuple[int, ...], n: int) -> list[list[Row]]:
    if n == 0:
        return [[]] if first == last else []
    return [[r, *w] for r in above_one(first) for w in words_one(r[0], last, n - 1)]


def walk_one(w: list[Row], turn: int | None, c: int, start: int) -> tuple[list[int], list]:
    """Moves: 0 up, 1 down, 2 round, 3 back, 4 through the closing, 5 back through it."""
    n, moves, met = len(w), [], [(0, start)]
    while True:
        l, p = met[-1]
        ends = [(l + 1, p) if l < n and w[l][0][p] == c else None, (l - 1, p) if l and w[l - 1][0][p] == c else None,
                (l, ROUND[p]) if l < n and w[l][1][p] == c else None,
                (l, BACK[p]) if l < n and w[l][1][BACK[p]] == c else None,
                (0, p ^ turn) if turn is not None and l == n else None,
                (n, p ^ turn) if turn is not None and l == 0 else None]
        for m, end in enumerate(ends):
            if end is not None and end not in met:
                moves.append(m)
                met.append(end)
                break
        else:
            return moves, met


def find_one(turn: int, n: int) -> tuple:
    places = set(product(range(n), range(4)))
    for last in product(range(2), repeat=4):
        for block in words_one(last, last, 2):
            through, seen = [], [set(), set()]
            for p in range(4):
                moves, met = walk_one(block, None, last[p], p)
                if (2, p) not in met:
                    break
                k = met.index((2, p))
                through.append(moves[:k])
                seen[last[p]] |= set(met[:k + 1])
            if len(through) < 4 or not all(set(product(range(2), range(4))) <= x for x in seen):
                continue
            for start in words_one(tuple(last[p ^ turn] for p in range(4)), last, n):
                walks = [walk_one(start, turn, c, 0) for c in range(2)]
                if all(places <= set(met) for _, met in walks):
                    return start, block, [m for m, _ in walks], [through]
    raise ValueError((turn, n))


def lean(v: object) -> str:
    return "[" + ", ".join(map(lean, v)) + "]" if isinstance(v, (list, tuple)) else str(v)


def split(w: list[Row]) -> list:
    return [[r[0][:4], r[0][4:], r[1]] for r in w]


def wrap(text: str, indent: str) -> str:
    lines, line = [], indent
    for part in text.split(" "):
        if len(line) + len(part) > 98:
            lines.append(line.rstrip())
            line = indent
        line += part + " "
    return "\n".join([*lines, line.rstrip()])


def main() -> None:
    rng = random.Random(1)
    out = ["module", "", "public import MusicConjectures.Paths.TurnCheck", "", "/-!",
           "# Starts and blocks for two steps equal to their own opposite", "",
           "Written by `scripts/alspach_turns.py`: for `r = s + x` and `n s = c`, with `x` one of `a`, `b`,",
           "`a + b` and `c` one of `0`, `a`, `b`, `a + b`, a block of 2 layers and starts of 3 and 4 layers.",
           "The kernel checks them. `pair`: the same for four neighbours `r`, `-r`, `a`, `b` and `n r = c`, with",
           "two colours and starts of 2 and 3 layers.",
           "-/", "", "@[expose] public section", "", "namespace TurnBlocks", ""]
    names = []
    for x, turn in product((1, 2, 3), range(4)):
        block, through, starts = find(x, turn, rng)
        for n, w, t in starts:
            name = f"turn{x}{turn}{n}"
            names.append((name, x, turn))
            out += [f"/-- `x` is the place {x}, the closing the place {turn}, {n} layers. -/", f"def {name} : Turn where",
                    f"  n := {n}", "  d := 2"]
            for field, v in (("start", split(w)), ("block", split(block)), ("tour", t), ("strand", through)):
                out += [f"  {field} :=", wrap(lean(v), "    ")]
            out.append("")
    for name, x, turn in names:
        out += [f"theorem {name}_good : {name}.Good (turns {x}) climb (plus {turn}) 0 Fin.val := by", "  decide +kernel", ""]
    for turn, n in product(range(4), (2, 3)):
        start, block, t, through = find_one(turn, n)
        name = f"pair{turn}{n}"
        out += [f"/-- Four neighbours: the closing the place {turn}, {n} layers. -/", f"def {name} : Turn where",
                f"  n := {n}", "  d := 2"]
        for field, v in (("start", [list(x) for x in start]), ("block", [list(x) for x in block]), ("tour", t),
                         ("strand", through)):
            out += [f"  {field} :=", wrap(lean(v), "    ")]
        out += ["", f"theorem {name}_good : {name}.Good turnsOne climbOne (plus {turn}) 0 Fin.val := by",
                "  decide +kernel", ""]
    out += ["end TurnBlocks", ""]
    OUT.write_text("\n".join(out))


if __name__ == "__main__":
    main()
