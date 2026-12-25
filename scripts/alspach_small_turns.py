# /// script
# requires-python = ">=3.10"
# ///
"""Starts and blocks for MusicConjectures/Paths/SmallTurnLayers.lean.

Six neighbours s, -s, r, -r, a, b, with 2 a = 2 b = 0. s climbs one layer, and r = x stays or r = s + x climbs
too. A layer is j x + v, with j < m and v one of 0, a, b, a + b (numbers 0 to 3, the sum is the exclusive or),
where m x is the place w. n layers up is the first layer moved by j x + v. A type is (both, m, w, j, v).

1. `python scripts/alspach_small_turns.py --search 8 72 60`: for the choices in groups of 8 to 72 elements that
   the theorems leave (alspach_involutions.py), looks for a start and a block, 60 seconds each, and adds them to
   scripts/alspach_small_turns.json.
2. `... --lean`: writes MusicConjectures/Paths/SmallTurnStocks1.lean and the next ones from that file.

Computation; Lean checks each start and each block.
"""
import json
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from itertools import product
from multiprocessing import Pool
from pathlib import Path

DATA = Path(__file__).with_suffix(".json")
LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths"
TOOL = Path(tempfile.gettempdir()) / "alspach" / "exchange"
PARTS = 6  # modules, so that the kernel checks each in about a minute or less
ROUND = (1, 3, 0, 2)
Type = tuple[int, int, int, int, int]


def types(size: int, relation: tuple) -> set[tuple[Type, int]]:
    """The types of the choice with 2 <= m <= 4, each with its number of layers. `relation`: alspach_involutions.py."""
    (p, q), some = relation
    out = set()
    for swap in (0, 1):
        at = {(x, y): (2 * i + j if swap else i + 2 * j) for x, y, i, j in some}
        place = lambda u: at.get((u[0] % p, u[1] % q))
        for turn, sign, both in product((0, 1), (1, -1), (0, 1)):
            s, r = ((0, 1), (sign, 0)) if turn else ((1, 0), (0, sign))
            x = (r[0] - s[0], r[1] - s[1]) if both else r
            m = next(m for m in range(1, size + 1) if place((m * x[0], m * x[1])) is not None)
            if not 2 <= m <= 4:
                continue
            n = size // (4 * m)
            j, v = next((j, v) for j in range(m)
                        if (v := place((n * s[0] - j * x[0], n * s[1] - j * x[1]))) is not None)
            out.add(((both, m, place((m * x[0], m * x[1])), j, v), n))
    return out


def known(size: int, relation: tuple, stocks: list) -> bool:
    """A stock has the type of the choice and a number of layers that blocks bring to its own."""
    have = {(tuple(t["type"]), t["n"]) for t in stocks}
    return any((t, k) in have for t, n in types(size, relation) for k in range(n, 0, -2))


def steps(t: Type) -> tuple[list[list[int]], tuple[int, int, int], list[int]]:
    """The three steps as permutations of a layer, those that climb, and the closing."""
    both, m, w, j, v = t
    shift = [4 * ((p // 4 + 1) % m) + (p % 4 ^ (w if p // 4 == m - 1 else 0)) for p in range(4 * m)]
    close = [p ^ v for p in range(4 * m)]
    for _ in range(j):
        close = [shift[p] for p in close]
    return [list(range(4 * m)), shift, [p - p % 4 + ROUND[p % 4] for p in range(4 * m)]], (1, both, 0), close


def graph(layer: tuple, d: int, block: bool) -> list[list[int]]:
    """For each step, the end of the edge from each place of d layers. `layer`: as `steps`."""
    perm, up, close = layer
    size = len(close)
    return [[(l + up[i]) * size + perm[i][p] if l + up[i] < d else perm[i][p] if block else close[perm[i][p]]
             for l in range(d) for p in range(size)] for i in range(3)]


def colour(go: list[list[int]], up: tuple, size: int, seconds: float, seed: int, block: bool = False,
           goal: list | None = None, keep: list | None = None) -> list | None:
    """Exchanges of two colours on cycles of length 4 (alspach_exchange.c) until each colour is one tour, or, for
    a block, until each strand leaves at the place where it enters. `goal`: colours wanted on the edges that leave
    the last layer; `keep`: a colouring to start from, with these edges kept."""
    total = len(go[0])
    at = [[] for _ in range(total)]
    for i, v in product(range(3), range(total)):
        at[v].append((i * total + v, go[i][v]))
        at[go[i][v]].append((i * total + v, v))
    squares = {frozenset((e, f, g, h)): (e, f, g, h) for v in range(total) for e, x in at[v]
               for f, y in at[x] if f != e for g, z in at[y] if g not in (e, f)
               for h, w in at[z] if w == v and h not in (e, f, g)}.values()
    flat = lambda rows: " ".join(str(c) for r in rows for c in r)
    text = "\n".join([f"{total} {size} {int(block)} {int(goal is not None)} {int(keep is not None)} {seconds} {seed}",
                      flat([up]), flat(go), flat(keep or [[i] * total for i in range(3)]), flat(goal or []),
                      str(len(squares)), flat(squares)])
    out = subprocess.run([TOOL], input=text, capture_output=True, text=True, check=True).stdout.split()
    return None if out == ["none"] else [[int(c) for c in out[i * total:(i + 1) * total]] for i in range(3)]


def build() -> None:
    TOOL.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["cc", "-O2", "-o", TOOL, Path(__file__).with_name("alspach_exchange.c")], check=True)


def find(layer: tuple, sizes: tuple, seconds: float, seed: int) -> dict | None:
    """A block of 2 layers and a start of one of the `sizes`. Many short tries: a block fits or does not."""
    perm, up, close = layer
    rng, stop, size = random.Random(seed), time.time() + seconds, len(close)
    while time.time() < stop:
        if block := colour(graph(layer, 2, True), up, size, 2, rng.getrandbits(32), block=True):
            for n in sizes:
                keep = [r * (n // 2) for r in block] if close == list(range(size)) and n % 2 == 0 else None
                if start := colour(graph(layer, n, False), up, size, size / 40, rng.getrandbits(32),
                                   goal=None if keep else [r[size:] for r in block], keep=keep):
                    return {"n": n, "start": start, "block": block}
    return None


def search(job: tuple[Type, int, float]) -> tuple[Type, int, dict | None]:
    t, odd, seconds = job
    found = find(steps(t), (3, 5) if odd else (4, 6), seconds, odd + 1)
    return t, odd, found and {"type": list(t), **found}


def walk(layer: tuple, d: int, col: list, c: int, first: tuple[int, int] | None) -> list[int]:
    """The moves along the colour c: through a block from the edge `first` that enters, or all round a start. 2 i
    along the step i, 2 i + 1 against it, 6 from the layer d to the layer 0, 7 back."""
    perm, up, close = layer
    size = len(close)
    under = [close.index(p) for p in range(size)]
    l, p, last, out = 0, perm[first[0]][first[1]] if first else 0, first and (d - 1, *first), []
    begin = None if first else (l, p)
    while not out or (l, p) != begin:
        if l == d:
            if first:
                break
            out.append(6)
            l, p = 0, close[p]
            continue
        for i in range(3):
            if (l, i, p) != last and col[i][l * size + p] == c:
                out.append(2 * i)
                last, l, p = (l, i, p), l + up[i], perm[i][p]
                break
            low = l == 0 and up[i]
            q = perm[i].index(under[p] if low and not first else p)
            below = d - 1 if low else l - up[i]
            if (below, i, q) != last and col[i][below * size + q] == c:
                assert not (first and low)
                out += [7] * bool(low) + [2 * i + 1]
                last, l, p = (below, i, q), below, q
                break
        else:
            raise AssertionError
    return out


def turn(name: str, note: str, layer: tuple, stock: dict) -> str:
    """The start, the block and the walks, as a `Turn` of TurnCheck.lean."""
    up, size, n, block, start = layer[1], len(layer[2]), stock["n"], stock["block"], stock["start"]

    def wrap(v: object) -> str:
        text, lines, line = json.dumps(v), [], "    "
        for part in text.split(" "):
            if len(line) + len(part) > 98:
                lines.append(line.rstrip())
                line = "    "
            line += part + " "
        return "\n".join([*lines, line.rstrip()])

    word = lambda col, d: [[col[i][l * size:(l + 1) * size] for i in range(3)] for l in range(d)]
    fields = {"start": word(start, n), "block": word(block, 2),
              "tour": [walk(layer, n, start, c, None) for c in range(3)],
              "strand": [[walk(layer, 2, block, block[i][size + p], (i, p)) for p in range(size)]
                         for i in range(sum(up))]}
    return (f"/-- {note} -/\ndef {name} : Turn where\n  n := {n}\n  d := 2\n"
            + "".join(f"  {k} :=\n{wrap(x)}\n" for k, x in fields.items()))


def lean(stock: dict) -> str:
    t = tuple(stock["type"])
    both, m, w, j, v = t
    name = "small" + "".join(map(str, (*t, stock["n"])))
    note = f"`r = {'s + x' if both else 'x'}`, `{m} x` the place {w}, the closing `{j} x` and the place {v}."
    return (turn(name, note, steps(t), stock)
            + f"\ntheorem {name}_good : {name}.Good (layerSteps {m - 1} {w}) (rising {'true' if both else 'false'})\n"
            f"    (closing {m - 1} {w} {j} {v}) 0 (rank {m - 1}) := by\n  decide +kernel\n")


HEAD = '''module

public import MusicConjectures.Paths.SmallTurnLayers

/-!
# Starts and blocks for `SmallTurnLayers.lean`

Written by `scripts/alspach_small_turns.py --lean` from `scripts/alspach_small_turns.json`; do not
edit by hand. The kernel checks each one, and `isHamiltonDecomposableInto_of_turn` then gives three
Hamilton cycles for `n + 2 k` layers, for every `k`.
-/

@[expose] public section

namespace TurnBlocks.Small

'''


def main() -> None:
    stocks = json.loads(DATA.read_text()) if DATA.exists() else []
    if sys.argv[1] == "--lean":
        cost = [t["n"] ** 2 * t["type"][1] ** 2 for t in stocks]
        parts = [[] for _ in range(PARTS)]
        for i, t in enumerate(stocks):
            parts[(sum(cost[:i]) + cost[i] // 2) * PARTS // sum(cost)].append(lean(t))
        for i, part in enumerate(parts):
            LEAN.joinpath(f"SmallTurnStocks{i + 1}.lean").write_text(
                HEAD + "\n".join(part) + "\nend TurnBlocks.Small\n")
        return
    from alspach_involutions import left

    build()
    lo, hi, seconds = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    with Pool(3) as pool:
        rest = [x for some in pool.imap_unordered(left, range(hi - hi % 4, lo - 1, -4)) for x in some]
        ways = [{(t, n % 2) for t, n in types(*x) if n >= 3} for x in rest]
        print(len(rest), "choices left,", sum(map(bool, ways)), "with three small layers or more", flush=True)
        tried = {(tuple(t["type"]), t["n"] % 2) for t in stocks}
        ways = [w for w in ways if w and not w & tried]
        while ways := [w for w in ways if w - tried]:
            # the types that serve the most choices, a few at a time
            some = Counter(x for w in ways for x in w if x not in tried).most_common(3)
            for t, odd, stock in pool.imap_unordered(search, [(*x, seconds) for x, _ in some]):
                tried.add((t, odd))
                if stock:
                    stocks.append(stock)
                    ways = [w for w in ways if (t, odd) not in w]
                    DATA.write_text(json.dumps(sorted(stocks, key=lambda t: (t["type"][1], t["type"], t["n"]))))
                print(t, "odd" if odd else "even", stock and stock["n"], len(ways), "open", flush=True)


if __name__ == "__main__":
    main()
