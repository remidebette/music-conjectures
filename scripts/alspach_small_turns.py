# /// script
# requires-python = ">=3.10"
# ///
"""Starts and blocks for MusicConjectures/Paths/SmallTurnLayers.lean.

Six neighbours s, -s, r, -r, a, b, with 2 a = 2 b = 0. s climbs one layer, and r = x stays or r = s + x climbs
too. A layer is j x + v, with j < m and v one of 0, a, b, a + b (numbers 0 to 3, the sum is the exclusive or),
where m x is the place w. Here m is 2, 3 or 4. n layers up is the first layer moved by j x + v. A type is
(both, m, w, j, v). When r = s + x, the strands of a block of two layers leave it x further than they enter,
because one layer up by s and one by r come to 2 s + x. When r = x they leave at the same place.

1. `python scripts/alspach_small_turns.py --search 90`: for each type, with 3 and with 4 layers, looks for a start
   and a block, 90 seconds each (a few minutes in all), and adds them to scripts/alspach_small_turns.json.
   Exchanging a and b makes some types the same. When r = x and 2 x = 0, r is its own opposite: left out.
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
ROUND = (1, 3, 0, 2)
TRUTH = ("false", "true")
SWAP = (0, 2, 1, 3)
Type = tuple[int, int, int, int, int]


def layers(size: int, relation: tuple) -> set[tuple[int, int]]:
    """The m and the number of layers, for each way to see the choice. `relation`: alspach_involutions.py."""
    (p, q), some = relation
    at = {(x, y) for x, y, _, _ in some}
    inside = lambda u: (u[0] % p, u[1] % q) in at
    out = set()
    for turn, sign, both in product((0, 1), (1, -1), (0, 1)):
        s, r = ((0, 1), (sign, 0)) if turn else ((1, 0), (0, sign))
        x = (r[0] - s[0], r[1] - s[1]) if both else r
        m = next(m for m in range(1, size + 1) if inside((m * x[0], m * x[1])))
        out.add((m, size // (4 * m)))
    return out


def known(size: int, relation: tuple) -> bool:
    """Three layers or more of 8, 12 or 16 places (MusicConjectures/Paths/SmallTurnGroups.lean)."""
    return any(2 <= m <= 4 and n >= 3 for m, n in layers(size, relation))


def types() -> list[tuple[Type, int]]:
    """The types and the number of layers of the start."""
    return [((both, m, w, j, v), n) for m in (2, 3, 4) for both in (0, 1) for w, v in product(range(4), repeat=2)
            if (both or m > 2 or w) and (w, v) <= (SWAP[w], SWAP[v]) for j in range(m) for n in (3, 4)]


def steps(t: Type) -> tuple[list[list[int]], tuple[int, int, int], list[int]]:
    """The three steps as permutations of a layer, those that climb, and the closing."""
    both, m, w, j, v = t
    shift = [4 * ((p // 4 + 1) % m) + (p % 4 ^ (w if p // 4 == m - 1 else 0)) for p in range(4 * m)]
    close = [p ^ v for p in range(4 * m)]
    for _ in range(j):
        close = [shift[p] for p in close]
    return [list(range(4 * m)), shift, [p - p % 4 + ROUND[p % 4] for p in range(4 * m)]], (1, both, 0), close


def leaving(t: Type) -> list[int]:
    """Where the strands of a block leave: x further when r = s + x."""
    return steps(t)[0][1] if t[0] else list(range(4 * t[1]))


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
    subprocess.run(["cc", "-O2", "-o", TOOL, Path(__file__).with_name("alspach_exchange.c"), "-lm"], check=True)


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
    t, n, seconds = job
    perm, up, close = steps(t)
    size, rng, stop = len(close), random.Random(n), time.time() + seconds
    shift = leaving(t)
    back = [shift.index(p) for p in range(size)]
    while time.time() < stop:
        block = colour(graph((perm, up, back), 2, False), up, size, 1, rng.getrandbits(32), block=True)
        if not block:
            continue
        goal = [[r[size + shift[p]] for p in range(size)] for r in block]
        if start := colour(graph((perm, up, close), n, False), up, size, size / 32, rng.getrandbits(32), goal=goal):
            return t, n, {"type": list(t), "n": n, "start": start, "block": block}
    return t, n, None


def walk(layer: tuple, d: int, col: list, c: int, first: tuple[int, int] | None,
         shift: list | None = None) -> list[int]:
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
            spot = shift[q] if low and first and shift else q
            if (below, i, q) != last and col[i][below * size + spot] == c:
                assert not (first and low)
                out += [7] * bool(low) + [2 * i + 1]
                last, l, p = (below, i, q), below, q
                break
        else:
            raise AssertionError
    return out


def turn(name: str, note: str, layer: tuple, stock: dict, shift: list | None = None) -> str:
    """The start, the block and the walks, as a `Turn` of TurnCheck.lean. `shift`: where the strands leave."""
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
              "strand": [[walk(layer, 2, block, block[i][size + (shift[p] if shift else p)], (i, p), shift) for p in range(size)]
                         for i in range(sum(up))]}
    return (f"/-- {note} -/\ndef {name} : Turn where\n  n := {n}\n  d := 2\n"
            + "".join(f"  {k} :=\n{wrap(x)}\n" for k, x in fields.items()))


def lean(stock: dict) -> str:
    t = tuple(stock["type"])
    both, m, w, j, v = t
    name = "small" + "".join(map(str, (*t, stock["n"])))
    note = f"`r = {'s + x' if both else 'x'}`, `{m} x` the place {w}, the closing `{j} x` and the place {v}."
    return (turn(name, note, steps(t), stock, leaving(t))
            + f"\ntheorem {name}_good : {name}.ShiftGood (layerSteps {m - 1} {w})\n"
            f"    (rising {TRUTH[both]}) (closing {m - 1} {w} {j} {v}) (leaving {m - 1} {w} {TRUTH[both]}) 0\n"
            f"    (rank {m - 1}) := by\n  decide +kernel\n")


def table(m: int, both: int, stocks: list[dict]) -> str:
    """The stocks of one m and one kind of r, as one statement."""
    have = {(*t["type"][2:], t["n"]) for t in stocks}
    rows = []
    for w, v, j, n in product(range(4), range(4), range(m), (4, 3)):
        name = "small" + "".join(map(str, (both, m, w, j, v, n)))
        odd = TRUTH[n == 3]
        if (w, j, v, n) in have:
            rows.append(f"  | {w}, {v}, {j}, {odd}, _, _ => ⟨{name}, rfl, rfl, {name}_good⟩\n")
        elif w == 2 or w != 1 and v == 2:
            rows.append(f"  | {w}, {v}, {j}, {odd}, h, _ => absurd h (by decide)\n")
        else:
            rows.append(f"  | {w}, {v}, {j}, {odd}, _, h => absurd h (by decide)\n")
    return f"theorem stock{both}{m} : Stock {TRUTH[both]} {m - 1}\n" + "".join(rows)


HEAD = '''module

public import MusicConjectures.Paths.SmallTurnLayers

/-!
# Starts and blocks for `SmallTurnLayers.lean`

Written by `scripts/alspach_small_turns.py --lean` from `scripts/alspach_small_turns.json`; do not
edit by hand. The kernel checks each one, and `isHamiltonDecomposableInto_of_turn` then gives three
Hamilton cycles for `n + 2 k` layers, for every `k`. `SmallTurnGroups.lean` puts them together.
-/

@[expose] public section

namespace TurnBlocks.Small

'''


def main() -> None:
    stocks = json.loads(DATA.read_text()) if DATA.exists() else []
    if sys.argv[1] == "--lean":
        # one file for each m and each kind of r, but four for m = 4
        parts = {}
        for t in stocks:
            both, m, w, *_ = t["type"]
            parts.setdefault((m, both, m == 4 and w != 0, m == 4 and w == 3), []).append(t)
        for i, (key, part) in enumerate(sorted(parts.items())):
            m, both, *_ = key
            last = max(k for k in parts if k[:2] == (m, both)) == key
            text = "\n".join(map(lean, part))
            if last:
                text += "\n" + table(m, both, [t for t in stocks if t["type"][:2] == [both, m]])
            before = "".join(f"public import MusicConjectures.Paths.SmallTurnStocks{i - k}\n"
                             for k in ((1, 0) if m == 4 and last else ()))
            LEAN.joinpath(f"SmallTurnStocks{i + 1}.lean").write_text(
                HEAD.replace("SmallTurnLayers\n", "SmallTurnLayers\n" + before, 1) + text
                + "\nend TurnBlocks.Small\n")
        return
    build()
    have = {(tuple(x["type"]), x["n"]) for x in stocks}
    jobs = [(t, n, float(sys.argv[2])) for t, n in types() if (t, n) not in have]
    print(len(jobs), "to find", flush=True)
    with Pool() as pool:
        for i, (t, n, stock) in enumerate(pool.imap_unordered(search, jobs)):
            if stock:
                stocks.append(stock)
                DATA.write_text(json.dumps(sorted(stocks, key=lambda x: (x["type"][1], x["type"], x["n"]))))
            print(t, n, bool(stock), i + 1, "of", len(jobs), flush=True)


if __name__ == "__main__":
    main()
