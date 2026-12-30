# /// script
# requires-python = ">=3.10"
# ///
"""Starts and blocks for MusicConjectures/Paths/StepBlocks.lean.

A group with three steps is cut into n layers, copies of a group H. Each step stays in its layer or
climbs by one, and an element z climbs one layer. n layers of three colours are a start. A block of d
layers, with the same colours on the edges that leave it above as at the end of the start, leads each
strand to the place above the one where it enters. Then n + k d layers have three tours for every k.

1. `python scripts/alspach_blocks.py --search 161 200 60 out.json`: for the choices that the theorems
   and the sheets leave in groups of 161 to 200 elements (alspach_lattices.py), looks for a start and a
   block, 60 seconds each, and adds them to the stocks of scripts/alspach_blocks.json.
2. `... --lean`: writes MusicConjectures/Paths/StepBlockStocks1.lean from that file (see COVERED).

Computation; Lean checks each start and each block.
"""
import json
import math
import random
import sys
import time
from itertools import product
from math import gcd
from multiprocessing import Pool
from pathlib import Path

from alspach_lattices import BLOCKS, DATA, Lattice, Quotient, block_lattice, least, reduced, rows, sort

LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths"
PARTS = 4  # modules, so that the kernel checks each in about a minute or less
Vector = tuple[int, int, int]


def level_rows(h: Lattice, up: Vector) -> tuple[list[Vector], Vector]:
    """Two relations between places of one layer that generate the others, and one that climbs least."""
    basis = [list(r) for r in rows(h)]
    level = lambda r: sum(x * y for x, y in zip(r, up))
    while len(some := [r for r in basis if level(r)]) > 1:
        low = min(some, key=lambda r: abs(level(r)))
        for r in some:
            if r is not low:
                q = level(r) // level(low)
                r[:] = [x - q * y for x, y in zip(r, low)]
    top = some[0]
    return [tuple(r) for r in basis if r is not top], tuple(x if level(top) > 0 else -x for x in top)


class Layers:
    """The layers for one choice of the direction z, with H as a product of two note clocks."""

    def __init__(self, h: Lattice, up: Vector) -> None:
        self.h, self.up = h, up
        self.flat, self.closing = level_rows(h, up)
        self.n = sum(x * y for x, y in zip(self.closing, up))
        g = self.g = Quotient(h)
        i = up.index(1)
        unit = lambda j, c=1: tuple(c * (k == j) for k in range(3))
        moves = [unit(j) if not up[j] else tuple(a - b for a, b in zip(unit(j), unit(i)))
                 for j in range(3) if j != i]
        self.vector = {g.zero: (0, 0, 0)}  # the places of H, each with a combination of the steps
        queue = [g.zero]
        for p in queue:
            for m in moves:
                if (q := g.add(p, g.reduce(*m))) not in self.vector:
                    self.vector[q] = tuple(a + b for a, b in zip(self.vector[p], m))
                    queue.append(q)
        self.size, self.first = len(queue), unit(i)
        self.clocks = None
        order = {p: len(g.multiples(p)) for p in queue}
        m = max(order.values())
        big = next(p for p in queue if order[p] == m)
        for p in queue:
            if order[p] * m == self.size:
                place = {g.add(g.times(a, p), g.times(b, big)): (a, b) for a in range(order[p]) for b in range(m)}
                if len(place) == self.size:
                    self.clocks, self.place, self.base = (order[p], m), place, (p, big)
                    break

    def climbs(self) -> list[Vector]:
        """The directions z, those with n z = 0 first."""
        zs = [tuple(a + b for a, b in zip(self.first, v)) for v in self.vector.values()]
        close = lambda z: len(self.g.multiples(self.g.times(self.n, self.g.reduce(*z))))
        return sorted(zs, key=lambda z: (close(z), sum(map(abs, z))))

    def turn(self, z: Vector) -> tuple[list[tuple[int, int]], tuple[int, int]]:
        """The places of the three steps, less z for those that climb, and of n z."""
        g, back = self.g, self.g.reduce(*(-x for x in z))
        unit = lambda j: g.reduce(*(int(k == j) for k in range(3)))
        e = [self.place[g.add(unit(j), back) if self.up[j] else unit(j)] for j in range(3)]
        return e, self.place[g.times(self.n, g.reduce(*z))]


def colour(clocks: tuple[int, int], e: list, up: Vector, s: tuple[int, int], d: int, seconds: float,
           rng: random.Random, block: bool = False, goal: list | None = None,
           keep: list | None = None) -> list | None:
    """Exchanges the colours on squares of d layers until each colour is one tour, or, for a block, until
    each strand leaves at the place where it enters. `goal`: colours wanted on the edges that leave the
    last layer; `keep`: a colouring to start from, with these edges kept."""
    k, m = clocks
    size = k * m
    total = d * size
    move = lambda p, q: (p // m + q[0]) % k * m + (p % m + q[1]) % m
    go = [[0] * total for _ in range(3)]
    for l, i, p in product(range(d), range(3), range(size)):
        q, t = move(p, e[i]), l + up[i]
        go[i][l * size + p] = t * size + q if t < d else (q if block else move(q, s))
    back = [[0] * total for _ in range(3)]
    for i in range(3):
        for v in range(total):
            back[i][go[i][v]] = v
    col = [r[:] for r in keep] if keep else [[i] * total for i in range(3)]
    top = lambda i, v: up[i] and v >= total - size

    def step(v: int, c: int, last: tuple | None) -> tuple[int, int, int]:
        for i in range(3):
            if col[i][v] == c and (i, v) != last:
                return i, v, 1
            if col[i][back[i][v]] == c and (i, back[i][v]) != last:
                return i, back[i][v], -1
        raise AssertionError

    def cost(c: int) -> float:
        seen = [False] * total
        if not block:
            tours = 0
            for first in range(total):
                if not seen[first]:
                    tours, v, last = tours + 1, first, None
                    while v != first or last is None:
                        seen[v] = True
                        i, u, way = step(v, c, last)
                        last, v = (i, u), go[i][u] if way > 0 else u
            return tours - 1
        bad, some = 0, False
        for i in range(3):
            for u in range(total - size, total):
                if not up[i] or col[i][u] != c:
                    continue
                some, v, last = True, go[i][u], (i, u)
                while True:
                    seen[v] = True
                    j, x, way = step(v, c, last)
                    last = (j, x)
                    if top(j, x):
                        bad += way < 0 or (j, x) != (i, u)
                        break
                    v = go[j][x] if way > 0 else x
        return bad + (total - sum(seen)) / 2 + 5 * (not some)

    def far() -> float:
        return 0 if goal is None else sum(
            col[i][total - size + p] != goal[i][p] for i in range(3) if up[i] for p in range(size)) / 2

    now, end = [*(cost(c) for c in range(3)), far()], time.time() + seconds
    while sum(now):
        if time.time() > end:
            return None
        (i, j), v = rng.sample(range(3), 2), rng.randrange(total)
        y, x = go[j][v], go[i][v]
        p, q = colour_pair = col[i][v], col[j][v]
        if p == q or col[i][y] != p or col[j][x] != q or v in (x, y):
            continue
        if keep and any(top(*edge) for edge in ((i, v), (i, y), (j, v), (j, x))):
            continue
        col[i][v] = col[i][y] = q
        col[j][v] = col[j][x] = p
        new = now[:]
        for c in colour_pair:
            new[c] = cost(c)
        new[3] = far()
        rise = sum(new) - sum(now)
        if rise <= 0 or rng.random() < math.exp(-rise / 0.8):
            now = new
        else:
            col[i][v] = col[i][y] = p
            col[j][v] = col[j][x] = q
    return col


def turned(h: Lattice) -> list[tuple[Lattice, Vector]]:
    """The ways to cut the group in 4 layers or more, small layers first, the steps turned to climb."""
    out = {}
    for level in product((0, 1, -1), repeat=3):
        if any(level):
            sign = [x or 1 for x in level]
            to = reduced([[a * b for a, b in zip(r, sign)] for r in rows(h)])
            up = tuple(map(abs, level))
            n = gcd(*(sum(a * b for a, b in zip(r, up)) for r in rows(to)))
            if n >= 4:
                out[to, up] = h[0] * h[3] * h[5] // n
    return sorted(out, key=lambda key: (out[key], key))


def search(job: tuple[Lattice, float]) -> tuple[Lattice, dict | None]:
    h, seconds = job
    rng, end = random.Random(1), time.time() + seconds
    ways = [layers for to, up in turned(h) if (layers := Layers(to, up)).clocks and layers.size <= 48]
    while ways and time.time() < end:
        for layers in ways:
            for z in layers.climbs()[:6]:
                e, s = layers.turn(z)
                left = min(end - time.time(), seconds / 8)
                if left <= 0:
                    break
                block = colour(layers.clocks, e, layers.up, (0, 0), 2, left / 2, rng, block=True)
                if not block:
                    continue
                n = 4 + layers.n % 2
                keep = [r * (n // 2) for r in block] if s == (0, 0) and n % 2 == 0 else None
                goal = None if keep else [r[layers.size:] for r in block]
                if n <= layers.n and (start := colour(
                        layers.clocks, e, layers.up, s, n, left / 2, rng, goal=goal, keep=keep)):
                    closing = [x - (layers.n - n) * y for x, y in zip(layers.closing, z)]
                    return h, {"up": layers.up, "z": z, "flat": layers.flat, "closing": closing, "n": n, "d": 2,
                               "clocks": layers.clocks, "e": e, "s": s, "start": start, "block": block}
    return h, None


def walk(clocks: list, e: list, up: list, s: list, d: int, col: list, c: int, first: tuple | None) -> list[int]:
    """The moves along the colour c: through a block from the edge `first` that enters, or all round a start."""
    k, m = clocks
    move = lambda p, q, w: ((p[0] + w * q[0]) % k, (p[1] + w * q[1]) % m)
    colour_at = lambda l, i, p: col[i][l * k * m + p[0] * m + p[1]]
    l, p, last, out = 0, (0, 0) if first is None else move(first[1], e[first[0]], 1), first, []
    begin = None if first else (l, p)
    if first:
        last = (d - 1, *first)
    while not out or (l, p) != begin:
        for i in range(3):
            if (l, i, p) != last and colour_at(l, i, p) == c:
                out.append(2 * i)
                last, l, p = (l, i, p), l + up[i], move(p, e[i], 1)
                break
            below, q = (l - up[i]) % d, move(p, e[i], -1)
            if l < up[i]:
                q = q if first else move(q, s, -1)
            if (below, i, q) != last and colour_at(below, i, q) == c:
                assert not (first and l < up[i])
                out += [7] * (l < up[i]) + [2 * i + 1]
                last, l, p = (below, i, q), below, q
                break
        if l == d:
            if first:
                break
            out.append(6)
            l, p = 0, move(p, s, 1)
    return out


def stock_lean(name: str, t: dict) -> str:
    (k, m), size, up = t["clocks"], math.prod(t["clocks"]), t["up"]
    pair = lambda p: f"({p[0]}, {p[1]})"

    def lists(field: str, items: list[str], close: str) -> str:
        return f"  {field}\n" + ",\n".join(f"      {x}" for x in items) + close + "\n"

    def numbers(values: list[int], indent: str) -> str:
        text, line = "", "["
        for i, x in enumerate(values):
            word = f"{x}" + (", " if i + 1 < len(values) else "]")
            if len(indent) + len(line) + len(word) > 98:
                text, line = text + line.rstrip() + "\n" + indent, " "
            line += word
        return text + line + ("]" if not values else "")

    def word(field: str, col: list, d: int) -> str:
        return lists(f"{field} := [", ["[" + ",\n       ".join(
            numbers(col[i][l * size:(l + 1) * size], " " * 7) for i in range(3)) + "]" for l in range(d)], "]")

    tours = [walk(t["clocks"], t["e"], up, t["s"], t["n"], t["start"], c, None) for c in range(3)]
    last = (t["d"] - 1) * size
    strands = [[walk(t["clocks"], t["e"], up, t["s"], t["d"], t["block"], t["block"][i][last + p], (i, divmod(p, m)))
                for p in range(size)] if up[i] else [] for i in range(3)]
    flat = "; ".join(str(tuple(r)) for r in t["flat"])
    return (f"/-- Relations of the steps {flat}, and {tuple(t['closing'])} for {t['n']} layers; each layer\n"
            f"more adds {tuple(t['z'])}. -/\ndef {name} : Stock where\n  k := {k - 1}\n  m := {m - 1}\n"
            f"  e := ![{', '.join(map(pair, t['e']))}]\n"
            f"  up := ![{', '.join('true' if x else 'false' for x in up)}]\n  s := {pair(t['s'])}\n"
            f"  n := {t['n']}\n  d := {t['d']}\n" + word("start", t["start"], t["n"]) + word("block", t["block"], t["d"])
            + lists("tour := ![", [numbers(x, " " * 6) for x in tours], "]")
            + lists("strand := ![", ["[" + ",\n       ".join(numbers(x, " " * 7) for x in xs) + "]" for xs in strands], "]")
            + f"\ntheorem {name}_good : {name}.Good := by decide +kernel\n")


HEAD = '''module

public import MusicConjectures.Paths.StepBlockCheck

/-!
# Starts and blocks for `StepBlocks.lean`

Written by `scripts/alspach_blocks.py --lean` from `scripts/alspach_blocks.json`; do not edit by
hand. The kernel checks each stock. By `Stock.Good.isHamiltonDecomposableInto` it gives three
Hamilton cycles for `n + k d` layers, for every `k`.
-/

@[expose] public section

namespace StepBlocks.Stock

'''


# files not written: LiftedIndexFive.lean settles every group that their stocks serve
COVERED = {2, 3, 4}


def main() -> None:
    stocks = json.loads(BLOCKS.read_text()) if BLOCKS.exists() else []
    if sys.argv[1] == "--lean":
        cost = [math.prod(t["clocks"]) ** 2 for t in stocks]
        parts = [[] for _ in range(PARTS)]
        for i, t in enumerate(stocks):
            parts[(sum(cost[:i]) + cost[i] // 2) * PARTS // sum(cost)].append(stock_lean(f"stock{i + 1}", t))
        for i, part in enumerate(parts):
            if i + 1 in COVERED:
                continue
            LEAN.joinpath(f"StepBlockStocks{i + 1}.lean").write_text(
                HEAD + "\n".join(part) + "\nend StepBlocks.Stock\n")
        return
    if sys.argv[1] == "--search":
        lo, hi = map(int, sys.argv[2:4])
        sheets, left = json.loads(DATA.read_text()), []
        with Pool() as pool:
            for _, some in pool.imap_unordered(sort, [(n, sheets, stocks, []) for n in range(hi, lo - 1, -1)]):
                left += some
            left.sort(key=lambda h: (h[0] * h[3] * h[5], h))
            for h, stock in pool.imap_unordered(search, [(h, float(sys.argv[4])) for h in left]):
                print(h, stock and (stock["clocks"], stock["up"], stock["e"], stock["s"], stock["n"]), flush=True)
                if stock:
                    n = h[0] * h[3] * h[5] // math.prod(stock["clocks"])
                    assert least(block_lattice(stock, n))[0] == least(h)[0]
                    if all(least(block_lattice(t, n))[0] != least(h)[0] for t in stocks
                           if n >= t["n"] and (n - t["n"]) % t["d"] == 0):
                        stocks.append(stock)
        stocks.sort(key=lambda t: (math.prod(t["clocks"]), str(t)))
        Path(sys.argv[5]).write_text("[\n" + ",\n".join(map(json.dumps, stocks)) + "\n]\n")
        print(len(stocks), "stocks")


if __name__ == "__main__":
    main()
