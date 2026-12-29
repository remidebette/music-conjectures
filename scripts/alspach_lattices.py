# /// script
# requires-python = ">=3.10"
# ///
"""Six neighbours in any finite commutative group that three steps generate, counted up to symmetry.

Three steps s, r, t that generate a group are known, up to an isomorphism, by their relations: the
lattice of the (x, y, z) with x s + y r + z t = 0. So the choices are the lattices of finite index in
Z^3, up to the order and the signs of the coordinates. The index is the number of elements. Cyclic
groups are left out (SixWalks.lean and NoteClockSix.lean).

1. `python scripts/alspach_lattices.py 8 120`: counts the choices with six different neighbours, in
   groups of 8 to 120 elements, that the theorems of alspach_groups.py and the sheets of
   scripts/alspach_quotient_patterns.json, the blocks of alspach_blocks.py and the walks of
   alspach_walk_patterns.py settle, and lists the others.
2. `... --search 32 72 10 out.json`: for the choices left in groups of 32 to 72 elements, looks 10
   seconds on each group for three tours, and adds them to a file of patterns.
3. `... --lean`: writes MusicConjectures/Paths/QuotientSheets1.lean and 3 (see COVERED) from
   scripts/alspach_quotient_patterns.json.

A pattern on a quotient gives, for each edge of the quotient, the tour that takes it. The three tours
come back v higher, the same v for all three. It serves the groups above it whose kernel is generated
by v 0 s + v 1 r + v 2 t.

Computation of hypotheses, not proof; Lean checks the patterns.
"""
import json
import random
import sys
import time
from collections import Counter
from itertools import permutations, product
from math import gcd
from multiprocessing import Pool
from pathlib import Path

from alspach_groups import HERE, Choice
from alspach_index_two import Place, Product
from alspach_walk_patterns import DATA as WALKS, above as above_walks

Lattice = tuple[int, int, int, int, int, int]  # rows (a, b, c), (0, d, e), (0, 0, f)
DATA = Path(__file__).with_name("alspach_quotient_patterns.json")
BLOCKS = Path(__file__).with_name("alspach_blocks.json")
LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths"
PARTS = 5  # modules, so that the kernel checks each in less than a minute
UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
TURNS = [(p, (1, *s)) for p in permutations(range(3)) for s in product((1, -1), repeat=2)]


def reduced(rows: list[list[int]]) -> Lattice:
    """The rows in Hermite form."""
    rows, out = [list(r) for r in rows], []
    for c in range(3):
        while len(some := [r for r in rows if r[c]]) > 1:
            least = min(some, key=lambda r: abs(r[c]))
            for r in some:
                if r is not least:
                    q = r[c] // least[c]
                    r[:] = [x - q * y for x, y in zip(r, least)]
        top = some[0]
        rows = [r for r in rows if r is not top]
        out.append([-x for x in top] if top[c] < 0 else top)
    a, b, c = out
    b[2] %= c[2]
    q = a[1] // b[1]
    a = [x - q * y for x, y in zip(a, b)]
    return a[0], a[1], a[2] % c[2], b[1], b[2], c[2]


def rows(h: Lattice) -> tuple[Place, Place, Place]:
    a, b, c, d, e, f = h
    return (a, b, c), (0, d, e), (0, 0, f)


def least(h: Lattice) -> tuple[Lattice, Place, Place]:
    """The least form among the orders and signs of the steps, with the order and signs that give it."""
    return min((reduced([[s[i] * r[p[i]] for i in range(3)] for r in rows(h)]), p, s) for p, s in TURNS)


def clocks(h: Lattice) -> Place:
    """The sizes of the note clocks of the group, each dividing the next."""
    a, b, c, d, e, f = h
    one, two = gcd(*h), gcd(a * d, a * e, b * e - c * d, a * f, b * f, d * f)
    return one, two // one, a * d * f // two


class Quotient(Product):
    """Z^3 modulo a lattice, with the interface of `Product`."""

    def __init__(self, h: Lattice) -> None:
        self.h, self.size, self.zero = h, h[0] * h[3] * h[5], (0, 0, 0)

    def places(self) -> list[Place]:
        return list(product(range(self.h[0]), range(self.h[3]), range(self.h[5])))

    def reduce(self, x: int, y: int, z: int) -> Place:
        a, b, c, d, e, f = self.h
        q, x = divmod(x, a)
        y, z = y - q * b, z - q * c
        q, y = divmod(y, d)
        return x, y, (z - q * e) % f

    def add(self, p: Place, q: Place) -> Place:
        return self.reduce(p[0] + q[0], p[1] + q[1], p[2] + q[2])

    def times(self, k: int, p: Place) -> Place:
        return self.reduce(k * p[0], k * p[1], k * p[2])

    def parities(self, *places: Place) -> set[tuple[int, ...]]:
        homs = [h for h in product((0, 1), repeat=3)
                if all(sum(x * y for x, y in zip(h, r)) % 2 == 0 for r in rows(self.h))]
        return {tuple(sum(x * y for x, y in zip(h, p)) % 2 for p in places) for h in homs}


def lattices(n: int) -> set[Lattice]:
    """Those of index n, up to symmetry, but for cyclic groups."""
    out = set()
    for a in (x for x in range(1, n + 1) if n % x == 0):
        for d in (x for x in range(1, n // a + 1) if n // a % x == 0):
            f = n // a // d
            for b, c, e in product(range(d), range(f), range(f)):
                h = (a, b, c, d, e, f)
                if clocks(h)[1] > 1:
                    out.add(least(h)[0])
    return out


def above(h: Lattice, sheets: list[dict]) -> bool:
    """Some pattern serves the group: the kernel is generated by v, for some order and signs."""
    g = Quotient(h)
    for sheet in sheets:
        q = tuple(sheet["lattice"])
        n = q[0] * q[3] * q[5]
        if g.size % n:
            continue
        for p, s in TURNS:
            v = [0, 0, 0]
            for i in range(3):
                v[p[i]] = s[i] * sheet["v"][i]
            line = g.multiples(g.reduce(*v))
            if len(line) * n != g.size:
                continue
            image = reduced([[s[i] * r[p[i]] for i in range(3)] for r in (*rows(h), v)])
            if image == q:
                return True
    return False


def block_lattice(stock: dict, n: int) -> Lattice:
    """The relations of the group with n layers that a start and a block of alspach_blocks.py serve."""
    more = [x + (n - stock["n"]) * y for x, y in zip(stock["closing"], stock["z"])]
    return reduced([*stock["flat"], more])


def in_blocks(h: Lattice, stocks: list[dict]) -> bool:
    """The group is a start with some blocks more, for some order and signs of the steps."""
    size = h[0] * h[3] * h[5]
    for stock in stocks:
        layer = stock["clocks"][0] * stock["clocks"][1]
        n = size // layer
        if size % layer == 0 and n >= stock["n"] and (n - stock["n"]) % stock["d"] == 0 and \
                least(block_lattice(stock, n))[0] == h:
            return True
    return False


# these look for other cyclic subgroups than those of the three steps
WIDE = [f for name, f in HERE.items() if "LiftedPattern" in name or "LiftedThree" in name]


def settled(h: Lattice, sheets: list[dict], stocks: list[dict], walks: list[dict]) -> str | None:
    """None if the six neighbours are not different."""
    g = Quotient(h)
    steps = [g.reduce(*u) for u in UNITS]
    if len({q for p in steps for q in (p, g.times(-1, p))}) < 6:
        return None
    mult = {p: frozenset(g.multiples(p)) for p in steps}
    cs = [Choice(g, mult, order) for order in permutations(steps)]
    if any(f(c) for f in HERE.values() if f not in WIDE for c in cs):
        return "theorems"
    mult.update({p: frozenset(g.multiples(p)) for p in g.places() if p not in mult and g.times(-1, p) != p})
    if any(f(c) for f in WIDE for c in cs):
        return "theorems"
    if above(h, sheets):
        return "sheets"
    if in_blocks(h, stocks):
        return "blocks"
    return "walks" if above_walks(h, walks) else "left"


def sort(job: tuple[int, list[dict], list[dict], list[dict]]) -> tuple[Counter, list[Lattice]]:
    n, *data = job
    count, left = Counter(), []
    for h in sorted(lattices(n)):
        if (how := settled(h, *data)) is not None:
            count[3 if clocks(h)[0] > 1 else 2, how] += 1
            if how == "left":
                left.append(h)
    return count, left


def two_tours(g: Quotient, a: Place, b: Place, part: list[Place],
              rng: random.Random) -> dict[tuple[Place, Place], int] | None:
    """Two tours of the subgroup `part` of a and b that share out its edges, by exchanges on squares."""
    colour = {(p, u): c for p in part for c, u in enumerate((a, b))}

    def tours(c: int) -> int:
        near = {p: [] for p in part}
        for (p, u), d in colour.items():
            if d == c:
                q = g.add(p, u)
                near[p].append((q, (p, u)))
                near[q].append((p, (p, u)))
        seen, count = set(), 0
        for first in part:
            if first in seen:
                continue
            count, x, last = count + 1, first, None
            while x != first or last is None:
                seen.add(x)
                x, last = near[x][near[x][0][1] == last]
        return count

    now = tours(0) + tours(1)
    for _ in range(40 * len(part)):
        if now == 2:
            return colour
        x = rng.choice(part)
        sides = [(x, a), (g.add(x, b), a)], [(x, b), (g.add(x, a), b)]
        kinds = [{colour[e] for e in side} for side in sides]
        if len(kinds[0]) > 1 or len(kinds[1]) > 1 or kinds[0] == kinds[1]:
            continue
        for side, c in zip(sides, (kinds[1], kinds[0])):
            colour.update(dict.fromkeys(side, *c))
        new = tours(0) + tours(1)
        if new > now and rng.random() > 0.2:
            for side, c in zip(sides, kinds):
                colour.update(dict.fromkeys(side, *c))
        else:
            now = new
    return None


def start(g: Quotient, k: int, rng: random.Random) -> list[list[int]] | None:
    """The step k in one colour, and two tours in each layer of the two others."""
    steps = [g.reduce(*u) for u in UNITS]
    i, j = (x for x in range(3) if x != k)
    line = g.multiples(steps[j])
    part = sorted({g.add(p, q) for p in g.multiples(steps[i]) for q in line})
    if len(part) == g.size or not (tours := two_tours(g, steps[i], steps[j], part, rng)):
        return None
    colour = [[2] * g.size for _ in range(3)]
    number = {p: x for x, p in enumerate(g.places())}
    foot = g.zero
    for layer in range(g.size // len(part)):
        turn = rng.choice(part) if layer == 0 else g.zero  # one layer can use the tours moved
        for p in part:
            for u in (i, j):
                colour[u][number[g.add(foot, p)]] = tours[g.add(p, turn), steps[u]]
        foot = g.add(foot, steps[k])
    return colour


def search(job: tuple[Lattice, float, int]) -> tuple[Lattice, dict | None]:
    """Three tours of a group: two tours in each layer of two steps, and exchanges of the colours of the
    sides of a square until each colour is one tour. The three tours must come back as high."""
    h, seconds, seed = job
    g, rng = Quotient(h), random.Random(seed)
    places = g.places()
    n, number = g.size, {p: i for i, p in enumerate(places)}
    go = [[number[g.add(p, g.reduce(*u))] for p in places] for u in UNITS]

    def tours(colour: list[list[int]], c: int) -> tuple[int, Place]:
        near = [[] for _ in range(n)]
        for i in range(3):
            for x in range(n):
                if colour[i][x] == c:
                    near[x].append((go[i][x], i, 1, x))
                    near[go[i][x]].append((x, i, -1, x))
        seen, count, total = [False] * n, 0, [0, 0, 0]
        for first in range(n):
            if seen[first]:
                continue
            count, x, last, total = count + 1, first, None, [0, 0, 0]
            while True:
                seen[x] = True
                x, i, way, edge = near[x][1] if near[x][0][1::2] == last else near[x][0]
                last = (i, edge)
                total[i] += way
                if x == first:
                    break
        return count, max(tuple(total), tuple(-k for k in total))

    end, k = time.time() + seconds, seed
    while time.time() < end:
        k += 1
        colour = start(g, k % 3, rng) or [[i] * n for i in range(3)]
        parts, stop = [tours(colour, c)[0] for c in range(3)], min(end, time.time() + max(5, seconds / 8))
        while time.time() < stop:
            (i, j), x = rng.sample(range(3), 2), rng.randrange(n)
            y, z = go[j][x], go[i][x]
            p, q = colour[i][x], colour[j][x]
            if x in (y, z) or p == q or colour[i][y] != p or colour[j][z] != q:
                continue
            colour[i][x] = colour[i][y] = q
            colour[j][x] = colour[j][z] = p
            new = parts[:]
            new[p], new[q] = tours(colour, p)[0], tours(colour, q)[0]
            if sum(new) > sum(parts) and rng.random() > 0.35:
                colour[i][x] = colour[i][y] = p
                colour[j][x] = colour[j][z] = q
                continue
            parts = new
            if sum(parts) == 3 and len(ends := {tours(colour, c)[1] for c in range(3)}) == 1:
                return h, {"lattice": list(h), "v": list(ends.pop()), "colours": colour}
    return h, None


def layout(h: Lattice) -> tuple[Place, list[Place]]:
    """The group as a product of three note clocks, and three steps with the relations h."""
    a, b, c, d, e, f = h
    g = Product(*clocks(h))
    places = g.places()
    for t in places:
        if len(g.multiples(t)) != f:
            continue
        for r in places:
            if g.times(d, r) != g.times(-e, t):
                continue
            both = {g.add(g.times(j, r), p) for j in range(d) for p in g.multiples(t)}
            if len(both) != d * f:
                continue
            for s in places:
                if g.times(a, s) == g.add(g.times(-b, r), g.times(-c, t)) and \
                        len({g.add(g.times(j, s), p) for j in range(a) for p in both}) == g.size:
                    return g.clocks, [s, r, t]
    raise AssertionError(h)


def sheet_lean(name: str, sheet: dict, place: tuple[Place, list[Place]] | None = None) -> str:
    """The sheet and what the kernel checks. `place`: the product of note clocks and the steps in it."""
    h = tuple(sheet["lattice"])
    sizes, steps = place or layout(h)
    q, g = Quotient(h), Product(*sizes)
    place = {}
    for x, y, z in q.places():
        p = g.add(g.times(x, steps[0]), g.add(g.times(y, steps[1]), g.times(z, steps[2])))
        place[p] = (x, y, z)
    assert len(place) == g.size
    order = g.places()  # as `Sheet.index` counts them
    colours = {(j, p): sheet["colours"][j][i] for j in range(3) for i, p in enumerate(q.places())}
    following, meets = [], []
    for c in range(3):
        for first in range(6):  # the first move from the class 0, so that the tour comes back v higher
            x, last, moves, when, total = g.zero, None, {}, {}, [0, 0, 0]
            options = lambda x: [(j, w) for j in range(3) for w in (1, -1) if colours[
                j, place[x if w == 1 else g.add(x, g.times(-1, steps[j]))]] == c]
            if (first // 2, 1 - first % 2 * 2) not in options(x):
                continue
            while x not in moves:
                j, w = (first // 2, 1 - first % 2 * 2) if last is None else \
                    next(o for o in options(x) if o != last)
                moves[x], when[x] = 2 * j + (w == -1), len(moves)
                total[j] += w
                x, last = g.add(x, g.times(w, steps[j])), (j, -w)
            assert x == g.zero and len(moves) == g.size
            if total == sheet["v"]:
                break
        else:
            raise AssertionError("no direction")
        following.append([moves[p] for p in order])
        meets.append([when[p] for p in order])

    def lists(field: str, values: list[list[int]]) -> str:
        out = []
        for row in values:
            text, line = [], "      ["
            for i, x in enumerate(row):
                word = f"{x}" + ("," if i + 1 < len(row) else "]")
                if len(line) + len(word) > 98:
                    text.append(line.rstrip())
                    line = "       "
                line += word + " "
            out.append("\n".join([*text, line.rstrip()]))
        return f"  {field} := ![\n" + ",\n".join(out) + "]\n"

    triple = ", ".join(str(s) for s in steps)
    return (
        f"/-- The steps {', '.join(f'`{s}`' for s in steps)}\n"
        f"of {' × '.join(f'`ZMod {k}`' for k in sizes)}. -/\n"
        f"def {name} : Sheet where\n"
        f"  k := {sizes[0] - 1}\n  m := {sizes[1] - 1}\n  n := {sizes[2] - 1}\n"
        f"  e := ![{triple}]\n  v := ![{', '.join(map(str, sheet['v']))}]\n"
        + lists("next", following) + lists("pos", meets)
        + f"\ntheorem {name}_good : {name}.Good := by decide +kernel\n")


HEAD = '''module

public import MusicConjectures.Paths.QuotientPattern

/-!
# Sheets for `QuotientPattern.lean`

Written by `scripts/alspach_lattices.py --lean` from `scripts/alspach_quotient_patterns.json`; do
not edit by hand. Each sheet is three tours on a product of three note clocks (the first can have
one note), and `Sheet.Good` is checked by the kernel. By `Sheet.Good.isHamiltonDecomposableInto` it
gives three Hamilton cycles on every group above it whose kernel is generated by
`v 0 s + v 1 r + v 2 t`.
-/

@[expose] public section

namespace LiftedTours.Sheet

'''


# files not written: LiftedIndexFive.lean settles every group that their sheets serve
COVERED = {2, 4, 5}


def main() -> None:
    sheets = json.loads(DATA.read_text()) if DATA.exists() else []
    stocks = json.loads(BLOCKS.read_text()) if BLOCKS.exists() else []
    walks = json.loads(WALKS.read_text()) if WALKS.exists() else []
    if sys.argv[1:] == ["--lean"]:
        cost = [(h[0] * h[3] * h[5]) ** 2 for h in (s["lattice"] for s in sheets)]
        parts = [[] for _ in range(PARTS)]
        for i, sheet in enumerate(sheets):
            part = (sum(cost[:i]) + cost[i] // 2) * PARTS // sum(cost)
            parts[part].append(sheet_lean(f"sheet{i + 1}", sheet))
        for i, part in enumerate(parts):
            if i + 1 in COVERED:
                continue
            LEAN.joinpath(f"QuotientSheets{i + 1}.lean").write_text(
                HEAD + "\n".join(part) + "\nend LiftedTours.Sheet\n")
        return
    finding = sys.argv[1:2] == ["--search"]
    lo, hi = map(int, sys.argv[2:4] if finding else sys.argv[1:3])
    count, left = Counter(), []
    with Pool() as pool:
        for c, some in pool.imap_unordered(sort, [(n, sheets, stocks, walks) for n in range(hi, lo - 1, -1)]):
            count += c
            left += some
        if finding:
            for h, sheet in pool.imap_unordered(search, [(h, float(sys.argv[4]), 1) for h in sorted(left)]):
                print(h, sheet and sheet["v"], flush=True)
                if sheet:
                    sheets.append(sheet)
            Path(sys.argv[5]).write_text(json.dumps(sheets) + "\n")
            return
    print(f"groups of {lo} to {hi} elements, not cyclic, three steps up to symmetry:")
    for rank in (2, 3):
        part = {how: count[rank, how] for how in ("theorems", "sheets", "blocks", "walks", "left")}
        print(f"  {rank} note clocks: {sum(part.values())} choices; settled by the theorems of "
              f"alspach_groups.py {part['theorems']}, by the sheets alone {part['sheets']}, by the blocks alone {part['blocks']}, "
              f"by the walks alone {part['walks']}, left {part['left']}")
    for h in sorted(left, key=lambda h: (h[0] * h[3] * h[5], h)):
        print("   ", h[0] * h[3] * h[5], "elements,", " x ".join(f"Z_{k}" for k in clocks(h) if k > 1),
              "relations", *rows(h))


if __name__ == "__main__":
    main()
