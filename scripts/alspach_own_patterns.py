# /// script
# requires-python = ">=3.10"
# ///
"""Three tours on a finite quotient, for the neighbours s, -s, r, -r, a, b with 2 a = 2 b = 0.

A choice of steps is a lattice L of relations: the (x, y, i, j) with x s + y r + i a + j b = 0. A pattern is
three closed walks that share out the edges of the group of a larger lattice M. The walk c closes with a sum of
moves v(c) in M. When each v(c) generates M modulo L, the pattern gives three Hamilton cycles for the choice
(MusicConjectures/Paths/OwnPattern.lean). So one pattern serves infinitely many groups.

1. `python scripts/alspach_own_patterns.py --search 8 72 60`: looks for patterns for the choices in groups of 8 to
   72 elements that the theorems leave (alspach_involutions.py), and adds them to
   scripts/alspach_own_patterns.json. 60: the most classes of a pattern.
2. `... --lean`: writes MusicConjectures/Paths/OwnSheets1.lean and the next ones from that file.

Computation; Lean checks each pattern.
"""
import json
import random
import sys
import time
from collections import Counter
from itertools import product
from multiprocessing import Pool
from pathlib import Path

from alspach_small_turns import build, colour

DATA = Path(__file__).with_suffix(".json")
LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths"
PARTS = 6  # modules, so that the kernel checks each in about a minute or less
Lattice = tuple[tuple[int, ...], ...]
MOVES = ((1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def hermite(rows: list) -> Lattice:
    """The basis in triangular form of the lattice that the rows generate, of full rank."""
    rows, out = [list(r) for r in rows], []
    for c in range(4):
        while True:
            some = [r for r in rows if r[c]]
            low = min(some, key=lambda r: abs(r[c]))
            if len(some) == 1:
                break
            for r in some:
                if r is not low:
                    q = r[c] // low[c]
                    r[:] = [x - q * y for x, y in zip(r, low)]
        rows = [r for r in rows if r is not low]
        out.append(low if low[c] > 0 else [-x for x in low])
    for c in range(3, -1, -1):
        for r in out[:c]:
            q = r[c] // out[c][c]
            r[:] = [x - q * y for x, y in zip(r, out[c])]
    return tuple(map(tuple, out))


def least(lattice: Lattice, v: tuple) -> tuple:
    """The representative of v modulo the lattice."""
    v = list(v)
    for c in range(4):
        q = v[c] // lattice[c][c]
        v = [x - q * y for x, y in zip(v, lattice[c])]
    return tuple(v)


def size(lattice: Lattice) -> int:
    return lattice[0][0] * lattice[1][1] * lattice[2][2] * lattice[3][3]


def places(lattice: Lattice) -> list[tuple]:
    return list(product(*(range(lattice[c][c]) for c in range(4))))


def add(lattice: Lattice, p: tuple, q: tuple) -> tuple:
    return least(lattice, tuple(x + y for x, y in zip(p, q)))


def forms(relation: tuple) -> list[Lattice]:
    """The lattice of a choice (alspach_involutions.py) under the names of the steps: 16 or fewer."""
    (m, n), some = relation
    rows = [(m, 0, 0, 0), (0, n, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), *some]
    out = set()
    for swap, turn, f, g in product((0, 1), (0, 1), (1, -1), (1, -1)):
        out.add(hermite([[f * (y if swap else x), g * (x if swap else y), j if turn else i, i if turn else j]
                         for x, y, i, j in rows]))
    return sorted(out)


def above(lattice: Lattice, most: int) -> set[Lattice]:
    """The lattices M that contain this one, with a cyclic quotient, where the six moves are not 0."""
    out = set()
    for g in places(lattice):
        m = hermite([*lattice, g])
        if 6 <= size(m) <= most and all(any(least(m, v)) for v in MOVES):
            out.add(m)
    return out


def generates(m: Lattice, lattice: Lattice, v: tuple) -> bool:
    return hermite([*lattice, v]) == m


def walks(m: Lattice, seed: int) -> dict | None:
    """Three closed walks on the group of m: the moves from each place, and the sums v."""
    spots = places(m)
    at = {p: i for i, p in enumerate(spots)}
    go = [[at[add(m, p, MOVES[k])] for p in spots] for k in (0, 2)]
    turn, name = [0] * len(spots), {}
    a, b = MOVES[4], MOVES[5]
    seen = set()
    for p in spots:
        if p not in seen:
            line, q = [], p
            for k in (4, 5, 4, 5):
                line.append((q, k))
                q = add(m, q, a if k == 4 else b)
            if add(m, a, b) == (0, 0, 0, 0):
                line = line[:2]
            for (q, k), (w, _) in zip(line, line[1:] + line[:1]):
                turn[at[q]], name[at[q]] = at[w], k
                seen.add(q)
    go.append(turn)
    col = colour(go, (0, 0, 0), len(spots), 0.5, seed)
    if not col:
        return None
    edges = [[] for _ in spots]
    for i, v in product(range(3), range(len(spots))):
        first, back = (2 * i, 2 * i + 1) if i < 2 else (name[v], name[v])
        edges[v].append(((i, v), first, go[i][v]))
        edges[go[i][v]].append(((i, v), back, v))
    moves, sums = [], []
    for c in range(3):
        v, last, line, total = 0, None, {}, (0, 0, 0, 0)
        while v not in line:
            last, k, w = next((e, k, w) for e, k, w in edges[v] if e != last and col[e[0]][e[1]] == c)
            line[v] = k
            total = tuple(x + y for x, y in zip(total, MOVES[k]))
            v = w
        assert len(line) == len(spots) and v == 0
        moves.append([line[v] for v in range(len(spots))])
        sums.append(total)
    return {"m": m, "next": moves, "v": sums}


def serves(p: dict, options: list[Lattice]) -> bool:
    m = tuple(map(tuple, p["m"]))
    return any(all(least(m, r) == (0, 0, 0, 0) for r in x) and all(generates(m, x, v) for v in p["v"])
               for x in options)


def search(job: tuple) -> tuple[Lattice, dict | None, list[int]]:
    """The pattern on m that serves the most of the choices listed."""
    m, wanted, seconds, seed = job
    rng, stop, best, got = random.Random(seed), time.time() + seconds, None, []
    seen = set()
    while time.time() < stop and len(got) < len(wanted):
        if p := walks(m, rng.getrandbits(32)):
            if (key := tuple(sorted(p["v"]))) in seen:
                continue
            seen.add(key)
            now = [i for i, x in wanted if serves(p, x)]
            if len(now) > len(got):
                best, got = p, now
    return m, best, got


def smith(m: Lattice) -> tuple[list[int], list[list[int]]]:
    """Sizes d and a matrix w: the group of m is the product of the note clocks of d_i notes, and the step j goes
    to the row j of w."""
    rows, w = [list(r) for r in m], [[int(i == j) for j in range(4)] for i in range(4)]
    for c in range(4):
        while True:
            r, k = min(((r, k) for r in range(c, 4) for k in range(c, 4) if rows[r][k]),
                       key=lambda x: abs(rows[x[0]][x[1]]))
            rows[c], rows[r] = rows[r], rows[c]
            for x in rows + w:
                x[c], x[k] = x[k], x[c]
            low = rows[c][c]
            for r in range(c + 1, 4):
                q = rows[r][c] // low
                rows[r] = [x - q * y for x, y in zip(rows[r], rows[c])]
            for k in range(c + 1, 4):
                q = rows[c][k] // low
                for x in rows + w:
                    x[k] -= q * x[c]
            if not any(rows[r][c] or rows[c][r] for r in range(c + 1, 4)):
                break
    sizes = [abs(rows[c][c]) for c in range(4)]
    return sizes, [[x % d for x, d in zip(r, sizes)] for r in w]


def lean(p: dict, name: str) -> str:
    m = tuple(map(tuple, p["m"]))
    sizes, step = smith(m)
    spots = places(m)
    image = {q: tuple(sum(x * step[j][c] for j, x in enumerate(q)) % sizes[c] for c in range(4)) for q in spots}
    order = {x: i for i, x in enumerate(product(*map(range, sizes)))}
    assert len(set(image.values())) == len(order) == len(spots)
    moves, pos = [], []
    for line in p["next"]:
        new, met, q = [0] * len(spots), [0] * len(spots), spots[0]
        for i, k in enumerate(line):
            new[order[image[spots[i]]]] = k
        for t in range(len(spots)):
            met[order[image[q]]] = t
            q = add(m, q, MOVES[line[spots.index(q)]])
        moves.append(new)
        pos.append(met)

    def wrap(v: object) -> str:
        lines, line = [], "    "
        for part in v.split(" "):
            if len(line) + len(part) > 98:
                lines.append(line.rstrip())
                line = "    "
            line += part + " "
        return "\n".join([*lines, line.rstrip()])

    tup = lambda x: "(" + ", ".join(map(str, x)) + ")"
    return (f"/-- {len(spots)} classes. -/\ndef {name} : Sheet where\n  sizes := {tup(d - 1 for d in sizes)}\n"
            f"  e := ![{', '.join(map(tup, step))}]\n"
            f"  v := ![{', '.join('!' + str(list(v)) for v in p['v'])}]\n"
            f"  next :=\n{wrap('!' + str(moves))}\n  pos :=\n{wrap('!' + str(pos))}\n\n"
            f"theorem {name}_good : {name}.Good := by\n  decide +kernel\n")


HEAD = '''module

public import MusicConjectures.Paths.OwnPattern

/-!
# Sheets for `OwnPattern.lean`

Written by `scripts/alspach_own_patterns.py --lean` from
`scripts/alspach_own_patterns.json`; do not edit by hand. The kernel checks each sheet.
-/

@[expose] public section

namespace OwnPatterns.Sheets

'''


def write() -> None:
    found = sorted(json.loads(DATA.read_text()), key=lambda p: (size(p["m"]), p["m"], p["v"]))
    cost = [size(p["m"]) ** 2 for p in found]
    parts = [[] for _ in range(PARTS)]
    for i, p in enumerate(found):
        part = (sum(cost[:i]) + cost[i] // 2) * PARTS // sum(cost)
        parts[part].append(lean(p, f"own{i + 1}"))
    for i, part in enumerate(parts):
        LEAN.joinpath(f"OwnSheets{i + 1}.lean").write_text(
            HEAD + "\n".join(part) + "\nend OwnPatterns.Sheets\n")
    print(len(found), "sheets")


def main() -> None:
    if sys.argv[1] == "--lean":
        write()
        return
    from alspach_involutions import left
    from alspach_small_turns import DATA as TURNS, known

    build()
    lo, hi, most = map(int, sys.argv[2:5])
    turns = json.loads(TURNS.read_text())
    found = json.loads(DATA.read_text()) if DATA.exists() else []
    with Pool(4) as pool:
        rest = [x for some in pool.imap_unordered(left, range(hi - hi % 4, lo - 1, -4)) for x in some
                if not known(*x, turns)]
        rest = {i: (n, forms(r)) for i, (n, r) in enumerate(sorted(rest))}
        rest = {i: x for i, x in rest.items() if not any(serves(p, x[1]) for p in found)}
        print(len(rest), "choices left", flush=True)
        lattices = {i: above(x[1][0], most) for i, x in rest.items()}
        tried = Counter()
        while rest:
            count = Counter(m for i in rest for m in lattices[i])
            some = sorted((m for m in count if tried[m] < 2), key=lambda m: (tried[m], -count[m], size(m)))[:8]
            if not some:
                break
            jobs = [(m, [(i, x[1]) for i, x in rest.items() if m in lattices[i]], 6 * (1 + tried[m]), tried[m])
                    for m in some]
            for m, p, got in pool.imap_unordered(search, jobs):
                tried[m] += 1
                if any(i in rest for i in got):
                    found.append(p)
                    for i in got:
                        rest.pop(i, None)
                    DATA.write_text(json.dumps(found))
                    print(size(m), "classes serve", len(got), "left", len(rest), flush=True)
        print(Counter(n for n, _ in rest.values()), len(found), "patterns")


if __name__ == "__main__":
    main()
