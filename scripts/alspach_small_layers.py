"""Layers of 5 to 16 notes: exchanges that repeat, written as Lean certificates.

Three steps where two of them stay in a layer of n notes: x layers, and the third step goes up from
layer to layer and comes back moved by s (see alspach_layers.py). Each layer splits into two tours;
one exchange in each gap for each tour makes these two tours of all notes. The steps up must end as
one closed tour too.

Cut open, the steps up are 2 n ends joined in pairs. This script looks for exchanges in the first
gaps (a base) and for a block of two gaps that leaves the pairs as they are: the block can then be
repeated, so one search serves every number of layers of the same parity. When parity forbids one
exchange for each gap (n even, both steps odd, s even), one more is made from the last layer back
to the first, at an edge that one tour runs the same way in both places. With an even number of
layers that edge must be run in opposite ways: `flipped` finds splits that have one.

    python scripts/alspach_small_layers.py           search all shapes, print the layers of a base
    python scripts/alspach_small_layers.py --lean     write MusicConjectures/Paths/SmallLayers*.lean
    python scripts/alspach_small_layers.py --even     write only SmallLayersEven.lean

The choice of exchanges is random; LayerBases.lean says what the kernel checks of each answer.
"""

import random
import sys
from math import gcd
from pathlib import Path

from alspach_layers import two_tours

FILES = ((5, 6, 7, 8, 9, 10, 11), (12, 13), (14, 15), (16,))


def edge(a, b):
    return (min(a, b), max(a, b))


def splits(n, p, q):
    """All ways to split the layer into two tours, as closed runs from 0 (small n only)."""
    every = {edge(t, (t + d) % n) for d in (p, q) for t in range(n)}
    near = [[w for w in range(n) if w != v and edge(v, w) in every] for v in range(n)]
    out = []

    def go(path):
        if len(path) < n:
            for w in near[path[-1]]:
                if w not in path:
                    go(path + [w])
        elif 0 in near[path[-1]] and path[1] < path[-1]:
            rest = run_of(n, every - {edge(a, b) for a, b in zip(path, path[1:] + [0])})
            if len(rest) == n:
                out.append([path, rest])

    go([0])
    return out


def run_of(n, edges):
    near = [[] for _ in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)
    run, before, v = [0], None, 0
    while True:
        before, v = v, next(w for w in near[v] if w != before)
        if v == 0:
            return run
        run.append(v)


def shapes(n):
    """Steps p, q and shift s, one of each kind up to multiplication by a unit; s generates less
    than the whole layer."""
    units = [u for u in range(1, n) if gcd(u, n) == 1]

    def small(t):
        return min(t % n, -t % n)

    return sorted({min((tuple(sorted((small(p * u), small(q * u)))), small(s * u)) for u in units)
                   for q in range(2, (n + 1) // 2) for p in range(1, q) if gcd(gcd(p, q), n) == 1
                   for s in range(n) if gcd(s, n) > 1})


def same_way(run, u, v, s):
    n, at = len(run), {t: i for i, t in enumerate(run)}
    return (at[v] - at[u]) % n == (at[(v + s) % n] - at[(u + s) % n]) % n


def opposite(run, u, v, s):
    n, at = len(run), {t: i for i, t in enumerate(run)}
    return s % n != 0 and (at[v] - at[u]) % n == (at[(u + s) % n] - at[(v + s) % n]) % n


def attempt(n, s, x, runs, blocked, rng):
    """Exchanges in the x - 1 gaps, joining two of the steep tours whenever possible: the gaps and
    the edge of the last gap (or None), if one steep tour is left."""
    near = [[] for _ in range(n * x)]

    def link(a, b):
        near[a].append(b)
        near[b].append(a)

    def cut(a, b):
        near[a].remove(b)
        near[b].remove(a)

    def label():
        cycle, place, count = [-1] * (n * x), [0] * (n * x), 0
        for i in range(n * x):
            if cycle[i] < 0:
                before, v, k = None, i, 0
                while cycle[v] < 0:
                    cycle[v], place[v] = count, k
                    k += 1
                    w = near[v][0] if near[v][0] != before else near[v][1]
                    before, v = v, w
                count += 1
        return cycle, place, count

    for g in range(x):
        for t in range(n):
            link(g * n + t, (g + 1) * n + t if g < x - 1 else (t + s) % n)
    w = None
    if blocked:
        cycle = label()[0]
        ways = [(a, b) for a, b in zip(runs[0], runs[0][1:] + runs[0][:1])
                if (same_way if x % 2 else opposite)(runs[0], a, b, s)]
        u, v = w = rng.choice([y for y in ways if cycle[y[0]] != cycle[y[1]]] or ways)
        top = (x - 1) * n
        cut(top + u, (u + s) % n)
        cut(top + v, (v + s) % n)
        link(top + u, top + v)
        link((u + s) % n, (v + s) % n)
    gaps = [[None, None] for _ in range(x - 1)]
    for g in range(x - 1):
        for c in (0, 1):
            cycle, place, _ = label()
            used = gaps[g][0] if c else ()
            ban = [edge(*gaps[g - 1][c])] if g else []
            if w and c == 0:
                ban += [edge((w[0] + s) % n, (w[1] + s) % n)] if g == 0 else []
                ban += [edge(*w)] if g == x - 2 else []

            def up(t):
                d = place[(g + 1) * n + t] - place[g * n + t]
                return d == 1 or d < -1

            kinds = ([], [], [])
            for a, b in zip(runs[c], runs[c][1:] + runs[c][:1]):
                if edge(a, b) not in ban and a not in used and b not in used:
                    other = cycle[g * n + a] != cycle[g * n + b]
                    kinds[0 if other else 1 if up(a) == up(b) else 2].append((a, b))
            choice = next((k for k in kinds if k), None)
            if not choice:
                return None
            a, b = gaps[g][c] = rng.choice(choice)
            cut(g * n + a, (g + 1) * n + a)
            cut(g * n + b, (g + 1) * n + b)
            link(g * n + a, g * n + b)
            link((g + 1) * n + a, (g + 1) * n + b)
    return (gaps, w) if label()[2] == 1 else None


def cap(ends, n, gap):
    """The pairs of ends after the exchanges of one gap; None if a loop closes."""
    ends = ends[:]
    for a, b in gap:
        a, b = a + n, b + n
        x, y = ends[a], ends[b]
        if x == b:
            return None
        ends[x], ends[y], ends[a], ends[b] = y, x, b, a
    return ends


def block(ends, n, runs, last, w):
    """Two gaps to put on top that leave the ends joined as they are."""
    first, second = ([edge(a, b) for a, b in zip(r, r[1:] + r[:1])] for r in runs)
    for h in first:
        for k in second:
            if h == edge(*last[0]) or k == edge(*last[1]) or set(h) & set(k):
                continue
            middle = cap(ends, n, (h, k))
            if middle is None:
                continue
            for f in first:
                if f == h or ends[n + f[0]] != n + f[1] or (w and f == edge(*w)):
                    continue
                for j in second:
                    if j != k and ends[n + j[0]] == n + j[1] and not set(f) & set(j) and \
                            cap(middle, n, (f, j)) == ends:
                        return [(h, k), (f, j)]
    return None


def search(n, p, q, s, odd, rng):
    """A certificate for the fewest layers of this parity: runs, base, block, last edge, ends."""
    blocked = n % 2 == 0 and p % 2 == q % 2 == 1 and s % 2 == 0
    if blocked and not odd:
        return None
    if n <= 8:
        pool = splits(n, p, q)
    else:
        found = [two_tours(n, p, q, rng) for _ in range(40)]
        pool = [[run_of(n, y) for y in t] for t in found if t]
    pool += [r[::-1] for r in pool]
    if blocked:
        pool = [r for r in pool if any(
            same_way(r[0], a, b, s) for a, b in zip(r[0], r[0][1:] + r[0][:1]))]
    x = 3 if odd else 4
    while gcd(s, n) > 2 * x - 1:
        x += 2
    for _ in range(20000):
        runs = rng.choice(pool)
        found = attempt(n, s, x, runs, blocked, rng)
        if found:
            gaps, w = found
            ends = [(i + n) % (2 * n) for i in range(2 * n)]
            for y in gaps:
                ends = cap(ends, n, y)
            more = block(ends, n, runs, gaps[-1], w)
            if more:
                return runs, gaps, more, w, ends
    raise SystemExit(f"nothing found for {n, p, q, s, odd}")


def flipped(n, p, q, runs, rng):
    """The same split after one to three squares change colour, if both tours stay whole."""
    cycles = [{edge(a, b) for a, b in zip(r, r[1:] + r[:1])} for r in runs]
    for _ in range(rng.choice((1, 1, 2, 3))):
        y, d = rng.randrange(n), rng.choice((q, -q))
        flat = {edge(y, (y + p) % n), edge((y + d) % n, (y + p + d) % n)}
        up = {edge(y, (y + d) % n), edge((y + p) % n, (y + p + d) % n)}
        for i in (0, 1):
            if flat <= cycles[i] and up <= cycles[1 - i]:
                cycles[i], cycles[1 - i] = cycles[i] - flat | up, cycles[1 - i] - up | flat
                break
    out = [run_of(n, y) for y in cycles]
    return out if all(len(r) == n for r in out) else None


def search_even(n, p, q, s, rng):
    """A certificate for the fewest layers, an even number, when parity forbids one exchange for each
    gap: one more is made in the last gap."""
    pool = splits(n, p, q) if n <= 8 else [
        [run_of(n, y) for y in t] for t in (two_tours(n, p, q, rng) for _ in range(40)) if t]
    pool += [y for y in (flipped(n, p, q, r, rng) for r in pool[:40] for _ in range(12)) if y]
    pool += [r[::-1] for r in pool]
    pool = [r for r in pool if any(
        opposite(r[0], a, b, s) for a, b in zip(r[0], r[0][1:] + r[0][:1]))]
    x = 4
    while gcd(s, n) > 2 * x - 1:
        x += 2
    for _ in range(20000):
        runs = rng.choice(pool)
        found = attempt(n, s, x, runs, True, rng)
        if found:
            gaps, w = found
            ends = [(i + n) % (2 * n) for i in range(2 * n)]
            for y in gaps:
                ends = cap(ends, n, y)
            more = block(ends, n, runs, gaps[-1], w)
            if more:
                return runs, gaps, more, w, ends
    raise SystemExit(f"nothing found for {n, p, q, s}, an even number of layers")


HEAD = """module

public import MusicConjectures.Paths.LayerTable

/-!
# Layers with four neighbours each: {what}

Generated by `scripts/alspach_small_layers.py --lean`; do not edit.

`settles_N`: any number of layers of `N` notes, three or more, gives three Hamilton cycles
(`Settles`, `LayerTable.lean`). Each certificate has the two tours of a layer, the edges exchanged
in the first gaps, and a block of two gaps that can be repeated (`LayerBases.lean`).
-/

@[expose] public section

namespace LayerStages
"""


def wrapped(text):
    lines, line = [], "  "
    for word in text.split(" "):
        if len(line) + len(word) + 1 > 98:
            lines.append(line.rstrip())
            line = "    "
        line += word + " "
    return "\n".join(lines + [line.rstrip()])


def lean(n, certificates, kind=""):
    out = []
    for i, (p, q, s, (runs, gaps, more, w, ends)) in enumerate(certificates):
        def show(y):
            return "[" + ", ".join(f"(({a}, {b}), ({c}, {d}))" for (a, b), (c, d) in y) + "]"

        last = f"some ({w[0]}, {w[1]})" if w else "none"
        body = wrapped(f"⟨{n}, {p}, {q}, {s}, {runs[0]}, {runs[1]}, {show(gaps)}, {show(more)}, "
                       f"{last}, {ends}⟩")
        out.append(f"\nprivate def c{n}_{i} : Cert :=\n{body}\n"
                   f"\nprivate theorem ok{n}_{i} : c{n}_{i}.Ok := by decide +kernel\n")
    names = wrapped("[" + ", ".join(f"c{n}_{i}" for i in range(len(certificates))) + "]")
    oks = wrapped(", ".join(f"ok{n}_{i}" for i in range(len(certificates))) + ", by simp⟩")
    first = " (by decide)" if kind else ""
    out.append(f"\n/-- **Layers of {n} notes.** -/\n"
               f"theorem settles{kind}_{n} : Settles{kind} {n} := by\n"
               f"  refine settles{kind}_of{first} (L :=\n{names}) ?_\n    (by decide +kernel)\n"
               f"  simp only [List.forall_mem_cons]\n  exact ⟨\n{oks}\n")
    return "".join(out)


EVEN = """module

public import MusicConjectures.Paths.LayerTable

/-!
# An even number of layers with four neighbours each, where parity asks for one exchange more

Generated by `scripts/alspach_small_layers.py --lean`; do not edit.

`settlesEven_N`: an even number of layers of `N` notes, four or more, with two odd steps and an even
shift, gives three Hamilton cycles (`SettlesEven`, `LayerTable.lean`), for `N` from 8 to 16. Each
certificate has the two tours of a layer, the edges exchanged in the first gaps, a block of two gaps
that can be repeated, and the edge exchanged in the last gap (`LayerBases.lean`).
-/

@[expose] public section

namespace LayerStages
"""


def even():
    rng = random.Random(5)
    text = EVEN
    for n in range(8, 17, 2):
        certificates = []
        for (p, q), s in shapes(n):
            if p % 2 and q % 2 and s % 2 == 0 and s:
                found = search_even(n, p, q, s, rng)
                certificates.append((p, q, s, found))
                print(f"{n} notes, steps {p} {q}, shift {s}, one exchange more:",
                      f"from {len(found[1]) + 1} layers")
        text += lean(n, certificates, "Even")
    if len(sys.argv) > 1:
        path = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
        (path / "SmallLayersEven.lean").write_text(
            text + "\nend LayerStages\n", encoding="utf-8", newline="\n")


def main():
    if "--even" in sys.argv:
        return even()
    rng = random.Random(7)
    root = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
    for k, sizes in enumerate(FILES, 1):
        text = HEAD.format(what=" and ".join(filter(None, [", ".join(map(str, sizes[:-1])),
                                                           str(sizes[-1])])) + " notes")
        for n in sizes:
            certificates = []
            for (p, q), s in shapes(n):
                for odd in (1, 0):
                    found = search(n, p, q, s, odd, rng)
                    if found:
                        certificates.append((p, q, s, found))
                        print(f"{n} notes, steps {p} {q}, shift {s}:",
                              f"from {len(found[1]) + 1} layers")
            text += lean(n, certificates)
        if "--lean" in sys.argv:
            path = root / f"SmallLayers{k}.lean"
            path.write_text(text + "\nend LayerStages\n", encoding="utf-8", newline="\n")
    even()


if __name__ == "__main__":
    main()
