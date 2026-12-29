"""Layers of 7 to 18 notes with six neighbours: exchanges that repeat, as Lean certificates.

Four steps where three of them stay in a layer of n notes: x layers, and the fourth step goes up
from layer to layer and comes back moved by s. Each layer splits into three tours; one exchange in
each gap for each of them makes three tours of all notes. The steps up must end as one closed tour.

As in alspach_small_layers.py, the steps up are cut open and are 2 n ends joined in pairs. A base of
gaps closes them to one tour, and a block of two gaps leaves the pairs as they are, so that it can
be repeated: one search serves every number of layers of the same parity. The base is as short as
can be: with g gaps, at most 3 g + 1 tours become one.

    python scripts/alspach_three_layers.py           search all shapes, print the layers of a base
    python scripts/alspach_three_layers.py --lean     write MusicConjectures/Paths/ThreeLayers*.lean

The choice of exchanges is random; LayerBasesMany.lean says what the kernel checks of each answer.
"""

import random
import sys
from itertools import combinations
from math import gcd
from pathlib import Path

from alspach_small_layers import edge, wrapped

FILES = ((7, 8, 9, 10, 11, 12, 13), (14, 15), (16, 17), (18,))


def round_trip(near, n, rng, limit=4000):
    """A closed tour of all places by random search, next the place with the fewest ways out."""
    path, used, count = [0], [False] * n, [0]
    used[0] = True

    def go():
        count[0] += 1
        if count[0] > limit:
            return None
        v = path[-1]
        if len(path) == n:
            return list(path) if 0 in near[v] else False
        ways = [w for w in near[v] if not used[w]]
        ways.sort(key=lambda w: sum(not used[u] for u in near[w]) + rng.random())
        for w in ways:
            used[w] = True
            path.append(w)
            r = go()
            if r or r is None:
                return r
            path.pop()
            used[w] = False
        return False

    return go() or None


def steps_of(run):
    return [edge(a, b) for a, b in zip(run, run[1:] + run[:1])]


def split(edges, n, k, rng, tries=30):
    """The edges as k closed tours of all places."""
    near = [[] for _ in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)
    if k == 1:
        run, last = [0], None
        while True:
            v = run[-1]
            w = near[v][0] if near[v][0] != last else near[v][1]
            if w == 0:
                return [run] if len(run) == n else None
            last = v
            run.append(w)
    for _ in range(tries):
        run = round_trip(near, n, rng)
        rest = run and split(edges - set(steps_of(run)), n, k - 1, rng, tries)
        if rest:
            return [run] + rest
    return None


def cap(ends, n, gap):
    """The ends after the exchanges of one gap, None if a strand closes too early."""
    for a, b in gap:
        a, b = a + n, b + n
        x, y = ends[a], ends[b]
        if x == b:
            return None
        ends = ends[:]
        ends[x], ends[y], ends[a], ends[b] = y, x, b, a
    return ends


def tours_up(ends, n, s):
    """The number of closed tours when the top is joined to the bottom, moved by s."""
    seen, count = [False] * (2 * n), 0
    for start in range(2 * n):
        i = start
        count += not seen[i]
        while not seen[i]:
            j = ends[i]
            seen[i] = seen[j] = True
            i = (j - n + s) % n if j >= n else n + (j - s) % n
    return count


def triples(tours, last, rng):
    """One edge of each tour, not touching each other nor the same as in the gap before."""
    a_, b_, c_ = ([e for e in t if e != old] for t, old in zip(tours, last))
    for t in (a_, b_, c_):
        rng.shuffle(t)
    for a in a_:
        for b in b_:
            if set(a) & set(b):
                continue
            for c in c_:
                if not set(c) & {*a, *b}:
                    yield a, b, c


def base(n, tours, length, s, rng, closed=tours_up):
    """`length` gaps that leave one tour, or None; `closed` counts the tours."""
    ends, gaps, last = [(i + n) % (2 * n) for i in range(2 * n)], [], (None,) * 3
    for left in reversed(range(length)):
        best = None
        for k, gap in enumerate(triples(tours, last, rng)):
            if k > 60:
                break
            new = cap(ends, n, gap)
            count = new and closed(new, n, s)
            if not new or count > 3 * left + 1:
                continue
            value = count + 1.5 * rng.random()
            if best is None or value < best[0]:
                best = value, gap, new
            if left == 0:
                break
        if best is None:
            return None
        last, ends = best[1:]
        gaps.append(last)
    return gaps, ends


def block(ends, n, tours, last, rng):
    """Two gaps that leave the ends as they are and can follow themselves and `last`."""
    top = [[e for e in t if ends[n + e[0]] == n + e[1]] for t in tours]
    second = [(a, b, c) for a in top[0] for b in top[1] for c in top[2]
              if len({*a, *b, *c}) == 6]
    for gap in triples(tours, last, rng):
        new = cap(ends, n, gap)
        for other in second if new else ():
            if all(x != y for x, y in zip(gap, other)) and cap(new, n, other) == ends:
                return gap, other
    return None


def shapes(n):
    """The three steps and the shifts, up to multiplying by a unit: steps -> shifts."""
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    seen, out = set(), {}
    for steps in combinations(range(1, (n + 1) // 2), 3):
        if gcd(*steps, n) > 1:
            continue
        for s in range(n):
            if (steps, s) not in seen:
                out.setdefault(steps, []).append(s)
                seen |= {(tuple(sorted(min(u * d % n, -u * d % n) for d in steps)), u * s % n)
                         for u in units}
    return out


def search(n, steps, shifts, rng):
    """The tours of a layer and, for each shift and parity, a base, a block and the ends."""
    edges = {edge(t, (t + d) % n) for d in steps for t in range(n)}
    for _ in range(200):
        runs = split(edges, n, 3, rng)
        if not runs:
            continue
        tours, out = [steps_of(r) for r in runs], []
        for s in shifts:
            for parity in (1, 0):
                if n % 2 == 0 and all(d % 2 for d in steps) and s % 2 == 0 and parity == 0:
                    continue
                least = max(1, -(-(gcd(s, n) - 1) // 3))
                length = least + (least - parity) % 2
                for _ in range(300):
                    found = base(n, tours, length, s, rng)
                    more = found and block(found[1], n, tours, found[0][-1], rng)
                    if more:
                        out.append((s, found[0], more, found[1]))
                        break
                else:
                    break
            else:
                continue
            break
        else:
            return runs, out
    raise SystemExit(f"nothing found for {n, steps}")


HEAD = """module

public import MusicConjectures.Paths.ThreeLayers

/-!
# Layers with six neighbours each: {what} notes

Generated by `scripts/alspach_three_layers.py --lean`; do not edit.

`settlesThree_N`: any number of layers of `N` notes, two or more, gives four Hamilton cycles
(`SettlesThree`, `ThreeLayers.lean`). Each certificate has the three tours of a layer, the edges
exchanged in the first gaps, and a block of two gaps that can be repeated (`LayerBasesMany.lean`).
-/

@[expose] public section

namespace LayerStages
"""


def lean(n, groups):
    def show(gaps):
        return "[" + ", ".join(str(list(gap)) for gap in gaps) + "]"

    out, names = [], []
    for i, (steps, (runs, found)) in enumerate(groups.items()):
        name = f"{n}_{i}"
        names.append(name)
        out.append(f"\nprivate def t{name} : List (List ℕ) :=\n{wrapped(str(runs))}\n"
                   f"\nprivate def c{name} : List (Stock 3) := [\n")
        out.append(",\n".join(wrapped(
            f"⟨{n}, {list(steps)}, {s}, t{name}, {show(gaps)}, {show(more)}, {ends}⟩")
            for s, gaps, more, ends in found) + "]\n")
        out.append(f"\nprivate theorem ok{name} : ∀ K ∈ c{name}, K.Ok := by decide +kernel\n")
    pairs = wrapped("[" + ", ".join(f"({list(steps)}, c{name})"
                                    for steps, name in zip(groups, names)) + "]")
    oks = wrapped(", ".join(f"ok{name}" for name in names) + ", by simp⟩")
    out.append(f"\n/-- **Layers of {n} notes.** -/\n"
               f"theorem settlesThree_{n} : SettlesThree {n} := by\n"
               f"  refine settlesThree_of (L :=\n{pairs}) ?_\n    (by decide +kernel)\n"
               f"  simp only [List.forall_mem_cons]\n  exact ⟨\n{oks}\n")
    return "".join(out)


def main():
    rng = random.Random(7)
    root = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
    for k, sizes in enumerate(FILES, 1):
        what = " and ".join(filter(None, [", ".join(map(str, sizes[:-1])), str(sizes[-1])]))
        text = HEAD.format(what=what)
        for n in sizes:
            groups = {steps: search(n, steps, shifts, rng) for steps, shifts in shapes(n).items()}
            for steps, (_, found) in groups.items():
                for s, gaps, _, _ in found:
                    print(f"{n} notes, steps {steps}, shift {s}: from {len(gaps) + 1} layers")
            text += lean(n, groups)
        if "--lean" in sys.argv:
            path = root / f"ThreeLayers{k}.lean"
            path.write_text(text + "\nend LayerStages\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
