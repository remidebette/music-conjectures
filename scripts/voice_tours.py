# /// script
# requires-python = ">=3.11"
# ///
"""Voice-leading tours: play every k-note chord of an n-note clock once, one voice moving a
half step each time.

The graph: vertices are the k-subsets of Z/n; two are joined when one voice moves by +1 or -1
(mod n) onto a free note. Graph theory calls it the k-token graph of the cycle C_n (R.
Fabila-Monroy et al., "Token graphs", Graphs Combin. 28 (2012), read: section 6). A tour is a
Hamiltonian path, a closed tour a Hamiltonian cycle.

Known answer (T. C. Enns, Discrete Math. 122 (1993) 153-165, doi:10.1016/0012-365X(93)90292-2;
Thm 2 p. 164 and Thm 1 p. 154): a tour exists unless n and k are both even; a closed tour too, except k = 2 or n - 2 with n >= 7.

What this script does, all computed, nothing proved:
- `table`: for each n, k the two sides of the parity colouring (sum of the notes, mod 2: one
  move changes it by 1 or by n - 1, odd when n is even), and a closed tour searched by a random
  walk of backbite moves (Posa rotations); when one is found it is checked edge by edge.
- `round-robin`: our variant, voices labelled in cyclic order and moving strictly in turn
  (0, 1, 2, 0, ... or the reverse); exhaustive search over every starting chord class and both
  orders, with a step budget ("unknown" when it runs out).
- `round-robin-count`: the counting test that rules out voices in turn (see that function).
- `show`: one closed tour of the 220 three-note chords of 12 notes, spelled with sharps.
- `lean`: closed tours of the k-note chords of n notes, printed as a Lean module of chords
  (`MusicConjectures/VoiceLeading/Data/VoiceToursData.lean`), which `VoiceToursTwelve` (3 notes)
  and `VoiceToursTwelveFive` (5 notes) have the kernel check move by move.
- `lift`: a test of the induction planned for Enns's constructions (n to n + 2 notes, the
  window of the three top notes; `notes/problems/voice-leading-tours.md`, Lean, plan): random
  closed tours of k and k - 2 notes on n notes are lifted run by run to two cycles on n + 2
  notes, checked to cover every chord once with every step a move, and the "squares" that
  would join them into one closed tour are counted.
- `lean-small`: the same for the small note clocks that `VoiceToursSmall` needs (closed tours
  of 2 notes of 5, and of 3 or 4 notes of 6 to 9), printed as
  `MusicConjectures/VoiceLeading/Data/VoiceToursSmallData.lean`.

Usage:
    python scripts/voice_tours.py table [--max-n 12]
    python scripts/voice_tours.py round-robin [--k 3] [--max-n 9]
    python scripts/voice_tours.py show
    python scripts/voice_tours.py lean --n 12 --k 3 5 > MusicConjectures/VoiceLeading/Data/VoiceToursData.lean
    python scripts/voice_tours.py lift [--max-n 11]
    python scripts/voice_tours.py lean-small > MusicConjectures/VoiceLeading/Data/VoiceToursSmallData.lean
"""

from __future__ import annotations

import argparse
import itertools
import random
import sys
from math import comb

Chord = frozenset[int]


def graph(n: int, k: int) -> tuple[list[Chord], list[list[int]]]:
    """The k-subsets of Z/n and, for each, the chords one half step of one voice away."""
    chords = [frozenset(c) for c in itertools.combinations(range(n), k)]
    index = {c: i for i, c in enumerate(chords)}
    adj: list[list[int]] = [[] for _ in chords]
    for i, c in enumerate(chords):
        for x in c:
            for d in (1, -1):
                y = (x + d) % n
                if y not in c:
                    adj[i].append(index[(c - {x}) | {y}])
    return chords, adj


def sides(n: int, chords: list[Chord]) -> tuple[int, int]:
    """Chords with an even sum of notes, chords with an odd sum (a 2-colouring when n is even)."""
    even = sum(1 for c in chords if sum(c) % 2 == 0)
    return even, len(chords) - even


def closed_tour(adj: list[list[int]], steps: int, seed: int = 0) -> list[int] | None:
    """A Hamiltonian cycle found by a random walk: extend the path at one end, or, when the
    end's chosen neighbour is already on the path, backbite (reverse the tail after it)."""
    rnd = random.Random(seed)
    n = len(adj)
    if n == 1:
        return [0]
    path = [rnd.randrange(n)]
    pos = {path[0]: 0}
    for _ in range(steps):
        if len(path) == n and path[0] in adj[path[-1]]:
            return path
        if rnd.random() < 0.5:
            path.reverse()
            pos = {v: i for i, v in enumerate(path)}
        w = rnd.choice(adj[path[-1]])
        if w not in pos:
            pos[w] = len(path)
            path.append(w)
        elif pos[w] < len(path) - 2:
            i = pos[w]
            path[i + 1:] = path[i + 1:][::-1]
            for j in range(i + 1, len(path)):
                pos[path[j]] = j
    return None


def is_closed_tour(adj: list[list[int]], tour: list[int]) -> bool:
    return sorted(tour) == list(range(len(adj))) and all(
        b in adj[a] for a, b in zip(tour, tour[1:] + tour[:1])
    )


def table(max_n: int) -> None:
    print("n  k  chords  even/odd sides  closed tour found")
    for n in range(4, max_n + 1):
        for k in range(2, n - 1):
            chords, adj = graph(n, k)
            even, odd = sides(n, chords)
            if n % 2 == 0 and even != odd:
                found = "no: sides differ (no tour at all)"
            else:
                tour = closed_tour(adj, 200 * len(adj) ** 2)
                found = "yes" if tour and is_closed_tour(adj, tour) else "not found"
            print(f"{n:2} {k:2} {comb(n, k):6}  {even:5}/{odd:<5}  {found}")


def round_robin(n: int, k: int, start: tuple[int, ...], first: int, order: int, closed: bool,
                budget: int) -> bool | None:
    """Voices labelled by their place in `start` (cyclic order never changes, since a voice
    only moves to a free neighbour); step t moves voice first + order * t (mod k)."""
    total = comb(n, k)
    seen = {frozenset(start)}
    path = [start]
    count = 0

    def rec(t: int) -> bool:
        nonlocal count
        count += 1
        if count > budget:
            raise TimeoutError
        cur = path[-1]
        v = (first + order * t) % k
        moves = [cur[:v] + ((cur[v] + d) % n,) + cur[v + 1:] for d in (1, -1)
                 if (cur[v] + d) % n not in cur]
        if len(path) == total:
            return not closed or any(frozenset(m) == frozenset(start) for m in moves)
        for m in moves:
            s = frozenset(m)
            if s not in seen:
                seen.add(s)
                path.append(m)
                if rec(t + 1):
                    return True
                seen.discard(s)
                path.pop()
        return False

    try:
        return rec(0)
    except TimeoutError:
        return None


def classes(n: int, k: int) -> list[tuple[int, ...]]:
    """One chord per transposition class (smallest transposition, as a sorted tuple)."""
    return sorted({min(tuple(sorted((x - r) % n for x in c)) for r in range(n))
                   for c in itertools.combinations(range(n), k)})


def round_robin_table(k: int, max_n: int, budget: int = 2_000_000) -> None:
    print(f"voices move in turn, {k}-note chords: n, open tour, closed tour")
    for n in range(k + 2, max_n + 1):
        result = {}
        for closed in (False, True):
            starts = [tuple(range(k))] if closed else classes(n, k)
            answers = [round_robin(n, k, s, f, o, closed, budget)
                       for s in starts for f in range(k) for o in (1, -1)]
            result[closed] = ("yes" if True in answers else
                              "unknown" if None in answers else "no")
        print(f"{n:2}  open: {result[False]:7}  closed: {result[True]}")


SHARPS = "C C# D D# E F F# G G# A A# B".split()


def show() -> None:
    chords, adj = graph(12, 3)
    tour = closed_tour(adj, 3_000_000)
    assert tour and is_closed_tour(adj, tour)
    for row in range(0, len(tour), 10):
        print("  ".join("-".join(SHARPS[x] for x in sorted(chords[i])) for i in tour[row:row + 10]))


def lean(n: int, ks: list[int]) -> None:
    """A Lean module with one closed tour for each k, as a list of chords (sets of ZMod n)."""
    print("import Mathlib.Data.ZMod.Defs\nimport Mathlib.Data.Finset.Insert\n")
    print("/-!\n# Closed voice-leading tours, as data\n")
    print(f"Printed by `python scripts/voice_tours.py lean --n {n} --k {' '.join(map(str, ks))}`"
          " (a random\nbackbite walk, seed 0, each tour checked move by move here first); checked"
          " by the kernel in\n`VoiceToursTwelve` (3 notes) and\n"
          "`VoiceToursTwelveFive` (5 notes).\n-/\n")
    print("namespace VoiceToursData\n")
    for k in ks:
        chords, adj = graph(n, k)
        tour = closed_tour(adj, 200 * len(adj) ** 2)
        assert tour and is_closed_tour(adj, tour)
        print(f"/-- A closed tour of the {len(tour)} chords of {k} notes on {n} notes. -/")
        print(f"def tour{n}x{k} : List (Finset (ZMod {n})) := [")
        items = ["{" + ", ".join(map(str, sorted(chords[i]))) + "}" for i in tour]
        per = max(1, 96 // (len(items[0]) + 2))
        for row in range(0, len(items), per):
            end = "," if row + per < len(items) else "]"
            print("  " + ", ".join(items[row:row + per]) + end)
        print()
    print("end VoiceToursData")


def grid(length: int, e: int, f: int) -> list[tuple[int, int]]:
    """A path through every cell of 3 rows (0, 1, 2) by `length` columns, from row e of the first
    column to row f of the last (e, f in {0, 2}; not length 1 with e = f): two columns down and
    up at a time, the last one to three columns by hand."""
    o = 2 - e
    if length == 0:
        return []
    if length == 1:
        return [(0, e), (0, 1), (0, o)]
    if length == 2 and e != f:
        return [(0, e), (1, e), (1, 1), (0, 1), (0, o), (1, o)]
    if length == 3 and e == f:
        return [(0, e), (0, 1), (0, o), (1, o), (2, o), (2, 1), (1, 1), (1, e), (2, e)]
    return [(0, e), (0, 1), (0, o), (1, o), (1, 1), (1, e)] + [
        (c + 2, r) for c, r in grid(length - 2, e, f)]


def lift_cycle(cycle: list[Chord], blown, side, cell, single) -> list[Chord]:
    """Lift a closed tour run by run: a chord that is not `blown` up gives one chord, a run of
    blown-up chords a 3-row grid entered and left on the rows `side` says."""
    start = next(i for i, x in enumerate(cycle) if not blown(x))
    c = cycle[start:] + cycle[:start]
    out, i = [], 0
    while i < len(c):
        if not blown(c[i]):
            out.append(single(c[i]))
            i += 1
            continue
        j = i
        while j < len(c) and blown(c[j]):
            j += 1
        run = c[i:j]
        e, f = side(c[i - 1], c[i]), side(c[j % len(c)], c[j - 1])
        out += [cell(run[col], row) for col, row in grid(len(run), e, f)]
        i = j
    return out


def lift(max_n: int) -> None:
    """Lift closed tours of k and k - 2 notes on n notes to n + 2 notes (top three notes
    n - 1, n, n + 1 as one window), check the two cycles, count the joining squares."""
    def moved(a: Chord, b: Chord) -> int:
        return next(iter(a - b))
    for n in range(5, max_n + 1):
        for k in range(3, n):
            if (n % 2 == 0 and k % 2 == 0) or k - 2 in (2, n - 2) and n >= 7 or k == n - 1:
                continue
            ch, ad = graph(n, k)
            ch2, ad2 = graph(n, k - 2)
            t1, t2 = closed_tour(ad, 200 * len(ad) ** 2), closed_tour(ad2, 200 * len(ad2) ** 2, 1)
            if not (t1 and t2) or k in (2, n - 2) and n >= 7:
                continue
            top = [n - 1, n, n + 1]
            low = lift_cycle(  # at most one voice in the window: k notes, the window as n - 1
                [ch[i] for i in t1], lambda x: n - 1 in x,
                lambda w, x: 0 if moved(w, x) == n - 2 else 2,
                lambda x, r: (x - {n - 1}) | {top[r]}, lambda x: x)
            high = lift_cycle(  # two or three voices in the window: k - 2 notes
                [ch2[i] for i in t2], lambda y: n - 1 not in y,
                lambda v, y: 0 if moved(y, v) == n - 2 else 2,
                lambda y, r: y | [{n, n + 1}, {n - 1, n + 1}, {n - 1, n}][r],
                lambda y: y | {n, n + 1})
            big, _ = graph(n + 2, k)
            index = {c: i for i, c in enumerate(big)}
            _, adj = graph(n + 2, k)
            ok = sorted(index[c] for c in low + high) == list(range(len(big))) and all(
                index[b] in adj[index[a]] for cyc in (low, high)
                for a, b in zip(cyc, cyc[1:] + cyc[:1]))
            pos = {c: i for i, c in enumerate(high)}
            squares = sum(
                1 for a, b in zip(low, low[1:] + low[:1]) for c in adj[index[a]]
                if big[c] in pos for d in adj[index[b]] if big[d] in pos
                and abs(pos[big[c]] - pos[big[d]]) in (1, len(high) - 1))
            print(f"n={n + 2} k={k}: lifts {'cover, every step a move' if ok else 'FAIL'};"
                  f" {squares} squares")


SMALL = [(5, 2), (6, 3), (7, 3), (8, 3), (9, 3), (9, 4)]


def lean_small() -> None:
    """A Lean module with one closed tour for each (n, k) of `SMALL`."""
    print("module\n\npublic import Mathlib.Data.ZMod.Defs\npublic import Mathlib.Data.Finset.Insert\n")
    print("/-!\n# Closed voice-leading tours on small note clocks, as data\n")
    print("Printed by `python scripts/voice_tours.py lean-small` (a random backbite walk, seed 0,"
          " each tour\nchecked move by move there first); checked by the kernel in"
          " `MusicConjectures.VoiceToursSmall`.\n-/\n")
    print("@[expose] public section\n\nnamespace VoiceToursData\n")
    for n, k in SMALL:
        chords, adj = graph(n, k)
        tour = closed_tour(adj, 200 * len(adj) ** 2)
        assert tour and is_closed_tour(adj, tour)
        print(f"/-- A closed tour of the {len(tour)} chords of {k} notes on {n} notes. -/")
        print(f"def tour{n}x{k} : List (Finset (ZMod {n})) := [")
        items = ["{" + ", ".join(map(str, sorted(chords[i]))) + "}" for i in tour]
        per = max(1, 96 // (len(items[0]) + 2))
        for row in range(0, len(items), per):
            end = "," if row + per < len(items) else "]"
            print("  " + ", ".join(items[row:row + per]) + end)
        print()
    print("end VoiceToursData")


def same_parity_gaps(n: int, k: int, parity: int) -> int:
    """Chords of k notes on n whose k gaps (round the note clock) all have the given parity."""
    return sum(1 for c in itertools.combinations(range(n), k)
               if all((c[(i + 1) % k] - c[i]) % n % 2 == parity for i in range(k)))


def round_robin_count(k: int, max_n: int) -> None:
    """The counting obstruction for voices in turn (our argument, PR #4 note).

    Gaps g_0..g_{k-1}: g_j from voice j to voice j + 1. Moving voice j flips the parity of
    g_{j-1} and g_j, whatever the direction, so the gaps' parity pattern at step t depends only
    on t mod k and on the start, and the k patterns of one period are distinct. A pattern that
    every rotation fixes (all gaps odd, or all even) is then met at one residue of t mod k only:
    the chords with that pattern fill exactly that residue class of the tour, which holds
    floor(T/k) or ceil(T/k) chords, T = C(n, k). Prints the note clocks that pass this test."""
    for kk in range(3, k + 1):
        passing = []
        for n in range(kk + 2, max_n + 1):
            total = comb(n, kk)
            sizes = (total // kk, -(-total // kk))
            ok = True
            for parity in (0, 1):
                count = same_parity_gaps(n, kk, parity)
                if count and count not in sizes:
                    ok = False
            if ok:
                passing.append(n)
        print(f"{kk} voices in turn, note clocks n <= {max_n} not ruled out by the count: {passing}")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("table")
    t.add_argument("--max-n", type=int, default=12)
    r = sub.add_parser("round-robin")
    r.add_argument("--k", type=int, default=3)
    r.add_argument("--max-n", type=int, default=9)
    rc = sub.add_parser("round-robin-count")
    rc.add_argument("--k", type=int, default=7)
    rc.add_argument("--max-n", type=int, default=24)
    sub.add_parser("show")
    le = sub.add_parser("lean")
    le.add_argument("--n", type=int, default=12)
    le.add_argument("--k", type=int, nargs="+", default=[3])
    sub.add_parser("lean-small")
    li = sub.add_parser("lift")
    li.add_argument("--max-n", type=int, default=11)
    args = parser.parse_args()
    if args.cmd == "table":
        table(args.max_n)
    elif args.cmd == "round-robin":
        round_robin_table(args.k, args.max_n)
    elif args.cmd == "round-robin-count":
        round_robin_count(args.k, args.max_n)
    elif args.cmd == "lean":
        lean(args.n, args.k)
    elif args.cmd == "lean-small":
        lean_small()
    elif args.cmd == "lift":
        lift(args.max_n)
    else:
        show()


if __name__ == "__main__":
    main()
