# /// script
# requires-python = ">=3.11"
# ///
"""Voice leadings on a note clock of n notes: the rotations suffice, and even chords move least.

Words. A *chord* of k voices is k distinct notes of Z/n (n = 12 for the usual note clock, 24
for quarter tones). A *voice leading* from chord A to chord B sends each note of A to a note of
B, one to one (a matching), each voice travelling the shorter way round the note clock. Its
*size* in L1 (the taxicab size) is the sum of the steps the voices travel; its L-infinity size is
the largest of them. A matching is a *rotation* when, both chords read upward from their lowest
note (as residues 0..n-1), note i of A goes to note i + r of B (indices mod k): these are the k
crossing-free matchings of D. Tymoczko, *A Geometry of Music* (OUP 2011), section 4.9,
pp. 145-146 ("scalar and interscalar transpositions").

What this script does, all computed, nothing proved (the proved parts are in
`KnownResults/Combinatorics/VoiceLeading/`):

- `rotations`: for every pair of k-note chords of n notes, the least L1 size over all k!
  matchings equals the least over the k rotations (Tymoczko 2011, pp. 145-146; Tymoczko,
  "The geometry of musical chords", Science 313 (2006), supplementary material, Theorem 1,
  p. 4, there in pitch space for every method obeying his distribution constraint). Also the
  L-infinity size. Pairs are taken with the first chord containing note 0 (the size does not
  change when both chords are transposed together).
- `transpositions`: Tymoczko 2006, supplementary material, Theorem 2 and its corollary,
  pp. 11-12, in L1: from a chord A of k notes to its transposition by x, no voice leading is
  smaller than the circular distance of k x from 0, and maximally even chords reach it. Checked
  for every maximally even chord (Clough and Douthett's J-sets) for n up to 24.
- `smooth`: for each chord type (chords up to transposition) of k notes on n notes, how many
  chords lie at L1 size 1 and at most 2, and the sum over the n - 1 transpositions of the least
  voice leading to each (smaller: the chord moves more easily to its own transpositions,
  Tymoczko's measure). Maximally even types are starred.
- `near`: the chords nearest to a given chord (default the dominant seventh {0, 4, 7, 10} on
  12 notes), grouped by L1 size, with the matching used.

Usage:
    python scripts/voice_leading.py rotations [--n 12] [--k 3 4]
    python scripts/voice_leading.py transpositions [--max-n 24]
    python scripts/voice_leading.py smooth [--n 12] [--k 3 4] [--top 8]
    python scripts/voice_leading.py near [--n 12] [--chord 0 4 7 10] [--max-size 2]
"""

from __future__ import annotations

import argparse
import itertools
import sys
from functools import lru_cache


def dist(n: int, x: int, y: int) -> int:
    """Steps from x to y the shorter way round a note clock of n notes."""
    d = (y - x) % n
    return min(d, n - d)


def cost(n: int, a: tuple[int, ...], b: tuple[int, ...], order: tuple[int, ...]) -> tuple[int, int]:
    """L1 and L-infinity size of the voice leading a[i] -> b[order[i]]."""
    steps = [dist(n, a[i], b[order[i]]) for i in range(len(a))]
    return sum(steps), max(steps, default=0)


@lru_cache(maxsize=None)
def perms(k: int) -> list[tuple[int, ...]]:
    return list(itertools.permutations(range(k)))


def rotations_of(k: int) -> list[tuple[int, ...]]:
    return [tuple((i + r) % k for i in range(k)) for r in range(k)]


def best(n: int, a: tuple[int, ...], b: tuple[int, ...], orders) -> tuple[int, int]:
    """Least L1 and least L-infinity size over the given matchings (each least on its own)."""
    l1 = linf = None
    for o in orders:
        s, m = cost(n, a, b, o)
        l1 = s if l1 is None else min(l1, s)
        linf = m if linf is None else min(linf, m)
    return l1, linf


def chords(n: int, k: int) -> list[tuple[int, ...]]:
    return list(itertools.combinations(range(n), k))


def l1_size(n: int, a: tuple[int, ...], b: tuple[int, ...]) -> int:
    """Least L1 size from a to b (sorted chords), over the k rotations."""
    return best(n, a, b, rotations_of(len(a)))[0]


def cmd_rotations(args) -> None:
    for k in args.k:
        rots = rotations_of(k)
        allp = perms(k)
        pairs = bad1 = badinf = 0
        for a in chords(args.n, k):
            if a[0] != 0:
                continue
            for b in chords(args.n, k):
                pairs += 1
                p1, pinf = best(args.n, a, b, allp)
                r1, rinf = best(args.n, a, b, rots)
                bad1 += p1 != r1
                badinf += pinf != rinf
        print(f"n={args.n} k={k}: {pairs} pairs (first chord through 0); "
              f"L1: {bad1} pairs where the rotations miss the least size; "
              f"L-infinity: {badinf}")


def j_set(n: int, k: int, m: int = 0) -> tuple[int, ...]:
    """Clough and Douthett's J-set: floor((n i + m) / k), i = 0..k-1 (maximally even)."""
    return tuple(sorted((n * i + m) // k for i in range(k)))


def cmd_transpositions(args) -> None:
    fails = checked = 0
    for n in range(2, args.max_n + 1):
        for k in range(1, n + 1):
            a = j_set(n, k)
            orders = perms(k) if k <= 7 else rotations_of(k)
            for x in range(n):
                b = tuple(sorted((y + x) % n for y in a))
                bound = dist(n, 0, (k * x) % n)
                got = best(n, a, b, orders)[0]
                checked += 1
                if got != bound:
                    fails += 1
                    print(f"n={n} k={k} x={x}: least {got}, bound {bound}")
    print(f"{checked} cases (k <= 7: all matchings; larger k: rotations only); {fails} where a "
          f"maximally even chord does not reach the bound |k x|")


def normal_type(n: int, c: tuple[int, ...]) -> tuple[int, ...]:
    """The chord type: the least transposition containing 0 (lexicographically)."""
    return min(tuple(sorted((y - x) % n for y in c)) for x in c)


def min_gap(n: int, c: tuple[int, ...]) -> int:
    """The smallest step between two neighbouring notes of the chord, round the note clock."""
    return min((c[(i + 1) % len(c)] - c[i]) % n or n for i in range(len(c)))


def is_maximally_even(n: int, c: tuple[int, ...]) -> bool:
    k = len(c)
    return normal_type(n, c) in {normal_type(n, j_set(n, k, m)) for m in range(n)}


def cmd_smooth(args) -> None:
    n = args.n
    for k in args.k:
        allc = chords(n, k)
        types = sorted({normal_type(n, c) for c in allc})
        rows = []
        for t in types:
            sizes = [l1_size(n, t, b) for b in allc if b != t]
            near1 = sum(s == 1 for s in sizes)
            near2 = sum(s <= 2 for s in sizes)
            trans = sum(l1_size(n, t, tuple(sorted((y + x) % n for y in t))) for x in range(1, n))
            rows.append((t, near1, near2, trans, is_maximally_even(n, t)))
        print(f"n={n} k={k}: {len(types)} chord types; ranked by the sum of least sizes to the "
              f"{n - 1} transpositions (smaller = moves to its transpositions more easily)")
        print("  type                         size1  size<=2  to-transpositions")
        for t, n1, n2, tr, me in sorted(rows, key=lambda r: (r[3], -r[2]))[: args.top]:
            star = "*" if me else " "
            print(f" {star}{str(t):28} {n1:6} {n2:8} {tr:10}")
        top2 = max(r[2] for r in rows)
        reach = [str(r[0]) + ("*" if r[4] else "") for r in rows if r[2] == top2]
        spread = {r[0] for r in rows if min_gap(n, r[0]) >= 3}
        same = spread == {r[0] for r in rows if r[2] == top2}
        print(f"  most chords at size <= 2: {top2}, reached by {len(reach)} of {len(rows)} types, "
              f"e.g. {reach[:4]}; exactly the types whose notes are all 3 or more steps apart: {same}")


def cmd_near(args) -> None:
    n = args.n
    a = tuple(sorted(args.chord))
    k = len(a)
    by_size: dict[int, list[str]] = {}
    for b in chords(n, k):
        if b == a:
            continue
        s = l1_size(n, a, b)
        if s <= args.max_size:
            by_size.setdefault(s, []).append(f"{b} type {normal_type(n, b)}")
    for s in sorted(by_size):
        print(f"L1 size {s}: {len(by_size[s])} chords")
        for line in by_size[s]:
            print("   ", line)


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("rotations")
    r.add_argument("--n", type=int, default=12)
    r.add_argument("--k", type=int, nargs="+", default=[3, 4])
    t = sub.add_parser("transpositions")
    t.add_argument("--max-n", type=int, default=24)
    s = sub.add_parser("smooth")
    s.add_argument("--n", type=int, default=12)
    s.add_argument("--k", type=int, nargs="+", default=[3, 4])
    s.add_argument("--top", type=int, default=8)
    q = sub.add_parser("near")
    q.add_argument("--n", type=int, default=12)
    q.add_argument("--chord", type=int, nargs="+", default=[0, 4, 7, 10])
    q.add_argument("--max-size", type=int, default=2)
    args = p.parse_args()
    {"rotations": cmd_rotations, "transpositions": cmd_transpositions,
     "smooth": cmd_smooth, "near": cmd_near}[args.cmd](args)


if __name__ == "__main__":
    main()
