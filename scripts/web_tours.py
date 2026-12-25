# /// script
# requires-python = ">=3.11"
# ///
"""Tours of the web of a chord that repeat a pattern and use every interval of the chord.

The web of a chord S on a note clock of n notes joins the chord moved up by r, (r, false), to its
notes r + s, (r + s, true), s in S (the cyclic Haar graph of S). A tour visits every transposition
and every note once and comes back. Every connected web on fewer than 210 notes has one
(`MusicConjectures/Paths/ChordWebTours.lean`); this script finds one that is easy to learn: a
pattern of k chords, each step going up to a note by one interval of the chord and down to the next
root by another, repeated n / k times. The first two are printed; the two tours written in that file
(the first on 12 notes, the second on 24) come from here, and the kernel checks them.

It also checks the step of the proof on small cases: a chord with a connected web has three notes
whose differences have no common factor with n (it fails on 210 notes, for 0 6 20 195).

Usage:
    python scripts/web_tours.py                    # the two tours, and the check
    python scripts/web_tours.py 12 0 4 7 10        # tours of one chord
    python scripts/web_tours.py 12 0 4 7 10 -k 3   # with a pattern of 3 chords

Plain search in Python; nothing here is proved.
"""

from __future__ import annotations

import argparse
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def tour(n: int, moves: tuple[int, ...]) -> list[tuple[int, bool]] | None:
    """The tour repeating `moves` (up, down, up, down, ...), or None if it is not one."""
    k = len(moves) // 2
    root, roots, notes, out = 0, set(), set(), []
    for i in range(n):
        note = (root + moves[2 * (i % k)]) % n
        if root in roots or note in notes:
            return None
        roots.add(root)
        notes.add(note)
        out += [(root, False), (note, True)]
        root = (note - moves[2 * (i % k) + 1]) % n
    return out if root == 0 else None


def tours(n: int, chord: tuple[int, ...], k: int):
    """The patterns of k chords that use every note of the chord, never one twice running."""
    for moves in product(chord, repeat=2 * k):
        if set(moves) == set(chord) and all(a != b for a, b in zip(moves, moves[1:] + moves[:1])):
            found = tour(n, moves)
            if found:
                yield moves, found


def three_notes(n: int, chord: tuple[int, ...]) -> bool:
    """Three notes of the chord (repeats allowed) whose differences generate the note clock."""
    return any(gcd(b - a, c - a, n) == 1 for a, b, c in combinations_with_replacement(chord, 3))


def show(n: int, chord: tuple[int, ...], k: int) -> None:
    if n % k:
        print(f"{n} notes: a pattern of {k} chords does not fit")
        return
    found = list(tours(n, chord, k))
    print(f"{n} notes, chord {chord}, pattern of {k} chords: {len(found)} tours")
    for moves, path in found[:2]:
        print("  up, down, ...:", *moves)
        print("  roots:", *(x for x, is_note in path if not is_note))
        print("  " + ", ".join(f"({x}, {str(is_note).lower()})" for x, is_note in path))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("n", nargs="?", type=int)
    parser.add_argument("chord", nargs="*", type=int)
    parser.add_argument("-k", type=int, default=4, help="chords in the pattern (default 4)")
    args = parser.parse_args()
    if args.n:
        show(args.n, tuple(args.chord), args.k)
        return
    show(12, (0, 4, 7, 10), 4)
    show(24, (0, 7, 14, 20), 4)
    for n, sizes in ((12, range(1, 12)), (30, (2, 3, 4)), (42, (2, 3)), (60, (2, 3)), (66, (2, 3))):
        bad = sum(gcd(n, *rest) == 1 and not three_notes(n, (0, *rest))
                  for size in sizes for rest in combinations(range(1, n), size))
        print(f"{n} notes, chords of {sizes[0] + 1} to {sizes[-1] + 1} notes: {bad} with a connected "
              "web and no three notes that generate")
    print("210 notes, 0 6 20 195: three notes that generate:", three_notes(210, (0, 6, 20, 195)))


if __name__ == "__main__":
    main()
