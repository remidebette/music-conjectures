"""Two steps on 5 to 33 notes: for which pairs is it proved that backbites link all rows?

Pairs are counted up to multiplying the notes by a unit of the note clock, and only those with four
neighbours and all notes connected. A count of what is proved elsewhere, not a proof.

    python scripts/backbite_cover.py
"""
import glob
import re
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path

# proved for every number of notes; (1, 2) is Kazazi's Corollary 1.2
FAMILIES = {(1, 2): "1,2", (1, 3): "1,3", (1, 4): "1,4", (2, 3): "2,3", (3, 4): "3,4"}
# proved one by one: Paths/BackbiteFew.lean, and the theorems of Paths/BackbiteRings, read there
FEW = [(12, 1, 5), (14, 1, 6), (15, 1, 5), (16, 1, 7), (18, 1, 6), (18, 1, 8)]
RINGS = [tuple(map(int, m)) for f in sorted(glob.glob(str(Path(__file__).parent.parent / "MusicConjectures/Paths/BackbiteRings/*.lean")))
         for m in re.findall(r"^theorem linked(\d+)S(\d+)S(\d+)", Path(f).read_text(encoding="utf-8"), re.M)]


def kind(n, a, b):
    """The smallest pair among the multiples of (a, b) by units."""
    size = lambda x: min(x % n, -x % n)
    return min(tuple(sorted((size(u * a), size(u * b)))) for u in range(1, n) if gcd(u, n) == 1)


def main():
    total, proved, left = 0, Counter(), defaultdict(list)
    single = {(n, kind(n, a, b)) for n, a, b in FEW}
    rings = {(n, kind(n, a, b)) for n, a, b in RINGS}
    for n in range(5, 34):
        half = range(1, (n + 1) // 2)
        kinds = {kind(n, a, b) for a in half for b in half if a < b and gcd(gcd(a, b), n) == 1}
        known = {}
        for (a, b), name in FAMILIES.items():
            if n > 2 * b:
                known.setdefault(kind(n, a, b), name)
        for k in sorted(kinds):
            total += 1
            if k in known:
                proved[known[k]] += 1
            elif (n, k) in single:
                proved["one by one"] += 1
            elif (n, k) in rings:
                proved["books"] += 1
            else:
                left[n].append(k)
    print(total, "pairs; proved", sum(proved.values()), dict(proved), "; left", total - sum(proved.values()))
    for n, ks in left.items():
        print(n, *ks)


if __name__ == "__main__":
    main()
