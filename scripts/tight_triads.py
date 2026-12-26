"""The most P, L, R links among N of the 24 triads on 12 notes, by going through all 2^24 families.

The open plane's numbers are a theorem (MusicConjectures/Chords/TriadClusters.lean); the 12-note
ones printed here are computed, not proved in Lean. They are the table FOLD of
notes/learning/tight-triads.html.

Usage: python3 scripts/tight_triads.py   (needs numpy; about 200 MB)
Prints, for each N: the best on 12 notes, how many families reach it, and the best in the open plane.
"""

import numpy as np

# Major triads are 0..11, minor triads 12..23; major r is one move from minor r (P), r + 4 (L), r + 9 (R).
NEIGHBOURS = [0] * 24
for root in range(12):
    for step in (0, 4, 9):
        minor = 12 + (root + step) % 12
        NEIGHBOURS[root] |= 1 << minor
        NEIGHBOURS[minor] |= 1 << root


def open_plane(n: int) -> int:
    """2 n - ceil((n + sqrt(6 n)) / 2), in whole numbers."""
    k = 0
    while 2 * k < n or (2 * k - n) ** 2 < 6 * n:
        k += 1
    return 2 * n - k


def main() -> None:
    # Families are bit sets. Adding triad t to every family of triads below t adds its links to them.
    size = np.zeros(1, dtype=np.uint8)
    links = np.zeros(1, dtype=np.uint8)
    for t in range(24):
        family = np.arange(1 << t, dtype=np.uint32)
        gained = np.zeros(1 << t, dtype=np.uint8)
        for s in range(t):
            if NEIGHBOURS[t] >> s & 1:
                gained += (family >> s & 1).astype(np.uint8)
        links = np.concatenate([links, links + gained])
        size = np.concatenate([size, size + 1])
    print(" N  12 notes  families  open plane")
    for n in range(1, 25):
        found = links[size == n]
        best = int(found.max())
        print(f"{n:2}  {best:8}  {int((found == best).sum()):8}  {open_plane(n):10}")


if __name__ == "__main__":
    main()
