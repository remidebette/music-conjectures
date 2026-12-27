"""Do the window patterns of scripts/alspach_patterns.json stretch in their largest step?

Take a pattern for steps a < b < c on n notes and insert k * lcm(a, b) unchanged places at g, g + c,
g + 2 c, ..., m times. The step c grows by k * lcm(a, b), the note clock by m times that, and a changed
edge keeps its place in its stretch. When no edge of step a or b that crosses a cut is changed, the
strands of a and b pass the new places by their own step. This script looks for cuts (g, m) such that
every k up to 40 gives three closed tours. A computation, not a proof.

    python scripts/alspach_stretch.py
"""

import json
import math
from pathlib import Path

from alspach_window import cycles


def stretch(n, steps, changes, g, m, k):
    a, b, c = steps
    more = math.lcm(a, b) * k
    new = {(i, x + more * min(m, max(0, (x - g) // c + 1))): d for (i, x), d in changes.items()}
    return n + m * more, (a, b, c + more), new


def cuts(n, steps, changes, last=40):
    a, b, c = steps
    out = []
    for g in range(c):
        for m in range(1, (n - g) // c + 2):
            crossing = [(i, x) for j in range(m) for i, s in ((0, a), (1, b))
                        for x in range(g + j * c - s, g + j * c)]
            if not any(e in changes for e in crossing) and all(
                    cycles(*stretch(n, steps, changes, g, m, k)) == [1, 1, 1]
                    for k in range(1, last + 1)):
                out.append((g, m))
    return out


def main():
    path = Path(__file__).resolve().parent / "alspach_patterns.json"
    entries = json.loads(path.read_text())
    found = 0
    for e in entries:
        n, s = e["notes"], tuple(e["steps"])
        r = cuts(n, s, {(i, x): d for i, x, d in e["changes"]})
        if r:
            found += 1
            more = math.lcm(*s[:2])
            sizes = " or ".join(f"{n} + {m * more} k" for m in sorted({m for _, m in r}))
            print(f"steps {s[0]}, {s[1]}, {s[2]} + {more} k on {sizes} notes")
    print(f"{found} of {len(entries)} patterns stretch")


if __name__ == "__main__":
    main()
