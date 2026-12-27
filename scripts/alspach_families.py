"""Families of note graphs with three tours, from the patterns in scripts/alspach_patterns.json.

Each entry gives a number of notes, three steps, a period (their least common multiple) and the
colour changes of a window pattern (scripts/alspach_window.py explains the idea). The entries were
found by random search, so that every choice of three steps on at most 60 notes that
scripts/alspach_six.py lists as covered by none of the refereed theorems compared is, up to
multiplication by a unit, in one family. This script checks both facts again. The Lean proof, for
every choice on every note clock, is MusicConjectures/Paths/EvenNoteClock.lean.

    python scripts/alspach_families.py               check
    python scripts/alspach_families.py --count 200   count what the families leave uncovered
"""

import json
import math
import sys
from itertools import combinations
from pathlib import Path

from alspach_six import Group, covered, step_sets
from alspach_window import cycles

ROOT = Path(__file__).resolve().parent.parent
def wrap(items, indent):
    lines, line = [], " " * indent
    for k, item in enumerate(items):
        item += "" if k == len(items) - 1 else ","
        if len(line) + len(item) + 4 > 98:
            lines.append(line.rstrip())
            line = " " * indent
        line += item + " "
    return "\n".join([*lines, line.rstrip()])


def orbit(n, t):
    return {tuple(sorted(min(s * u % n, -s * u % n) for s in t))
            for u in range(1, n) if math.gcd(u, n) == 1}


def uncovered(n):
    """The choices of `step_sets` that `covered` leaves out, faster: indices are gcds with n."""
    if n % 2:
        return []
    half = [s for s in range(2, (n + 1) // 2) if math.gcd(s, n) > 1]
    index = {s: math.gcd(s, n) for s in half}
    out, seen = [], set()
    for t in combinations(half, 3):
        i = [index[s] for s in t]
        rest = [math.gcd(i[1], i[2]), math.gcd(i[0], i[2]), math.gcd(i[0], i[1])]
        if t in seen or math.gcd(i[0], rest[0]) != 1 \
                or all(2 * s % r for s, r in zip(t, rest)) \
                or all(s % r and d % 2 for s, r, d in zip(t, rest, i)) \
                or any(d == 2 and r == 1 for r, d in zip(rest, i)):
            continue
        if any(2 * x % d and 2 * y % d and (d >= 4 or d == 3 and index[x] % 2 == 0 == index[y] % 2)
               for x, y, d in ((t[1], t[2], i[0]), (t[0], t[2], i[1]), (t[0], t[1], i[2]))):
            continue
        o = orbit(n, t)
        seen |= o
        out.append(o)
    return out


def main():
    entries = json.loads((ROOT / "scripts/alspach_patterns.json").read_text())
    for e in entries:
        n, s, period = e["notes"], tuple(e["steps"]), e["period"]
        changes = {(i, x): d for i, x, d in e["changes"]}
        assert period == math.lcm(*s) and max(x for _, x in changes) + max(s) < n
        assert all(cycles(n + j * period, s, changes) == [1, 1, 1] for j in range(4)), (n, s)
    total = 0
    for n in range(8, 61, 2):
        for t in step_sets(Group(n)):
            if not covered(Group(n), t):
                total += 1
                assert any(tuple(e["steps"]) in orbit(n, t)
                           and n >= e["notes"] and (n - e["notes"]) % e["period"] == 0
                           for e in entries), (n, t)
    print(f"{len(entries)} families; they contain the {total} uncovered cases up to 60 notes")
    if "--count" in sys.argv:
        total = left = 0
        for n in range(8, int(sys.argv[-1]) + 1, 2):
            for o in uncovered(n):
                total += 1
                left += not any(tuple(e["steps"]) in o and n >= e["notes"]
                                and (n - e["notes"]) % e["period"] == 0 for e in entries)
        print(f"up to {sys.argv[-1]} notes: {total} uncovered choices, {left} not in a family")


if __name__ == "__main__":
    main()
