"""Does a row of steps 2 and b (b odd, n even) get rid of one of its shifted rungs?

usage: python scripts/backbite_shift_elim.py b extra < row.txt     (one row of 0..n-1 on a line)
       python scripts/backbite_shift_elim.py examples

The even notes are one line and the odd notes the other. A step b from an even note up to an odd one is a plain rung,
from an odd note up to an even one a shifted rung; the ring without the shifted rungs is a closed ladder. Let m be the
number of shifted rungs of the row. The program tries all backbites, at both ends, that keep at most m + extra shifted
rungs, and stops at the first row with m - 1 of them, or at a closed row that can be opened to one. With extra = 0 no
shifted rung is ever added. "STUCK" means that every row that can be reached was seen, and none is better.
"""
import sys

EXAMPLES = [
    (7, "43 41 4 2 9 11 13 6 8 10 12 5 7 0 42 40 3 1 38 36 34 32 39 37 35 33 26 28 30 23 25 18 16 14 21 19 "
        "17 15 22 20 27 29 31 24"),
    (5, "32 34 29 27 25 23 18 20 22 17 12 14 16 21 19 24 26 31 33 28 30 35 37 39 41 36 38 40 45 43 0 46 44 42 47 1 "
        "3 8 6 11 9 4 2 7 5 10 15 13"),
]


def search(row, b, extra):
    n = len(row)
    assert sorted(row) == list(range(n)) and n % 2 == 0 and b % 2 == 1 and 2 * b != n

    def shifted(x, y):
        return (y - x) % n == b and x % 2 == 1 or (x - y) % n == b and y % 2 == 1

    def near(x, y):
        return min((x - y) % n, (y - x) % n) in (2, min(b % n, -b % n))

    def count(p):
        return sum(shifted(x, y) for x, y in zip(p, p[1:]))

    assert all(near(x, y) for x, y in zip(row, row[1:]))
    m = count(row)
    assert m > 0, "no shifted rung in this row"
    start = min(tuple(row), tuple(row)[::-1])
    seen, level, moves = {start}, [start], 0
    while level:
        moves += 1
        after = []
        for one_way in level:
            for p in (one_way, one_way[::-1]):
                have = count(p)
                for y in ((p[0] + 2) % n, (p[0] - 2) % n, (p[0] + b) % n, (p[0] - b) % n):
                    i, add = p.index(y), shifted(p[0], y)
                    if i == 1:
                        continue
                    if i == n - 1:
                        if 0 < have + add <= m:
                            return m, moves, len(seen)
                        continue
                    now = have + add - shifted(p[i - 1], y)
                    if now < m:
                        return m, moves, len(seen)
                    if now > m + extra:
                        continue
                    q = p[:i][::-1] + p[i:]
                    q = min(q, q[::-1])
                    if q not in seen:
                        seen.add(q)
                        after.append(q)
        level = after
    return m, None, len(seen)


def report(row, b, extra):
    m, moves, states = search(row, b, extra)
    print(f"{len(row)} notes, steps 2 and {b}, {m} shifted rungs, {extra} more allowed:",
          "STUCK" if moves is None else f"better in {moves} moves", f"({states} rows seen)")


if __name__ == "__main__":
    if sys.argv[1:] == ["examples"]:
        for step, text in EXAMPLES:
            for more in (0, 1):
                report([int(x) for x in text.split()], step, more)
    elif len(sys.argv) == 3:
        for text in sys.stdin:
            if text.strip():
                report([int(x) for x in text.split()], int(sys.argv[1]), int(sys.argv[2]))
    else:
        sys.exit(__doc__)
