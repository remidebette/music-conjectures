"""Does a row of steps 2 and b (b odd, n even) get rid of one of its shifted rungs?

usage: python scripts/backbite_shift_elim.py b extra [plain] < row.txt     (one row of 0..n-1 on a line)
       python scripts/backbite_shift_elim.py examples
       python scripts/backbite_shift_elim.py long         (a row of 240 notes, under a minute)

The even notes are one line and the odd notes the other. A step b from an even note up to an odd one is a plain
rung, from an odd note up to an even one a shifted rung; the ring without the shifted rungs is a closed ladder. Let
m be the number of shifted rungs of the row. The program tries all backbites, at both ends, that keep at most m +
extra shifted rungs, and stops at the first row with m - 1 of them, or at a closed row that can be opened to one.
With extra = 0 no shifted rung is ever added. With "plain", a row with m shifted rungs and fewer plain ones is
better too. "STUCK" means that every row that can be reached was seen, and none is better.
"""
import sys

EXAMPLES = [
    (7, "43 41 4 2 9 11 13 6 8 10 12 5 7 0 42 40 3 1 38 36 34 32 39 37 35 33 26 28 30 23 25 18 16 14 21 19 "
        "17 15 22 20 27 29 31 24"),
    (5, "32 34 29 27 25 23 18 20 22 17 12 14 16 21 19 24 26 31 33 28 30 35 37 39 41 36 38 40 45 43 0 46 44 42 47 1 "
        "3 8 6 11 9 4 2 7 5 10 15 13"),
]
SLOW = (13, "81 79 77 75 73 60 62 64 66 68 70 72 74 87 85 83 96 94 92 90 88 86 84 82 80 78 76 89 91 93 95 97 99 "
            "101 103 105 107 109 111 98 100 113 115 102 104 117 119 106 108 110 112 114 7 5 3 1 14 12 25 27 29 16 "
            "18 31 33 20 22 35 37 24 26 39 52 50 48 46 44 42 55 57 59 61 63 65 67 54 56 69 71 58 45 47 49 51 53 "
            "40 38 36 34 32 30 43 41 28 15 13 11 9 116 118 0 2 4 6 8 10 23 21 19 17")
LONG = (53, "161 108 106 104 102 155 157 159 212 210 208 206 19 21 23 25 27 214 216 218 220 33 31 29 82 80 133 "
            "135 137 84 86 139 192 190 188 186 184 237 239 1 3 5 7 194 196 9 11 198 145 143 141 88 90 92 94 147 "
            "200 13 15 17 204 202 149 151 153 100 98 96 43 45 47 49 236 234 232 230 177 179 181 183 130 128 126 "
            "73 20 18 16 69 71 124 122 175 173 226 228 41 39 37 35 222 224 171 169 116 114 167 165 163 110 112 59 "
            "6 4 57 55 53 51 238 0 2 189 191 193 195 142 140 138 136 134 187 185 132 79 81 83 30 28 26 24 77 75 "
            "22 209 211 158 160 213 215 217 164 162 109 111 113 60 58 56 54 107 105 52 50 103 101 48 235 182 180 "
            "127 129 131 78 76 74 72 125 178 176 123 70 68 66 64 62 115 117 119 121 174 172 170 168 166 219 221 "
            "223 225 227 229 231 233 46 44 42 40 38 36 34 32 85 87 89 91 93 95 97 99 152 150 148 146 144 197 199 "
            "12 10 8 61 63 65 118 120 67 14 201 203 205 207 154 156")


def search(row, b, extra, plain=False):
    n = len(row)
    assert sorted(row) == list(range(n)) and n % 2 == 0 and b % 2 == 1 and 2 * b != n

    def shifted(x, y):
        return (y - x) % n == b and x % 2 == 1 or (x - y) % n == b and y % 2 == 1

    def near(x, y):
        return min((x - y) % n, (y - x) % n) in (2, min(b % n, -b % n))

    def count(p):
        return sum(shifted(x, y) for x, y in zip(p, p[1:]))

    assert all(near(x, y) for x, y in zip(row, row[1:]))
    def rungs(p):
        return sum((x - y) % 2 for x, y in zip(p, p[1:]))

    m, all_rungs = count(row), rungs(row)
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
                    if plain and now == m and rungs(q) < all_rungs:
                        return m, moves, len(seen)
                    if q not in seen:
                        seen.add(q)
                        after.append(q)
        level = after
    return m, None, len(seen)


def report(row, b, extra, plain=False):
    m, moves, states = search(row, b, extra, plain)
    print(f"{len(row)} notes, steps 2 and {b}, {m} shifted rungs, {extra} more allowed"
          + (", plain rungs count:" if plain else ":"),
          "STUCK" if moves is None else f"better in {moves} moves", f"({states} rows seen)")


if __name__ == "__main__":
    if sys.argv[1:] == ["examples"]:
        for step, text in EXAMPLES:
            for more in (0, 1):
                report([int(x) for x in text.split()], step, more)
        report([int(x) for x in SLOW[1].split()], SLOW[0], 1, plain=True)
    elif sys.argv[1:] == ["long"]:
        for more in (0, 1, 2):
            report([int(x) for x in LONG[1].split()], LONG[0], more, plain=True)
    elif len(sys.argv) == 3 or sys.argv[3:] == ["plain"]:
        for text in sys.stdin:
            if text.strip():
                report([int(x) for x in text.split()], int(sys.argv[1]), int(sys.argv[2]), len(sys.argv) == 4)
    else:
        sys.exit(__doc__)
