"""Check the 498-note single-end trap on steps 2 and 31 with two extra shifted rungs allowed.

usage: python scripts/backbite_shift_elim_extra2.py            (runs extra = 0, 1, 2, 3, plain=True & False)
       python scripts/backbite_shift_elim_extra2.py quick      (runs extra = 0, 1, 3 only; under 1 second)

On the note clock of 498 notes with steps 2 and 31 (N = 249, odd), this row has m = 94 shifted rungs
and 99 plain rungs (193 rungs in total). With the right end (248) kept fixed and at most m + 2 = 96
shifted rungs allowed, every reachable row is explored: 728 704 rows in total (25 600 at m = 94,
93 312 at m = 95, 609 792 at m = 96; 69 distinct left ends; max depth 84; 3 200 closed rows seen,
2 688 with 95 shifted rungs and 512 with 97, none with 94 or fewer), with no better row found,
whether or not plain-rung tie-breaking is enabled.

With m + 3 = 97 shifted rungs allowed, the left end wins in 7 moves (274 rows, 190 rungs) with
plain-rung tie-breaking, or 8 moves (480 rows, 93 shifted rungs) without.

Note: this is a single-end trap (moving the right end 248 lowers m to 93 in one move via 250).
"""
from collections import deque
import math
import sys

N_NOTES = 498
STEP_B = 31
ROW = [
    233, 202, 200, 198, 196, 227, 229, 231, 262, 260, 258, 256, 287, 289, 291, 293, 295, 264, 266, 268,
    270, 301, 299, 297, 328, 326, 324, 322, 320, 318, 316, 314, 312, 310, 308, 306, 304, 335, 337, 339,
    341, 343, 345, 347, 349, 351, 353, 355, 357, 359, 361, 330, 332, 334, 336, 338, 340, 342, 373, 371,
    369, 367, 365, 363, 394, 396, 398, 400, 402, 404, 435, 466, 497, 495, 493, 491, 489, 487, 485, 483,
    481, 479, 12, 10, 477, 475, 473, 471, 469, 467, 465, 463, 494, 492, 25, 56, 54, 85, 116, 147,
    178, 209, 240, 242, 244, 275, 273, 271, 269, 267, 265, 263, 261, 259, 257, 226, 224, 193, 162, 131,
    100, 69, 38, 7, 474, 472, 470, 439, 408, 377, 379, 348, 317, 319, 321, 323, 325, 327, 329, 360,
    391, 393, 395, 426, 457, 488, 486, 19, 50, 81, 112, 143, 174, 205, 203, 201, 199, 168, 166, 135,
    104, 73, 42, 11, 478, 447, 416, 414, 383, 385, 387, 418, 449, 451, 482, 480, 13, 15, 46, 44,
    75, 77, 108, 106, 137, 139, 170, 172, 141, 110, 79, 48, 17, 484, 453, 455, 424, 422, 420, 389,
    358, 356, 354, 352, 350, 381, 412, 410, 441, 443, 445, 476, 9, 40, 71, 102, 133, 164, 195, 197,
    228, 230, 232, 234, 236, 238, 207, 176, 145, 114, 83, 52, 21, 23, 490, 459, 461, 430, 428, 397,
    399, 401, 432, 434, 403, 405, 436, 438, 407, 409, 440, 442, 411, 413, 444, 446, 415, 417, 448, 450,
    419, 421, 452, 454, 456, 458, 460, 462, 464, 433, 431, 429, 427, 425, 423, 392, 390, 388, 386, 384,
    382, 380, 378, 376, 374, 372, 370, 368, 366, 364, 362, 331, 333, 302, 300, 298, 296, 294, 292, 290,
    288, 286, 255, 253, 284, 315, 346, 344, 375, 406, 437, 468, 1, 3, 5, 36, 34, 65, 67, 98,
    129, 160, 158, 156, 154, 152, 150, 148, 146, 177, 179, 181, 212, 214, 183, 185, 216, 247, 245, 276,
    278, 280, 249, 218, 187, 189, 191, 222, 220, 251, 282, 313, 311, 309, 307, 305, 303, 272, 274, 243,
    241, 210, 208, 239, 237, 235, 204, 206, 175, 144, 142, 173, 171, 169, 167, 136, 138, 140, 109, 107,
    105, 103, 101, 99, 97, 95, 93, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 111, 113, 115,
    117, 86, 84, 82, 51, 53, 55, 57, 59, 61, 92, 90, 88, 119, 121, 123, 125, 127, 96, 94,
    63, 32, 30, 28, 26, 24, 22, 20, 18, 49, 47, 16, 14, 45, 43, 41, 39, 8, 6, 37,
    35, 4, 2, 33, 31, 0, 496, 29, 27, 58, 60, 91, 89, 87, 118, 120, 122, 153, 151, 149,
    180, 211, 213, 182, 184, 186, 188, 157, 155, 124, 126, 128, 130, 132, 134, 165, 163, 161, 159, 190,
    192, 194, 225, 223, 221, 252, 254, 285, 283, 281, 250, 219, 217, 215, 246, 277, 279, 248,
]


def search_one_end(row, b, extra, plain=True):
    n = len(row)
    assert math.gcd(2, b, n) == 1 and n % 2 == 0 and b % 2 == 1 and 2 * b != n
    assert sorted(row) == list(range(n))

    def shifted(x, y):
        return (y - x) % n == b and x % 2 == 1 or (x - y) % n == b and y % 2 == 1

    def near(x, y):
        return min((x - y) % n, (y - x) % n) in (2, min(b % n, -b % n))

    def rungs(p):
        return sum((x - y) % 2 for x, y in zip(p, p[1:]))

    assert all(near(x, y) for x, y in zip(row, row[1:]))
    m0 = sum(shifted(x, y) for x, y in zip(row, row[1:]))
    ar0 = rungs(row)
    start = tuple(row)
    seen = {start}
    q = deque([(start, m0, ar0, 0)])
    by_de = {}
    closed_by_de = {}
    ends = {start[0]}
    max_depth = 0
    while q:
        p, have, ar, depth = q.popleft()
        if depth > max_depth:
            max_depth = depth
        de = have - m0
        by_de[de] = by_de.get(de, 0) + 1
        x = p[0]
        for y in ((x + 2) % n, (x - 2) % n, (x + b) % n, (x - b) % n):
            i = p.index(y)
            if i == 1:
                continue
            add = 1 if shifted(x, y) else 0
            if i == n - 1:
                cde = have + add - m0
                closed_by_de[cde] = closed_by_de.get(cde, 0) + 1
                if 0 < have + add <= m0:
                    return m0, ar0, depth + 1, len(seen), by_de, closed_by_de, len(ends), max_depth
                continue
            rem = p[i - 1]
            now = have + add - (1 if shifted(rem, y) else 0)
            if now < m0:
                return m0, ar0, depth + 1, len(seen), by_de, closed_by_de, len(ends), max_depth
            if now > m0 + extra:
                continue
            nar = ar + (1 if (x - y) % 2 else 0) - (1 if (rem - y) % 2 else 0)
            if plain and now == m0 and nar < ar0:
                return m0, ar0, depth + 1, len(seen), by_de, closed_by_de, len(ends), max_depth
            np = p[:i][::-1] + p[i:]
            if np not in seen:
                seen.add(np)
                ends.add(np[0])
                q.append((np, now, nar, depth + 1))
    return m0, ar0, None, len(seen), by_de, closed_by_de, len(ends), max_depth


def main():
    extras = (0, 1, 3) if sys.argv[1:] == ["quick"] else (0, 1, 2, 3)
    for extra in extras:
        for plain in (True, False):
            m0, ar0, win, states, by_de, cde, n_ends, max_d = search_one_end(ROW, STEP_B, extra, plain=plain)
            status = "STUCK" if win is None else f"better in {win} moves"
            print(
                f"{N_NOTES} notes, steps 2 and {STEP_B}, m={m0}, plain_rungs={ar0 - m0}, extra={extra}, "
                f"plain={plain}: {status} (states={states}, ends={n_ends}, max_depth={max_d}, "
                f"by_dE={dict(sorted(by_de.items()))}, closed_by_dE={dict(sorted(cde.items()))})"
            )


if __name__ == "__main__":
    main()
