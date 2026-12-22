"""Mean return times of random chord progressions, in exact fractions (pure Python).

Checks the values in MusicConjectures/Harmony/ReturnTimes.lean by solving the first-step
equations directly, without the stationary distribution: for a target v, the mean hitting times
h(x) satisfy h(v) = 0 and h(x) = 1 + sum_y P(x, y) h(y) for x != v, and the mean return time is
1 + sum_y P(v, y) h(y).

Then a rule that pulls towards home: with probability q go straight to the home chord, otherwise
make a move of the random walk. The script prints the mean return time to home and the mean time
to reach home from the farthest chord, for a few q.

Run: python scripts/return_times.py
"""

from fractions import Fraction as F


def solve(a, b):
    """Solve a x = b by Gauss-Jordan elimination over fractions."""
    n = len(a)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        piv = m[c][c]
        m[c] = [x / piv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [m[i][n] for i in range(n)]


def hitting(P, v):
    """Mean hitting times of v from every state, and the mean return time to v."""
    n = len(P)
    others = [x for x in range(n) if x != v]
    idx = {x: i for i, x in enumerate(others)}
    a = [[(1 if i == j else 0) - P[x][y] for j, y in enumerate(others)] for i, x in enumerate(others)]
    h = solve(a, [F(1)] * len(others))
    hit = [F(0) if x == v else h[idx[x]] for x in range(n)]
    ret = 1 + sum(P[v][y] * hit[y] for y in range(n))
    return hit, ret


def graph_walk(adj):
    return [[F(1, sum(row)) if e else F(0) for e in row] for row in adj]


def triad(n, offsets):
    m = [[0] * (2 * n) for _ in range(2 * n)]
    for r in range(n):
        for c in offsets:
            i, j = r, n + (r + c) % n
            m[i][j] = m[j][i] = 1
    return m


def strong(n, g):
    steps = sorted({(k * g) % n for k in (1, -1, 2, -2, 5, -5)})
    return [[F(1, len(steps)) if (b - a) % n in steps else F(0) for b in range(n)] for a in range(n)]


def pull(P, home, q):
    return [[q * (y == home) + (1 - q) * P[x][y] for y in range(len(P))] for x in range(len(P))]


def main():
    plr = graph_walk(triad(12, (0, 4, 9)))
    print("P, L, R on 12 notes, return time:", hitting(plr, 0)[1])
    for n in (7, 12, 19, 24):
        print(f"triad graph (0, 4, 9) on {n} notes, return time:", hitting(graph_walk(triad(n, (0, 4, 9))), 0)[1],
              f"(2n = {2 * n})")
    s12 = strong(12, 7)
    print("strong moves on 12 notes (g = 7), return time:", hitting(s12, 0)[1])
    for name, P in (("P, L, R", plr), ("strong moves", s12)):
        hit, _ = hitting(P, 0)
        print(f"{name}: mean time to reach home from the farthest chord:", max(hit))
        for q in (F(1, 10), F(1, 4), F(1, 2)):
            hit, ret = hitting(pull(P, 0, q), 0)
            print(f"  pulled home with q = {q}: return time {ret} = {float(ret):.4f},",
                  f"farthest {max(hit)} = {float(max(hit)):.4f}")


if __name__ == "__main__":
    main()
