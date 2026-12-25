"""Loops of chord changes that never step straight back, by powers of the Hashimoto matrix
(pure Python, no dependency).

Checks MusicConjectures/Harmony/NoStepBack.lean on P, L, R on 12 notes (the triad graph of
offsets 0, 4, 9): every change has two continuations that do not step back, so 2^m walks of m
more changes start from each change; the closed walks of m changes that never step back
(across the closing step too) number trace(B^m), at most 72 * 2^m; and their growth rate is 2,
against 3 with steps back allowed (trace(A^m) for the adjacency matrix A, 24 * (3, 15, 95, 697)
for m = 2, 4, 6, 8, as in scripts/loop_counts.py).

Run: python scripts/no_step_back.py
"""


def mul(a, b):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n) if a[i][k]) for j in range(n)]
            for i in range(n)]


def plr(x):
    r, minor = x
    if not minor:
        return [((r + c) % 12, True) for c in (0, 4, 9)]
    return [((r - c) % 12, False) for c in (0, 4, 9)]


def main():
    triads = [(r, m) for r in range(12) for m in (False, True)]
    darts = [(x, y) for x in triads for y in plr(x)]
    idx = {d: i for i, d in enumerate(darts)}
    n = len(darts)
    b = [[0] * n for _ in range(n)]
    for (x, y) in darts:
        for z in plr(y):
            if z != x:
                b[idx[(x, y)]][idx[(y, z)]] = 1
    assert all(sum(row) == 2 for row in b)
    vi = {t: i for i, t in enumerate(triads)}
    a = [[1 if y in plr(x) else 0 for y in triads] for x in triads]
    pb, pa, prev = b, a, None
    print(f"{n} changes; each has 2 continuations that do not step back")
    print(" m   closed, no step back   bound 72*2^m   all closed walks   ratio to m-2")
    for m in range(1, 21):
        if m > 1:
            pb, pa = mul(pb, b), mul(pa, a)
        nb = sum(pb[i][i] for i in range(n))
        al = sum(pa[i][i] for i in range(len(triads)))
        assert nb <= 72 * 2 ** m
        ratio = f"{nb / prev:.4f}" if prev and m % 2 == 0 else ""
        print(f"{m:2d} {nb:22d} {72 * 2 ** m:14d} {al:18d}   {ratio}")
        if m % 2 == 0 and nb:
            prev = nb
    print("ratios over two steps tend to 4 = 2^2: growth rate 2 (all walks: 9 = 3^2)")


if __name__ == "__main__":
    main()
