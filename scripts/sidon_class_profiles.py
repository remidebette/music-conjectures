"""Class sizes of a Sidon set of (Z/8)^k, in the sense of Babai and Sos (a + b = c + d only when {a, b} = {c, d}
or a = b and c = d). An element x with 2 x != 0 is a difference a - c of at most one ordered pair of the set,
an element of order 2 of at most two. Sorting the set by classes modulo a subgroup H gives, for the numbers
m_y of elements in the classes y of G / H:

    sum_z m_z m_(z + y) <= |H|                                     for a class y != 0 without element of order 2,
    sum_z m_z (m_z - 1) <= |H| - 1 + (elements of order 2 in H)    for the class 0.

The sum of these inequalities is the counting bound N (N - 1) <= n + 2^k - 2; with the m_y integers they can
exclude a size that the counting bound allows.

  classes K N            H = 2G, G / H = (Z/2)^K: all the lists of class sizes for a set of N elements
                         (complete enumeration, K <= 3). None for K = 3, N = 23.
  find K N SEED          the same by annealing, for larger K (K = 5, N = 181: one is found).
  finer K N SEED         H = 4G, G / H = (Z/4)^K, at most 2^K ordered pairs for each class y != 0 and
                         2 (2^K - 1) inside the classes: one list by annealing, checked again from its
                         definition (K = 3, N = 22: one is found).
"""
import sys
import math
import random


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for v in range(n, -1, -1):
        for rest in compositions(n - v, parts - 1):
            yield (v,) + rest


def pairs_mod2(m, q):
    """Ordered pairs (a, b), a != b allowed to be in one class, by the class of a - b; class 0 without a = b."""
    out = [sum(m[x] * m[x ^ c] for x in range(q)) for c in range(q)]
    out[0] -= sum(m)
    return out


def fits_mod2(m, k):
    q = 1 << k
    p = pairs_mod2(m, q)
    return p[0] <= q * q + q - 2 and all(v <= q * q for v in p[1:])


def classes(k, n):
    q = 1 << k
    shapes = {}
    for m in compositions(n, q):
        if fits_mod2(m, k):
            key = tuple(sorted(m, reverse=True))
            shapes[key] = shapes.get(key, 0) + 1
    print(f"k = {k}, N = {n}: {sum(shapes.values())} lists of class sizes modulo 2, {len(shapes)} up to order")
    for key in sorted(shapes, reverse=True):
        print("  ", key, shapes[key])


def find(k, n, seed, steps=400000):
    q = 1 << k
    rng = random.Random(seed)
    m = [n // q] * q
    for i in rng.sample(range(q), n - q * (n // q)):
        m[i] += 1

    def excess(m):
        p = pairs_mod2(m, q)
        return max(0, p[0] - (q * q + q - 2)) + sum(max(0, v - q * q) for v in p[1:])

    cur = excess(m)
    for _ in range(steps):
        if cur == 0:
            break
        i, j = rng.sample(range(q), 2)
        if m[i] == 0:
            continue
        m[i] -= 1
        m[j] += 1
        new = excess(m)
        if new <= cur or rng.random() < math.exp((cur - new) / 0.5):
            cur = new
        else:
            m[i] += 1
            m[j] -= 1
    print(f"k = {k}, N = {n}: excess {cur}", sorted(m, reverse=True) if cur == 0 else "")
    assert cur > 0 or fits_mod2(m, k)


def sub4(a, b, k):
    return sum((((a >> (2 * i)) - (b >> (2 * i))) & 3) << (2 * i) for i in range(k))


def pairs_mod4(points, k):
    out = [0] * (1 << (2 * k))
    for i, a in enumerate(points):
        for j, b in enumerate(points):
            if i != j:
                out[sub4(a, b, k)] += 1
    return out


def finer(k, n, seed, steps=2000000):
    h = 1 << (2 * k)
    cap, cap0 = 1 << k, 2 * ((1 << k) - 1)
    rng = random.Random(seed)
    pts = [rng.randrange(h) for _ in range(n)]
    cnt = pairs_mod4(pts, k)

    def excess():
        return max(0, cnt[0] - cap0) + sum(max(0, v - cap) for v in cnt[1:])

    def shift(i, old, new):
        for j, b in enumerate(pts):
            if j != i:
                cnt[sub4(old, b, k)] -= 1
                cnt[sub4(b, old, k)] -= 1
                cnt[sub4(new, b, k)] += 1
                cnt[sub4(b, new, k)] += 1

    cur = excess()
    for it in range(steps):
        if cur == 0:
            break
        temp = 1.0 - it / steps + 0.05
        i, new = rng.randrange(n), rng.randrange(h)
        old = pts[i]
        if new == old:
            continue
        shift(i, old, new)
        pts[i] = new
        c = excess()
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            cur = c
        else:
            shift(i, new, old)
            pts[i] = old
    print(f"k = {k}, N = {n}: excess {cur}")
    if cur == 0:
        check = pairs_mod4(pts, k)
        assert check[0] <= cap0 and all(v <= cap for v in check[1:])
        print("  classes modulo 4 (digits in base 4):", " ".join(
            "".join(str((p >> (2 * i)) & 3) for i in range(k)) for p in sorted(pts)))


if __name__ == "__main__":
    mode = sys.argv[1]
    args = [int(a) for a in sys.argv[2:]]
    {"classes": classes, "find": find, "finer": finer}[mode](*args)
