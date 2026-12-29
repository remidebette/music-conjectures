"""Fair traversals from two levels of the line whose steps are in a good ratio
(notes/problems/gillibert-fair-traversal.md, "Two levels whose steps are in a good ratio").

  python scripts/fair_pq_two_levels.py

1. For k = 1, 2, 3, 5, 7 an explicit order of Z/p whose steps are +-1 and +-k in turn, tested for every
   prime 5 < p < 3000, p not k; and for every odd k < 40 when 2k divides p - 1 or p + 1.
2. For q = 3, 5, 7, 11, 13 and p < 200, the path between the levels 0 and J built from this order, for
   one class of the line and for two, followed on the graph, with the count of each class.
3. The primes for which 2, 3, 5 or 7 is a power of r up to sign, so that every generating set is fair."""
import random
import re

# p = P m + s: the order is A, then B, B + e P, ..., B + e P (m - 1), then C, modulo p.
# k: (P, s, e, A, B, C)
TABLE = {5: [
    (10, 1, 1, [], [1, 2, 7, 8, 3, 4, 9, 10, 5, 6],
     [0]),
    (10, 3, -1, [1], [2, -3, -4, -9, -10, -5, -6, -1, -2, -7],
     [5, 0]),
    (10, 7, 1, [], [3, 4, 9, 10, 15, 16, 11, 12, 7, 8],
     [-4, -3, 2, 1, 6, 5, 0]),
    (10, 9, -1, [3], [4, -1, -2, -7, -8, -3, -4, -9, -10, -5],
     [13, 8, 7, 2, 1, 6, 5, 0]),
], 7: [
    (14, 1, 1, [], [1, 2, 9, 10, 3, 4, 11, 12, 5, 6, 13, 14, 7, 8],
     [0]),
    (14, 17, 1, [], [3, 4, 11, 12, 19, 20, 27, 28, 21, 22, 15, 16, 9, 10],
     [-14, -13, -6, -5, 2, 1, 8, 7, 14, 13, 6, 5, -2, -1, -8, -7, 0]),
    (14, 19, -1, [1, 2, 9, 10, 3], [4, -3, -4, -11, -12, -5, -6, -13, -14, -21, -22, -15, -16, -9],
     [23, 16, 15, 8, 7, 14, 13, 6, 5, -2, -1, -8, -7, 0]),
    (14, 9, -1, [3], [4, -3, -4, -11, -12, -5, -6, -13, -14, -21, -22, -15, -16, -9],
     [13, 6, 5, -2, -1, -8, -7, 0]),
    (14, 25, 1, [1, 2, -5, -6, -13, -14, -7, -8, -1], [-2, 5, 6, 13, 14, 21, 22, 29, 30, 23, 24, 17, 18, 11],
     [-27, -20, -19, -12, -11, -4, -3, 4, 3, 10, 9, 16, 15, 8, 7, 0]),
    (14, 13, -1, [5], [6, -1, -2, -9, -10, -3, -4, -11, -12, -5, -6, -13, -14, -7],
     [19, 12, 11, 4, 3, 10, 9, 2, 1, 8, 7, 0]),
]}


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def odd_block(k, p):
    """The order for k odd and p = 2km + 1 or 2km - 1; None for the other p."""
    pairs = [x for i in range(1, k - 1, 2) for x in (i, i + 1, k + i + 1, k + i + 2)]
    if (p - 1) % (2 * k) == 0:
        block, m = pairs + [k, k + 1], (p - 1) // (2 * k)
        return [b + 2 * k * j for j in range(m) for b in block] + [0]
    if (p + 1) % (2 * k) == 0:
        block, m = [k, k + 1] + pairs, (p + 1) // (2 * k)
        return [b + 2 * k * j for j in range(m) for b in block][:-2] + [0]


def order(k, p):
    if k == 1:
        return list(range(p))
    if k == 2:  # p = 2h + 1 or 2h - 1 with h odd, and 2 is 1/h up to sign
        h = (p - 1) // 2 if (p - 1) // 2 % 2 else (p + 1) // 2
        return [2 * x % p for x in odd_block(h, p)]
    if (k, p) == (7, 11):  # 7 = -4 and 4 = 1/3
        return [4 * x % p for x in odd_block(3, 11)]
    found = odd_block(k, p)
    if found:
        return found
    for P, s, e, A, B, C in TABLE.get(k, []):
        if p >= s and (p - s) % P == 0:
            return A + [b + e * P * j for j in range((p - s) // P) for b in B] + C


def kind(o, k, p):
    """1 if the steps are +-1, +-k, +-1, ..., 2 if they begin with +-k, 0 if they are neither."""
    if sorted(x % p for x in o) != list(range(p)):
        return 0
    steps = [(y - x) % p for x, y in zip(o, o[1:])]
    one, other = {1, p - 1}, {k % p, -k % p}
    for first, a, b in ((1, one, other), (2, other, one)):
        if all(t in (a if i % 2 == 0 else b) for i, t in enumerate(steps)):
            return first
    return 0


def line_path(q, d1, d2, A, B):
    """A Hamiltonian path of Z/q with steps +-d1, +-d2 from A to B, with a step d1."""
    todo = [(A, [A])]
    while todo:
        v, path = todo.pop()
        if len(path) == q:
            if v == B and any((y - x) % q in (d1, q - d1) for x, y in zip(path, path[1:])):
                return path
        elif v != B:
            todo += [(w, path + [w]) for d in (d1, d2) for w in ((v + d) % q, (v - d) % q)
                     if w not in path]


def count(path, p, q, r, steps, line):
    """How often each class is used, each step checked from the definition."""
    assert len(path) == p * q == len(set(path))
    used = {}
    for (a, k), (b, l) in zip(path, path[1:]):
        if k == l:
            s = (b - a) * pow(pow(r, k, p), -1, p) % p
            hit = [('n', x) for x in steps if s in (x % p, -x % p)]
        else:
            assert a == b
            hit = [('c', d) for d in line if (l - k) % q in (d, q - d)]
        assert len(hit) == 1
        used[hit[0]] = used.get(hit[0], 0) + 1
    return used


def paths(p, q, r, J, k, rng):
    """The paths for the steps 1 and x' with r^J x' = k; returns how many were tested."""
    x2 = k * pow(pow(r, J, p), -1, p) % p
    steps = [1] if x2 in (1, p - 1) else [1, x2]
    o = [t % p for t in order(k, p)]
    first = kind(o, k, p)
    B, A = (0, J) if first == 1 else (J, 0)  # the level of the first step, and the other
    line = rng.sample(range(1, (q - 1) // 2 + 1), rng.randint(1, (q - 1) // 2))
    for d in line:
        j = next(j for j in range(1, q) if (A + j * d - B) % q == 0)
        e, j = (d, j) if 2 * j > q else (-d, q - j)
        arc = [(A + i * e) % q for i in range(j + 1)]
        path = [(b, l) for i, b in enumerate(o) for l in (arc if i % 2 == 0 else arc[::-1])]
        b, l = path[-1]
        assert l == B
        for _ in range(q - 1 - j):
            l = (l + e) % q
            path += [((b + t * pow(r, l, p)) % p, l) for t in range(p)]
            b = path[-1][0]
        used = count(path, p, q, r, steps, line)
        assert used['c', d] == p * j + q - 1 - j
        assert sum(n for (c, _), n in used.items() if c == 'n') == (q - j) * (p - 1)
    if len(line) < 2:
        return len(line)
    d1, d2 = line[:2]
    walk = line_path(q, d1, d2, A, B)
    path = [(b, l) for i, b in enumerate(o) for l in (walk if i % 2 == 0 else walk[::-1])]
    used = count(path, p, q, r, steps, line)
    assert used['c', d1] >= p
    return len(line) + 1


if __name__ == '__main__':
    for k in (1, 2, 3, 5, 7):
        assert all(kind(order(k, p), k, p) for p in range(7, 3000) if is_prime(p) and p != k)
    assert all(kind(odd_block(k, p), k, p) for k in range(3, 40, 2) for p in range(2 * k - 1, 1500, 2)
               if p > k + 1 and odd_block(k, p))
    print('orders with steps 1 and k in turn: k = 1, 2, 3, 5, 7 for the primes 5 < p < 3000')
    rng, tested = random.Random(1), 0
    for q in (3, 5, 7, 11, 13):
        for p in (p for p in range(q + 1, 200) if p % q == 1 and is_prime(p)):
            r = next(t for t in (pow(g, (p - 1) // q, p) for g in range(2, p)) if t != 1)
            tested += sum(paths(p, q, r, J, k, rng) for J in range(1, q) for k in (1, 2, 3, 5, 7) if k < p - 1)
    print(tested, 'paths between two levels, each followed on the graph')
    for q in (3, 5, 7, 11, 13):
        ps = [p for p in range(q + 1, 20000) if p % q == 1 and is_prime(p)]
        good = [p for p in ps if p > 3 and any(
            p != k and pow(k, q, p) in (1, p - 1) and k % p not in (1, p - 1) for k in (2, 3, 5, 7))]
        print(f'q = {q}: every generating set is fair for {len(good)} of the {len(ps)} primes p < 20000:',
              *good)
