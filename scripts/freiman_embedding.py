"""Largest part A of Z/6 x Z/6 with an injective Freiman homomorphism of order 2 into a cyclic group,
or into (Z/N) x (Z/2)^2: a map f with f(a) + f(b) = f(c) + f(d) whenever a + b = c + d in A.

Method. The relations e_a + e_b = e_c + e_d define an abelian group U on the generators e_a, a in A,
and the maps f are the homomorphisms from U. Write U = Z^r + T with T finite. Two points whose
difference is not in T are separated by a generic map to a large cyclic group, so only the
differences in T matter: A embeds in some cyclic group exactly when one homomorphism T -> Q/Z is
nonzero on all of them, and in some (Z/N) x (Z/2)^2 when such a map and two maps T -> Z/2 are never
all zero on one of them. A part of an embeddable set is embeddable.

First, every subset of (Z/3)^2 is tried: the largest one that embeds in a cyclic group bounds A on each
of the four cosets of the 3-torsion. A cyclic group has at most two elements with 2 h = 0, so A has
at most 2 points in each of the nine cosets of the 2-torsion, 18 in all. Two explicit sets reach the
two bounds, 18 and 24. A remove-and-refill search is run as well; it can miss the largest sets.
Computation, not proof. Used for notes/problems/green31-mixing-testbed.md.

Use: python3 scripts/freiman_embedding.py [seconds]     (default 60)
"""
import random
import sys
import time
from itertools import combinations, product


def smith(rows, n):
    """d and v with Z^n / rows = sum of Z / d_i, where generator j has the coordinates v[i][j]."""
    a = [r[:] for r in rows]
    v = [[int(i == j) for j in range(n)] for i in range(n)]
    d, t = [], 0
    while t < n:
        piv = min(((abs(x), i, j) for i, r in enumerate(a) for j, x in enumerate(r[t:], t) if x),
                  default=None)
        if piv is None:
            break
        _, i, j = piv
        a[0], a[i] = a[i], a[0]
        for r in a:
            r[t], r[j] = r[j], r[t]
        v[t], v[j] = v[j], v[t]
        p, clean = a[0][t], True
        for r in a[1:]:
            k = r[t] // p
            if k:
                for s in range(t, n):
                    r[s] -= k * a[0][s]
            clean &= r[t] == 0
        for s in range(t + 1, n):
            k = a[0][s] // p
            if k:  # column s -= k * column t, and the same for the coordinates of the generators
                for r in a:
                    r[s] -= k * r[t]
                for m in range(n):
                    v[s][m] -= k * v[t][m]
            clean &= a[0][s] == 0
        if clean:
            d.append(abs(p))
            t += 1
            a = [r for r in a[1:] if any(r)]
            if not a:
                break
    return d + [0] * (n - len(d)), v


def torsion_differences(points, add):
    """Orders of the cyclic parts of T, and the differences that lie in T, as vectors."""
    n, by = len(points), {}
    for i in range(n):
        for j in range(i, n):
            by.setdefault(add(points[i], points[j]), []).append((i, j))
    rows = []
    for pairs in by.values():
        for k, l in pairs[1:]:
            r = [0] * n
            r[pairs[0][0]] += 1
            r[pairs[0][1]] += 1
            r[k] -= 1
            r[l] -= 1
            rows.append(r)
    d, v = smith(rows, n)
    free = [i for i in range(n) if d[i] == 0]
    tor = [i for i in range(n) if d[i] > 1]
    diffs = set()
    for i, j in combinations(range(n), 2):
        # v[t][m]: coordinate t of the generator m
        if all(v[t][i] == v[t][j] for t in free):
            diffs.add(tuple((v[t][i] - v[t][j]) % d[t] for t in tor))
    return [d[t] for t in tor], diffs


def embeds(points, add, twos):
    orders, diffs = torsion_differences(points, add)
    if not diffs:
        return True
    if any(not any(x) for x in diffs):
        return False
    lcm = 1
    for o in orders:
        g, h = lcm, o
        while h:
            g, h = h, g % h
        lcm = lcm * o // g
    half = [[w * c for w, c in zip(ws, [1] * len(orders))]
            for ws in product(*[(0, 1) if o % 2 == 0 else (0,) for o in orders])]
    zero2 = {tuple(w): frozenset(x for x in diffs if sum(a * b for a, b in zip(w, x)) % 2 == 0)
             for w in map(tuple, half)}
    pairs = {p & q for p in zero2.values() for q in zero2.values()} if twos else {frozenset(diffs)}
    pairs = [p for p in pairs if not any(q < p for q in pairs)]
    for chi in product(*map(range, orders)):
        dead = {x for x in diffs if sum(c * y * (lcm // o) for c, y, o in zip(chi, x, orders)) % lcm == 0}
        if any(not (dead & p) for p in pairs):
            return True
    return False


def add3(x, y):
    return (x[0] + y[0]) % 3, (x[1] + y[1]) % 3


def add6(x, y):
    return (x[0] + y[0]) % 6, (x[1] + y[1]) % 6


def search(twos, seconds, cap):
    group = list(product(range(6), repeat=2))
    rng, best, cur, start = random.Random(1), [], [], time.time()
    while time.time() - start < seconds and len(best) < cap:
        new = rng.sample(cur, max(0, len(cur) - rng.randint(1, 5)))
        for x in rng.sample(group, 36):
            if x not in new and embeds(new + [x], add6, twos):
                new.append(x)
        if len(new) >= len(cur) or rng.random() < 0.02:
            cur = new
        if len(cur) > len(best):
            best = cur[:]
    return sorted(best)


if __name__ == "__main__":
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 60
    plane = list(product(range(3), repeat=2))
    # tests: a box with no wrap-around embeds, a line of the 3-torsion plane too, the plane does not
    assert embeds(plane, add6, False) and embeds(plane[:3], add3, False)
    assert not embeds(plane, add3, False)
    explicit = {
        # Z/6 x {0, 1, 2}, which embeds in Z/6 x Z/5
        False: [(x, y) for x in range(6) for y in range(3)],
        # y modulo 3 in {0, 1}: the 2-torsion, times Z/3 x {0, 1}, which embeds in Z/3 x Z/5
        True: [(x, y) for x in range(6) for y in range(6) if y % 3 < 2]}
    for twos in (False, True):
        top = max(k for k in range(1, 10)
                  if any(embeds(list(s), add3, twos) for s in combinations(plane, k)))
        name = "(Z/N) x (Z/2)^2" if twos else "a cyclic group"
        cap = 4 * top if twos else min(4 * top, 18)
        size, ok = len(explicit[twos]), embeds(explicit[twos], add6, twos)
        print(f"into {name}: at most {top} of the 9 points of a coset of the 3-torsion, at most {cap} of "
              f"36 in all; explicit set of {size} embeds: {ok}; search finds "
              f"{len(search(twos, seconds, cap))}", flush=True)
