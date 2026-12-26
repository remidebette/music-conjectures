#!/usr/bin/env python3
"""Order pq, the whole line in the generating set: a connected web instead of one cycle.

G = Z_p x| Z_q, elements (a, k), n: (a, k) -> (a + r^k, k), c: (a, k) -> (a, k + 1). When the
generating set holds every power of c, each coset {(a, k) : k} is complete, so a tour may pass
a coset several times and go between any two of its levels. Colour the edges of
Cay(Z_p; +-1, +-r, ..., +-r^(q-1)) by their axis k (the edge a ~ a + r^k). Let X be a set of
these edges that is connected, reaches every residue, has an even number of edges at each
residue and no two edges of one axis at a residue. An Euler circuit of X, read with the edge
a ~ a + r^k as the edge of n from (a, k) to (a + r^k, k), is a Hamiltonian cycle of
Cay(G; n, c, ..., c^(q-1)) with |X| edges of n: at a residue the circuit comes in and goes out
on different axes, and the levels that carry no edge of X are taken on the first pass.

  web Q LO HI      for each prime p = 1 mod Q in [LO, HI): build such an X with at most
                   2pq/(q + 1) edges (the bound of the note), lift it and follow the cycle
                   element by element. X is the alternate edges of axis 0 from a residue u, the
                   alternate edges of axis 1 from v = u +- r^k (k >= 2), the edge u ~ v, and
                   squares x, x + r^a, x + r^a + r^b, x + r^b on other axes, added one by one
                   on residues no square has used while they join pieces.
  forward Q LO HI  count the orbit tours whose steps are all +1 (fair_pq_orbits.cpp has them
                   with steps +-1): closed walks 0, 1 = w_1, ..., w_m, 0 of Z_p, m = (p - 1)/Q,
                   with steps powers of r, no two steps in a row equal (the last and the first
                   included) and w_1, ..., w_m in different orbits of multiplication by r.
                   Exhaustive, so for small p only.
  classes          the average use of the classes {c^s, c^-s} inside one coset passed v times,
                   over all ways to share the other levels among the passes: checks the value
                   ((v - 1) g_s + 2q - 4v) / (q - v - 1), g_s the number of passes that join
                   two levels differing by +-s.
  balance          the equal use of the classes of the line (the note, "Equal class use for
                   webs"): for q = 5, 7, 11, 13, the path of K_q from 0 to d with q - 2 edges
                   of a chosen class and one of the class of d (q - 1 when they are the same
                   class), and the mixture of these paths at the edge of the bound.
  four_cycles      the pieces of the two half axes, both started after 0 (0 is then a piece by
                   itself), for axes 1 and r^k, k = 1, ..., (q - 1)/2: checks the bound of the
                   note on the pieces of four residues and prints the least number of pieces
                   over k, as a share of p (q = 5, p < 5000 and q = 7, p < 3000).

Results. web: every prime p < 20000 for Q = 5 and p < 5000 for Q = 7, 11, 13, 17, 19, 23 (901
pairs), at the first try, with at most 1.4 p edges of n. forward: no tour for p = 11, Q = 5;
tours in every other case counted for Q >= 5 (14, 4, 6, 18, 918 for p = 31, 41, 61, 71, 101 and
Q = 5), the count even each time. None of this is a proof for every p.

Usage:
    uv run scripts/fair_pq_web.py web 5 11 5000
    uv run scripts/fair_pq_web.py forward 5 11 110
    uv run scripts/fair_pq_web.py classes
    uv run scripts/fair_pq_web.py balance
    uv run scripts/fair_pq_web.py four_cycles
"""

import fractions
import itertools
import random
import sys


def primes_with_q(q, lo, hi):
    def is_prime(n):
        return n > 1 and all(n % d != 0 for d in range(2, int(n**0.5) + 1))

    return [p for p in range(max(lo, 2 * q + 1), hi) if p % q == 1 and is_prime(p)]


def element_of_order(p, q):
    """The least r > 1 with r^q = 1 modulo p."""
    return min(pow(g, (p - 1) // q, p) for g in range(2, p) if pow(g, (p - 1) // q, p) != 1)


def build_web(p, q, r, rng, tries=200):
    """A set X of edges (a, k), standing for a ~ a + r^k, as in the module docstring, with at
    most 2pq/(q + 1) edges; None when no try gives one. Also returns the number of tries."""
    H = [pow(r, k, p) for k in range(q)]
    bound = 2 * p * q // (q + 1)
    axes = range(2, min(q, 6))
    for attempt in range(1, tries + 1):
        k = rng.randrange(2, q)
        sign = rng.choice([1, -1])
        u = rng.randrange(p)
        v = (u + sign * H[k]) % p
        X = set()
        X.update(((u + i) % p, 0) for i in range(1, p, 2))
        X.update(((v + i * H[1]) % p, 1) for i in range(1, p, 2))
        X.add((u if sign == 1 else v, k))

        piece = list(range(p))

        def find(x):
            while piece[x] != x:
                piece[x] = piece[piece[x]]
                x = piece[x]
            return x

        for a, axis in X:
            piece[find(a)] = find((a + H[axis]) % p)
        pieces = len({find(x) for x in range(p)})

        squares = [(x, a, b) for x in range(p) for a in axes for b in axes if a < b]
        rng.shuffle(squares)
        in_square = [False] * p
        in_square[u] = in_square[v] = True
        for least in (3, 2):
            for x, a, b in squares:
                if pieces == 1:
                    break
                corners = [x, (x + H[a]) % p, (x + H[a] + H[b]) % p, (x + H[b]) % p]
                if any(in_square[y] for y in corners):
                    continue
                if len({find(y) for y in corners}) < least:
                    continue
                for y in corners:
                    in_square[y] = True
                X.update([(corners[0], a), (corners[1], b), (corners[3], a), (corners[0], b)])
                for y in corners[1:]:
                    if find(y) != find(corners[0]):
                        piece[find(y)] = find(corners[0])
                        pieces -= 1
        if pieces == 1 and len(X) <= bound:
            return H, X, attempt
    return H, None, tries


def lift(p, q, H, X):
    """The cycle of G that an Euler circuit of X gives, as a list of elements (a, k)."""
    edges = sorted(X)
    at = [[] for _ in range(p)]
    for i, (a, k) in enumerate(edges):
        b = (a + H[k]) % p
        at[a].append((b, k, i))
        at[b].append((a, k, i))
    for a in range(p):
        assert len(at[a]) >= 2 and len(at[a]) % 2 == 0
        assert len({k for _, k, _ in at[a]}) == len(at[a])

    taken = [False] * len(edges)
    nxt = [0] * p
    stack = [(0, None)]
    circuit = []
    while stack:
        a, _ = stack[-1]
        while nxt[a] < len(at[a]) and taken[at[a][nxt[a]][2]]:
            nxt[a] += 1
        if nxt[a] == len(at[a]):
            circuit.append(stack.pop())
        else:
            b, k, i = at[a][nxt[a]]
            taken[i] = True
            stack.append((b, k))
    circuit.reverse()
    assert len(circuit) == len(edges) + 1 and all(taken)

    where = [a for a, _ in circuit]
    axis = [k for _, k in circuit[1:]]
    passed = [False] * p
    cycle = []
    for i in range(len(axis)):
        a = where[i + 1]
        k_in, k_out = axis[i], axis[(i + 1) % len(axis)]
        assert k_in != k_out
        cycle.append((a, k_in))
        if not passed[a]:
            passed[a] = True
            with_edge = {k for _, k, _ in at[a]}
            cycle.extend((a, k) for k in range(q) if k not in with_edge)
        cycle.append((a, k_out))
    return cycle


def edges_of_n(p, q, H, cycle):
    """Check that the cycle goes through every element of G once by edges of n and powers of
    c, and return its number of edges of n."""
    assert len(cycle) == p * q and len(set(cycle)) == p * q
    count = 0
    for (a, k), (b, l) in zip(cycle, cycle[1:] + cycle[:1]):
        if k == l:
            assert (b - a) % p in (H[k], (-H[k]) % p)
            count += 1
        else:
            assert a == b
    return count


def web_mode(q, lo, hi):
    rng = random.Random(1)
    found = total = most_tries = 0
    largest = 0.0
    for p in primes_with_q(q, lo, hi):
        total += 1
        H, X, tries = build_web(p, q, element_of_order(p, q), rng)
        if X is None:
            print(f"p = {p}, q = {q}: no web in {tries} tries")
            continue
        count = edges_of_n(p, q, H, lift(p, q, H, X))
        assert count == len(X) <= 2 * p * q // (q + 1)
        found += 1
        most_tries = max(most_tries, tries)
        largest = max(largest, count / p)
    print(
        f"q = {q}, primes in [{lo}, {hi}): {found} of {total} with a web inside the bound,"
        f" lifted and checked; at most {largest:.3f} p edges of n, at most {most_tries} tries"
    )


def forward_mode(q, lo, hi):
    for p in primes_with_q(q, lo, hi):
        r = element_of_order(p, q)
        m = (p - 1) // q
        H = [pow(r, k, p) for k in range(q)]
        power = {h: k for k, h in enumerate(H)}
        orbit = [0] * p
        orbits = 0
        for x in range(1, p):
            if not orbit[x]:
                orbits += 1
                for h in H:
                    orbit[x * h % p] = orbits
        seen = [False] * (orbits + 1)
        seen[orbit[1]] = True

        def count(w, last, depth):
            if depth == m:
                k = power.get((p - w) % p)
                return int(k is not None and k != last and k != 0)
            total = 0
            for k in range(q):
                x = (w + H[k]) % p
                if k == last or x == 0 or seen[orbit[x]]:
                    continue
                seen[orbit[x]] = True
                total += count(x, k, depth + 1)
                seen[orbit[x]] = False
            return total

        print(f"p = {p}, q = {q}: {count(1, 0, 1)} orbit tours with every step +1")


def class_use(q, passes):
    """Average number of edges of each class {+-s} of Z_q, over all ways to share the levels
    that are not ends among the passes (each pass a path of K_q from its first end to its
    second)."""
    m = (q - 1) // 2
    ends = {x for e in passes for x in e}
    rest = [k for k in range(q) if k not in ends]
    use = [0] * m
    ways = 0
    for order in itertools.permutations(rest):
        for cuts in itertools.combinations_with_replacement(
            range(len(rest) + 1), len(passes) - 1
        ):
            bounds = (0, *cuts, len(rest))
            ways += 1
            for i, (e, f) in enumerate(passes):
                path = (e, *order[bounds[i] : bounds[i + 1]], f)
                for x, y in zip(path, path[1:]):
                    use[min((y - x) % q, (x - y) % q) - 1] += 1
    return [fractions.Fraction(t, ways) for t in use]


def classes_mode():
    cases = [
        (5, [(0, 1)]),
        (5, [(0, 1), (2, 4)]),
        (7, [(0, 1), (2, 3)]),
        (7, [(0, 3), (1, 5)]),
        (7, [(0, 2), (4, 6)]),
        (9, [(0, 1), (2, 3), (4, 6)]),
        (11, [(0, 1), (2, 3)]),
    ]
    for q, passes in cases:
        v = len(passes)
        jumps = [min((f - e) % q, (e - f) % q) for e, f in passes]
        expected = [
            fractions.Fraction((v - 1) * jumps.count(s) + 2 * q - 4 * v, q - v - 1)
            for s in range(1, (q - 1) // 2 + 1)
        ]
        got = class_use(q, passes)
        assert got == expected, (q, passes, got, expected)
        print(f"q = {q}, passes {passes}: classes used {', '.join(map(str, got))}")
    print("the average use is ((v - 1) g_s + 2q - 4v) / (q - v - 1) in each case")


def build_P_s(q, d, s):
    """Explicit Hamiltonian path from 0 to d in K_q maximizing class s."""
    d %= q
    d_cls = min(d, q - d)
    if s == d_cls:
        step = (-d) % q
        path = [(i * step) % q for i in range(q)]
    else:
        k = (d * pow(s, -1, q)) % q
        assert 2 <= k <= q - 2
        coords = list(range(k)) + list(range(q - 1, k - 1, -1))
        path = [(t * s) % q for t in coords]
    assert path[0] == 0 and path[-1] == d
    assert len(path) == q and len(set(path)) == q
    counts = [0] * ((q - 1) // 2)
    for a, b in zip(path, path[1:]):
        diff = (b - a) % q
        counts[min(diff, q - diff) - 1] += 1
    expected = [0] * ((q - 1) // 2)
    if s == d_cls:
        expected[s - 1] = q - 1
    else:
        expected[s - 1] = q - 2
        expected[d_cls - 1] = 1
    assert counts == expected, (q, d, s, path, counts, expected)
    return path, counts


def balance_mode():
    for q in (5, 7, 11, 13):
        m = (q - 1) // 2
        for d in range(1, q):
            for s in range(1, m + 1):
                build_P_s(q, d, s)
        # Tight boundary n1 * (q - 1) == 2 * n2 with worst-case v=2 jumps (all class 1)
        n1, n2 = 2, q - 1
        z = [
            fractions.Fraction((2 if s == 1 else 0) + 2 * q - 8, q - 3) * n2
            for s in range(1, m + 1)
        ]
        target = fractions.Fraction(n1 * (q - 1) + n2 * (q - 2), m)
        Y = [target - z[s] for s in range(m)]
        assert all(y >= n1 for y in Y), (q, Y)
        y = [val / n1 for val in Y]
        for d in range(1, q):
            d_cls = min(d, q - d)
            t = [(y[s - 1] - (1 if s == d_cls else 0)) / (q - 2) for s in range(1, m + 1)]
            assert all(w >= 0 for w in t) and sum(t) == 1
            got = [fractions.Fraction(0)] * m
            for s in range(1, m + 1):
                _, cnt = build_P_s(q, d, s)
                for j in range(m):
                    got[j] += t[s - 1] * cnt[j]
            assert got == y, (q, d, got, y)
        print(
            f"q = {q:2d}: all {q - 1} x {m} paths P_s and tight boundary"
            f" (n1={n1}, n2={n2}) exact"
        )


def four_cycles_mode():
    """Verify the tight parity-interval 4-cycle bound on M_0 u M_1 (hole 0) and
    measure min_k c/p across k in 1..(q-1)/2.
    """
    def cycle_stats(p, s):
        adj = {x: [] for x in range(p)}
        for j in range(1, p, 2):
            adj[j].append(j + 1)
            adj[j + 1].append(j)
        for j in range(1, p, 2):
            a = (j * s) % p
            b = ((j + 1) * s) % p
            adj[a].append(b)
            adj[b].append(a)
        seen = set()
        c = c4 = 0
        for x in range(p):
            if x in seen:
                continue
            st = [x]
            seen.add(x)
            sz = 1
            while st:
                w = st.pop()
                for z in adj[w]:
                    if z not in seen:
                        seen.add(z)
                        st.append(z)
                        sz += 1
            c += 1
            if sz == 4:
                c4 += 1
        return c, c4

    def is_prime(n):
        return n > 1 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))

    for q, limit in [(5, 5000), (7, 3000)]:
        max_ratio = 0.0
        max_p = None
        over = []
        tot = 0
        for p in range(2 * q + 1, limit, 2 * q):
            if not is_prime(p):
                continue
            r = next(x for x in range(2, p) if pow(x, q, p) == 1)
            tot += 1
            best = p
            for k in range(1, (q + 1) // 2):
                s = pow(r, k, p)
                invs = pow(s, -1, p)
                c, c4 = cycle_stats(p, s)
                f_s = p - s if s % 2 == 0 else s
                f_i = p - invs if invs % 2 == 0 else invs
                assert c4 <= min(f_s, f_i) // 2, (p, s, c4, f_s, f_i)
                best = min(best, c)
            if best * 6 > p:
                over.append((p, best))
            if best / p > max_ratio and (q != 5 or p > 41):
                max_ratio = best / p
                max_p = p
        print(
            f"q = {q}, p < {limit} ({tot} primes): parity bound holds everywhere; "
            f"max min_k c/p{' (p > 41)' if q == 5 else ''} = {max_ratio:.4f} (p={max_p}), "
            f"over p/6: {over}"
        )


def main():
    sys.setrecursionlimit(100000)
    if len(sys.argv) == 2 and sys.argv[1] == "classes":
        classes_mode()
    elif len(sys.argv) == 2 and sys.argv[1] == "balance":
        balance_mode()
    elif len(sys.argv) == 2 and sys.argv[1] == "four_cycles":
        four_cycles_mode()
    elif len(sys.argv) == 5 and sys.argv[1] in ("web", "forward"):
        q, lo, hi = (int(x) for x in sys.argv[2:])
        (web_mode if sys.argv[1] == "web" else forward_mode)(q, lo, hi)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
