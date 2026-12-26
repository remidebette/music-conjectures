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
  tree Q LO HI     the same with a web that is connected from the start: every second edge of
                   axis 0 after 0, and on the other axes a tree in which 0 has two edges and
                   every other residue one or three, on different axes (3(p - 1)/2 edges). The
                   tree grows by giving a leaf two new neighbours; when no leaf can grow, two
                   residues not yet reached are joined by a path through leaves, and failing
                   that two sibling leaves are taken off.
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
  staircase        one cycle on three other axes added to the two half axes (the note, "A
                   single explicit staircase cycle"): looks for one that is simple, inside
                   the bound and leaves the web connected (q = 5, 7, 11 and p < 1000).

Results. web: every prime p < 20000 for Q = 5 and p < 5000 for Q = 7, 11, 13, 17, 19, 23 (901
pairs), at the first try, with at most 1.4 p edges of n. tree: every prime p < 5000 for Q = 7,
11, 13, 17, 19, 23 (338 pairs, a tree in 31 of them, edges between leaves in the others); for
Q = 5, 89 of the 103 primes p < 3000, the search stopping with residues not reached in the
other 14 (which decides nothing; fair_pq_tree.cpp, which cuts a branch and grows it again,
ends with a tree in all these cases). forward: no tour for p = 11, Q = 5;
tours in every other case counted for Q >= 5 (14, 4, 6, 18, 918 for p = 31, 41, 61, 71, 101 and
Q = 5), the count even each time. None of this is a proof for every p.

Usage:
    uv run scripts/fair_pq_web.py web 5 11 5000
    uv run scripts/fair_pq_web.py tree 7 29 5000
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


def build_tree_web(p, q, r, rng, moves=60):
    """The web made of every second edge of axis 0 after 0 and of a connected graph Z on the
    other axes in which 0 has two edges and every other residue one or three, on different
    axes. Z grows as a tree, by giving a leaf two new neighbours. When no leaf can grow, two
    residues not yet reached are joined by a path through leaves, each leaf of the path then
    having three edges (Z gets a cycle for each leaf after the first); if there is no such
    path, a residue whose two children are leaves loses them and the growth goes on.
    Returns X (None after moves * p steps), the number of edges between leaves and the number
    of steps."""
    H = [pow(r, k, p) for k in range(q)]
    steps = [(k, sign) for k in range(1, q) for sign in (1, -1)]
    parent = [None] * p
    up_axis = [None] * p
    children = [[] for _ in range(p)]
    in_tree = [False] * p
    on_path = [False] * p
    in_tree[0] = True
    reached = 1
    to_grow = [0]
    cherries = []
    between_leaves = []

    def pick(pool):
        i = rng.randrange(len(pool))
        pool[i], pool[-1] = pool[-1], pool[i]
        return pool.pop()

    def is_leaf(x):
        return in_tree[x] and x != 0 and not children[x] and not on_path[x]

    def adopt(leaf, y, k):
        nonlocal reached
        in_tree[y] = True
        parent[y], up_axis[y] = leaf, k
        children[leaf].append(y)
        to_grow.append(y)
        reached += 1

    def path_through_leaves():
        """A shortest path y, l_1, ..., l_t, y' with y, y' not reached and the l_i leaves,
        whose edges at each l_i are on two different axes, other than the axis to its
        parent. Applied when found."""
        for start in range(p):
            if in_tree[start]:
                continue
            came = {}
            queue = []
            for k, sign in steps:
                leaf = (start + sign * H[k]) % p
                if is_leaf(leaf) and k != up_axis[leaf] and leaf not in came:
                    came[leaf] = (None, k)
                    queue.append(leaf)
            for leaf in queue:
                k_in = came[leaf][1]
                for k, sign in steps:
                    if k in (k_in, up_axis[leaf]):
                        continue
                    z = (leaf + sign * H[k]) % p
                    if not in_tree[z] and z != start:
                        adopt(leaf, z, k)
                        on_path[leaf] = True
                        while came[leaf][0] is not None:
                            before, k_in = came[leaf]
                            between_leaves.append((before, leaf, k_in))
                            leaf = before
                            on_path[leaf] = True
                        adopt(leaf, start, came[leaf][1])
                        return True
                    if is_leaf(z) and k != up_axis[z] and z not in came:
                        came[z] = (leaf, k)
                        queue.append(z)
        return False

    count = 0
    while reached < p and count < moves * p:
        count += 1
        if to_grow:
            leaf = pick(to_grow)
            if not is_leaf(leaf) and leaf != 0 or children[leaf]:
                continue
            free = {}
            for k, sign in steps:
                y = (leaf + sign * H[k]) % p
                if k != up_axis[leaf] and not in_tree[y]:
                    free.setdefault(k, []).append(y)
            if len(free) < 2:
                continue
            for k in rng.sample(sorted(free), 2):
                adopt(leaf, rng.choice(free[k]), k)
            cherries.append(leaf)
        elif path_through_leaves():
            continue
        elif cherries:
            w = pick(cherries)
            if w == 0 or len(children[w]) != 2 or not all(is_leaf(y) for y in children[w]):
                continue
            for y in children[w]:
                in_tree[y] = False
                reached -= 1
                for k, sign in steps:
                    z = (y + sign * H[k]) % p
                    if is_leaf(z):
                        to_grow.append(z)
            children[w] = []
            to_grow.append(w)
            if parent[w] is not None:
                cherries.append(parent[w])
        else:
            break
    if reached < p:
        return H, None, len(between_leaves), count
    X = {(i, 0) for i in range(1, p, 2)}
    for a, b, k in between_leaves:
        X.add((a, k) if (a + H[k]) % p == b else (b, k))
    for y in range(1, p):
        k = up_axis[y]
        X.add((parent[y], k) if (parent[y] + H[k]) % p == y else (y, k))
    return H, X, len(between_leaves), count


def tree_mode(q, lo, hi):
    rng = random.Random(1)
    found = total = trees = 0
    most = 0.0
    most_joined = 0
    for p in primes_with_q(q, lo, hi):
        total += 1
        H, X, joined, count = build_tree_web(p, q, element_of_order(p, q), rng)
        if X is None:
            print(f"p = {p}, q = {q}: nothing in {count} steps")
            continue
        assert len(X) == 3 * (p - 1) // 2 + joined <= 2 * p * q // (q + 1)
        assert edges_of_n(p, q, H, lift(p, q, H, X)) == len(X)
        found += 1
        trees += joined == 0
        most = max(most, count / p)
        most_joined = max(most_joined, joined)
    print(
        f"q = {q}, primes in [{lo}, {hi}): {found} of {total} lifted and checked, {trees} of"
        f" them trees, at most {most_joined} edges between leaves; at most {most:.1f} p steps"
    )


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
        degree = [0] * p
        for a, k in X:
            degree[a] += 1
            degree[(a + H[k]) % p] += 1
        assert set(degree) <= {2, 4}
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


def staircase_mode():
    """Verify the single explicit staircase cycle K(k) anchored at 0 on three
    spare axes (a, b, d) added to F_0 = M_0 u M_1 (hole 0), giving a valid
    degree-{2, 4} web with n_2 = 4k + 1 <= (q - 1)/(q + 1) * p.
    """
    def is_prime(n):
        return n > 1 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))

    def check_one(p, s, a, b, d, k):
        verts = [0]
        edges = []
        cur = 0
        for _ in range(k):
            nxt = (cur + a) % p
            edges.append((cur, nxt))
            verts.append(nxt)
            cur = nxt
            nxt = (cur + b) % p
            edges.append((cur, nxt))
            verts.append(nxt)
            cur = nxt
        nxt = (cur + d) % p
        edges.append((cur, nxt))
        verts.append(nxt)
        cur = nxt
        for _ in range(k):
            nxt = (cur - b) % p
            edges.append((cur, nxt))
            verts.append(nxt)
            cur = nxt
            nxt = (cur - a) % p
            edges.append((cur, nxt))
            verts.append(nxt)
            cur = nxt
        nxt = (cur - d) % p
        assert nxt == 0
        edges.append((cur, nxt))
        if len(set(verts)) != len(verts):
            return False
        adj = {x: [] for x in range(p)}
        for j in range(1, p, 2):
            adj[j].append(j + 1)
            adj[j + 1].append(j)
        for j in range(1, p, 2):
            u = (j * s) % p
            v = ((j + 1) * s) % p
            adj[u].append(v)
            adj[v].append(u)
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        for x in range(p):
            assert len(adj[x]) in (2, 4)
        seen = {0}
        st = [0]
        while st:
            w = st.pop()
            for z in adj[w]:
                if z not in seen:
                    seen.add(z)
                    st.append(z)
        return len(seen) == p

    for q, limit in [(5, 1000), (7, 1000), (11, 1000)]:
        ok = tot = 0
        fails = []
        for p in range(2 * q + 1, limit, 2 * q):
            if not is_prime(p):
                continue
            r = next(x for x in range(2, p) if pow(x, q, p) == 1)
            tot += 1
            max_n2 = ((q - 1) * p) // (q + 1)
            max_k = (max_n2 - 1) // 4
            found = False
            for s_k in range(1, (q + 1) // 2):
                s = pow(r, s_k, p)
                spares = [pow(r, j, p) for j in range(1, q) if j != s_k][:3]
                for a0, b0, d0 in itertools.permutations(spares):
                    for sa, sb, sd in ((1, 1, 1), (1, -1, 1), (1, 1, -1), (1, -1, -1)):
                        a, b, d = (sa * a0) % p, (sb * b0) % p, (sd * d0) % p
                        for k in range(max_k, 0, -1):
                            if check_one(p, s, a, b, d, k):
                                found = True
                                break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                ok += 1
            else:
                fails.append((p, r))
        print(f"q = {q:2d}, p < {limit}: single staircase K(k) connected {ok}/{tot}, fails={fails}")


def hybrid_mode():
    """Verify the hybrid web F_0 u K(k) u {patch squares} for q = 5, p < 5000:
    take K(k) of size ~0.75 * max_n2 and greedily patch each missed component
    of F_0 with a vertex-disjoint square on the spare axes meeting a hit component.
    """
    def is_prime(n):
        return n > 1 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))

    def min_gap_bound(p, a, b, d):
        w = (a + b) % p
        if w == 0:
            return 0
        inv_w = pow(w, -1, p)
        alpha = (a * inv_w) % p
        delta = (d * inv_w) % p
        pts = sorted([(0, 1), (alpha, 0), (delta, 1), ((alpha + delta) % p, 0)])
        if len({x for x, _ in pts}) < 4:
            return 0
        best = p
        for i in range(4):
            s1, e1 = pts[i]
            s2, _ = pts[(i + 1) % 4]
            best = min(best, (s2 - s1) % p - e1)
        return max(0, best)

    def f0_comps(p, s):
        adj = {x: [] for x in range(p)}
        for j in range(1, p, 2):
            adj[j].append(j + 1)
            adj[j + 1].append(j)
        for j in range(1, p, 2):
            u = (j * s) % p
            v = ((j + 1) * s) % p
            adj[u].append(v)
            adj[v].append(u)
        seen = set()
        comp = [0] * p
        cid = 0
        for x in range(p):
            if x in seen:
                continue
            st = [x]
            seen.add(x)
            comp[x] = cid
            while st:
                w = st.pop()
                for z in adj[w]:
                    if z not in seen:
                        seen.add(z)
                        comp[z] = cid
                        st.append(z)
            cid += 1
        return cid, comp

    q, limit = 5, 5000
    ok = tot = 0
    max_ratio = 0.0
    for p in range(2 * q + 1, limit, 2 * q):
        if not is_prime(p):
            continue
        r = next(x for x in range(2, p) if pow(x, q, p) == 1)
        tot += 1
        max_n2 = ((q - 1) * p) // (q + 1)
        target_k = int(0.75 * max_n2) // 4
        found = False
        for s_k in (1, 2):
            s = pow(r, s_k, p)
            c0, comp = f0_comps(p, s)
            spares = [pow(r, j, p) for j in range(1, q) if j != s_k][:3]
            for a0, b0, d0 in itertools.permutations(spares):
                for sa, sb, sd in ((1, 1, 1), (1, -1, 1), (1, 1, -1), (1, -1, -1)):
                    a, b, d = (sa * a0) % p, (sb * b0) % p, (sd * d0) % p
                    kl = min(target_k, min_gap_bound(p, a, b, d))
                    if kl < 1:
                        continue
                    w = (a + b) % p
                    used = set()
                    for i in range(kl):
                        iw = (i * w) % p
                        used.update((iw, (a + iw) % p, (d + iw) % p, (a + d + iw) % p))
                    kw = (kl * w) % p
                    used.update((kw, (d + kw) % p))
                    hit = {comp[v] for v in used}
                    missed = set(range(c0)) - hit
                    comp_verts = {}
                    for x in range(p):
                        if comp[x] in missed:
                            comp_verts.setdefault(comp[x], []).append(x)
                    pairs = [(a, b), (a, d), (b, d)]
                    stuck = False
                    while missed:
                        mc = next(iter(missed))
                        found_sq = None
                        for x in comp_verts[mc]:
                            if x in used:
                                continue
                            for u1, u2 in pairs:
                                for e1 in (u1, (-u1) % p):
                                    for e2 in (u2, (-u2) % p):
                                        sq = (x, (x + e1) % p, (x + e2) % p, (x + e1 + e2) % p)
                                        if len(set(sq)) == 4 and not any(v in used for v in sq):
                                            if any(comp[v] in hit for v in sq):
                                                found_sq = sq
                                                break
                                    if found_sq:
                                        break
                                if found_sq:
                                    break
                            if found_sq:
                                break
                        if not found_sq:
                            stuck = True
                            break
                        used.update(found_sq)
                        for v in found_sq:
                            cv = comp[v]
                            if cv in missed:
                                missed.remove(cv)
                                hit.add(cv)
                    if not stuck and len(used) - 1 <= max_n2:
                        found = True
                        max_ratio = max(max_ratio, (len(used) - 1) / max_n2)
                        break
                if found:
                    break
            if found:
                break
        assert found, (p, r)
        ok += 1
    print(f"q = {q}, p < {limit}: hybrid K(k) + patch squares {ok}/{tot}, max n_2/bound = {max_ratio:.4f}")


def main():
    sys.setrecursionlimit(100000)
    if len(sys.argv) == 2 and sys.argv[1] == "classes":
        classes_mode()
    elif len(sys.argv) == 2 and sys.argv[1] == "balance":
        balance_mode()
    elif len(sys.argv) == 2 and sys.argv[1] == "four_cycles":
        four_cycles_mode()
    elif len(sys.argv) == 2 and sys.argv[1] == "staircase":
        staircase_mode()
    elif len(sys.argv) == 2 and sys.argv[1] == "hybrid":
        hybrid_mode()
    elif len(sys.argv) == 5 and sys.argv[1] in ("web", "tree", "forward"):
        q, lo, hi = (int(x) for x in sys.argv[2:])
        {"web": web_mode, "tree": tree_mode, "forward": forward_mode}[sys.argv[1]](q, lo, hi)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
