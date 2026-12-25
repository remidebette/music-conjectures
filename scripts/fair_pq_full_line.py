#!/usr/bin/env python3
"""Checks for the two extreme cases of the single-line problem (order pq, q >= 5):

1. Full line (m = (q - 1) / 2): every coset of <c> is K_q. Verifies that the uniform
   average over all (q - 2)! Hamiltonian paths from i to j (i != j) in K_q uses
   exact count 2 of every class c^s (1 <= s <= (q - 1) / 2). Also checks that
   alternating +/-1 dominoes with a single fixed axis +/-r^k fails even when k is
   chosen per (p, r).

2. One class on the line (m = 1): the fairness bound is (pq - 1) / 2 edges of n,
   which 2p - 1 - 2|R| beats for every q >= 5 and any R. Checks small |R| = 2
   designs in the runs construction (connectivity only).
"""

import itertools


def primes_with_q(q, limit):
    def is_prime(n):
        return n > 1 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))

    return [p for p in range(2 * q + 1, limit, 2 * q) if is_prime(p)]


def order_q_elements(p, q):
    return [r for r in range(2, p) if pow(r, q, p) == 1]


def verify_kq_average(q):
    """Check that for every d != 0 mod q, the average over all (q - 2)! Hamiltonian
    paths from 0 to d in K_q uses exactly 2 edges of each class {+/-s}.
    """
    m = (q - 1) // 2
    for d in range(1, q):
        counts = [0] * m
        others = [v for v in range(q) if v not in (0, d)]
        npaths = 0
        for perm in itertools.permutations(others):
            path = (0,) + perm + (d,)
            npaths += 1
            for a, b in zip(path, path[1:]):
                diff = (b - a) % q
                cls = min(diff, q - diff) - 1
                counts[cls] += 1
        assert all(c == 2 * npaths for c in counts), (q, d, counts, npaths)
    print(f"K_{q}: average over all {(q - 2)}! Ham paths from i to j is exact 2 per class")


def fixed_k_alternating_fails(q, limit=200):
    """Find the first (p, r) where no single fixed axis +/-r^k alternates with
    +/-1 dominoes {1,2}, ..., {p-2,p-1} to form one path.
    """
    for p in primes_with_q(q, limit):
        for r in order_q_elements(p, q):
            found = False
            for k in range(1, (q + 1) // 2):
                s = pow(r, k, p)
                for h in range(1, p):
                    adj = {x: [] for x in range(p)}
                    for j in range(1, p - 1, 2):
                        adj[j].append(j + 1)
                        adj[j + 1].append(j)
                    for i in range(1, p, 2):
                        u = (h + i * s) % p
                        v = (h + (i + 1) * s) % p
                        adj[u].append(v)
                        adj[v].append(u)
                    seen = {0}
                    stack = [0]
                    while stack:
                        v = stack.pop()
                        for w in adj[v]:
                            if w not in seen:
                                seen.add(w)
                                stack.append(w)
                    if len(seen) == p:
                        found = True
                        break
                if found:
                    break
            if not found:
                print(f"q={q}: first failure of fixed axis +/-r^k is p={p}, r={r}")
                return (p, r)
    print(f"q={q}: no failure below {limit}")
    return None


def pairing(p, U, step, hole):
    inv_step = pow(step, -1, p)
    cuts = sorted(((x - hole) * inv_step) % p for x in U | {hole})
    pairs = {}
    for i in range(len(cuts)):
        start = cuts[i]
        end = cuts[(i + 1) % len(cuts)]
        length = (end - start - 1) % p
        if length % 2 != 0:
            return None
        for j in range(1, length, 2):
            u = (hole + (start + j) * step) % p
            v = (hole + (start + j + 1) * step) % p
            pairs[u] = v
            pairs[v] = u
    return pairs


def runs_components(p, r, R, U1, U2, h1, h2):
    inv_r = pow(r, -1, p)
    p1 = pairing(p, U1, r, h1)
    if p1 is None:
        return None
    p2 = pairing(p, U2, inv_r, h2)
    if p2 is None:
        return None
    adj = {(x, lv): [] for x in range(p) for lv in range(3)}
    removed = set(R)
    for x in range(p):
        if x not in removed:
            adj[(x, 0)].append(((x + 1) % p, 0))
            adj[((x + 1) % p, 0)].append((x, 0))
        adj[(x, 1)].append((x, 2))
        adj[(x, 2)].append((x, 1))
    for x in U1:
        adj[(x, 0)].append((x, 1))
        adj[(x, 1)].append((x, 0))
    for x in U2:
        adj[(x, 0)].append((x, 2))
        adj[(x, 2)].append((x, 0))
    for u, v in p1.items():
        if u < v:
            adj[(u, 1)].append((v, 1))
            adj[(v, 1)].append((u, 1))
    for u, v in p2.items():
        if u < v:
            adj[(u, 2)].append((v, 2))
            adj[(v, 2)].append((u, 2))
    deg1 = [v for v, ns in adj.items() if len(ns) == 1]
    if len(deg1) != 2 or any(len(ns) != 2 for v, ns in adj.items() if v not in deg1):
        return None
    seen = set()
    comps = 0
    for start in adj:
        if start not in seen:
            comps += 1
            stack = [start]
            seen.add(start)
            while stack:
                v = stack.pop()
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
    return comps


def check_small_r(cases):
    for p, q in cases:
        r = order_q_elements(p, q)[0]
        found = None
        for x in range(2, p - 1):
            R = [0, x]
            U1 = {0, x}
            U2 = {1, (x + 1) % p}
            for h1 in range(p):
                if h1 in U1:
                    continue
                for h2 in range(p):
                    if h2 in U2:
                        continue
                    if runs_components(p, r, R, U1, U2, h1, h2) == 1:
                        found = (x, h1, h2)
                        break
                if found:
                    break
            if found:
                break
        assert found is not None, (p, q, r)
        print(f"m=1, |R|=2: p={p}, q={q}, r={r} -> x={found[0]}, h1={found[1]}, h2={found[2]}")


def solve_with_slide_and_flip(p, q, r, h=1, init_step=None):
    """Dominoes {1, 2}, ..., {p - 2, p - 1} (step +/-1), hole h, initial pure
    init_step-matching on Z/p \\ {h}. Greedily apply strictly component-decreasing
    moves (slide hole, then parallel square flip) using axes +/-r^1..r^{q-1}.
    """
    if init_step is None:
        init_step = r
    dom = {}
    for j in range(1, p - 1, 2):
        dom[j] = j + 1
        dom[j + 1] = j
    match = {}
    for i in range(1, p, 2):
        u = (h + i * init_step) % p
        v = (h + (i + 1) * init_step) % p
        match[u] = v
        match[v] = u
    pos_steps = [pow(r, k, p) for k in range(1, q)]
    all_steps = pos_steps + [(-s) % p for s in pos_steps]

    def count_comps():
        seen = set()
        comp_id = {}
        cid = 0
        for start in range(p):
            if start in seen:
                continue
            stack = [start]
            seen.add(start)
            comp_id[start] = cid
            while stack:
                v = stack.pop()
                for w in (match.get(v), dom.get(v)):
                    if w is not None and w not in seen:
                        seen.add(w)
                        comp_id[w] = cid
                        stack.append(w)
            cid += 1
        return cid, comp_id

    cid, comp_id = count_comps()
    slides = 0
    flips = 0
    while cid > 1:
        ch = comp_id[h]
        slid = False
        for d in all_steps:
            u = (h + d) % p
            if u in match and comp_id[u] != ch:
                v = match.pop(u)
                match.pop(v)
                match[h] = u
                match[u] = h
                h = v
                slides += 1
                cid, comp_id = count_comps()
                slid = True
                break
        if slid:
            continue
        flipped = False
        for u, v in list(match.items()):
            if u > v:
                continue
            cu = comp_id[u]
            for d in pos_steps:
                u2 = (u + d) % p
                v2 = (v + d) % p
                if u2 in match and match[u2] == v2 and u2 not in (u, v) and v2 not in (u, v):
                    if comp_id[u2] != cu:
                        match[u] = u2
                        match[u2] = u
                        match[v] = v2
                        match[v2] = v
                        flips += 1
                        cid, comp_id = count_comps()
                        flipped = True
                        break
            if flipped:
                break
        if not flipped:
            return False, cid, slides, flips
    axes = {pow(r, k, p): k for k in range(q)}
    axes.update({(-pow(r, k, p)) % p: k for k in range(q)})
    cur = h
    visited = {cur}
    prev_step = "match"
    while cur != 0:
        nxt = dom[cur] if prev_step == "match" else match[cur]
        diff = (nxt - cur) % p
        assert diff in axes
        if prev_step == "match":
            assert axes[diff] == 0
            prev_step = "dom"
        else:
            assert axes[diff] != 0
            prev_step = "match"
        assert nxt not in visited
        visited.add(nxt)
        cur = nxt
    assert len(visited) == p
    return True, 1, slides, flips


def check_slide_and_flip():
    for q, limit in [(5, 2000), (7, 2000), (11, 2000)]:
        tot = ok = ok_any_init = 0
        fails = []
        for p in primes_with_q(q, limit):
            rs = order_q_elements(p, q)
            for r in (rs if p < 250 else rs[:1]):
                tot += 1
                good, rem, sl, fl = solve_with_slide_and_flip(p, q, r, h=1)
                if good:
                    ok += 1
                    ok_any_init += 1
                else:
                    ks = [
                        k
                        for k in range(2, q)
                        if solve_with_slide_and_flip(p, q, r, h=1, init_step=pow(r, k, p))[0]
                    ]
                    fails.append((p, r, rem, ks))
                    if ks:
                        ok_any_init += 1
        print(
            f"slide+flip q={q:2d}, p<{limit}: {ok}/{tot} with init=r, "
            f"{ok_any_init}/{tot} allowing init=r^k, fails(init=r)={fails}"
        )


if __name__ == "__main__":
    verify_kq_average(5)
    verify_kq_average(7)
    fixed_k_alternating_fails(5, 200)
    fixed_k_alternating_fails(7, 200)
    check_slide_and_flip()
    check_small_r([(11, 5), (31, 5), (41, 5), (61, 5), (71, 5), (29, 7), (43, 7), (71, 7)])
