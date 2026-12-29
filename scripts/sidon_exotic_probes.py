"""Test exotic mixed-prime ansatzes in (Z/2)^{2m} x (Z/3)^{2m} and GR(25, m) purification.

Part 1: In (Z/2)^{2m} x (Z/3)^{2m} = F_{2^m}^2 x F_{3^m}^2 (order 36^m, sqrt = 6^m),
test coupled APN/planar sign-action sets {(a, f2(a, b), b, sigma(a) * b^2)} where
sigma : F_{2^m} -> {+1, -1} subset F_{3^m}^* (trace character, bent function, random sign)
and f2(a, b) couples a^3 with a switch depending on b (Legendre symbol, nonzero indicator, etc.).

Part 2: In GR(25, m) = W_2(F_{5^m}), compute the EXACT maximum Sidon subset of the
half Teichmuller set tau(H) for m = 2 (13 elements) and strong multi-start local search +
algebraic slices (squares, cubes, 4th powers, trace=0, norm=1, cosets) for m = 2, 3.

Use: python scripts/sidon_exotic_probes.py
"""
import itertools
import random


def make_gf2(deg, mod):
    n = 1 << deg
    mod_int = sum((c & 1) << i for i, c in enumerate(mod))

    def mul(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & n:
                a ^= mod_int | n
        return res

    def pow_(a, e):
        res = 1
        while e:
            if e & 1:
                res = mul(res, a)
            a = mul(a, a)
            e >>= 1
        return res

    def trace(a):
        res = 0
        x = a
        for _ in range(deg):
            res ^= x
            x = mul(x, x)
        return res

    return n, mul, pow_, trace


def make_gfp(p, deg, mod):
    els = list(itertools.product(range(p), repeat=deg))
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)

    def add_t(a, b):
        return tuple((x + y) % p for x, y in zip(a, b))

    def sub_t(a, b):
        return tuple((x - y) % p for x, y in zip(a, b))

    def mul_t(a, b):
        r = [0] * (2 * deg - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
        for d in range(2 * deg - 2, deg - 1, -1):
            c = r[d]
            r[d] = 0
            for i in range(deg):
                r[d - deg + i] = (r[d - deg + i] - c * mod[i]) % p
        return tuple(r[:deg])

    add_tab = [[idx[add_t(els[i], els[j])] for j in range(n)] for i in range(n)]
    neg_tab = [idx[tuple((-x) % p for x in els[i])] for i in range(n)]
    mul_tab = [[idx[mul_t(els[i], els[j])] for j in range(n)] for i in range(n)]

    def pow_i(a, e):
        res = idx[tuple([1] + [0] * (deg - 1))]
        while e:
            if e & 1:
                res = mul_tab[res][a]
            a = mul_tab[a][a]
            e >>= 1
        return res

    return n, els, add_tab, neg_tab, mul_tab, pow_i


def count_collisions_mixed(pts, q2, add3):
    """Count colliding pairs of unordered pairs {p1, p2} != {p3, p4} in (F_{q2}^2) x (F_{q3}^2)."""
    sums = {}
    for i in range(len(pts)):
        a1, c1, b1, d1 = pts[i]
        for j in range(i, len(pts)):
            a2, c2, b2, d2 = pts[j]
            s = (a1 ^ a2, c1 ^ c2, add3[b1][b2], add3[d1][d2])
            if s in sums:
                sums[s].append((i, j))
            else:
                sums[s] = [(i, j)]
    # In Babai-Sos, two doubles (i, i) and (j, j) are allowed.
    bad_classes = 0
    bad_quads = 0
    for L in sums.values():
        if len(L) <= 1:
            continue
        non_dbl = [p for p in L if p[0] != p[1]]
        dbl = [p for p in L if p[0] == p[1]]
        # Collision if >= 2 non-doubles, or >= 1 non-double and >= 1 double
        q_cnt = len(non_dbl) * (len(non_dbl) - 1) // 2 + len(non_dbl) * len(dbl)
        if q_cnt > 0:
            bad_classes += 1
            bad_quads += q_cnt
    return bad_classes, bad_quads


def greedy_sidon_mixed(pts, add3, reps=30, seed=0):
    rng = random.Random(seed)
    n = len(pts)
    sums = {}
    for i in range(n):
        a1, c1, b1, d1 = pts[i]
        for j in range(i, n):
            a2, c2, b2, d2 = pts[j]
            s = (a1 ^ a2, c1 ^ c2, add3[b1][b2], add3[d1][d2])
            sums.setdefault(s, []).append((i, j))
    # Build incident bad classes per element
    inc = [[] for _ in range(n)]
    for L in sums.values():
        non_dbl = [p for p in L if p[0] != p[1]]
        dbl = [p for p in L if p[0] == p[1]]
        if len(non_dbl) * (len(non_dbl) - 1) // 2 + len(non_dbl) * len(dbl) > 0:
            for (i, j) in L:
                inc[i].append((non_dbl, dbl))
                if i != j:
                    inc[j].append((non_dbl, dbl))
    best = 0
    for _ in range(reps):
        order = list(range(n))
        rng.shuffle(order)
        in_s = [False] * n
        cnt = 0
        for x in order:
            in_s[x] = True
            ok = True
            for non_dbl, dbl in inc[x]:
                nd = sum(1 for (i, j) in non_dbl if in_s[i] and in_s[j])
                if nd >= 2:
                    ok = False
                    break
                if nd == 1 and any(in_s[i] for (i, _) in dbl):
                    ok = False
                    break
            if ok:
                cnt += 1
            else:
                in_s[x] = False
        if cnt > best:
            best = cnt
    return best


def test_mixed_sign_action(m, mod2, mod3):
    q2, mul2, pow2, tr2 = make_gf2(m, mod2)
    q3, els3, add3, neg3, mul3, pow3 = make_gfp(3, m, mod3)
    one3 = 1 if m == 1 else next(i for i, e in enumerate(els3) if e == tuple([1] + [0] * (m - 1)))
    mone3 = neg3[one3]
    # Legendre symbol on F_{3^m}: +1 for squares, -1 for nonsquares, 0 for 0
    is_sq = [False] * q3
    for y in range(q3):
        is_sq[mul3[y][y]] = True
    leg3 = [0 if y == 0 else (1 if is_sq[y] else 0) for y in range(q3)]  # binary bit

    print(f"=== Mixed sign-action m={m}: F_{q2}^2 x F_{q3}^2 (n={q2*q2*q3*q3}, sqrt={q2*q3}) ===")
    rng = random.Random(7)

    # 1. Baseline: (a, a^3, b, b^2)
    base = [(a, pow2(a, 3), b, mul3[b][b]) for a in range(q2) for b in range(q3)]
    bc, bq = count_collisions_mixed(base, q2, add3)
    gs = greedy_sidon_mixed(base, add3, reps=25)
    print(f"  baseline (a, a^3, b, b^2):          bad_classes={bc:4d}, bad_quads={bq:5d}, greedy={gs}")

    # 2. Sign-action on 3-part only: (a, a^3, b, sigma(a)*b^2) with sigma = (-1)^tr(a)
    pts_tr = [(a, pow2(a, 3), b, (mul3[b][b] if tr2(a) == 0 else neg3[mul3[b][b]]))
              for a in range(q2) for b in range(q3)]
    bc, bq = count_collisions_mixed(pts_tr, q2, add3)
    gs = greedy_sidon_mixed(pts_tr, add3, reps=25)
    print(f"  trace sign (a, a^3, b, +-b^2):      bad_classes={bc:4d}, bad_quads={bq:5d}, greedy={gs}")

    # 3. Coupled both ways: (a, a^3 + leg(b), b, (-1)^tr(a) * b^2)
    pts_cpl = [(a, pow2(a, 3) ^ leg3[b], b, (mul3[b][b] if tr2(a) == 0 else neg3[mul3[b][b]]))
               for a in range(q2) for b in range(q3)]
    bc, bq = count_collisions_mixed(pts_cpl, q2, add3)
    gs = greedy_sidon_mixed(pts_cpl, add3, reps=25)
    print(f"  coupled tr + leg (scalar 1):        bad_classes={bc:4d}, bad_quads={bq:5d}, greedy={gs}")

    # 4. Random sign functions sigma(a) in {+-1}, tau(b) in F_{q2}
    best_r = (10**9, 0, 0)
    for _ in range(30):
        sig = [rng.choice([0, 1]) for _ in range(q2)]
        tau = [rng.randrange(q2) for _ in range(q3)]
        pts_r = [(a, pow2(a, 3) ^ tau[b], b, (mul3[b][b] if sig[a] == 0 else neg3[mul3[b][b]]))
                 for a in range(q2) for b in range(q3)]
        bc, bq = count_collisions_mixed(pts_r, q2, add3)
        if bq < best_r[0]:
            best_r = (bq, bc, greedy_sidon_mixed(pts_r, add3, reps=15))
    print(f"  best of 30 random (sig, tau):       bad_classes={best_r[1]:4d}, bad_quads={best_r[0]:5d}, greedy={best_r[2]}")

    # 5. Fully random coupled f2(a,b), f3(a,b) (size sqrt(n)) for baseline comparison
    best_f = (10**9, 0, 0)
    for _ in range(10):
        pts_f = [(a, rng.randrange(q2), b, rng.randrange(q3)) for a in range(q2) for b in range(q3)]
        bc, bq = count_collisions_mixed(pts_f, q2, add3)
        if bq < best_f[0]:
            best_f = (bq, bc, greedy_sidon_mixed(pts_f, add3, reps=15))
    print(f"  best of 10 random graphs (a,b)->(): bad_classes={best_f[1]:4d}, bad_quads={best_f[0]:5d}, greedy={best_f[2]}")


def test_gr25_purification(m, mod):
    p = 5
    n, els, add, neg, mul, pow_i = make_gfp(p, m, mod)

    def sc(c, a):
        r = 0
        for _ in range(c % p):
            r = add[r][a]
        return r

    def carry(a, b):
        # C(a, b) = -(a^4 b + 2 a^3 b^2 + 2 a^2 b^3 + a b^4)
        a2, b2 = mul[a][a], mul[b][b]
        a3, b3 = mul[a2][a], mul[b2][b]
        a4, b4 = mul[a3][a], mul[b3][b]
        t1 = add[mul[a4][b]][sc(2, mul[a3][b2])]
        t2 = add[sc(2, mul[a2][b3])][mul[a][b4]]
        return neg[add[t1][t2]]

    # Half set H: one of each {x, -x}, plus 0
    half = [i for i, e in enumerate(els) if all(c == 0 for c in e) or next(c for c in reversed(e) if c) <= 2]
    hn = len(half)

    # Collision hyperedges inside half set H (Babai-Sos)
    sums = {}
    for ii in range(hn):
        a = half[ii]
        for jj in range(ii, hn):
            b = half[jj]
            s = (add[a][b], carry(a, b))
            sums.setdefault(s, []).append((ii, jj))
    coll = []
    for L in sums.values():
        non_dbl = [pr for pr in L if pr[0] != pr[1]]
        dbl = [pr for pr in L if pr[0] == pr[1]]
        if len(non_dbl) * (len(non_dbl) - 1) // 2 + len(non_dbl) * len(dbl) > 0:
            coll.append((non_dbl, dbl))

    inc = [[] for _ in range(hn)]
    for ci, (nd, db) in enumerate(coll):
        for (i, j) in nd:
            inc[i].append(ci)
            inc[j].append(ci)
        for (i, _) in db:
            inc[i].append(ci)

    def is_sidon_sub(subset_indices):
        S = set(subset_indices)
        for nd, db in coll:
            nd_cnt = sum(1 for (i, j) in nd if i in S and j in S)
            if nd_cnt >= 2:
                return False
            if nd_cnt == 1 and any(i in S for (i, _) in db):
                return False
        return True

    def count_bad_sub(subset_indices):
        S = set(subset_indices)
        bad = 0
        for nd, db in coll:
            nd_cnt = sum(1 for (i, j) in nd if i in S and j in S)
            db_cnt = sum(1 for (i, _) in db if i in S)
            bad += nd_cnt * (nd_cnt - 1) // 2 + nd_cnt * db_cnt
        return bad

    print(f"=== GR(25, {m}): |H|={hn}, bad_classes={len(coll)}, sqrt={n} ===")

    if hn <= 15:
        # Exact maximum via backtracking
        best = [0]
        def bt(idx, chosen):
            if len(chosen) + (hn - idx) <= best[0]:
                return
            if idx == hn:
                best[0] = len(chosen)
                return
            # Try adding idx
            chosen.append(idx)
            ok = True
            S = set(chosen)
            for ci in inc[idx]:
                nd, db = coll[ci]
                nd_cnt = sum(1 for (i, j) in nd if i in S and j in S)
                if nd_cnt >= 2 or (nd_cnt == 1 and any(i in S for (i, _) in db)):
                    ok = False
                    break
            if ok:
                bt(idx + 1, chosen)
            chosen.pop()
            bt(idx + 1, chosen)
        bt(0, [])
        print(f"  EXACT max Sidon subset of tau(H): {best[0]} / {n} ({best[0]/n:.3f} sqrt(n))")
    else:
        # Strong greedy + swap local search
        rng = random.Random(123)
        best = 0
        for rep in range(150):
            order = list(range(hn))
            rng.shuffle(order)
            in_s = [False] * hn
            S = []
            for x in order:
                in_s[x] = True
                ok = True
                for ci in inc[x]:
                    nd, db = coll[ci]
                    nd_cnt = sum(1 for (i, j) in nd if in_s[i] and in_s[j])
                    if nd_cnt >= 2 or (nd_cnt == 1 and any(in_s[i] for (i, _) in db)):
                        ok = False
                        break
                if ok:
                    S.append(x)
                else:
                    in_s[x] = False
            if len(S) > best:
                best = len(S)
        print(f"  150-restart greedy max in tau(H): {best} / {n} ({best/n:.3f} sqrt(n))")

    # Test algebraic slices of H (trace=0, multiplicative subgroups mod +-1, squares, etc.)
    one = next(i for i, e in enumerate(els) if e == tuple([1] + [0] * (m - 1)))
    # Squares in F_{5^m} restricted to H (note -1 is a square iff 4 | (5^m - 1), which always holds)
    sq_set = set(mul[x][x] for x in range(n))
    sq_H = [ii for ii, a in enumerate(half) if a in sq_set]
    print(f"  slice squares in H: |S|={len(sq_H)}, bad_quads={count_bad_sub(sq_H)}")

    # 4th powers in F_{5^m} (plus 0) restricted to H
    p4_set = set(pow_i(x, 4) for x in range(n))
    p4_H = [ii for ii, a in enumerate(half) if a in p4_set]
    print(f"  slice 4th powers in H: |S|={len(p4_H)}, bad_quads={count_bad_sub(p4_H)}")

    # 8th powers
    p8_set = set(pow_i(x, 8) for x in range(n))
    p8_H = [ii for ii, a in enumerate(half) if a in p8_set]
    print(f"  slice 8th powers in H: |S|={len(p8_H)}, bad_quads={count_bad_sub(p8_H)}")

    # Trace-0 elements in H (linear hyperplane)
    def trace5(a):
        r = 0
        x = a
        for _ in range(m):
            r = add[r][x]
            x = pow_i(x, 5)
        return r
    tr0_H = [ii for ii, a in enumerate(half) if trace5(a) == 0]
    print(f"  slice trace=0 in H: |S|={len(tr0_H)}, bad_quads={count_bad_sub(tr0_H)}")

    # Multiplicative order-d subgroups for small divisors of (n-1)/2
    order = (n - 1)
    half_idx = {a: ii for ii, a in enumerate(half)}
    for div in [2, 3, 4, 6, 8, 12, 16, 31]:
        if order % div == 0:
            sub_g = set(pow_i(x, div) for x in range(1, n))
            sub_H = [ii for ii, a in enumerate(half) if a in sub_g]
            if len(sub_H) >= 3:
                print(f"  slice index-{div} subgroup (no 0): |S|={len(sub_H)}, bad_quads={count_bad_sub(sub_H)}")


if __name__ == "__main__":
    test_mixed_sign_action(1, [1], [1])
    test_mixed_sign_action(2, [1, 1], [2, 1])  # x^2+x+1 over F_2, x^2+x+2 over F_3
    print()
    test_gr25_purification(2, [2, 1])
    test_gr25_purification(3, [1, 1, 0])
