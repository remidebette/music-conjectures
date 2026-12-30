"""Test Hermitian and subfield subsets of size q^(3/2) = sqrt(n) on the two cube-root walls:

1. G = W_2(F_q) x F_q = (Z/4)^k x (Z/2)^k  (order n = q^3, sqrt(n) = q^(3/2), n^(1/3) = q)
   Points: (<x, g(x, y)>, y) for (x, y) in U subset F_q^2.
2. G = W_3(F_q) = (Z/8)^k  (order n = q^3, sqrt(n) = q^(3/2), n^(1/3) = q)
   Points: (a, b, phi(a, b)) for (a, b) in U subset F_q^2.

Note: In G of order q^3, a subset U of size M = q^(3/2) has random additive energy E ~ M^4 / n = q^3.
Beating the cube root q = n^(1/3) by alteration requires E << q^(3 - eps).

Use: python scripts/sidon_walls_hermitian.py
"""
import math
import random


def make_gf2(deg, mod):
    q = 1 << deg
    mod_int = sum((c & 1) << i for i, c in enumerate(mod))

    def mul(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= mod_int | q
        return res

    def pow_(a, e):
        res = 1
        while e:
            if e & 1:
                res = mul(res, a)
            a = mul(a, a)
            e >>= 1
        return res

    return q, mul, pow_


def w2_add(p, q_pt, mul):
    (a0, a1), (b0, b1) = p, q_pt
    return (a0 ^ b0, a1 ^ b1 ^ mul(a0, b0))


def w3_add(p, q_pt, mul, pow_):
    a0, a1, a2 = p
    b0, b1, b2 = q_pt
    ab = mul(a0, b0)
    c0 = a0 ^ b0
    c1 = a1 ^ b1 ^ ab
    c2 = a2 ^ b2 ^ mul(a1, b1) ^ mul(ab, a1 ^ b1) ^ mul(ab, pow_(a0 ^ b0, 2))
    return (c0, c1, c2)


def verify_w3_group(q, mul, pow_):
    # Spot check associativity and 8*x = 0 on random triples
    rng = random.Random(0)
    for _ in range(50):
        a = (rng.randrange(q), rng.randrange(q), rng.randrange(q))
        b = (rng.randrange(q), rng.randrange(q), rng.randrange(q))
        c = (rng.randrange(q), rng.randrange(q), rng.randrange(q))
        assert w3_add(w3_add(a, b, mul, pow_), c, mul, pow_) == w3_add(a, w3_add(b, c, mul, pow_), mul, pow_)
        assert w3_add(a, b, mul, pow_) == w3_add(b, a, mul, pow_)
        x = a
        for _ in range(3):
            x = w3_add(x, x, mul, pow_)
        assert x == (0, 0, 0)


def collision_stats(pts, add_fn, greedy_reps=15, seed=0):
    """Return (bad_quads, bad_classes, greedy_size) for Babai-Sos Sidon."""
    n = len(pts)
    sums = {}
    for i in range(n):
        pi = pts[i]
        for j in range(i, n):
            s = add_fn(pi, pts[j])
            sums.setdefault(s, []).append((i, j))
    bad_quads = 0
    bad_classes = 0
    bad_list = []
    for L in sums.values():
        if len(L) <= 1:
            continue
        nd = [pr for pr in L if pr[0] != pr[1]]
        db = [pr for pr in L if pr[0] == pr[1]]
        qc = len(nd) * (len(nd) - 1) // 2 + len(nd) * len(db)
        if qc > 0:
            bad_classes += 1
            bad_quads += qc
            bad_list.append((nd, db))
    if greedy_reps == 0:
        return bad_quads, bad_classes, -1
    inc = [[] for _ in range(n)]
    for ci, (nd, db) in enumerate(bad_list):
        for (i, j) in nd:
            inc[i].append(ci)
            inc[j].append(ci)
        for (i, _) in db:
            inc[i].append(ci)
    rng = random.Random(seed)
    best = 0
    for _ in range(greedy_reps):
        order = list(range(n))
        rng.shuffle(order)
        in_s = [False] * n
        cnt = 0
        for x in order:
            in_s[x] = True
            ok = True
            for ci in inc[x]:
                nd, db = bad_list[ci]
                nd_c = sum(1 for (i, j) in nd if in_s[i] and in_s[j])
                if nd_c >= 2 or (nd_c == 1 and any(in_s[i] for (i, _) in db)):
                    ok = False
                    break
            if ok:
                cnt += 1
            else:
                in_s[x] = False
        if cnt > best:
            best = cnt
    return bad_quads, bad_classes, best


def run_for_field(deg, mod):
    assert deg % 2 == 0
    t = deg // 2
    h = 1 << t
    q, mul, pow_ = make_gf2(deg, mod)
    verify_w3_group(q, mul, pow_)
    sig = [pow_(x, h) for x in range(q)]
    Fh = [x for x in range(q) if sig[x] == x]
    assert len(Fh) == h

    # Subsets U of F_q^2 of size q^(3/2) = h^3
    U_herm = [(x, y) for x in range(q) for y in range(q) if (x ^ sig[x]) == mul(y, sig[y])]
    U_sub1 = [(x, y) for x in Fh for y in range(q)]
    U_sub2 = [(x, y) for x in range(q) for y in Fh]
    assert len(U_herm) == h ** 3
    # For q = 64, only count collisions on a representative set (h^3 = 512, 512^2/2 = 131k pairs -> ~0.3s each)
    reps = 15 if q <= 16 else 4

    w2f_add = lambda p, r: (w2_add(p[0], r[0], mul), p[1] ^ r[1])
    w3_add_fn = lambda p, r: w3_add(p, r, mul, pow_)

    funcs = {
        "0": lambda x, y: 0,
        "xy": lambda x, y: mul(x, y),
        "x*sig(y)": lambda x, y: mul(x, sig[y]),
        "sig(x)*y": lambda x, y: mul(sig[x], y),
        "y^3": lambda x, y: pow_(y, 3),
        "x^3": lambda x, y: pow_(x, 3),
        "x*y+y^3": lambda x, y: mul(x, y) ^ pow_(y, 3),
        "x^2*y": lambda x, y: mul(mul(x, x), y),
    }

    print(f"=== q = {q} (h = {h}, n = q^3 = {q**3}, sqrt = {h**3}, cube_root = {q}) ===")
    for uname, U in [("Hermitian", U_herm), ("Fh x Fq", U_sub1), ("Fq x Fh", U_sub2)]:
        print(f"  -- U = {uname} (|U|={len(U)}) in W_2(F_q) x F_q --")
        for fname, fn in funcs.items():
            pts = [((x, fn(x, y)), y) for x, y in U]
            bq, bc, gs = collision_stats(pts, w2f_add, greedy_reps=reps)
            ratio_q3 = bq / (q ** 3)
            print(f"    g={fname:10s}: bad_quads={bq:7d} (E/q^3={ratio_q3:6.3f}), classes={bc:6d}, greedy={gs:3d} (gs/q={gs/q:.2f})")
        print(f"  -- U = {uname} (|U|={len(U)}) in W_3(F_q) --")
        for fname, fn in funcs.items():
            pts = [(x, y, fn(x, y)) for x, y in U]
            bq, bc, gs = collision_stats(pts, w3_add_fn, greedy_reps=reps)
            ratio_q3 = bq / (q ** 3)
            print(f"    phi={fname:8s}: bad_quads={bq:7d} (E/q^3={ratio_q3:6.3f}), classes={bc:6d}, greedy={gs:3d} (gs/q={gs/q:.2f})")


if __name__ == "__main__":
    run_for_field(2, [1, 1])        # q = 4
    run_for_field(4, [1, 1, 0, 0])  # q = 16
