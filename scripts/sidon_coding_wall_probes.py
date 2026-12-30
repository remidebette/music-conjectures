"""Coding-theory / inverse-map / multi-coset Teichmuller probes on the two cube-root walls:

1. W_2(F_q) x F_q = (Z/4)^k x (Z/2)^k  (order q^3, cube root q, sqrt q^(3/2)):
   - Multi-copy Teichmuller unions: {(t, alpha*t^d), t^e} for 2..4 copies (alpha, beta)
   - Inverse / Kloosterman / Gold / Kasami sections on F_h x F_q and F_q x F_h
   - Cyclic Z_4-subcode / Hensel-lifted parity-check sets {(tau(t) + 2*tau(u), t)}
   - Note: q * |U| with |U| >= 2 beating q is easy for fixed c; the real test is whether
     bad_quads = 0 (or E / q^3 -> 0) as q = 4 -> 8 -> 16 -> 32!
2. W_3(F_q) = (Z/8)^k  (order q^3, cube root q, sqrt q^(3/2)):
   - Inverse/rational sections (a, b, phi(a, b)) with phi using a^-1, (a+b)^-1, etc.
   - Multi-shift Teichmuller unions: U_{c in C} (tau(t) + 2*tau(c*t) + 4*tau(t^d))
   - Multiplicative coset unions of tau(t) + 2*tau(f(t))

Use: python scripts/sidon_coding_wall_probes.py
"""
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

    def inv(a):
        return 0 if a == 0 else pow_(a, q - 2)

    return q, mul, pow_, inv


def w2_add(p, r, mul):
    return (p[0] ^ r[0], p[1] ^ r[1] ^ mul(p[0], r[0]))


def w3_add(p, r, mul, pow_):
    a0, a1, a2 = p
    b0, b1, b2 = r
    ab = mul(a0, b0)
    return (a0 ^ b0, a1 ^ b1 ^ ab, a2 ^ b2 ^ mul(a1, b1) ^ mul(ab, a1 ^ b1) ^ mul(ab, pow_(a0 ^ b0, 2)))


def bad_quads(pts, add_fn):
    sums = {}
    n = len(pts)
    for i in range(n):
        pi = pts[i]
        for j in range(i, n):
            s = add_fn(pi, pts[j])
            sums.setdefault(s, []).append((i, j))
    bq = 0
    for L in sums.values():
        if len(L) > 1:
            nd = sum(1 for a, b in L if a != b)
            db = len(L) - nd
            bq += nd * (nd - 1) // 2 + nd * db
    return bq


def test_w2f(deg, mod):
    q, mul, pow_, inv = make_gf2(deg, mod)
    add = lambda p, r: (w2_add(p[0], r[0], mul), p[1] ^ r[1])
    print(f"=== W_2(F_{q}) x F_{q} (n={q**3}, cube_root={q}) ===")

    # 1. Inverse/Kloosterman on F_q^* with a second bit/element (e.g. pairs of copies)
    # Single copy {(tau(t) + 2*f(t), g(t))} is always Sidon if f=0; test 2-copy:
    # Copy 1: ((t, 0), 0); Copy 2: ((t, a*t^d), b*t^e + c)
    best_2copy = (10**9, None)
    for d in [0, 1, 2, 3, q - 2]:
        for e in [1, 3, q - 2]:
            for a in [0, 1, 2]:
                if a >= q:
                    continue
                for b in [1, 2]:
                    if b >= q:
                        continue
                    for c in [0, 1]:
                        pts = [((t, 0), 0) for t in range(q)] + [((t, mul(a, pow_(t, d)) if t else 0), mul(b, pow_(t, e) if t else 0) ^ c) for t in range(q)]
                        # Ensure distinct
                        if len(set(pts)) != 2 * q:
                            continue
                        bq = bad_quads(pts, add)
                        if bq < best_2copy[0]:
                            best_2copy = (bq, (d, e, a, b, c))
    print(f"  2-copy Teichmuller (2q={2*q}): min bad_quads={best_2copy[0]} at (d,e,a,b,c)={best_2copy[1]}")

    # 2. Preparata/Goethals-inspired: ((t, inv(t)), t^3) is size q (Sidon).
    # Test adding ((u, v), w) = ((t, t*s), s) for s in a small set S_0 of size 2..4!
    for s_sz in [2, 3, 4]:
        if s_sz > q:
            break
        # Check ALL/random subsets S_0 of F_q of size s_sz
        rng = random.Random(1)
        best_s0 = (10**9, None)
        for _ in range(30):
            S0 = rng.sample(range(q), s_sz)
            pts = [((t, mul(t, s)), s) for t in range(q) for s in S0]
            bq = bad_quads(pts, add)
            if bq < best_s0[0]:
                best_s0 = (bq, S0)
        # Also test ((t, inv(t)*s), s)
        best_inv = (10**9, None)
        for _ in range(30):
            S0 = rng.sample(range(q), s_sz)
            pts = [((t, mul(inv(t), s)), s) for t in range(q) for s in S0]
            bq = bad_quads(pts, add)
            if bq < best_inv[0]:
                best_inv = (bq, S0)
        print(f"  {s_sz}-sheet (|S|={s_sz*q}): (t, t*s, s) min_bq={best_s0[0]}, (t, s/t, s) min_bq={best_inv[0]}")

    # 3. Direct non-linear check: S = {((t, s*t^3), t + s)} for s in S_0
    for s_sz in [2, 3]:
        rng = random.Random(2)
        best_g = (10**9, None)
        for _ in range(30):
            S0 = rng.sample(range(q), s_sz)
            pts = [((t, mul(s, pow_(t, 3) if t else 0)), t ^ s) for t in range(q) for s in S0]
            bq = bad_quads(pts, add)
            if bq < best_g[0]:
                best_g = (bq, S0)
        print(f"  {s_sz}-sheet (t, s*t^3, t+s) (|S|={s_sz*q}): min_bq={best_g[0]}")


def test_w3(deg, mod):
    q, mul, pow_, inv = make_gf2(deg, mod)
    add = lambda p, r: w3_add(p, r, mul, pow_)
    print(f"=== W_3(F_{q}) = (Z/8)^{deg} (n={q**3}, cube_root={q}) ===")

    # 1. Inverse/rational sections on F_q^2 (|S| = q^2 = n^(2/3)) — check E / q^5!
    # Wait: random set of size q^2 in q^3 has E ~ (q^2)^4 / (8*q^3) = q^5 / 8.
    rng = random.Random(3)
    pts_inv = {
        "a^-1*b": lambda a, b: mul(inv(a), b),
        "(a+b)^-1": lambda a, b: inv(a ^ b),
        "a^-1+b^-1": lambda a, b: inv(a) ^ inv(b),
        "a^3*b^-1": lambda a, b: mul(pow_(a, 3) if a else 0, inv(b)),
        "a*b^2+a^2*b": lambda a, b: mul(a, mul(b, b)) ^ mul(mul(a, a), b),
        "a^3+b^3": lambda a, b: (pow_(a, 3) if a else 0) ^ (pow_(b, 3) if b else 0),
    }
    for name, fn in pts_inv.items():
        pts = [(a, b, fn(a, b)) for a in range(q) for b in range(q)]
        bq = bad_quads(pts, add)
        print(f"  section {name:12s} (|S|={q*q}): bq={bq:7d}, E/q^5={bq/(q**5):.4f}")

    # 2. Multi-sheet Teichmuller: {(t, s, f(t, s))} for |S_0| = 2, 3, 4 (size |S_0| * q)
    # Note: for |S_0| = 1, (t, s0, 0) is a translate of tau(F_q), so bq = 0!
    # For |S_0| = 2, 3, can we find S_0 = {s1, s2, ...} with bq = 0 using inverse/cubic phi?
    for s_sz in [2, 3, 4]:
        if s_sz > q:
            break
        for name, fn in [("0", lambda t, s: 0), ("t*s", lambda t, s: mul(t, s)),
                         ("s/t", lambda t, s: mul(s, inv(t))), ("t^3+s", lambda t, s: (pow_(t, 3) if t else 0) ^ s),
                         ("s^2*t", lambda t, s: mul(mul(s, s), t))]:
            best = (10**9, None)
            for _ in range(25):
                S0 = rng.sample(range(q), s_sz)
                pts = [(t, s, fn(t, s)) for t in range(q) for s in S0]
                bq = bad_quads(pts, add)
                if bq < best[0]:
                    best = (bq, S0)
            if best[0] <= 2 * q or name in ("t*s", "s/t"):
                print(f"  {s_sz}-sheet (t, s, {name:5s}) (|S|={s_sz*q:3d}): min_bq={best[0]:5d} (S0={best[1]})")

    # 3. Translated Teichmuller: T union (T + (0, u, v)) — check if ANY (u, v) gives bq = 0!
    T = [(t, 0, 0) for t in range(q)]
    zeros = 0
    min_tr = 10**9
    for u in range(1, q):
        for v in range(min(q, 4)):
            pts = T + [add((t, 0, 0), (0, u, v)) for t in range(q)]
            bq = bad_quads(pts, add)
            if bq == 0:
                zeros += 1
            if bq < min_tr:
                min_tr = bq
    print(f"  T union (T + (0,u,v)): zeros={zeros}, min_bq={min_tr} (out of {q-1}*{min(q,4)})")


if __name__ == "__main__":
    for deg, mod in [(3, [1, 1, 0]), (4, [1, 1, 0, 0])]:
        test_w2f(deg, mod)
        test_w3(deg, mod)
        print()
