"""Verify the odd-d W_3(F_{2^d}) 2-sheet theorem:
For S = {(t, 0, 0) : t in F_q} union {(t, 1, t) : t in F_q} (q = 2^d, d odd):
  - (0, 0, 0, 0), (1, 1, 1, 1), (0, 1, 0, 1): ZERO collisions (t1+t2=t3+t4, t1*t2=t3*t4)
  - (0, 1, 1, 1): reduces to z^2 + z = 1 (or t^2 + t + 1 = 0), which has ZERO solutions for odd d!
  - (0, 0, 1, 1): reduces to t3 + t4 = 1, so restricting sheet 1 to H = {t : Tr(t) = 0} kills ALL of them!
  - (0, 0, 0, 1): for t4 in H \ {0}, reduces to
        (1 + t4) u^2 + t4^2 u + t4 = 0   AND   Tr((1 + t4 (u + t4)) / u^2) = 0.
This script checks the exact algebraic counts for d = 3, 5, 7, 9, 11 and verifies directly
in W_3(F_q) for d = 3, 5.

Use: python scripts/sidon_w3_twosheet.py
"""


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
        return pow_(a, q - 2)

    def trace(a):
        r = 0
        x = a
        for _ in range(deg):
            r ^= x
            x = mul(x, x)
        return r

    return q, mul, pow_, inv, trace


def w3_add(p, r, mul):
    a0, a1, a2 = p
    b0, b1, b2 = r
    ab = mul(a0, b0)
    u = a0 ^ b0
    return (u, a1 ^ b1 ^ ab, a2 ^ b2 ^ mul(a1, b1) ^ mul(ab, a1 ^ b1) ^ mul(ab, mul(u, u)))


def solve_quad_f2(c, mul, inv, trace, q, deg):
    """Solve z^2 + z = c in F_{2^d} (odd d): since Tr(1)=1, pick any basis or check directly."""
    if trace(c) != 0:
        return []
    # For odd d, half-trace formula: z = sum_{i=0}^{(d-1)/2} c^{2^{2i}}!
    z = 0
    x = c
    for i in range(deg):
        if i % 2 == 0:
            z ^= x
        x = mul(x, x)
    assert (mul(z, z) ^ z) == c
    return [z, z ^ 1]


def check_deg(deg, mod):
    q, mul, pow_, inv, trace = make_gf2(deg, mod)
    assert deg % 2 == 1
    assert trace(1) == 1
    # Check z^2 + z = 1 has no solution
    assert trace(1) != 0

    # H = {t : Tr(t) = 0}
    H = [t for t in range(q) if trace(t) == 0]
    assert len(H) == q // 2

    # For each t4 in H \ {0}, (0,0,0,1) reduces to:
    #   u^2 + t4 * u + (t4^2 + t4) = 0   <=>   (u/t4)^2 + (u/t4) = 1 + t4^-1
    #   AND Tr((1 + t4 * (u + t4)) / u^2) = 0.
    # Since d is odd, Tr(1) = 1, so Tr(1 + t4^-1) = 1 <=> Tr(t4^-1) = 0!
    good_H = []
    no_u_H = 0
    for t4 in H:
        if t4 == 0:
            continue
        t4_inv = inv(t4)
        c_u = 1 ^ t4_inv
        if trace(c_u) == 1:
            no_u_H += 1
            good_H.append(t4)
            continue
        zs = solve_quad_f2(c_u, mul, inv, trace, q, deg)
        has_sol = False
        for z in zs:
            u = mul(t4, z)
            assert u != 0
            prod = 1 ^ mul(t4, u ^ t4)
            c_t = mul(prod, inv(mul(u, u)))
            if trace(c_t) == 0:
                has_sol = True
                break
        if not has_sol:
            good_H.append(t4)

    # Note: no_u_H gives ~ q/4 automatically; good_H gives ~ (q/4) + (q/8)*(1/4)? Wait: let's see!
    total_auto = q + no_u_H
    total_good = q + len(good_H)
    print(f"d={deg:2d} (q={q:4d}): |H|={len(H):4d}, no_u_H={no_u_H:4d} ({no_u_H/q:.4f}*q), "
          f"good_H={len(good_H):4d} ({len(good_H)/q:.4f}*q), "
          f"total_good={total_good:4d} ({total_good/q:.4f}*q)")

    # Direct check in W_3(F_q) for small d!
    if deg <= 5:
        pts = [(t, 0, 0) for t in range(q)] + [(t, 1, t) for t in good_H]
        sums = {}
        bq = 0
        for i in range(len(pts)):
            for j in range(i, len(pts)):
                s = w3_add(pts[i], pts[j], mul)
                sums.setdefault(s, []).append((i, j))
        for L in sums.values():
            if len(L) > 1:
                nd = sum(1 for a, b in L if a != b)
                db = len(L) - nd
                bq += nd * (nd - 1) // 2 + nd * db
        assert bq == 0, f"FAILED at d={deg}: bq={bq}"
        print(f"   DIRECT CHECK in W_3(F_{q}): {len(pts)} points, 0 collisions!")


if __name__ == "__main__":
    check_deg(3, [1, 1, 0])                 # x^3 + x + 1
    check_deg(5, [1, 0, 1, 0, 0])           # x^5 + x^2 + 1
    check_deg(7, [1, 1, 0, 0, 0, 0, 0])     # x^7 + x + 1
    check_deg(9, [1, 0, 0, 0, 1, 0, 0, 0, 0])  # x^9 + x^4 + 1
    check_deg(11, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])  # x^11 + x^2 + 1
