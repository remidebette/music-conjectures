"""Quick follow-up search in AG(2, 64) starting from the 256-point Hermitian set
(trying to extend and 1-swap improve beyond 256), plus direct verification of the
2*q - 1 Babai-Sos Sidon sets in W_3(F_q) = (Z/8)^d and W_2(F_q) x F_q = (Z/4)^d x (Z/2)^d.

Use: python scripts/sidon_ag2_64_sa.py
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

    return q, mul, pow_


def w2_add(p, r, mul):
    return (p[0] ^ r[0], p[1] ^ r[1] ^ mul(p[0], r[0]))


def w3_add(p, r, mul):
    a0, a1, a2 = p
    b0, b1, b2 = r
    ab = mul(a0, b0)
    u = a0 ^ b0
    return (u, a1 ^ b1 ^ ab, a2 ^ b2 ^ mul(a1, b1) ^ mul(ab, a1 ^ b1) ^ mul(ab, mul(u, u)))


def verify_two_orbits(deg, mod):
    q, mul, pow_ = make_gf2(deg, mod)
    # 1. W_3(F_q): {(t, 0, 0) : t in F_q} union {(t, 0, t^4) : t in F_q^*}
    S3 = [(t, 0, 0) for t in range(q)] + [(t, 0, pow_(t, 4)) for t in range(1, q)]
    assert len(S3) == 2 * q - 1
    sums = {}
    for i in range(len(S3)):
        for j in range(i, len(S3)):
            sums.setdefault(w3_add(S3[i], S3[j], mul), []).append((i, j))
    for L in sums.values():
        nd = [pr for pr in L if pr[0] != pr[1]]
        db = [pr for pr in L if pr[0] == pr[1]]
        assert len(nd) <= 1 and not (len(nd) == 1 and len(db) >= 1), f"W3 fail: {L}"

    # 2. W_2(F_q) x F_q: {((t, 0), 0) : t in F_q} union {((t, 0), t) : t in F_q^*}
    S2 = [((t, 0), 0) for t in range(q)] + [((t, 0), t) for t in range(1, q)]
    assert len(S2) == 2 * q - 1
    sums2 = {}
    for i in range(len(S2)):
        for j in range(i, len(S2)):
            s = (w2_add(S2[i][0], S2[j][0], mul), S2[i][1] ^ S2[j][1])
            sums2.setdefault(s, []).append((i, j))
    for L in sums2.values():
        nd = [pr for pr in L if pr[0] != pr[1]]
        db = [pr for pr in L if pr[0] == pr[1]]
        assert len(nd) <= 1 and not (len(nd) == 1 and len(db) >= 1), f"W2xF fail: {L}"
    print(f"Verified 2*q-1 = {2*q-1} Babai-Sos Sidon in BOTH W_3(F_{q}) and W_2(F_{q}) x F_{q}!")


def extend_hermitian_ag2(t, mod, rng_seed=0):
    deg = 2 * t
    r = 1 << t
    h, mul, pow_ = make_gf2(deg, mod)
    mul_tab = [[mul(a, b) for b in range(h)] for a in range(h)]
    Fr = [x for x in range(h) if pow_(x, r) == x]
    # Build Sidon set A in F_r (greedy)
    A = []
    asums = set()
    for x in Fr:
        if all((x ^ a) not in asums for a in A):
            for a in A:
                asums.add(x ^ a)
            A.append(x)
    # Build Hermitian W
    by_v = {}
    for v in range(h):
        rhs = pow_(v, r + 1)
        for u in range(h):
            if (u ^ pow_(u, r)) == rhs:
                by_v[v] = u
                break
    W = [(by_v[v] ^ a, v) for v in range(h) for a in A]
    Wset = set(W)

    lines_pts = [[[] for _ in range(h)] for _ in range(h + 1)]
    lines_sums = [[set() for _ in range(h)] for _ in range(h + 1)]

    def add_ok(u, v):
        us = lines_pts[h][v]
        if len(us) >= 3:
            ss = lines_sums[h][v]
            for u0 in us:
                if (u ^ u0) in ss:
                    return False
        for a in range(h):
            b = u ^ mul_tab[a][v]
            vs = lines_pts[a][b]
            if len(vs) >= 3:
                ss = lines_sums[a][b]
                for v0 in vs:
                    if (v ^ v0) in ss:
                        return False
        return True

    def accept(u, v):
        ss = lines_sums[h][v]
        for u0 in lines_pts[h][v]:
            ss.add(u ^ u0)
        lines_pts[h][v].append(u)
        for a in range(h):
            b = u ^ mul_tab[a][v]
            ssa = lines_sums[a][b]
            for v0 in lines_pts[a][b]:
                ssa.add(v ^ v0)
            lines_pts[a][b].append(v)

    for u, v in W:
        accept(u, v)

    # Try extending from ALL remaining points in random order
    rng = random.Random(rng_seed)
    rem = [(u, v) for u in range(h) for v in range(h) if (u, v) not in Wset]
    rng.shuffle(rem)
    added = 0
    for u, v in rem:
        if add_ok(u, v):
            accept(u, v)
            added += 1
    print(f"AG(2, {h}) extend from Hermitian {len(W)}: +{added} -> {len(W) + added} "
          f"(h^(5/4)={h**1.25:.1f}, h^(3/2)={h**1.5:.1f})")


if __name__ == "__main__":
    for deg, mod in [(3, [1, 1, 0]), (4, [1, 1, 0, 0]), (5, [1, 0, 1, 0, 0]), (6, [1, 1, 0, 0, 0, 0])]:
        verify_two_orbits(deg, mod)
    print()
    extend_hermitian_ag2(2, [1, 1, 0, 0])        # h = 16
    extend_hermitian_ag2(3, [1, 1, 0, 0, 0, 0])  # h = 64
