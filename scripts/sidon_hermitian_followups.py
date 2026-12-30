"""Test two follow-ups to SidonHermitian:

1. Multi-sheet Hermitian curve in AG(2, h) (h = r^2, r = 2^t):
   U_C = {(u, v) in F_h^2 : u + u^r + v^(r+1) in C} for subsets C subset F_r.
   Count non-vertical bad 4-tuples as a function of |C| = 2, 3, ... (does |C| = 2 keep few?).
2. Characteristic-3 analogue in W_2(F_q) x F_q^2 (q = h^2, h = 3^s, n = q^4 = (Z/9)^{2s} x (Z/3)^{4s}):
   For p = 3, the Witt carry is C(a, b) = -a b (a + b).
   Test whether a norm-section-like map (g, h) = (x * y, y * sigma(y) + c * x * sigma(y))
   (or a slight variant with sign/power) has all bad 4-tuples on x = 0 (or in a small set)!

Use: python scripts/sidon_hermitian_followups.py
"""
import itertools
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


def test_multisheet(t, mod):
    deg = 2 * t
    r = 1 << t
    h, mul, pow_ = make_gf2(deg, mod)
    Fr = [x for x in range(h) if pow_(x, r) == x]
    print(f"=== Multi-sheet Hermitian in AG(2, {h}) (r={r}) ===")
    for k in [1, 2, 3]:
        if k > len(Fr):
            break
        best = None
        for C in itertools.combinations(Fr, k):
            Cset = set(C)
            U = [(u, v) for u in range(h) for v in range(h) if (pow_(u, r) ^ u ^ pow_(v, r + 1)) in Cset]
            nv_bad = 0
            for a in range(h):
                by_b = {}
                for u, v in U:
                    by_b.setdefault(u ^ mul(a, v), []).append(v)
                for b, vs in by_b.items():
                    if len(vs) >= 4:
                        for c4 in itertools.combinations(vs, 4):
                            if (c4[0] ^ c4[1] ^ c4[2] ^ c4[3]) == 0:
                                nv_bad += 1
            if best is None or nv_bad < best[0]:
                best = (nv_bad, C, len(U))
        print(f"  |C|={k}: min non-vertical bad 4-tuples = {best[0]} (C={best[1]}, |U|={best[2]})")


def test_char3_norm_section(deg, mod):
    p = 3
    els = list(itertools.product(range(p), repeat=deg))
    idx = {e: i for i, e in enumerate(els)}
    q = len(els)
    h = 3 ** (deg // 2)

    def add_t(a, b):
        return tuple((x + y) % p for x, y in zip(a, b))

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

    add = [[idx[add_t(els[i], els[j])] for j in range(q)] for i in range(q)]
    neg = [idx[tuple((-x) % p for x in els[i])] for i in range(q)]
    mul = [[idx[mul_t(els[i], els[j])] for j in range(q)] for i in range(q)]

    def pow_(a, e):
        res = idx[tuple([1] + [0] * (deg - 1))]
        while e:
            if e & 1:
                res = mul[res][a]
            a = mul[a][a]
            e >>= 1
        return res

    sig = [pow_(x, h) for x in range(q)]

    def w3_carry(a, b):
        # -a*b*(a+b)
        return neg[mul[mul[a][b]][add[a][b]]]

    # In W_2(F_{3^m}) x F_{3^m}^2, take (x, g(x,y), y, h(x,y)) with x in half-set H!
    # Because WittThree half-set avoids x1 + x2 = 0 collisions.
    half_x = [i for i, e in enumerate(els) if all(c == 0 for c in e) or next(c for c in reversed(e) if c) == 1]
    print(f"=== Char-3 W_2(F_{q}) x F_{q}^2 (h={h}, |half_x|={len(half_x)}, sqrt={q*q}) ===")

    # Check g(x,y) = x*y, h(x,y) = y*sig(y) + c*x*sig(y) for c with c*sig(c) = 1
    one = idx[tuple([1] + [0] * (deg - 1))]
    unit_c = [c for c in range(q) if mul[c][sig[c]] == one]
    print(f"  unit_c (c*sig(c)=1): {unit_c}")
    for c in unit_c:
        # Test on all x in half_x, y in F_q: wait, for x=0, bad pairs in y are same as before!
        # So test how many pairs (x, y) in half_x x F_q collide with x1 != x3 or x1 != x4!
        # Quick probe: restrict to a random subset of size 100 if q > 9, else full
        pts = [(x, y) for x in half_x for y in range(q)]
        sums = {}
        for i in range(len(pts)):
            x1, y1 = pts[i]
            g1 = mul[x1][y1]
            h1 = add[mul[y1][sig[y1]]][mul[mul[c][x1]][sig[y1]]]
            for j in range(i, len(pts)):
                x2, y2 = pts[j]
                g2 = mul[x2][y2]
                h2 = add[mul[y2][sig[y2]]][mul[mul[c][x2]][sig[y2]]]
                s = (add[x1][x2], add[add[g1][g2]][w3_carry(x1, x2)], add[y1][y2], add[h1][h2])
                sums.setdefault(s, []).append((i, j))
        tot_bad = 0
        diff_x_bad = 0
        same_x_bad = 0
        for L in sums.values():
            nd = [pr for pr in L if pr[0] != pr[1]]
            db = [pr for pr in L if pr[0] == pr[1]]
            if len(nd) >= 2 or (len(nd) == 1 and len(db) >= 1):
                tot_bad += 1
                # Check if all pairs in L have same x-multiset
                xs = [pts[a][0] for (a, b) in nd] + [pts[b][0] for (a, b) in nd]
                if len(set(xs)) == 1:
                    same_x_bad += 1
                else:
                    diff_x_bad += 1
        print(f"  c={c}: bad_classes={tot_bad} (same_x={same_x_bad}, diff_x={diff_x_bad})")
        if tot_bad == 0:
            print(f"    EXACT SIDON SET of size {len(pts)}!!")


if __name__ == "__main__":
    test_multisheet(2, [1, 1, 0, 0])  # h = 16, r = 4
    print()
    test_char3_norm_section(2, [2, 1])  # q = 9, h = 3 (x^2 + x + 2)
