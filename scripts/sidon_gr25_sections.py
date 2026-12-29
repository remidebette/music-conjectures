"""Test non-quadratic sections {tau(w) + 5 * phi(w)} in GR(25, m) = W_2(F_{5^m}).

notes/problems/green31-sidon-open-region.md ruled out quadratic phi(w) on the full field.
Here we test monomials w^d (for ALL d = 0..5^m-1), w^-1, trace/norm expressions, and
random phi(w) on both the full field F_{5^m} and the half set H (one of each {x, -x}, plus 0).

Use: python scripts/sidon_gr25_sections.py
"""
import itertools
import random


def make_gf5(deg, mod):
    p = 5
    els = list(itertools.product(range(p), repeat=deg))
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)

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

    add = [[idx[add_t(els[i], els[j])] for j in range(n)] for i in range(n)]
    neg = [idx[tuple((-x) % p for x in els[i])] for i in range(n)]
    mul = [[idx[mul_t(els[i], els[j])] for j in range(n)] for i in range(n)]

    def sc(c, a):
        r = 0
        for _ in range(c % p):
            r = add[r][a]
        return r

    def pow_(a, e):
        res = idx[tuple([1] + [0] * (deg - 1))]
        while e:
            if e & 1:
                res = mul[res][a]
            a = mul[a][a]
            e >>= 1
        return res

    def carry(a, b):
        # -(a^4 b + 2 a^3 b^2 + 2 a^2 b^3 + a b^4)
        a2, b2 = mul[a][a], mul[b][b]
        a3, b3 = mul[a2][a], mul[b2][b]
        a4, b4 = mul[a3][a], mul[b3][b]
        t1 = add[mul[a4][b]][sc(2, mul[a3][b2])]
        t2 = add[sc(2, mul[a2][b3])][mul[a][b4]]
        return neg[add[t1][t2]]

    return n, els, add, neg, mul, pow_, carry, idx


def test_section_coll(pts, phi, add, carry):
    """Count bad classes and bad quads for {(w, phi(w))} in W_2(F_{5^m})."""
    sums = {}
    m = len(pts)
    for i in range(m):
        w1 = pts[i]
        p1 = phi[w1]
        for j in range(i, m):
            w2 = pts[j]
            p2 = phi[w2]
            s = (add[w1][w2], add[add[p1][p2]][carry(w1, w2)])
            sums.setdefault(s, []).append((i, j))
    bc = 0
    bq = 0
    for L in sums.values():
        if len(L) <= 1:
            continue
        nd = [pr for pr in L if pr[0] != pr[1]]
        db = [pr for pr in L if pr[0] == pr[1]]
        qc = len(nd) * (len(nd) - 1) // 2 + len(nd) * len(db)
        if qc > 0:
            bc += 1
            bq += qc
    return bc, bq


def run(deg, mod):
    n, els, add, neg, mul, pow_, carry, idx = make_gf5(deg, mod)
    all_pts = list(range(n))
    half = [i for i, e in enumerate(els) if all(c == 0 for c in e) or next(c for c in reversed(e) if c) <= 2]
    print(f"=== GR(25, {deg}): n={n}, |half|={len(half)} ===")

    # 1. All monomials c * w^d on half-set (test c in F_5^* first, and sample all c for m=2)
    best_full = (10**9, None)
    best_half = (10**9, None)
    cs = list(range(1, n)) if deg == 2 else [idx[tuple([c] + [0] * (deg - 1))] for c in range(1, 5)]
    ds = list(range(1, n)) if deg == 2 else [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 25, 30, 31, 50, 62, 123]
    for d in ds:
        w_d = [0 if w == 0 else pow_(w, d) for w in range(n)]
        for c in cs:
            phi = [mul[c][w_d[w]] for w in range(n)]
            bc_h, bq_h = test_section_coll(half, phi, add, carry)
            if bq_h < best_half[0]:
                best_half = (bq_h, (d, els[c], bc_h))
            if deg == 2:
                bc_f, bq_f = test_section_coll(all_pts, phi, add, carry)
                if bq_f < best_full[0]:
                    best_full = (bq_f, (d, els[c], bc_f))
    if deg == 2:
        print(f"  ALL monomials c*w^d on FULL (25): min bad_quads={best_full[0]} at d,c,classes={best_full[1]}")
    print(f"  monomials c*w^d on HALF ({len(half)}): min bad_quads={best_half[0]} at d,c,classes={best_half[1]}")

    # 2. Random non-polynomial sections phi : H -> F_{5^m} by greedy hill-climb!
    rng = random.Random(42)
    best_rand = (10**9, 0)
    # Try random functions first
    for _ in range(30):
        phi = [rng.randrange(n) for _ in range(n)]
        bc_h, bq_h = test_section_coll(half, phi, add, carry)
        if bq_h < best_rand[0]:
            best_rand = (bq_h, bc_h)
    print(f"  best of 30 random phi on HALF ({len(half)}): bad_quads={best_rand[0]}, classes={best_rand[1]}")

    # Quick hill-climb on HALF for m=2 (and m=3) to see if ANY section phi exists on H!
    phi = [rng.randrange(n) for _ in range(n)]
    cur_bc, cur_bq = test_section_coll(half, phi, add, carry)
    iters = 4000 if deg == 2 else 300
    for step in range(iters):
        if cur_bq == 0:
            break
        w = rng.choice(half)
        old = phi[w]
        new = rng.randrange(n)
        if new == old:
            continue
        phi[w] = new
        nbc, nbq = test_section_coll(half, phi, add, carry)
        if nbq <= cur_bq:
            cur_bc, cur_bq = nbc, nbq
        else:
            phi[w] = old
    print(f"  hill-climb phi on HALF ({len(half)}, {iters} steps): bad_quads={cur_bq}, classes={cur_bc}")
    if cur_bq == 0:
        print(f"    FOUND EXACT SIDON SECTION ON HALF SET (size {len(half)})!!")


if __name__ == "__main__":
    run(2, [2, 1])        # F_25: x^2 + x + 2
    run(3, [1, 1, 0])     # F_125: x^3 + x + 1
