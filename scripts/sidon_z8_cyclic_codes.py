"""Probe multiplicative cyclic subgroups and twisted Teichmuller orbits in GR(8, d) = W_3(F_{2^d}).

In GR(8, d) = W_3(F_q) (q = 2^d):
- Ring multiplication matches Witt-vector multiplication.
- The Teichmuller subgroup T* = <(zeta, 0, 0)> has order q - 1 and is Sidon.
- An element u = (zeta, a, b) = (zeta, 0, 0) * (1, zeta^-1 a, ...) mixes the Teichmuller
  root with a 1-unit, generating a cyclic subgroup of order 2(q-1) or 4(q-1)!
  That is the exact GR(8, d) analogue of a cyclic BCH / Z_8-linear parity-check matrix.
Here we test:
1. ALL cyclic subgroups <u = (g, a, b)> of order 2(q-1) and 4(q-1) in W_3(F_8) and sampled in W_3(F_16).
2. ALL cosets of <zeta> * {1, 1 + 2a + 4b} (size 2(q-1)) in W_3(F_8), W_3(F_16), W_3(F_32).
3. Twisted Teichmuller sets {(t, c*t^e, d*t^f)} for Goethals-like exponents e, f.

Use: python scripts/sidon_z8_cyclic_codes.py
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


def w3_add(p, r, mul):
    a0, a1, a2 = p
    b0, b1, b2 = r
    ab = mul(a0, b0)
    u = a0 ^ b0
    return (u, a1 ^ b1 ^ ab, a2 ^ b2 ^ mul(a1, b1) ^ mul(ab, a1 ^ b1) ^ mul(ab, mul(u, u)))


def w3_mul(p, r, mul):
    """Exact multiplication in Witt vectors W_3(F_{2^d}) = GR(8, d)!
    Derived from ghost components:
      W0 = a0
      W1 = a0^2 + 2 a1
      W2 = a0^4 + 2 a1^2 + 4 a2
    W(p*r) = W(p) * W(r):
      c0 = a0 * b0
      2 c1 + c0^2 = (a0^2 + 2 a1)(b0^2 + 2 b1) => c1 = a0^2 b1 + a1 b0^2 + 2 a1 b1 = a0^2 b1 + a1 b0^2 (mod 2)
      Wait: keep the 2 a1 b1 carry into W2!
      In Z: c1_Z = a0^2 b1 + a1 b0^2 + 2 a1 b1.
      So c1_Z^2 = a0^4 b1^2 + a1^2 b0^4 + 4 a1^2 b1^2 + 2(a0^2 a1 b0^2 b1) + 4(a0^2 b1 + a1 b0^2) a1 b1.
      And W2(p)*W2(r) = a0^4 b0^4 + 2(a0^4 b1^2 + a1^2 b0^4) + 4(a0^4 b2 + a2 b0^4 + a1^2 b1^2) (mod 8).
      Subtract c0^4 + 2 c1_Z^2 = a0^4 b0^4 + 2(a0^4 b1^2 + a1^2 b0^4) + 4 a0^2 a1 b0^2 b1 (mod 8):
      4 c2 = 4(a0^4 b2 + a2 b0^4 + a1^2 b1^2 + a0^2 a1 b0^2 b1) (mod 8)!
      So in char 2:
        c0 = a0 * b0
        c1 = a0^2 * b1 + a1 * b0^2
        c2 = a0^4 * b2 + a2 * b0^4 + a1^2 * b1^2 + a0^2 * b0^2 * a1 * b1
    (Wait: double-check associativity & distributivity in code!)
    """
    a0, a1, a2 = p
    b0, b1, b2 = r
    a0_2, b0_2 = mul(a0, a0), mul(b0, b0)
    a0_4, b0_4 = mul(a0_2, a0_2), mul(b0_2, b0_2)
    a1_2, b1_2 = mul(a1, a1), mul(b1, b1)
    c0 = mul(a0, b0)
    c1 = mul(a0_2, b1) ^ mul(a1, b0_2)
    c2 = mul(a0_4, b2) ^ mul(a2, b0_4) ^ mul(a1_2, b1_2) ^ mul(mul(a0_2, b0_2), mul(a1, b1))
    return (c0, c1, c2)


def verify_w3_ring(q, mul):
    rng = random.Random(0)
    one = (1, 0, 0)
    for _ in range(40):
        a = (rng.randrange(q), rng.randrange(q), rng.randrange(q))
        b = (rng.randrange(q), rng.randrange(q), rng.randrange(q))
        c = (rng.randrange(q), rng.randrange(q), rng.randrange(q))
        assert w3_mul(a, one, mul) == a
        assert w3_mul(a, b, mul) == w3_mul(b, a, mul)
        assert w3_mul(w3_mul(a, b, mul), c, mul) == w3_mul(a, w3_mul(b, c, mul), mul)
        assert w3_mul(a, w3_add(b, c, mul), mul) == w3_add(w3_mul(a, b, mul), w3_mul(a, c, mul), mul)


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


def find_primitive(q, pow_):
    for g in range(2, q):
        seen = set()
        x = 1
        ok = True
        for e in range(1, q - 1):
            if pow_(g, e) == 1:
                ok = False
                break
        if ok:
            return g
    raise RuntimeError("no primitive")


def test_ring(deg, mod):
    q, mul, pow_ = make_gf2(deg, mod)
    verify_w3_ring(q, mul)
    add = lambda p, r: w3_add(p, r, mul)
    g = find_primitive(q, pow_)
    print(f"=== GR(8, {deg}) = W_3(F_{q}) (primitive g={g}) ===")

    def orbit(u, max_len=10 * q):
        cur = (1, 0, 0)
        out = []
        seen = set()
        for _ in range(max_len):
            if cur in seen:
                break
            seen.add(cur)
            out.append(cur)
            cur = w3_mul(cur, u, mul)
        return out

    # 1. Test cyclic subgroups <u = (g, a, b)> of order 2(q-1) and 4(q-1)!
    ord_stats = {}
    zeros_big = []
    if deg == 3:
        # Exhaustive over ALL (a, b) in F_8^2!
        cands = [(a, b) for a in range(q) for b in range(q)]
    else:
        rng = random.Random(5)
        cands = [(0, b) for b in range(q)] + [(rng.randrange(q), rng.randrange(q)) for _ in range(80)]
    for a, b in cands:
        orb = orbit((g, a, b))
        sz = len(orb)
        if sz <= q:
            continue
        bq = bad_quads(orb, add)
        if sz not in ord_stats or bq < ord_stats[sz][0]:
            ord_stats[sz] = (bq, (a, b))
        if bq == 0:
            zeros_big.append((sz, (a, b)))
    for sz in sorted(ord_stats):
        print(f"  cyclic subgroup size {sz:3d}: min_bq = {ord_stats[sz][0]:5d} at (a,b)={ord_stats[sz][1]}")
    if zeros_big:
        print(f"  EXACT SIDON CYCLIC SUBGROUPS > q-1: {zeros_big[:5]}")

    # 2. Check T* union (1 + 4*b)*T* (size 2(q-1)) — zero-test!
    T = orbit((g, 0, 0))
    best_2t = (10**9, None)
    for b in range(1, q):
        pts = T + [w3_mul(t, (1, 0, b), mul) for t in T]
        bq = bad_quads(pts, add)
        if bq < best_2t[0]:
            best_2t = (bq, b)
    print(f"  T* union (1+4b)*T* (size {2*(q-1)}): min_bq = {best_2t[0]} at b={best_2t[1]}")

    # 3. Check T* union (1 + 2a + 4b)*T* (size 2(q-1)) for a != 0
    best_2a = (10**9, None)
    a_list = range(1, q) if deg <= 4 else random.Random(6).sample(range(1, q), 6)
    b_list = range(q) if deg <= 3 else random.Random(7).sample(range(q), 8)
    for a in a_list:
        for b in b_list:
            pts = T + [w3_mul(t, (1, a, b), mul) for t in T]
            bq = bad_quads(pts, add)
            if bq < best_2a[0]:
                best_2a = (bq, (a, b))
    print(f"  T* union (1+2a+4b)*T* (size {2*(q-1)}): min_bq = {best_2a[0]} at (a,b)={best_2a[1]}")


if __name__ == "__main__":
    test_ring(3, [1, 1, 0])        # GR(8, 3), q = 8
    test_ring(4, [1, 1, 0, 0])     # GR(8, 4), q = 16
    test_ring(5, [1, 0, 1, 0, 0])  # GR(8, 5), q = 32
