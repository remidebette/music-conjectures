"""Verify the Hermitian-unital norm-section construction for W_2(F_q) x F_q^2.

For q = h^2, h = r^2, r = 2^t, SidonMixing.exists_isBabaiSosSidon_normSection reduces
finding a Sidon set of size q * |W| in W_2(F_q) x F_q^2 (order n = q^4 = r^16) to finding
W subset F_h^2 with no four distinct points of sum 0 on any affine F_h-line.

Take the Hermitian curve U = {(u, v) in F_{r^2}^2 : u^r + u = v^{r+1}} (|U| = r^3 = h^{3/2}).
- Every non-vertical F_{r^2}-line meets U in at most 1 point or in a translate/scale of the
  norm-1 subgroup T_1 = {w : w^{r+1} = 1}, which is a strict Sidon set in (F_{r^2}, +).
- Every vertical line v = v_0 meets U in an affine F_r-line u_{v_0} + F_r.
Picking any Sidon set A_v subset F_r inside each vertical line yields W = {(u, v) : u in
u_v + A_v} of size r^2 * |A|, hence a Sidon set in W_2(F_q) x F_q^2 of size r^4 * r^2 * |A|
= r^6 * |A| = Omega(r^{13/2}) = Omega(n^{13/32}) = Omega(n^{0.40625}).

Also tests random/greedy maximal subsets of U itself (no vertical-line restriction), and
checks the direct Sidon property of the norm-1 subgroup T_1 in F_{r^2}.

Use: python scripts/sidon_hermitian_section.py
"""
import itertools
import random


def make_gf(deg, mod):
    """Build GF(2^deg) with monic modulus poly mod (low-to-high list of length deg)."""
    n = 1 << deg
    mask = n - 1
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

    def inv(a):
        assert a != 0
        return pow_(a, n - 2)

    return n, mul, pow_, inv


def check_no_line_4sum(W, n, mul, inv):
    """Check whether W subset F_n x F_n has any 4 distinct collinear points summing to 0."""
    # Group points by slope a for non-vertical lines, and by v for vertical lines.
    by_v = {}
    for u, v in W:
        by_v.setdefault(v, []).append(u)
    for v, us in by_v.items():
        if len(us) >= 4:
            sums = set()
            for i in range(len(us)):
                for j in range(i + 1, len(us)):
                    s = us[i] ^ us[j]
                    if s in sums:
                        return False, ("vertical", v, us)
                    sums.add(s)

    # Non-vertical lines: u = a * v + b, grouped by (a, b).
    for a in range(n):
        by_b = {}
        for u, v in W:
            b = u ^ mul(a, v)
            by_b.setdefault(b, []).append(v)
        for b, vs in by_b.items():
            if len(vs) >= 4:
                sums = set()
                for i in range(len(vs)):
                    for j in range(i + 1, len(vs)):
                        s = vs[i] ^ vs[j]
                        if s in sums:
                            return False, ("line", a, b, vs)
                        sums.add(s)
    return True, None


def test_hermitian(t, mod, sidon_Fr_builder=None):
    deg = 2 * t
    r = 1 << t
    h = 1 << deg  # r^2
    n, mul, pow_, inv = make_gf(deg, mod)
    assert n == h

    # Subfield F_r = {x : x^r == x}
    Fr = [x for x in range(h) if pow_(x, r) == x]
    assert len(Fr) == r

    # Norm-1 subgroup T_1 = {w : w^{r+1} == 1}
    T1 = [w for w in range(1, h) if pow_(w, r + 1) == 1]
    assert len(T1) == r + 1
    # Verify T1 is strict Sidon in (F_h, +)
    t1_sums = {}
    t1_bad = 0
    for i in range(len(T1)):
        for j in range(i + 1, len(T1)):
            s = T1[i] ^ T1[j]
            if s in t1_sums:
                t1_bad += 1
            t1_sums[s] = (T1[i], T1[j])
    assert t1_bad == 0, f"T1 not Sidon for r={r}: {t1_bad}"

    # Hermitian curve U = {(u, v) : u^r + u == v^{r+1}}
    U = [(u, v) for u in range(h) for v in range(h) if (pow_(u, r) ^ u) == pow_(v, r + 1)]
    assert len(U) == r ** 3

    # Build W by picking a Sidon set A in F_r on each vertical line v
    by_v = {}
    for u, v in U:
        by_v.setdefault(v, []).append(u)

    if sidon_Fr_builder is not None:
        A = sidon_Fr_builder(Fr, mul, pow_)
    else:
        # Exact greedy max Sidon set in F_r
        A = []
        sums = set()
        for x in Fr:
            if all((x ^ a) not in sums for a in A):
                for a in A:
                    sums.add(x ^ a)
                A.append(x)

    # Verify A is Sidon in F_r
    a_sums = set()
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            s = A[i] ^ A[j]
            assert s not in a_sums
            a_sums.add(s)

    W = []
    for v, us in by_v.items():
        u0 = us[0]
        for a in A:
            u = u0 ^ a
            assert (pow_(u, r) ^ u) == pow_(v, r + 1)
            W.append((u, v))

    ok, info = check_no_line_4sum(W, h, mul, inv)
    q = h * h
    full_order = q ** 4
    S_size = q * len(W)
    exp = (S_size.bit_length() - 1) if S_size else 0
    import math
    alpha = math.log(S_size) / math.log(full_order)
    print(
        f"t={t} (r={r}, h={h}, q={q}): |T1|={len(T1)} (Sidon!), |U|={len(U)}, "
        f"|A|={len(A)} (Sidon in F_r), |W|={len(W)} (ok={ok}, info={info}), "
        f"|S|=q*|W|={S_size}, n={full_order}, log|S|/log(n)={alpha:.5f} "
        f"(vs 3/8=0.37500, 13/32=0.40625, 7/16=0.43750)"
    )

    # Also test greedy Sidon subset of U itself (no fixed vertical-line A)
    if len(U) <= 512:
        # Build list of bad 4-tuples in U (only vertical lines can be bad!)
        bad_verts = []
        for v, us in by_v.items():
            for combo in itertools.combinations(us, 4):
                if (combo[0] ^ combo[1] ^ combo[2] ^ combo[3]) == 0:
                    bad_verts.append(set((u, v) for u in combo))
        # Exact per vertical line! Since vertical lines are disjoint, max inside U is sum of max per line!
        max_per_line = 0
        for v, us in by_v.items():
            # find max Sidon subset of us (size r)
            best_l = 0
            for mask in range(1 << len(us)):
                if mask.bit_count() <= best_l:
                    continue
                sub = [us[i] for i in range(len(us)) if (mask >> i) & 1]
                s_set = set()
                good = True
                for i in range(len(sub)):
                    for j in range(i + 1, len(sub)):
                        s = sub[i] ^ sub[j]
                        if s in s_set:
                            good = False
                            break
                        s_set.add(s)
                    if not good:
                        break
                if good:
                    best_l = len(sub)
            max_per_line += best_l
        print(f"   Max Sidon subset of U (exact per vertical line, {len(bad_verts)} bad 4-tuples in U): {max_per_line}")

    # Test if adding points outside U (same greedy) finds anything bigger in AG(2, h)
    if h <= 16:
        # Verify whether U really had NO non-vertical bad 4-tuples
        nonvert_bad = 0
        for a in range(h):
            by_b = {}
            for u, v in U:
                b = u ^ mul(a, v)
                by_b.setdefault(b, []).append(v)
            for b, vs in by_b.items():
                for combo in itertools.combinations(vs, 4):
                    if (combo[0] ^ combo[1] ^ combo[2] ^ combo[3]) == 0:
                        nonvert_bad += 1
        print(f"   Non-vertical bad 4-tuples in ALL of U: {nonvert_bad}")

    # Check if we can greedily extend W inside ALL of F_h x F_h!
    if h <= 16:
        rng = random.Random(42)
        all_pts = [(u, v) for u in range(h) for v in range(h)]
        W_set = set(W)
        # Try extending W
        ext = list(W)
        for p in all_pts:
            if p in W_set:
                continue
            cand = ext + [p]
            ok2, _ = check_no_line_4sum(cand, h, mul, inv)
            if ok2:
                ext.append(p)
                W_set.add(p)
        print(f"   Greedy extension of W inside ALL of AG(2, {h}): {len(W)} -> {len(ext)}")


if __name__ == "__main__":
    # F_4: x^2 + x + 1
    test_hermitian(1, [1, 1])
    # F_16: x^4 + x + 1
    test_hermitian(2, [1, 1, 0, 0])
    # F_64: x^6 + x + 1
    test_hermitian(3, [1, 1, 0, 0, 0, 0])
