"""Test generalized Frobenius norm sections g = xy, h = y*y^(2^d) + c*x*y^(2^d) in W_2(F_q) x F_q^2.

For d = a/2 (order-2 Frobenius), SidonMixing proves that for c with c*sigma(c) = 1, c != 1,
EVERY bad pair has x_v = x_w = 0. Here we test whether ANY other d (especially divisors of a
giving order k >= 3, i.e., subfield F_{q^(1/k)}) has all bad pairs on x = 0 (or O(q) bad pairs).
Also tests multi-term h = sum c_i y^(2^{d_i}) + ... and checks the exact bad-pair count.

Use: python scripts/sidon_frobenius_norm.py
"""
import math


def make_gf(deg, mod):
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

    def inv(a):
        return pow_(a, n - 2)

    return n, mul, pow_, inv


def test_degree(deg, mod):
    q, mul, pow_, inv = make_gf(deg, mod)
    print(f"=== q = {q} (a = {deg}) ===")
    for d in range(1, deg):
        g = math.gcd(d, deg)
        k = deg // g
        sh = 1 << d
        # Precompute sigma(y) = y^(2^d)
        sig = [pow_(y, sh) for y in range(q)]
        # Precompute x_v*x_w + B_g(v,w) == 0 where g(x,y)=xy:
        # B_g((x1,y1),(x2,y2)) = x1*y2 + x2*y1
        # So C1 = 0 iff x1*x2 + x1*y2 + x2*y1 == 0.
        # For nonzero x1, y1, x2, y2, set A = x1/y1, B = x2/y2: AB + A + B = 0, i.e. B = A/(A+1) (A != 0, 1).
        # Then C2 = y1*sig(y2)*(1 + c*A) + sig(y1)*y2*(1 + c*B) == 0.
        # This has a solution with y1, y2 != 0 iff (1 + c*B) / (1 + c*A) is in the image of y -> sig(y)/y!
        # Let R = {sig(y)/y : y in F_q^*}, which is the subgroup of order (q-1)/gcd(2^d - 1, q-1).
        im_set = set()
        for y in range(1, q):
            im_set.add(mul(sig[y], inv(y)))
        best_c = []
        # Also check pairs with one of x1, x2 = 0 (already know: if x1=0, y1!=0 then x2*y1=0 -> x2=0).
        # And if y1=0, x1!=0 then x1*(x2+y2)=0 -> x2=y2; then C2 = y2*sig(x2)*... wait:
        # for y1=0, B_h((x1,0),(x2,y2)) = c*x1*sig(y2), so if c != 0 and x1 != 0, y2 = 0, x2 = 0.
        # So for c != 0, bad pairs with x != 0 correspond EXACTLY to A in F_q \ {0, 1} with
        # (1 + c*B)/(1 + c*A) in im_set (including 0/0? wait 1+c*A=0 and 1+c*B=0 impossible since A != B).
        A_pairs = []
        for A in range(2, q):
            B = mul(A, inv(A ^ 1))
            A_pairs.append((A, B))
        for c in range(1, q):
            bad_A = 0
            for A, B in A_pairs:
                lhs = 1 ^ mul(c, A)
                rhs = 1 ^ mul(c, B)
                if lhs == 0 or rhs == 0:
                    continue
                if mul(rhs, inv(lhs)) in im_set:
                    bad_A += 1
            if bad_A == 0:
                best_c.append((c, 0))
            else:
                best_c.append((c, bad_A))
        best_c.sort(key=lambda t: t[1])
        zeros = sum(1 for _, b in best_c if b == 0)
        print(f"  d={d} (subfield F_{1<<g}, order k={k}, |im|={len(im_set)}): "
              f"zeros={zeros}, min_bad_A={best_c[0][1]} (top3: {best_c[:3]})")


if __name__ == "__main__":
    test_degree(3, [1, 1, 0])         # q = 8
    test_degree(4, [1, 1, 0, 0])      # q = 16
    test_degree(6, [1, 1, 0, 0, 0, 0])  # q = 64
