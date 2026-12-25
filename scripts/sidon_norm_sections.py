"""The sections g = x y, h = y^(r + 1) + c x y^r of W2(F_q) x F_q x F_q, for q = r^2, r = 2^s.

A bad pair is a pair of nonzero distinct v, w in F_q^2 with x1 x2 + B_g(v, w) = 0 and B_h(v, w) = 0; the
section is a Sidon set in the sense of Babai and Sos exactly when there is none. For r = 2, 4, 8, 16, 32
this script lists the c in F_q, c != 0, for which every bad pair has x1 = x2 = 0, and checks that they
are exactly the c != 1 with c^(r + 1) = 1. That these c work is proved for every r in
MusicConjectures/Chords/SidonMixing.lean; that no other does is only computed.

Off the line x = 0, put rho = (x + y) / y. The first equation says rho1 rho2 = 1, and the second then has
a solution exactly when (1 + c (1 + 1 / rho)) / (1 + c (1 + rho)) has norm 1 (or both terms are 0).
Computation, not proof. Used for notes/problems/green31-mixing-testbed.md.

Use: python3 scripts/sidon_norm_sections.py
"""
POLY = {2: 7, 4: 19, 6: 67, 8: 285, 10: 1033}


def good_coefficients(a):
    q, r = 1 << a, 1 << (a // 2)
    exp, x = [], 1
    for _ in range(q - 1):
        exp.append(x)
        x <<= 1
        if x & q:
            x ^= POLY[a]
    log = {e: i for i, e in enumerate(exp)}
    assert len(log) == q - 1

    def mul(u, v):
        return 0 if u == 0 or v == 0 else exp[(log[u] + log[v]) % (q - 1)]

    def norm(u):
        return 0 if u == 0 else exp[log[u] * (r + 1) % (q - 1)]

    good = []
    for c in range(1, q):
        for rho in range(2, q):
            inv = exp[-log[rho] % (q - 1)]
            u, v = 1 ^ mul(c, 1 ^ rho), 1 ^ mul(c, 1 ^ inv)
            if (u == 0 and v == 0) or (u and v and norm(u) == norm(v)):
                break
        else:
            good.append(c)
    return good, [c for c in range(2, q) if norm(c) == 1]


if __name__ == "__main__":
    for a in POLY:
        good, unit = good_coefficients(a)
        print(f"q = {1 << a}: {len(good)} coefficients c with all bad pairs on x = 0; "
              f"the c != 1 of norm 1: {'the same' if good == unit else 'DIFFERENT'}")
