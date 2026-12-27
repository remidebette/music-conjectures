"""Two checks of scripts/sidon_sections_kernel.cpp that share no code with it.

The setting is that of the kernel: sections (x, g(z), y, h(z)) of W2(F_q) x F_q x F_q, z = (x, y),
with g and h quadratic, invariant under (x, y) -> (s x, s^k y), g -> s^2 g, h -> s^m h, for s of
odd order R. The section is a Sidon set exactly when
    C(z1, z2) = (x1 x2 + B_g(z1, z2), B_h(z1, z2)) != 0
for all nonzero distinct z1, z2, with B_g, B_h the polarisations.

order5: q = 16, R = 5, m = 0. Z is the set of the pairs where the polarisation of every h-monomial
    vanishes, so that B_h = 0 there for every h. For each k, over all 16^5 vectors g, with no filter
    and no equivalence: count the g with first component of C nonzero on all of Z. The others are
    excluded for every h. (The kernel also excludes the few g that are left.)

torus: q = 32 and 64, R = q - 1, m = 0, k != 0. Lists the k where both g and h have a monomial.
    There g = c N for one monomial N, and the h-monomials are the Frobenius conjugates of one
    monomial M (asserted). So a pair with B_M = 0 and x1 x2 + c B_N = 0 excludes every h for this c. Counts the
    c != 0 with such a pair.

Computation, not proof. Used for notes/problems/green31-sidon-open-region.md.

Use: python3 scripts/sidon_sections_check.py [order5] [torus]     (default: both, a few minutes)
"""
import sys

POLY = {4: 0b10011, 5: 0b100101, 6: 0b1000011}


def field(a):
    """Multiplication table of F_q and the table of the powers u^(2^i)."""
    q = 1 << a

    def mul(u, v):
        r = 0
        while v:
            if v & 1:
                r ^= u
            u <<= 1
            if u & q:
                u ^= POLY[a]
            v >>= 1
        return r

    t = [[mul(u, v) for v in range(q)] for u in range(q)]
    fr = [[u] for u in range(q)]
    for row in fr:
        for _ in range(a - 1):
            row.append(t[row[-1]][row[-1]])
    return t, fr


def monomials(a):
    """(0, i, j): x^(2^i + 2^j); (1, i, j): y^(2^i + 2^j); (2, i, j): x^(2^i) y^(2^j)."""
    return ([(s, i, j) for s in (0, 1) for i in range(a) for j in range(i + 1, a)]
            + [(2, i, j) for i in range(a) for j in range(a)])


def weight(mono, k, r):
    s, i, j = mono
    return (2**i + 2**j if s == 0 else k * (2**i + 2**j) if s == 1 else 2**i + k * 2**j) % r


def polar(mono, t, fr, x1, y1, x2, y2):
    s, i, j = mono
    if s == 2:
        return t[fr[x1][i]][fr[y2][j]] ^ t[fr[x2][i]][fr[y1][j]]
    u, v = (x1, x2) if s == 0 else (y1, y2)
    return t[fr[u][i]][fr[v][j]] ^ t[fr[u][j]][fr[v][i]]


def order5():
    q = 16
    t, fr = field(4)
    for k in range(5):
        gm = [m for m in monomials(4) if weight(m, k, 5) == 2]
        hm = [m for m in monomials(4) if weight(m, k, 5) == 0]
        assert len(gm) == 5
        rows = set()
        for z1 in range(1, q * q):
            for z2 in range(z1 + 1, q * q):
                p = (z1 % q, z1 // q, z2 % q, z2 // q)
                if all(polar(m, t, fr, *p) == 0 for m in hm):
                    rows.add((t[p[0]][p[2]],) + tuple(polar(m, t, fr, *p) for m in gm))
        # g = (g0, ..., g4) as an integer in base 16; keep it while c + sum g_i v_i != 0
        alive = range(q**5)
        for r in sorted(rows):
            if not alive:
                break
            m = [[t[g][v] for g in range(q)] for v in r[1:]]
            low = [r[0] ^ m[0][c & 15] ^ m[1][c >> 4 & 15] ^ m[2][c >> 8] for c in range(4096)]
            high = [m[3][c & 15] ^ m[4][c >> 4] for c in range(256)]
            alive = [c for c in alive if low[c & 4095] ^ high[c >> 12]]
        print(f"q = 16, order 5, m = 0, k = {k}: {len(hm)} h-monomials, {len(alive)} of {q**5} "
              "vectors g not excluded by a pair common to all h", flush=True)


def torus(a):
    q, r = 1 << a, (1 << a) - 1
    t, fr = field(a)
    inv = [0] * q
    for u in range(1, q):
        inv[u] = t[u].index(1)
    for k in range(1, r):
        gm = [m for m in monomials(a) if weight(m, k, r) == 2 % r]
        hm = [m for m in monomials(a) if weight(m, k, r) == 0]
        if not gm or not hm:
            continue
        s, i, j = hm[0]
        conj = {((i + e) % a, (j + e) % a) for e in range(a)}
        if s != 2:
            conj = {(min(c), max(c)) for c in conj}
        assert len(gm) == 1 and set(hm) == {(s, *c) for c in conj}
        excluded = set()
        for z1 in range(1, q * q):
            for z2 in range(z1 + 1, q * q):
                p = (z1 % q, z1 // q, z2 % q, z2 // q)
                if polar(hm[0], t, fr, *p) == 0:
                    n, xx = polar(gm[0], t, fr, *p), t[p[0]][p[2]]
                    if n and xx:
                        excluded.add(t[xx][inv[n]])
                    elif n == 0 and xx == 0:
                        excluded.update(range(1, q))
            if len(excluded) == q - 1:
                break
        print(f"q = {q}, order {r}, m = 0, k = {k}: {len(excluded)} of {q - 1} coefficients c "
              "excluded", flush=True)


if __name__ == "__main__":
    todo = sys.argv[1:] or ["order5", "torus"]
    if "order5" in todo:
        order5()
    if "torus" in todo:
        torus(5)
        torus(6)
