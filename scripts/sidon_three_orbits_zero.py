"""Three orbits and 0 in (Z/8)^d, small d: the pairs (alpha, b) that satisfy the conditions of
`SidonThreeOrbitsAll.isBabaiSosSidon_threeOrbitZeroFinset`, and a direct check of the set

    {0} + {(t, 0, 0)} + {(t, 0, b t^4)} + {(0, s, alpha s^2)},   t, s nonzero,

in Witt coordinates over the field of 2^d elements (sums as in `SidonTwoOrbits.WittEight`).

Usage: python3 scripts/sidon_three_orbits_zero.py [DMAX]     (default 7)
"""
import sys
from itertools import combinations
IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011101}
def field(d):
    q = 1 << d; m = IRR[d]
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a & q: a ^= m
        return r
    return q, mul
def run(d):
    q, mul = field(d)
    sq = [mul(x, x) for x in range(q)]
    def tr(x):
        s = 0
        for _ in range(d): s ^= x; x = sq[x]
        return s
    inv = [0] * q
    for x in range(1, q):
        y = x
        for _ in range(d - 2): y = mul(sq[y], x)
        inv[x] = sq[y]
        assert mul(x, inv[x]) == 1
    cub = {mul(sq[y], y) ^ y for y in range(q)}
    def add(u, v):
        a0, a1, a2 = u; b0, b1, b2 = v
        p = mul(a0, b0)
        return (a0 ^ b0, a1 ^ b1 ^ p, a2 ^ b2 ^ mul(a1, b1) ^ mul(p, a1 ^ b1) ^ mul(p, sq[a0 ^ b0]))
    def theset(al, b):
        S = [(0, 0, 0)]
        for t in range(1, q):
            t4 = sq[sq[t]]
            S += [(t, 0, 0), (t, 0, mul(b, t4)), (0, t, mul(al, sq[t]))]
        return S
    def sidon(S):
        seen = {}; dbl = set(add(x, x) for x in S)
        for x, y in combinations(S, 2):
            s = add(x, y)
            if s in seen or s in dbl: return False
            seen[s] = 1
        return True
    good = []
    for al in range(2, q):
        if tr(al) != 1 or tr(inv[al]) != 1: continue
        a1 = al ^ 1; A = inv[mul(sq[a1], a1)]
        for b in range(1, q):
            if tr(b) == 0 and tr(mul(al, b)) == 1 and mul(al ^ b, A) not in cub:
                good.append((al, b))
    allpairs = 0; ok = None
    if d <= 5:
        allpairs = sum(1 for al in range(1, q) for b in range(1, q) if sidon(theset(al, b)))
    if good:
        ok = all(sidon(theset(al, b)) for al, b in good[: (len(good) if d <= 5 else 3)])
    print(f"d={d}: pairs with the conditions {len(good)}, set checked Sidon: {ok}, size {3*q-2}"
          + (f", all pairs (alpha, b) whose set is Sidon: {allpairs}" if d <= 5 else ""), flush=True)
for d in range(3, (int(sys.argv[1]) if len(sys.argv) > 1 else 7) + 1): run(d)
