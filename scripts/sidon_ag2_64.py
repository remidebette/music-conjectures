"""Test W subset AG(2, h) (no 4 distinct collinear points summing to 0) at h = 16 and h = 64.

Compares:
1. Hermitian curve U = {u + u^r = v^(r+1)} restricted to a Sidon set A in F_r on each vertical line
   (h=16 -> 48, h=64 -> 256).
2. Buekenhout-Metz-type unitals u + u^r = a * v^(r+1) + b * v^2 (and general c * v^(2^j + 1)) at h=16, 64:
   do non-classical unitals also have ZERO non-vertical bad 4-tuples?
3. Fast randomized greedy inside ALL of AG(2, h) (h = 16 and h = 64) to see whether W scales like
   h^(5/4) (n^(13/32)) or h^(3/2) (n^(7/16)).
   Note: for h = 64, 4096 points, a direct line-bucket check checks adding a candidate point p
   by scanning all 65 lines through p in O(h) time!

Use: python scripts/sidon_ag2_64.py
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


def test_bm_unitals(t, mod):
    deg = 2 * t
    r = 1 << t
    h, mul, pow_ = make_gf2(deg, mod)
    print(f"=== Buekenhout-Metz-type curves u + u^r = v^(r+1) + b*v^2 in AG(2, {h}) (r={r}) ===")
    # Note: for u + u^r to have solutions, RHS must lie in F_r!
    # Check v^(r+1) is always in F_r; v^2 + v^(2r) is in F_r. So test b*(v^2 + v^(2r)) = b*v^2 + b*v^(2r)
    # where b in F_r!
    Fr = [x for x in range(h) if pow_(x, r) == x]
    # Test b*v^2 + (b*v^2)^r for b in F_h (so Tr(b*v^2) is in F_r!)
    checked = 0
    zero_nv = []
    for b in range(h):
        # Curve: u + u^r = v^(r+1) + b*v^2 + (b*v^2)^r
        # Note: if b in F_r, b*v^2 + b*v^(2r) = b*(v + v^r)^2 -> shift u -> u + b*v^2? Wait, test all b!
        U = []
        for v in range(h):
            bv2 = mul(b, mul(v, v))
            rhs = pow_(v, r + 1) ^ bv2 ^ pow_(bv2, r)
            for u in range(h):
                if (u ^ pow_(u, r)) == rhs:
                    U.append((u, v))
        if len(U) != r ** 3:
            continue
        checked += 1
        nv_bad = 0
        for a in range(h):
            by_b = {}
            for u, v in U:
                by_b.setdefault(u ^ mul(a, v), []).append(v)
            for b0, vs in by_b.items():
                if len(vs) >= 4:
                    # Check 4-sum 0 via pair-sum collision!
                    sums = set()
                    bad = False
                    for i in range(len(vs)):
                        for j in range(i + 1, len(vs)):
                            s = vs[i] ^ vs[j]
                            if s in sums:
                                nv_bad += 1
                                bad = True
                                break
                            sums.add(s)
                        if bad:
                            break
        if nv_bad == 0:
            zero_nv.append(b)
    print(f"  Checked {checked} curves of size {r**3}; zero non-vertical bad lines: {len(zero_nv)} (sample: {zero_nv[:5]})")

    # Also test u + u^r = v^(r+1) + Tr(v^d) for d = 3, 5, 7!
    for d in [3, 5, 7, 9]:
        if d >= h:
            continue
        U = []
        for v in range(h):
            vd = pow_(v, d)
            rhs = pow_(v, r + 1) ^ vd ^ pow_(vd, r)
            for u in range(h):
                if (u ^ pow_(u, r)) == rhs:
                    U.append((u, v))
        if len(U) != r ** 3:
            continue
        # Count non-vertical lines with any 4-sum 0
        nv_bad = 0
        for a in range(h):
            by_b = {}
            for u, v in U:
                by_b.setdefault(u ^ mul(a, v), []).append(v)
            for b0, vs in by_b.items():
                if len(vs) >= 4:
                    sums = set()
                    for i in range(len(vs)):
                        for j in range(i + 1, len(vs)):
                            s = vs[i] ^ vs[j]
                            if s in sums:
                                nv_bad += 1
                                break
                            sums.add(s)
        print(f"  d={d}: |U|={len(U)}, non-vertical bad lines={nv_bad}")


def fast_greedy_ag2(deg, mod, reps=3, seed=0):
    h, mul, pow_ = make_gf2(deg, mod)
    rng = random.Random(seed)
    # Precompute mul tables for speed
    mul_tab = [[mul(a, b) for b in range(h)] for a in range(h)]
    best = 0
    for rep in range(reps):
        pts = [(u, v) for u in range(h) for v in range(h)]
        rng.shuffle(pts)
        # For each slope a in 0..h-1 and intercept b in 0..h-1, store list of v and set of pair-sums
        # Vertical line: slope = h, intercept = v, store list of u and set of pair-sums
        lines_pts = [[[] for _ in range(h)] for _ in range(h + 1)]
        lines_sums = [[set() for _ in range(h)] for _ in range(h + 1)]
        kept = 0
        for u, v in pts:
            ok = True
            # Check vertical line
            us = lines_pts[h][v]
            if len(us) >= 3:
                ss = lines_sums[h][v]
                for u0 in us:
                    if (u ^ u0) in ss:
                        ok = False
                        break
            if not ok:
                continue
            # Check non-vertical lines
            for a in range(h):
                b = u ^ mul_tab[a][v]
                vs = lines_pts[a][b]
                if len(vs) >= 3:
                    ss = lines_sums[a][b]
                    for v0 in vs:
                        if (v ^ v0) in ss:
                            ok = False
                            break
                    if not ok:
                        break
            if not ok:
                continue
            # Accept (u, v)!
            ss_v = lines_sums[h][v]
            for u0 in lines_pts[h][v]:
                ss_v.add(u ^ u0)
            lines_pts[h][v].append(u)
            for a in range(h):
                b = u ^ mul_tab[a][v]
                ss_a = lines_sums[a][b]
                for v0 in lines_pts[a][b]:
                    ss_a.add(v ^ v0)
                lines_pts[a][b].append(v)
            kept += 1
        if kept > best:
            best = kept
    print(f"AG(2, {h}) random greedy ({reps} reps): best |W| = {best} "
          f"(h^(5/4)={h**1.25:.1f}, h^(3/2)={h**1.5:.1f}, upper={1.414*h**1.5:.1f})")
    return best


if __name__ == "__main__":
    test_bm_unitals(2, [1, 1, 0, 0])  # h = 16
    print()
    fast_greedy_ag2(4, [1, 1, 0, 0], reps=15)        # h = 16
    fast_greedy_ag2(6, [1, 1, 0, 0, 0, 0], reps=2)   # h = 64
