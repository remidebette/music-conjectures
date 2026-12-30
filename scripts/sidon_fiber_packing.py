"""Fiber-packing analysis for (Z/2)^{2m} x (Z/3)^{2m} (m = 1, 2) and random algebraic
probes in (Z/p)^3 (p = 5, 7, 11, 13).

Part 1: For the fiber profile f(u) = |S_u| (u in F_2^{2m}, S_u subset F_3^{2m}), a Sidon set
must satisfy:
  - sum_u f(u) (f(u) - 1) <= 9^m - 1   (s = 0, disjoint non-double sums)
  - sum_u f(u) f(u + s)   <= 9^m       for EVERY s != 0  (disjoint S_u + S_{u+s}!)
We check this on the exact m=1 (size 6) and known m=2 (size 27) sets, and also measure
how close the union of disjoint sumsets U_u (S_u + S_{u+s}) comes to tiling all of F_3^{2m}!
Also runs a fast fiber-packing simulated annealing search on m=2 to see if size >= 29 appears.

Part 2: In (Z/p)^3 (odd rank, size p^3, sqrt = p^(3/2)), compare random subsets of size
round(p^(3/2)) vs algebraic subsets (moment curve, twisted cubic, norm/quadric intersections,
random degree-d polynomial subsets) for additive energy E / p^3.

Use: python scripts/sidon_fiber_packing.py
"""
import random
from collections import Counter


def vec3_add(u, v, k):
    res = 0
    pw = 1
    for _ in range(k):
        res += (((u // pw) % 3 + (v // pw) % 3) % 3) * pw
        pw *= 3
    return res


def analyze_fibers(name, m, pts):
    k = 2 * m
    n2 = 1 << k
    n3 = 3 ** k
    fibs = [[] for _ in range(n2)]
    for u, v in pts:
        fibs[u].append(v)
    f = [len(S) for S in fibs]
    s0 = sum(x * (x - 1) for x in f)
    autos = [sum(f[u] * f[u ^ s] for u in range(n2)) for s in range(1, n2)]
    print(f"=== {name} (m={m}, t={len(pts)}, n2={n2}, n3={n3}) ===")
    print(f"  fibers f: {f}")
    print(f"  s=0 sum f(f-1) = {s0} / {n3 - 1}")
    print(f"  s!=0 autocorrelation sum f(u)f(u^s): min={min(autos)}, avg={sum(autos)/len(autos):.1f}, max={max(autos)} / {n3}")
    # Check sumset coverage per s != 0
    covs = []
    for s in range(1, n2):
        used = set()
        for u in range(n2):
            if u < (u ^ s):
                for a in fibs[u]:
                    for b in fibs[u ^ s]:
                        sm = vec3_add(a, b, k)
                        assert sm not in used, f"Collision at s={s}, u={u}"
                        used.add(sm)
        covs.append(len(used))
    # Notice covs[i] = autos[i] / 2
    print(f"  s!=0 distinct sumset coverage: min={min(covs)}, avg={sum(covs)/len(covs):.1f}, max={max(covs)} / {n3}")


def check_m2_anneal_from_fibers(seed=0, steps=12000):
    """Quick local search on (Z/2)^4 x (Z/3)^4 (n=1296) tracking exact sum multiplicities."""
    rng = random.Random(seed)
    n2, n3, k = 16, 81, 4
    add3 = [[vec3_add(i, j, k) for j in range(n3)] for i in range(n3)]
    # Represent element as (u, v) in 0..1295, sum as (u1^u2, add3[v1][v2])
    def add_g(a, b):
        return ((a >> 0) // n3 ^ (b // n3)) * n3 + add3[a % n3][b % n3]

    # Precompute add_g in fast flat form
    n = n2 * n3
    u_of = [x // n3 for x in range(n)]
    v_of = [x % n3 for x in range(n)]
    # Maintain S as list + membership; sum_cnt[s] counts unordered non-double pairs summing to s,
    # dbl_cnt[s] counts doubles summing to s.
    S = []
    in_s = [False] * n
    sum_nd = [0] * n
    sum_db = [0] * n
    conflicts = 0  # sum of bad pair-overlaps

    def add_pt(x):
        nonlocal conflicts
        ux, vx = u_of[x], v_of[x]
        # Double (x, x)
        sd = add3[vx][vx]  # u = 0
        conflicts += sum_nd[sd]
        sum_db[sd] += 1
        # Non-doubles (x, y)
        for y in S:
            s = (ux ^ u_of[y]) * n3 + add3[vx][v_of[y]]
            conflicts += sum_nd[s] + sum_db[s]
            sum_nd[s] += 1
        S.append(x)
        in_s[x] = True

    def rem_pt(x):
        nonlocal conflicts
        S.remove(x)
        in_s[x] = False
        ux, vx = u_of[x], v_of[x]
        sd = add3[vx][vx]
        sum_db[sd] -= 1
        conflicts -= sum_nd[sd]
        for y in S:
            s = (ux ^ u_of[y]) * n3 + add3[vx][v_of[y]]
            sum_nd[s] -= 1
            conflicts -= sum_nd[s] + sum_db[s]

    best = 0
    # Start greedy up to ~20, then try target=29 with swap moves
    order = list(range(n))
    rng.shuffle(order)
    for x in order:
        add_pt(x)
        if conflicts > 0:
            rem_pt(x)
        elif len(S) > best:
            best = len(S)
    # Try adding 1 more and minimizing conflicts via 1-swap
    import math
    for target in range(best + 1, 31):
        # Add random element to reach target
        while len(S) < target:
            cand = rng.randrange(n)
            if not in_s[cand]:
                add_pt(cand)
        T = 2.0
        found = False
        for step in range(steps):
            if conflicts == 0:
                best = target
                found = True
                break
            old = rng.choice(S)
            new = rng.randrange(n)
            if in_s[new]:
                continue
            prev_c = conflicts
            rem_pt(old)
            add_pt(new)
            dc = conflicts - prev_c
            if dc <= 0 or rng.random() < math.exp(-dc / T):
                pass
            else:
                rem_pt(new)
                add_pt(old)
            T = max(0.05, T * 0.9996)
        if not found:
            break
    print(f"  m=2 quick SA (seed={seed}, steps={steps}): best conflict-free size = {best}")
    return best


def test_random_alg_zp3():
    """Compare random subset vs algebraic subsets of size ~ p^(3/2) in (Z/p)^3."""
    print("\n=== Step 5: Odd-rank (Z/p)^3 (n = p^3, sqrt = p^(3/2)) ===")
    rng = random.Random(11)
    for p in [5, 7, 11, 13]:
        # Random subset of size round(p^1.5)
        M = round(p ** 1.5)
        all_pts = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
        def energy(pts):
            sums = Counter()
            for i in range(len(pts)):
                x1, y1, z1 = pts[i]
                for j in range(i, len(pts)):
                    x2, y2, z2 = pts[j]
                    sums[((x1 + x2) % p, (y1 + y2) % p, (z1 + z2) % p)] += 1
            return sum(c * (c - 1) // 2 for c in sums.values())

        # Baseline random
        e_rand = sum(energy(rng.sample(all_pts, M)) for _ in range(5)) / 5.0
        # 2D quadric slice z = x^2 + y^2 restricted to M points
        quad_all = [(x, y, (x * x + y * y) % p) for x in range(p) for y in range(p)]
        e_quad = sum(energy(rng.sample(quad_all, min(M, len(quad_all)))) for _ in range(5)) / 5.0
        # 2D cubic/elliptic slice z = x^3 + y^2 restricted to M points
        cub_all = [(x, y, (x * x * x + y * y) % p) for x in range(p) for y in range(p)]
        e_cub = sum(energy(rng.sample(cub_all, min(M, len(cub_all)))) for _ in range(5)) / 5.0
        # Random degree-3 polynomial z = f(x, y) restricted to M points
        # (Bukh's random algebraic method proxy!)
        coeffs = [(i, j, rng.randrange(p)) for i in range(4) for j in range(4 - i)]
        def eval_f(x, y):
            s = 0
            for i, j, c in coeffs:
                s = (s + c * pow(x, i, p) * pow(y, j, p)) % p
            return s
        ralg_all = [(x, y, eval_f(x, y)) for x in range(p) for y in range(p)]
        e_ralg = sum(energy(rng.sample(ralg_all, min(M, len(ralg_all)))) for _ in range(5)) / 5.0
        # Normalize by M^4 / (8 * p^3)
        norm = (M ** 4) / (8.0 * (p ** 3))
        print(f"  p={p:2d} (M={M:2d}): E/rand_exp  rand={e_rand/norm:.3f}, "
              f"paraboloid={e_quad/norm:.3f}, x^3+y^2={e_cub/norm:.3f}, rand_deg3={e_ralg/norm:.3f}")


if __name__ == "__main__":
    m1_pts = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 3), (3, 4)]
    analyze_fibers("m=1 exact", 1, m1_pts)
    m2_raw = [115, 117, 178, 221, 238, 278, 379, 454, 466, 521, 543, 547, 773, 871, 903, 908,
              937, 1015, 1037, 1065, 1104, 1112, 1134, 1249, 1259, 1260, 1283]
    m2_pts = [(x % 16, x // 16) for x in m2_raw]
    analyze_fibers("m=2 known 27", 2, m2_pts)
    check_m2_anneal_from_fibers(seed=1, steps=8000)
    test_random_alg_zp3()
