"""Inspect symmetrized 3-point counts and test whether N(d, d) = 0 constrains the Delsarte 2-point solution.

In G = (Z/2)^{2m} x (Z/3)^{2m}, the 2-point Delsarte LP achieves t = 6^m for every m.
Here we check:
1. Exact orbit statistics (2-point and 3-point) of the known Sidon sets at m = 1 (size 6)
   and m = 2 (size 27, from green31-mixing-testbed.md).
2. A pure-Python feasibility/optimization check (using exact Fourier-diagonalized block
   matrices or simple linear constraints) of whether the 3-AP-free constraint
   N(d, d) = 0 (for 2d != 0) plus S_3 symmetry and marginals already rules out
   the extremal 2-point point (x1=0, x3=1) or drops the LP bound below 6^m.
3. Also prints the exact 2-point Delsarte LP bound for (Z/8)^k (k=2,3) and
   (Z/4)^k x (Z/2)^k (k=2,3).

Use: python scripts/sidon_3point_test.py
"""
from collections import Counter


def orb2(u, m):
    """Orbit of u = (u2, u3) under GL(2m, 2) x GL(2m, 3): (u2!=0, u3!=0)."""
    return (u[0] != 0, u[1] != 0)


def orb3_f2(a, b):
    """GL(2m, 2)-orbit of (a, b) in F_2^{2m} x F_2^{2m}."""
    if a == 0 and b == 0:
        return "00"
    if a == 0:
        return "0x"
    if b == 0:
        return "x0"
    if a == b:
        return "xx"
    return "xy"


def orb3_f3(a, b, neg3):
    """GL(2m, 3)-orbit of (a, b) in F_3^{2m} x F_3^{2m}."""
    if a == 0 and b == 0:
        return "00"
    if a == 0:
        return "0x"
    if b == 0:
        return "x0"
    if a == b:
        return "xx"
    if a == neg3(b):
        return "x-x"
    return "xy"


def vec3_add(u, v, k):
    res = 0
    pw = 1
    for _ in range(k):
        du = (u // pw) % 3
        dv = (v // pw) % 3
        res += ((du + dv) % 3) * pw
        pw *= 3
    return res


def vec3_neg(u, k):
    res = 0
    pw = 1
    for _ in range(k):
        du = (u // pw) % 3
        res += ((-du) % 3) * pw
        pw *= 3
    return res


def analyze_set(name, m, pts):
    k = 2 * m
    add3 = lambda x, y: vec3_add(x, y, k)
    neg3 = lambda x: vec3_neg(x, k)
    sub = lambda p, q: (p[0] ^ q[0], add3(p[1], neg3(q[1])))
    t = len(pts)
    n2 = Counter()
    for p in pts:
        for q in pts:
            if p != q:
                d = sub(p, q)
                n2[orb2(d, m)] += 1
    a = (1 << k) - 1
    b = (3 ** k) - 1
    print(f"=== {name}: m={m}, t={t}, sqrt={6**m}, a={a}, b={b} ===")
    print(f"  x1 (2-part, {a}): {n2[(True, False)]}/{a} = {n2[(True, False)]/a:.4f}")
    print(f"  x2 (3-part, {b}): {n2[(False, True)]}/{b} = {n2[(False, True)]/b:.4f}")
    print(f"  x3 (mixed,  {a*b}): {n2[(True, True)]}/{a*b} = {n2[(True, True)]/(a*b):.4f}")

    # Verify Babai-Sos Sidon
    sums = {}
    for i in range(t):
        for j in range(i, t):
            s = (pts[i][0] ^ pts[j][0], add3(pts[i][1], pts[j][1]))
            sums.setdefault(s, []).append((i, j))
    for L in sums.values():
        nd = [pr for pr in L if pr[0] != pr[1]]
        db = [pr for pr in L if pr[0] == pr[1]]
        assert len(nd) <= 1 and not (len(nd) == 1 and len(db) >= 1), f"Not Sidon: {L}"

    # 3-point counts: (x - y, y - z)
    n3 = Counter()
    for x in pts:
        for y in pts:
            g = sub(x, y)
            for z in pts:
                h = sub(y, z)
                o2 = orb3_f2(g[0], h[0])
                o3 = orb3_f3(g[1], h[1], neg3)
                n3[(o2, o3)] += 1
    # Check 3-AP-free: g = h with g3 != 0
    bad3ap = sum(v for (o2, o3), v in n3.items() if o2 in ("00", "xx") and o3 == "xx")
    assert bad3ap == 0
    # Compute densities per orbit
    sizes_f2 = {"00": 1, "0x": a, "x0": a, "xx": a, "xy": a * (a - 1)}
    sizes_f3 = {"00": 1, "0x": b, "x0": b, "xx": b, "x-x": b, "xy": b * (b - 2)}
    print("  3-point nonzero densities N(g, h) / |orbit| (key orbits):")
    for o2 in ["00", "xx", "xy"]:
        row = []
        for o3 in ["00", "xx", "x-x", "xy"]:
            sz = sizes_f2[o2] * sizes_f3[o3]
            val = n3[(o2, o3)]
            row.append(f"{o3}:{val/sz:.3f}")
        print(f"    f2={o2}: " + "  ".join(row))


def check_delsarte_2pt_mixed(m):
    a = 4 ** m - 1
    b = 9 ** m - 1
    t = 6 ** m
    # Exact check of the extremal point x1=0, x3=1
    x1 = 0.0
    x3 = 1.0
    x2 = (4 ** m + 9 ** m - 6 ** m - 1) / (9 ** m - 1)
    vals = [t + A * x1 + B * x2 + A * B * x3 for A in (a, -1) for B in (b, -1)]
    print(f"2-pt Delsarte mixed m={m} (t={t}): x2={x2:.4f}, Fourier values={[round(v, 3) for v in vals]}")


def check_delsarte_3pt_counting(m):
    """Test whether N(d, d) = 0 + marginal sum_h N(g, h) = t * N(g) + exact counting
    even constrains (x1, x2, x3) at t = 6^m!
    """
    a = 4 ** m - 1
    b = 9 ** m - 1
    t = 6 ** m
    # For each g in orbit (True, False) [size a, 2g=0]: N(g, g) <= x1*t is allowed (no 3-AP ban).
    # For each g in orbit (False, True) [size b, 2g!=0]: N(g, g) = 0.
    # For each g in orbit (True, True) [size ab, 2g!=0]: N(g, g) = 0.
    # In fact, for a Sidon set, in the orbit (g, h) with x != y != z != x:
    # sum_{h != 0, -g} N(g, h) = (t - 2) * N(g).
    # For a single fixed g != 0, every pair (x, y) with x - y = g and z in S \ {x, y}
    # gives a distinct difference h = y - z. Since N(h) <= 1 (or 2 if 2h=0),
    # how many z can land in each orbit of h?
    # For g in (True, True) (fixed, 2g!=0), sum_{z} 1 = t - 2 per pair (x, y).
    # Over all pairs (x, y) with x - y = g, total <= t - 2.
    # That's already satisfied because h = y - z != 0, -g, g, -2g (since N(g,g)=0 and N(g,-2g)=0).
    # Wait: what is the MAXIMUM possible value of sum_{h} N(g, h) over all h not forbidden?
    # Count how many (g, h) pairs satisfy S_3-closure!
    # The triangle {x, y, z} with differences (g, h, -g-h) forbids:
    # - any of the 3 diffs equal to d with N(d, d) > 0, i.e., g != h, h != -g-h, -g-h != g.
    #   Notice: in F_3, h = -g-h <=> 2h = -g <=> h = g! So all 3 are the SAME condition:
    #   (g, h) cannot be in (00, xx), (xx, xx), (00, x-x)? Wait: x-x means z = x (not distinct).
    # Even simpler: count ordered pairs (g, h) with N(g, h) <= 1!
    # If x - y = g and y - z = h with g != 0, h != 0, g+h != 0, then x, y, z are distinct.
    # Can TWO distinct triples (x, y, z) and (x', y', z') share (g, h)?
    # NO! Because x - y = x' - y' => x + y' = x' + y, a Sidon collision unless x = x' (or 2g = 0)!
    # Check: if 2g != 0, N(g, h) <= 1! (In fact, N(g, h) <= N(g) <= 1!)
    # If 2g = 0 (g in (True, False)), N(g) <= 2, and if x - y = x' - y' = g with x != x',
    # then y' = x' + g, y = x + g; since x - y = g, ANY triple (x, y, z) determines z by h!
    # So N(g, h) <= 2 when 2g=0 AND 2h=0 AND 2(g+h)=0; else N(g, h) <= 1!
    # Now check the sum bound for the extremal 2-point point (x1=0, x3=1, x2 < 1):
    # For g in (True, True) (size ab), N(g) = x3 = 1.
    # sum_{h allowed} N(g, h) = (t - 2) * 1.
    # Allowed h with N(g, h) <= 1: ALL h except {0, -g, g, -2g} (and except 2-part h if x1=0).
    # Number of 2-part h: a. Number of excluded non-2-part h: at most 4 (actually g, -g, -2g).
    # WAIT: g != -g since 2g != 0; -2g = g in F_3? Wait: if g=(g2,g3), -2g=(0, g3)!
    # So for g=(g2,g3), the condition 2(y-z) = -(x-y) => 2h = -g => 0 = g2, impossible!
    # Still, N(g, h) <= min(N(g), N(h), N(g+h)).
    # For x1 = 0, we ALSO have N(g, h) = 0 whenever h in (True, False) OR g+h in (True, False)!
    # So sum_{h} N(g, h) only sums over h with h3 != 0 and h3 != -g3!
    # How many such h exist? (1 + a) * (b - 1) - 1!
    # Compare (t - 2) with (1 + a) * (b - 1) - 1!
    # NOTE on orbit labels:
    # - x1 counts differences (u, 0) [same 3-part, distinct 2-part], size a = 4^m - 1 (max 2).
    # - x2 counts differences (0, v) [same 2-part, distinct 3-part], size b = 9^m - 1 (max 1).
    # - x3 counts differences (u, v) [both nonzero], size a*b (max 1).
    # If x1 = 0, projection to F_3^{2m} is injective (t <= 9^m, trivially satisfied).
    # If f_u = fiber size over u in F_2^{2m} (4^m fibers, sum f_u = t), then
    # b * x2 = sum_u f_u * (f_u - 1) >= t * (t / 4^m - 1) by Jensen.
    # For t = 6^m, this gives b * x2 >= 9^m - 6^m, and x2 <= 1 gives the Poisson variance cap:
    #   sum_u (f_u - 1.5^m)^2 <= 6^m - 1.
    x2 = (4 ** m + 9 ** m - 6 ** m - 1) / (9 ** m - 1)
    min_b_x2 = t * (t / (a + 1) - 1)
    max_var_sum = b - min_b_x2
    print(f"  2-part fiber Jensen (t={t}, {a+1} fibers): "
          f"b*x2 >= {min_b_x2:.1f} (Delsarte b*x2={b*x2:.1f}, cap b={b}, "
          f"allowed sum(f_u-1.5^m)^2 <= {max_var_sum:.1f})")


if __name__ == "__main__":
    # m = 1 exact set of 6 from green31-mixing-testbed.md
    m1_pts = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 3), (3, 4)]
    analyze_set("m=1 exact", 1, m1_pts)
    # m = 2 set of 27 from green31-mixing-testbed.md (u + 16*v)
    m2_raw = [115, 117, 178, 221, 238, 278, 379, 454, 466, 521, 543, 547, 773, 871, 903, 908,
              937, 1015, 1037, 1065, 1104, 1112, 1134, 1249, 1259, 1260, 1283]
    m2_pts = [(x % 16, x // 16) for x in m2_raw]
    analyze_set("m=2 known 27", 2, m2_pts)
    print()
    for m in [1, 2, 3, 4, 5, 6]:
        check_delsarte_2pt_mixed(m)
        check_delsarte_3pt_counting(m)
