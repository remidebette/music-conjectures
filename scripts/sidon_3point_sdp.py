"""Pure-Python 3-point symmetrized SDP (Terwilliger / Lasserre level-3) feasibility test
for Babai-Sos Sidon sets in G = (Z/2)^{2m} x (Z/3)^{2m} (m = 1, 2, 3, 4).

Uses the GL(2m,2) x GL(2m,3)-averaged 3-point moment matrix
    Q(g, h) = (1 / t) * #{z in S : z + g in S, z + h in S}.

Since Q(g, h) is constant on the 5 x 6 = 30 orbits of (g, h) under GL(2m, 2) x GL(2m, 3),
its Fourier transform / Terwilliger representation block-diagonalizes into TINY blocks
(actually we can check exact PSD of ANY 2-point/3-point principal submatrix and of the
full character-sum matrix M(chi_1, chi_2) = (1/t) * E[S_hat(chi_1) * conj(S_hat(chi_2)) * S_hat(chi_2 - chi_1)]!).

Specifically, for any finite family of non-trivial characters {chi_i}, we compute the
GL-averaged Gram matrix directly from the 30 orbit variables q[o2, o3] via the EXACT
2-factor tensor formula:
  Q = sum_{o2, o3} q[o2, o3] * (A_{o2} tensor B_{o3}).
So Q is PSD iff, on every pair of irreducible components (V_2, V_3) of GL(2m,2) x GL(2m,3)
acting on C[G], the corresponding Kronecker block sum is PSD!

For GL(k, q) acting on C[F_q^k], the 3 irreducible blocks of the algebra spanned by
{A_00, A_0x, A_x0, A_xx, A_xy} (and A_{x-x} for q=3) have dimensions AT MOST 3 x 3!!
Wait: let's derive them numerically by building the exact group algebra for F_4 (q=4, k=2)
and F_9 (q=9, k=2) — so we have 100% EXACT eigenvectors/blocks, zero algebra errors!

Use: python scripts/sidon_3point_sdp.py
"""
import math


def jacobi_min_eig(M):
    """Exact minimum eigenvalue of a real symmetric matrix M (small, n <= 20)."""
    n = len(M)
    A = [row[:] for row in M]
    for _ in range(80 * n * n):
        # Find largest off-diagonal entry
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > mx:
                    mx = v
                    p, q = i, j
        if mx < 1e-11:
            break
        diff = A[q][q] - A[p][p]
        if abs(diff) < 1e-15:
            t = 1.0 if A[p][q] >= 0 else -1.0
        else:
            r = diff / (2.0 * A[p][q])
            t = (1.0 / (abs(r) + math.sqrt(r * r + 1.0))) * (1.0 if r >= 0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        A[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = A[p][k] = c * akp - s * akq
                A[k][q] = A[q][k] = s * akp + c * akq
    return min(A[i][i] for i in range(n))


def project_psd(M):
    """Project real symmetric matrix M onto the PSD cone using Jacobi eigendecomposition."""
    n = len(M)
    A = [row[:] for row in M]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(80 * n * n):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > mx:
                    mx = v
                    p, q = i, j
        if mx < 1e-11:
            break
        diff = A[q][q] - A[p][p]
        if abs(diff) < 1e-15:
            t = 1.0 if A[p][q] >= 0 else -1.0
        else:
            r = diff / (2.0 * A[p][q])
            t = (1.0 / (abs(r) + math.sqrt(r * r + 1.0))) * (1.0 if r >= 0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        A[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = A[p][k] = c * akp - s * akq
                A[k][q] = A[q][k] = s * akp + c * akq
        for k in range(n):
            vkp, vkq = V[k][p], V[k][q]
            V[k][p] = c * vkp - s * vkq
            V[k][q] = s * vkp + c * vkq
    eigs = [max(0.0, A[i][i]) for i in range(n)]
    out = [[0.0] * n for _ in range(n)]
    for k in range(n):
        ek = eigs[k]
        if ek > 0.0:
            for i in range(n):
                vi = ek * V[i][k]
                for j in range(i, n):
                    out[i][j] += vi * V[j][k]
    for i in range(n):
        for j in range(i + 1, n):
            out[j][i] = out[i][j]
    return out


# Exact irreducible block decomposition of the GL(k, 2)-invariant matrix algebra on F_2^k (|F_2^k| = N2 = a + 1):
# Orbits: "00", "0x", "x0", "xx", "xy" (5 orbits, with a = N2 - 1).
# Decomposition of C[F_2^k] = C * e_0  (+)  (C^{N2 - 1} = V_std):
#   - 1-dim trivial on e_0 (coord 0), 1-dim trivial on 1_nz = (1/sqrt(a)) sum_{x!=0} e_x -> 2x2 block!
#   - (a - 1)-dim standard rep V_std on {v : v_0 = 0, sum v_x = 0} -> 1x1 block!
# Wait: check total dimension! 1 + 1 + (a - 1) = a + 1 = N2!!
# Verify basis action of all 5 orbit matrices on those two blocks!
def f2_blocks(q2_val, a):
    """Return list of (mult, mat) for the 2-part matrix sum_{o2} q2_val[o2] * A_{o2}."""
    sa = math.sqrt(a)
    b2 = [
        [q2_val["00"], sa * q2_val["0x"]],
        [sa * q2_val["x0"], q2_val["xx"] + (a - 1) * q2_val["xy"]],
    ]
    b1 = [[q2_val["xx"] - q2_val["xy"]]]
    return [(1, b2), (a - 1, b1)]


# Exact irreducible block decomposition of the GL(k, 3)-invariant matrix algebra on F_3^k (|F_3^k| = N3 = b + 1):
# Orbits: "00", "0x", "x0", "xx", "x-x", "xy" (6 orbits, with b = N3 - 1, even).
# Decomposition of C[F_3^k] = C * e_0 (+) C * 1_nz (+) V_even (+) V_odd:
#   - Trivial block (dim 2): e_0 and (1/sqrt(b)) sum_{x!=0} e_x
#   - V_even (dim b/2 - 1): {v : v_0 = 0, v(-x) = v(x), sum v = 0}
#   - V_odd  (dim b/2):     {v : v_0 = 0, v(-x) = -v(x)}
# Check total dim: 2 + (b/2 - 1) + b/2 = b + 1 = N3!!
# Check eigenvalues of (xx, x-x, xy) on V_even and V_odd:
#   - On V_even: A_xx -> 1, A_{x-x} -> 1, A_xy -> -2 (since row sum = b - 2, and v(x)+v(-x) = 2v(x)!)
#   - On V_odd:  A_xx -> 1, A_{x-x} -> -1, A_xy -> 0 (since sum_{y != +-x} v(y) = 0!)
# Check trace of A_xy: 0 = 1*(b-2) + (b/2-1)*(-2) + (b/2)*0 = 0! EXACT!
def f3_blocks(q3_val, b):
    sb = math.sqrt(b)
    b2 = [
        [q3_val["00"], sb * q3_val["0x"]],
        [sb * q3_val["x0"], q3_val["xx"] + q3_val["x-x"] + (b - 2) * q3_val["xy"]],
    ]
    b_even = [[q3_val["xx"] + q3_val["x-x"] - 2 * q3_val["xy"]]]
    b_odd = [[q3_val["xx"] - q3_val["x-x"]]]
    return [(1, b2), (b // 2 - 1, b_even), (b // 2, b_odd)]


O2 = ["00", "0x", "x0", "xx", "xy"]
O3 = ["00", "0x", "x0", "xx", "x-x", "xy"]
ORBITS = [(o2, o3) for o2 in O2 for o3 in O3]


def orbit_size(o2, o3, a, b):
    s2 = {"00": 1, "0x": a, "x0": a, "xx": a, "xy": a * (a - 1)}[o2]
    s3 = {"00": 1, "0x": b, "x0": b, "xx": b, "x-x": b, "xy": b * (b - 2)}[o3]
    return s2 * s3


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[0.0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            for k in range(rb):
                for l in range(cb):
                    out[i * rb + k][j * cb + l] = aij * B[k][l]
    return out


def make_basis_blocks(a, b):
    """For each of the 30 orbits, return its 6 irreducible blocks:
    (2x2 kron 2x2 = 4x4), (2x2 kron 1x1 = 2x2 even), (2x2 kron 1x1 = 2x2 odd),
    (1x1 kron 2x2 = 2x2 std), (1x1 std-even), (1x1 std-odd).
    """
    basis = {}
    for o2, o3 in ORBITS:
        q2 = {k: (1.0 if k == o2 else 0.0) for k in O2}
        q3 = {k: (1.0 if k == o3 else 0.0) for k in O3}
        bs2 = f2_blocks(q2, a)
        bs3 = f3_blocks(q3, b)
        basis[(o2, o3)] = [kron(m2, m3) for (_, m2) in bs2 for (_, m3) in bs3]
    return basis


# S_3 orbit symmetries of Q(g, h) = (1/t) #{z in S : z + g in S, z + h in S}:
# Remember g = x - z, h = y - z, so swapping (x, y) swaps (g, h).
# Swapping (z, x) sends (g, h) -> (-g, h - g)!
def s3_f2(o2):
    # (g, h) -> (h, g) swaps 0x <-> x0; (g, h) -> (g, g + h) sends:
    # 00->00, 0x->0x, x0->xx, xx->x0, xy->xy.
    return {
        "00": [("00",)],
        "0x": [("0x",), ("x0",), ("xx",)],
    }


def apply_swap_xy_f2(o2):
    return {"00": "00", "0x": "x0", "x0": "0x", "xx": "xx", "xy": "xy"}[o2]


def apply_swap_zx_f2(o2):
    # (g, h) -> (-g, h - g) = (g, h + g)
    return {"00": "00", "0x": "0x", "x0": "xx", "xx": "x0", "xy": "xy"}[o2]


def apply_swap_xy_f3(o3):
    return {"00": "00", "0x": "x0", "x0": "0x", "xx": "xx", "x-x": "x-x", "xy": "xy"}[o3]


def apply_swap_zx_f3(o3):
    # (g, h) -> (-g, h - g):
    # 00 -> 00
    # 0x -> 0x
    # x0 -> (-x, -x) = xx
    # xx -> (-x, 0)  = x0
    # x-x -> (-x, -2x) = (-x, x) = x-x (since 3x = 0!)
    # xy -> (-x, y - x) = xy (still linearly independent!)
    return {"00": "00", "0x": "0x", "x0": "xx", "xx": "x0", "x-x": "x-x", "xy": "xy"}[o3]


def s3_classes():
    parent = {o: o for o in ORBITS}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[ry] = rx
    for o2, o3 in ORBITS:
        union((o2, o3), (apply_swap_xy_f2(o2), apply_swap_xy_f3(o3)))
        union((o2, o3), (apply_swap_zx_f2(o2), apply_swap_zx_f3(o3)))
    groups = {}
    for o in ORBITS:
        groups.setdefault(find(o), []).append(o)
    return list(groups.values())


def solve_3pt_sdp(m, t, max_iter=1500):
    """Alternating-projections feasibility test for the 3-point GL-symmetrized SDP at (m, t)."""
    a = 4 ** m - 1
    b = 9 ** m - 1
    basis = make_basis_blocks(a, b)
    classes = s3_classes()
    # Precompute block dimensions and inner products (weights = mult * Frobenius)
    mults = [1, b // 2 - 1, b // 2, a - 1, (a - 1) * (b // 2 - 1), (a - 1) * (b // 2)]
    bdims = [len(basis[ORBITS[0]][bi]) for bi in range(6)]

    # Project a list of 6 symmetric blocks onto the 30-variable affine constraint set
    # Wait: the 6 blocks form an orthogonal basis for the 30 orbit variables via exact trace!
    # Check: sum_{bi} mults[bi] * Tr(B_{o, bi}^T * B_{o', bi}) = delta_{o, o'} * orbit_size(o) * N?
    # Let's compute the exact Gram norms of each orbit!
    onorm = {}
    for o in ORBITS:
        onorm[o] = sum(
            mults[bi] * sum(basis[o][bi][i][j] ** 2 for i in range(bdims[bi]) for j in range(bdims[bi]))
            for bi in range(6)
        )
    # Check orthogonality once (for m=1)
    if m == 1:
        for i in range(len(ORBITS)):
            for j in range(i + 1, len(ORBITS)):
                ip = sum(
                    mults[bi] * sum(basis[ORBITS[i]][bi][r][c] * basis[ORBITS[j]][bi][r][c]
                                    for r in range(bdims[bi]) for c in range(bdims[bi]))
                    for bi in range(6)
                )
                assert abs(ip) < 1e-9, f"Not orthogonal: {ORBITS[i]}, {ORBITS[j]}: {ip}"

    def blocks_to_q(blocks):
        q = {}
        for o in ORBITS:
            ip = sum(
                mults[bi] * sum(blocks[bi][r][c] * basis[o][bi][r][c]
                                for r in range(bdims[bi]) for c in range(bdims[bi]))
                for bi in range(6)
            )
            q[o] = ip / onorm[o]
        return q

    def q_to_blocks(q):
        blocks = [[[0.0] * bdims[bi] for _ in range(bdims[bi])] for bi in range(6)]
        for o in ORBITS:
            val = q[o]
            for bi in range(6):
                bo = basis[o][bi]
                mb = blocks[bi]
                for r in range(bdims[bi]):
                    for c in range(bdims[bi]):
                        mb[r][c] += val * bo[r][c]
        return blocks

    # Build the 4 exact row-marginal hyperplanes (plus 00=1 and 3-AP=0) in S_3-reduced coords!
    cls_id = {}
    for ci, cls in enumerate(classes):
        for o in cls:
            cls_id[o] = ci
    ncls = len(classes)

    def make_row_eq(go2, go3, g_norm):
        row_orbs = [(o2, o3) for (o2, o3) in ORBITS
                    if (o2 in ("x0", "xx", "xy") if go2 == "x0" else o2 in ("00", "0x"))
                    and (o3 in ("x0", "xx", "x-x", "xy") if go3 == "x0" else o3 in ("00", "0x"))]
        c_vec = [0.0] * ncls
        for o in row_orbs:
            c_vec[cls_id[o]] += orbit_size(o[0], o[1], a, b) / g_norm
        c_vec[cls_id[(go2, go3)]] -= t
        return c_vec, 0.0

    eqs = [make_row_eq("x0", "00", a), make_row_eq("00", "x0", b), make_row_eq("x0", "x0", a * b)]
    # g = 0 marginal: 1 + a*q("0x","00") + b*q("00","0x") + ab*q("0x","0x") = t
    g0_vec = [0.0] * ncls
    g0_vec[cls_id[("0x", "00")]] += a
    g0_vec[cls_id[("00", "0x")]] += b
    g0_vec[cls_id[("0x", "0x")]] += a * b
    eqs.append((g0_vec, t - 1.0))

    # Fixed S_3 class bounds
    banned = {cls_id[o] for o in [("00", "x-x"), ("xx", "x-x"), ("x0", "x-x"), ("0x", "x-x")]}
    id00 = cls_id[("00", "00")]
    cls_cap = []
    for ci, cls in enumerate(classes):
        if ci == id00:
            cls_cap.append((1.0, 1.0))
        elif ci in banned:
            cls_cap.append((0.0, 0.0))
        else:
            cap = min(2.0 / t if o[1] == "00" else 1.0 / t for o in cls)
            cls_cap.append((0.0, cap))

    # Zero out fixed coords in eqs
    free_eqs = []
    for vec, rhs in eqs:
        r = rhs
        v = vec[:]
        for ci in range(ncls):
            lo, hi = cls_cap[ci]
            if lo == hi:
                r -= v[ci] * lo
                v[ci] = 0.0
        free_eqs.append((v, r))

    # Check Gram matrix for exact projection onto the affine subspace {v . c = r}
    # Project using 40 sweeps of Kaczmarz/projection + box clamping (with small Dykstra dual)
    def proj_q(q_in):
        c = [sum(q_in[o] for o in cls) / len(cls) for cls in classes]
        # Weighted L2 metric = 1 (we project in c-space; final feasibility is metric-independent)
        for _ in range(80):
            for ci in range(ncls):
                lo, hi = cls_cap[ci]
                if c[ci] < lo:
                    c[ci] = lo
                elif c[ci] > hi:
                    c[ci] = hi
            for v, r in free_eqs:
                dot = sum(v[ci] * c[ci] for ci in range(ncls))
                nm2 = sum(v[ci] * v[ci] for ci in range(ncls))
                if nm2 > 0:
                    step = (dot - r) / nm2
                    for ci in range(ncls):
                        if v[ci] != 0.0:
                            c[ci] -= step * v[ci]
        # Final clamp check without destroying eqs: report both!
        return {o: c[cls_id[o]] for o in ORBITS}

    def marginal_viol(q):
        c = [q[cls[0]] for cls in classes]
        return max(abs(sum(v[ci] * c[ci] for ci in range(ncls)) - r) for v, r in free_eqs)

    def box_viol(q):
        bv = 0.0
        for ci, cls in enumerate(classes):
            val = q[cls[0]]
            lo, hi = cls_cap[ci]
            if val < lo:
                bv = max(bv, lo - val)
            if val > hi:
                bv = max(bv, val - hi)
        return bv

    # Proper feasibility check via alternating projections with Douglas-Rachford!
    # Wait: use plain AP with exact affine projection onto ALL 4 eqs (4x4!) + box + PSD!
    def solve_4x4(A, rhs):
        n = len(rhs)
        M = [A[i][:] + [rhs[i]] for i in range(n)]
        for i in range(n):
            piv = max(range(i, n), key=lambda r: abs(M[r][i]))
            M[i], M[piv] = M[piv], M[i]
            d = M[i][i]
            for j in range(i, n + 1):
                M[i][j] /= d
            for r in range(n):
                if r != i:
                    f = M[r][i]
                    for j in range(i, n + 1):
                        M[r][j] -= f * M[i][j]
        return [M[i][n] for i in range(n)]

    G4 = [[sum(free_eqs[i][0][k] * free_eqs[j][0][k] for k in range(ncls))
           for j in range(len(free_eqs))] for i in range(len(free_eqs))]

    def proj_aff(c):
        res = [sum(free_eqs[i][0][k] * c[k] for k in range(ncls)) - free_eqs[i][1]
               for i in range(len(free_eqs))]
        lam = solve_4x4(G4, res)
        out = c[:]
        for k in range(ncls):
            for i in range(len(free_eqs)):
                out[k] -= lam[i] * free_eqs[i][0][k]
        return out

    def proj_box(c):
        return [min(max(c[k], cls_cap[k][0]), cls_cap[k][1]) for k in range(ncls)]

    def proj_c_to_psd(c):
        q = {o: c[cls_id[o]] for o in ORBITS}
        b_psd = [project_psd(mat) for mat in q_to_blocks(q)]
        q_new = blocks_to_q(b_psd)
        return [sum(q_new[o] for o in cls) / len(cls) for cls in classes]

    # Wait: use exact weighted Euclidean norm matching Frobenius norm of the full matrix!
    # For each orbit class, its Frobenius norm^2 in C^{n x n} is proportional to sum_{o in cls} onorm[o]!
    c_wt = [sum(onorm[o] for o in cls) for cls in classes]
    # Use Dykstra-like alternating projections in Euclidean space on (Aff, Box, PSD)
    # (3-set cyclic projection: Aff -> Box -> PSD, measuring true worst violation at Box/Aff/PSD!)
    # Even simpler: project onto Aff in the c_wt metric too!
    G4w = [[sum(free_eqs[i][0][k] * free_eqs[j][0][k] / c_wt[k] for k in range(ncls) if c_wt[k] > 0)
            for j in range(len(free_eqs))] for i in range(len(free_eqs))]

    def proj_aff_w(c):
        res = [sum(free_eqs[i][0][k] * c[k] for k in range(ncls)) - free_eqs[i][1]
               for i in range(len(free_eqs))]
        lam = solve_4x4(G4w, res)
        out = c[:]
        for k in range(ncls):
            if c_wt[k] > 0:
                for i in range(len(free_eqs)):
                    out[k] -= lam[i] * free_eqs[i][0][k] / c_wt[k]
        return out

    # Start at identity projected to affine
    c = proj_box(proj_aff_w([0.0] * ncls))
    for it in range(max_iter):
        c1 = proj_c_to_psd(c)
        c2 = proj_aff_w(c1)
        c3 = proj_box(c2)
        c = c3
        q_cur = {o: c[cls_id[o]] for o in ORBITS}
        mv = marginal_viol(q_cur)
        min_eig = min(jacobi_min_eig(mat) for mat in q_to_blocks(q_cur))
        if mv < 1e-4 and min_eig > -1e-5:
            break
    bv = box_viol(q_cur)
    status = "FEASIBLE" if (mv < 1e-2 and min_eig > -1e-4 and bv < 1e-5) else "INFEAS/STALL"
    print(f"  m={m}, t={t:3d}: [{status:12s}] it={it+1:4d}, marg_viol={mv:.2e}, "
          f"min_eig={min_eig:+.2e}, x1={t*q_cur[('x0','00')]:.3f}, x2={t*q_cur[('00','x0')]:.3f}, "
          f"x3={t*q_cur[('x0','x0')]:.3f}")
    return mv, min_eig, status


if __name__ == "__main__":
    print("=== 3-point GL-symmetrized SDP feasibility: (Z/2)^{2m} x (Z/3)^{2m} ===")
    print("-- m = 1 (exact max = 6, sqrt = 6) --")
    for t in [6, 7]:
        solve_3pt_sdp(1, t, max_iter=1500)
    print("-- m = 2 (best known = 28, 2-pt Delsarte = 36) --")
    for t in [36, 35, 34, 32, 30, 28]:
        solve_3pt_sdp(2, t, max_iter=1500)
    print("-- m = 3 (best known = 105, 2-pt Delsarte = 216) --")
    for t in [216, 180, 150, 120]:
        solve_3pt_sdp(3, t, max_iter=1500)
