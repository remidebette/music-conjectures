# (S_Delta) and Gap 1 at k = 4 (on paper, not refereed)

Notation of bci-2m-squarefree-proof.md, bci-2m-nga.md, bci-2m-r1-gap1.md. k = 4,
n = 2 q p2 p3 p4, V = Z_{p2} x Z_{p3} x Z_{p4}. Case (b) at the bottom: half eta CN with row Y,
half eta' NC with rows R_w (w in Z_q), M = note class 1 u block class eta. Delta' = Delta_N =
c'^N t^{-N}, N = p2 p3 (odd): fixes the classes, y1-multiplier m on both classes of M, m^{-1} on
both classes of M^c. On a note 2-fibre f of M it acts on V by F_f in W_{>=2}, on a block 2-fibre
f' by G_{f'}.

L_Y = levels seen by Y; L_NC = levels seen by some R_w; L1 = L_Y n L_NC; L0 = L_Y \ L_NC.

## 0. Verdict

(S_Delta) as stated (Delta itself, exponent 1) is not proved here, and it is not needed: Gap 1
closes at k = 4 by a different Psi. An odd power of Delta_N, taken on M only, with the L0 levels
put back, composed with a global power of Delta_N. No failure configuration arises, so there is
no BCI counterexample candidate to test.

## 1. Two descent lemmas (any k)

(D_Y) For every note 2-fibre f of M, the L_Y-components of F_f(z) depend only on z_{L_Y} and not
on f. The same holds for G_{f'} on block class eta.
Proof. Every row of half eta is Y. So Delta' carries the pair (f, g), g any block 2-fibre of
class 1+eta, to a pair with row Y: G_g(z + Y) = F_f(z) + Y for all z, f, g. For v in Per(Y),
z + v + Y = z + Y, so F_f(z + v) - F_f(z) is in Per(Y). The right side does not depend on f, so
F_f(z) mod Per(Y) does not depend on f (Y is aperiodic modulo Per(Y)). Block class eta: use the
Y-edges from note class 0. QED

(D_NC) For every note 2-fibre f of M, the L_NC-components of F_f(z) depend only on z_{L_NC}.
The same holds for G_{f'}.
Proof. G_{f'}(z + R_w) = F_f(z) + R_{w*}, with w* = m w + c, for f' = f + w. P_NC = intersection
of all Per(R_w) = product of the Z_{p_l} with l not in L_NC. For v in P_NC the left side is
unchanged, so F_f(z + v) - F_f(z) is in Per(R_{w*}) for every w*, hence in P_NC. QED

Combined: the L1-components of F_f(z) are a function f1(z_{L1}), the same for all f in note
class 1. Likewise g1 on block class eta. (A function that depends only on z_A and only on z_B
depends only on z_{A n B}.)

## 2. Multiplier 1 at the levels in L1

For l in L1: Y sees l at every w, which gives 0 x Z_q in H_l. An NC row sees l from the other
half, which gives an element with epsilon = 1. By (H), H_l contains Z_2 x Z_q. So the number of
l-components c_l divides p2 ... p_{l-1}, which divides N.

<c'> is regular on the note l-components. The multipliers of c' are constant on components,
with product 1 around the orbit (4.2*_l and 6.2*_l; also needed: c' maps N*_l-pairs to
N*_l-pairs). So Delta_N has level-l multiplier 1 on every fibre: N steps make N/c_l full
orbits. At k = 4 this holds at l = 2 (R1, its Step 5), l = 3 (level k-1) and l = 4 (level k).

So f1 and g1 are unitriangular maps of V_{L1}: at each level, a translation by a function of
the lower L1-coordinates. Their order divides e := prod_{l in L1} p_l, which is odd.

## 3. The construction

Psi_M(P) = Delta'^e(P) with its L0-coordinates replaced by those of P, for P in M;
Psi_M = id off M. Psi = Delta'^x o Psi_M, with x = (1 - e)/2.

- Psi_M is a bijection, triangular in the coordinates.
- Inside M. Psi_M = T o Delta'^e, where T changes only L0-coordinates. No NC row sees them, so
  T is an automorphism of Gamma_M, and so is Psi_M.
- Inside M^c. The identity.
- Between M and M^c. Only Y-edges, which do not see y1. On M, the L_Y-coordinates of Psi_M(P)
  are those of P: the L0 ones by construction; the L1 ones because the L1-part of Delta'^e on M
  is f1^e = id (resp. g1^e), since every factor has L1-part f1. So points move inside their
  Per(Y)-cosets: kept (Gap 1 "iff").
- Psi fixes the classes, keeps every fibre system and is affine in y1. Its multipliers are
  m^{x+e} on M and m^{-x} off M, with ratio m^{2x+e} = m: this is the ratio form (r1gap1 (a)).
  So the class dies. This works for ord(m) even as well (exactly the case r1gap1 (b) left open).
  Psi_M lies outside <c', t>, as r1gap1 (b) requires.

Gap 1 is closed for k = 4, in every configuration. This includes the "open case" (l in {3, 4},
H_l misses Z_{p2}, several intermediate tuples) and the 2310 probe of r1gap1, where e = 11 or
77 and x = -5 or -38. For general k, Gap 1 needs only the multiplier half of gap R (4.2*_l,
6.2*_l) at the levels in L1 n [2, k-2]. It does not need the shift half.

Remark on (S_Delta) itself, in the open case for l = 4. c' acts on y2 by one translation (the
seen y4-pairs lie in one layer; the chain note 0 -Y- block eta -NC- note 1 connects Z_{2q}; and
mu = 1 because c'^{2q} is a non-zero translation). So Delta_N fixes every y2-layer. (S_Delta)
for e = 1 then says h_1(a) = h'_eta(a) for the level-4 shifts in each layer a. This is not
derived here, and it is not needed.

## 4. Lemma 5.1 at k = 4 (outline)

Mixed half eta: Delta has y1-multipliers alpha != alpha' on its two classes. c'^2 has y1-maps that
are translations delta, delta' != 0. If delta != delta', take zeta = c'^2; otherwise take
zeta = Delta c'^2 Delta^{-1} (translations alpha delta, alpha' delta). In both cases zeta fixes the
classes and moves the rows of the half by u != 0. This is the core statement of case (c):

(K) If a class-fixing zeta in {c'^2, Delta c'^2 Delta^{-1}} moves row w of a half to row w + u,
u != 0, then the half is constant.

Proof outside nesting:
1. One W-kind for all rows (u generates Z_q).
2. A power zeta^{2N}, with exponent prime to q, has multiplier 1 at the seen levels, where
   H_l contains 0 x Z_q. By D_NC applied to the half, only seen levels matter.
3. R1 gives one translation per pair: R_{w+u'} = R_w + v(y, w).
4. Hom(Z_q, Z_{p_l}) = 0 coordinatewise makes v constant. q steps then give qv in Per, so v is
   in Per by (P2), and the rows are equal.

Nested rows (the y3-dependent lambda_y of nga 2(b)): steps 3-4 must run layer by layer, with
the 2qrp Gap-A "unit slope" step. This is written in outline only. The doubly nested case
(H_4 misses Z_{p2} and Z_{p3}) should be written out. Case (c) is (K) for c'^2.

## 5. Gap 2, |W| = 1, H_4 containing Z_{p3}

B-row Z_{p2} x X, X = ({w} x S) u (T x Z_{p4}). theta (unitriangular above level 2, fixing the
pair) must send the only non-trivial y3-difference w to itself. So the y3-shifts are one value
sigma on both fibres. S aperiodic gives h'(s', y3 + w) = h(s, y3) for all s, s', y3. On the
pair, theta is therefore
  eps = (y3 + sigma, y4 + h(y3)) on notes, and tau_w eps tau_w^{-1} on blocks.
This is the nga 2(e) group Q, with a y3-frame shift w.

Cluster assembly, sketched: put offsets o on the 2-fibres of a cluster with
o(f') - o(f) = w on each B-edge. Either the frames are consistent, and the 2qrp section 7 runs
with Q in frame coordinates; or a cycle has holonomy c != 0, then h(y + c) = h(y), so h is
constant and the |W| >= 2 argument applies.

Not checked: the N*_2-pairs inside a cluster whose y4-slices sit at y3-differences other than
the frame's. theta moves y2 there, and the ord(phi) argument meets h as a function.

## 6. Status of k = 4

Closed: gap R (R1); Gap 1 (sections 1-3); the generic-level parts listed in section 12.
Remaining: (K) in nested configurations (for Lemma 5.1 and case (c)), and the cluster check of
Gap 2 (section 5). So BCI_4 is not yet proved on paper, but what remains is narrow and has
no known obstruction.

## 7. What remains for k >= 5

- Gap R in shift form, (C_j) for 2 <= j <= k-2 (R2). Rows with two or more intermediate
  coordinates; stabilisers in W_{>=j+1} that are not translation groups; nests at several
  depths.
- Gap 1: only 4.2*_l and 6.2*_l (multiplier form) at the levels in L1 below k - 1.
- Gap 2 at i <= k-3: a cocycle on two or more intermediate coordinates.
- (K) at the bottom with deeper nests.
- 8.3 needs 6.2*_l and 4.4*_l for l > i at every i <= k-3.
