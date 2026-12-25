# (S_Delta) and Gap 1 at k = 4 (on paper)

Refereed with the k = 4 proof (last section of bci-2m-squarefree-proof.md), for every k with the
referee of bci-2m-k5.md (its section 9), and in the end-to-end read of the general-k chain
(main text, "What was refereed"); the computation that the class dies (section 3) was written in
after that read and has not been re-read by a referee. Sections 4-6 now point to
bci-2m-k4-rest.md.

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
- Psi fixes the classes, keeps every fibre system and is affine in y1. Its y1-multipliers are
  a = m^{x+e} on both classes of M and b = m^{-x} on both classes of M^c, so a/b = m^{2x+e} = m.
- The class dies (the computation, written in after the end-to-end read of the general-k
  chain; main text 8.4, case (b), item 4). The NC half eta' is not mixed (m'_{eps+eta'} =
  m_eps), so c' has y1-multiplier m going from M^c into M and m^{-1} from M to M^c, on notes
  (note class 0 to 1: m_0 = m; 1 to 0: m_1 = m^{-1}) and on blocks (block class eta' to eta:
  m'_{eta'} = m_0 = m; eta to eta': m'_eta = m'_{1+eta'} = m_1 = m^{-1}). The killing criterion
  of 2qrp section 5 conjugates as Psi^{-1} c' Psi. From M^c into M its y1-multiplier is
  a^{-1} m b = 1, from M to M^c it is b^{-1} m^{-1} a = 1. So all y1-multipliers of
  Psi^{-1} c' Psi are 1, and the class vanishes. (The 2qrp criterion is the case a = m, b = 1;
  the ratio form was asserted in r1gap1 (a), superseded, without this computation.) This works
  for ord(m) even as well (exactly the case r1gap1 (b) left open). Psi_M lies outside <c', t>,
  as r1gap1 (b) requires.

For every k the same construction runs with N = p2 ... p_{k-1} and e = prod_{l in L1} p_l
(main text 8.4, case (b), where it is stated once for general k).

Gap 1 is closed for k = 4, in every configuration. This includes the "open case" (l in {3, 4},
H_l misses Z_{p2}, several intermediate tuples) and the 2310 probe of r1gap1, where e = 11 or
77 and x = -5 or -38. For general k, Gap 1 needs only the multiplier half of gap R (4.2*_l,
6.2*_l) at the levels in L1 n [2, k-2]. It does not need the shift half.

Remark on (S_Delta) itself, in the open case for l = 4. c' acts on y2 by one translation (the
seen y4-pairs lie in one layer; the chain note 0 -Y- block eta -NC- note 1 connects Z_{2q}; and
mu = 1 because c'^{2q} is a non-zero translation). So Delta_N fixes every y2-layer. (S_Delta)
for e = 1 then says h_1(a) = h'_eta(a) for the level-4 shifts in each layer a. This is not
derived here, and it is not needed.

## 4. Lemma 5.1 at k = 4: the zeta (proof in bci-2m-k4-rest.md)

Mixed half eta: Delta has y1-multipliers alpha != alpha' on its two classes. c'^2 has y1-maps that
are translations delta, delta' != 0. If delta != delta', take zeta = c'^2; otherwise take
zeta = Delta c'^2 Delta^{-1} (translations alpha delta, alpha' delta). In both cases zeta fixes the
classes and moves the rows of the half by u != 0. This is the core statement of case (c):

(K) If a class-fixing zeta in {c'^2, Delta c'^2 Delta^{-1}} moves row w of a half to row w + u,
u != 0, then the half is constant.

Its proof is bci-2m-k4-rest.md section 1, in every configuration (nested, doubly nested and
locally nested). The outline that stood here (steps 1-4 outside nesting, layer by layer for
nested rows) is superseded by it and removed.

## 5. Gap 2, |W| = 1, H_4 containing Z_{p3} (superseded)

Superseded by bci-2m-k4-rest.md section 2: the nested slice ({w} x S) u (T x Z_{p4}) has shape S
there, theta does not depend on y2 above level 2, and the assembly needs no frames. The frame
sketch and the "not checked" item that stood here are removed.

## 6. Status of k = 4 (superseded)

Superseded by bci-2m-k4-rest.md section 4: (K) and the Gap 2 cluster check are written there, so
BCI_4 is proved on paper given the cited results (refereed end to end; the repairs are not
refereed). What this note proves (Gap 1, sections 1-3) is unchanged.

## 7. What remains for k >= 5

- Gap R in shift form, (C_j) for 2 <= j <= k-2 (R2). Rows with two or more intermediate
  coordinates; stabilisers in W_{>=j+1} that are not translation groups; nests at several
  depths.
- Gap 1: only 4.2*_l and 6.2*_l (multiplier form) at the levels in L1 below k - 1.
- Gap 2 at i <= k-3: a cocycle on two or more intermediate coordinates.
- (K) at the bottom with deeper nests.
- 8.3 needs 6.2*_l and 4.4*_l for l > i at every i <= k-3.
