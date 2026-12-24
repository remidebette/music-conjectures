# The rest of k = 4: (K), the Gap 2 cluster check, the R1 line (on paper, not refereed)

Notation of bci-2m-squarefree-proof.md, bci-2m-nga.md, bci-2m-r1-gap1.md, bci-2m-gap1-k4.md.
k = 4, n = 2 q p2 p3 p4, V = Z_{p2} x Z_{p3} x Z_{p4}, coordinates above level 1 written
(s, x, z) = (y2, y3, y4).

## 0. Lemma T (twin criterion; any k, any level l)

Let F be a note l-fibre and F' a block l-fibre, joined by the level-l row A_D. Call two points of F
F'-twins when they have the same neighbours in F'. Then: A_D is constant in y_l iff every F'-twin
class of F meets every (l+1)-fibre of F.

Proof. If A_D = Z_{p_l} x X, the points (s, z) and (s', z) are twins. Conversely, let (0, z) be a
  twin
of (1, z*). Comparing neighbourhoods slice by slice gives A_{D,e} = A_{D,e-1} + c for every e, with
c = z* - z. After p_l steps, p_l c is in Per(A_{D,0}). By (P2), c is in Per(A_{D,0}), so all slices
are equal. QED

The criterion uses only edges and the l- and (l+1)-fibres. So **every automorphism that keeps the
fibre systems maps N*_l-pairs to N*_l-pairs, and maps rows that see y_l to rows that see y_l**, for
every k. This is the "constant rows stay constant" half of (C_j), now with no condition. Here it is
used to show that all rows of a half see the same set of levels.

## 1. Statement (K), in every configuration

(K) Let zeta be in {c'^2, Delta c'^2 Delta^-1}. Suppose zeta fixes the classes and acts on y1 by
translations delta (note class 0) and delta' (block class kappa), with u = delta' - delta != 0.
Then half kappa is constant.

Proof.
1. *Seen levels.* zeta maps the pair (y, y + w) to (y + delta, y + w + delta'), so it maps row w to
   row w + u. By Lemma T and because u generates Z_q, all rows R_w see the same set L of levels.
   Let P = prod_{l not in L} Z_{p_l}, the common period. D_NC (gap1-k4 section 1, whose proof works
   for any uniform map that maps pairs of the half to pairs of the half) shows that the fibre maps
   descend to V_L = V / P. They land in W(V_L), with the same multipliers at the levels in L.
2. *Multiplier 1.* Take l in L. Rows R_w and R_{w'} with w != w' both see l, so H_l contains a
   position difference whose y1-coordinate is nonzero. By (H), H_l contains Z_q. So c_l divides
   2 p2 ... p_{l-1}. Put N = p2 p3, which is odd and prime to q. Then gamma^{2N} fixes every
   l-component, for gamma = c'. It commutes with gamma^{2 m_{<l}}, which is a translation
   rho != 0 that is constant on l-components (6.2*_l). So its level-l multiplier is 1 on every
   l-fibre. For zeta = Delta c'^2 Delta^-1, take g = Delta c'^{2N} Delta^-1. Its multiplier is
   lambda_Delta(c'^{2N} F) / lambda_Delta(F) = 1, because Delta = c' t^-1 has multipliers that
   are constant on components (4.2*_l). At k = 4, 6.2*_l and 4.2*_l hold for l = 2 (R1), l = 3
   (level k-1) and l = 4 (level k). Put g = zeta^N in the first case. In both cases g moves the
   rows by Nu != 0, and its fibre maps on V_L lie in U_L. U_L is the unitriangular group of V_L;
   its order is a product of the p_l, so it is prime to q.
3. *Sylow.* Let Gamma be the graph with note class 0 and block class kappa as vertices and the
   half-kappa edges as edges, on Z_q x V_L, so (y, v) ~ (y', v') iff v' - v is in R_{y'-y}. Let K
   be the group of automorphisms of Gamma of the following form: notes go (y, v) -> (y + a, A_y v)
   and blocks go (y', v') -> (y' + a', B_{y'} v'), with A_y and B_{y'} in U_L.
   - The map K -> Z_q^2, sending an element to (a, a'), is a homomorphism. Its image contains
     (1, 1), from tau_1, the pure y1-translation t^j with j = 0 mod 2 p2 p3 p4 and j = 1 mod q. It
     also contains (N delta, N delta'), from g. So the image is all of Z_q^2.
   - The kernel K_0 embeds in U_L^q x U_L^q, so its order is prime to q.
   - A Sylow q-subgroup Q that contains tau_1 has order q^2. It is abelian, and isomorphic to
     Z_q^2.
   - Take zeta_0 in Q over (0, u). It commutes with tau_1, so its A and B do not depend on y.
   - zeta_0^q = id. On notes this gives A^q = id, so A = id. On blocks (a' = u) it gives B^q = id,
     so B = id. Both follow because the orders of A and B divide |U_L|, which is prime to q.
   - So zeta_0 is the identity on notes and the shift y' -> y' + u on blocks. As an automorphism
     it gives R_w = R_{w+u} for all w. QED

The proof does not split by configuration: nested, doubly nested and locally nested cases are
all covered, and spiral multipliers (q | p_l - 1) are removed by step 2. Lemma 5.1 is (K) for the
zeta of gap1-k4 section 4. Case (c) is (K) for c'^2. For general k, (K) needs only 6.2*_l and
4.2*_l (the multiplier form) at the levels in L, which is the same input as Gap 1.

## 2. Gap 2 at level i = 2: the cluster check

theta = theta_{a,b} fixes every 2-fibre and has multiplier 1 at levels 3 and 4 on the fibres of a
cluster K (by the rule; when H_4 contains Z_{p3}, theta F stays in the 4-component of F, since the
B-row gives H_4 ⊇ Z_{p2}). On a fibre f, theta acts by s -> phi_f(s), x -> x + b_f(s),
z -> z + c_f(s, x).

*|W| = 1.* The B-row is Z_{p2} x X with X = ({w} x S) u (T x Z_{p4}). Its y3 kind pattern is not
constant, so b_g(s') - b_f(s) = 0. S has no period, so c_g(s', x + w) = c_f(s, x) for all
s, s', x. Every fibre of K lies on a pair joined by this B-row. So on every f in K, theta acts
above level 2 by eps_f : (x, z) -> (x + sigma_f, z + h_f(x)), and **eps_f does not depend on y2**.

Let G_K be the group of families (pi_f), f in K, with pi_f in Q = Z_{p4} wr Z_{p3}, that keep
every edge inside K when applied with y2 left fixed. Claim: (eps_f) is in G_K.
- *Rows constant in y2.* theta keeps their edges, and they do not see y2.
- *N*_2-pairs (f, g).* theta carries A_e to A_{phi(e)} by Phi_x(d, z~) = (d + beta,
  z~ + h_g(x + d) - h_f(x)), for every x. Phi_x does not depend on s or e, so
  A_{phi^j(e)} = Phi_x^j(A_e). With o = ord(phi), which divides p2(p2 - 1), Phi_x^o is in
  Stab(A_e). Since ord(Phi_x) divides p3 p4, which is prime to o, Phi_x itself is in Stab(A_e),
  for every x and every e. This is the 2qrp argument (ord(phi) kappa_d = 0) with the group Q in
  place of Z_p. Where the y4-slices sit does not matter, nor does H_4.

Because eps does not depend on y2, the above-2 parts compose exactly:
eps_{a,e}(K) = eps_{a,b}(K) eps_{b,e}(K). Put tau_u(K) = eps_{a_K,u}(K), which is in G_K. Then
eps_{a,b} = tau_a^-1 tau_b. Define Psi = Phi_0 o tau_u(K)^-1 on the fibres of Gamma_u inside K.
- *Edges inside Gamma_u.* tau^-1 is in G_K, and Phi_0 is an automorphism.
- *B-edges between f in Gamma_a and g in Gamma_b.* Write Psi on f u g as
  (t^{a'} c'^{-a'}) o [ (tau_a^-1)_f on f, (theta_{a,b} tau_b^-1)_g on g ]. The above-2 part of
  the bracket is the family tau_a^-1, which is in G_K. Its y2-part does not matter, since B-rows do
  not see y2.
- *Everything else* is as in the 2qrp text, section 7.

The frames of gap1-k4 section 5 are not needed.

*The other B-shapes, so the case split is complete.* If some B-row gives y2-independence of both
parts, the argument above applies (each B-row joins every fibre). Otherwise every B-row has the
shape T x Z_{p4}, or every B-row has the shape Z_{p3} x S.
- *All B-rows T x Z_{p4}.* Correct by y3-translations only. Across an N*_2-pair, theta^{N2}, with
  N2 = p2(p2 - 1), fixes the 3-fibres and acts on them by the y3-translations N2 sigma_f and
  N2 sigma_g. Lemma 4.4*_3 (level k - 1, with multiplier ratio 1) gives beta = 0 wherever the
  level-3 row A_e sees y3. Elsewhere (beta, 0) is in Per(A_e).
- *All B-rows Z_{p3} x S.* The y4-shifts are constant. The y3-translation orbits of the slices are
  moved by (0, gamma). Since o is prime to p4, some (beta', gamma) is in Per(A_e). Per(A_e) is a
  product of coordinate subgroups, so (0, gamma) is in Per(A_e).
- *Translation regime (|W| >= 2, delta_1 != 0; referee).* A_{phi(e)} = A_e + (beta, gamma). By
  (P2), (beta, gamma) is in Per(A_e).

**Gap 2 is closed at k = 4.**

## 3. The line for R1, Step 3

Step 3 first makes g, g' and C constant. After that, the two pair maps share the y4-part
lambda z~ + C, so psi has y4-part equal to the identity. Then psi is the y3-translation by t, and
psi^{p4} = p4 t. Since psi stabilises X_e, t is in Per(X_e). Because X_e sees y3, t = 0.

The line is harmless because the order of the steps already gives it. It is also needed: if the
y4-shift g(x) of psi were not constant, a sheared X_e = {z - g~(x) in S} would be stabilised by
psi = (x + t, z + g~(x + t) - g~(x)) with t != 0.

## 4. Verdict

All pieces at k = 4 are written on paper, so BCI for every n = 2 p1 p2 p3 p4 is proved on paper
from the cited results. Two of the arguments (sections 1 and 2) are new and have not been
refereed. Proof order:
1. Reduction, and the divisors through BCI_3 (2qrp): squarefree-proof section 3.
2. Chain, fibre step, normal form, Lemma 4.3w: section 4.
3. Row calculus at levels 3 and 4: section 7.
4. Row calculus at level 2: r1-gap1 R1 (with the line of section 3 here) and nga section 2.
5. Bottom level: section 8.4 (unchanged parts, case (a)); Lemma 5.1 and case (c) by (K) (here,
   section 1, with gap1-k4 section 4); case (b) by gap1-k4 sections 1-3.
6. Equal translations at i = 1: section 8.3, with the referee's repairs.
7. Level-2 class step: section 8.2. Gap 2 by the referee's analysis, nga 2(e), and section 2 here.
   Then section 8.3 at i = 2.
8. Level 3 (k - 1): 2qrp section 7 read with Z_{2 q p2}.
9. Top level: twist lemma and fibre lemma, section 8.1. Assembly: section 8.5 and Babai.
