# The rest of k = 4: (K), the Gap 2 cluster check, the R1 order (on paper)

Refereed with the k = 4 proof (last section of bci-2m-squarefree-proof.md). Lemma T's proof,
section 2 and section 3 were rewritten after that referee, with its repairs; the rewrite is not
refereed.

Notation of bci-2m-squarefree-proof.md, bci-2m-nga.md, bci-2m-r1-gap1.md, bci-2m-gap1-k4.md.
k = 4, n = 2 q p2 p3 p4, V = Z_{p2} x Z_{p3} x Z_{p4}, coordinates above level 1 written
(s, x, z) = (y2, y3, y4).

## 0. Lemma T (twin criterion; any k, any level l)

Let F be a note l-fibre and F' a block l-fibre, joined by the level-l row A_D. Call two points of F
F'-twins when they have the same neighbours in F'. Then: A_D is constant in y_l iff every F'-twin
class of F meets every (l+1)-fibre of F.

Proof. Read F and F' in the coordinates (y_l, ..., y_k). The neighbours of P in F' are P + A_D,
so P, P' are twins iff P' - P is in Per(A_D): the twin classes are the cosets of Per(A_D). Per(A_D)
is a product of coordinate subgroups (squarefree-proof section 1), so a coset meets every
(l+1)-fibre (every value of y_l) iff Z_{p_l} is in Per(A_D), i.e. iff A_D is constant in y_l. QED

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

*Clusters at level 2.* Call a row D in Z_{2q} non-trivial when some slice A_{D,e} is neither
empty nor full, and let Nt be the set of non-trivial rows. Join the note 2-fibre f to the block
2-fibre f + D for every D in Nt (non-trivial slices give the edges); a *cluster* is a connected
part of this graph. So:
- the note fibres of a cluster form a coset of <Nt - Nt>;
- every row of Nt joins each note fibre f of a cluster to the block fibre f + D of the same
  cluster, and each block fibre g to g - D: every fibre of a cluster lies on a pair joined by
  each row of Nt;
- between two different clusters every slice is empty or full.
At k = 3 a non-trivial slice in Z_p sees x, so <Nt - Nt> = pi(H_p) and these are the clusters of
2qrp section 7 (the rp-fibres of one p-component).

*Premise (section 8.2, the rule).* For components Gamma_a, Gamma_b meeting one cluster K,
theta = theta_{a,b} fixes every 2-fibre, has one y2-multiplier mu on the two fibres of each
N*_2-pair (4.2*_2), and has multiplier 1 at levels 3 and 4 on the fibres of K. On a fibre f of K
it acts by s -> phi_f(s), x -> x + b_f(s), z -> z + c_f(s, x). Each case below says which part
of the premise it uses; see the end of this section for what was not re-derived.

*What is needed* (2qrp section 7). A group G of families (pi_f), f in K, acting above level 2
with y2 left fixed and keeping every edge inside K, such that the above-2 part eps_{a,b}(K) of
theta_{a,b} on K is a family in G and these parts compose exactly. Then put
tau_u(K) = eps_{a_K,u}(K) and Psi = Phi_0 o tau_u(K)^{-1} on the fibres of Gamma_u inside K, as
below. Let Ct be the set of rows constant in y2 with a non-trivial slice: the B-rows and the
other rows Z_{p2} x X, X non-trivial, inside components (2qrp section 7, "other rows Z_r x X").
Ct is in Nt and contains B, which is not empty in this branch.

*Twin step.* Let f, g in K be joined by a row Z_{p2} x X of Ct. The neighbours of (s, x, z) in g
are Z_{p2} x ((x, z) + X), so the g-twin classes of f are the sets Z_{p2} x ((x, z) + Per(X))
(Lemma T). theta fixes f and g, so it maps twin classes to twin classes: the class of
(x + b_f(s), z + c_f(s, x)) modulo Per(X) does not depend on s. Per(X) is a product of
coordinate subgroups and X is neither empty nor full, so X has one of three shapes:
- shape S: X sees y3 and y4, Per(X) = 0; then b_f(s) and c_f(s, x) do not depend on s;
- shape T: X = T x Z_{p4}, Per(X) = 0 x Z_{p4}; then b_f(s) does not depend on s;
- shape R: X = Z_{p3} x R, Per(X) = Z_{p3} x 0; the class of (x, z) is Z_{p3} x {z}, so
  c_f(s, x) depends on neither s nor x.
The same holds on g. Each row of Ct joins every fibre of K, so on every fibre of K the
conclusion holds for every shape that occurs in Ct. The nested slice of the |W| = 1 case,
({w} x S) u (T x Z_{p4}) with 0 not in T, has shape S, and so does a sheared slice (seeing y3 and
y4 with y4-rows that are translates of one row). Every row of Ct has one of the three shapes,
so the three cases below are exhaustive.

*Case I: Ct has a row of shape S, or rows of both shapes T and R.* On every fibre f of K, theta
acts above level 2 by eps_f : (x, z) -> (x + sigma_f, z + h_f(x)), and **eps_f does not depend
on y2** (with shapes T and R together, h_f is a constant). Uses the premise at levels 3 and 4.
Let G_K be the families (pi_f), pi_f in Q = Z_{p4} wr Z_{p3}, keeping every edge inside K with y2
left fixed. Claim: (eps_f) is in G_K.
- *Rows of Ct.* theta keeps their edges, and they do not see y2.
- *Empty or full slices.* Kept by any family with y2 fixed.
- *N*_2-pairs (f, g).* theta carries A_e to A_{phi(e)}, phi(e) = mu e + const, by
  Phi_x(d, w) = (d + beta, w + h_g(x + d) - h_f(x)), beta = sigma_g - sigma_f, for every x.
  Phi_x does not depend on s, e or z, so A_{phi^j(e)} = Phi_x^j(A_e). With o = ord(phi), which
  divides p2(p2 - 1), Phi_x^o is in Stab(A_e). Phi_x is unitriangular on Z_{p3} x Z_{p4}, so its
  order divides p3 p4, prime to o; so Phi_x itself is in Stab(A_e), for every x and every e.
  This is the 2qrp argument (ord(phi) kappa_d = 0) with the group Q in place of Z_p.
Because eps does not depend on y2, the above-2 parts compose exactly:
eps_{a,e}(K) = eps_{a,b}(K) eps_{b,e}(K).

*Case II: every row of Ct has shape T x Z_{p4}.* The twin step gives b_f(s) = sigma_f on every
fibre of K, and with the premise at level 3 theta acts on y3 by x -> x + sigma_f. The rows of
Ct, B-rows included, see only y3, so correct by y3-translations: G3_K is the families (sigma_f)
of y3-translations, y2 and y4 left fixed, keeping every edge inside K. Claim: (sigma_f) is in
G3_K.
- *Rows of Ct.* theta keeps them, so x' - x + sigma_g - sigma_f is in T iff x' - x is; T has no
  period, so sigma_f = sigma_g on their pairs.
- *Empty or full slices.* Kept.
- *N*_2-pairs (f, g), beta = sigma_g - sigma_f.* Needed: (beta, 0) in Per(A_e) for every e. If
  no slice A_e sees y3 this holds. Otherwise take e with (D, e) in N*_3. With N2 = p2(p2 - 1),
  theta^{N2} fixes every 3-fibre (phi_f, phi_g are in AGL(1, p2)) and acts on the note 3-fibre
  (f, s) and the block 3-fibre (g, s + e) by the y3-translations N2 sigma_f and N2 sigma_g.
  Lemma 4.4*_3 (level k - 1: the 2qrp Lemma 4.4' read at level 3) gives N2 sigma_f = N2 sigma_g,
  and p3 does not divide N2 (p3 > p2), so beta = 0. Its hypothesis, "A_e has an empty or full
  y4-row, or p3 does not divide the order of the level-4 multiplier of theta^{N2} on the pair",
  holds when p3 does not divide p4 - 1, and otherwise by the premise at level 4.
The y3-parts are constants, so they compose exactly.

*Case III: every row of Ct has shape Z_{p3} x R.* The twin step gives c_f(s, x) = h_f, one
constant on each fibre f of K, and with the premise at level 4 theta acts on y4 by
z -> z + h_f. The rows of Ct see only y4, so correct by y4-translations: G4_K is the families
(h_f) of y4-translations, y2 and y3 left fixed, keeping every edge inside K. Claim: (h_f) is in
G4_K.
- *Rows of Ct.* h_f = h_g on their pairs, as R has no period.
- *Empty or full slices.* Kept.
- *N*_2-pairs (f, g), gamma = h_g - h_f.* Needed: (0, gamma) in Per(A_e) for every e. Let
  Rows(e) be the set of y4-rows A_e(d) = {w : (d, w) in A_e}, d in Z_{p3}: at most p3 subsets of
  Z_{p4}. theta maps the 4-fibres (f, s, x) and (g, s + e, x + d) to a pair at y2-difference
  phi(e) = mu e + const and some y3-difference d*, and adds h_f, h_g to y4; so
  A_{phi(e)}(d*) = A_e(d) + gamma. For fixed (s, x), d -> d* is a bijection of Z_{p3} (theta is
  a bijection between the 4-fibres of the two 3-fibres), so Rows(phi(e)) = Rows(e) + gamma, and
  Rows(phi^j(e)) = Rows(e) + j gamma. With o = ord(phi), which divides p2(p2 - 1),
  Rows(e) = Rows(e) + o gamma. If gamma != 0, o gamma generates Z_{p4} (p4 > p2), so Rows(e) is
  closed under every translation of Z_{p4}. A non-empty, non-full subset of Z_{p4} has p4
  distinct translates, more than p3 >= |Rows(e)|. So every y4-row of A_e is empty or full,
  0 x Z_{p4} is in Per(A_e), and so is (0, gamma). If gamma = 0 there is nothing to prove.
  Level 3 of theta is not used: neither B-rows nor rows of Ct see y3, and d* plays no role.
The y4-parts are constants, so they compose exactly.

*Assembly, in each case* (G = G_K, G3_K or G4_K). From theta_{a_K,a} theta_{a,b} = theta_{a_K,b}
and exact composition, eps_{a,b} = tau_a^{-1} tau_b, with tau_u = tau_u(K) in G. Define
Psi = Phi_0 o tau_u(K)^{-1} on the fibres of Gamma_u inside K.
- *Edges inside Gamma_u, within K.* tau^{-1} is in G, and Phi_0 is an automorphism.
- *B-edges between f in Gamma_a and g in Gamma_b.* Write Psi on f u g as
  (t^{a'} c'^{-a'}) o [ (tau_a^{-1})_f on f, (theta_{a,b} tau_b^{-1})_g on g ]. The part of the
  bracket that the B-row sees is the family tau_a^{-1} (in Case I the above-2 part; in Case II
  the y3-part; in Case III the y4-part), which is in G. The rest (y2, and the coordinate not seen
  in Cases II and III) does not matter, since B-rows do not see it.
- *Edges between clusters* (empty or full slices) and *everything else*: as in 2qrp section 7.

The frames of gap1-k4 section 5 are not needed.

**Gap 2 closes at k = 4 in each case of the split, given the premise.**

*Not re-derived here.* The premise is the multiplier-1 statement of section 8.2 (the rule),
taken as proved there. Its proof at level l needs theta F in the l-component of F, and
F_2 - F_1 in H_l, i.e. the components meeting one cluster in one coset of H_2 + pi(H_l). The
first holds at l = 3 when a B-row sees y3 (H_3 contains Z_{p2}), and at l = 4 when a B-row sees
y4 at every y3-difference (Case III), or when H_4 contains Z_{p3}, or when theta does not move y3.
Not re-checked here: a level that no B-row sees (Case I when its shape-S row lies inside a
component; Case II at level 4, used only when p3 | p4 - 1); l = 4 when theta moves y3 and H_4
misses Z_{p3} (the setting of nga 2(e), which uses the same premise); and the coset condition
for clusters defined by connectivity, when no row inside a component sees l.

## 3. The order of R1, Step 3 (referee's repair, now written in r1-gap1)

The first version of R1, Step 3 was circular: it took the y4-shift translation C as a function of
(e, d) alone before knowing that the y3-shifts beta_{s,e} do not depend on s. It is now written
in r1-gap1 in the order (i) C does not depend on y at fixed (s, e); (ii) g = h(s), g' = h'(s'),
from a loop of generators of L with non-zero net y3-shift; (iii) the maps psi between pair maps
with one target have constant y4-part, so psi^{p4} gives t = 0 and beta depends on e only;
(iv) Hom = 0 makes everything constant.

Step (ii) must come before (iii): if the y4-shift g~(x) of psi were not constant, a sheared
X_e = {z - g~(x) in S} would be stabilised by psi = (x + t, z + g~(x + t) - g~(x)) with t != 0.

## 4. Verdict

All pieces at k = 4 are written on paper, so BCI for every n = 2 p1 p2 p3 p4 is proved on paper
from the cited results. The whole was refereed end to end (last section of
bci-2m-squarefree-proof.md); the referee's repairs are written in (r1-gap1 Steps 2-3, section 2
here, Lemma T's proof, squarefree-proof section 8.3) and are not yet refereed. Section 2 rests on
the premise of section 8.2 as stated there. Proof order:
1. Reduction, and the divisors through BCI_3 (2qrp): squarefree-proof section 3.
2. Chain, fibre step, normal form, Lemma 4.3w: section 4.
3. Row calculus at levels 3 and 4: section 7.
4. Row calculus at level 2: r1-gap1 R1 and nga section 2.
5. Bottom level: section 8.4 (unchanged parts, case (a)); Lemma 5.1 and case (c) by (K) (here,
   section 1, with the zeta of gap1-k4 section 4); case (b) by gap1-k4 sections 1-3.
6. Equal translations at i = 1: section 8.3, with the referee's repairs.
7. Level-2 class step: section 8.2. Gap 2 by the referee's analysis, nga 2(e), and section 2 here.
   Then section 8.3 at i = 2.
8. Level 3 (k - 1): 2qrp section 7 read with Z_{2 q p2}.
9. Top level: twist lemma and fibre lemma, section 8.1. Assembly: section 8.5 and Babai.
