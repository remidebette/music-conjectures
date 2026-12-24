# (R**) at k = 4: the residual dissolves, and where the method still stops (on paper)

**Superseded by Lemma H (bci-2m-o123.md, section 2)**, which closes (R**) and (O1)-(O3) with no
(NS) and no (P); (O4) is closed in bci-2m-o4.md. Kept for the record. Limitation found by the
second referee: the step of section 2 marked below needs (P) and the power zeta^M of section 3
when j = 3 and the row has shape S. The final chain uses only section 1 here (Phi_0 does not
depend on the base), which that limitation does not touch.

Notation of bci-2m-k4-rest.md sections 2, 2a; bci-2m-mixed.md; bci-2m-rstar.md.
K a cluster, Gamma_u the level-2 components meeting K, representatives u' by the rule (2a item 1),
theta_{a,b} = c'^{a'} t^{b'-a'} c'^{-b'}. For j in {3, 4} and a fibre f, s^{(j)}_f(zeta) is the
y_j-shift of zeta on f when zeta acts on y_j of f by a translation constant on f.

## 0. The route asked for is void when lambda_j != 1

Suppose zeta = theta_{a,u} acts on y_j of the two fibres f, f' of an inside pair by
x -> lambda x + sigma_f, x -> lambda x + sigma_{f'} (one lambda: the pair is in N*_j, 4.2*_j).
For N = 0 mod ord(lambda), zeta^N acts on y_j by x -> lambda^N x + sigma (1 + ... + lambda^{N-1}).
If lambda != 1 the sum is (lambda^N - 1)/(lambda - 1) = 0: zeta^N is the identity on y_j on both
fibres, whatever sigma_f, sigma_{f'}. (lambda = -1, N even: (-x + s) twice is x.) So Lemma 4.4*_3
applied to theta_{a,u}^{N2} says nothing, for every order of lambda_j, p2(p2 - 1) included.
Step (1) of the task cannot be done along that route; it is not needed (sections 1-3).

## 1. Phi_0 does not depend on the base

On Gamma_u, Phi_a theta_{a,u} = t^{a'} c'^{-a'} c'^{a'} t^{u'-a'} c'^{-u'} = t^{u'} c'^{-u'}, the
  Phi_0
of 8.2. Only u' (fixed by the rule, base-free) enters. Put Psi = t^{u'} c'^{-u'} o tau_u^{-1} on the
fibres of Gamma_u in K. For a B-row D, f in Gamma_u, g = f + D in Gamma_b:
  Psi on f u g = t^{u'} c'^{-u'} o (tau_u^{-1} on f, theta_{u,b} tau_b^{-1} on g),
using t^{b'} c'^{-b'} = t^{u'} c'^{-u'} theta_{u,b} exactly. So a B-edge involves theta_{u,b} only,
never theta_{a,u}, and lambda_j (the level-j multiplier of theta_{a,u}) appears nowhere unless tau
  is
built from theta_{a,u}. Psi has the y2-part and y2-multipliers of Phi_0 whatever tau (tau fixes y2).

## 2. The coboundary from the base of the j-class

j in Lc. The j-class C of u: components joined to u by chains of B-rows seeing j. By 2a item 3
(j in L_in) C lies in one coset of H_2 + pi(H_j). Fix a_C in C. For u, b in C, theta_{u,b} and
theta_{a_C,u} have level-j multiplier 1 (Lemma Theta), and their y_j-parts are translations constant
on each fibre of K (twin step: a B-row seeing j has shape T or S, so b_f(s) does not depend on s for
j = 3; for j = 4 assume (NS) below).
Put kappa^{(j)}_f = s^{(j)}_f(theta_{a_C,u}) for f in Gamma_u, u in C.
Check on a B-pair (f, g) of a row X seeing j: theta_{a_C,b} = theta_{a_C,u} theta_{u,b} on g, shifts
add: s_g(theta_{a_C,b}) = s_g(theta_{a_C,u}) + s_g(theta_{u,b}). A map with multiplier 1 keeping
the pair (f, g) of X has equal y_j-shifts on f and g (the y_j-part of X has no period at j).
[Limitation: for j = 3 and a shape-S row this is false when p3 | ord(lambda_4): a spiral row
X(d + beta) = lambda X(d) + gamma is kept by a map with y3-multiplier 1, y3-shift difference
beta != 0 and level-4 multiplier lambda of order p3. The step then needs (P) and the power zeta^M
of section 3, which removes lambda; Lemma H avoids it.] So
s_g(theta_{a_C,u}) = s_f(theta_{a_C,u}) and s_g(theta_{u,b}) = s_f(theta_{u,b}) =: sigma, and
kappa_g - kappa_f = sigma: the bracket acts on y_j of f and g by the same translation -kappa_f.
  Kept.
This is an explicit solution: no cycle condition is needed.

## 3. The Per part: a power of theta_{a_C,u}, not of theta_{a,u}

zeta = theta_{a_C,u}: y2 by phi_f in AGL(1, p2); y_j by x -> x + kappa_f; the other level l by
y_l -> lambda_l y_l + c_f, lambda_l its level-l multiplier (one value on an l-component).
(NS) The y4-part of zeta on each fibre of K does not depend on y3 (no shear). True when a row of Ct
has shape R, or Ct has rows of shapes T and R (2 Case I).
Take M = 0 mod p2(p2 - 1), M = 0 mod ord(lambda_l) (and mod p_l(p_l - 1) if l = 3, which also
covers a y3-part depending on y2), M = 1 mod p_j. Exists iff
(P) p_j does not divide p2(p2 - 1) ord(lambda_l).
j = 4: always (p4 > p3 > p2, ord(lambda_3) | p3 - 1). j = 3: iff p3 does not divide ord(lambda_4),
always when p3 does not divide p4 - 1.
zeta^M fixes y2; on y_j it adds M kappa_f = kappa_f (mod p_j); on y_l it is lambda_l^M y_l + ... =
a translation (identity if lambda_l != 1, by section 0; M c_f if lambda_l = 1), constant on f by
  (NS).
So zeta^M is an automorphism with y2 fixed acting on each fibre of K by a translation (kappa_f,
  g_f).
On an inside pair (f, f') (N*_2-row or inside Ct-row) with slice A: v' - v in A iff
v' - v + (kappa_{f'} - kappa_f, g_{f'} - g_f) in A, so that vector is in Per(A); Per(A) is a product
of coordinate subgroups (orders p3, p4 coprime), so (kappa_{f'} - kappa_f) e_j is in Per(A).
Doing this at both levels of L_B, (Delta kappa^3, Delta kappa^4) is in Per(A): tau_u = the
translations (kappa^3_f, kappa^4_f) keeps every inside edge. Shape-S B-rows: under (NS),
theta_{u,b} acts on the S-pair by translations, equal on f and g (Per(X) = 0); the two
coordinates separate and section 2 holds at each.

**Result.** (R**) holds, for every order of lambda_j, under (NS), (P), and L_B in L_in. The base a
  of
the cluster and its multiplier lambda_j play no role. This is (C2) of 2a item 5 with "p3 does not
divide p4 - 1" weakened to (P). The 2310 (R*) shape of mixed.md section 4 is covered: B-rows T and R
give (NS), L_B = L_in = {3, 4}, 7 does not divide 10. lambda_3 = -1 there is the multiplier of
t^{u'} c'^{-u'}, kept in Psi, as the tests found.

## 4. Exact obstructions left (each a configuration of 2a item 6)

(O1) Shear: Ct has a shape-S B-row, no shape-R row, and the y4-part of theta depends on y3, with
3- and 4-classes different (a shape-T B-row too). Translations cannot correct a shear; mixing a
y3-part from a_{C3} with a sheared y4-part from a_{C4} does not keep shape-S inside slices. A shear
fixed by a power is conjugate in Z_{p4} wr Z_{p3} to (d + t, w): a sheared slice {w - k(d) in R}
has that stabiliser with Per = 0, so (beta, 0) in Per fails.
Shape on 2310: Z6, H2 = 0; row 0 inside, slices of shape S varying in y2; B-row 2 = Z5 x X_S
(X_S a sheared shape-S set in Z7 x Z11); B-row 3 = Z5 x (T x Z11). Then pi(H3) = Z6 and c4 = 2;
r4 = (1, -1) on parities (or order 5 = p2, as 5 | 10), with a y4-shear in c'.
(O2) A level of L_B outside L_in seen by a shape-S B-row: item 3 gives no coset; theta_{u,b} may
have a level-l multiplier != 1 on the S-pair; a translation at j and an affine map at l need not
keep X.
(O3) j = 3 with p3 | ord(lambda_4) (6090 = 2.3.5.7.29, 7 | 28): zeta^M is (d + beta, lambda' w +
  gamma),
lambda' of order p3 on the inside pair; a spiral slice A(d + beta) = lambda' A(d) + gamma is
  allowed,
so beta != 0 is not excluded (Lemma 4.4*_3's empty-or-full y4-row alternative still closes it when
  it
applies). mixed.md (C*) closes it when the other orders are prime to p2(p2 - 1). Shape on 6090: the
2310 (R*) shape with 11 -> 29, r4 = (1, w, w^{-1}) on residues mod 3, w of order 7, inside slices
spiral in y4 along y3.
On 2730 (13 - 1 = 12): an order-3 multiplier is prime to p2(p2 - 1) = 20, so it never obstructs
(C*) and (P) holds (7 does not divide 12): 2730 adds nothing beyond l = 2.

## 5. Verdict

(R**) is proved on paper here (sections 1-3) in the no-shear configurations, under (P) at the step
of section 2 marked above. (O1)-(O3) were left by this note; they are closed by Lemma H and (O2) in
bci-2m-o123.md, and (O4) in bci-2m-o4.md, so k = 4 is proved on paper given the cited results
(status in bci-2m-squarefree-proof.md). A second referee read this note with those: its only
mathematical point is the limitation of section 2.
