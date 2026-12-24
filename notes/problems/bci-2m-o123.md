# (O1), (O2), (O3) at k = 4: a Hall complement instead of translations (on paper, not refereed)

Notation of bci-2m-rss.md, bci-2m-rstar.md, bci-2m-mixed.md, bci-2m-k4-rest.md sections 2, 2a.
pi = {p3, p4}. Cluster K, base a, theta_{a,u}, Phi_a = t^{a'} c'^{-a'}, rule representatives (2a
  item 1).

## 0. Reformulation (mixed.md section 1, sharpened)

Put Psi = Phi_a o Xi on the fibres of K, Xi = xi_u on the fibres of Gamma_u, with xi_u the
restriction of a **global** automorphism fixing every 2-fibre and having the y2-part of
theta_{a,u}. Then Psi has the y2-part of Phi_0 (the base drops out: Phi_a theta_{a,u} = Phi_0),
edges inside Gamma_u are kept (xi_u, Phi_a global), edges between clusters are empty or full.
A B-edge f in Gamma_u, g = f + D in Gamma_b, slice X: (xi_u|f, xi_u|g) keeps it, so it is kept
iff c = xi_u^{-1} xi_b acts on the y_{>=3}-part of g as the identity modulo Per(X).
By the twin step (k4-rest section 2, any automorphism fixing f and g), c induces on g a map
e_X(c) of V/Per(X) that does not depend on y2, and e_X is a homomorphism on the stabiliser of g.

## 1. The group and its normal Hall pi-subgroup

G = restrictions to the fibres of K of the elements of <c', t> fixing every 2-fibre (finite;
contains every theta_{u,b}). Each element acts on a fibre by
(s, x, z) -> (phi(s), lambda(s) x + b(s), mu(s, x) z + c(s, x)), phi in AGL(1, p2).
(H4) mu does not depend on x on the fibres of K. True when Z_{p3} lies in H_4 (the multiplier of
a word in c', t is a product of rho^(4)-ratios, constant on 4-components), i.e. when some slice
of K has non-trivial y4-rows at two values of y3 (every shape R, every sheared or spiral
slice), and vacuous when no slice of K sees y4 (then work on the 4-fibres).
Let P3 be the Sylow p3-subgroup of Z_{p4}^x and N the elements of G with phi = id, lambda = 1,
mu in P3. Under (H4) N is normal (conjugating by w gives mu_n(w^{-1}F) times
mu_w(n w^{-1} F)/mu_w(w^{-1} F) = 1, as n fixes 3-fibres), a pi-group, and G/N divides
p2 (p2 - 1) (p3 - 1)^. ((p4 - 1)_{p3'})^.: a pi'-group, **with no condition on p3, p4**.
Schur-Zassenhaus (existence; N solvable): G = N C, C cap N = 1, C a pi'-group.

## 2. Lemma H (L_B in L_in, (H4))

Take xi_u = the element of C in theta_{a,u} N. y2-part: that of theta_{a,u} (N fixes y2).
c = xi_u^{-1} xi_b lies in C (a pi'-element) and in theta_{u,b} N. For every level l seen by X,
l is in L_in, so b - u in H_2 + pi(H_l) (2a item 3) and theta_{u,b} has level-l multiplier 1
on every l-fibre (Lemma Theta). So e_X(c) lies in {(x + beta, nu z + h(x)) : nu in P3}
(shape S), {x + beta} (T) or {nu z + h} (R): pi-groups. A pi'-element there is 1. QED
No (NS), no (P), no base per level, shears and spirals allowed. This closes **(O1)** and
**(O3)**, and also re-proves Cases I-III, (C1), (C2), (R**) and mixed.md (C*) at once.
(The obstruction "Per = 0 under a shear" of rss section 4 concerned translations; C carries the
multipliers and N absorbs the shears.)

## 3. (O2): L_in = {j}, B-rows also see l, {j, l} = {3, 4}

Levels outside L_in are free inside (no inside slice sees y_l). Keep xi_u on note fibres; on a
block fibre g of Gamma_b take the y2- and y_j-parts of xi_b and the y_l-part of xi_u for any note
component u joined to g by a B-row seeing l (preferring a shape-S row). Well defined: two such
rows D, D' give u' - u in H_2 + pi(H_l) (D - D' in pi(H_l), both see l; Lemma Theta needs only
this coset), so xi_u^{-1} xi_{u'} is a pi'-element that is unipotent (P3 at 4) at l, hence
trivial on g modulo the period (and at j as well when both rows are of shape S).
For l = 3: maps on K are products (y3-part s-free by the B-twin, y4-part x-free by the inside
twin with Per = Z_{p3}), so the parts can be combined. For l = 4: the block map is
(phi_b, xi_b^{(3)} = xi_u^{(3)} on g, xi_u^{(4)}) and is a fibre map.
Check: inside rows see (y2, y_j): own xi. Rows seeing j: section 2. Rows seeing l only, and
shape S: the block side equals xi_u on g, up to the trivial c above. **(O2) closes under (H4).**

## 4. What is left: (O4)

Level 4 seen in K, Z_{p3} not in H_4: every slice of K that sees y4 is nested,
({x0} x S) u (T x Z_{p4}), with one common relative x0. Then c' may have y4-multipliers that
vary with y3 inside a 3-fibre, N is not normal (x-translations conjugated by such multipliers),
and no lift of the stage-1 complement controls mu. The earlier routes do not cover it either
when B-rows are mixed ((C2) needs a shape-R row).

## 5. Test shapes

- Lemma H: on every (cluster, element) instance of bci_2m_mixed.js, compute G, a Hall
  pi'-subgroup C (G is solvable), xi_u, the glued Psi; check it is an automorphism. Must hold on
  the 2310 shear shape (rss (O1)) and the 6090 spiral shape (rss (O3)).
- (O2) on 2310: row 0 inside with shape-T slices varying in y2 (L_in = {3}); B-row 2 =
  Z5 x X_S (X_S sheared, seeing y3, y4); B-row 3 = Z5 x (Z7 x R); r4 non-constant on
  components, so that theta_{u,b} has a level-4 multiplier != 1 on the S-pair.
- (O4) on 2310: every slice seeing y4 nested at x0 = 0 (inside row and B-row), T-row as in
  the (R*) shape, r4 depending on y3 mod 7; test (1) class-step Psi, (2) Babai.

Citation note: for the existence of a complement of a normal Hall subgroup, cite Mathlib,
`Subgroup.exists_right_complement'_of_coprime` (Schur–Zassenhaus), rather than a textbook.
