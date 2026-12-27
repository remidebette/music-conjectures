# (O1), (O2), (O3) at k = 4: a Hall complement instead of translations (on paper, refereed)

A second referee read this note with bci-2m-o4.md and found no mathematical gap in Lemma H or
(O2); its wording repairs are written in (sections 1 and 3), and its tests are section 5.

Notation of bci-2m-rss.md, bci-2m-rstar.md, bci-2m-mixed.md, bci-2m-k4-rest.md sections 2, 2a.
pi = {p3, p4}. Cluster K, base a, theta_{a,u}, Phi_a = t^{a'} c'^{-a'}, rule representatives (2a
  item 1).

## 0. Reformulation (mixed.md section 1, sharpened)

Put Psi = Phi_a o Xi on the fibres of K, Xi = xi_u on the fibres of Gamma_u, with xi_u the
restriction of a **global** automorphism fixing every 2-fibre and having the y2-part of
theta_{a,u}. Then Psi has the y2-part of Phi_0 (the base drops out: Phi_a theta_{a,u} = Phi_0),
edges inside Gamma_u are kept (xi_u, Phi_a global), edges between clusters have only empty or full slices, and Psi has the y2-part of Phi_0 on the
whole component, so they are kept.
A B-edge f in Gamma_u, g = f + D in Gamma_b, slice X: (xi_u|f, xi_u|g) keeps it, so it is kept
iff c = xi_u^{-1} xi_b acts on the y_{>=3}-part of g as the identity modulo Per(X).
By the twin step (k4-rest section 2, any automorphism fixing f and g), c induces on g a map
e_X(c) of V/Per(X) that does not depend on y2, and e_X is a homomorphism on the stabiliser of g.

## 1. The group and its normal Hall pi-subgroup

G = restrictions to the fibres of K of the elements of <c', t> fixing every 2-fibre (finite;
contains every theta_{u,b}). Each element acts on a fibre by
(s, x, z) -> (phi(s), lambda(s) x + b(s), mu(s, x) z + c(s, x)), phi in AGL(1, p2).
(H4) mu does not depend on x on the fibres of K. True when Z_{p3} lies in H_4 (the multiplier of
a word in c', t is a product of rho^(4)-ratios, constant on 4-components), i.e. exactly when
N*_4 has two y3-coordinates, possibly in different slices (as in bci-2m-o4.md section 0; every
shape R, every sheared or spiral slice gives two). Some slice of K always sees y4: every cluster
contains every slice of every row of Nt (slices depend on the row only), and an aperiodic chord
has N*_4 non-empty (otherwise it is invariant under Z_{p4}).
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
(phi_b, xi_b^{(3)}, xi_u^{(4)}) and is a fibre map. When u is joined to g by a shape-S row,
xi_b^{(3)} = xi_u^{(3)} on g (section 2 with Per(X) = 0), so the block map is xi_u on (y3, y4).
When the B-rows have shapes T and R only, that equality is not needed: a shape-R row of
Ct joins every fibre of K, so the y4-part of every map on K is x-free (twin step), and the
y3-part of xi_b and the y4-part of xi_u combine as for l = 3.
Check: inside rows see (y2, y_j): own xi. Rows seeing j: section 2. Rows seeing l only, and
shape S: the block side equals xi_u on g, up to the trivial c above. **(O2) closes under (H4).**

## 4. What is left: (O4)

Level 4 seen in K, Z_{p3} not in H_4: every slice of K that sees y4 is nested,
({x0} x S) u (T x Z_{p4}), with one common relative x0. Then c' may have y4-multipliers that
vary with y3 inside a 3-fibre, N is not normal (x-translations conjugated by such multipliers),
and no lift of the stage-1 complement controls mu. The earlier routes do not cover it either
when B-rows are mixed ((C2) needs a shape-R row).

## 5. Test shapes, and the test run (scripts/bci_2m_lemma_h.js)

Shapes proposed:
- Lemma H: on every (cluster, element) instance of bci_2m_mixed.js, compute G, a Hall
  pi'-subgroup C (G is solvable), xi_u, the glued Psi; check it is an automorphism. Must hold on
  the 2310 shear shape (rss (O1)) and the 6090 spiral shape (rss (O3)).
- (O2) on 2310: row 0 inside with shape-T slices varying in y2 (L_in = {3}); B-row 2 =
  Z5 x X_S (X_S sheared, seeing y3, y4); B-row 3 = Z5 x (Z7 x R); r4 non-constant on
  components, so that theta_{u,b} has a level-4 multiplier != 1 on the S-pair.
- (O4) on 2310: every slice seeing y4 nested at x0 = 0 (inside row and B-row), T-row as in
  the (R*) shape, r4 depending on y3 mod 7; test (1) class-step Psi, (2) Babai. Done in
  scripts/bci_2m_o4.js (bci-2m-o4.md section 5).

What scripts/bci_2m_lemma_h.js tests. Shape: Z_{2q} positions, H_2 = 0, one cluster, row 0
inside, B-rows of shapes S, T, R or empty; (O4) shapes skipped. c' = pi (t kappa) pi^{-1} with
y2-multipliers, level-3 multipliers +-1, level-4 multipliers +-1 or of order p3 (6090), y4-shears,
and in the (O2) modes a y_l-shift kappa that makes theta_{u,b} non-trivial on the pairs of one
B-row. For each element: G (the elements of <c', t> fixing every 2-fibre), (H4), G/N, a complement
C (checked on random products), xi_u in C cap theta_{0,u} N, the glued Psi of section 2 or 3,
checked to be a bijection with the y2-part of Phi_0, a web automorphism keeping every fibre system;
Babai on the element. Elements with |G/N| > 500 are skipped ("big").

| n | elements | Lemma H ok | (O2) ok | (O2) where Phi_0 alone fails | Babai fail |
|---|---|---|---|---|---|
| 2310 | 79 | 406/406 | 376/376 | 376 | 0 |
| 2730 | 60 | 175/175 | 436/436 | 410 | 0 |
| 6090 | 17 | 65/65 | 38/38 | 38 | 0 |
| 2310 (rerun, seed 1, 280 s) | 54 | 213/213 | 407/407 | 380 | 0 |

The first three rows are the referee's runs (a version of the script before its clean-up; 32
elements skipped for size over the three); the last row reproduces the check with the script as
committed. Weak spots:
- in every Lemma H instance Phi_0 alone was already an automorphism, so those runs check only
  that the construction is consistent, not that it is needed; the (O2) runs do separate it;
- H_2 = 0 only: H_2 != 0 is not tested; one cluster; elements are conjugates of t, not general
  regular elements.

Citation note: for the existence of a complement of a normal Hall subgroup, cite Mathlib,
`Subgroup.exists_right_complement'_of_coprime` (Schur–Zassenhaus), rather than a textbook.
