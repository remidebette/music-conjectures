# (O4) at k = 4: one base per level, with the whole unitriangular part (on paper, refereed)

**Status: on paper; a second referee read it with bci-2m-o123.md and found no gap.** With this note Gap 2 at level 2 is closed at k = 4 in every
configuration: Lemma H (bci-2m-o123.md) where (H4) holds, the construction below in (O4). Tests:
section 5.

Notation of bci-2m-o123.md, bci-2m-rss.md, bci-2m-mixed.md, bci-2m-k4-rest.md sections 2, 2a.
Cluster K, components Gamma_u meeting K, rule representatives u' (2a item 1),
theta_{a,b} = c'^{a'} t^{b'-a'} c'^{-b'}, Phi_0 = t^{u'} c'^{-u'} on Gamma_u (= Phi_a theta_{a,u}
for every base a, rss section 1). Fibres h of K have coordinates (s, x, z) = (y2, y3, y4).

## 0. The configuration and four facts

(O4): Z_{p3} is not in H_4, and some slice of K sees y4. H_4 is a product of coordinate subgroups,
so every position of N*_4 has one y3-coordinate x0 (the "relative x0": a y3-difference, not a
layer). So in every slice the level-4 rows at d != x0 are empty or full: a slice is nested,
({x0} x S) u (T x Z_{p4}), or T x Z_{p4}, or empty or full. In particular K has no slice of shape R
(it would put positions of N*_4 at every d) and no shape-S slice other than the nested ones.
y4 is seen only between layer x of a note fibre and layer x + x0 of a block fibre.

(F1) *One 3-class.* Every non-trivial slice of K sees y3 (a nested slice with S non-trivial sees
y3, as {x0} x S is not y3-invariant). So 3 is in L_in (not empty in this branch) and every B-row
sees y3. Inside rows stay inside a component, so the components meeting K are joined by chains of
B-rows, all seeing 3: by 2a item 3 they lie in one coset of H_2 + pi(H_3), and Lemma Theta gives
every theta_{u,b} (u, b meeting K) level-3 multiplier 1 on every 3-fibre.

(F2) *4-classes.* Call components joined by chains of B-rows that see y4 a 4-class (a singleton if
no B-row sees y4). If 4 is in L_in, a 4-class lies in one coset of H_2 + pi(H_4) (2a item 3), and
theta_{u,b} has level-4 multiplier 1 on every 4-fibre for u, b in one 4-class (Lemma Theta).

(F3) *Twin step* (k4-rest section 2). Let zeta fix every 2-fibre and keep the web (every
theta_{a,b} does). Every row of Ct joins every fibre of K. A T-row gives: the x-part of zeta on h
does not depend on s. A nested B-row with S non-trivial has Per = 0 and gives: the (x, z)-part does
not depend on s. With (F1), theta_{a,u} acts on (x, z) of h by
  eps_{a,u}(h) : (x, z) -> (x + beta_{a,u}(h), Lambda_{a,u}(h, x)(z)),  Lambda affine in z,
(Lambda defined when some B-row sees y4), and the parts compose exactly:
eps_{a,e}(h) = eps_{a,b}(h) o eps_{b,e}(h) (theta_{a,e} = theta_{a,b} theta_{b,e}, and the
(x, z)-part of theta_{a,b} does not depend on s).

(F4) *Pair facts.* Let zeta be as in (F3), acting on (x, z) of fibres f, f' by eps(f), eps(f').
 (i) B-row X between f and g (constant in y2): (eps(f), eps(g)) keeps X. Read on the 4-quotient,
     the label function of X (d -> empty, full or non-trivial row) is moved by beta(g) - beta(f);
     if X sees y3 the label function has no period, so beta(f) = beta(g). If X is nested with S
     non-trivial, also Lambda(g, x + x0)(z + S) = Lambda(f, x)(z) + S for all x, z.
 (ii) Inside pair (f, f') with slices A_e, zeta with level-3 multiplier 1: the y2-part of zeta on
     the pair is phi(e) = nu e + const (one nu on an N*_2-pair, 4.2*_2; for a row of Ct the slices
     do not depend on e), ord(phi) divides p2(p2 - 1), and the label function of A_{phi(e)} is
     that of A_e moved by beta(f') - beta(f). Iterating ord(phi) times, ord(phi) (beta(f') -
     beta(f)) is a period of every label function; p3 does not divide ord(phi), so
     beta(f) = beta(f') as soon as some slice of the pair sees y3.
 (iii) Same, zeta with multiplier 1 at levels 3 and 4: the pair map
     Phi_x(d, w) = (d + beta(f') - beta(f), w + eta(f', x + d) - eta(f, x)) (eta the y4-shift)
     does not depend on s or e, and A_{phi(e)} = Phi_x(A_e). Phi_x lies in Z_{p4} wr Z_{p3}, of
     order dividing p3 p4, prime to ord(phi); so Phi_x is in Stab(A_e) for every x and e (the
     argument of k4-rest section 2, Case I). For a nested A_e with S non-trivial this says
     beta(f) = beta(f') and eta(f', x + x0) = eta(f, x) for every x.

## 1. The construction

Fix a base a_3 among the components meeting K, and a base a_C in each 4-class C (a_C = u for a
singleton). For u meeting K and every fibre h of K put
  M_u(h) : (s, x, z) -> (s, x + beta_{a_3,u}(h), Lambda_{a_C(u),u}(h, x)(z)),
with z left fixed when no B-row sees y4, and
  Psi = Phi_0 o M_u^{-1}   on the fibres of Gamma_u in K.
The y3-part comes from one base for the whole cluster, the y4-part from the base of the 4-class,
and each is the whole part of theta (shift functions of x included), not a translation.

(Y) M_u fixes y2, so Psi has the y2-part of Phi_0 on every fibre: y2-multipliers rho_0/rho_u.
Rows with empty or full slices (inside K, or between clusters) see y2 only and are kept.

(In) *Edges inside Gamma_u.* Phi_0 is an automorphism on Gamma_u; it is enough that M_u keeps
the edges between fibres f, f' of Gamma_u in K. By (F4)(ii) for theta_{a_3,u} ((F1)), M_u has
the same y3-shift on f and f' whenever a slice of the pair sees y3; slices that see neither y3 nor
y4 are empty or full. If a slice of the pair sees y4, then 4 is in L_in, theta_{a_C,u} has
multiplier 1 at levels 3 and 4 ((F1), (F2)), Lambda is the translation by eta, and (F4)(iii)
gives eta(f', x + x0) = eta(f, x). So on each pair M_u moves layer x of f and layer x + x0 of f'
by one y3-shift and adds equal y4-shifts there: the non-trivial level-4 rows (at d = x0) are
kept, and the rows at d != x0 are empty or full, so only y3 matters there. Kept. If 4 is not in
L_in, inside slices do not see y4 and any y4-part is kept.

(B) *B-edges.* B-row D, f in Gamma_u (notes), g = f + D in Gamma_b (blocks), slice X (shape T or
nested). Phi_0 = t^{b'} c'^{-b'} = Phi_0^{(u)} theta_{u,b} on g, so Psi is Phi_0^{(u)} o
M_u(f)^{-1} on f and Phi_0^{(u)} o theta_{u,b} o M_b(g)^{-1} on g, and Phi_0^{(u)} is a global
automorphism. Write theta_{u,b} M_b(g)^{-1} = M_u(g)^{-1} R, R = M_u(g) theta_{u,b} M_b(g)^{-1}
on g. The pair (M_u(f), M_u(g)) keeps X: equal y3-shifts by (F4)(i) for theta_{a_3,u}; if X sees
y4, then u and b lie in one 4-class, and (F4)(i) for theta_{a_C,u} carries S between layers x of
f and x + x0 of g. So it is enough that R acts on (x, z) of g as the identity (B-rows do not see
y2). With sigma the y3-shift of eps_{u,b}(g), K(y) its y4-map at layer y, and y = x - beta_{a_3,b}(g):
- y3: beta_{a_3,u}(g) + sigma - beta_{a_3,b}(g) = 0, by eps_{a_3,b} = eps_{a_3,u} eps_{u,b} on g;
- y4 (only when X sees y4): R acts by Lambda_{a_C,u}(g, y + sigma) o K(y) o Lambda_{a_C,b}(g, y)^{-1}
  = id, by eps_{a_C,b} = eps_{a_C,u} eps_{u,b} on g.
R is the identity exactly, so the B-edges are kept. No multiplier is used here.

So Psi keeps every edge of the fibres of K, and **(O4) closes**. With Lemma H on the clusters where
(H4) holds and Psi = Phi_0 on clusters with B empty, the glued Psi kills the class at level 2.

## 2. What each case uses

- No B-row sees y4: the 4-classes are singletons, M_u is a y3-shift per fibre; Lemma Theta at
  level 3 only.
- 4 in L_B, not in L_in: y4 is free inside; any base per 4-class would do (no Lemma Theta at 4).
- 4 in L_B and in L_in: Lemma Theta at level 4 within each 4-class, used only in (In), for the
  order argument (F4)(iii).
No group, no complement, no condition on the primes, no (NS), no (P).
Why the earlier routes stopped and this does not: Lemma H needs (H4) for N to be normal. The
bases per level of 2a item 5 (C2) and rss used translations only, so they needed (NS); and mixing
the y3-part of one base with the y4-part of another breaks sheared or shape-R slices (rss (O1)).
In (O4) y4 is seen only between paired layers, which M_u moves by one y3-shift, so the y4-shear
eta(h, x) taken from a_C is harmless. That is the whole difference.

## 3. The check: Psi lies in L^{(k)}

Psi fixes every 2-fibre and acts on each by Phi_0 o M_u^{-1}: M_u is affine in each coordinate
with coefficients depending on the coarser ones (an element of W_{>=2}), and Phi_0 is uniform. So
Psi keeps every i-fibre system and is affine at each level; it keeps every edge (section 1, and
the empty or full rows). So Psi is in G and keeps the 4-fibres: Psi is in L^{(k)}, and it is
uniform, as the normalisations above level 2 need. The same holds for the Psi of Lemma H
(Phi_a o xi_u, xi_u the restriction of a uniform element of <c', t>), which settles the check
left in bci-2m-o123.md.

## 4. Remarks

- In (O4) c' may have level-4 multipliers mu(h, x) that vary with x on a fibre h. c' maps the
  pairs of a row at layer x to pairs at layer x + 1 with one y2-map, so every non-trivial level-4
  row S of the chord satisfies S = (mu(h, x)/mu(h, x')) S + c: a varying multiplier forces every
  seen level-4 row to be symmetric under the ratio. Not used above; it explains why the controls
  of section 5 pass in family C.
- bci-2m-rstar.md, Lemma E (b): "P - (b' - u') lies in Z_{p2} x (pi-part of H_2) inside H_j"
  assumes H_2 inside pi(H_j) (or b - u in H_2 + pi(H_j), which is Lemma Theta). It holds for j in
  L_in; in general it is false (counterexample on 2310 in bci-2m-rstar.md, j outside L_in). Lemma E is used by neither Lemma H, nor rss
  sections 1-3, nor this note.

## 5. Tests (scripts/bci_2m_o4.js)

Shape (bci-2m-o123.md section 5): Z_{2q} positions, H_2 = 0, one cluster; row 0 inside; the other
rows B-rows of shape T, nested at x0 = 0, empty or full; c' = pi t kappa pi^{-1} with y2-multipliers
1, 2 alternately, level-4 multipliers r4 (+-1, or of order p2 when p2 | p4 - 1) depending on
(y1 mod q, y3) or on y3, kappa a y4-shift by 4-component; also c'' = c' lambda, lambda a y4-translation
constant on the 4-components of the chord (a web automorphism in (O4)), and unit powers. Families:
C (4 in L_in and L_B, tagged MIXED: the (O4) case of o123), B (4 in L_B only), A (4 in L_in only).
For each element (made to act as t on Z_{2q}): Psi of section 1 built and checked to be a web
automorphism, uniform, with the y2-multipliers of Phi_0 (not all 1 in every instance); Lemma Theta
at level 3 and on the 4-classes; Babai. Controls: ctl0 (y4 left fixed), ctl1 (y4 from the one base
a_3).

| n | family | chords | elements | Psi ok | ctl0 ok | ctl1 ok | Babai fail |
|---|---|---|---|---|---|---|---|
| 2310 | C | 99 | 559 | 559 | 559 | 559 | 0 |
| 2310 | B | 93 | 536 | 536 | 327 | 536 | 0 |
| 2310 | A | 158 | 904 | 904 | 904 | 872 | 0 |
| 2730 | C | 33 | 184 | 184 | 184 | 184 | 0 |
| 2730 | B | 48 | 274 | 274 | 156 | 274 | 0 |
| 2730 | A | 60 | 342 | 342 | 342 | 331 | 0 |
| 6006 | C | 20 | 113 | 113 | 113 | 113 | 0 |
| 6006 | B | 19 | 110 | 110 | 68 | 110 | 0 |

(2310: seeds 21, 22; 2730 = 2.3.5.7.13: seed 31; 6006 = 2.3.7.11.13: seed 23; each run under
5 minutes.) Lemma Theta never failed; the level-4 multiplier of theta_{a_3,u} varied with y3 on
a fibre in about 40% of the elements. Full automorphism groups: one computed (2310, family C,
|G| about 6.3 10^23), 14 sampled regular elements of t G_v, all conjugate to T; seven other group
computations hit their time limit.

What the tests do and do not cover.
- Family B exercises the y4-part: theta_{u,b} is not trivial on the B-pairs in 40% of the
  elements, ctl0 then fails, Psi does not. Family A exercises (In) at level 4: ctl1 fails in 43
  elements (an inside level-4 row not stable under the multiplier of theta_{a_3,u}), Psi does not.
- Family C (the case of o123) does **not** separate Psi from the controls: in every element
  generated, theta_{u,b} acts trivially on (x, z) of the B-pairs, and the inside level-4 rows were
  symmetric under the multiplier ratios (remark of section 4). So the tests there check only that
  no failure occurs; whether theta can be non-trivial on the B-pairs in family C is not known.
- H_2 = 0 only; one cluster; x0 = 0; no family with shape-T inside rows and nested inside rows
  together; elements are conjugates of t (times lambda), not general regular elements.
