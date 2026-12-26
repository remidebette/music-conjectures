# Gap 2, k = 4, mixed clusters: one base and a power (on paper, not refereed)

Notation of bci-2m-k4-rest.md, sections 2 and 2a. Cluster K, components Gamma_u meeting K,
theta_{a,b} = c'^{a'} t^{b'-a'} c'^{-b'}, Phi_a = t^{a'} c'^{-a'} (global automorphisms),
Phi_0 = Phi_a theta_{a,u} on Gamma_u.

## 1. Reformulation

Write Psi = Phi_a o Xi_u on the fibres of Gamma_u inside K, one base a for all of K. Psi is what
section 8.2 needs (fixes every 2-fibre, affine in y2, multiplier rho_0/rho_u on Gamma_u, an
automorphism) if
- (Y) Xi_u acts on y2 exactly as theta_{a,u} on every fibre of Gamma_u in K (then the y2-part of
  Psi is that of Phi_0, so rows with empty or full slices, inside K or between clusters, are
  kept);
- (In) Xi_u keeps the edges between fibres of Gamma_u inside K;
- (Bv) for every B-row X and fibre f of Gamma_u in K, Xi_u induces the identity on V/Per(X).
B-edges f in Gamma_b, g in Gamma_e: Phi_a is global, and (Xi_b on f, Xi_e on g) moves v only
inside its Per(X)-coset, so v' - v in X is kept. Nothing about multipliers is used.

## 2. The power

Twin step (section 2): for every B-row X and every fibre f of K (each row of Ct joins every
fibre of K), theta_{a,u} induces on V/Per(X) a map e_{X,f} independent of s. Hence theta^K
induces e_{X,f}^K. Put Xi_u = theta_{a,u}^K with

  K = 1 mod ord(phi_f)  (phi_f the y2-action of theta_{a,u}, f in Gamma_u in K),
  K = 0 mod ord(e_{X,f}) (all B-rows X, all f in Gamma_u in K).

(Y), (Bv) hold by the choice, (In) because theta^K is global. Such K exists iff

  (C*) gcd( lcm_f ord phi_f , lcm_{X,f} ord e_{X,f} ) = 1.

ord phi_f divides p2 * ord(nu_u), nu_u = r2(0)/r2(u - a) (component indices), so it divides
p2(p2 - 1). ord e_{X,f} divides p3^a p4^b times the orders of the level-l multipliers of
theta_{a,u} at the levels l seen by X, which divide p_l - 1.

Consequences.
- Lemma Theta (multipliers 1 at the levels of L_B) gives e unipotent, order | p3 p4: (C*) holds.
  This is (C1) again, with no base per level.
- **Item 6 (i) closes.** A level-4 multiplier of order p3 (p3 | p4 - 1, 6090) is prime to
  p2(p2 - 1): it never enters (C*).
- Item 6 (ii) closes whenever the multipliers that are not 1 have order prime to
  p2(p2 - 1) and nu_u.
- Levels of L_B outside L_in can still be handled by item 4's exact composition when no shape-S
  B-row sees them (they are separable: no inside row sees them).

## 3. The exact residual

(R*) A cluster K and a component Gamma_u in K such that for every base a in K some prime l
divides both
- ord(phi) of theta_{a,u} on a fibre of Gamma_u in K, with l | p2(p2 - 1), and
- the order of a level-j multiplier of theta_{a,u} on Gamma_u, with j in L_B, l | p_j - 1
  (and u - a not in H_2 + pi(H_j), otherwise Lemma Theta makes it 1).
l = 2 is always possible (2 | p2 - 1, p_j - 1): a sign -1 at level 2 and at level j together.
l = p2 also when p2 | p_j - 1 and nu_u = 1 (2310: 5 | 10).
Approaches tried. (b) does not apply: l is not p3. (c) does not help: in the shape below every
base fails. (d) was not reached. The other way out is a second automorphism carrying the
l-part of nu_u with a B-visible part of order prime to l. None was found among c'^{2q j},
theta^M and their products: the powers c'^{2q j} have y2-multiplier 1.

## 4. Chord shape to build on 2310 (q, p2, p3, p4 = 3, 5, 7, 11)

Level-2 positions Z_6.
- N*_2 = {0}: H_2 = 0, six components Gamma_u = {note u, block u}. Row 0 is not constant in y2
  and has a shape-S slice (seeing y3 and y4), so L_in = {3, 4}.
- B-row 2 = Z_5 x (T x Z_11), shape T: it gives pi(H_3) = Z_3, so c3 = 2.
- B-row 3 = Z_5 x (Z_7 x R), shape R: it gives H_4 = Z_2 x Z_5 x Z_7, so c4 = 3.
- Every other row is empty or full.
The cluster is all of Z_6. For any base a, u = a + 1 has u - a in neither pi(H_3) nor pi(H_4).
c' is uniform, acts as +1 on Z_6, and has these multipliers (any orbit products are 1):
- level 2: r2 = (1, 2, 1, 2, 1, 2), so nu = 3, of order 4 in Z_5^x;
- level 3: r3 = (1, -1) on parities;
- level 4: r4 = (1, -1, 1) on residues mod 3.
The shifts are chosen so that c' is regular. Build A as a union of <t, c'>-orbits of
differences with those rows, keep it if it is aperiodic, then test:
- (1) whether some automorphism fixing every 2-fibre has y2-multiplier r2(0)/r2(u) on Gamma_u
  (the class step's Psi);
- (2) Babai: <c'> conjugate to <t>.
(1) failing while (2) holds breaks the method; (2) failing is a counterexample. For 6090, the
same shape with Z_5 -> Z_5, 7 -> 7, 11 -> 29, and r4 of order 2, tests the l = 2 residual there.
