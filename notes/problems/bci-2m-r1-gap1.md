# R1 and Gap 1 for k = 4, on paper

Refereed with the k = 4 proof (last section of bci-2m-squarefree-proof.md). Steps 2 and 3 of R1
were rewritten after that referee (its repair of Step 3); a second referee checked R1 Steps 2-4,
and its one added line is in Step 3. The Gap 1
part below is superseded by bci-2m-gap1-k4.md.

Notation of bci-2m-squarefree-proof.md and bci-2m-nga.md. k = 4, primes q = p1 < p2 < p3 < p4.

## R1: proved for k = 4 (and with it (C_2) in the form the proofs need)

zeta uniform; pair: note 2-fibre f, block f + D, D in N*_2. y2-maps s -> nu s + a, nu' s + a';
on 3-fibre (f,s): y3 -> kappa_s y3 + b_s; on 4-fibre (f,s,y): y4 -> lambda_{s,y} y4 + g_{s,y};
primes on the block side. X_e = A_{D,e} in Z_{p3} x Z_{p4}; W_e = set of y3-differences d where its
level-4 row S_{e,d} is non-trivial. All slices one W-kind, so |W_e| is constant.

Step 1 (level 3). If X_e sees y3, (D,e) in N*_3 and the level-3 Lemma 4.2 (level k-1, proved)
gives kappa_s = kappa'_{s+e}: one kappa on the pair.

Step 2 (level-4 multipliers). Note 4-fibre (s,y) is joined non-trivially to block (s+e, y+d) iff
d in W_e; across such a join lambda is equal (top level). So lambda is constant on cosets of
L = < (e,d) - (e',d') : d in W_e, d' in W_{e'} > <= Z_{p2} x Z_{p3}. This group is cyclic of
squarefree order, so its subgroups are products of coordinate subgroups: 0, Z_{p2} x 0,
0 x Z_{p3} and everything. L projects onto Z_{p2} (take e != e'), so L is Z_{p2} x 0 or
everything. It is Z_{p2} x 0 iff d = d' for all such pairs, i.e. W_e = {w} with w independent of
e ("locally nested"). Otherwise (R1: singletons w_e that vary; or |W_e| >= 2) L is everything,
and lambda is one value on the pair.

Step 3 (shifts, L everything), in four steps whose order matters. All slices X_e see the same
levels: by Lemma T (bci-2m-k4-rest.md section 0) zeta preserves which levels a slice sees, and
zeta permutes the slices of the row transitively. ("One W-kind" alone does not give it: a shear
can turn shape R into shape S.) Main case: X_e sees y3 and
y4, so W_e is non-empty and Per(X_e) = 0 (a product of coordinate subgroups missing both). By
Step 1, kappa_s = kappa'_{s+e} for all s, e, so kappa is one value; by Step 2 so is lambda.
(i) At fixed (s, e) the shift does not depend on y. For d in W_e the level-4 row S_{e,d} between
  the 4-fibres (s, y) and (s+e, y+d) goes to the level-4 row of the image pair at y2-difference
  nu'(s+e) + a' - nu s - a and y3-difference kappa d + beta_{s,e}, beta_{s,e} = b'_{s+e} - b_s;
  neither depends on y. The image is lambda S_{e,d} + C(s,e,y,d), C(s,e,y,d) = g'_{s+e,y+d} -
  g_{s,y}. A non-empty, non-full subset of Z_{p4} has no period, so this translation is unique:
  C(s,e,y,d) = C(s,e,d).
(ii) g depends on s only. Let d in W_e, d' in W_{e'}, s' = s + e - e'. The block 4-fibre
  (s+e, y+d) is also (s'+e', (y+d-d') + d'), and the two expressions of g' there give
  g_{s',y+d-d'} - g_{s,y} = C(s,e,d) - C(s',e',d'), independent of y. So each generator
  v = (e-e', d-d') of L moves (s, y) to (s, y) + v and changes g by an amount that depends on s
  and v, not on y. L is everything, so a sum of generators is (0, t) with t != 0; walking along
  it from (s, y) gives g_{s,y+t} - g_{s,y} = K(s), independent of y. Over the cycle y, y + t,
  ..., y + p3 t = y the steps sum to 0, so p3 K(s) = 0 in Z_{p4}, K(s) = 0, and g_{s,y} = h(s).
  Then g'_{s+e,y+d} = h(s) + C(s,e,d) for every block 4-fibre (choose e, then d in W_e): g' =
  h'(s'), and C(s,e,d) = h'(s+e) - h(s) =: C(s,e).
(iii) beta depends on e only. Here nu = nu': in every use zeta acts on the pair by
  y2-translations (zeta = c'^{2p1}, or a power of c' with multiplier 1 at level 2); rows
  constant in y2 with nu != nu' are Step 5. By (i)-(ii) the pair map at (s, e) is
  Phi_{s,e}(d, w) = (kappa d + beta_{s,e}, lambda w + C(s,e)), the same for every y and y4, and
  for fixed e all of them carry X_e onto one target, the slice of the image row at
  nu e + (a' - a). For s, s' put psi = Phi_{s',e}^{-1} Phi_{s,e}. It stabilises X_e and is
  (d, w) -> (d + t, w + c) with t = (beta_{s,e} - beta_{s',e})/kappa and
  c = (C(s,e) - C(s',e))/lambda. Its y4-part is a constant translation: this is where (ii) is
  used. So psi^{p4} is the y3-translation by p4 t, (p4 t, 0) is in Per(X_e), and X_e sees y3:
  p4 t = 0, t = 0. Then psi is the y4-translation by c, and X_e sees y4: c = 0. So
  beta_{s,e} = beta_e and C(s,e) = C_e.
(iv) Hom = 0 makes everything constant. From b'_{s+e} = b_s + beta_e for all s, e,
  b_{s+u} - b_s = beta_{u+e} - beta_e does not depend on s, so u -> b_{s+u} - b_s is a
  homomorphism Z_{p2} -> Z_{p3}, hence 0: b is constant, then b'_{s'} = b + beta_{s'-s} for all
  s makes beta and b' constant. Likewise h, h' and C, with Hom(Z_{p2}, Z_{p4}) = 0.
Why the order: before (ii), psi's y4-part would be z -> z + g~(y + t) - g~(y), a shear, and a
sheared X_e can be stabilised by such a psi with t != 0 (bci-2m-k4-rest.md section 3). Since
psi is a translation, the trap p3 | p4 - 1 (X_e a y3-spiral) does not arise.
Result: one product map Phi = (kappa . + beta) x (lambda . + C) with X*_{nu e + delta} = Phi(X_e)
for all e, X* the slices of the image row (X* = X when zeta fixes the pair), delta = a' - a.
Shapes S x Z_{p4}, Z_{p3} x R: the same steps on the one coordinate seen. Locally nested: nga
2(b) verbatim (a family Phi_y with common y3-part); that argument is local and never uses "H_4
misses Z_{p3}".

Step 4 (no spiral exception for zeta = c'^{2p1}). All 3-fibres of the pair lie in one 3-component
(every slice sees y3); zeta commutes with c'^{2p1p2}, a translation constant on components:
kappa = 1. If L is everything, all 4-fibres of the pair lie in one 4-component; c'^{2m/p4} gives
lambda = 1. So Phi is a translation, order | p3 p4, prime to p2. Locally nested: zeta^{p3} as in
nga 2(c). Hence Lemmas 4.4*_2, 6.2*_2.

Step 5 (constant rows stay constant, for 4.2*_2). Row Z_{p2} x X. nu = nu': Step 3 with target
index nu e + c. nu != nu': characters of Z_{p2} x Z_{p3} x Z_{p2} with values in characteristic p4;
right side on (psi(nu'-nu), 0, psi nu'), g' on (phi, chi, phi), g on (phi, chi, 0): forces the right
side constant and g, g' functions of y3 only; |W| >= 2 makes them constant, |W| = 1 is nga 2(d).

Conclusion: Lemmas 4.2*_2, 4.4*_2, 6.2*_2 hold for k = 4 in every configuration; gap R is closed
at k = 4. The strict (C_2) ("one map") fails only in the locally nested case, by a y-dependent
y4-multiplier (nga section 1). Check against the tests: every strict-(C_2) failure seen should
have W_e = {w} constant; one with L everything would refute Step 3.

## Gap 1: sharpened, not closed

(a) Ratio form. Killing needs Psi fixing the four classes, fibre-preserving, affine, with
y1-multipliers (u on M^c, m u on M) for some u; "identity off M" is one choice.

(b) ord(m) odd: closed. Delta has ratio m^2; Psi = Delta^j, 2j = 1 mod ord(m), is a global
automorphism, no Y-edge condition. Only the 2-part of m matters. Class-fixing elements of <c', t>
have ratios in <m^2>, so for ord(m) even (e.g. m = -1) the construction must leave <c', t>.

(c) A failure would not be harmless. In case (b) every conjugator g with g t g^-1 in <c'> can be
made to fix all four classes (it maps c'^2-orbits = classes to classes; compose with a power of t;
it cannot swap block classes: twin classes in the CN half have size divisible by q, in the NC half
they are cosets of the intersection of the Per(A_{eta',w}), of order prime to q). On the quotient it
is affine on each class (normalises a q-cycle), so it is a Psi of form (a), provided it keeps the
2-fibre system. So no coboundary-type harmless failure exists here: a failure of (a) is a BCI
counterexample candidate.

(d) Multipliers: Delta_N = c'^N t^{-N}, N = p2 ... p_{k-1} (35 on 2310), odd, has Delta's
y1-multipliers and level-l multiplier 1 at every level l seen by Y and an NC row: H_l >= Z_2 x Z_q
so the number c_l of l-components divides N; <c'> is regular on components; multipliers of c' are
constant on components with orbit product 1 (6.2*_l; l = 2 from R1); N steps = N/c_l orbits.
Needs no translation action of c' on the intermediate coordinates (route (iii)'s circle avoided).

(e) Test data (coordinator): route (i) fails in all 222 cases on 2310 and 18/27 on 2730, but
"Delta on M with the parts at some levels >= 2 dropped" kills the class in every instance.
Reading: dropping level l is legal iff the dropped map T_l (Delta's level-l part on M, inverted,
other coordinates fixed) keeps every NC row inside M; a multiplier -1 can be dropped when the NC
rows at level l are stable under it layer by layer (layer group of nga section 1, multiplier
version), so route (i) is not needed. Open statement:

(S_Delta) For each level l seen by Y, the level-l part of Delta on M lies in the group of maps of
M, fixing all other coordinates, that keep every NC row (contains the translations of y_l, and the
layer maps y_l -> lambda(.) y_l + h(.) on layers on which the NC rows' seen level-l rows sit).

Given (S_Delta), Psi = Delta on M with all levels seen by Y dropped works: it is T o Delta, T an
automorphism of Gamma_M, and Psi moves points only within Per(Y)-cosets. Proved instances:
l = 2 (one component, 2qrp (S)); l = 4 in the global configuration with S_l stable under the layer
multipliers (2qrp case (b) item 4 with multipliers allowed). Open: l = 3 or 4 when H_l misses Z_{p2}
and NC rows see l at several intermediate tuples. Fallback if (S_Delta) fails: Delta_N of (d), which
removes multipliers; then only constancy of shifts modulo the same group is needed.

Configuration to probe (2310): q = 3, m = -1; Y = Z_5 x {0} x S, S = -S in Z_11 (Per(Y) = Z_5);
NC half nested, level 4 seen only at y3-difference 0 (H_4 = y3 = 0, 7 layers); c' with y3-shift 1 on
M and level-4 multipliers lambda(y3) in {+-1}, product 1, not all 1. Record: does dropping y3, y4
from Delta work (expected yes, layer group), and does Delta_7 have multiplier 1 (expected yes).
