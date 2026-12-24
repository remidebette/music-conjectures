# R1 and Gap 1 for k = 4, on paper (not refereed)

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
L = < (e,d) - (e',d') : d in W_e, d' in W_{e'} > <= Z_{p2} x Z_{p3}. L projects onto Z_{p2};
Hom(Z_{p2}, Z_{p3}) = 0, so L is everything or Z_{p2} x 0, the latter iff W_e = {w} with w
independent of e ("locally nested"). In R1 (singletons w_e varying) L is everything: one lambda.

Step 3 (shifts, L everything). The translation carrying lambda S_{e,d} onto its target row is
unique, so g'(P + (e,d)) - g(P) = C(e,d); hence chi(v) = g(P+v) - g(P) does not depend on P for v
in the difference set, extends to a homomorphism L -> Z_{p4}, which is 0 (|L| | p2 p3). So g, g', C
are constant. y3-shifts beta_{s,e} = b'_{s+e} - b_s: two pair maps carrying X_e to one target
(Lemma 4.3 at level 3) differ by psi in Stab(X_e) with y3-part a translation t and y4-multiplier 1
(one lambda); psi^{p4} is the y3-translation p4 t, and X_e sees y3, so t = 0. (This avoids the
trap p3 | p4 - 1, where X_e could be a y3-spiral.) So beta depends on e only; Hom makes it constant.
Result: one product map Phi = (kappa . + beta) x (lambda . + C), X_{nu e + delta} = Phi(X_e) for
all e. Shapes S x Z_{p4}, Z_{p3} x R: the same argument on one coordinate. Locally nested: nga 2(b)
verbatim (a family Phi_y with common y3-part); that argument is local and never uses "H_4 misses
Z_{p3}".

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
