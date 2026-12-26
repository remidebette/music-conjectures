# Lemma NGA: worked on paper

Notation of bci-2m-squarefree-proof.md. "Global configuration (j; l = k, l' = k-1)":
H_k misses Z_{p_{k-1}}, i.e. every position of N*_k has one y_{k-1}-difference, w.l.o.g. 0
(translate A). Then A \ U is a union of K-cosets, U = ker(y_{k-1}), K = <e_k>: A is a U/K
generalised wreath product. Slices at level j = k-2 are X = ({0} x S) u (T x Z_{p_k}), 0 notin T,
S in Z_{p_k}, or T x Z_{p_k}.

## 1. NGA as stated is false (harmless)

Layer group Lambda: for g : Z_{p_{k-1}} -> Z_{p_k}, phi_g adds g(y_{k-1}) to y_k on BOTH sides.
Edges with y_{k-1}-difference 0 keep their difference; the others lie in (A\U), K-invariant. So
phi_g is a web automorphism. (Likewise y_k -> lambda_a y_k on layer a when every layer slice S
is <lambda_a>-stable.)

c' = t phi_g with sum_a g(a) = 0: c' keeps every fibre system, is affine with all multipliers 1,
acts on positions as t; c'^n has y_k-shift (n/p_{k-1}) sum g = 0, and c'^{n/p_k} has shift
n/p_k != 0, so c' is regular. On 2310 (j = 2): zeta = c'^6 has y_4-shift 6 + sum_{i<6} g(a+i)
= 6 - g(a-1) on layer a: it varies with y_3. Multiplier version: prod lambda_a = 1, zeta has
multiplier prod_{i<6} lambda_{a+i} = lambda_{a-1}^{-1}. These c' are conjugate to t (g, lambda
are coboundaries), so no BCI counterexample; but the statement must be the relative one.

## 2. What the proofs need holds in the global configuration (j = k-2)

(a) Seen sub-pairs go to seen sub-pairs. A uniform zeta maps note (f,s,y) -> (., ., mu_s y +
sigma_s), block (f+D,s+e,y) -> (., ., mu'_{s+e} y + sigma'_{s+e}); the image of the seen
sub-pair (difference 0) is seen, so at difference 0 again, for every y: mu, sigma are one value
on all (j+1)-fibres of f and f+D. On the T-part, differences go d -> mu d.

(b) Level k on a seen sub-pair: lambda equal on both ends (level-k Lemma 4.2, proved), so
lambda_{s,y} = lambda_y; S_{target} = lambda_y S + (g'_{s+e,y} - g_{s,y}); S has no period, so
the translation depends on (e, y) only; Hom(Z_{p_j}, Z_{p_k}) = 0 makes g_{.,y}, g'_{.,y}
constant and the translation C_y constant in e. So for each FIXED y, phi_y = lambda_y x + C_y
is one map for all e, and Phi = (d -> mu d) x phi_y is a product map carrying every slice.
lambda_y may vary with y (section 1): irrelevant, any one y serves.

(c) Lemma 4.4*_j. If a != a', Phi carries A_{D,e} to A_{D,e+delta} for all e; Phi^{p_j} keeps
every slice; if p_j does not divide ord(Phi) then Phi keeps every slice: D constant, a
contradiction. For zeta a power of c' (in particular c'^{2m_{<j}}): mu = 1, since zeta commutes
with c'^{2m_{<j+1}} (a translation rho != 0 on (j+1)-fibres, one value on (j+1)-components,
6.2*_{j+1}) and maps (f,s) into its (j+1)-component (the slices see y_{j+1}). If sigma = 0 every
y is fixed; if sigma != 0 replace zeta by zeta^{p_{j+1}} (translations p_{j+1}a, p_{j+1}a',
still different). Then zeta fixes the k-fibre (f,s,y) up to s, within one k-component, and
commutes with c'^{2m/p_k}: lambda_y = 1. So Phi = (1, translation), order 1 or p_k: no spiral
exception, even on 2310 where 5 | 11 - 1.

(d) Constant rows stay constant (second half of (C_j)): for Z_{p_j} x X, image slice at each
target position is lambda_y S + c with c a function of mu's' - mu s (both mu = mu' and mu != mu'),
forced affine, hence constant by Hom; T-part is mu T + const by the same argument on Z_{p_{k-1}}.
Hence 4.2*_j, 6.2*_j in the configuration.

(e) Gap 2 at i = k-2, |W| = 1, global configuration. On a B-pair theta has one y_{k-1}-shift
sigma (by (a)), and level-k shifts h(y) equal on both ends (the image row is the same B-row,
S has no period), a function of the layer only. N*-pairs in the cluster: kappa_y with
ord(phi) kappa_y = 0, kappa_y = 0 per y. So the above-i part of theta_{a,b} on a cluster K is one
element eps_{a,b}(K) of Q = Z_{p_k} wr Z_{p_{k-1}} ((y,x) -> (y + sigma, x + h(y)), applied on
both sides of K: an automorphism of the cluster, since all its rows have the nested form).
eps_{a,e} = eps_{a,b} o eps_{b,e} (composition of theta exact). tau_u(K) = eps_{a_K,u}(K),
eps_{a,b} = tau_a^{-1} tau_b, Psi = Phi_0 o tau_u(K)^{-1} on fibres of Gamma_u in K. The B-edge
check of 2qrp section 7 runs verbatim with the group Q in place of Z_p.

## 3. Residuals

R1 Mixed case: a slice sees y_k at one y_{k-1} value, but H_k contains Z_{p_{k-1}} (other rows see
   other values). (a) still gives mu = mu', but the target difference w_e varies with e, and the
   Hom step compares g' at different layers y + w_e. NGA's hypothesis excludes it; it needs the
   "outside nested Gap A" argument.
R2 Deeper nests (k >= 5): l < k (S in Z_{M_{>=l}}, maps in W_{>=l}, no unique translation) or
   two or more intermediate coordinates. Scheme of (b) (fix the note's intermediate tuple, vary
   y_j, unique map modulo Stab, Hom(Z_{p_j}, .) = 0) needs uniqueness modulo a stabiliser that is
   not a subgroup of translations.
R3 Gap 1 (route (i)) does not follow: the layer construction shows the level-l multipliers of
   Delta on M need not be 1 for a general uniform element (for c' = t phi_lambda, Delta =
   phi_lambda shifted). That example has m = 1, so it is not a case-(b) counterexample. Needed
     instead:
   Psi = Delta^j on M with its level-l part replaced by a Lambda-type layer map that keeps the
   M-internal NC rows; open, because Delta moves row w to w' != w.
