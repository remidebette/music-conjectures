# (R*) at k = 4: observation (2) as a lemma, and why it does not kill (R*)

Notation of bci-2m-k4-rest.md sections 2, 2a and bci-2m-mixed.md.

## Multiplier formula
theta_{a,u} = c'^{a'} t^delta c'^{-u'}, delta = u' - a'. On an l-fibre F (theta F = F) its level-l
multiplier is rho(F - u') / rho(F - a') (positions in Z_{2 m_{<l}}, rho = rho^(l) of 6.2*_l, one
value per l-component). Lemma Theta is the case where F - u', F - a' lie in one l-component.

## Lemma E (observation (2))
Let D be a B-row, constant in y2, slice X seeing level j, joining f in Gamma_u to g = f + D in
Gamma_b (b = u + D mod H_2), representatives chosen by the rule (b' - u' = D mod 2q up to H_2,
0 at p2, p3, p4).
(a) f and g lie in one j-component: every (D, s, ...) with the inner positions of X is in N*_j,
    and Z_{p2} (and, for j = 4 with X of shape R, Z_{p3}) lies in H_j. So c' has one level-j
    multiplier on f u g (this is 4.2*_j; c' maps the B-pair to a B-pair of the same row, and
    mu != mu' would make the image slice full, Lemma 4.3 last case).
(b) For j in L_in: theta_{a,u} on f and theta_{a,b} on g have the same level-j multiplier.
    Proof: X sees j and j is in L_in, so b - u lies in H_2 + pi(H_j) (k4-rest 2a item 3) and
    theta_{u,b} keeps every j-component with level-j multiplier 1 (Lemma Theta). On g,
    theta_{a,b} = theta_{a,u} theta_{u,b}, and the multiplier of theta_{a,u} is constant on
    j-components (the formula); f and g lie in one j-component by (a). QED
    (The first proof claimed that P - (b' - u') lies in H_j; that holds when b - u is in
    H_2 + pi(H_j), not in general.)
    **(b) is false for j outside L_in** (the (O2) situation). Counterexample on 2310, positions D
    in Z_6, coordinates (D, y2, y3, y4): row 0 = T_s x Z_11 with T_s = {1,2,4}, {1,3}, {0,5}, {2},
    {6,1} for s = 0..4; row 2 = T_s x Z_11 with T_s = {0}, {3,4}, {1,2,6}, {5,0}, {2,3}; row 1 =
    Z_5 x Z_7 x {1,3,8,10}; the other rows empty. So H_2 = <2>, L_in = {3}, and B-row 1 sees y4
    only. c' = pi t pi^{-1}, pi multiplying y4 by m(D) on notes and by m(D - 1) on blocks,
    m = (1, -1, 1, 1, 1, 1). With a = u = 0 and b' = 1155 by the rule, theta_{a,u} = id while
    theta_{a,b} has level-4 multiplier -1 on block fibre 5, the other end of row 1 from note
    fibre 4. Checked by scripts/bci_2m_lemma_e.js (the chord is aperiodic and c' is a regular
    web automorphism).
    Nothing in the final chain uses Lemma E (b): neither Lemma H nor (O2) (bci-2m-o123.md), nor
    (O4) (bci-2m-o4.md), nor rss sections 1-3.
So, for B-rows seeing levels of L_in, the two ends get the same multiplier from
Phi_0 = Phi_a theta_{a,.}. It does NOT give multiplier 1.

## Why the deduction "multiplier 1" fails
In the (R*) shape of mixed.md section 4 (2310, rho3 = (1, -1) on parities, H_2 = 0, B-row 2 of
shape T sees level 3, pi(H_3) = Z_3): for u = a + 1, F - u' and F - a' have different parities,
so theta_{a,a+1} has level-3 multiplier -1 on every fibre of Gamma_{a+1}, and also on
Gamma_{a+3}, the other end of B-row 2. Nothing in the row calculus forces rho^(3) to agree on
the two 3-components (rows between them are constant in y3). So "multiplier 1 on every component
a B-row joins" is false with one base; it holds only for bases in the j-class (Lemma Theta).
(Test (1), 0/62,548, is over random mixed chords; in the R* shape no single base puts u - a in
pi(H_3) cap pi(H_4) = 0.) The arithmetic check holds (p3, p4 > p2, so p3, p4 do not divide
p2(p2 - 1)) but is not reached.

## What (3) says, read with Lemma E
The right correction keeps theta's multipliers instead of removing them: by Lemma E (j in L_in), Phi_0
already has matching multipliers at both ends of each B-row seeing j, so a B-edge is kept iff the y_j-shifts match
modulo Per(X). Inside edges: theta's above-2 map Phi on an N*_2-pair satisfies
A_{phi(e)} = Phi(A_e); a Psi with y2-multiplier nu of even order must carry a map with the same
effect on the slices, e.g. Phi = (-x + beta, z): then A_{3e} = Phi(A_e) with A_e not symmetric
is allowed, so no Psi with identity y3-part exists. Hence any working Psi has y3-multiplier -1 on
Gamma_u, i.e. the y3-part of theta is kept, and only y4 (shape R, constant on fibres) and the
translations are corrected: "y4-part of theta, y3 identity" in tau.

## Exact residual (replaces R*)
(R**) Mixed cluster, base a, j in Lc seen by a B-row D joining Gamma_u, Gamma_b with
u - a not in H_2 + pi(H_j). With tau_u = translations (y_j, j in L_B) plus the y_j-part of
theta for levels whose B-rows have shape R: the y_j-shift defect
sigma_g(theta_{u,b}) (translation by Lemma Theta, as b - u in pi(H_j)) must be a coboundary
kappa_b - kappa_u over the B-graph of K, and the kappa_u must lie in Per of every inside slice.
The coboundary part follows from exact composition; the Per part is the N*_2-pair argument
(Case II / Lemma 4.4*_3 via theta^{N2}), which now needs N2 = 0 mod ord(lambda_j); possible
when ord(lambda_j) | p2(p2 - 1) (e.g. lambda = -1) but not proved in general, nor written.
