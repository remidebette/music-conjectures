# The class step at a middle level, uniformly: a transfer, then one element per piece

**Status: on paper; read by an adversarial referee with repair A (main text 8.3), no gap, two
wording repairs written in (section 8); read again as part of the general-`k` chain by the
end-to-end referee (main text, "What was refereed"), no gap, one repair (M1: fact (F7) and step 8
of Lemma Q), written in after that read and then read by a further referee: it holds.** This note proves the
class step of the main text (section 8.2)
at every level `2 ≤ i ≤ k − 1`, for every `k`, with no case analysis on clusters, nests, classes or
outside levels. It contains (O\*) of `bci-2m-k5.md` and its narrowings (O\*\*), (O\*\*\*), (O⁴) of
`bci-2m-ostar.md`, `bci-2m-ostar2.md`, `bci-2m-ostar3.md`. With it, BCI for every chord on
`n = 2m`, `m` odd squarefree, is proved on paper for every number of primes given the cited
results; read end to end by one referee; not formalised in Lean; tested on samples only
(status, cited results and proof order at the top of `bci-2m-squarefree-proof.md`). Tests on 30030 (section 6) found no failure of the
construction in 636 instances (250 of them tagged open by the earlier lemmas' tests) and no Babai
failure; tests on 10374 with odd `ℓ` (section 7) found no failure of the construction in 153.

Notation of the main text (sections 1, 4, 6–8), `bci-2m-k5.md` (sections 2–3) and
`bci-2m-k4-rest.md` (sections 2, 2a). `c'` satisfies `(IH_i)`: it acts on the `i`-fibres as `t`,
and it is uniform. `ρ = ρ^{(i)}`: `c'^{2m_{<i}}` translates `y_i` by `ρ(F) ≠ 0` on the `i`-fibre
`F`. The components at level `i` are the cosets of `H_i` (note fibres) with the block fibres joined to
them by rows of `N*_i`; `e_0 ∈ N*_i` is fixed, so the block fibres of the component of the note
coset `u + H_i` are `u + e_0 + H_i`. `c = [Z_{2m_{<i}} : H_i]`, a squarefree divisor of `2m_{<i}`.
For an integer `x`, `Φ_x = t^x c'^{−x}`.

## 0. What the class step needs, and the facts used

**(CS).** A web automorphism `Ψ`, uniform and fixing every `i`-fibre, whose `y_i`-multiplier `ν(F)`
on each `i`-fibre `F` (of either side) makes `ν(F) ρ(F)` one value for all `F`.

Then `Ψ c' Ψ^{−1}` has one `y_i`-translation `ρ'' = νρ` on every `i`-fibre, which is what the fibre
step (5) and 8.3 use. Only the multiplier is prescribed; the shifts of `Ψ` in `y_i` are free. (The
earlier notes asked for the whole `y_i`-part of `Φ_0`; that is more than (CS).) `Ψ` may be built as a
product `ψ_J ⋯ ψ_1`, each `ψ_j` a uniform automorphism fixing every `i`-fibre, chosen for the element
`c'_{j−1} = ψ_{j−1} ⋯ ψ_1 c' (ψ_{j−1} ⋯ ψ_1)^{−1}`: every `c'_j` satisfies `(IH_i)` (`ψ_j` fixes the
`i`-fibres, keeps every fibre system and is uniform), so every fact below holds for it.

Facts used, all proved earlier for every `k`. In this note (F1)–(F7) name these facts; outside
it they are cited as "(F1) of the class-step note", and so on. They are not the (F1) of
`bci-2qrp-proof.md` section 7 (a slice with no translation symmetry) nor the (F1)–(F4) of
`bci-2m-o4.md`.
- (F1) *6.2\*\_l for every `l ≥ i`* (Lemma S and its corollary, `bci-2m-k5.md` section 2): `ρ^{(l)}`
  is one value on each `l`-component. In particular `ρ` is a function on `Z_{2m_{<i}}/H_i ≅ Z_c`
  (per side, the block function being the note function shifted by `e_0`).
- (F2) *Multipliers of `c'`-words* (`bci-2m-k4-rest.md` 2a): the multiplier of `c'^x` on an
  `l`-fibre `F` is `ρ^{(l)}(c'^x F)/ρ^{(l)}(F)`; that of `t` is 1. So `Φ_x` fixes every `i`-fibre and
  has `y_i`-multiplier `ρ(F − x)/ρ(F)` on `F` (`c'^{−x}` moves `i`-fibres by `−x`).
- (F3) *Lemma Theta, in the form its proof gives* (`bci-2m-k4-rest.md` 2a item 2): if `δ` is an
  integer whose image in `Z_{2m_{<l}}` lies in `H_l`, then `Φ_δ` maps every `l`-fibre into its own
  `l`-component with level-`l` multiplier 1. (The proof: `c_l` divides `δ`; `t^δ` and `c'^δ` fix
  every `l`-component, `⟨c'⟩` being regular on them; then (F1). The end-to-end referee read this
  proof for a general level: it holds, and needs only `c_l | δ`, `⟨c'⟩` regular on the
  `l`-components, and 6.2\*\_l.)
- (F4) *`H_l` is a product of coordinate subgroups* of `Z_{2m_{<l}}` (a subgroup of a cyclic group
  of squarefree order).
- (F5) *Twin classes* (Lemma T, `bci-2m-k4-rest.md` sections 0 and 2): an automorphism fixing two
  fibres joined by a row `D` maps the cosets of `Per(A_D)` in each to cosets of `Per(A_D)`.
  (In this note "Lemma T" is always this twin criterion; the transfer of section 1 is Lemma Tr.)
- (F6) *Rows between components are constant in `y_i`*: a row of `N*_i` from a note fibre in
  `u + H_i` ends in `u + e_0 + H_i`, the same component.
- (F7) *Rows between clusters* have only empty or full slices (the definition of clusters,
  `bci-2m-k4-rest.md` section 2, read at level `i`). Such a row outside `N*_i` is constant in
  `y_i` as well, so it is empty or full, and every map fixing the fibres keeps it. A row of `N*_i`
  with only empty or full slices can join two clusters and still see `y_i`; it lies in
  `e_0 + H_i` (`H_i = ⟨N*_i − N*_i⟩`), so both its ends lie in one component (F6). Step 8 of
  Lemma Q treats it.

  *Earlier form, false.* (F7) used to say that every row between clusters is constant in `y_i`
  "by (F6)". (F6) is about rows between different components, and one component can hold several
  clusters. Example, found by the end-to-end referee and checked here by computer (periods and
  rows): `n = 210 = 2·3·5·7`, level `i = 2`, coordinates `(D, y_2, y_3) ∈ Z_6 × Z_5 × Z_7`; the
  chord with row 0 = `{0} × Z_7` (the slice at `y_2 = 0` full, the others empty), row 2 =
  `{(0, 0)}`, row 5 = `Z_5 × {0}`, the other rows empty (as a set of residues mod 210: `a ≡ 0`
  mod 6 and mod 5, or `a ≡ 2` mod 6 and `a ≡ 0` mod 35, or `a ≡ 5` mod 6 and `a ≡ 0` mod 7). It is
  aperiodic. `N*_2 = {0, 2}`, `H_2 = {0, 2, 4}`, `c = 2`, which divides `p_2 − 1 = 4`. The rows
  with a non-trivial slice are 2 and 5, so the note fibres of a cluster are a coset of `{0, 3}`:
  one cluster has note fibres `{0, 3}` and block fibres `{2, 5}`, another note fibres `{1, 4}` and
  block fibres `{0, 3}`. Row 0 joins the note fibre 0 to the block fibre 0, in different clusters,
  and it is not constant in `y_2`.

## 1. Lemma Tr (transfer)

For a prime `ℓ` and `z ∈ Z_{p_i}^×` write `z = z_ℓ z_{ℓ'}` (ℓ-part and ℓ′-part in the cyclic group
`Z_{p_i}^×`); for a function, the same pointwise.

**Lemma Tr (transfer).** Let `ℓ` be a prime dividing `p_i − 1`.
- (a) If `ℓ ∤ c`, there is `ψ ∈ ⟨c', t⟩`, fixing every `i`-fibre, such that `ψ c' ψ^{−1}` has
  `ρ_ℓ` constant and the same `ρ_{ℓ'}` as `c'`.
- (b) If `ℓ | c`, there is such a `ψ` with `ρ_ℓ` a function of the `Z_ℓ`-coordinate of the
  position alone (for block fibres, of the position minus `e_0`), and the same `ρ_{ℓ'}`.

*Proof.* Conjugating by `ψ` fixing every `i`-fibre with `y_i`-multiplier `ν` replaces `ρ(F)` by
`ν(F) ρ(F)`: if `ψ` acts on `y_i` of `F` by `s ↦ νs + σ`, then `ψ (s ↦ s + ρ) ψ^{−1} = (s ↦ s + νρ)`.
- (a) `{0, …, c − 1}` is a transversal of `H_i = cZ_{2m_{<i}}`. By (F2), `Π = Φ_0 Φ_1 ⋯ Φ_{c−1}` has
  `y_i`-multiplier `∏_x ρ(F − x)/ρ(F)^c = P/ρ(F)^c` on every `F`, with `P = ∏_{y ∈ Z_c} ρ(y)`, the
  same on both sides (the block function is a shift of the note function). Take `b` with
  `bc ≡ 1` modulo the ℓ-part of `p_i − 1` and `b ≡ 0` modulo its ℓ′-part (Chinese remainders; `ℓ ∤ c`).
  `ψ = Π^b` gives `ν ρ = P^b ρ^{1 − bc}`, whose ℓ-part is `(P^b)_ℓ`, a constant, and whose ℓ′-part
  is `ρ_{ℓ'}`.
- (b) Let `T_ℓ = {0, ℓ, 2ℓ, …, c − ℓ}`, a transversal of `H_i` in the subgroup of `Z_{2m_{<i}}` with
  `Z_ℓ`-coordinate 0 (modulo `H_i` it is `ℓZ_c`, of order `c/ℓ`, prime to `ℓ` as `c` is squarefree).
  `Π_ℓ = ∏_{x ∈ T_ℓ} Φ_x` has multiplier `P_ℓ(F)/ρ(F)^{c/ℓ}`, where `P_ℓ(F)` is the product of `ρ` over
  the components whose `Z_ℓ`-coordinate is that of `F`. Take `a` with `a c/ℓ ≡ 1` modulo the ℓ-part
  of `p_i − 1` and `a ≡ 0` modulo its ℓ′-part. `ψ = Π_ℓ^a` gives `ν ρ = P_ℓ^a ρ^{1 − ac/ℓ}`: its
  ℓ-part is `(P_ℓ^a)_ℓ`, a function of the `Z_ℓ`-coordinate, and its ℓ′-part is `ρ_{ℓ'}`. ∎

**Corollary.** If `gcd(c, p_i − 1) = 1`, the class step holds with `Ψ` a product of powers of
products of the `Φ_x`, an element of `⟨c', t⟩`: apply (a) for each prime of `p_i − 1`.

So the class step only has to deal with the primes `ℓ` that divide both `c` (so `ℓ | 2m_{<i}` and
`Z_ℓ ⊄ H_i`) and `p_i − 1`, one at a time, and for each the target multiplier depends on one
coordinate, `Z_ℓ`, of the position. In the cohomological language of the task: the class lives in
the coinvariants of `Z_c` acting on the multiplier module, and the norm over a subgroup of order
prime to `ℓ` is invertible on ℓ-parts; what survives is the part over `Z_c/ℓZ_c ≅ Z_ℓ`, on which the
norm is the `ℓ`-th power and is not invertible.

## 2. Lemma Q (one element per piece)

Fix a prime `ℓ` with `ℓ | c` and `ℓ | p_i − 1`, and suppose (Lemma Tr (b)) that `ρ_ℓ(F) = f(r(F))`,
where `r(F) ∈ Z_ℓ` is the `Z_ℓ`-coordinate of the position of `F` (minus `e_0` for a block fibre).

*Pieces.* The *piece* `P_r`, `r ∈ Z_ℓ`, is the set of `i`-fibres `F` with `r(F) = r`. It is a union of
components, since `Z_ℓ ⊄ H_i` and `H_i` is a product of coordinate subgroups (F4). A row `D` joins a
note fibre of `P_r` to a block fibre of `P_{r'}`, `r' − r` the `Z_ℓ`-coordinate of `D − e_0`, the same
for every note fibre: call `D` a *within* row if that coordinate is 0, a *between* row otherwise. A
between row joins two components, so it is constant in `y_i` (F6). For a cluster `K` let `L_in^P`
be the levels `> i` seen by a slice of a within row of `K` and `L_B^P` those seen by a slice of a
between row of `K`, and `L_c^P = L_in^P ∩ L_B^P`. (Within rows include the rows inside components
and the joining rows between components of one piece; so `L_in ⊆ L_in^P`, and `L_B^P ⊆ L_B`.)

*Elements.* Let `x_r ∈ Z_n` have `Z_ℓ`-coordinate `r` and every other coordinate 0 (on
`Z_2 × Z_{p_1} × ⋯ × Z_{p_k}`), read as an integer, and `ξ_r` the ℓ-part of `Φ_{x_r}` (a power of
it). `x_0 = 0`, `ξ_0 = 1`.

**Lemma Q.** For each cluster `K` define `Ψ_ℓ` on the fibres of `K` in `P_r`: at `y_i` and at the levels
of `L_in^P \ L_B^P` it takes the parts of `ξ_r` (each a function of the coarser coordinates of the
input point); at every other level (those of `L_B^P`, and those no slice of `K` sees) it is the
identity. Then `Ψ_ℓ` is a uniform web automorphism fixing every `i`-fibre, and its `y_i`-multiplier on
`F ∈ P_r` is `f(0)/f(r)`. So `Ψ_ℓ c' Ψ_ℓ^{−1}` has `ρ_ℓ` constant and the same `ρ_{ℓ'}`.

*Proof.*
1. *Every level of `L_c^P` contains `Z_ℓ` in its `H_l`.* Let `l ∈ L_c^P`: a within row `D_w` and a
   between row `D_b` of `K` both have a slice that sees `l`, that is a position `(D_w, …)` and a
   position `(D_b, …)` in `N*_l` (main text section 1, "Periods of slices"). Their difference lies in
   `H_l`, and its `Z_ℓ`-coordinate is that of `D_b − D_w`, which is not 0. By (F4), `Z_ℓ ⊆ H_l`.
2. *`Φ_{x_r}` has multiplier 1 at every level of `L_c^P`*, on every `l`-fibre: the image of `x_r` in
   `Z_{2m_{<l}}` lies in `Z_ℓ ⊆ H_l`; apply (F3).
3. *The `L_c^P`-part is a homomorphism.* For `g` fixing every `i`-fibre (a web automorphism) and a
   fibre `h` of `K`:
   - (T_P) for a between row `X` from `h` that sees `l`, the `l`-part of `g` on `h` does not depend
     on `y_i` or on the coordinates outside `L_X` (twin step, `bci-2m-k4-rest.md` section 2: `X` is
     constant in `y_i`, and every row of `Ct` joins every fibre of `K`, so `X` occurs at `h`);
   - (I_P) the `(y_i, L_in^P)`-part of `g` on `h` does not depend on the coordinates outside
     `L_in^P`: by (F5), `g` maps the cosets of `⋂ Per(A_D)` (over the within rows `D` at `h`) to such
     cosets, and that intersection is the product of the coordinate groups of the levels outside
     `L_in^P` (a level `l > i` lies outside `Per(A_D)` exactly when a slice of `A_D` sees it). This
     is partial result (i) of `bci-2m-k5.md` section 4 with the within rows in place of the rows
     inside components; the argument uses only that `g` fixes both fibres of each row.

   So for `l ∈ L_c^P` the `l`-part depends only on the coordinates of `L_c^P`, and `g ↦` (its
   `L_c^P`-part on `h`) is a homomorphism into the uniform maps of `∏_{l ∈ L_c^P} Z_{p_l}`.
   The combination of (T_P) and (I_P) uses the product structure of the fibre: `h` is the
   product of the coordinate sets `Z_{p_i}` and `Z_{p_l}`, `l > i`, so a function on it that
   depends only on the coordinates in a set `A` (here `L_X`, by (T_P)) and only on those in a
   set `B` (here `y_i` and `L_in^P`, by (I_P)) depends only on those in `A ∩ B` (change the
   coordinates outside `A` first, then those outside `B`; each change keeps the value). One
   between row `X` that sees `l` suffices: `y_i ∉ A`, and `L_X ∩ L_in^P ⊆ L_B^P ∩ L_in^P =
   L_c^P`. This is what makes
   the `L_c^P`-part a quotient action, a map of the `L_c^P`-coordinates alone, also when a
   between level is finer than a within-only level (a level of `L_c^P` above a level of
   `L_in^P \ L_B^P`): its coefficients cannot depend on the coarser within-only coordinates.
4. *`ξ_r` is the identity at every level of `L_c^P`.* By 2 and 3 the `L_c^P`-part `u` of `Φ_{x_r}` on
   `h` is unitriangular, so its order is a product of primes `p_l > p_i > ℓ`, and it divides the ℓ′-part
   of the order of `Φ_{x_r}`. `ξ_r = Φ_{x_r}^e` with `e ≡ 0` modulo that ℓ′-part, so its `L_c^P`-part
   is `u^e = 1`.
5. *`Ψ_ℓ` is a uniform bijection of each fibre fixing it*: each level is affine in its coordinate with
   a non-zero multiplier, the coefficients functions of the coarser input coordinates.
6. *Edges of within rows.* Let `D` be a within row from `h ∈ P_r` to `h + D ∈ P_r`. Whether two
   points are joined depends only on their `y_i`- and `L_{A_D}`-coordinates, `L_{A_D} ⊆ L_in^P`. For
   every point `Q` of `h` or `h + D`, `Ψ_ℓ(Q)` and `ξ_r(Q)` have the same `y_i`- and
   `L_in^P`-coordinates: at `y_i` and at `L_in^P \ L_B^P` by definition (same part, same input); at
   `L_c^P` both are the identity (step 4). `ξ_r` is a web automorphism, so `Ψ_ℓ` keeps the edge.
7. *Edges of between rows.* Such a row is constant in `y_i`, and whether two points are joined
   depends only on their `L_X`-coordinates, `L_X ⊆ L_B^P`. `Ψ_ℓ` is the identity at the levels of
   `L_B^P` on every piece. So it keeps the edge.
8. *Edges between clusters.* Such a row has only empty or full slices (F7). If it is outside
   `N*_i` it is empty or full, and `Ψ_ℓ`, which fixes the fibres, keeps it. If it is a row `D` of
   `N*_i`, it lies in `e_0 + H_i`, so its note fibre `h` and its block fibre `h + D` lie in one
   component (F6), hence in one piece `P_r`. It sees `y_i` only: whether two points are joined
   depends only on their `y_i`-coordinates. On every fibre of `P_r`, whatever its cluster, `Ψ_ℓ`
   acts on `y_i` by the `y_i`-part of the same automorphism `ξ_r`: an affine map of `y_i` whose
   coefficients depend on the `i`-fibre only (step 5); `ξ_r` fixes `h` and `h + D`, so it keeps
   the row `D`. So `Ψ_ℓ(Q)` and `ξ_r(Q)` have the same `y_i`-coordinate for every point `Q` of
   `h` and of `h + D`, and the edge is kept as in step 6. (`bci-2qrp-proof.md` section 7 treats
   these edges in the same way: "Edges inside `Γ_u` between clusters".)
9. *The multiplier.* On `F ∈ P_r` it is that of `ξ_r`, the ℓ-part of `ρ(F − x_r)/ρ(F)` (F2), that is
   `f(r(F) − r)/f(r(F)) = f(0)/f(r)`. The new `ρ` is `f(0) ρ_{ℓ'}`. ∎

*In words.* On the piece `P_0` nothing moves. On `P_r` the map is the element `ξ_r` seen only through
the levels that the rows of the piece see and the rows leaving it do not. The levels seen both ways
are exactly those whose `H_l` contains `Z_ℓ`, and on them `ξ_r`, a translation by `x_r ∈ Z_ℓ`
conjugated into place, does nothing.

## 3. The class step

**Theorem (class step at level `i`, `2 ≤ i ≤ k − 1`, every `k`).** Under `(IH_i)`, (CS) holds.

*Proof.* Let `ℓ_1, …, ℓ_s` be the primes of `p_i − 1`. For `j = 1, …, s` in turn: if `ℓ_j ∤ c` apply
Lemma Tr (a); if `ℓ_j | c` apply Lemma Tr (b), then Lemma Q. Each step conjugates the current element
by a uniform web automorphism fixing every `i`-fibre, makes the `ℓ_j`-part of `ρ` constant, and leaves
the other parts unchanged (its `y_i`-multipliers are `ℓ_j`-elements: in (a) and (b) because the
exponent is `≡ 0` modulo the `ℓ_j'`-part, in Lemma Q because `ξ_r` is an `ℓ_j`-element). At the end `ρ`
is constant, and the product of the conjugators is `Ψ`. ∎

Nothing in it depends on the cluster: not on `|L_K|`, (H\*), nests, `L_B ⊆ L_in`, the classes of
the levels, crossing, outside levels, or which primes divide which `p_l − 1`. At `k = 4` it gives
another proof of the class step at level 2 (Lemma H, (O2), (O4) and the case tree of the main text
are then not needed), and at level `k − 1` another proof of the `2qrp` section 7 step.

*Where the earlier rounds lost their way.* They kept the target of `Φ_0`, the `y_i`-part of
`t^{u'} c'^{−u'}` on each component `Γ_u`, with `u'` in the coset `u + H_i`. Then the gluing elements
`θ_{a,u}` move along every coordinate of `Z_{2m_{<i}}` in which the components differ, and they carry
multipliers at every level `l` whose `H_l` misses one of those coordinates: the bad levels, their
classes (one partition per level, by the coordinates that `H_l` misses), crossings between them, and
outside levels. Lemma Tr shows that only the coordinates `Z_ℓ` with `ℓ | gcd(c, p_i − 1)` matter for
the multiplier, one at a time, and moving along `Z_ℓ` alone is harmless at every level seen across
the pieces, by step 1. The obstruction "a bad level of `L_c`" disappears because the element used
is chosen in the right coordinate, not because anything is conjugated at a higher level.

## 4. The three strategies of the task

1. *Levels one at a time, cocycles, Hall subgroups.* The per-level and Hall formulations do not
   close the step; the averaging they point to does. A choice of `ζ_u` in a Hall ϖ-subgroup `C` of `G`
   (or the canonical `(θ_{a,u})_ϖ`) fails for the reason recorded in `bci-2m-ostar2.md` section 4:
   ϖ-parts are not multiplicative, and `G_0` contains ϖ-elements (multipliers of ϖ-order at higher
   levels), so no normal `G_1 ⊆ G_0` with a ϖ′-quotient structure makes the sections compose. What
   works is the transfer (norm) on the target itself, Lemma Tr: it is the "averaging" of the task,
   applied to the multiplier class rather than to the gluing elements. It removes every prime of
   `p_i − 1` not dividing `c`, and reduces the others to a function of one coordinate. After that the
   cocycle on the graph of pieces is trivialised by elements with no multiplier at the levels where
   the gluing happens (Lemma Q), so no H¹ vanishing is needed.
2. *Change what is conjugated, top down.* Normalising `c'` at the levels above `i` before the step at
   `i` would need the class steps at those levels, which need `(IH_l)`, which needs level `i`: it is
   circular as stated. Its aim, "no bad multiplier on the gluing elements", is reached instead by the
   choice `x_r ∈ Z_ℓ` (step 2 of Lemma Q). The only conjugations are at level `i`, by elements fixing
   the `i`-fibres (Lemma Tr).
3. *Smaller BCI.* Not needed. The natural smaller structures are a quotient by a fibre system (a
   coloured structure, whose automorphisms need not lift to the web) and the pair graph of one row
   (the web of `A_D ⊂ Z_{M_{≥i}}`, odd squarefree, BCI by Kovács–Somlai, arXiv:2509.02778, Theorem 1.3,
   p. 2): the latter gives conjugators pair by pair, with no gluing across pairs, which is the whole
   difficulty.

## 5. What this supersedes, and what it still uses

- *Superseded as parts of the proof* (kept as records): Lemma R and Lemma H\* (`bci-2m-k5.md`),
  Lemmas C, E, N, F (`bci-2m-ostar.md`), G, G\* (`bci-2m-ostar2.md`), I, P, X, G\*′
  (`bci-2m-ostar3.md`), and at `k = 4` Lemma H, (O2), (O4) and the case tree for the class step.
  Their statements are not withdrawn; they are no longer needed.
- *Used:* Lemma S (6.2\*\_l at every level; refereed), Lemma Theta (2a item 2, refereed at
  `k = 4`; its proof is written for any `δ ∈ H_l` and any level, and the end-to-end referee read
  it for a general level: it holds), the twin step and Lemma T (the twin criterion, `bci-2m-k4-rest.md` section 0; refereed),
  partial result (i) of `bci-2m-k5.md` section 4 (checked there) read for within rows.
- *Then for `k ≥ 5`:* with (K), Gap 1, Lemma 5.1, case (c) (`bci-2m-k5.md` section 2, refereed), the
  equal translations by repair A (main text 8.3, refereed with this note), the top level (8.1) and
  the assembly (8.5), every step of the induction is written. So `(BCI_k)` for every `k` is
  **proved on paper given the cited results**, and the general-`k` chain has been read end to end
  by one referee (main text, "What was refereed").

What a referee should check first (as written before the referee of section 8):
- step 1 of Lemma Q (two rows seeing `l` give a difference in `H_l`; its `Z_ℓ`-coordinate);
- (I_P): the twin-class argument with within rows that join different components of one piece (the
  earlier (I) used only rows inside components);
- that only the multiplier of `Ψ` in `y_i` is needed (section 0), as the fibre step (5) and 8.3 use
  it: the earlier notes asked for the `y_i`-part of `Φ_0`, shifts included;
- the exponents in Lemma Tr (the ℓ-part and ℓ′-part of `p_i − 1`; `c/ℓ` prime to `ℓ`);
- the order of the conjugations in section 3 (each step uses the facts for the current element).

## 6. Tests (`scripts/bci_2m_ostar.js`, extended)

*New in the script:* `halvesStep` (section header "the uniform class step"). For `ℓ = 2` at level 2
on 30030 (`p_2 = 5`, positions `Z_6`, `H_2 = 0`, `c = 6`, so `gcd(c, p_2 − 1) = 2`): Lemma Tr (b) when
`ρ` is not already a function of the half (`Π = Φ_0 Φ_2 Φ_4`, `a = 3`), then `ξ` = the 2-part of
`Φ_m`, `m = n/2`, and `Ψ` as in Lemma Q on the half 1, the identity on the half 0. Checked: `Ψ` is a
bijection, a web automorphism (every note and every element of the chord), uniform (sampled), and
`Ψ c Ψ^{−1}` has one `y_2`-translation on all twelve 2-fibres. Probe `xiTrivLc`: `ξ` is the identity at
the levels of `L_c^P` (sampled). Controls: `halvesY2` (`ξ` at `y_2` only), `halvesFull` (`ξ` at every
level on the half 1). Options `OS_HALVES_ONLY=1` (skip the earlier maps, for speed) and `OS_Y2RAND=1`
(the `y_2`-multipliers of `π` random by position mod 6, so that Lemma Tr has to normalise `ρ`).

*Runs* (each `node scripts/bci_2m_ostar.js 3,5,7,11,13 FAM COUNT 2 SEED TL` under 5 minutes, four at
a time, with `OS_HALVES_ONLY=1 OS_MIX=2`):
- default `y_2`-multipliers: X45 seeds 91 and 307, O2 233, R2 75, O45 75, O5 41, O43q 93, O1 211, O1q 212,
  F5 32, F4 33, C5 31, O2s 34, X45b 221, R2q 305, O45q 306 (16 runs);
- `OS_Y2RAND=1`: X45 301, O45 302, R2 303, O5 304;
- one run with every earlier map as well (no `OS_HALVES_ONLY`), X45 seed 91, 16 instances: the map on
  `y_2` alone worked on 0, Lemma C on 4, Lemma G\* on 8, the per-level recipe on 16, the map of Lemma
  Q on 16 (all 8 crossing instances among them). Not counted in the table.

| runs | chords | regular elements | instances | `halves` ok | tagged open before (`hyp=open`) | crossing (`CROSS`) | `halvesY2` failed | normalised by Lemma Tr | Babai fail |
|---|---|---|---|---|---|---|---|---|---|
| default | 87 | 503 | 503 | 503 | 156 (all ok) | 18 (all ok) | 237 | 0 | 0 |
| `OS_Y2RAND` | 23 | 133 | 133 | 133 | 94 (all ok) | 11 (all ok) | 0 | 131 | 0 |

(An instance is one regular element on one chord; the tags are those of `bci-2m-ostar2.md` section 5
and `bci-2m-ostar3.md` section 5, computed as before.) The probe `xiTrivLc` held on all 636. Every
element was of Babai type `T` (160) or `Tu` (476), with no failure.

What this shows and does not show:
- The map of Lemma Q is a web automorphism that kills the class on every instance, including all
  crossing instances (X45) and all instances that no earlier lemma's hypotheses covered.
- The control `halvesY2` failed on 237 of the default instances, so the parts copied at
  `L_in^P \ L_B^P` are needed there. In the `OS_Y2RAND` runs it never failed: those runs test the
  normalisation of Lemma Tr, not that the copied parts are needed.
- Only `ℓ = 2`, `H_2 = 0`, one cluster, positions `Z_6`; no odd `ℓ` (it needs `ℓ | p_i − 1` with
  `ℓ | 2m_{<i}`, first at level 2 with `p_1 = 3`, `p_2 = 7`, already at `k = 4`:
  `n = 6006 = 2·3·7·11·13`; an earlier version of this line said `k ≥ 5`) and no `H_i ≠ 0`.
  Section 7 tests odd `ℓ` and `H_2 ≠ 0` on 10374. Elements are still conjugates of `t` by uniform maps and words in them (`OS_MIX`), so a
  solution of (CS) exists by construction; the tests check this particular map, not that (CS) is
  solvable.
- The `k = 4` scripts were not rerun with the new map.

## 7. Tests with odd `ℓ` (`scripts/bci_2m_lemma_q.js`)

Written for the referee of section 8. `n = 10374 = 2·3·7·13·19` (`k = 4`), level 2: positions
`Z_6`, `p_2 = 7`, so `ℓ = 2` and `ℓ = 3`, both dividing `c = 6` when `H_2 = 0`; when `H_2 ≠ 0`
here `c = 3` and `ℓ = 2` goes through Lemma Tr (a). The primes of `p_2 − 1` are treated in random
order; for each, Lemma Tr, then (when `ℓ | c`) the map `Ψ_ℓ` of Lemma Q, checked as a bijection, a
web automorphism fixing every 2-fibre, uniform (sampled) and making the ℓ-part of `ρ` constant.
Probe `trivLc`: `ξ_r` is the identity at `L_c^P`. Controls: `y2` (`ξ_r` at `y_2` only), `full`
(`ξ_r` at every level on `P_r`). The script's header describes the elements and the chords.

Runs: `node scripts/bci_2m_lemma_q.js 3,7,13,19 COUNT SEED 290`, seeds 11–14, four at a time, each
under 5 minutes; 46, 39, 35 and 33 instances (one instance is one regular element on one chord).
The script is deterministic: rerun with these counts it gives the same instances, line by line.

| | `ℓ = 3` | `ℓ = 2` |
|---|---|---|
| steps of Lemma Q (Lemma Tr (b), then `Ψ_ℓ`) | 153 | 137 (16 instances with `c = 3` use Lemma Tr (a)) |
| `Ψ_ℓ` correct | 153 | 137 |
| probe `trivLc` held | 153 | 137 |
| `L_c^P` and `L_in^P \ L_B^P` both non-empty | 85 | 45 |
| of these, `ξ_r` moves a within-only level and the class is not trivial | 82 | 7 |
| a level of `L_c^P` finer than a within-only level, and `ξ_r` moves a within-only level | 25 | 3 |
| `L_B^P ⊄ L_in^P` | 8 | 3 |
| control `y2` failed | 47 | 1 |
| control `full` failed | 0 | 0 |

In all 153 instances the final `ρ` is constant; 16 instances have `H_2 ≠ 0` (`c = 3`), all
correct. No Babai check was made.

What this shows and does not show:
- Lemma Q's map works with odd `ℓ`, with `H_2 ≠ 0`, and with a between level finer than a
  within-only level, where the repair (b) of step 3 matters.
- The `y2` control fails, so the parts at `L_in^P \ L_B^P` are needed. The `full` control never
  failed, also in the 11 steps with `L_B^P ⊄ L_in^P`: these runs do not show that the identity at
  the levels of `L_B^P` is needed.
- `c'` is a conjugate of `t` by construction, so (CS) is solvable by construction; `k = 4` only;
  no Babai check.

## 8. Referee

An adversarial referee read this note and repair A (main text 8.3). Verdict: **both hold; no
gap; two wording repairs**, both written in:
- the name "Lemma T" was used for the transfer and for the twin criterion (F5): the transfer is
  now Lemma Tr, here and in `bci-2m-squarefree-proof.md` and `scripts/bci_2m_ostar.js`;
- step 3 of Lemma Q now says that combining (T_P) and (I_P) uses the product structure of the
  fibre, and that this makes the `L_c^P`-part a quotient action also when a between level is
  finer than a within-only level.

Point by point:
- *Only the multiplier is needed* (section 0, (CS)): the fibre step (5) and 8.3 use only the one
  `y_i`-translation of the conjugated element; the shifts of `Ψ` are free. Holds.
- *Lemma Tr* (transfer), (a) and (b), with its exponents: holds.
- *Lemma Q,* every step (checked in six parts, (a)–(f) in the referee's report): holds, with the
  wording repair of step 3.
- *The four kinds of rows* in the edge checks (rows inside a component, within rows between two
  components of one piece, between rows, rows between clusters): each is kept. Holds. (The last
  kind was judged on the earlier form of (F7); see the repair of (F7) and of step 8, which a
  further referee read and found to hold.)
- *Repair A* (main text 8.3), both `i ≥ 2` (6.2\*\_i) and `i = 1` ((K) and Lemma 5.2): holds.

*Taken as given, not re-read* (refereed earlier): the cited results; Lemma S; (K); Gap 1; the
bottom level; the chain; the top level.

*Its test* was `scripts/bci_2m_lemma_q.js` in its first form (section 7, same numbers). Its
limits, as the referee gave them: the `full` control never failed; `c'` is a conjugate of `t` by
construction; `k = 4` only; no Babai check.

## 9. What is open

- For the class step: nothing; refereed (section 8), and read again in the end-to-end read of
  the general-`k` chain (main text, "What was refereed"); its repair M1 (fact (F7), step 8 of
  Lemma Q) was written in after that read; a further referee read it, with every place
  that used the earlier (F7): it holds.
- For `(BCI_k)`: `n = 4m`; Lean.
- Tests not done: several clusters as a tracked case (the odd-`ℓ` script does not record
  clusters), odd `ℓ` for `k ≥ 5`, the `k = 4`
  families of the earlier scripts with this map, a Babai check with the odd-`ℓ` families.
- Lean: nothing here is formalised.
