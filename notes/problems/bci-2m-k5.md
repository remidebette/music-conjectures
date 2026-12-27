# BCI for `n = 2m` with `k ≥ 5` odd primes: what the `k = 4` proof needs, and what is left

**Status of the theorem (every `k`):** every chord on `n = 2m` notes, `m` odd squarefree, is
determined by its web up to `x ↦ rx + t` (`Z_{2m}` is BCI): **proved on paper for every `k`
given the cited results; read end to end by one referee; not formalised in Lean; tested by
computer on samples only (`k = 4`: 2310, 2730, 6006, 6090, 10374; `k = 5`: 30030; the end-to-end
runs for `k = 1, …, 5`), which check the proof's constructions and not the theorem itself for
`k ≥ 5`.** The passes, the cited results and the proof order are at the top of
`bci-2m-squarefree-proof.md`; (K) and Gap 1 are stated there once for general `k` (section 8.4).
Open: `n = 4m`, Lean. With Kovács–Somlai (odd squarefree `n`) this gives every squarefree
`n`.

**Status of this note: on paper. A referee read Lemma S, Lemma H\*, (K) and Gap 1 for every `k`
and found that they hold; Lemma R it checked only at the points where it could break (section 9).**
Repair A (main text 8.3) has since been refereed with `bci-2m-class-step-uniform.md`, and this
note was read again in the end-to-end read of the general-`k` chain (no gap). Proved
here, for every `k`:
- Lemma S: the multiplier half of the row calculus (6.2\*\_j, 4.2\*\_j, 4.4\*\_j) at every level.
  It replaces R1 and Lemma NGA, and it is the only part of Gap R that the later steps use.
- (K), Gap 1, Lemma 5.1, case (c) and the equal translations (repair A, main text 8.3), given
  Lemma S.
- The class steps at levels `k − 1` and `k − 2`.
- At a level `2 ≤ i ≤ k − 3`, the class step when the cluster sees at most two levels above `i`
  (Lemma R), or when it satisfies the condition (H\*) and every level a joining row sees is also
  seen inside (Lemma H\*). Both are superseded as parts of the proof by
  `bci-2m-class-step-uniform.md` (statements not withdrawn).

**Open when this note was written, closed since:** the class step at a level `2 ≤ i ≤ k − 3`, for
a cluster that sees three or more levels above `i` and either fails (H\*) or has a joining row that
sees a level not seen inside. The precise statement is (O\*), section 4. The tests (section 6)
found no BCI failure and no failure of the constructions. They are weak where they matter most:
section 6 says why.

**Narrowed by `bci-2m-ostar.md`** (on paper; read by a second reader in `bci-2m-ostar2.md` section
1, with no mathematical gap found). Lemma C closes (O\*) on every cluster where no level of
`L_c = L_in ∩ L_B` carries a bad multiplier (in particular where every joining row sees every
level of `L_c`), whatever (H\*) and `L_B` do. Lemma F closes the clusters with one non-global level
at the top of `L_c` surrounded by nests. What is open there is (O\*\*) (for `k = 5` its rows 8a–8d).
Its tests on 30030 break the map on `y_2` alone and found no BCI failure.

**Narrowed again by `bci-2m-ostar2.md`** (on paper, not refereed). Lemma G\* closes (O\*\*) when
the classes of the non-global levels of `L_c` form a chain and every joining row that sees an
outside level sees a level with the finest classes. What is open is (O\*\*\*) there: crossing
classes, and outside levels on joining rows that miss the finest bad level. `k = 5` is not closed.

**Narrowed again by `bci-2m-ostar3.md`** (on paper, not refereed; Lemmas G and G\* read by a
second reader in `bci-2m-ostar2.md` section 6). Lemma X closes crossing classes of two levels in
one shape (at 30030: levels 4 and 5, nested over 3, multipliers constant on fibres). Lemma G\*′
closes the outside levels whenever the slices that see one meet the chain at one place. What is
open is (O⁴) there. `k = 5` is not closed.

**Closed by `bci-2m-class-step-uniform.md`** (on paper; read by a referee, no gap, two wording
repairs written in). A transfer on the multiplier class and one element per residue class of the
components prove the class step at every level `2 ≤ i ≤ k − 1` for every `k`, (O\*) and its
narrowings included, with no case analysis. The narrowings below are kept as records.

Notation of `bci-2m-squarefree-proof.md` (sections 1, 4, 6–8), `bci-2m-k4-rest.md` (sections 0,
2, 2a), `bci-2m-o123.md` and `bci-2m-o4.md`. `V_i = Z_{p_{i+1}} × ⋯ × Z_{p_k}` are the
coordinates above level `i`. A *cluster* at level `i` and the rows `Nt`, `Ct`, `B` are as at level
2 (`bci-2m-k4-rest.md`, section 2), read at level `i`. `L_in` and `L_B` are the levels `> i` seen
by a slice of a row inside a component and by a `B`-row; `L_K` is the set of levels `> i` seen by
some slice of `K`. A *joining row* is a `B`-row.

## 1. The steps the `k = 4` proof proves only for `k = 4`

For each step: where it is proved at `k = 4`, the fact about four levels it uses, the statement it
needs for every `k`, and its status here.

| Step | Where at `k = 4` | Fact about four levels used | Statement for every `k` | Status |
|---|---|---|---|---|
| 6.2\*\_j, 4.2\*\_j, 4.4\*\_j at `2 ≤ j ≤ k − 2` | R1 (`bci-2m-r1-gap1.md`), Lemma NGA 2 (`bci-2m-nga.md`) | `j = 2` only; slices lie in `Z_{p3} × Z_{p4}` (shapes S, T, R, nested); `L ≤ Z_{p2} × Z_{p3}`; `Hom(Z_{p2}, Z_{p4}) = 0`; the locally nested case done by hand | Lemma S (section 2), at every level, by downward induction | **proved** |
| The strict (C\_j): one product map across a row | R1 Step 3 | as above | not needed: every later step uses only the multiplier forms (my reading, section 2) | **not needed** (false in the locally nested case even at `k = 4`) |
| Lemma T; the twin step | `bci-2m-k4-rest.md` 0, 2 | none | as stated | proved (any `k`) |
| (K): Lemma 5.1 and case (c) | `bci-2m-k4-rest.md` 1 | `N = p2 p3`; 6.2\*, 4.2\* at levels 2, 3, 4 | `N = p_2 ⋯ p_{k−1}`; Lemma S at the levels in `L` | **proved with that change** |
| Gap 1 (bottom, case (b)) | `bci-2m-gap1-k4.md` 1–3 | 4.2\*, 6.2\* at levels 2, 3, 4; `N = p2 p3` | `N = p_2 ⋯ p_{k−1}`; Lemma S at the levels in `L1`; `e = ∏_{l∈L1} p_l` | **proved with that change** |
| Equal translations (8.3) | main text 8.3 | the earlier form: 6.2\*\_l, 4.4\*\_l (multiplier 1) for `l > i`, with a gap at `l ≥ i + 2` | repair A (main text 8.3): 6.2\*\_i for `i ≥ 2`; (K) and Lemma 5.2 for `i = 1` | **proved by repair A** (refereed since, with `bci-2m-class-step-uniform.md`) |
| Class step at level `k − 1` | `2qrp` section 7 | none (slices in `Z_{p_k}`) | as stated | proved (main text) |
| Class step at level `k − 2` | `bci-2m-k4-rest.md` 2, 2a; `bci-2m-o123.md`; `bci-2m-o4.md` | positions `Z_{2q}` | positions `Z_{2m_{<k−2}}`, `π = {p_{k−1}, p_k}` | **proved by reading** (section 5) |
| Class step at level `2 ≤ i ≤ k − 3`, cluster sees `≤ 2` levels above `i` | — | — | Lemma R (section 3) | **proved** |
| Same, `≥ 3` levels, (H\*) holds, `L_B ⊆ L_in` | Lemma H, (H4) | `π = {p3, p4}`; "level-3 multiplier 1, level-4 in the Sylow `p3`" | Lemma H\* (section 3): `π = {p_{i+1}, …, p_k}`, multipliers in the Hall `π`-subgroup of `Z_{p_l}^×` | **proved** |
| Same, `≥ 3` levels, (H\*) holds, `L_B ⊄ L_in` | (O2), `bci-2m-o123.md` 3 | then `L_in` has one level, and the maps are products of two parts | (O2\*), section 4 | **open** |
| Same, `≥ 3` levels, (H\*) fails | (O4), `bci-2m-o4.md` | one nest, level 4 over level 3; the 3-class is the whole cluster | (O4\*), section 4 | **open** |
| Spirals `p_j \| p_l − 1`, `l > j + 1` | 6090 (O3); 2310 (`5 \| 11 − 1` at level 2) | inside the cases above | in Lemma S: only multipliers at seen levels matter, and they become 1; in Lemma H\*: `p_m`-parts with `i < m < l` go into `N`, `p_i`-parts and smaller into `G/N` | **no condition on the primes** in what is proved |
| Top level: twist and fibre lemmas | main text 8.1 | none | as stated | proved (any `k`) |

## 2. Lemma S: the row calculus in multiplier form, at every level

**Lemma S.** Let `j ≥ 2`, `f` a note `j`-fibre, `D ∈ N*_j`, and `ζ` a uniform web automorphism
fixing `f` and the block fibre `f + D`, acting on their `y_j` by translations `a` and `a'`. Write
the slices of `D` as `X_e ⊂ V_j`, `e ∈ Z_{p_j}`, and `L_D` for the set of levels `l > j` seen
by some slice of `D`.
- (a) If `a ≠ a'`, every slice `X_e` sees exactly the levels of `L_D`.
- (b) If `ζ` has multiplier 1 at every level `l ∈ L_D`, on every `l`-fibre inside `f` and inside
  `f + D`, then `a = a'`.

*Proof of (a).* `ζ` maps the layer `(f, s)` to `(f, s + a)` and `(f + D, s + e)` to
`(f + D, s + e + a')`, so it maps the bipartite graph of `X_e` onto that of `X_{e + a' − a}`. On
the note side its twin classes are the cosets of `Per(X_e)` (Lemma T), so `ζ` maps cosets of
`Per(X_e)` onto cosets of `Per(X_{e+a'−a})`. Both are products of coordinate subgroups of the same
order, hence of the same coordinates. As `a' − a` generates `Z_{p_j}`, every slice has the
period of `X_0`.

*Proof of (b).* Suppose `a ≠ a'`. Let `Q_D = ∏_{l ∉ L_D} Z_{p_l}`, the common period of the
slices (a), and `V̄ = V_j/Q_D`. Let `Γ̄` be the bipartite graph on `Z_{p_j} × V̄` (notes and
blocks) with `(s, v) ~ (s', v')` iff `v' − v ∈ X̄_{s'−s}`.
1. *Descent.* Write `ζ(s, v) = (s + a, A_s v)` on `f` and `ζ(s', v') = (s' + a', B_{s'} v')` on
   `f + D`. Since `ζ` keeps the edges, `B_{s+e}(v + X_e) = A_s v + X_{e + a' − a}` for all `s`,
   `e`, `v`. For `q ∈ Q_D` the left side is unchanged when `v` becomes `v + q`. So
   `A_s(v + q) − A_s v ∈ Per(X_{e+a'−a}) = Q_D`, and `A_s` descends to `V̄`; so does `B_{s'}`.
   At a level `l ∈ L_D` the descended map is affine in `y_l` with the multiplier of `ζ`, so 1.
   So the descended `Ā_s`, `B̄_{s'}` lie in the unitriangular group `U` of `V̄`, whose order is a
   product of primes `p_l`, `l ∈ L_D`, all different from `p_j`.
2. *The group.* Let `K_D` be the group of automorphisms of `Γ̄` of the form
   `(s, v) ↦ (s + α, A_s v)` on notes and `(s', v') ↦ (s' + α', B_{s'} v')` on blocks, with all
   `A_s, B_{s'} ∈ U`. The map `K_D → Z_{p_j}^2`, `(α, α')`, is a homomorphism. Its kernel embeds
   in `U^{p_j} × U^{p_j}`, so it has order prime to `p_j`. Its image contains `(1, 1)`, from
   `τ = t^w` with `w ≡ 0 mod 2m_{<j}` and mod every `p_l`, `l > j`, and `w ≡ 1 mod p_j` (a
   `y_j`-translation by 1, identity on `V_j`). It contains `(a, a')`, from `ζ̄`. So the image is
   `Z_{p_j}^2`.
3. *Sylow* (the argument of (K), `bci-2m-k4-rest.md` section 1). A Sylow `p_j`-subgroup `S` of
   `K_D` containing `τ` has order `p_j^2`, meets the kernel trivially, and is isomorphic to
   `Z_{p_j}^2`. Take `ζ_0 ∈ S` over `(0, u)`, `u ≠ 0`. It commutes with `τ`, so its `A_s` and
   `B_{s'}` do not depend on `s`, `s'`. From `ζ_0^{p_j} = 1`, `A^{p_j} = B^{p_j} = 1`, and as `U`
   has order prime to `p_j`, `A = B = 1`. So shifting the block layers by `u` is an automorphism
   of `Γ̄`: `X̄_e = X̄_{e+u}`, hence `X_e = X_{e+u}` for every `e`. Then `D` is constant in `y_j`,
   against `D ∈ N*_j`. ∎

*Extension: the two-map form.* The proof of (b) uses `ζ` only as an automorphism of the abstract
pair graph `Γ(A_D)` (notes and blocks `Z_{p_j} × V_j`, edges given by the slices of `D`) of the
stated affine form. So it also gives the two-map form of `2qrp` Lemma 4.4′: let `ζ_1`, `ζ_2` be
uniform, each carrying a pair with row `D ∈ N*_j` onto a pair with one row `D″`, acting on `y_j`
by `s ↦ μs + a_i` (notes) and `s ↦ μs + a'_i` (blocks) with one `μ`, and with all multipliers 1
at the levels of `L_D` on the fibres of these pairs. Then `a'_1 − a_1 = a'_2 − a_2`. Apply (b) to
`ι'ζ_2^{-1}ιζ_1`, with `ι` (from the image pair of `ζ_1` to that of `ζ_2`) and `ι'` (from the
source pair of `ζ_2` to that of `ζ_1`) the identifications of pairs with equal rows by their
coordinates: an automorphism of `Γ(A_D)` acting on `y_j` by the translations `μ^{-1}(a_1 − a_2)`
and `μ^{-1}(a'_1 − a'_2)`, with multipliers 1 at `L_D`.

**Corollary (6.2\*\_j, 4.2\*\_j, 4.4\*\_j at every level).** By downward induction on `j`, for
`j = k, k − 1, …, 2`:
- *6.2\*\_j.* `ζ = c'^{2m_{<j}}` fixes every `j`-fibre and is a translation `ρ_F ≠ 0` of `y_j` on
  each (main text section 6). `ρ` is constant across every `N*_j`-pair `(f, f + D)`, hence on
  every `j`-component. Suppose not. By (a) all slices of `D` see `L_D`. For `l ∈ L_D`, every
  slice `e` has a position `(D, e, w_e) ∈ N*_l`, and two of them differ by an element whose
  `Z_{p_j}`-coordinate is not 0. `H_l` is a product of coordinate subgroups, so
  `Z_{p_j} ⊆ H_l`, and the number `c_l` of `l`-components divides
  `2m_{<j} p_{j+1} ⋯ p_{l−1}`. Put `N = p_{j+1} ⋯ p_{k−1}` and `ζ' = ζ^N`. `⟨c'⟩` is regular on
  the `l`-components (it maps components to components by Lemma T, transitively), so `ζ'` fixes
  every `l`-component. `ζ'` commutes with `c'^{2m_{<l}}`, the translation `ρ^{(l)}`, which is
  constant on `l`-components by the induction hypothesis 6.2\*\_l. So `ζ'` has multiplier
  `ρ^{(l)}(ζ' F)/ρ^{(l)}(F) = 1` on every `l`-fibre `F`, `l ∈ L_D`. It acts on `y_j` of `f` and
  `f + D` by `Na ≠ Na'` (`N` prime to `p_j`). This contradicts (b).
- *4.2\*\_j.* `μ_F = ρ_{c'F}/ρ_F`. `c'` maps `N*_j`-pairs to `N*_j`-pairs (Lemma T), and `ρ` is
  constant across them, so `μ` is too.
- *4.4\*\_j for unitriangular elements*: this is (b), and its two-map form is the extension
  above. (The earlier 8.3 used it through the `2qrp` Lemma 6.3; repair A uses only 6.2\*\_i.)

*What this replaces.* At `k = 4` it gives R1's conclusion (4.2\*\_2, 4.4\*\_2, 6.2\*\_2) with no
case split: no shapes, no subgroup `L`, no locally nested case, no order of the steps of R1
Step 3. For `k ≥ 5` it is the multiplier half of Gap R at every level, with nests of any depth
and spirals `p_j | p_l − 1` for any `l > j`: in (b) only the multipliers at the seen levels
enter, and `ζ^N` makes them 1. *Not proved, and as far as I can see not used:* the strict (C\_j)
of the main text, section 9 (one product map across a row, the shift half). The later steps use
6.2\*, 4.2\*, 4.4\* (unitriangular form), Lemma T and the twin step only: (K) and Gap 1 say so
themselves (`bci-2m-k4-rest.md` 1, `bci-2m-gap1-k4.md` 3); Lemma H, (O2), (O4) and 2a items 1–3
use Lemma Theta (6.2\*), 4.2\* and the twin step. A referee checked this reading (section 9); its
correction, that Cases I–III are not in the chain, is in section 5.

**The steps that used the multiplier lemmas, for every `k`.**
- *(K).* Step 2 with `N = p_2 ⋯ p_{k−1}`: for `l ∈ L`, `H_l ⊇ Z_q`, so `c_l` divides
  `2 p_2 ⋯ p_{l−1}`, which divides `2N`, and `c'^{2N}` has multiplier 1 at level `l`
  (6.2\*\_l). For `Δ c'^{2N} Δ^{-1}` use 4.2\*\_l. Steps 1 and 3 do not use `k`. **Proved.**
- *Gap 1.* `Δ' = Δ_N` with `N = p_2 ⋯ p_{k−1}`, odd; for `l ∈ L1`, `H_l ⊇ Z_2 × Z_q`, so
  `c_l | N`, and `Δ'` has multiplier 1 at `l` (4.2\*\_l, 6.2\*\_l). The `L1`-part `f1` is then
  unitriangular on `V_{L1}`; an element of the unitriangular group of `∏_{l∈L1} Z_{p_l}` has
  order dividing `e = ∏_{l∈L1} p_l` (its `e_{<l}`-th power is the identity below `l` and a
  translation by a function of the lower coordinates at `l`). The construction of
  `bci-2m-gap1-k4.md` section 3 runs with this `e`, `x = (1 − e)/2`. **Proved.**
- *Equal translations (8.3).* Repair A (main text 8.3): for `i ≥ 2`, `c'^{2m_{<i}}` translates
  `y_i` by one constant on all note fibres and one on all block fibres, and 6.2\*\_i (Lemma S)
  makes them equal; for `i = 1`, (K) for `c'^2` and Lemma 5.2. **Proved** for every `k`; refereed
  since, with `bci-2m-class-step-uniform.md`. (The earlier form, through `2qrp` Lemma 6.3 at every level `l > i`, is unproved at
  `l ≥ i + 2`: main text 8.3, superseded remark.)

## 3. The class step at a level `i ≤ k − 3`: what is proved

The case tree of the main text (last section) read at level `i`: branches 1–3 (one component;
`B` empty; no `N*_i`-row with a non-trivial slice) are written for every level and need only
6.2\*\_i (Lemma S). Lemma Theta, the rule for representatives (`u' ≡ 0` mod `p_i ⋯ p_k` and mod
each prime of `2m_{<i}` whose factor lies in `H_i`) and item 3 of `bci-2m-k4-rest.md` 2a hold at
level `i` as written, with 6.2\*\_l from Lemma S. Branch 4 is the subject here.

**Step 0 (descent to the seen levels).** Let `Q_K = ∏ Z_{p_l}` over the levels `l > i` not in
`L_K`. Every row of `Nt` joins each note fibre of `K` to a block fibre of `K`; the twin classes of
a note fibre for all of them together are the cosets of `⋂_{D ∈ Nt} Per(A_D)`, whose part in `V_i`
is `Q_K`, and whose `y_i`-part is 0 (an `N*_i`-row with a non-trivial slice lies in `Nt`). So
every automorphism fixing the `i`-fibres of `K` maps `Q_K`-cosets of each fibre of `K` to
`Q_K`-cosets, and acts on `Z_{p_i} × V_i/Q_K`. A map built on `V_i/Q_K` lifts to `V_i` by acting
as the identity on the coordinates of `Q_K`; it stays uniform, and keeps the edges of `K`, whose
slices are all `Q_K`-periodic. **So the class step on `K` depends only on the levels of `L_K`.**

**Lemma R (at most two seen levels).** If `|L_K| ≤ 2`, the class step on `K` closes.
*Proof.* After Step 0 the cluster is a level-2 cluster of the `k = 4` proof with positions
`Z_{2m_{<i}}` and levels `p_j < p_l` (the elements of `L_K`) in place of `p3 < p4`. The `k = 4`
arguments use of the two upper levels only: that they are distinct primes larger than `p_i`
(for the orders in (F4) of `bci-2m-o4.md` and in Lemma H); Lemma Theta at each of them; and that
`H_l` is a product of coordinate subgroups (for the nest of (O4)). All hold. So the case tree
closes it: Lemma H, (O2), (O4), as at `k = 4`. With `|L_K| = 1` Lemma H applies (no (H4) to
check). **Proved, by reading the `k = 4` notes in this setting; not rechecked line by line.**

**Condition (H\*).** For all `m < j` in `L_K`, `Z_{p_m} ⊆ H_j`.

**Lemma H\*.** Let `G` be the restrictions to the fibres of `K` of the elements of `⟨c', t⟩` that
fix every `i`-fibre, acting on `Z_{p_i} × V_i/Q_K` (Step 0); `π = {p_{i+1}, …, p_k}`; `P_l` the
Hall `π`-subgroup of `Z_{p_l}^×` (its order is the product of the `p_m`-parts of `p_l − 1`,
`i < m < l`). Let `N` be the elements of `G` with trivial `y_i`-part and with level-`l`
multipliers in `P_l` for every `l ∈ L_K`. Under (H\*):
- `N` is a normal Hall `π`-subgroup of `G`.
- Suppose moreover that `L_B ⊆ L_in`. Let `C` be a complement of `N`, `ξ_u` the element of `C` in
  `θ_{a,u} N` (lifted to the fibres), and `Ψ = Φ_a ∘ ξ_u` on the fibres of `Γ_u` in `K`. Then
  `Ψ` keeps every edge of `K`, has the `y_i`-part of `Φ_0`, and is uniform.

*Proof.* The level-`l` multiplier of a word in `c'`, `t` on an `l`-fibre `F` is a product of
ratios of `ρ^{(l)}`-values along the word, so it is constant on `l`-components (6.2\*\_l and Lemma
T). Two `l`-fibres of one fibre of `K` with the same `y_i` differ in coordinates `m` with
`i < m < l`. For `m ∉ L_K` the descended multiplier does not depend on `y_m` (Step 0). For
`m ∈ L_K`, (H\*) puts the two `l`-fibres in one `l`-component. So on each fibre of `K` the
multipliers of every element of `G` at every level `l ∈ L_K` depend only on `y_i`. Hence
`g ↦ (y_i-part, multipliers modulo P_l as functions of y_i)` is a homomorphism of `G` into a
product, over the fibres of `K`, of wreath products of `AGL(1, p_i)` with the groups
`Z_{p_l}^×/P_l`. That group is a `π'`-group: `|AGL(1, p_i)| = p_i(p_i − 1)` has only primes
`≤ p_i < p_{i+1}`, and `Z_{p_l}^×/P_l` has order the `π'`-part of `p_l − 1`. The kernel is `N`. It
lies in the group of uniform maps of `V_i/Q_K` with multipliers in the `P_l`, an iterated wreath
product of the groups `Z_{p_l} ⋊ P_l`, which is a `π`-group. So `N` is a normal Hall `π`-subgroup,
and Schur–Zassenhaus gives a complement `C` (Mathlib, `Subgroup.exists_right_complement'_of_coprime`;
`N` is solvable).
For the second part, follow `bci-2m-o123.md` section 2. Edges inside `Γ_u` are kept, since `ξ_u` and
`Φ_a` are restrictions of web automorphisms. A `B`-edge between `f ∈ Γ_u` and `g ∈ Γ_b`, with slice
`X`, is kept iff `c = ξ_u^{-1} ξ_b` acts trivially on `g` modulo `Per(X)` (`Per(X) ⊇ Q_K`). By the
twin step `c` induces a map `e_X(c)` of `V_i/Per(X)` that does not depend on `y_i`, and `e_X` is a
homomorphism on `G`. `c ∈ C` is a `π'`-element, and `c ∈ θ_{u,b} N` (`N` normal). Each level
`l` seen by `X` lies in `L_B ⊆ L_in`. So `b − u ∈ H_i + π(H_l)` (2a item 3), and `θ_{u,b}` has
multiplier 1 at `l` (Lemma Theta). So `e_X(c)` lies in the group of uniform maps of `V_i/Per(X)`
with multipliers in the `P_l`, a `π`-group, and `e_X(c) = 1`. `ξ_u` has the `y_i`-part of
`θ_{a,u}` (`N` has trivial `y_i`-part), so `Ψ` has that of `Φ_a θ_{a,u} = Φ_0`. `Ψ` is uniform as
in `bci-2m-o4.md` section 3. ∎

*The caution about `G/N`.* The quotient carries the `y_i`-part (order dividing
`p_i(p_i − 1)`) and the `π'`-parts of the multipliers. A multiplier at level `l` of order `p_m`
with `i < m < l` is a `π`-element and lies in `P_l`, so in `N`, not in the quotient. `p_i` itself
may divide `p_l − 1` (at 30030, `3 | 13 − 1` and, for `i = 2`, `5 | 11 − 1`); that part is `π'`
and goes to the quotient. `N` is a group for any choice of the `P_l`, and normal exactly because
of (H\*). **No condition on the primes.** At `k = 4`, `i = 2` this is Lemma H: `P_3 = 1`,
`P_4` the Sylow `p3`-subgroup, (H\*) is (H4).

**The case tree per cluster at level `i`** (`2 ≤ i ≤ k − 2`; the referee's form). For a cluster
`K` at level `i`:
1. one level-`i` component: the class is 0 on `K`;
2. `B = ∅`: `Ψ = Φ_0`;
3. no `N*_i`-row with a non-trivial slice: `Ψ` is `Φ_0` on `(D, y_i)` and the identity above;
4. otherwise (branch 4):
   - (4a) `|L_K| ≤ 2`: Lemma R (at level `k − 1`, by `2qrp` section 7);
   - (4b) `|L_K| ≥ 3`, (H\*) holds and `L_B ⊆ L_in`: Lemma H\*;
   - (4c) `|L_K| ≥ 3`, (H\*) holds and `L_B ⊄ L_in`: (O2\*), **open**;
   - (4d) `|L_K| ≥ 3` and (H\*) fails: (O4\*), **open**.
   (4c and 4d are closed by Lemma C of `bci-2m-ostar.md` when `L_c` has no bad level, and by its
   Lemma F in one more case; then by Lemma G\* of `bci-2m-ostar2.md` under a chain condition on
   the classes; what remains is (O\*\*\*) there, on paper, not refereed.)

`|L_K| ≥ 3` needs three levels above `i`, so `i ≤ k − 3`. For `k = 5` the open branches occur
exactly at `i = 2` with `L_K = {3, 4, 5}`. For `k ≥ 6` they occur at every `2 ≤ i ≤ k − 3`, for
clusters with `|L_K| ≥ 3` in 4c or 4d.

## 4. What is open: (O\*), and its two parts

**(O\*)** Let `2 ≤ i ≤ k − 3`, and `K` a cluster at level `i` in branch 4 (`B ≠ ∅`, an
`N*_i`-row with a non-trivial slice) with `|L_K| ≥ 3`, such that (H\*) fails or `L_B ⊄ L_in`.
Then there is, for each component `Γ_u` meeting `K`, a uniform map `M_u` of its fibres in `K`,
fixing `y_i`, such that `Ψ = Φ_0 ∘ M_u^{-1}` keeps every edge of `K`.

Equivalently (`bci-2m-o123.md` section 0): `M_u` keeps the edges inside `Γ_u`, and for each
`B`-edge `(f, g)`, `f ∈ Γ_u`, `g ∈ Γ_b`, slice `X`, the pair `(M_u|f, M_u|g)` keeps `X` and
`M_u(g) θ_{u,b} M_b(g)^{-1}` acts trivially on `g` modulo `Per(X)`. `(O*)` with `M_u` found gives
the class step at level `i`; then 8.3 and the level `i + 1` follow as at `k = 4`.

**(O2\*):** (H\*) holds, `L_B ⊄ L_in`. Lemma H\* gives `e_X(c) = 1` only at the levels of `L_in`.
At a level `l ∈ L_B \ L_in`, `θ_{u,b}` may have a multiplier `≠ 1` on a `B`-pair, so `e_X(c)` need
not lie in a `π`-group. The `k = 4` repair (`bci-2m-o123.md` section 3) takes the `y_l`-part from
the note side. It uses two facts that fail for three seen levels: with two levels above `i`,
`L_B ⊄ L_in` forces `|L_in| = 1`; and the maps on `K` are then products of their two parts.
With three, a `B`-row can see an inside level and an outside level that are sheared together,
with an inside level between them.

**(O4\*):** (H\*) fails: for some `m < j` in `L_K`, `Z_{p_m} ⊄ H_j`. Then every position of
`N*_j` has one `y_m`-difference (a product of coordinate subgroups), so `y_j` is seen only
between layers at that `y_m`-difference: a *nest of `j` over `m`*. The multipliers of `c'` at `j`
may vary with `y_m`, `N` is not normal, and Lemma H\* fails. With three seen levels the nests
can combine:
- one nest `j` over `m`, with the third level `l` between them or around them, sheared with `j`
  (e.g. `k = 5`, `i = 2`: `y_5` seen only at `y_3`-difference 0, and a `y_4`–`y_5` shear there);
- two nests at one level (`y_5` over `y_3` and over `y_4`);
- nests at two levels (`y_4` over `y_3`, and `y_5` over `y_3` and `y_4`: a doubly nested
  generalised wreath shape);
- each of these with `L_B ⊄ L_in` as well.
At `k = 4` only one nest exists (4 over 3), and in it the 3-class is the whole cluster ((F1) of
`bci-2m-o4.md`). That is what lets one base serve `y_3` while `y_4` takes the base of its class.

*A candidate construction (not proved).* `bci-2m-o4.md` with one base per level: `M_u` fixes
`y_i` and takes its `y_l`-part, for each `l > i` (the whole affine part, coefficients functions of
`y_i, …, y_{l−1}`), from `θ_{a_l(u), u}`, where `a_l(u)` is a base of the `l`-class of `u`
(components joined by chains of `B`-rows that see `y_l`). Where it can break: when a slice is
sheared between two levels whose classes differ, the two parts come from different automorphisms,
and nothing makes the shear match. This is the obstruction of `bci-2m-rss.md` (O1), which at
`k = 4` Lemma H avoids, but Lemma H\* is not available here. At `k = 4` the nest saves it: the
level with the finer class is seen only between paired layers, which `M_u` moves by one shift. For
`k ≥ 5` one needs, for a shear between `l < j` with different classes, that `j` be nested over
`l` or over every level between them. I do not see how to get that from the chord.

*A candidate counterexample shape* would be a cluster at level 2 on 30030 where a `B`-row is
sheared between `y_4` and `y_5`, `y_5` is nested over `y_3`, and the 4- and 5-classes differ, with
`c'` whose level-5 multipliers vary with `y_3`. The tests built shapes of this kind (family `N53`,
section 6) and found BCI holding and the construction working. I have no candidate counterexample.

**Partial results on (O\*)** (the referee's; on paper, not refereed). Write
`L_out = L_K \ L_in`.
- (i) *An inside level is never sheared over an outside one.* Every row inside a component lies
  in `Nt`, so it joins every note fibre of `K` to a block fibre of `K`, and every fibre of `K`
  lies on a pair of each such row. An automorphism fixing the `i`-fibres maps the twin classes
  of a fibre for these rows (Lemma T: the cosets of `Per(A_D)`) to twin classes, hence the
  cosets of their intersection `P_in` to cosets of `P_in`. Each `Per(A_D)` is a product of
  coordinate subgroups, an `N*_i`-row inside has `Z_{p_i} ⊄ Per(A_D)`, and a level `l > i` lies
  outside every `Per(A_D)` of an inside row exactly when `l ∈ L_in`; so the quotient by `P_in`
  has the coordinates `y_i` and `L_in`. So the `(y_i, L_in)`-part of every element of `G` on
  `K` does not depend on the `L_out`-coordinates (nor on those outside `L_K`). (Checked again
  here: it is the argument of Step 0, section 3, for the inside rows alone.)
- (ii) *Sketch, for (O2\*).* Under (H\*), let `ξ_u` be as in Lemma H\*. On a block fibre `g`
  of `Γ_b` take the `(y_i, L_in)`-part of `ξ_b` (well defined by (i)) and the `L_out`-part of
  `ξ_u`, for a note component `Γ_u` joined to `g` by a `B`-row that sees a level of
  `L_B \ L_in`. This keeps every `B`-edge provided
  (U) every `B`-row of `K` that sees a level of `L_B \ L_in` comes into a given block fibre from
  a single note component.
  So (O2\*) reduces to the case of several such sources at one block fibre.
- (iii) *Sketch, for (O4\*).* `G` is solvable (it lies in an iterated wreath product of affine
  groups). Let `G_0` be its elements with trivial `y_i`-part; `G/G_0` is a `π'`-group (it embeds in a
  product of copies of `AGL(1, p_i)`, whose primes are at most `p_i`). So a Hall `π'`-subgroup `C` of `G` satisfies `C·G_0 = G`,
  with no use of (H\*). Take `ξ_u ∈ C ∩ θ_{a,u} G_0` as in Lemma H\*. What remains is that
  `e_X(c)`, `c = ξ_u^{-1} ξ_b`, lies in a `π`-group, i.e. that the `π'`-parts of the multipliers of
  `c` at the levels seen by `X` vanish. A nest can break this: the multipliers of `c` at a nested
  level may vary with the coarser level and carry `π'`-parts.

## 5. The class step at level `k − 2`

At level `i = k − 2` the cluster sees at most the two levels `k − 1`, `k`, so Lemma R applies.
It reads the `k = 4` level-2 package with positions `Z_{2m_{<k−2}}`: Lemma H, (O2), (O4) and
items 1–3 of `bci-2m-k4-rest.md` section 2a (representatives, Lemma Theta, components of a
cluster). Cases I–III of section 2 there are not in the chain: Case II cites Lemma 4.4\*\_3 in a
form that tolerates spirals, which Lemma S does not give below level `k − 1`, and Lemma H
re-proves those cases.

So for `k = 5` the class steps at levels 3 and 4 are proved, and only level 2 has the open part
(O\*). For `k ≥ 6` the open part sits at every level `2 ≤ i ≤ k − 3`. In each case it is open only
for clusters that see three or more levels above `i`.

## 6. Tests (`scripts/bci_2m_k5.js`)

*Shape* (as `scripts/bci_2m_o4.js`, made generic in `k`): 30030, positions `Z_6` at level 2,
`H_2 = 0`, one cluster, row 0 inside, rows 1–5 `B`-rows (shapes chosen per family) or empty. The
chord is a union of `⟨t, c'⟩`-orbits of differences with closures that force the nests. `c' = π t κ
π^{-1}`, `π` uniform with `y_2`-multipliers 1, 2 by parity (a non-trivial class at level 2) and
level-4/5 multipliers depending on the coarser coordinates as the family asks. `κ` is a shear, and
sometimes a `y_4`- or `y_5`-shift by position. Also used: `c' λ`, with `λ` a `y_4`- or `y_5`-translation
constant on components, and unit powers of `c'`. Each run lasted under 5 minutes.

Families:
- `G`: no nest; level-4 multipliers of order 5 (a spiral at level 2 driven by level 4, as
  `5 | 11 − 1`).
- `N53`: `y_5` nested over `y_3`, with a `y_4`–`y_5` shear allowed.
- `N54`: `y_5` nested over `y_4`.
- `N2`: `y_4` nested over `y_3`, and `y_5` over both.
- `N53B`: as `N53`, with `y_5` seen only by `B`-rows.
- `O2a`: as `N53`, with `y_4`, `y_5` seen only by `B`-rows, `L_in = {3}`.
- `N53P`: as `N53`, with a level-5 sign `−1` at odd positions, coupled to the `y_2`-multiplier 2 there.

All chords of families other than `G` are in (O\*): three seen levels, and (H\*) failing, or `L_B`
not in `L_in` as well.

Checks:
- *S*: Lemma S's consequence 6.2\*\_j at `j = 2..5`, on sampled positions of every `N*_j`-pair,
  tagged where `ζ` had a multiplier `≠ 1` at a seen level, of order divisible by `p_j` (spiral),
  or where the slices see a nested level.
- *psi*: the per-level recipe of section 4. Its controls are one base for all levels (`oneBase`)
  and `M_u = id` (`id`, i.e. `Φ_0` alone).
- *Babai*: `conjType` on every element.

| family | runs | chords | elements | S pairs ok | multiplier ≠ 1 | spiral | nested | psi perLevel ok | oneBase ok | id ok | Babai fail |
|---|---|---|---|---|---|---|---|---|---|---|---|
| G | 2 | 7 | 34 | 669180/669180 | 201 | 201 | 360 | 34/34 | 34/34 | 34/34 | 0 |
| N2 | 2 | 11 | 52 | 95998/95998 | 41199 | 0 | 10092 | 52/52 | 52/52 | 52/52 | 0 |
| N53B | 2 | 4 | 18 | 156733/156733 | 4637 | 0 | 2100 | 18/18 | 18/18 | 15/18 | 0 |
| N53P | 3 | 22 | 101 | 726151/726151 | 10570 | 0 | 7686 | 101/101 | 101/101 | 101/101 | 0 |
| N53 | 2 | 11 | 51 | 315790/315790 | 4853 | 0 | 3156 | 51/51 | 51/51 | 51/51 | 0 |
| N54 | 2 | 11 | 55 | 345125/345125 | 87639 | 0 | 6780 | 55/55 | 55/55 | 55/55 | 0 |
| O2a | 2 | 2 | 10 | 42360/42360 | 1483 | 0 | 1500 | 10/10 | 10/10 | 5/10 | 0 |

Runs: seeds 41, 42 for `G`, `N53`, `N54`, `N2`, `N53B`, `O2a`, and 51, 52, 53 for `N53P` (`N53` with a
level-5 sign coupled to the `y_2`-multipliers), each `node scripts/bci_2m_k5.js 3,5,7,11,13 FAM 6 2
SEED 230` (15 runs, 68 chords, 321 elements, about 2.35 million `N*_j`-pairs). Columns: "multiplier
≠ 1", "spiral" and "nested" count `S`-pairs with the tags above (`spiral` occurs at `j = 2` only,
in `G`: multipliers of order 5 at level 4). Configurations: every chord of the nest families
fails (H\*) (5/3, 5/4, 4/3, in the combinations the family asks for, or more). In `G`, 5 chords
satisfy (H\*) and 2 fail it at 5/4. `N53B` and `O2a` have `L_B ⊄ L_in`. No `S` failure, no failure of
the per-level recipe, no Babai failure. `Φ_0` alone (`id`) failed in 8 elements of `N53B` and
`O2a`.

What the tests do not cover (the tests of `bci-2m-ostar.md` section 7 repair the first item, and its
section 8 says why `N53` probably had no joint `y_4`–`y_5` structure):
- In every chord the control `oneBase` worked as well. With `H_2 = 0` and the base `a = 0`, that
  control is the map `Φ_0` on `y_2` with the identity above, branch 3 of the case tree. So these
  chords are symmetric enough that a pure `y_2`-map already kills the class, and the psi checks only
  show that the per-level recipe is consistent, not that it is needed. The `id` failures show that
  `θ` is not trivial on the `B`-pairs. The family `N53P`, meant to break that symmetry (as the
  parity-coupled multipliers of `bci_2m_o4.js`), did not break it: `oneBase` worked there too. A
  family where a pure `y_2`-map fails and the recipe is still needed was not found.
- `H_2 = 0` only; one cluster; level-3 multipliers 1; elements are conjugates of `t` (times `λ`, and
  powers), not general regular elements; no full automorphism group at 30030.
- Lemma H\* itself (the complement) was not computed at `k = 5`.
- The strict (C\_j) was not tested.

## 7. Verdict

The analytic gap that looked hardest for `k ≥ 5`, the row calculus at the middle levels, closes
in the form the proof uses (Lemma S), which a referee found to hold (section 9). What remains is
combinatorial: the class step for clusters that see three or more levels above `i` with nests or
with levels seen only by joining rows. Lemma H\* and Lemma R cover the rest of the case tree.
`k = 5` is reduced to (O\*) at level 2. I would not call the general theorem within reach yet.
(O4\*) needs either a normal subgroup that tolerates nests, or a proof that the per-level recipe
keeps sheared slices, and I have neither.

## 8. Remarks on the existing notes

- *Withdrawn.* An earlier version of this note said that the reason "as `n` fixes 3-fibres" in
  `bci-2m-o123.md` section 1 was false. It is right: a 3-fibre is the set with `(ε, y_1, y_2)`
  fixed, an element of `N` fixes `y_2`, so it fixes every 3-fibre (as a set) while translating
  `y_3` inside it.
- Main text, section 9, and `bci-2m-gap1-k4.md` section 7 list "Gap R in shift form" as needed
  for `k ≥ 5`. By the reading of section 2 above, the shift form is not used downstream. Lemma S
  gives the multiplier form.

## 9. Referee

A referee read this note on paper. What it found:
- **Lemma S, Lemma H\*, (K) and Gap 1, for every `k`: they hold.** Its wording repairs are
  written in: `L_D` defined for every `D` (Lemma S), the two-map form (extension after Lemma S),
  the package of section 5, the withdrawn remark of section 8.
- **Lemma R** was checked only at the points where it could break, not line by line.
- **Equal translations (main text 8.3): a gap**, also at `k = 4`. The earlier step 3 used `2qrp`
  Lemma 6.3 at every level above `i`, which is unproved at `l ≥ i + 2`. Its repair A is written
  into the main text, 8.3, and was refereed later, with `bci-2m-class-step-uniform.md`. At
  `k = 3` the `2qrp` text has no such gap
  (main text 8.3, superseded remark).
- The case tree of section 3 and the partial results on (O\*) of section 4 are its; (i) is
  checked, (ii) and (iii) are sketches.
