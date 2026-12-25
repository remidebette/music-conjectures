# (O\*\*\*) narrowed: crossing classes in one shape, and outside levels by the base of their slices (on paper, not refereed)

**Superseded as a part of the proof; kept as a record.** The class step at every middle level is
proved by `bci-2m-class-step-uniform.md` (on paper; read by a referee, no gap), which does not use
this note. Status of the theorem: every chord on `n = 2m` notes, `m` odd squarefree, is BCI,
proved on paper given the cited results; each part read by a referee, no single referee having
read the general-`k` chain end to end; not formalised in Lean; tested by computer on samples only
(`k = 4`: 2310, 2730, 6006, 6090, 10374; `k = 5`: 30030), which check the proof's constructions
and not the theorem itself for `k ≥ 5` (top of `bci-2m-squarefree-proof.md`).

**Status of this note: on paper, not refereed. (O⁴) below is closed by
`bci-2m-class-step-uniform.md`.** Proved here, for every `k` and every level `2 ≤ i ≤ k − 3`:
- Lemma I: crossing classes force a level not to depend on the other crossing level. This follows
  from the twin step alone.
- Lemma P: a power keeps a part.
- Lemma X: crossing classes of two levels close under hypotheses (X1)–(X5) and a coprimality
  condition (Cop). At 30030, level 2, with crossing levels 4 and 5, these are the shape of the test
  family X45.
- Lemma G\*′: Lemma G\* with (Out) weakened to (Out′). The outside levels take their parts from an
  element chosen by the slices that see them. This closes the part of (O′) where (Out′) holds.

The second reading of Lemmas G and G\* is in `bci-2m-ostar2.md` section 6: both hold, with
repairs. A bug in the test of Lemma G\* is corrected here (section 1).

**`k = 5` was not closed here** (closed since, top of this note). Section 6 lists what is open, as
(O⁴): the crossing configurations
outside Lemma X, and (O″), outside levels seen by slices that meet the chain at different places.
Tests on 30030 (section 5) found no Babai failure in 114 regular elements, 20 of them words in
`c'`, `t` and automorphisms `λ` that are not of the form `π t π^{-1}`. Lemma G\*′ worked on all
31 instances of (O′) that were realised, and Lemma G\* failed on 30 of them. The probes of Lemmas I and P held on all
16 crossing instances.

Notation of `bci-2m-ostar2.md` (and through it `bci-2m-ostar.md` section 0 and `bci-2m-k5.md`
sections 3–4). `K` is a cluster at level `i` in branch 4 after Step 0, `G` the restrictions to
the fibres of `K` of the elements of `⟨c', t⟩` fixing every `i`-fibre, `G_0` those with trivial
`y_i`-part, `ϖ` the primes of `p_i(p_i − 1)`. `Λ` is the set of non-global levels of `L_c`.
Joining rows are constant in `y_i`. For `l ∈ L_B` the *`l`-classes* are the components joined by
chains of joining rows that see `l`. `R_l` is the Hall `ϖ'`-subgroup of `Z_{p_l}^×`, and
`W_l = Z_{p_l} ⋊ R_l`.

## 1. A correction to the tests of `bci-2m-ostar2.md`

`scripts/bci_2m_ostar.js` built `Y(u)` as `y_1^{-1} ∘ y_2^{-1} ∘ ⋯ ∘ y_r^{-1}`, the reverse of
Lemma G\*, which has `Y(u) = y_r^{-1} ∘ ⋯ ∘ y_1^{-1}`. The two agree when `|Λ| ≤ 1`.
- The columns `lemmaG` of `bci-2m-ostar2.md` section 5 for `Λ = {4, 5}` (O43, O45, O45q) and
  `Λ = {3, 4}` (R2) tested the reversed map, not Lemma G\*.
- That map worked there. As that note says, the factor `Y` is not exercised in those families.
- The order is now that of Lemma G\*. Rerun on O45 with seed 75: `lemmaG` worked on all 7
  instances with `Λ = {4, 5}` and a chain (section 5).

No statement of that note depended on the columns concerned.

## 2. Lemma I: what crossing classes force

For `l ∈ L_c` let `S_l = L_in ∩ ⋂ L_X`, the intersection over the joining slices `X` that see
`l`. Let `T_l` be the least set of levels that contains `l` and contains `S_m ∩ {< m}` for each
of its levels `m`.

**Lemma I.**
- (a) For `g ∈ G` and `l ∈ L_c`, the `l`-part of `g` depends only on the coordinates of
  `S_l ∩ {< l}`. So the `T_l`-part of `g` (its parts at the levels of `T_l`) is a uniform map of
  the `T_l`-coordinates. The map `g ↦ (T_l`-part of `g)` is a homomorphism on each fibre of `K`.
- (b) Let `l, l' ∈ Λ` have *crossing classes*: neither partition refines the other. Then some
  joining row sees `l` and not `l'`, and some joining row sees `l'` and not `l`. So
  `l' ∉ S_l` and `l ∉ S_{l'}`.

*Proof.*
- (a) By (T), the `l`-part of `g` does not depend on the coordinates outside `L_X`, for each
  joining slice `X` that sees `l`. By (I) it does not depend on those outside `L_in`. A part at a
  level of `T_l` depends only on coordinates of `T_l`, by the closure. So the `T_l`-parts form a
  uniform map of those coordinates. Composition is computed coordinate by coordinate, since `G`
  fixes every fibre.
- (b) The `l'`-partition does not refine the `l`-partition. So some `l'`-class meets two
  `l`-classes, and a chain of joining rows that see `l'` joins them. One row of the chain joins two
  components in different `l`-classes. That row does not see `l`, since a row that sees `l` joins
  components of one `l`-class. Exchange `l` and `l'` for the other row. ∎

So for crossing levels `l_1 < l_2`, the `l_2`-part of every element of `G` does not depend on
`y_{l_1}` (the script's probe `ind`, section 5). This is the identity behind the vanishing of the
quantity that (P1) needs (section 3).

**Lemma P (a power keeps a part).** Let `x ∈ G`, `l ∈ L_c`, and `h` a fibre of `K`. Suppose
that on `h` the multipliers of `x` at every level of `T_l` have `ϖ'`-order (for instance, are
1). Then `x_{ϖ'}` and `x` have the same `l`-part on `h`.

*Proof.*
- By Lemma I (a), the `T_l`-part `x̂` of `x` on `h` is a uniform map of the `T_l`-coordinates.
  Its multipliers lie in the groups `R_m`, so it lies in the iterated wreath product of the
  `W_m`, `m ∈ T_l`, a `ϖ'`-group. (`p_m ∉ ϖ`, since `m > i`.)
- `x_{ϖ'} = x^N` with `N ≡ 1` modulo the `ϖ'`-part of `ord x`. The order of `x̂` divides that
  part. So `(x_{ϖ'})^ = x̂^N = x̂`. ∎

## 3. (X): Lemma X

**Lemma X.** Let `Λ = {l_1 < l_2}` with crossing classes. Suppose:
- (X1) every level `m ∈ L_c \ Λ` has `T_m ∩ Λ = ∅`. This holds if `m < l_1`.
- (X2) `l_1 ∉ T_{l_2}`. By Lemma I (b) this holds unless a level of `T_{l_2}` between `l_1` and
  `l_2` brings `l_1` in.
- (X3) no joining slice sees both `l_1` and `l_2`. Every joining slice that sees `l_j` satisfies
  (N<) and (N>) of Lemma N (`bci-2m-ostar.md` section 3) at `l_j`.
- (X4) every inside slice `A` that sees `l_1` or `l_2` sees, besides them, only levels below `l_1`,
  and `l_1` and `l_2` are each nested over every such level that `A` sees.
- (X5) on the fibres of `Γ_u` in `K`, the elements of `G` have their multipliers at `l_1` and
  `l_2` constant on each `i`-fibre. (This holds in all the test families, where the multipliers
  follow the position.)
- (Cop) `|W_{l_1}|` and `|W_{l_2}|` are coprime.

Then the class step closes on `K`.

*Construction.* Let `b_l(u)` be the base of the `l`-class of `u`. `M_u` fixes `s` and takes its
`l`-part
- from `θ_{b_l(u),u}` at `l ∈ Λ`;
- from `θ_{a,u}` at the other levels of `L_B`;
- from `γ_0 = θ_{a,u}^M = (θ_{a,u})_{ϖ'}` at `L_in \ L_B`.

This is the per-level map of `bci-2m-ostar2.md` section 4 (`perLevel` in the script, up to its
choice at `L_in \ L_B`). Put `Ψ = Φ_0 ∘ M_u^{-1}`.

*Proof.*
1. *Joining edges.* The bases are constant on the classes, so Lemma E gives `R = 1`. A joining
   slice `X` sees at most one level `l` of `Λ` (X3). On `L_X`, (Mix1) gives
   `M_u = π_l(ε(θ_{b_l(u),a})) ∘ ε(θ_{a,u})`. Here `θ_{a,u}` keeps `X`, and so does
   `π_l(θ_{b_l(u),a})`, by Lemma N and (X3). This is the partial step of `bci-2m-ostar2.md`
   section 4.
2. *(P1): agreement with `ι`.* Let `γ_j = (θ_{b_{l_j}(u),u})_{ϖ'}`, and let `ι` take its
   `l_j`-part from `γ_j` and its other `L_in`-parts from `γ_0`. Then `M_u` and `ι` have the same
   `(y_i, L_in)`-part on the fibres of `Γ_u`.
   - At `y_i`: both are the identity.
   - At `L_in \ L_B`: the same element `γ_0`.
   - At `l_j`: apply Lemma P to `x = θ_{b_{l_j}(u),u}`.
     - It has multiplier 1 at `l_j`, since `u` and `b_{l_j}(u)` are in one `l_j`-class (Θ). It
       has multiplier 1 at the global levels.
     - The only level where it may carry a `ϖ`-multiplier is the other level of `Λ`. That level
       is not in `T_{l_j}`: for `j = 2` by (X2); for `j = 1` because `T_{l_1} ⊆ {≤ l_1}`.
   - At `m ∈ L_c \ Λ`: apply Lemma P to `θ_{a,u}`, using (X1).
3. *`ι` keeps the inside edges.*
   - *Factoring `ι`.* Put `δ_j = γ_j γ_0^{-1} ∈ G_0`. Two uses of (Mix1) give
     `ι = π_{l_1}(δ_1) ∘ π_{l_2}(δ_2) ∘ γ_0`. In the `l_1`-part of `δ_1 π_{l_2}(δ_2)^{-1}`, the
     factor `π_{l_2}(·)` moves no coordinate at or below `l_1`. `γ_0` keeps every inside edge. It
     remains that `ρ = π_{l_1}(δ_1) π_{l_2}(δ_2)` keeps every inside slice `A`.
   - *The layer that carries the structure.* By (X4), `A` has non-trivial structure in
     `(d_{l_1}, d_{l_2})` only at one lower difference `d^0` (Lemma N's argument), in a set
     `S ⊆ Z_{p_{l_1}} × Z_{p_{l_2}}`. Elsewhere it is full or empty in these coordinates. `ρ` moves
     no other coordinate, so it keeps `A` off `d^0`, and it maps the `d^0`-layer to itself.
   - *Each `δ ∈ G_0` acts on `S` by product maps.* For `δ ∈ G_0` and a note point `z`, let
     `D_δ(z)` be the map of differences `d ↦ δ(z + d) − δ(z)` on the `d^0`-layer. `δ` keeps `A`.
     If `S` is neither full nor empty, `δ` keeps the layer `d^0`, and `D_δ(z)(S) = S`. On the
     `l_1`-coordinate `D_δ(z)` is affine. By Lemma I, the `l_2`-coordinate does not depend on
     `d_{l_1}`. So `D_δ(z) = (α_1, α_2)` is a product map.
   - *They lie in `W_{l_1} × W_{l_2}`.* `δ_j` is a product of `ϖ'`-elements of `G`. By (X5)
     their multipliers at `l_1` and `l_2` on the fibres concerned have `ϖ'`-order. So
     `D_{δ_j}(z) ∈ Σ := Stab(S) ∩ (W_{l_1} × W_{l_2})`.
   - *Goursat with coprime orders.* By (Cop), every subgroup of `W_{l_1} × W_{l_2}` is the product
     of its two projections. So `Σ = pr_1(Σ) × pr_2(Σ)`.
   - *Conclusion.* `ρ` first applies `π_{l_2}(δ_2)`, which acts on differences at `z` by
     `(1, α_2^{(δ_2)}(z))`. Then it applies `π_{l_1}(δ_1)`, whose `l_1`-part does not see
     `y_{l_2}`. So `D_ρ(z) = (α_1^{(δ_1)}(z), α_2^{(δ_2)}(z)) ∈ pr_1(Σ) × pr_2(Σ) = Σ`, and `ρ`
     keeps `S`.
4. By step 2, `M_u` keeps the inside edges. By step 1 it keeps the joining edges. The edges
   between clusters and uniformity are as in Lemma C. ∎

*At 30030, level 2* (`ϖ = {2, 5}`):
- `|W_3| = 7 · 3`, `|W_4| = 11`, `|W_5| = 13 · 3`. So (Cop) holds for `{4, 5}` and `{3, 4}` and
  fails for `{3, 5}`.
- For `Λ = {4, 5}`: (X1) holds, because the only other level is 3, below 4. (X2) holds by Lemma I.
- Family X45 has the shape (X3)–(X5):
  - the joining row at 3 sees 3, 4 with 4 nested over 3;
  - the rows at 2 and 4 see 3, 5 with 5 nested over 3;
  - the inside row has 4 and 5 nested over 3;
  - its multipliers follow the position.
- So Lemma X explains why the per-level map worked on every crossing instance (`bci-2m-ostar2.md`
  section 5, and section 5 here).

*Where (X5) is used, and why it is not automatic.* A multiplier at `l` of an element of `G` is
constant on `l`-components (6.2\*\_l, Lemma T). In X45, 5 is nested over 3, so a multiplier at 5
may depend on `y_3` within one `i`-fibre. Suppose `x` translates `y_3` by `β ≠ 0` and has
multiplier `μ(y_3)` at 5. Then `x_{ϖ'}` has multiplier `μ(y_3) P^{(N−1)/p_3}` at 5, where `P`
is the product of `μ` over `Z_{p_3}`. That need not lie in `R_5`. Without (X5), `Σ` must be taken
in `AGL(1, p_{l_1}) × AGL(1, p_{l_2})`, where Goursat leaves a common cyclic quotient of the
multiplier groups (of order dividing `gcd(p_{l_1} − 1, p_{l_2} − 1)`, at least 2).

## 4. (O′): Lemma G\*′

The tests of `bci-2m-ostar2.md` never realised (O′). The reason: `c'` there had different
multipliers at the outside level on the two ends of every joining row that missed the bad level.
That makes those rows full in that coordinate. A multiplier at 5 that follows the position mod 3,
and a bad level with classes by parity, realise it: the row at 3 can see 5, and it misses the
parity classes (families O1, O2, section 5).

Arrange `Λ` as in Lemma G\*, with (Ch), and take levels with the same partition as one step, with
equal bases. Then the partitions in the chain are distinct. For a joining slice `X` let `j_0(X)`
be the index of the finest partition among the levels of `Λ` that `X` sees (`r + 1` if none).
Put
- `T_j(u) = y_r(u)^{-1} ⋯ y_j(u)^{-1}` and `ξ^{(j)}_u = T_j(u) θ_{b_j(u),u}`;
- `ξ^{(1)}_u = ζ_u` and `ξ^{(r+1)}_u = θ_{a,u}`.

**Lemma G\*′.** Suppose (Ch), and
- (Out′) for every outside level `l_o ∈ L_out`, all joining slices that see `l_o` have the same
  `j_0`, call it `j(l_o)`.

Let `M_u` be as in Lemma G\* at the levels of `L_in` (from `ζ_u` at `L_c`, from `ι_u` at
`L_in \ L_B`), and take its `l_o`-part from `ξ^{(j(l_o))}_u` at each outside level. Then the class
step closes on `K`.

(Out) implies (Out′) with `j(l_o) = 1`, and then `M_u` is the map of Lemma G\*.

*Proof.*
1. *Inside edges and (G1).* Nothing changes: the inside rows do not see `L_out`. Steps 1–2 of
   Lemma G and step 2 of Lemma G\* apply as they stand.
2. *A joining slice `X` that sees no outside level.* As in Lemma G\*.
3. *A joining slice `X` that sees an outside level.* Let `j_0 = j_0(X)`.
   - Let `e^c_X` be the part of `e_X` on `L_X ∩ L_c`. It is a homomorphism, by Lemma I (a) and (T).
     For `j < j_0`, `e^c_X(θ_{b_j,b_{j+1}})` is unitriangular, as in step 3 of Lemma G\*, on both
     fibres of `X`. Only the levels of `L_c` enter, so (Out) is not needed here.
   - The telescoping gives `e^c_X(ζ_u) = e^c_X(ξ^{(j_0)}_u)` on both fibres.
   - Every outside level of `L_X` takes its part from `ξ^{(j_0)}_u`, by (Out′). Parts are
     evaluated at the input point. So `M_u` acts on the `L_X`-coordinates of `f` and `g` exactly
     as the element `ξ^{(j_0)}_u` does. Hence the pair keeps `X`.
   - The same holds for `w`, with the same `j_0`, the same `T_{j_0}`, and `b_{j_0}(w) = b_{j_0}(u)`.
     So `R` acts on `L_X` as `T_{j_0} θ_{b_{j_0},u} θ_{u,w} θ_{w,b_{j_0}} T_{j_0}^{-1} = 1`.
4. The rest is as in Lemma G. ∎

*What it closes.* At `k = 5` it closes every (O′) cluster in which each outside level is seen only
by joining slices that meet the chain at one place. Family O2 is such a cluster: 3 is bad and lies
below the global level 4, so Lemma F does not apply; 5 is outside and is seen only by the row at 3,
which misses 3. Lemma G\*′ worked on its 20 instances, and Lemma G\* on none (section 5). Family O1 realises (O′) with
Lemma F applicable: Lemma F needs no condition on outside levels. So O1 lies outside (O\*\*\*) as
defined.

## 5. Tests (`scripts/bci_2m_ostar.js`, extended)

*New in the script.*
- Families O1, O1q, O2 (section 4).
- Multipliers at level 3, and the pattern `(−1)^[pos mod 3 = 1]`.
- Roles T45, T4.
- Maps: `perLevelPow` (every level from `(θ_{b_l(u),u})_{ϖ'}`), `iotaIn` (the map `ι` of section 3
  step 2, checked on the inside row only), and `lemmaGp` (Lemma G\*′; tag `OUTP` when (Out′)
  fails).
- Probes: `indXY` (Lemma I (b) for crossing `X < Y`: the `Y`-part of three `θ`'s per component,
  at sampled points, as `y_X` runs over all values) and `powL` (Lemma P: the `L`-part of
  `θ_{b_L(u),u}` equals that of its `ϖ'`-part, at sampled points).
- `OS_MIX`: regular words of length 3–6 in `c'`, a unit power of `c'`, a translation `t^e` and
  the automorphisms `λ` found. These are not built as `π t π^{-1}`.
- The order of `Y` corrected (section 1).

*Runs.* Each `node scripts/bci_2m_ostar.js 3,5,7,11,13 FAM COUNT 2 SEED TL`, under 5 minutes,
four at a time. A run that repeats the seed of another run is not counted (earlier runs of X45 with seed 91, O2 with
seed 231, and O1, O1q with seed 211).
- O2 seeds 231, 233;
- X45 seeds 91 (`OS_MIX=2`), 101;
- O45, R2 seed 75;
- O1 seed 211 (`OS_MIX=2`);
- O2, O1 seed 241 (`OS_MIX=3`);
- X45b, X45 seed 221.

An earlier version of the probe read the coordinates one level too low. It reported a failure of
(Ind) that was not there. Those runs are not counted.

| family | tags | instances | `lemmaF` | `perLevel` | `perLevelPow` | `iotaIn` | probes | `lemmaG` | `lemmaGp` |
|---|---|---|---|---|---|---|---|---|---|
| X45 | `bad=45 Λ=45` CROSS | 15 | 15 | 15 | 15 | 15 | ind45, pow3–5: 15/15 | 0 | (no chain) |
| X45 | `bad=4 Λ=45` CROSS | 1 | 1 | 1 | 1 | 1 | 1/1 | 1 | (no chain) |
| X45 | `bad=5 Λ=5` | 6 | 6 | 6 | 6 | 6 | 6/6 | 6 | 6 |
| O2 | `bad=3 Λ=3` OUT, open | 20 | 20 | 20 | 20 | 20 | pow3, pow4: 20/20 | 0 | 20 |
| O1 | `bad=4 Λ=4` OUT, hyp F | 11 | 11 | 11 | 11 | 11 | 11/11 | 1 | 11 |
| O45 | `bad=45 Λ=45` chain (`r = 2`) | 7 | 7 | 7 | 7 | 7 | 7/7 | 7 | 7 |
| O45 | `bad=4 Λ=4`, hyp F+G | 4 | 4 | 4 | 4 | 4 | 4/4 | 4 | 4 |

The other instances of these runs have no bad level, or no class at level 2. All maps worked on
them, and they are left out of the table.

Babai: 114 regular elements, 20 of them `OS_MIX` words. **No Babai failure.** Every one was of
type `T` (a translate of the chord) or `Tu` (a unit image of a translate).

What this shows and does not show:
- The probes of Lemma I and Lemma P held on every crossing instance, as the lemmas say they must.
- `iotaIn` held everywhere. In X45, (X3)–(X5) hold, so Lemma X proves it there.
- `lemmaGp` worked on every instance where (Ch) and (Out′) hold, including the 20 open O2
  instances, where `lemmaG` failed.
- (O″) of section 6 was not realised. Crossing classes with pairs other than `{4, 5}`, and crossing
  shapes outside (X3)–(X5), were not tested.
- *A test not of the form `π t π^{-1}`.* The `OS_MIX` words are the only step in that direction.
  They lie in a group generated by elements that the chord is built to admit, so they are a weak
  test.
- *A full enumeration on a toy.* It was not feasible, for three reasons:
  - The open configurations need a cluster that sees three levels above `i ≥ 2`, so `k ≥ 5` and
    `n ≥ 30030`: webs on 60060 vertices.
  - The full-group routine used for the 210 census (`scripts/bci_twofibre.js`, through
    `scripts/bci_lift_conj.js`) builds a `V × V` matrix. At `V = 60060` that is 3.6·10⁹ entries.
  - Colours standing in for the extra levels on 210 would test a statement about coloured webs.
    Those have a different automorphism group, and they do not have the configuration of the
    proof.

  So no non-conjugated test of the open sub-cases was run.

## 6. What is open: (O⁴)

**(O⁴).** Let `K` be a cluster at level `i`, `2 ≤ i ≤ k − 3`, in (O\*\*\*) of `bci-2m-ostar2.md`
section 4. Suppose `K` is not covered by Lemma X or Lemma G\*′. That is, one of the following
holds:
- (X′) two levels of `Λ` have crossing classes, and Lemma X does not apply: `|Λ| ≥ 3`, or one of
  (X1)–(X5) or (Cop) fails;
- (O″) (Ch) holds, and some outside level is seen by two joining slices with different `j_0`.

Then there are maps `M_u` as in (O\*) (`bci-2m-k5.md` section 4).

For `k = 5` (level 2, `L_K = {3, 4, 5}`), the open sub-cases are:
- crossing `{4, 5}` with (X3), (X4) or (X5) failing:
  - a joining slice that sees 4 or 5 with a joint structure with 3 (no nest);
  - an inside slice with 4 or 5 not nested over 3;
  - multipliers at 4 or 5 that vary with `y_3` within a fibre;
- crossing `{3, 4}`: (Cop) holds at 30030, but (X1) may fail when 5 is global in `L_c` above them,
  and (X4) needs 4 nested over 3 inside, which crossing does not give;
- crossing `{3, 5}`: (Cop) fails at 30030 (3 divides `|W_3|` and `|W_5|`);
- `Λ = {3, 4, 5}` with two of the levels crossing;
- (O″): `Λ = {l_1}` (or a chain), with an outside level seen both by a joining slice that sees
  `l_1` and by one that does not.

For general `k` the primes vary, and (Cop) can fail for any pair. Example: `3` divides
`|W_l|` whenever `3 ∉ ϖ` and `3 | p_l − 1`.

The step that would remove (X5) and (Cop) is a statement on the common quotient in Goursat's
lemma. The "cross terms" `α_2^{(δ_1)}` and `α_1^{(δ_2)}` must map to the same element of the
common quotient of `pr_1(Σ)` and `pr_2(Σ)`. Their multipliers carry the `ϖ`-multipliers of `θ` at
the other crossing level. I have no proof of that, and no counterexample.
