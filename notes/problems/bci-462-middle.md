# BCI for chords on 462 = 2·3·7·11 (q = 3, r = 7, p = 11)

Working note; a referee's findings are in the last section. Coordinates as in `notes/problems/bci-210-proof.md`, read
with `Z_462 = Z_6 × Z_7 × Z_11`, points `(d, s, x)`, `d = (ε, y) ∈ Z_2 × Z_3`; `p`-fibres are the
42 sets `{(d, s)} × Z_11`, `rp`-fibres the 6 sets `{d} × Z_7 × Z_11`.

Divisibilities: `q = 3 | r − 1 = 6` (new); `r = 7 ∤ p − 1 = 10` (as at 210); `q = 3 ∤ p − 1 = 10`.
So `Z_7^× ≅ Z_6` has elements of order 3 (`2, 4`), and the `s`-multiplier group at level `r` is
no longer a 2-group.

## 1. Step-by-step audit of the 210 proof at 462

Legend: **=** unchanged; **#** only the numerals change (listed); **X** fails as written.

- §3 reduction to aperiodic chords. **=** Divisors: odd ones by Kovács–Somlai; `2, 6, 14, 22, 66,
  154` by the `2m` theorem (`gcd(m, φ(m)) = 1` for `m = 1, 3, 7, 11, 33, 77`); `42` by the `6p`
  result (as at 210: `gcd(21, 12) = 3`). Nothing new.
- §4 Lemma 4.1 and the chain (`m = 231`, then `21`, then `3`). **=** No divisibility condition is
  used; `gcd(231, φ(231)) = 3` as `gcd(105, 48) = 3` at 210. DMMS exceptions (12, 24 blocks) do
  not occur.
- Fibre step 1–5. **=**
- Lemma 4.2. **#** Characters of `Z_7 × Z_7` with values in `F_{11^3}` (11 has order 3 mod 7).
  The frequency argument needs only `μ ≠ μ'`, not their orders.
- Lemma 4.3. **#** `Hom(Z_7, Z_11) = 0`; characters as in 4.2.
- Lemma 4.4 (spiral). **#** Uses `r ∤ p − 1` (`7 ∤ 10`), true. `φ^7` translation ⇒ `7c = 0`;
  otherwise `ord φ | 10` and `φ = (φ^7)^3` (`21 ≡ 1 mod 10`).
- Lemma 4.5. **#** `Hom(H_p ∩ (0 × Z_21), Z_11) = 0`.
- §5 level `q`. `Q` (the `y`-multipliers) has exponent 2: unaffected by `r`.
  - Lemma 5.1 outside Gap A. **#** Characters of `Z_3 × Z_3` in `F_7` (has cube roots of unity,
    since `3 | 6`: this is where `q | r − 1` shows up, and it only helps) and `F_{121}`. The
    multipliers `κ = (μ, λ)` act on the values, not on the frequencies, so `ord μ = 3` changes
    nothing.
  - Lemma 5.1 under Gap A. **=** Checked again for an order-3 `μ`: the layer pieces force one
    layer map `s ↦ μs` (centre 0, as the layer `V` is kept) on all of note class `ε` and block
    class `ε + η`, and as `y` varies the image row `w'` runs over `Z_3` for a fixed `w`, so
    `S'_{w'} = μ S'_w` for all `w'`: constant. A "dilation 3-cycle" `S'_{w+1} = μ S'_w`, which
    `ord μ = 3` would allow, is excluded because the row map depends on `y` with unit slope.
  - Lemma 5.2, cases (a), (b). **#** `Δ^{40}` becomes `Δ^{84}` (`Δ^2` affine in `s` of order
    dividing `|AGL(1, 7)| = 42`), `84 · (ξ' − ξ) = 0` in `Z_11`. Gap A sub-case: `Δ_5` becomes
    `Δ_7 = c'^7 t^{−7}` (seven layers), `2(ξ' − ξ) = 0` with 11 odd. (S), (X), (M) unchanged:
    Lemma 4.4 needs one `μ`, not `μ = ±1`.
  - Case (c) outside Gap A. **#** `Hom(Z_3, Z_7) = Hom(Z_3, Z_11) = 0` (homomorphisms of additive
    groups of coprime order; `q | r − 1` is irrelevant). `μ_0 μ_1 = 1` for `c̄'^2` comes from
    Lemma 6.2's telescoping, not from orders. `3` is a unit mod 77: `(θ, C) = 26 · 3(θ, C)`.
  - Case (c) under Gap A. **#** The layer map of `c'^2` is fixed-point-free (if it fixed a layer
    `s_0`, `c'^6` would fix the `p`-fibre `(d, s_0)`, but it moves the 42 `p`-fibres by 6), so it
    is a translation of `Z_7` (the referee's remark: no `μ^q ≠ 1` is needed, so it survives
    `q | r − 1`). `g = c'^{14}` (`(c'^2)^7`, fixes every layer, shifts `w` by `7u = u`), `c'^{42}`
    in place of `c'^{30}`; step 3: `c'^{22}` (shifts `w` by `11u = 2u`) and `c'^{66}` (order 7)
    in place of `c'^{14}`, `c'^{42}`.
- §6 (`α = β`), Lemmas 6.2, 6.3. **#** `Hom(H, Z_7) = 0` (`|H| | 6`); key step with `h^7`;
  `β − α` of order prime to 7.
- §7 level `r = 7`. **X** in one place:
  - "`Q ≤ (Z_4)^c`, a 2-group" becomes `Q ≤ (Z_6)^c`.
  - "restriction to `⟨c̄'^3⟩` (index 3, prime to `|Q|`) is injective (cited result 12)" fails on
    the 3-primary part `Q_3`. It is used only in case `c = 3`.
  - `c = 1`: **=**.
  - `c = 2`: **#** The three `Ψ` (`Δ_1`; the `(d, s)`-part of `Δ_1`; the `(d, s)`-part of `Δ_3`)
    give the ratio `μ` between the two components whatever its order; the criterion "some element
    of `Q` has ratio `μ^{±1}`" is the general vanishing criterion for one orbit of length 2. (F2):
    a non-translation in `AGL(1, 7)` has order `o | 6`, and `o f = 0` in `Z_11` gives `f = 0`.
  - `c = 3` (`H = {0, 3}`): **X**. The restriction to `⟨c̄'^3⟩` still kills the 2-part, but the
    3-part of the class lives on `⟨c̄'^2⟩`, which permutes the three components cyclically. Example
    of what can happen: multipliers `(μ_0, μ_1, μ_2) = (2, 2, 2)` (product 1); the needed `Ψ` has
    relative multipliers `(1, 2, 4)` on the components, a genuine order-3 twist, and the class is
    non-zero in `H^1` if `Q` were only the diagonal `⟨(2, 2, 2)⟩`. So a construction is needed.
  - `c = 6`: **#** `ord(φ) | 42`, `ord(φ) κ_d = 0` in `Z_11`.
- §8 twist lemma, fibre lemma, assembly. **#** `|H_p| | 42`, prime to 11.

So exactly one step breaks: the level-`r` class step for `c = 3`. Everything else is numerals.

## 2. Repair of §7, case `c = 3` (proved on paper here, refereed, fixes written in; tested, section 3)

Setting after §6: `c'` acts on the `rp`-fibres as `t` (`d ↦ d + 1` on both sides), is affine in
`s` on each `rp`-fibre and in `x` on each `p`-fibre (normalisations of §4), `N* = {D_0, D_0 + 3}`,
components `Γ_u` (`u ∈ Z_3`) with note fibres `d ≡ u (mod 3)` and block fibres `d + D_0`. `j_Γ` is
the translation of `c̄'^6` on `Γ`, `μ_Γ = j_{Γ+1}/j_Γ`. The class vanishes iff some `Ψ ∈ L_1`
fixing every `rp`-fibre, affine in `s`, has `s`-multiplier `ν/j_Γ` on `Γ` (`ν` constant).

The construction is the one of §7 `c = 6`, run for any `c`, with a choice of representatives.

1. *Representatives.* Choose integers `u' ∈ {0, …, 5}`, `u' ≡ u (mod 3)`, such that
   `b' − a' ∈ π(H_p)` for all `a, b`. The choice matters only in the main case of step 2
   (`B ≠ ∅` and an `N*`-row `D_N` with a non-trivial slice), the only place where the maps `θ`
   of step 3 are used. There `π(H_p)` contains `D − D_N` for `D ∈ B`. As `D` joins two
   different components, `D ∉ D_N + H = D_N + {0, 3}`, so `D − D_N` is non-zero mod 3 and
   `π(H_p) ⊇ {0, 2, 4}`. So either `3 ∈ π(H_p)`, then `π(H_p) = Z_6` and any choice works; or
   `π(H_p) = {0, 2, 4}`, and the representatives are taken even (`0, 4, 2`). (With
   `π(H_p) = {0, 3}` alone the choice "any" would fail, but this does not occur in the main
   case.)
2. `Φ_0 = t^{u'} c'^{−u'}` on `Γ_u`. It fixes every `rp`-fibre; `c'^{−u'}` carries `Γ_u` to `Γ_0`
   with multiplier `j_0/j_u` (telescoping), `t` has multiplier 1: so `Φ_0` has the required
   multipliers, whatever `u'`. Edges inside `Γ_u` are kept (restriction of an automorphism that
   maps `Γ_u` onto itself). Edges between components come from rows `D ∉ N*`, `Z_7 × X_D`.
   - `B = ∅`: `Φ_0` is an automorphism.
   - `B ≠ ∅`, `N*`-rows with only trivial slices: the `(d, s)`-part of `Φ_0` (`x` unchanged) is
     an automorphism (`N*`-rows `S × Z_11` do not see `x`, `B`-rows do not see `s`).
   - Otherwise `B ≠ ∅` (so `H_p ⊇ 0 × Z_7`: `p`-components are unions of `rp`-fibres) and some
     `N*`-row has a non-trivial slice.
3. `θ_{a,b} = c'^{a'} t^{b'−a'} c'^{−b'}`, an automorphism fixing every `rp`-fibre, with
   `θ_{a,b} θ_{b,c} = θ_{a,c}` and `Φ_0|_{Γ_b} = (t^{a'} c'^{−a'}) θ_{a,b}`.
   - *`x`-multiplier 1.* With `ρ_Π` the translation of `c'^{42}` on the `p`-component `Π`
     (Lemma 6.2 at level `p`), the multiplier of `c'^k` on a fibre `F` is `ρ(c'^k F)/ρ(F)`, that
     of `t` is 1. So `θ_{a,b}` has multiplier `ρ(F_1) ρ(θF) / (ρ(F) ρ(t^{b'−a'} F_1))`,
     `F_1 = c'^{−b'}F`. `θF` lies in the `rp`-fibre of `F`, hence in its `p`-component; `F_1` and
     `t^{b'−a'}F_1` differ by `(b' − a', b' − a')`, which lies in `H_p` by step 1. So it is 1.
   - *`x`-shift constant on clusters.* A *cluster* is the shadow on the `rp`-fibres of one
     `p`-component (a coset of `π(H_p)`). Every `rp`-fibre lies on a `B`-pair, so by (F1) the
     `x`-shift of `θ_{a,b}` is constant in `s` on each `rp`-fibre and equal across `B`-pairs;
     across an `N*`-pair with a non-trivial slice, `θ` induces `A_{D, φ(e)} = A_{D, e} + κ` with
     `φ ∈ AGL(1, 7)`, `ord(φ) | 42`, so `κ = 0` (`11 ∤ 42`). These joins connect each cluster, so
     the shift is one value `ε_{a,b}(K)` on each cluster `K`.
4. *Correction.* In each cluster `K` fix a base component `Γ_{a_K}` meeting `K` (here
   `a_K = 0` serves for every cluster: the note fibres `0` and `3` of `Γ_0` meet both cosets of
   `{0, 2, 4}`), and put `τ_u(K) = ε_{a_K,u}(K)` for each `Γ_u` meeting `K`. From
   `θ_{a_K,a} θ_{a,b} = θ_{a_K,b}` (multiplier 1, constant shifts on `rp`-fibres)
   `ε_{a,b}(K) = τ_b(K) − τ_a(K)`: no path argument is needed.
   `Ψ = Φ_0 ∘ tr_{−τ_u(K)}` on `Γ_u ∩ K`. A `B`-edge between `Γ_a ∩ K` and `Γ_b ∩ K` is kept:
   after `(t^{a'}c'^{−a'})^{−1}` the two ends are translated in `x` by `−τ_a(K)` and
   `ε_{a,b}(K) − τ_b(K)`, equal, and `B`-rows do not see `s`. Edges between different clusters,
   or inside `Γ_u` between its two clusters (when `3 ∉ π(H_p)`), have only trivial slices.
   Edges inside `Γ_u ∩ K` are kept (one `x`-translation on notes and blocks). `Ψ` has the
   multipliers of `Φ_0`, fixes every `rp`-fibre, is affine in `s`, lies in `L_1`: the class dies.

**The general rule** (for any number `c` of components). Steps 1 and 4 as written are for
`c = 3`. For any `c`, `θ_{a,b}` needs `b' − a' ∈ π(H_p)` only when `Γ_a` and `Γ_b` meet a common
cluster, and `τ` needs a base component in each cluster. Both can always be arranged. Two
components meet a common cluster iff `b − a ∈ H + π(H_p)`. In each coset `C` of `H + π(H_p)`
fix one coset `P_C` of `π(H_p)`; every coset of `H` inside `C` meets `P_C`, so each component in
`C` has a representative `u'` with `u' mod 6 ∈ P_C`, and then `b' − a' ∈ π(H_p)` for any two of
them. One representative per component (not per cluster) is used, so that `Φ_0` is one
automorphism on all of `Γ_u`. With this rule the text also covers:
- `c = 2`: when `π(H_p) = {0, 3}` the representatives must be `0` and `3` (the `Δ_3` of the
  210 proof);
- `c = 6`: no choice (`u' = u`), and `τ` is based at one component in each cluster (the `τ` of
  the 210 proof).

462 does not need these two, since the 210 arguments for `c = 2` and `c = 6` carry over
unchanged. The construction never uses the order of `μ`, so it also removes the need for
restriction–corestriction (cited result 12) at level `r`.

Subtle point: in step 1, when `3 ∉ π(H_p)`, the representatives must be even; with `u' = u`
(`0, 1, 2`) the multiplier of `θ_{0,1}` is the ratio of `ρ` between two `p`-components of
opposite parity, which need not be 1.

**What the case split uses of `c'`.**
- *`c'` acts on the `rp`-fibres as `t`* (from §6): so `c'` maps `Γ_u` onto `Γ_{u+1}`, `Φ_0` and
  `θ_{a,b}` fix every `rp`-fibre, and the identity `t^{a'} c'^{−a'} θ_{a,b} = t^{b'} c'^{−b'}`
  holds. It is used in step 2 (`Φ_0` maps `Γ_u` onto itself) and in steps 3 and 4.
- *Affine in `s` on each `rp`-fibre* (normalisation in `K_2`): for the multipliers `μ_Γ`,
  `j_Γ` and the telescoping in step 2; for the `(d, s)`-part of `Φ_0` in step 2; and in step 3,
  where `θ_{a,b}` has one `s`-multiplier on an `N*`-pair (Lemma 4.2, which holds for any web
  automorphism affine in `s` and `x`) and its `s`-part `φ` lies in `AGL(1, 7)`.
- *Affine in `x` on each `p`-fibre* (normalisation in `K_1`): for the `x`-multiplier of
  `θ_{a,b}` through `ρ` (step 3), for (F1) (which needs `x`-multiplier 1 and constant shifts),
  and for the shifts adding under composition in step 4.

## 3. Computer tests

Script: `scripts/bci_462_census.js` (adapted from `bci_210_census.js`; read-only). Run outputs are
not kept in the repository; merge them with `node scripts/bci_462_census.js merge FILE...`.

Families: as at 210 (random, nested, symc, c1/c2/c3/c6, gapA, six, mixed, kindper, orbit, symm,
tw7), plus, aimed at `q | r − 1`:
- `tw3s`: `A_{ε, y+1} = (s ↦ μs + t) A_{ε, y}`, `μ ∈ {2, 4}`. All 7 chords had group `T`: the tie
  along `y` alone makes no automorphism.
- `mu2`, `mu3`, `mu6`: chords carrying a regular automorphism
  `(d, s, x) ↦ (d + 1, μ_{d mod c} s + σ_d, x + 1)` with `∏ μ_u = 1` and ratios of order 3 or 6
  (`N*`-rows invariant under `s ↦ μ_u s`, other rows constant in `s`).
- `mu3b`: `c = 3` with `3 ∉ π(H_p)` (`D_0` non-trivial, `D_0 + 3` with trivial slices only,
  `B`-rows of the parity of `D_0`): the branch where the representatives and the per-piece `τ`
  of section 2 matter.
- `kindper` with `A_{D+2} = (μ s + b) A_D`, `μ` of order 3; `symc` and `N`-rows symmetric
  under an order-3 dilation.

Totals (runs 1–3, 5, 10–15): 906 aperiodic chords (10 skipped by the group-search budget), 329
with group `T`, 328 listed exhaustively, 249 sampled; 384,051 regular elements.
- **Babai's criterion: 0 failures.** No BCI counterexample.
- Twist lemma (34,033 elements acting by translations on `Z_42`), section 6 (375,358),
  Lemma 5.2 / mixed (381,530), Lemma 4.3 row orbits (381,530), fibre-lemma `λ` (381,427),
  Lemma 4.2 `μ` (377,322), Lemma 6.2 telescoping: **0 failures** each.
- Order-3 `s`-multipliers occurred in 171,704 elements affine in `s`, varying along `d` in
  129,729.
- **Level `r`, section 2's construction** (runs 10–15, the final code): Φ_0 with the `τ` search
  found an automorphism killing the class for every element tested:
  - `c = 3`, ratios of order 3: 391 elements (308 plain, 76 needing `τ ≠ 0`, **7 needing
    non-default representatives**); `c = 3`, other ratios: 4,144 (1 needing other
    representatives);
  - `c = 6`: 788 (298 with order-3 ratios); `c = 2`: 599 (60 with order-3 ratios).
  - 0 failures. In the first runs (older code, without the `(d, s)`-part variant) 155 elements
    failed, all in chords whose `N*`-rows have only trivial slices (the `(d, s)`-part branch) or
    not affine in `x` (not normalised in `K_1`). Run16 re-tested those 7 chords with the final
    code (family `given`, chords from `r462/given.json`): 416 regular elements, 180 class tests,
    0 failures (36 used the `(d, s)`-part, 142 a `τ ≠ 0`).
- The 8 elements needing other representatives confirm the subtle point of section 2, step 1:
  with `c = 3` the choice `u' = u` can fail, and the integer representatives must be chosen.

Thin or missing coverage: Gap A with `c > 1` (5 chords); twisted actions on `Z_6` with
`y`-multiplier `−1` (219 elements); `mu3b` elements with `x`-multiplier `≠ 1` (where the parity
of the representatives is forced) are few; the DMMS chain, Sylow and Schur–Zassenhaus steps,
and the divisors are not tested.

## 4. Status

- **Proved on paper (here, refereed; the referee's three fixes are written in):** the audit of
  section 1 (every step except §7 `c = 3` carries over with the numerals listed); the repair of
  §7 `c = 3` (section 2), which with the general rule of section 2 also gives a uniform proof
  for `c = 2, 6`.
- **Sketched:** nothing else is needed for 462 if the audit is right. The audit of Lemma 5.1
  under Gap A for an order-3 `μ` (section 1) is short and should be refereed.
- **Open / to do:** a cold referee of section 1 and section 2 (especially the choice of
  representatives and the per-cluster `τ`); a `construct`-style test (as
  `bci_210_construct.js`) building Φ_0 from elements put in normal form by conjugation, not
  only from those that happen to be affine; the cited results are used unchanged (DMMS, Muzychuk,
  Kovács–Somlai, the `2m` and `6p` results) and were not re-examined.

## Referee

A cold referee read this note against `bci-210-proof.md`, on paper. Its verdict: **BCI holds for
462, given the cited results, once three small fixes are written in.** The audit is complete:
section 7, case `c = 3`, is the only step that breaks.

**What it checked.**

- The numerical changes: `φ^7` and `21 ≡ 1 mod 10`, `Δ^{84}`, `Δ_7` (valid since
  `π(H_p) = Z_6` in that sub-case), `78 ≡ 1 (mod 77)`, and the powers `c'^{14}`, `c'^{42}`,
  `c'^{22}`, `c'^{66}`.
- F2, with `ord(a)` dividing 6.
- Lemma 4.2 over `F_{11^3}`, and Lemma 5.1 under Gap A with `μ` of order 3.
- The divisors: 42 goes by the `6p` result; 66 and 154 by the `2m` theorem.
- Levels `q` and `p`: nothing breaks.

**The `c = 3` repair holds.**

- `Φ_0` has `s`-multiplier `j_0/j_u`, so conjugating by `Ψ` kills the whole class, its 3-part
  included, with no cohomology.
- `θ_{a,b}` has `x`-multiplier 1 exactly when `(b' − a', b' − a') ∈ H_p`.
- The telescoping is exact with fixed representatives.
- `Ψ` is an automorphism, and the case split is exhaustive.

**Fixes.** All three are now written into section 2: fix 1 in its step 1, fix 2 in its step 4
and the paragraph "The general rule", fix 3 in the paragraph "What the case split uses of
`c'`".

1. *Step 1's justification.* "Any choice works when `3 ∈ π(H_p)`" holds only because, in the
   main case, `π(H_p)` contains `D − D_N` for `D ∈ B`, where `D_N` is the `N*`-row with a
   non-trivial slice. That difference is non-zero mod 3, so `π(H_p) = Z_6`. With
   `π(H_p) = {0, 3}` alone the choice would fail.
2. *"The same text covers `c = 2` and `c = 6`" is false as written.*
   - For `c = 2` the representatives must be 0 and 3 (210's `Δ_3`).
   - For `c = 6`, `τ` needs a base point in each cluster (210's `τ`).

   The general rule: require `b' − a' ∈ π(H_p)` only for components that meet a common cluster,
   and base `τ` at a point in each cluster. 462 does not need this, since 210's `c = 2` and
   `c = 6` arguments carry over unchanged.
3. State where the case split of section 7 uses that `c'` acts as `t` on the `rp`-fibres and is
   affine in `s` and `x`.

**Not checked:** the cited results.

