# Plan toward a general proof of Green's Problem 31 (abelian version)

Companion to [`green31-sidon-open-region.md`](green31-sidon-open-region.md).
Also see [`green31-exotic-directions.md`](green31-exotic-directions.md) for the Hermitian
norm-section theorem (`MusicConjectures/Chords/SidonHermitian.lean`, exponent `13 / 32 = 0.40625`
on `(ℤ / 4) ^ a × (ℤ / 2) ^ b` for `1.75 a < b < 2.25 a`, `a = 4 t`), the two-orbit `2 · 2 ^ d - 1`
theorems (`MusicConjectures/Chords/SidonTwoOrbits.lean` for `(ℤ / 8) ^ d` and
`(ℤ / 4) ^ d × (ℤ / 2) ^ d`), the 3-point SDP check, and the coding/literature survey.
Lean bridge: `MusicConjectures/Chords/GreenSidon.lean` (currently 17 cases).

## Goal

Every finite abelian group `G` of order `n` has a Babai–Sós Sidon set `S` with `0.01 √n ≤ |S|`.
This has been open since Babai–Sós (1985). I. Z. Ruzsa's survey *Sidon sets from Erdős and Turán to
yesterday*, J. London Math. Soc. (2) 114 (2026), no. 3, e70702, [doi](https://doi.org/10.1112/jlms.70702), §2 p. 3, states it as open in a
weaker form: "For general commutative groups of order q even the existence of a Sidon subset of
size q^{1/2−ε} is not known." His definition is the strict one, under which a group with
`2 x = 0` for every `x` has only one-element Sidon sets, so the sentence is to be read with the
solutions `a + a = b + b` set aside, as in the notion of Babai and Sós. This file records the exact
obstructions, the routes that stall, and the concrete next testbeds.

## The two independent obstructions

By the structure theorem, `G ≅ ∏_p ∏_i ℤ / p ^ e_{p, i}`. A general proof must overcome both:

1. **Missing local building blocks** (single prime `p`):
   - `(ℤ / p²) ^ k` for fixed prime `p ≥ 7` and `k → ∞` (e.g. `(ℤ / 49) ^ k`). Note: `(ℤ / 25) ^ k`
     (`p = 5`) is now closed for every `k ≥ 1` with `|S| ≥ 0.12 √n` (asymptotically
     `(0.125 - o(1)) √n`) via 4-sum-free hyperplane slicing on `WittFive`
     (`SidonClocksOfTwentyFiveCone.lean`, PR #305, improving `0.08 √n` from
     `SidonClocksOfTwentyFive.lean`, PR #299), and propagated to index-`≤ 144` subquotients in
     `SidonReduction.lean` (covering `(ℤ / 25) ^ k × (ℤ / 5) ^ b` for `b ≤ 3`);
   - `(ℤ / 8) ^ k` for `k → ∞`;
   - `(ℤ / p) ^ k` for odd `k ≥ 13` and `p → ∞`.
2. **Mixing arbitrary factors** (the harder one):
   - Even when we already have optimal `√|A|`- and `√|B|`-Sidon sets in `A` and `B`, we have no
     general rule producing a `c √(|A| |B|)`-Sidon set in `A × B` (or in an extension
     `0 → A → G → B → 0`) without losing a factor per summand.
   - This fails both for mixed exponents at one prime (`(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a)`) and for
     two coprime primes of high rank (`(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`).

## Routes that stall (and why)

- **Sequential greedy / random process:** once `|S| ~ n ^ (1/3)`, the forbidden set `S + S - S`
  has size `~ |S|³ ~ n` and covers the group (matching `SidonCubeRoot.lean`).
- **Fourier flatness + alteration:** a subset `A` of size `~ √n` with `|1̂_A(χ)| ≤ K n ^ (1/4)`
  for `χ ≠ 1` still has `E(A) = O(n) = O(|A|²)`, i.e. `O(|A|²)` colliding quadruples; random
  subsampling at probability `p` requires `p³ |A| ≪ 1`, dropping back to `|R| ~ n ^ (1/3)`.
- **Cartesian products and fibering over a Sidon set:** `S₁ × S₂` collides on swaps
  `(s₁, s₂) + (t₁, t₂) = (s₁, t₂) + (t₁, s₂)`. Fibering `{(a, b) : a ∈ A, b ∈ B_a}` over a
  Sidon set `A ⊆ G` forces pairwise disjoint nonzero difference sets `B_a - B_a ⊆ H`, so
  `∑ |B_a|² ≤ |H|` and `|S| ≤ |G| ^ (1/4) |H| ^ (1/2)`.
- **Exact `√n` relative difference sets in `(ℤ / p²) ^ k` (`p ≥ 5`):** ruled out by Zhou and
  Pott–Schmidt–Zhou.

## Promising directions and testbeds

### 1. Generalised Jacobians of curves (Forey–Fresán–Kowalski, *IMRN* 2024)

- **Done (cases 5, 6, 12, 13):** `ℙ¹` with degree-3 moduli yields `F × F`, `W₂(F) ≅ (ℤ / 4) ^ m`,
  `ℤ / (q - 1) × (ℤ / p) ^ m` (split torus / hyperbola), and `ℤ / (q + 1) × (ℤ / p) ^ m`
  (nonsplit torus / Cayley circle) — `MusicConjectures/Chords/SidonTorus.lean`.
- **Done (genus 1 framework for *all* Weierstrass curves + splitting + `GreenSidon` cases 14–15):**
  `MusicConjectures/Chords/SidonElliptic.lean` formalises `J_{2O}(W)` (`GenJacTwo W`) for
  **every** affine Weierstrass curve `W` over any field `F` (no `W.a₁ = 0` or `IsDedekindDomain`
  restriction — including ordinary elliptic curves in characteristic `2`, where
  `pointSlope P (-P) = -W.a₁` and `-(P, s) = (-P, -s + W.a₁)` for `P ≠ 0`):
  - `pointSlope_cocycle` via the `t¹`-to-`t⁰` coefficient ratio at `O`
    (`wcoeff f (d - 1) / wcoeff f d + (d / 2) * W.a₁`) and the `AddCommGroup` structure of order
    `|F| · |W.Point|`;
  - `exists_isBabaiSosSidon_genJacTwo`: over any finite field `F`, any half-set
    `H ⊆ W.Point \ {0}` embeds via `P ↦ (P, 0)` as a Babai–Sós Sidon set `S` with
    `|W.Point| - 1 ≤ 2 · |S|`;
  - `GenJacTwo.addEquivProd` & `exists_isBabaiSosSidon_point_prod_field`: whenever
    `(|W.Point| : F) ≠ 0` (i.e., `char(F) ∤ |W.Point|`), `GenJacTwo W ≃+ W.Point × F` splits
    canonically, transferring the Sidon set to the untwisted product `W.Point × F`;
  - `GenJacTwo.addOrderOf_eq_sq_of_nsmul_val_ne_zero`: when `char(F) = p` and `p • P = 0` with
    `(p • ⟨P, 0⟩).val ≠ 0`, `⟨P, 0⟩` has exact order `p²` (non-split extension criterion; verified
    over `𝔽₂₅` where `|E(𝔽₂₅)| = 25` gives `ℤ/125 × ℤ/5`, and over `𝔽₈` for all 6 tested ordinary
    curves `y² + x y = x³ + a₂ x² + a₆`, where `c₀ = 1 = -W.a₁` gives `has_ord_4 = True`, e.g.,
    `ℤ/4 × ℤ/7 × (ℤ/2)²` and `ℤ/16 × (ℤ/2)²`);
  - `GenJacTwo.addEquivSubgroupProd`: splits off any complementary subgroup `B ≤ W.Point` whose
    order is nonzero in `F` (so the entire prime-to-`p` part splits off `GenJacTwo W`).
  - `genJacTwo_addEquiv_of_unique_p_torsion` and `exists_isBabaiSosSidon_of_unique_p_torsion`:
    generalised to **all primes `p`**. For any affine Weierstrass curve `W` over `𝔽_{p^m}` with
    `|W.Point| = p ^ r * M` (`p ∤ M`), a unique cyclic `p`-torsion subgroup generated by `P₀ ≠ 0`,
    and a non-trivial lift `(p • ⟨P₀, 0⟩).val ≠ 0`, we have `r ≥ 1` and
    `GenJacTwo W ≃+ B_M × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)` with a Babai–Sós Sidon set `S`
    satisfying `p ^ r * M - 1 ≤ 2 · |S|`.
  - `char2_ordinary_two_torsion`, `char2_ordinary_genJacTwo_addEquiv`, and
    `exists_isBabaiSosSidon_char2_ordinary`: thin corollary for **every** ordinary curve
    `y² + a₁ x y = x³ + a₂ x² + a₆` (`a₁ ≠ 0`, `a₆ ≠ 0`) over any finite field `𝔽_{2^m}` with
    `|W.Point| = 2 ^ r * M` (`M` odd), which automatically has `r ≥ 1` (unique 2-torsion point
    `P₀ = (0, √a₆)` lifting to `2 • ⟨P₀, 0⟩ = ⟨0, -W.a₁⟩ ≠ 0`) and satisfies
    `GenJacTwo W ≃+ B_M × ℤ / 2 ^ (r + 1) × (ℤ / 2) ^ (m - 1)` (verified across 63 ordinary curves
    over `𝔽₈`, `𝔽₁₆`, `𝔽₃₂`; e.g., Koblitz curves `E_a : y² + x y = x³ + a x² + 1` give
    `m = 4 → 2⁴ · 1`, `m = 8 → 2⁵ · 9`, `m = 16 → 2⁶ · 1017`, `m = 24 → 2⁵ · 524475`).
  - `char3_ordinary_three_torsion`, `char3_ordinary_genJacTwo_addEquiv`, and
    `exists_isBabaiSosSidon_char3_ordinary`: elementary `ring` proof for **every** ordinary
    characteristic-`3` Weierstrass curve (`W.b₂ ≠ 0`, no `a_i = 0` restriction) over `𝔽_{3^m}`
    with `|W.Point| = 3 ^ r * M` (`1 ≤ r`, `¬ 3 ∣ M`). For any 3-torsion point `P₀ = (x₀, y₀) ≠ 0`,
    its tangent slope `λ₀` satisfies `((3 • ⟨P₀, 0⟩).val) ^ 2 = (λ₀ - W.a₁) ^ 2 = W.b₂ ≠ 0`,
    and the intercept/Frobenius equations uniquely pin `W.Point[3] = {0, P₀, -P₀}`, yielding
    `GenJacTwo W ≃+ B_M × ℤ / 3 ^ (r + 1) × (ℤ / 3) ^ (m - 1)` automatically (verified on all
    243 Weierstrass models over `𝔽₃`, `54/54` ordinary 3-torsion cases matching).
  - **Done for every odd prime `p ≥ 3` (`MusicConjectures/Chords/SidonEllipticOdd.lean`):**
    `odd_prime_p_lift_ne_zero_and_pow`, `odd_prime_p_torsion_unique`,
    `odd_prime_genJacTwo_addEquiv`, and `exists_isBabaiSosSidon_odd_prime` eliminate **both**
    `hlift` and `huniq` completely for **every** elliptic curve `W` (`[W.IsElliptic]`) over any
    finite field `𝔽_{p^m}` of odd characteristic `p` with `|W.Point| = p ^ r * M` (`1 ≤ r`,
    `¬ p ∣ M`), giving `GenJacTwo W ≃+ B_M × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)` and a Babai–Sós
    Sidon set `S` with `p ^ r * M - 1 ≤ 2 · |S|`. Proof (elementary, no `IsDedekindDomain` or
    Cartier operator):
    1. Define the `F`-linear derivation `D = d / dω` on `W.CoordinateRing` (`D(x) = 2 y + a₁ x + a₃`,
       `D(y) = 3 x² + 2 a₂ x + a₄ - a₁ y`), extended to `W.FunctionField` by the quotient rule.
    2. For `P₀ ≠ 0` with `p • P₀ = 0`, construct `h ∈ W.CoordinateRing` with `span {h} = I_{P₀}^p`,
       `wdeg W h = p`, and `leadRatio W h = -v`, where `v = (p • ⟨P₀, 0⟩).val`. Local divisibility
       and degree bounds force `D(h) = v • h`.
    3. Elementary integral closure (via the Galois involution `σ`, `IsIntegrallyClosed F[X]`, and
       the squarefree cubic discriminant Bézout identity) proves `v ≠ 0`: if `v = 0` then `D(h) = 0`,
       forcing `h = g^p` in `W.FunctionField` (since `{1, x, ..., x^(p-1)}` is a `K^p`-basis),
       hence `g ∈ W.CoordinateRing` of `wdeg W g = 1`, impossible.
    4. Jacobson's formula gives `D^[p] = c • D` with `c = D^[p](x) / D(x)` independent of `P₀`,
       so every `v = δ(P)` (`P ∈ W.Point[p] \ {0}`) satisfies `v ^ (p - 1) = c`; injectivity of the
       additive homomorphism `δ : W.Point[p] →+ F` forces `|W.Point[p]| ≤ 1 + (p - 1) = p`, so
       `W.Point[p] = ⟨P₀⟩` automatically.
  - **Empirical Hasse-invariant pattern (`p = 2, 3, 5, 7`):** across all tested curves with
    `p ∣ |W.Point|`, the lift `v = (p • ⟨P₀, 0⟩).val` satisfies **`v ^ (p - 1) = A(W)`** (exact
    ratio `1` with the Hasse invariant `A(W)`): proved for `p = 2` (`v = -W.a₁`) and `p = 3`
    (`v² = W.b₂`), and verified in Python on `138/138` curves over `𝔽₂₅` (`A = 2 a₄`, `v⁴/A = 1`),
    `29/29` curves over `𝔽₄₉` (`A = 3 a₆`, `v⁶/A = 1`), plus all `p ∈ {5, 7, 11, 13}` prime-field
    curves with `p ∣ |W.Point|` (`A = 1`, `v^(p-1) = 1`). The `SidonEllipticOdd.lean` constant `c`
    equals `D^[p](x) / D(x) = A(W)` (checked symbolically for `p = 3, 5, 7`).
  - **Done — complete all-characteristic dichotomy & explicit witnesses (`MusicConjectures/Chords/SidonEllipticExamples.lean`):**
    Removes the `W.a₃ = 0, W.a₄ = 0` restriction in characteristic `2` (`char2_genJacTwo_addEquiv`,
    `char2_a1_eq_zero_not_two_dvd_card`: if `W.a₁ = 0` and `[W.IsElliptic]`, then `2 ∤ |W.Point|`;
    otherwise `P₀ = (W.a₃ / W.a₁, y₀)` is the unique nonzero `2`-torsion point and lifts to
    `⟨0, -W.a₁⟩ ≠ 0`) and unifies all primes into `all_primes_genJacTwo_dichotomy`: for **every**
    elliptic curve `W` over `𝔽_{p^m}` (any prime `p`, including `p = 2`),
    - if `¬ p ∣ |W.Point|`, then `GenJacTwo W ≃+ W.Point × F` (split);
    - if `|W.Point| = p ^ r * M` (`1 ≤ r`, `¬ p ∣ M`), then
      `GenJacTwo W ≃+ B_M × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)` (non-split).
    Verified on three explicit curves in Lean:
    - `𝔽₅`, `y² = x³ + 3 x + 2` (`|E| = 5`): `GenJacTwo E ≃+ ℤ / 25`, Sidon set `4 ≤ 2 · |S|`;
    - `𝔽₁₆`, Koblitz `E₀ : y² + x y = x³ + 1` (`|E₀| = 16`):
      `GenJacTwo E₀ ≃+ ℤ / 32 × (ℤ / 2)³`, Sidon set `15 ≤ 2 · |S|`;
    - `𝔽₂₅ = 𝔽₅[t] / (t² - 3)`, `y² = x³ + 2 x + t` (`|E| = 25`):
      `GenJacTwo E ≃+ ℤ / 125 × ℤ / 5`, Sidon set `24 ≤ 2 · |S|` (a mixed-exponent non-split
      group of order `625`).
  - Wired into `GreenSidon.lean` as cases 14 (`GenJacTwo W`) and 15 (`W.Point × F`), plus direct
    corollaries `abelianStatement_of_surjective_genJacTwo_prime`,
    `abelianStatement_of_char2_ordinary`, `abelianStatement_of_char3_ordinary`, and
    `abelianStatement_of_odd_prime` (keeping `abelianStatement_of` at 15 minimal cases).
  (Also checked in Python: `W₂(𝔽_{5^m})` Teichmüller lifts `τ(H)` have `≈ 0.119 q²` non-trivial
  collision buckets (`q = 25: 72`, `q = 125: 1860`), and `g(x) = α x²` eliminates all `s = 0`
  collisions (`150 → 72` on `𝔽₂₅`) but no monomial section `α x^d` reduces `s ≠ 0` collisions
  below `72` on `𝔽₂₅`.)
- **Next (beyond genus 1 `J_{2O}`):** the `J_{2O}(W)` classification across all primes `p` and
  all elliptic curves over finite fields is now **complete** in Lean. The remaining gaps toward
  general Green 31 are:
  - optional: Waterhouse/Hasse-interval existence corollaries for `B_M × ℤ/p^(r+1) × (ℤ/p)^(m-1)`,
    or identifying the Jacobson constant `c = D^[p](x) / D(x)` with the Hasse invariant `A(W)`;
  - essential: moving beyond genus-1 `J_{2O}` to higher-rank local groups `(ℤ / p²) ^ k`
    (`p ≥ 5`) and the mixing obstruction (Testbed 2: `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`).

### 1b. Higher-degree moduli `U_{2k}(𝔽_q)` — truncated unit power series (`SidonUnitSeries.lean`)

- **Done (`MusicConjectures/Chords/SidonUnitSeries.lean`):** moves beyond genus-1 `J_{2O}` to
  `U_n(F) := ker((F[X] / (X^{n+1}))ˣ → Fˣ)` (order `q ^ n`) over any finite field `F` of
  characteristic `p` and order `q = p ^ m`, proving three completely elementary theorems:
  - `unitSeries_addEquiv_pi`: exact decomposition via an `𝔽_p`-basis `{b₁, …, b_m}` and the
    Frobenius-power generators `1 + b_j X^i` (`p ∤ i`),
    `Additive (U_n(F)) ≃+ ∏_{1 ≤ i ≤ n, p ∤ i} (ℤ / p ^ (⌊log_p(n / i)⌋ + 1)) ^ m`.
  - `exists_isBabaiSosSidon_unitSeries`: for every `k ≥ 2`, the reversed monic irreducible
    degree-`k` polynomials embed into `Additive (U_{2k}(F))` as an exact Babai–Sós Sidon set of
    size `N_q(k)` (since `deg(f₁ f₂) = 2 k < 2 k + 1`, congruence mod `X^{2k+1}` forces equality in
    `F[X]`, and unique factorisation forces `{f₁, f₂} = {f₃, f₄}`).
  - `card_monicIrred_ge_one_percent` & `exists_isBabaiSosSidon_unitSeries_pi`: counting roots of
    `X^{q^k} - X` outside proper subfields gives `q ^ k ≤ k · N_q(k) + 2 q ^ ⌊k / 2⌋`, hence
    `q ^ k ≤ 100 · N_q(k)` for **every** `2 ≤ k ≤ 50`, **every** prime `p`, and **every** `m ≥ 1`.
- **Unbounded-rank mixed-exponent families wired into `GreenSidon.lean`** (none covered
  by the original 15 cases; `abelianStatement_of` stays at 15 minimal cases):
  - `abelianStatement_of_surjective_unitSeries_pi`: every prime `p`, every `m`, every `2 ≤ k ≤ 50`
    (with `|G| ≤ p ^ (2 k m)`).
  - `abelianStatement_of_addEquiv_pi_zmod_eight_prod_two` (`p = 2, k = 2`):
    `(ℤ / 8) ^ m × (ℤ / 2) ^ m` (`4 ^ m - 2 ^ m ≤ 2 |S|`, first unbounded-rank `(ℤ / 8)^m` family).
  - `abelianStatement_of_addEquiv_pi_zmod_nine_prod_three_unitSeries` (`p = 3, k = 2`):
    `(ℤ / 9) ^ m × (ℤ / 3) ^ (2 m)` (`9 ^ m - 3 ^ m ≤ 2 |S|`).
  - `abelianStatement_of_addEquiv_pi_zmod_25_prod_five` (`p = 5, k = 3`):
    `(ℤ / 25) ^ m × (ℤ / 5) ^ (4 m)` (`125 ^ m ≤ 100 |S|`, first unbounded-rank `(ℤ / 25)^m`
    family in the repository).
- **Next natural extension:** generalise `X^{2k+1}` to arbitrary moduli `g ∈ F[X]` of degree `2 k`
  (mixing `U_{a-1}(𝔽_q)` with tori `𝔽_{q^b}^\times`, e.g., `g = X³ · h₂` giving
  `(ℤ / 4)^m × ℤ / (2^{2m} - 1)` or `g = X³ (X - 1)³` giving `(ℤ / 4)^{2m} × (ℤ / (2^m - 1))²`).

### 1c. Arbitrary polynomial moduli `(𝔽_q[X] / (g))ˣ` and `ker(ev₀)` (`SidonPolyMod.lean`)

- **Done (`MusicConjectures/Chords/SidonPolyMod.lean`):** generalises `SidonUnitSeries.lean` from
  `g = X^{2k+1}` to **arbitrary** polynomials `g ∈ F[X]` over any finite field `F` of order
  `q = p ^ m`:
  - Structural building blocks:
    - `polyModUnitsEquivProd`: Chinese Remainder Theorem
      `(F[X] / (g₁ * g₂))ˣ ≃* (F[X] / (g₁))ˣ × (F[X] / (g₂))ˣ` for coprime `g₁, g₂`;
    - `polyModPowSubUnitsEquiv`: translation `X ↦ X + c` gives
      `(F[X] / ((X - C c)^{n+1}))ˣ ≃* Fˣ × U_n(F)`;
    - `polyModIrredUnitsEquiv`: for irreducible `h`,
      `Additive (F[X] / (h))ˣ ≃+ ZMod (q^{deg h} - 1)`.
  - `exists_isBabaiSosSidon_polyMod_units`: for any `k ≥ 1` and `2 k ≤ deg g`, the monic
    irreducible degree-`k` polynomials coprime to `g` form an exact Babai–Sós Sidon set in
    `Additive (F[X] / (g))ˣ`, losing at most `deg(g) / k` elements (`card_monicIrred_filter_isCoprime_ge`;
    `0` lost if `g` has no degree-`k` irreducible factor).
  - `exists_isBabaiSosSidon_kerEvZero`: when `g = X^{a+1} · h` with `a + deg h = 2 k` (`k ≥ 2`) and
    `IsCoprime X h`, `ker(ev₀) ≃* U_a(F) × (F[X] / (h))ˣ` carries an exact Babai–Sós Sidon set from
    reversed monic irreducible degree-`k` polynomials coprime to `h` (losing `0` elements whenever
    `h` is irreducible with `0 < deg h < k`, via `isCoprime_reverse_of_irred_of_lt`).
- **Five new unbounded-rank mixed-exponent / mixed-prime families wired into `GreenSidon.lean`**
  (none covered by the original 15 cases; `abelianStatement_of` stays at 15 minimal cases):
  - `abelianStatement_of_addEquiv_pi_zmod_four_sq_prod_pred_sq` (`g = X³ (X - 1)³` over `𝔽_{2^m}`,
    `k = 3`): `(ℤ / 4)^{2m} × (ℤ / (2^m - 1))²`, `8^m ≤ 12 |S|`;
  - `abelianStatement_of_addEquiv_pi_zmod_eight_two_prod_four_pred` (`g = X⁵ h₂` over `𝔽_{2^m}`,
    `k = 3`, `ev₀ = 1`): `(ℤ / 8)^m × (ℤ / 2)^m × ℤ / (4^m - 1)`, `8^m ≤ 12 |S|`;
  - `abelianStatement_of_addEquiv_pi_zmod_nine_three_prod_nine_pred` (`g = X⁵ h₂` over `𝔽_{3^m}`,
    `k = 3`, `ev₀ = 1`): `(ℤ / 9)^m × (ℤ / 3)^{2m} × ℤ / (9^m - 1)`, `27^m ≤ 12 |S|`;
  - `abelianStatement_of_addEquiv_pi_zmod_nine_three_prod_three_pred` (`g = X⁴` over `𝔽_{3^m}`,
    `k = 2`): `(ℤ / 9)^m × (ℤ / 3)^m × ℤ / (3^m - 1)`, `9^m - 3^m ≤ 2 |S|`;
  - `abelianStatement_of_addEquiv_pi_zmod_25_five_prod_five_pred` (`g = X⁶` over `𝔽_{5^m}`,
    `k = 3`): `(ℤ / 25)^m × ((ℤ / 5)^m)³ × ℤ / (5^m - 1)`, `125^m ≤ 100 |S|`.
- **General unconditional 1% corollaries** (small cases `q^k < 400` discharged automatically by
  `abelianStatement_of_card_le`, covering every finite field `F` and every `2 ≤ k ≤ 50`):
  - `natCard_polyModUnits_le` / `natCard_kerEvZero_le` (size bounds `≤ q ^ deg g` and `≤ q ^ (a + deg h)`);
  - `card_monicIrred_filter_isCoprime_ge_one_percent`,
    `exists_isBabaiSosSidon_polyMod_units_one_percent`,
    `exists_isBabaiSosSidon_kerEvZero_one_percent` (`q^k ≤ 100 |S|` whenever `400 ≤ q^k`);
  - `exists_monic_irred_of_pos` / `exists_monic_irred_coprime_X` (derived directly from
    `card_monicIrred_ge`, no `GaloisField` or `minpoly` needed);
  - `abelianStatement_of_surjective_polyMod_units`, `abelianStatement_of_addEquiv_polyMod_units`,
    `abelianStatement_of_surjective_kerEvZero`,
    `abelianStatement_of_addEquiv_unitSeries_prod_polyMod`, and
    `abelianStatement_of_addEquiv_unitSeries_prod_zmod_pred` (every `U_a(𝔽_q) × ℤ / (q^d - 1)` with
    `a + d = 2 k`, `2 ≤ k ≤ 50`, `d ≥ 1`).

### 1d. Genus-2 hyperelliptic Jacobians `J(C)(𝔽_q)` (`SidonGenusTwo.lean`)

- **Done (`MusicConjectures/Chords/SidonGenusTwo.lean`):** moves beyond genus `0` (`ℙ¹`) and
  genus `1` (`J_{2O}`) to the **ordinary Jacobian `J(C)(F) = ClassGroup (HypRing f)`** of **every**
  genus-2 hyperelliptic curve `C : y² = f(x)` (`f` monic, squarefree, `deg f = 5`) over **every**
  finite field `F` with `char F ≠ 2`:
  - Concrete coordinate ring `HypRing f` (`a + b Y`) with `norm (a + b Y) = a² - f b²`;
  - Strict parity law `norm_ne_zero_and_deg`: `2 deg a ≠ 5 + 2 deg b`, giving `IsDomain` and
    `isUnit_iff_const` (`(HypRing f)ˣ = Fˣ`) immediately;
  - `isIntegrallyClosed_of_squarefree` (via trace `z + σ z` using `char F ≠ 2` and norm `z * σ z`
    using `Squarefree f`) and `isDedekindDomain_of_squarefree`;
  - `pointIdeal_map_conjHom` and `pointIdeal_mul_conj` (`I_{(x, y)} * I_{(x, -y)} = (X - x)`),
    including ramified points `y = 0`;
  - `exists_isBabaiSosSidon_classGroup`: choosing one point `(x, y)` per `x ∈ F` with `f(x)` a
    square produces an exact Babai–Sós Sidon set `S ⊆ Additive (ClassGroup (HypRing f))` of size
    `#{x ∈ F | IsSquare (f.eval x)}` (since `I₁ I₂ I_{ι P₃} I_{ι P₄} = (w)` forces `deg(N(w)) = 4 < 5`,
    hence `w.b = 0` and `w.a² = c (X - x₁)(X - x₂)(X - x₃)(X - x₄)` in `F[X]`);
  - `exists_mumford_rep` and `exists_reduced_mumford_rep`: elementary **Cantor reduction**
    (`(⟨-v, 1⟩) * mumfordIdeal u (-v) = (⟨u, 0⟩) * mumfordIdeal w₀ v`), proving every ideal class
    has a reduced Mumford representative `(u, Y - v)` with `u` monic, `deg u ≤ 2`, `v %ₘ u = v`,
    and `u ∣ f - v²`;
  - `finite_and_natCard_classGroup_le`: elementary count of reduced Mumford pairs across all five
    types (degree `0`, degree `1`, split/double/irreducible degree `2`) yields
    `Finite (ClassGroup (HypRing f))` and `|ClassGroup (HypRing f)| ≤ 3 q² + q + 1 ≤ 4 q²` (no
    Weil bound needed).
- **Wired into `GreenSidon.lean`** (keeping `abelianStatement_of` at 15 minimal cases):
  - `abelianStatement_of_surjective_genusTwo` and `abelianStatement_of_addEquiv_genusTwo` (whenever
    `|F| ≤ 50 * #{x ∈ F | IsSquare (f.eval x)}`, so `0.01 √|J| ≤ 0.02 |F| ≤ |S|`);
  - **Unconditional `|S| ≥ (q + 1) / 2` families** (no Weil bound needed):
    - `abelianStatement_of_addEquiv_genusTwo_pow5_sub`: `C : y² = x⁵ - c` (`c ≠ 0`) over every `𝔽_q`
      with `char F ≠ 2, 5` and `gcd(5, q - 1) = 1` (`x ↦ x⁵ - c` is bijective, so
      `2 |S| = q + 1`);
    - `abelianStatement_of_addEquiv_genusTwo_odd`: 2-parameter family
      `C : y² = x⁵ + a x³ + b x` (`b ≠ 0`, `a² - 4b ≠ 0`) over every `𝔽_q` with
      `¬ IsSquare (-1 : F)` (i.e. `q ≡ 3 (mod 4)`, so `f(-x) = -f(x)` forces `2 |S| ≥ q + 1`).
  - **Exact `2`-torsion and non-cyclicity (`orderOf_pointIdeal_eq_two`,
    `exists_klein_four_subgroup`):** every rational root of `f` gives an exact order-`2` class,
    and any two distinct rational roots generate a Klein four-group `{1, c₁, c₂, c₁ c₂} ≅ (ℤ/2)²`
    inside `ClassGroup (HypRing f)`.

### 1e. Characteristic-2 genus-2 Jacobians `y² + y = f(x)` (`SidonGenusTwoChar2.lean`)

- **Done (`MusicConjectures/Chords/SidonGenusTwoChar2.lean`):** extends genus-2 Jacobians to
  characteristic `2` (`C : y² + y = f(x)`, `deg f = 5`) with **no squarefree hypothesis** (since
  `∂/∂y (y² + y - f(x)) = 1`):
  - `norm_ne_zero_and_deg`: `N(a + b Y) = a² + a b + f b²` satisfies the same strict parity law
    (`deg(ab) < max(2 deg a, 5 + 2 deg b)` whenever `b ≠ 0`), giving `IsDomain` and
    `isUnit_iff_const`;
  - `isIntegrallyClosed` and `isDedekindDomain` via `z + σ z = s ∈ F[X]` (no division by `2` and
    no `Squarefree f`);
  - `pointIdeal_mul_conj`: `I_{(x, y)} * I_{(x, y + 1)} = (X - x)` (no ramified points);
  - `exists_isBabaiSosSidon_classGroup`: exact Babai–Sós Sidon set of size
    `#{x ∈ F | ∃ y, y² + y = f(x)}`;
  - `exists_mumford_rep`, `exists_reduced_mumford_rep` (Cantor identity
    `(⟨v + 1, 1⟩) * mumfordIdeal u v = (⟨u, 0⟩) * mumfordIdeal w₀ (v + 1)`), and
    `finite_and_natCard_classGroup_le` (`|ClassGroup (HypRing f)| ≤ 3 q² + q + 1 ≤ 4 q²`);
  - `card_filter_artinSchreier_X_pow_five_add_C`: for every `𝔽_{2^m}` with `gcd(5, 2^m - 1) = 1`
    (i.e. `4 ∤ m`) and every `c ∈ F`, `2 * |S| = |F|`.
- **Wired into `GreenSidon.lean`** (keeping `abelianStatement_of` at 15 minimal cases):
  `abelianStatement_of_surjective_genusTwoChar2`, `abelianStatement_of_addEquiv_genusTwoChar2`, and
  `abelianStatement_of_addEquiv_genusTwoChar2_pow5_add`.
- **General smooth characteristic-2 curves (`SidonGenusTwoChar2Gen.lean`):** extends `h = 1` to
  **every** smooth `C : y² + h(x) y = f(x)` with `h ≠ 0`, `deg h ≤ 2`, `deg f = 5`, and
  `IsCoprime h (h'² f + f'²)` (no `Squarefree h` required — covering ordinary curves with
  nontrivial `2`-torsion such as `h = X`, `h = X(X + 1)`, and irreducible degree-2 `h`). Proves
  `isIntegrallyClosed`, `isDedekindDomain`, `pointIdeal_mul_conj` (covering ramified `2`-torsion
  points `h(x) = 0`), `exists_isBabaiSosSidon_classGroup`, `exists_reduced_mumford_rep`, and
  `finite_and_natCard_classGroup_le` (`≤ 4 q²`), wired via
  `abelianStatement_of_surjective_genusTwoChar2Gen` and
  `abelianStatement_of_addEquiv_genusTwoChar2Gen`. Also proves exact `2`-torsion and non-cyclicity
  (`orderOf_pointIdeal_eq_two`, `exists_klein_four_subgroup`): every root of `h` gives an order-`2`
  class, and any two distinct roots of `h` generate a Klein four-group `(ℤ/2)²` in
  `ClassGroup (HypRing h f)`.
  - **Unconditional 2-parameter ordinary family `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`:**
    proved `not_exists_artinSchreier_one_of_odd`, `isCoprime_ordinary_split` (`h'² f + f'²`
    evaluates to `c ≠ 0` at both roots `0, 1` of `h = X² + X`), and
    `card_filter_ordinary_split_eq`: over every `𝔽_{2^m}` with `m` odd (i.e.
    `¬ ∃ z : F, z² + z = 1`), every `a ∈ F`, and every `c ∈ F \ {0}`, the involution `x ↦ x + 1`
    flips the Artin–Schreier coset of `f(x) / h(x)²`, giving the exact count `2 * |S| = |F| + 2`
    with no Weil bound (and automatically carrying a Klein four-group `(ℤ/2)²` in `J(C)`). Wired
    into `GreenSidon.abelianStatement_of_addEquiv_genusTwoChar2Gen_ordinary` and
    `SidonReduction.IsQuarterCore`.
- **Explicit small-curve Jacobian checks (Python / Cantor composition):**
  - `𝔽_4, y² + y = x⁵`: `|J| = 25`, all affine points have order `5` (`(ℤ/5)²`);
  - `𝔽_16, y² + y = x⁵`: maximal curve (`|S| = 16 / 16`), `|J| = 625`, all `16` points have
    order `5` (`|S| / √|J| = 0.64`);
  - `𝔽_4, y² + x y = x⁵ + 1`: ordinary, `|J| = 16`, point orders `[2, 8]` (nontrivial
    `2`-torsion from `(0, 1)`);
  - `𝔽_4, y² + x y = x⁵ + x³ + 1`: ordinary, `|J| = 40`, point orders `[2, 10, 40, 40]`.

### 2. Testbed for mixing two coprime primes: `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`

The sharpest litmus test for Obstruction 2: both factors already have exact `√|G_i|`-Sidon sets
(`F × F`), CRT does not collapse it to a cyclic group, and no single finite field has both
characteristics 2 and 3. A construction of size `c · 6 ^ m` would reveal the mixing mechanism
needed for general `G`.

See [`green31-mixing-testbed.md`](green31-mixing-testbed.md) for the `m = 1, 2, 3` sets
(`6, 27, 105`), norm sections, and Freiman embedding bounds.

- **Done (`MusicConjectures/Chords/SidonNoTwist.lean`):**
  - `sum_fiber_mul_pred_le`, `card_twisted_product_graph_le`, and
    `no_twisted_product_graph_sidon`: even under **arbitrary** (non-polynomial) `A`-dependent
    twisting `(a, b) ↦ ((a, u a), (b, f (a, b)))` into `(A × A') × (B × B)` with `B` having no
    nontrivial `2`-torsion, within-fiber differences force `∑ t_a (t_a - 1) ≤ |B| (|B| - 1)` and
    `|T|² ≤ |A| (|B| (|B| - 1) + |T|)` — recovering the `2^{m/2} · 3^m` fibering barrier and
    ruling out any full twisted product-graph Sidon set for `|A|, |B| ≥ 2` (annealing confirms
    unrestricted coupled graphs `(a, u(a, b), b, v(a, b))` also fail at `m = 1`, `0` hits
    exhaustively, and stall at `75` collisions for `m = 2`).
  - `IsAddFreimanHom.card_three_torsion_gt_half`: proves the `δ > 1/2` Freiman bound
    `(2 |A| - |G|) |G[3]| ≤ |G| |H[3]|` directly from `card_filter_three_nsmul_le`.
  - `exists_isBabaiSosSidon_two_sq_prod_three_sq`: exact `m = 1` witness of size `6 = √36` in
    `(ℤ / 2)² × (ℤ / 3)²`.
- **Done (`MusicConjectures/Chords/SidonReduction.lean`):**
  - **Bounded-index subquotient reduction:** `AbelianStatementWith c G`,
    `abelianStatementWith_of_addSubgroup`, `abelianStatementWith_of_surjective`,
    `abelianStatementWith_of_subquotient`, `HasSubquotientIn B C G`,
    `forall_abelianStatement_of_not_hasSubquotientIn`, and
    `forall_abelianStatement_of_exact_subquotient` (`B = 10000`, so Green 31 reduces formally to
    groups with no subquotient of index `≤ 10000` admitting a `√|K|`-Sidon set).
  - **Fiber packing reformulation for `A × B` (`2 A = 0`, `B[2] = 0`):**
    `isBabaiSosSidon_prod_expTwo_iff` (exact `s = 0` / `s ≠ 0` conditions),
    `card_fiber_mul_sum_le` (`∑ |S_a| |S_{a+s}| ≤ 2 |B|` for every `s ≠ 0`),
    `sum_fiber_mul_pred_le` (`∑ |S_a| (|S_a| - 1) ≤ 2 (|B| - |⋃ S_a|)`), and
    `not_isBabaiSosSidon_signFlip_orbit` (no full diagonal sign-flip orbit
    `{(b, D b x) : b ∈ (ℤ / 2)^n}` is Sidon for `n ≥ 2`, since
    `(0, x) + (e₀ + e₁, D (e₀ + e₁) x) = (e₀, D e₀ x) + (e₁, D e₁ x)`).
  - **Fiber analysis of the `m = 1, 2` sets:**
    - `m = 1` (6-set): fiber sizes `[3, 1, 1, 1]`, `s = 0` load `3 + 4 = 7 / 9`, `s ≠ 0` loads
      `[4, 4, 4] / 9`;
    - `m = 2` (27-set): fiber sizes `[3,3,3, 2×7, 1×4, 0,0]`, `s = 0` load `16 + 22 = 38 / 81`,
      `s ≠ 0` loads `17..28` (avg `22.3 / 81`), all `16` within-fiber `{±d}` differences distinct,
      `0` exact sign-flip relations among fibers of size `≥ 2`.
    - Affine sign-flip ansatz `{t_b, t_b + D_b (1,1,1,1)}` (`|S| = 32` at `m = 2`): annealing
      stalls at `52` collisions (linear `t_b = A b` at `270`).
  - **Concrete open-region reduction (`IsMinimalOpen`, `green31_reduces_to_minimal_open`):**
    reduces `GreenSidon.AbelianStatement` for all `G : Type` to groups with `|G| > 5.625 × 10^11`,
    `|G| > 1250 · exp(G)`, rank `> 11`, exponent not dividing any prime `≤ 10000`, no subquotient
    of index `≤ 10000` with `AbelianStatementWith 1` (in particular `IsExactCore`: `F × F`,
    `(ℤ / 4)^m`), no subquotient of index `≤ 2500` with `AbelianStatementWith (1 / 2)` (in
    particular `IsHalfCore`: `(ℤ / 9)^m`, `ℤ / (p^m - 1) × (ℤ / p)^m`), no subquotient of index
    `≤ 1111` with `AbelianStatementWith (1 / 3)` (in particular `IsThirdCore`:
    `ℤ / (p^m + 1) × (ℤ / p)^m`), and no subquotient of index `≤ 625` with
    `AbelianStatementWith (1 / 4)` (in particular `IsQuarterCore`: `(ℤ / 8)^m × (ℤ / 2)^m`,
    `(ℤ / 9)^m × (ℤ / 3)^(2m)`, `(ℤ / 9)^m × (ℤ / 3)^m × ℤ / (3^m - 1)`, the three
    unconditional genus-2 Jacobian families
    `y² = x⁵ - c`, `y² = x⁵ + a x³ + b x`, char-2 `y² + y = x⁵ + c`, and ordinary char-2
    `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`, and the elliptic
    generalised Jacobian families `GenJacTwo W` and `W.Point × F` with
    `|F| |W.Point| ≤ 4 (|W.Point| - 1)²`).
  - **`3`-part autocorrelation / quadric lift probes (`m = 2`):**
    - `u_v` autocorrelation (`∑ u_v(u_v - 1) ≤ 30`, `e(δ) ≤ 16`): `t = 35` is feasible
      (`{0: 47, 1: 33, 2: 1}`); `t = 36` **is also feasible** (`R = 6`, `hist = {0: 48, 1: 30, 2: 3}`,
      `e(δ ≠ 0)` hist `{15: 26, 16: 54}`), while `R = 0` stalled at excess `4` and `R = 2` at `12` —
      ruling out `u_v` autocorrelation alone as a disproof of `t = 36`. Lifting `b : S → (ℤ / 2)⁴`
      onto a feasible `t = 36, R = 6` profile (`39/40` hyperplanes `(9, 12, 15)`, `1` balanced
      `(12, 12, 12)`, sum-cap excess `0`, `cd(w) ∈ 4..12`) stalled at `best_E = 65` across `1.14M`
      SA steps (`15` restarts), showing the obstruction lies in `4`-term additive relations
      `v₁ + v₂ = v₃ + v₄` rather than pairwise `u_v` or sum-capacity bounds.
    - Quadrics in `𝔽_3^4`: `H0` / `E0` (`|S| = 33`, `e(δ) ∈ {12, 15}`), `H0_nz` / `E0_nz`
      (`|S| = 32`, `e(δ) ∈ {12, 13}`, pair-sum hist `{16: 1, 6: 80}`), `N1` (`|S| = 30`,
      `e(δ) ∈ {9, 12}`, pair-sum hist `{15: 1, 6: 50, 4: 30}`). Lifting `b : S → 𝔽_2^4` stalled at
      `37` collisions (`H0_nz`, `E0_nz`) and `24` (`N1`); greedy lifts hit `23` (`H0_nz`, all `81`).
    - **Hyperplane equality observation:** for every one of the `40` hyperplanes `H ≤ (ℤ/3)^4`
      with coset counts `m_0, m_1, m_2`, `m_0 m_1 + m_1 m_2 + m_2 m_0 ≤ 16 · 27 = 432` — so `t = 36`
      achieves **exact equality** `m = (12, 12, 12)` (`e(δ) = 16` for all `27` `δ ∉ H`) iff
      `û(χ_H) = 0`.
  - **Column autocorrelation & combined variance bounds (`SidonReduction.lean`):**
    for `u_b := #(col S b)` (`A` of exponent dividing `2`, `B[2] = 0`):
    `sum_col_mul_pred_le` (`R := ∑ u_b (u_b - 1) ≤ 2 (|A| - 1)`), `sum_col_mul_shift_le`
    (`∑ u_b u_{b + δ} ≤ |A|` for `δ ≠ 0`), and `sum_fiber_sq_add_sum_col_sq_ge`
    (`|S| (|S| + 1) ≤ (|A| - 1) (|B| - 1) + ∑ |S_a|² + ∑ u_b²`, valid for any `A, B` with
    `B[2] = 0`). At `|S| = √(|A| |B|)` this forces `∑ (|S_a| - |S| / |A|)² + R ≥ |A| - 1`:
    exact at `m = 1` (`[3, 1, 1, 1]`, `R = 0`, `var = 3 = 3`), and at `m = 2, t = 36` forcing
    `∑ |S_a|² + R ≥ 96` (`var_A + var_B ≥ 15`).
  - **New `m = 2` record: `|S| = 28` via `GL(4, 2) × GL(4, 3)` symmetries** (beating the previous
    unconstrained annealing record `27`; verified against `IsBabaiSosSidon`, which allows `2x = 2y`):
    - **5 distinct symmetries all hit `28`:**
      - `ord4 cyc` (cyclic shift on all 4 coords, `[4×6, 2, 1, 1]`): **all 16 fibers nonempty**
        (`[5, 2×8, 1×7]`, `∑ w_a² = 64`), `u_v` hist `[(1, 25), (3, 1)]` (`26` distinct `v`,
        `R = 6`, `e(d ≠ 0) ∈ {4, 8, 9, 10, 12, 15}` with `68/80` values in `{9, 10}`, flat Fourier
        spectrum: `max |1̂_S|² = 36` on `A`, `64` on `B`, `84` mixed), `3`-part coordinate sums
        `[0, 0, 0, 0]`, Hamming weights `[(1, 4), (2, 8), (3, 8), (4, 8)]`;
      - `ord4 cyc` (second witness, `[4×6, 2, 1, 1]`): fibers `[4, 2×9, 1×6]`, `R = 14`;
      - `ord4 cyc+neg1` (`[4×6, 2, 2]`): fibers `[4, 3×4, 2, 1×10]`, `u_v = [(1, 26), (2, 1)]`
        (`27` distinct `v`, `R = 2`);
      - `ord2 × ord2` (`V₄`) and `ord2 × ord2` (`rot2+neg_sw`) (`[4×5, 2×4]`): **both saturate
        `R = 30 = 2 (|A| - 1)`** by placing the perfect `6`-element `B₂`-set
        `U₆ = {1, 2, 4, 6, 8, 9}` in `(ℤ / 2)⁴` (whose `15` pairwise XORs are exactly `1..15`) on a
        single `3`-part `v`, with `22` remaining elements having distinct `3`-parts;
      - `ord3 rot+shear2` (`[3×9, 1]`): all `16` fibers nonempty (`[3×3, 2×6, 1×7]`),
        `u_v = [(1, 10), (2, 9)]` (`19` distinct `v`, `R = 18`).
    - Other symmetries: `ord3 f16+rot3` hit `27`, `ord3 rot+cyc3` hit `27`, `ord5 f16+f81` hit `26`
      (`[5×5, 1]`), `ord2 swap+neg` hit `26`, `ord2 swap` hit `26–27`, `ord6 swap+cyc3` hit `15`,
      `ord8 cyc+neg` hit `6`.
    - ~24,800 unconstrained kick-and-refill iterations from `ord4_cyc_1`, `ord4_cyc_neg1`,
      `ord2x2_V4`, and `ord3_rot_shear2` did not improve beyond `28` (current range: `28 ≤ max ≤ 36`).
    - Exact counting upper bound proved in Lean (`SidonReduction.card_mul_pred_le_prod_expTwo` and
      `card_le_six_pow_of_mixed`): for every `m : ℕ`, any Babai–Sós Sidon set in
      `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)` satisfies `|S| * (|S| - 1) ≤ 36 ^ m + 4 ^ m - 2`, hence
      `|S| ≤ 6 ^ m`.
    - Explicit `m = 2` witness **formalized in Lean**
      (`SidonReduction.exists_isBabaiSosSidon_two_pow_four_prod_three_pow_four_28`): the `ord4 cyc`
      `28`-element set verified via pure kernel `decide` on a `Nat` bitmask checker (no
      `native_decide`; builds in `2.7s`, standard axioms only).
    - **`m = 3` (`(ℤ / 2)⁶ × (ℤ / 3)⁶`, `n = 46656`, `√n = 216`, prior record `105` via `ord7`):**
      - Greedy full-scan symmetry search (Python): `ord6 cyc6` hit `101` (`16×6 + 2 + 2 + 1`),
        `ord6 cyc6+neg2` hit `99` (`16×6 + 2 + 1`), `ord7 g7+g7` hit `99` (`14×7 + 1`),
        `ord21 g21+g7` hit `84` (`21×3 + 7×3`), `ord9 g9+cyc3x2` hit `84`, `ord9 g9+shear3` hit `83`,
        `ord6 S₃` hit `57`, `ord63 g63+g7` hit `21`.
      - Orbit-reduced simulated annealing (Python): `ord21 g21+g7` reached `best_E = 4` at both
        `5×21 = 105` and `5×21 + {0} = 106` (~`1M` steps each); `ord7 g7+g7` reached `best_E = 4` at
        `15×7 = 105` and `best_E = 8` at `16×7 = 112`; `ord6 cyc6` reached `best_E = 9` at
        `18×6 = 108`. (No verified set `≥ 106` yet in pure Python; standalone C++17 runner added at
        `scripts/sidon_m3_sym.cpp` for local execution.)
      - `U₆ × {0} + T` note at `m = 2`: in the `V₄` `28`-set, `T` sits on `22` distinct lines of
        `PG(3, 3)` (`|T| ≤ 40` forced); unconstrained search with `U₆ × {0}` fixed reached only
        `26` (`|T| = 20`) over `1089` restarts, and the `V₄` stabiliser is exact (`4` coord perms).
      - Scaling summary (`m = 1, 2, 3`): `best / √n` is `1.000, 0.778, 0.486`; `best / fib` is
        `1.415, 1.556, 1.375`; `best / n^(1/3)` is `1.817, 2.568, 2.917`; step ratios `m = 1→2` and
        `2→3` are `4.667` and `3.750` (vs `√36 = 6.000`, fibering `4.243`, `n^(1/3)` `3.302`).

### 3. Non-exact-`√n` algebraic relaxation

Green 31 asks only for `0.01 √n`, not `1.00 √n`. Look for constructions of size `K √n` (or `√n`)
with only `O(√n)` colliding quadruples (not `O(n)`), or constant-fraction subsets of known
almost-Sidon sections (such as `W₂(F_q) × F_q²` sections whose bad pairs lie on a small family
of curves/cosets) — checked with `WittTwo.isBabaiSosSidon_sectionFinset_iff`.

### 4. Universal Freiman 2-pullback / embedding

`SidonNoteClock.lean` succeeds for every cyclic group `ℤ / n` because `[0, n)` embeds into
`ℤ / (q² + q + 1)` (`q ≈ √n`). `SidonBox.lean` loses a factor of `2` per cyclic summand because
it halves every factor. The open analogue is whether every finite abelian group `G` of order `n`
admits a constant-fraction subset that Freiman-2-embeds into an algebraic group `H` of order
`O(n)` with a `√|H|`-Sidon set (or whether `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)` rules this out).

### 5. Symmetric `𝔽₂`-bilinear cocycles for `(ℤ / 4) ^ r × (ℤ / 2) ^ (2 (m - r))`

For any `m`-dimensional `𝔽₂`-vector space `V` and symmetric `𝔽₂`-bilinear map `f : V × V → V`,
`TwistedProd f` (`(a, u) + (b, v) = (a + b, u + v + f a b)`) has order `2 ^ (2 m)`, exponent
dividing `4`, and `2 G = {0} × im(a ↦ f a a)` of size `2 ^ r`, giving
`G ≅ (ℤ / 4) ^ r × (ℤ / 2) ^ (2 (m - r))` — interpolating continuously between `W₂(𝔽_{2^m})`
(`r = m`, `f(u, v) = u v`) and `𝔽_{2^m} × 𝔽_{2^m}` (`r = 0`, `f(u, v) = u v² + u² v`).

- **Done (`MusicConjectures/Chords/SidonTwistedTwo.lean`):**
  - `TwistedProd.isBabaiSosSidon_graph_iff`: `{(a, 0) : a ∈ V}` (size `2 ^ m = √|G|`) is a
    Babai–Sós Sidon set iff `∀ u v ∈ V \ {0}, u ≠ v → f u v ≠ 0`.
  - `TwistedProd.norm_eq_one_of_twistedMix_eq_zero`: for the mixed family
    `f(u, v) = (u v + u ^ h v ^ h) + α (u v² + u² v)` on `𝔽_{h²}` (`h = 2 ^ g`), `|2 G| = h`
    (so `G ≅ (ℤ / 4) ^ g × (ℤ / 2) ^ (2 g)`), and any off-diagonal zero `f u (u + s) = 0` forces
    `(1 + α s) ^ (h + 1) = 1` (at most `h` bad differences `s` out of `h² - 1`; Python confirms
    each bad `s` has kernel size `≈ h`, so plain deletion does not beat alteration).
  - `TwistedProd.exists_isBabaiSosSidon_pi_zmod_four_two_prod_two_four`: an explicit exact
    `16 = √256` Babai–Sós Sidon set in `(ℤ / 4)² × (ℤ / 2)⁴` via `f(u, v) = L(u) L(v) + u A(v) +
    A(u) v` on `𝔽₁₆ = 𝔽₂[t] / (t⁴ + t + 1)` with `L(x) = x + x⁴`, `A(x) = 13 x² + 12 x⁴ + 3 x⁸`
    (`31 / 5000` random `A` hit; `0 / 1000` for `m = 6, r = 3`).
- **Next:** test whether a structured algebraic `f(u, v)` (not just `L(u) L(v) + u A(v) + A(u) v`)
  avoids all nonzero off-diagonal zeros for `m = 2 g, r = g` as `g → ∞` — or yields a
  `c · 2 ^ m` subset by deleting a structured low-collision set.
  *(Hit-rate probe: random symmetric `f` on `m = 4` gives `r = 0`: `61.8%` (`Gr(2, 4)` in `ℙ⁵`
  has dim `4 = codim`), `r = 1`: `32.6%`, `r ≥ 2`: `0/3000`. The structured form
  `L(u) L(v) + u A(v) + A(u) v` hits `4/1000` for `m = 4, r = 2` (`L = x + x⁴`), `0/1000` for
  `m = 4, r ∈ {1, 3}`, and `0/500` for `m = 5, r ∈ {1, 4}`. On `L(u) L(v)` with section
  `h(u) = α u^d` on `m = 4` or `α u⁻¹` on `m = 4, 6`, `0` hits were found. On
  `u v + c u^h v^h + α (u v^{2^j} + u^{2^j} v)` (`c^{h+1} = 1`, `r = g`), `0` hits for all
  `1 ≤ j < m` at `m = 4, 6`; `2`-term alternating `α(uv²+u²v) + β(uv⁴+u⁴v)` also gave `0` hits at
  `m = 4, 6`; monomial sections `{(a, β a^d)}` in `TwistedProd (u v + u^h v^h)` gave `0` hits at
  `m = 4, g = 2`; `𝔽_{q²} → 𝔽_q` cocycles `(u v^q + u^q v, Tr(α u v + ∑ β_j (u v^{2^j} + u^{2^j} v)))`
  and `∑ Tr(β_j (u v)^{2^j})` gave `0` hits at `m = 2, 3`; single-term
  `L(u) L(v) + α (u v^{2^j} + u^{2^j} v)` (`L(x) = x + x^{2^{m/2}}`) histogrammed across all `α ≠ 0`
  gives `min_k = 2` (`m = 4, j = 1`), `21` (`m = 6, j = 1`, `both0 = 0`), `87` (`m = 8, j = 2`),
  `104` (`m = 8, j = 1, 3`, `both0 = 0`), scaling like `q / 2` (and `2500` random linearized `A` at
  `m = 6, r = 3` hit `min_bad = 14`, greedy Sidon subset `35 / 64 = 0.547 √n`, vs `31 / 64` for
  `A = 2 x²`).)*
