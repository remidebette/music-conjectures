# Plan toward a general proof of Green's Problem 31 (abelian version)

Companion to [`green31-sidon-open-region.md`](green31-sidon-open-region.md).
Lean bridge: `MusicConjectures/Chords/GreenSidon.lean` (currently 15 cases).

## Goal

Every finite abelian group `G` of order `n` has a Babai–Sós Sidon set `S` with `0.01 √n ≤ |S|`.
This has been open since Babai–Sós (1985). This file records the exact obstructions, the routes
that stall, and the concrete next testbeds.

## The two independent obstructions

By the structure theorem, `G ≅ ∏_p ∏_i ℤ / p ^ e_{p, i}`. A general proof must overcome both:

1. **Missing local building blocks** (single prime `p`):
   - `(ℤ / p²) ^ k` for fixed prime `p ≥ 5` and `k → ∞` (e.g. `(ℤ / 25) ^ k`);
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
  - `char2_ordinary_two_torsion`, `char2_ordinary_genJacTwo_addEquiv`, and
    `exists_isBabaiSosSidon_char2_ordinary`: **every** ordinary curve
    `y² + a₁ x y = x³ + a₂ x² + a₆` (`a₁ ≠ 0`, `a₆ ≠ 0`) over any finite field `𝔽_{2^m}` with
    `|W.Point| = 2 ^ r * M` (`M` odd) automatically has `r ≥ 1` (unique 2-torsion point
    `P₀ = (0, √a₆)` lifting to `2 • ⟨P₀, 0⟩ = ⟨0, -W.a₁⟩ ≠ 0`) and satisfies
    `GenJacTwo W ≃+ B_M × ℤ / 2 ^ (r + 1) × (ℤ / 2) ^ (m - 1)` with a Babai–Sós Sidon set `S`
    satisfying `2 ^ r * M - 1 ≤ 2 · |S|` (verified across 63 ordinary curves over `𝔽₈`, `𝔽₁₆`,
    `𝔽₃₂`).
  - Wired into `GreenSidon.lean` as cases 14 (`GenJacTwo W`) and 15 (`W.Point × F`).
  (Also checked in Python: `W₂(𝔽_{5^m})` Teichmüller lifts `τ(H)` have `≈ 0.119 q²` non-trivial
  collision buckets (`q = 25: 72`, `q = 125: 1860`), and `g(x) = α x²` eliminates all `s = 0`
  collisions (`150 → 72` on `𝔽₂₅`) but no monomial section `α x^d` reduces `s ≠ 0` collisions
  below `72` on `𝔽₂₅`.)
- **Next (instantiating genus 1):** apply `exists_isBabaiSosSidon_char2_ordinary` /
  `abelianStatement_of_surjective_point_prod_field` to explicit curve families (e.g., Waterhouse
  existence across the Hasse interval for `B_M × ℤ / 2 ^ (r + 1) × (ℤ / 2) ^ (m - 1)`,
  supersingular/CM curves `y² = x³ + x` over `𝔽_{p^{2k}}` for `p ≡ 3 (mod 4)`, or odd-char
  anomalous curves giving `ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1) × H`).

### 2. Testbed for mixing two coprime primes: `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`

The sharpest litmus test for Obstruction 2: both factors already have exact `√|G_i|`-Sidon sets
(`F × F`), CRT does not collapse it to a cyclic group, and no single finite field has both
characteristics 2 and 3. A construction of size `c · 6 ^ m` would reveal the mixing mechanism
needed for general `G`.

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
  `h(u) = α u^d` on `m = 4` or `α u⁻¹` on `m = 4, 6`, `0` hits were found.)*
