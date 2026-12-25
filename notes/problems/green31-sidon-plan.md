# Plan toward a general proof of Green's Problem 31 (abelian version)

Companion to [`green31-sidon-open-region.md`](green31-sidon-open-region.md).
Lean bridge: `MusicConjectures/Chords/GreenSidon.lean` (currently 13 cases).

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
- **Done (genus 1 framework):** `MusicConjectures/Chords/SidonElliptic.lean` formalises
  `J_{2O}(W)` (`GenJacTwo W ha₁`) for any affine Weierstrass curve `W` with `W.a₁ = 0` over a
  field `F`, proves the chord-slope 2-cocycle `pointSlope_cocycle` directly in `W.CoordinateRing`
  (no `IsDedekindDomain` assumption), constructs the `AddCommGroup` structure of order
  `|F| · |W.Point|`, and proves `exists_isBabaiSosSidon_genJacTwo`: over any finite field `F`, any
  half-set `H ⊆ W.Point \ {0}` embeds via `P ↦ (P, 0)` as a Babai–Sós Sidon set `S` with
  `|W.Point| - 1 ≤ 2 · |S|`.
  (Checked in Python on all 172 nonsingular `y² = x³ + a x + b` curves over `𝔽₅`, `𝔽₇`, `𝔽₁₁`:
  zero Babai–Sós collisions, and non-split extensions with elements of order `p²` whenever
  `p ∣ |E(𝔽_p)|`.)
- **Next (instantiating genus 1):** apply `exists_isBabaiSosSidon_genJacTwo` to explicit curve
  families and wire them into `GreenSidon.lean`:
  - `ℤ / M × (ℤ / p) ^ m` across the Hasse interval when `E(𝔽_q)` is cyclic of order `M` with
    `p ∤ M`;
  - non-split extensions containing elements of order `p²` when `p ∣ |E(𝔽_q)|` (anomalous curves).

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
