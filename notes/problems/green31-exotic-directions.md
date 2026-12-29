# Exotic directions for Green's Problem 31, RH/GRH scope, `B₂` codes, and the Hermitian norm-section theorem

Companion to [`green31-sidon-plan.md`](green31-sidon-plan.md),
[`green31-mixing-testbed.md`](green31-mixing-testbed.md),
[`green31-above-cube-root.md`](green31-above-cube-root.md), and
[`green31-sidon-open-region.md`](green31-sidon-open-region.md).

## Summary of new results in this PR

1. **Hermitian norm-section construction (proved in Lean: `MusicConjectures/Chords/SidonHermitian.lean`).**
   For every `t ≥ 1`, the group `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)` (order `n = 2 ^ (16 t)`) has a
   Babai–Sós Sidon set of size `2 ^ (6 t + t / 2)` — exponent **`13 / 32 = 0.40625`** (exact for
   even `t = 2 s`, within `√2` for odd `t`), strictly beating the `2`-torsion subgroup bound
   `n ^ (3 / 8) = n ^ 0.375` by `n ^ (1 / 32)`.
   Script: `scripts/sidon_hermitian_section.py`.
2. **Higher-order Frobenius norm sections tested (`scripts/sidon_frobenius_norm.py`).**
   For `g = x y`, `h = y · y ^ (2 ^ d) + c x · y ^ (2 ^ d)` in `W₂(𝔽_q) × 𝔽_q²`, only the
   order-2 involution `d = a / 2` gives `0` nonzero `x`-ratio collisions (`q = 8, 16, 64`).
3. **Cross-characteristic sign-action ansatzes tested (`scripts/sidon_exotic_probes.py`).**
   In `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`, coupling `a ↦ (-1) ^ Tr(a)` onto `b ↦ b²` and a
   switch `τ(b)` onto `a ↦ a³` breaks the rectangle barrier (`15 → 17` at `m = 2`, cutting bad
   quadruples from `432` to `252`), but stays well below the known symmetric set of `28`.
4. **`GR(25, m)` Teichmüller purification and algebraic slices (`scripts/sidon_exotic_probes.py`).**
   - `m = 2`: **exact** max Sidon subset of the half Teichmüller set `τ(H)` (`13` elements) is
     `10 / 25 = 0.400 √n`; index-2 subgroup (without `0`) is `6` with `0` collisions.
   - `m = 3`: `150`-restart greedy on `τ(H)` gives `38 / 125 = 0.304 √n`; `4th` powers give `16`
     and `trace = 0` gives `13`, both with `0` collisions in `τ(H)`.
5. **3-point orbit statistics & fiber variance bound (`scripts/sidon_3point_test.py`).**
   Computed exact `GL(2m, 2) × GL(2m, 3)`-averaged 2-point and 3-point densities for `m = 1`
   (size `6`) and `m = 2` (size `27`), and verified that the 2-point Delsarte extremal point at
   `t = 6 ^ m` satisfies the 2-part fiber Jensen inequality `b x₂ ≥ 9 ^ m - 6 ^ m` with exact
   Poisson-order variance budget `∑ (f_u - 1.5 ^ m)² ≤ 6 ^ m - 1`.

---

## 1. What the Nov 2026 RH / GRH formalization can and cannot do

Levent Alpöge's Lean-verified proof (Nov 2026) establishes the classical **Riemann Hypothesis**
and the **Generalized Riemann Hypothesis (GRH)** for Dirichlet `L`-functions over `ℚ`.

* **What it does not directly touch:** fixed-characteristic families such as
  `(ℤ / 8) ^ k`, `(ℤ / 4) ^ k × (ℤ / 2) ^ k`, `(ℤ / p²) ^ k`, and
  `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`. The `n ^ (1 / 3)` barrier there is finite-group
  combinatorics, not prime distribution. (Over finite fields, Weil/Deligne RH for curves is
  already unconditional.)
* **Where Dirichlet GRH genuinely helps (`ℤ`-side / embedding route):**
  * **Sharp least primes in APs & effective Chebotarev:** `O(q² log² q)` instead of Linnik's
    `O(q^L)`, tightening bounds when choosing primes `p` or fields `𝔽_q` whose group orders
    (`q ± 1`, `|E(𝔽_q)|`) have prescribed divisors for bounded-index embeddings.
  * **Small nonresidues and primitive roots:** `O(log² p)` bounds for explicit curve/twist
    witnesses.
  * **Multiplicative (prime-logarithm) Sidon sets:** `{pᵢ ≤ √p}` in `𝔽_pˣ` is automatically
    Sidon by unique factorization (`~ 2 √p / log p`); GRH controls equidistribution of small
    primes in cosets/subgroups when passing to quotients of `ℤ / (p - 1)`.
* **Conceptual lesson:** analytic number theory gets past energy barriers via
  **spectral / trace-formula rigidity** (pointwise cancellation), whereas naive `L²` /
  additive-energy deletion stalls at `n ^ (1 / 3)`.

---

## 2. `B₂` codes and coding-theory subfields worth mining

In `(ℤ / 2) ^ k`, sum-free Sidon sets correspond bijectively to binary linear codes of minimum
Hamming distance `d ≥ 5` (Czerwinski–Pott). In odd characteristic `(ℤ / p) ^ k`, Babai–Sós
Sidon is strictly weaker: it only forbids weight-4 codewords of shape `(+1, +1, -1, -1)`.

Three coding-theory areas avoid exact relative-difference-set obstructions:

1. **Ring-linear and mixed-alphabet codes (`ℤ₂^α ℤ₄^β`, `ℤ₂^α ℤ₃^β`, `ℤ₈`-linear).**
   The Hammons–Kumar–Calderbank–Sloane–Solé `ℤ₄`-linear interpretation of Preparata codes uses
   the exact Teichmüller parity-check structure of `SidonWittTwo`. Subcodes and punctured codes
   over `ℤ₈` and `ℤ_{p²}` are not ruled out by Zhou / Pott–Schmidt–Zhou.
2. **Limited-magnitude / asymmetric `B_h` codes** (Buzaglo–Etzion): lattice-based `B_h`
   constructions for bounded-shift flash-memory errors.
3. **Quantum `B_t` / permutation-invariant codes:** convex-geometry / Tverberg's-theorem
   constructions transferring classical `B_t` sets to quantum state spaces.

---

## 3. Exotic directions (catalog for follow-up)

1. **Purifying `B₂[g]` sets** (especially the explicit Teichmüller `B₂[2]` set in
   `GR(25, m)`, where collisions obey `w + w' = v + v' = s ≠ 0` and `w w' + v v' = s²`).
2. **Cross-characteristic coupled APN maps** `S = {(a, f₂(a, b), b, f₃(a, b))}` in
   `(𝔽_{2^m}²) × (𝔽_{3^m}²)`: sign-action switching `f₃ = σ(a) b²` and cyclic-symmetry coupling
   from `gcd(4 ^ m - 1, 9 ^ m - 1)` (`5` at `m = 2`, `7` at `m = 3`).
3. **Conflict-free hypergraph matchings (CFHM) on pre-filtered sets:** a subset of size
   `M = √n` with `E` additive quadruples survives random alteration with size
   `~ n ^ (2 / 3) E ^ (-1 / 3)`. Reaching `n ^ (1 / 2 - ε)` needs only `E ≤ n ^ (1 / 2 + 3 ε)`,
   not `E = 0`.
4. **`C₄`-free bipartite Cayley graphs & Bukh's random algebraic method:** Sidon sets are
   `C₄`-free bipartite Cayley graphs (matching the `√n` Kővári–Sós–Turán ceiling); random
   low-degree polynomial maps are a natural candidate for odd-rank `(ℤ / p) ^ k` (`k ≥ 13`,
   `p → ∞`).
5. **Continuous / non-abelian / `p`-adic ambient lifts:** convex hypersurfaces / lattices
   (useful when exponents are large, blocked by wrap-around for small fixed exponents), and
   Weil restrictions of `1`-dimensional groups / singular curves (explaining why smooth
   genus-2 Jacobians have `p`-rank `≤ 2` and cannot reach `(ℤ / p²) ^ m`).
6. **Stronger upper-bound / disproof tools past the 2-point Delsarte LP:**
   level-3 Lasserre / SoS SDP (Terwilliger algebra on `(x - y, y - z)` with the exact
   3-AP-free constraint `N(d, d) = 0` for `2 d ≠ 0`), slice rank / polynomial method on the
   mixed-characteristic indicator tensor, and entropy / Shearer inequalities coupling the
   2-part and 3-part marginals.

---

## 4. The Hermitian norm-section construction (`n ^ (13 / 32)`)

In `SidonMixing.lean`, `WittTwo.exists_isBabaiSosSidon_normSection` reduces finding a Babai–Sós
Sidon set of size `q |W|` in `WittTwo F × F × F` (`q = h²`, `h = r²`, `r = 2 ^ t`,
`n = q⁴ = r¹⁶`) to finding `W ⊆ F` with no 4 distinct collinear points summing to `0` in
`AG(2, h) = K × K` (`K = 𝔽_h = 𝔽_{r²}`).

Take the Hermitian curve `U = {(u, v) ∈ K × K : u + u ^ r = v ^ (r + 1)}` (`|U| = r³ = h ^ (3 / 2)`):

* On any **non-vertical** `K`-line `u = m v + b`, `(v + m ^ r) ^ (r + 1) = m ^ (r + 1) + b + b ^ r`.
  Every nonzero norm fiber `{w ∈ K : w · τ(w) = c₀}` is a **strict Sidon set** in `(K, +)`
  (raising `w₁ + w₂ = w₃ + w₄` to the `r`-th power gives `w₁⁻¹ + w₂⁻¹ = w₃⁻¹ + w₄⁻¹`, forcing
  `w₁ w₂ = w₃ w₄`). So `U` has **zero** non-vertical bad 4-tuples.
* On any **vertical** line `v = v₀`, `U` is a translate `u₀(v₀) + E` of `E = 𝔽_r`, where an
  explicit trace section is `u₀(v) = v · τ(v) · α / (α + τ α)` for any `α ∈ K \ E`.

Restricting each vertical line to `u₀(v) + A` for any Babai–Sós Sidon set `A ⊆ E` gives
`|W| = r² |A|` and `|S| = r⁶ |A|`. Embedding `𝔽_{2^s} × 𝔽_{2^s}` (`s = ⌊t / 2⌋`) additively into
`E` and taking the cubic Sidon curve `{(x, x³)}` gives `|S| = 2 ^ (6 t + ⌊t / 2⌋)`:

| `t` | `r` | `h` | `q` | `|U|` | `|A|` (greedy / cubic) | `|W|` | `|S| = q |W|` | `log |S| / log n` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 2 | 4 | 16 | 8 | 2 / 1 | 8 | 128 | `0.43750` (`7/16`) |
| 2 | 4 | 16 | 256 | 64 | 3 / 2 | 48 | 12 288 | `0.42453` |
| 3 | 8 | 64 | 4 096 | 512 | 4 / 2 | 256 | 1 048 576 | `0.41667` |

*(For `t = 2`, `48` greedily extends to `50` inside `AG(2, 16)`. The Lean theorem uses the
explicit cubic curve `|A| = 2 ^ ⌊t / 2⌋`, giving `#S ^ 32 = n ^ 13` for all even `t` and
`2 ^ 16 · #S ^ 32 ≥ n ^ 13` for all `t ≥ 1`.)*
