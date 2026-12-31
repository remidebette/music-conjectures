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

---

## 5. Follow-up experiments (batch 2)

1. **Strip corollaries in Lean (`SidonHermitian.lean`):**
   - `exists_isBabaiSosSidon_pi_zmod_four_two_of_le` (`b ≤ 8 t`): passing to a coset of index
     `2 ^ (8 t - b)` gives `2 ^ (6 t + ⌊t / 2⌋) ≤ 2 ^ (8 t - b) · #S`.
   - `exists_isBabaiSosSidon_pi_zmod_four_two_of_ge` (`8 t ≤ b`): padding with zeros gives
     `#S = 2 ^ (6 t + ⌊t / 2⌋)`.
   - Together, these strictly beat the `2`-torsion bound `2 ^ ((4 t + b) / 2)` on the entire
     strip **`1.75 a < b < 2.25 a`** (`a = 4 t`). All 7 public theorems in `SidonHermitian.lean`
     depend strictly on `[propext, Classical.choice, Quot.sound]` (`--wfail`, `8.7 s`).
2. **Hermitian & subfield subsets on the two cube-root walls (`scripts/sidon_walls_hermitian.py`):**
   Tested `U` of size `q ^ (3 / 2) = √n` (Hermitian curve `x + x ^ h = y ^ (h + 1)`, `𝔽_h × 𝔽_q`,
   `𝔽_q × 𝔽_h`) in both `W₂(𝔽_q) × 𝔽_q ≅ (ℤ / 4) ^ k × (ℤ / 2) ^ k` and `W₃(𝔽_q) ≅ (ℤ / 8) ^ k`
   at `q = 4, 16, 64` for 8 low-degree sections `g, φ`. Every tested choice converges straight to
   the random additive-energy baseline `E / q³ → 1 / 8 = 0.125`:
   - `W₂ × 𝔽`, Hermitian `g = x y + y³`: `0.062 → 0.104 → 0.1251` (`greedy / q`: `1.50 → 1.81 → 1.92`).
   - `W₃`, Hermitian `φ = x y`: `0.094 → 0.122 → 0.1238` (`greedy / q`: `1.25 → 1.75 → 1.88`).
   - `W₃`, Hermitian `φ = σ(x) y`: `0.062 → 0.114 → 0.1241` (`greedy / q`: `1.50 → 1.81 → 1.98`).
   Negative result: none of these curves yields a power saving in additive energy over random.
3. **Multi-sheet Hermitian & char-3 norm sections (`scripts/sidon_hermitian_followups.py`):**
   - In `AG(2, 16)` (`r = 4`), `U_C = {u + u^r + v^(r+1) ∈ C}` jumps from `0` non-vertical bad
     4-tuples (`|C| = 1`, `|U| = 64`) to `1 920` (`|C| = 2`, `|U| = 128`) and `11 520`
     (`|C| = 3`, `|U| = 192`).
   - In char-3 `W₂(𝔽₉) × 𝔽₉²` (`h = 3`), the cubic Witt carry `-a b (a + b)` breaks the
     norm-section argument: every `c` with `c σ(c) = 1` has `18–45` bad classes with distinct `x`.
4. **Non-quadratic sections `{τ(w) + 5 φ(w)}` in `GR(25, m)` (`scripts/sidon_gr25_sections.py`):**
   - `GR(25, 2)` (`|H| = 13`): all monomials on the full field (`25`) have `≥ 66` bad quadruples;
     on the half set `H`, `c = 3, d = 21` hits `1` bad quadruple, and hill-climbing finds an
     exact Sidon section `φ : H → 𝔽₂₅` of size `13` (`0` bad quadruples).
   - `GR(25, 3)` (`|H| = 63`): monomials stay at `≥ 111` bad quadruples; random `φ` gives `134`,
     and `300`-step hill-climb reduces to `76`.
5. **Exact 3-point `GL(2m, 2) × GL(2m, 3)`-symmetrized SDP (`scripts/sidon_3point_sdp.py`):**
   Enforces `S₃` symmetry on the 30 orbits of `(g, h)`, exact `Q(0, 0) = 1`, all 4 row marginals
   `∑_h Q(g, h) = t Q(g, 0)`, exact 2- and 3-point Sidon caps, all 4 exact 3-AP-free bans
   (`("00","x-x"), ("xx","x-x"), ("x0","x-x"), ("0x","x-x")`), and PSD across all 6 irreducible
   blocks (verified exact on the true `m = 1, t = 6` Sidon set). Result:
   - `m = 1`: `t = 6` feasible (`marg_viol = 5.6e-17`), `t = 7` infeasible (`marg_viol = 0.571`).
   - `m = 2`: `t = 36` feasible (`marg_viol = 1.1e-16`), `t = 37` infeasible (`marg_viol = 0.595`).
   - `m = 3`: `t = 216` feasible (`marg_viol = 2.2e-16`), `t = 217` infeasible (`marg_viol = 0.710`).
   So even the symmetrized 3-point SDP gives **exactly `6 ^ m = √n`** — it sees no obstruction
   from mixing orders `2` and `3`. Any upper-bound proof below `√n` must use 4-point
   (parallelogram) constraints or integrality.

---

## 6. Follow-up experiments (batch 3)

1. **`ℤ₄` / `ℤ₈` multi-sheet & inverse-map probes (`scripts/sidon_coding_wall_probes.py`):**
   - In `W₂(𝔽_q) × 𝔽_q` (`q = 8, 16`), 2-copy Teichmüller sets reach `5` (`q = 8`) and `12`
     (`q = 16`) bad quadruples; multi-sheet `(t, t s, s)` and `(t, s/t, s)` stay near random.
   - In `W₃(𝔽_q) = (ℤ / 8) ^ d`, full inverse/rational sections (`a⁻¹ b`, `(a+b)⁻¹`, `a⁻¹+b⁻¹`,
     `a³ b⁻¹`, `a b² + a² b`, `a³ + b³`) all sit at `E / q⁵ ≈ 0.122–0.154` (random baseline `0.125`).
   - Multi-sheet `S = {(t, s, t s) : t ∈ 𝔽_q, s ∈ S₀}` (`|S| = k q`) scales as
     `E ≈ (1 / 8) k⁴ q` across `q = 8, 16, 32` and `k = 2..8`.
   - **Small constant-factor surprise for `k = 2`, `S₀ = {0, 1}`:** the explicit 2-sheet set
     `{(t, 0, 0)} ∪ {(t, 1, t)}` has **zero `(0, 1, 1, 1)` collisions** at odd `d` (`q = 8, 32`).
     Keeping all `q` points on sheet `0`, `3/8, 10/16, 20/32, 41/64` (`≈ 62.5%`) of sheet `1`
     survive `(0, 0, 0, 1)` collisions, yielding explicit collision-free sets of size
     `11 = 1.375 q` (`q = 8`), `23 = 1.438 q` (`q = 16`), `42 = 1.312 q` (`q = 32`) — and
     `95 = 1.484 q` with `12` collisions at `q = 64` (greedy on full `2 q` reaches `1.500 q` at
     `q = 8, 32`, `1.438 q` at `q = 16`, `1.375 q` at `q = 64`). This is a constant-factor
     improvement over Godsil–Imrich's `1.26 q` at these sizes, **not** an exponent gain above `1/3`.
2. **`AG(2, h)` Buekenhout–Metz curves & `h = 64` greedy (`scripts/sidon_ag2_64.py`):**
   - At `h = 16` (`r = 4`), the 6 curves `u + u^r = v^(r+1) + b v² + (b v²)^r` with zero
     non-vertical bad lines (and `d = 5 = r + 1`) are affine-shear / trivial variants of the
     Hermitian curve `U`; `d = 3, 7, 9` give `192–224` bad non-vertical lines.
   - Unrestricted random greedy in `AG(2, h)` reaches **`46`** at `h = 16` (`15` reps) and
     **`204`** at `h = 64` (`2` reps) — **below** our Lean-proved `SidonHermitian` lower bounds
     of **`48`** (`h = 16`) and **`256`** (`h = 64`).
3. **Fiber-packing autocorrelation & random algebraic `(ℤ / p)³` (`scripts/sidon_fiber_packing.py`):**
   - For the exact `m = 1` size-`6` set, `f = [3, 1, 1, 1]` has perfectly flat autocorrelation
     `∑ f(u) f(u ^ s) = 8 / 9` for all `s ≠ 0` (`s = 0`: `6 / 8`).
   - For the known `m = 2` size-`27` set, `f = [1, 1, 2, 3, 0, 2, 2, 3, 1, 3, 0, 2, 2, 2, 2, 1]`
     has `s = 0`: `32 / 80` and `s ≠ 0`: `min = 34`, `avg = 44.7`, `max = 56 / 81` (distinct sumset
     coverage `17–28 / 81`, avg `27.5%`).
   - In odd-rank `(ℤ / p)³` (`p = 5, 7, 11, 13`, `M = round(p ^ (3 / 2))`), paraboloid,
     `x³ + y²`, and random degree-3 polynomial graphs all sit at `E / rand_exp ≈ 0.8–1.0`.
4. **Cross-references:** added `SidonHermitian` pointers to `green31-mixing-testbed.md` and
   `green31-above-cube-root.md`.

---

## 7. Follow-up round (PR #268 merged at `4decef6d`)

1. **Two-orbit theorems of size `2 · 2 ^ d - 1` (proved in Lean: `MusicConjectures/Chords/SidonTwoOrbits.lean`):**
   On both cube-root wall families (`n = 2 ^ (3 d)`, cube root `2 ^ d`), an explicit two-orbit
   construction achieves **`2 · 2 ^ d - 1`** for every `d ≥ 1` (nearly `2×` the Teichmüller /
   quotient bound `2 ^ d`, and above Godsil–Imrich's `~ 1.26 · 2 ^ d`; constant factor only,
   not an exponent gain):
   - **`(ℤ / 4) ^ d × (ℤ / 2) ^ d`** (`exists_isBabaiSosSidon_pi_zmod_four_prod_two`):
     `{(τ t, 0) : t ∈ F} ∪ {(τ t, t) : t ∈ F \ {0}}` in `WittTwo F × F`.
   - **`(ℤ / 8) ^ d`** (`exists_isBabaiSosSidon_pi_zmod_eight`):
     `{(t, 0, 0) : t ∈ F} ∪ {(t, 0, t ^ 4) : t ∈ F \ {0}}` (`T* ∪ 5 T* ∪ {0}`) in `WittEight F`
     (char-2 Witt vectors of length `3`).
   - Found via `scripts/sidon_z8_cyclic_codes.py` (`T* ∪ (1 + 4 b) T*` and cyclic subgroups
     `⟨(g, 0, 1)⟩` of size `2 (q - 1)` all have `0` collisions at `q = 8, 16, 32`; size `4 (q - 1)`
     subgroups fail with `98, 150, 434` bad quadruples).
2. **Exact odd-`d` algebra for the `W₃(𝔽_{2^d})` 2-sheet set `{(t, 0, 0)} ∪ {(t, 1, t)}`
   (`scripts/sidon_w3_twosheet.py`):**
   - `(0, 1, 1, 1)` reduces to `z² + z = 1` (or `t² + t + 1 = 0`), hence **zero** solutions for
     every odd `d`.
   - `(0, 0, 1, 1)` reduces to `t₃ + t₄ = 1`, killed by restricting sheet `1` to
     `H = {t : Tr(t) = 0}`.
   - `(0, 0, 0, 1)` reduces to `(u / t₄)² + (u / t₄) = 1 + t₄⁻¹` and
     `Tr((1 + t₄(u + t₄)) / u²) = 0`; since `Tr(1) = 1` for odd `d`, `Tr(t₄⁻¹) = 0` kills it
     automatically (`≈ q / 4` elements by Kloosterman sums, `≈ 0.32 q` with the second trace check).
   - Exact totals: `d = 3 → 8` (`1.00 q`), `d = 5 → 42` (`1.3125 q`), `d = 7 → 170` (`1.3281 q`),
     `d = 9 → 674` (`1.3164 q`), `d = 11 → 2 708` (`1.3223 q`), with `d = 3, 5` verified directly
     in `W₃(𝔽_q)` (`0` collisions).
3. **`AG(2, h)` extension from the Hermitian curve (`scripts/sidon_ag2_64_sa.py`):**
   - `h = 16`: `48 → 51` (`+3`).
   - `h = 64`: `256 → 261` (`+5`).
   - Also directly verified `2 q - 1` (`15, 31, 63, 127`) in both `W₃(𝔽_q)` and `W₂(𝔽_q) × 𝔽_q`.

---

## 8. Literature check & environment notes (PR #271 merged at `df8b52c5`)

- **Eberhard & Manners**, *The apparent structure of dense Sidon sets*, Electron. J. Combin. 30(1)
  (2023), [arXiv:2107.05744](https://arxiv.org/abs/2107.05744): conjecturally all dense Sidon sets
  (`~ √n`) arise from finite projective planes; no construction outside projective planes /
  algebraic curves is known.
- **Czerwinski & Pott**, *Sidon sets, sum-free sets and linear codes*, Adv. Math. Commun. (2024),
  [arXiv:2304.07906](https://arxiv.org/abs/2304.07906): bijection between sum-free Sidon sets in
  `𝔽₂ ^ t` and binary linear codes of minimum distance `d ≥ 5`, plus a sharpened Johnson bound
  (Brouwer–Tolhuizen). Note that in a general abelian group `G` of order `n`, the pair-sum set
  `S +̂ S` is strictly disjoint from `2 · S`, giving `t (t - 1) / 2 + |2 · S| ≤ n`, though
  difference counting `t (t - 1) ≤ n - 1 + (|G[2]| - 1)` is already tighter for `m = 1, 2, 3`
  in `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`.
- **`ℤ₄`- / `ℤ₈`-linear codes (Hammons–Kumar–Calderbank–Sloane–Solé 1994 and `ℤ_{2^l}`
  generalizations):** Preparata/Goethals codes live over `GR(4, d)` (or `GR(4, d) × GR(4, d)` for
  Goethals), matching the Teichmüller structure already formalized here. No published
  `ℤ₄`-/`ℤ₈`-linear code family gives an exponent above `1 / 3` inside `(ℤ / 8) ^ k` or
  `(ℤ / 4) ^ k × (ℤ / 2) ^ k`.
- **Tooling note:** this Windows environment has no `gcc`/`g++`/`clang`/`cl`, `z3`, `pysat`,
  `cvxpy`, `scipy`, or `numpy` on `PATH`. Running an exact SAT/ILP or compiled C++ search on
  `(ℤ / 2)⁴ × (ℤ / 3)⁴` (`28 ≤ max ≤ 36`) or `AG(2, 64)` (`261 ≤ max ≤ 724`) needs a machine with
  a C++/SAT toolchain.
- **Updated table:** `green31-above-cube-root.md` now lists the proved `2 · 2 ^ k - 1` two-orbit
  bounds from `SidonTwoOrbits.lean` for both `(ℤ / 8) ^ k` and `(ℤ / 4) ^ k × (ℤ / 2) ^ k`.

---

## 9. Exact optimality in `T × H`, general-`a` Hermitian corollaries, and `U_4` / symmetry probes

1. **Exact optimality of both two-orbit sets & general `T × H` no-go (proved in Lean:
   `MusicConjectures/Chords/SidonTwoOrbits.lean`).**
   - `card_sq_le_of_fiber_sidon_disjoint_diffs`: for any finite elementary abelian `2`-group `H`
     and any `S ⊆ K × H` whose fibers are Babai–Sós Sidon and satisfy cross-fiber difference
     disjointness (`(t₁, v₁) + (t₂, v₂) = (t₁, v₃) + (t₂, v₄)` forces `v₁ = v₃, v₂ = v₄` for
     `t₁ ≠ t₂`), the nonzero fiber pair-sums are pairwise disjoint in `H \ {0}`, giving
     `#S ^ 2 ≤ |K| * (#S + 2 * (|H| - 1))`.
   - `card_le_of_isBabaiSosSidon_wittTwo_teichmuller` and
     `card_le_of_isBabaiSosSidon_wittEight_teichmuller`: setting `|H| = |F|` forces
     **`#S ≤ 2 * |F| - 1`**. So both `2 · 2 ^ d - 1` two-orbit sets are **exact maximums** inside
     `T × F ⊆ WittTwo F × F` and `T + 4 G ⊆ WittEight F`.
   - `card_sq_le_of_isBabaiSosSidon_wittTwo_prod_two_torsion`: for any finite elementary abelian
     `2`-group `H`, any Babai–Sós Sidon set `S ⊆ T × H ⊆ WittTwo F × H` satisfies
     `#S ^ 2 ≤ |F| * (#S + 2 * (|H| - 1))`. At `|H| = |F| ^ 2` (`(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a)`,
     `n = |F| ^ 4`), this caps `T × H` at `~ √2 · n ^ (3 / 8)` — proving that varying the `2 G`
     coordinate (as `SidonHermitian.lean` does to reach `n ^ (13 / 32)`) is strictly necessary.
2. **General-`a` Hermitian corollaries (proved in Lean: `MusicConjectures/Chords/SidonHermitian.lean`).**
   - `exists_isBabaiSosSidon_pi_zmod_four_two_of_any_a_ge` and `_of_any_a_le` remove the `4 ∣ a`
     restriction by padding `a % 4 ≤ 3` zero coordinates in `ℤ / 4`, yielding size
     `2 ^ (6 * (a / 4) + a / 8)` for every `a ≥ 4` (with `8 * (a / 4) ≤ b`, and the coset bound
     for `b ≤ 8 * (a / 4)`).
3. **Irreducible quadratics in `U_4 = 1 + t F_q[t] / (t ^ 4) ≅ (ℤ / 4) ^ k × (ℤ / 2) ^ k`:**
   - For any `b₁ ≠ b₂` in `F_qˣ`, `irred({b₁, b₂}) = {1 + a t + b t² : b ∈ {b₁, b₂}, Tr(b / a²) = 1}`
     has `0` nontrivial collisions (size `q`); likewise `{1 + a t : a ∈ F_q} ∪ irred({1})` has
     `0` nontrivial collisions (size `3 q / 2`, smaller than `SidonTwoOrbits`'s `2 q - 1`).
   - Proof sketch for `0 + irred({1})`: if `P₁ P₂ + P₃ P₄ = d t⁴` with `d = 0`, unique
     factorization in `F_q[t]` settles it; with `d = 1`, `{b₁, b₂} = {1, 1}, {b₃, b₄} = {0, 0}`
     forces `a₁ = a₂ = a₃ = a₄` (a double, allowed), and `{1, 1}` vs `{1, 0}` forces `a₃ = 0`
     (excluded since `1 + t²` is reducible).
   - For `B = F₄*`, `irred(F₄*)` (size `1.5 q`) has `0` collisions at `q = 16`, `12` at `q = 64`,
     and `48` at `q = 256` (all `3` patterns `((x, x), (y, z))`, scaling as `3 q / 16`,
     `E / E_rand = 0.296`). For `B = F₈*` (`q = 64`), `bpe = 1218` hits `E_rand = 1200.5`.
   - For `|B| = 3`, `q = 8, 16` have `0`-collision triples (`{1, 2, 3}`, `{1, 6, 7}`); `q = 32` has
     `min_bpe = 6` (`435` triples checked), `q = 64` has `min_bpe = 8` (`80` triples sampled).
4. **Other probes:**
   - **`W₂(F) × F` over `F × K` (`q = 16, 64`, `r = √q`, `|S| = r³ = √n`):** 25 low-degree `(g, h)`
     sections all land near random (`E / E_rand ≈ 0.8–1.2` at `q = 64`).
   - **`U_4` curves (`q = 16, 64`):** `F × K`, Hermitian curves, `a^(r+1) + b^(r+1) = 1`, norm
     slices, and `b = c a²` all sit near or above random energy (`0.75–14×`); the monomial graphs
     `b = a³`, `b = a² + a`, `b = a⁻¹` have `0` collisions at size `q`.
   - **`m = 2` (`(ℤ / 2)⁴ × (ℤ / 3)⁴`) symmetry scan:** `shift4 (s₂, s₃)` and `(s₂, -s₃)` both
     reach `28`; `ord3 (α₃, cyc₃)` and `frob4 (u², v³)` reach `27`; `ord5 (α₅, β₅^j)` stays at
     `26`; `ord4 (s₂, β₄)` and `ord10` stay at `6`.
   - **`m = 3` (`(ℤ / 2)⁶ × (ℤ / 3)⁶`) `ord7` scan:** all 3 non-inverse powers `(α₇, β₇^j)` reach
     `92` (with `0`, `13 × 7 + 1`) under fast randomized greedy (below the known `105`).

---

## 10. Follow-ups to PRs #273, #275, and #279: `GR(8, 2 t)` norm-one exact cap, `E`-quadrics, and 2-point LP on `(ℤ / 8) ^ k`

1. **Exact upper bound `|S| ≤ r² + r` inside the `GR(8, 2 t)` norm-one subgroup `U` (PR #273):**
   In `R = GR(8, 2 t)` (`r = 2 ^ t`, `q = r²`), `U = {x ∈ R : x σ(x) = 1}` splits into `r + 1`
   cosets modulo `2`, each of the form `u (1 + 2 H)` where
   `H = {z ∈ GR(4, 2 t) : z + σ(z) + 2 z σ(z) = 0}`.
   Writing `z = τ(a) + 2 τ(b)` (`a, b ∈ 𝔽_{r²}`), addition is
   `(a, b) + (c, d) = (a + c, b + d + √(a c))`, so `z ∈ H` iff `a ∈ 𝔽_r` and `b + σ(b) = a + a²`
   (verified for `t = 1, 2, 3`: `|H| = 4, 16, 64`, `r² - r` elements of order `4`, subgroup closure
   exact). Thus `H` is an abelian group of order `r²` with `2`-torsion `H[2] = {(0, b) : b ∈ 𝔽_r}`
   of order `r`.
   - For any Babai–Sós Sidon set `S ⊆ U`, each fiber `V_u = {z ∈ H : u (1 + 2 z) ∈ S}` is a
     Babai–Sós Sidon set in `H` (since `2 · 4 = 0` in `R`).
   - By difference counting in `H`, each nonzero element of `H \ H[2]` occurs at most once as
     `z₁ - z₂` (`z₁ ≠ z₂` in `V_u`), and each nonzero element of `H[2]` occurs at most twice:
     `|V_u| (|V_u| - 1) ≤ (r² - 1) + (r - 1) = r² + r - 2 < (r + 1) r`.
     Hence `|V_u| ≤ r` for every `u`, and **`|S| ≤ (r + 1) r = r² + r` for every `t ≥ 1`**.
   - Thus PR #273's `20` (`t = 2`) and `72` (`t = 3`) are **exact maximums** inside `U` (and `U`
     cannot beat `n ^ (1 / 3)`).
2. **`E`-quadrics in `AG(2, r²) = E⁴` (open case of PR #275):**
   Tested 21 quadric normal forms in `AG(2, 16)` (`r = 4`) and `AG(2, 64)` (`r = 8`), counting
   all bad `K`-lines (4 distinct collinear points summing to `0`) and bad directions:
   - Control `Herm: u + u ^ r = v ^ (r + 1)`: `badDirs = 1`, `badLines = 16 / 272` (`h = 16`),
     `64 / 4160` (`h = 64`).
   - `Ell: N(u) + d N(v) = 1`, `Hyp: u₀ v₁ + u₁ v₀ = 1`, and `Bilin: tr(u τ(v)) = 1`: all have
     exact `badDirs = r + 1` and `badLines = (r + 1)(r² - 1)` (`75` at `h = 16`, `567` at `h = 64`).
   - Non-Hermitian `Q⁻(3, r)` and `Q⁺(3, r)` quadrics (`u₀ u₁ + v₀ v₁ = 1`, `u₀ u₁ + q_d(v) = 1`,
     `u₀ u₁ + N(v) = 1`, `u₀² + u₁ v₀ + d v₁² = 1`, `tr(u v) = 1`, etc.): `badDirs = 11–17`
     (`h = 16`) and `37–65` (`h = 64`), with `maxLine = 7–8` (`h = 16`) and `15–16` (`h = 64`).
   - Conclusion: none of the tested quadrics avoids bad directions (even when hyperbolas occur,
     pairs of lines and parabolas create `≥ r + 1` bad directions).
3. **2-point Delsarte LP on `(ℤ / 8) ^ k` and `(ℤ / 4) ^ k × (ℤ / 2) ^ k`:**
   Setting `N(g) = 2` on `G[2] \ {0}` and `N(g) = 1` on `G \ G[2]` makes every nontrivial
   character sum equal to `t + |G[2]| - 2` (when `χ` is trivial on `G[2]`) or `t - 2` (otherwise),
   both nonnegative for all `t ≥ 2`. Hence the 2-point Delsarte LP yields only the difference-counting
   bound `t (t - 1) ≤ n + |G[2]| - 2` (`8, 23, 64, 181, 512` for `(ℤ / 8) ^ k`, `k = 2..6`;
   `9, 24, 66, 184, 516` for `(ℤ / 4) ^ k × (ℤ / 2) ^ k`, `k = 2..6`). Any upper bound below `√n`
   must go beyond the 2-point LP (as in PR #279's note on Stepanov / rank methods).

---

## 11. Related results in `openai/math` (beyond ERH) and relevance to Green's Problem 31

Summary of the `openai/math` result families (`github.com/openai/math`, raw AI-generated
manuscripts, unrefereed) most closely related to finite abelian groups, additive combinatorics,
and tensor upper bounds (complementing the ERH note in PR #279):

1. **Result Family 379 — *Euclidean tensor geometry and its applications to complexity and
   combinatorics* (Nov–Dec 2026):**
   - Foundational preprint: *"Euclidean geometry in the asymptotic spectrum of tensors"*
     (field-independent Strassen-style spectral "prices" for tensors with indices in real
     Hilbert/Euclidean spaces, with `CAT(0)` / parallelogram-law structure: a shared bit between
     two sites costs their Euclidean distance; among finitely many sites, the normalized mean
     width of their convex hull).
   - Reported applications: matrix multiplication exponent bounds, arithmetic complexity
     separations (`VF ⊂ VBP ⊂ VP ⊂ VNP`), and fixed-petal sunflower bounds.
   - Related finite-abelian Fourier manuscripts:
     - `preprints/Finite-tensor-savings-and-exact-Fourier-circuits-September-25-2026/`
       (exact nonuniform Fourier circuits of size `o(n log n)` via finite tensor savings).
     - *"The logarithmic exponent of finite abelian Fourier transforms"* (`N (log N)^(1/2 + o(1))`
       linear gates).
2. **Result Family 182 — Power savings for difference-free sets (Sep–Oct 2026):**
   - `preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf`
     (answers Green–Sawhney: `|A| ≤ C N ^ (1 - c)` for square-difference-free `A ⊆ {1, …, N}`).
   - `preprints/A-power-saving-for-intersective-polynomial-differences-with-an-exponent-depending-only-on-the-degree-October-5-2026/power-saving-intersective-polynomial-differences.pdf`.
   - `preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/prime-argument-polynomial-differences.pdf`.
3. **Relevance to Green's Problem 31 (honest assessment):**
   - None of these families directly gives a Sidon set of exponent `> 1 / 3` on `(ℤ / 8) ^ k`
     or `(ℤ / 4) ^ k × (ℤ / 2) ^ k`, and none addresses Babai–Sós Sidon sets directly (PR #279).
   - **Where Family 379 genuinely connects (upper-bound direction):** because spectral functionals
     on Strassen's asymptotic spectrum behave nicely under tensor powers, they are naturally
     suited to product groups `G ^ k` — such as `(ℤ / 8) ^ k`, `(ℤ / 4) ^ k × (ℤ / 2) ^ k`,
     and `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)` — when testing whether a disproof below `c √n`
     could exist. (Family 182 deals with *dense* subsets avoiding `x - y ∈ h(ℤ)`, a different
     regime from `√n` Sidon sets.)
   - **Immediate concrete follow-up on the lower-bound side:** PR #281 (`72fd3a33`) discovered
     that under the Babai–Sós notion (allowing `2 a = 2 c`), three orbits of Teichmüller units in
     `GR(8, d)` give `21, 46, 94` (`3 (q - 1)` for `q = 8`, `3 (q - 1) + 1` for `q = 16, 32`),
     improving the constant over `SidonTwoOrbits`'s `2 · 2 ^ d - 1` (still cube root). Checking
     whether that `3`-orbit family holds for all `d` is the cleanest next Lean/algebra target.

## 12. Three orbits + `{0}` of size `3 · 2 ^ d - 2` in `(ℤ / 8) ^ d` for all `d ≥ 8`

Follow-up to §11 and PR #282 (`SidonThreeOrbits.lean`, which proved `3 · (2 ^ d - 1)` for odd `d`
via `T* ∪ 5 T* ∪ 6 T*`).

In `MusicConjectures/Chords/SidonThreeOrbitsAll.lean`, working in the Witt coordinates of
`SidonTwoOrbits.WittEight F` over `F = GaloisField 2 d` (`|F| = q = 2 ^ d`), we form

$$S = \{0\} \cup \{(t, 0, 0) : t \neq 0\} \cup \{(t, 0, b t^4) : t \neq 0\} \cup \{(0, s, \alpha s^2) : s \neq 0\}.$$

1. **Sufficient algebraic conditions (`isBabaiSosSidon_threeOrbitZeroFinset`):** whenever `b, α : F`
   satisfy $\alpha \neq 1$, $\operatorname{Tr}(\alpha) = \operatorname{Tr}(\alpha^{-1}) = \operatorname{Tr}(\alpha b) = 1$,
   $\operatorname{Tr}(b) = 0$, and $y^3 + y \neq (\alpha + b) / (\alpha + 1)^3$ for all $y \in F$,
   the set $S$ is a Babai–Sós Sidon set of cardinality `3 · |F| - 2`.
2. **Existence for all `d ≥ 8` (`exists_params_of_eight_le`,
   `exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_of_eight_le`):** using
   `Cslib.ForMathlib.WeierstrassCurve.hasse_bound` in characteristic `2` on
   - cubic Artin–Schreier curves $Y^2 + C^{-2} Y = X^3 + C^{-2} X$ ($\Delta = C^{-8} \neq 0$,
     giving $\bigl(\sum_y (-1)^{\operatorname{Tr}(C(y^3+y))}\bigr)^2 \le 4 q$), and
   - Kloosterman curves $Y^2 + X Y = X^3 + c X$ ($\Delta = c^2 \neq 0$, giving
     $\bigl(\sum_{v \neq 0} (-1)^{\operatorname{Tr}(c v + v^{-1})}\bigr)^2 \le 4 q$),
   plus the partial-fraction identity showing that a unique root of $y^3 + y = v$ forces
   $\operatorname{Tr}(v^{-1}) = 1 + \operatorname{Tr}(1)$ (`tr2_inv_of_unique_cubic_root`), we get:
   - existence of $\alpha \notin \{0, 1\}$ with $\operatorname{Tr}(\alpha) = \operatorname{Tr}(\alpha^{-1}) = 1$
     (count $\ge (q - 3 - 2\sqrt{q})/4 > 0$),
   - on $T = \{v \neq 0 : \operatorname{Tr}(A v) = 1,\, \operatorname{Tr}(B v) = 0\}$
     ($A = (\alpha+1)^3$, $B = \alpha A$, $|T| = q / 4$), the number of $v \in T$ with no root of
     $y^3 + y = v$ satisfies $24 |T_0| = 24 |T| - 16 |T_1| - 8 |Y| \ge 2 q - 24 \sqrt{q} - 26 > 0$
     for all $q \ge 256$ (`d ≥ 8`).
3. **Result:** for every `d ≥ 8` (both even and odd), `(ℤ / 8) ^ d` contains a Babai–Sós Sidon
   set of size `3 · 2 ^ d - 2 = 3 · (2 ^ d - 1) + 1`, beating `SidonTwoOrbits`'s `2 · 2 ^ d - 1`
   for all `d` and `SidonThreeOrbits`'s `3 · (2 ^ d - 1)` by `+1` while removing the odd-`d`
   restriction.
4. **Small cases (`d = 4, 5, 6, 7`):** Python searches already verified explicit `(α, b)`
   witnesses in `WittEight` for `d = 4` (`q = 16`, size `46`), `d = 5` (`q = 32`, size `94`),
   `d = 6` (`q = 64`, size `190`), and `d = 7` (`q = 128`, size `382`), which can be formalized
   separately as a small follow-up.
5. **Honest scope:** this is a constant-factor gain ($3 n^{1/3} - 2$) over the cube root, not an
   exponent gain. Green's Open Problem 31 remains open.

### Follow-up: `d = 4, 5, 6, 7` formalized (`SidonThreeOrbitsSmall.lean`) and `GR(8, 4)` orbit classification

- **`MusicConjectures/Chords/SidonThreeOrbitsSmall.lean`** formalizes the remaining small cases
  `d = 4, 5, 6, 7` over `AdjoinRoot p` with `p ∈ {X⁴ + X + 1, X⁵ + X² + 1, X⁶ + X + 1, X⁷ + X³ + 1}`
  in `(ZMod 2)[X]`, proving:
  - `exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_four` (`46` elements in `(ℤ / 8) ^ 4`),
  - `exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_five` (`94` elements in `(ℤ / 8) ^ 5`),
  - `exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_six` (`190` elements in `(ℤ / 8) ^ 6`),
  - `exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_seven` (`382` elements in `(ℤ / 8) ^ 7`),
  - unified theorem `exists_isBabaiSosSidon_pi_zmod_eight_three_orbits`: for **every `d ≥ 4`**
    (even or odd), `(ℤ / 8) ^ d` contains a Babai–Sós Sidon set of size `3 * 2 ^ d - 2`.
- Instead of enumerating all `2 ^ d` field elements, `no_cubic_root_of_frob` iterates the Frobenius
  squaring step `frobStep v (a, b, c) = (a ^ 2, c ^ 2 * v, b ^ 2 + c ^ 2)` in `F[X] / (X ^ 3 + X + v)`.
  For all four witnesses we get `ca = 0` and `cc ≠ 0`, reducing `∀ y : F, y ^ 3 + y ≠ v` to a
  single check at `y₀ = (cb + 1) / cc` (with `mulModBits` bridged to `AdjoinRoot`).
- **Complete `GR(8, 4)` orbit scan (Python):** out of all 255 unit orbits and 16 `2 R`-orbits
  containing `T*` (and hence, by unit multiplication, every union containing at least one unit orbit):
  - **0** four-orbit sets exist;
  - **0** three-orbit sets with `c ≠ 0` exist;
  - **0** three-orbit sets of three unit orbits exist;
  - **only 8** three-orbit sets exist: 4 from PR #284's twist (`α = 0`, size `45`, cannot add `0`)
    and 4 from `SidonThreeOrbitsAll` (`α ≠ 0`, size `46` with `{0}`, verified maximal among all
    4,096 elements of `GR(8, 4)`).

## 13. Lifting the norm section to `WittEight`: `Ω(n ^ (2 / 5))` in `(ℤ / 8) ^ a × (ℤ / 2) ^ (2 a)`

`MusicConjectures/Chords/SidonMixing.lean` proves (`WittTwo.fst_eq_zero_of_normSection`) that for
any finite field `F` of characteristic `2` with an involution `σ` and any `c ≠ 1` with
`c * σ c = 1`, every bad pair of the norm section `(x, y) ↦ (⟨x, x y⟩, y, y σ y + c x σ y)` in
`WittTwo F × F × F` forces `x₁ = x₂ = x₃ = x₄`.

**Key observation (`MusicConjectures/Chords/SidonWittEightNorm.lean`):** lifting the first factor
from `WittTwo F` to `WittEight F` (setting the third Witt coordinate `c₂ = 0`) breaks **every**
bad parallelogram with `x ≠ 0` automatically! When `x₁ = x₂ = x₃ = x₄ = x`, the `c₂` equation in
`WittEight F` simplifies to

$$x^2 (y_1 y_2) = x^2 (y_3 y_4),$$

which combined with $y_1 + y_2 = y_3 + y_4$ forces $\{y_1, y_2\} = \{y_3, y_4\}$.

Dropping only `x = 0` gives, with **no restriction on `y` whatsoever**, a Babai–Sós Sidon set of
size `|F| * (|F| - 1)` in `WittEight F × F × F` (order `n = |F| ^ 5`):

1. **Exact family (`exists_isBabaiSosSidon_pi_zmod_eight_two`):** for every `m ≥ 1` (`a = 2 m`),
   `(ℤ / 8) ^ a × (ℤ / 2) ^ (2 a)` contains a Babai–Sós Sidon set of size `2 ^ a * (2 ^ a - 1)`:
   - exponent **`2 / 5 = 0.400`**, strictly beating `n ^ (1 / 3)` (`0.3333`) by `1 / 15` and the
     `2`-torsion bound `|G[2]| ^ (1 / 2) = n ^ (3 / 10)` (`0.300`) by **`1 / 10`**.
2. **Python verification:** `bad = 0` for `𝔽_4` (`12` of `16`), `𝔽_16` (`240` of `256`), and
   `𝔽_64` (`4,032` of `4,096` in a group of order `1,073,741,824`).
3. **Whole strip (`exists_isBabaiSosSidon_pi_zmod_eight_two_of_le`):** embedding
   `(ℤ / 8) ^ (2 m) × (ℤ / 2) ^ (4 m)` inside `(ℤ / 8) ^ a × (ℤ / 2) ^ b` beats both `n ^ (1 / 3)`
   and `|G[2]| ^ (1 / 2)` throughout the entire open strip `1.5 a < b < 3 a`.
4. **Honest scope:** this is a genuine exponent improvement over `1 / 3` on a mixed-exponent
   `2`-group family (`(ℤ / 8) ^ a × (ℤ / 2) ^ b`, `1.5 a < b < 3 a`), still short of `√n` (`0.5`),
   and it does not apply to `(ℤ / 8) ^ a` (`b = 0`) or `(ℤ / 4) ^ a × (ℤ / 2) ^ a` (`b = a`).
   Green's Open Problem 31 remains open.


## 14. Direction #2: `(ℤ / 2) ^ 4 × (ℤ / 3) ^ 4` fiber-degree bounds and symmetry scans

For `G = A × B = (ℤ / 2) ^ 4 × (ℤ / 3) ^ 4` (`n = 1296`, `√n = 36`, known `28 ≤ max ≤ 36`), write a
Babai–Sós Sidon set `S` of size `t` by its `A`-fibers `S_a ⊆ B` (`d_a = |S_a|`), its `B`-fibers
`S_b^{(B)} ⊆ A` (`e_b = |S_b^{(B)}|`), and `U = ⋃_a S_a ⊆ B`.

1. **Exact fiber-degree inequalities (all hold for `IsBabaiSosSidon`, which allows `2 s = 2 t`):**
   - `s = 0` differences in `B \ {0}`: `∑_a d_a (d_a - 1) ≤ 80`.
   - `s = 0` sums avoid `2 U` (since `a₁ + a₁ = 0` and `a₁ ≠ a₂` forces `b₁ + b₂ = 2 b₃`,
     forbidden by `IsBabaiSosSidon`), while `2(a₁, b) = 2(a₂, b)` collapses to `|2 S| = |U|`:
     `∑_a C(d_a, 2) + |U| ≤ 81`. Thus `|U| ≤ 59` at `t = 36`, `|U| ≤ 60` at `t = 35`, `|U| ≤ 62` at `t = 34`.
   - `B`-constant differences `(a + a', 0)` with `a ≠ a'`: `∑_b C(e_b, 2) ≤ 15`.
   - For every `s ∈ A \ {0}`: `k_s := ∑_{{a, a+s}} |S_a ∩ S_{a+s}| ≤ 1` and
     `∑_{{a, a+s}} d_a d_{a+s} ≤ 40 + k_s`, giving `∑ d_a^2 ≥ t^2 - 1230` (`≥ 66` at `t = 36`;
     Cauchy–Schwarz gives `≥ 81`, and `s = 0` gives `≤ 116`).
   - Elementary counting still admits `t = 36` (e.g., `d = (2^12, 3^4)` has `∑ d_a^2 = 84`, `|U| ≤ 57`).
2. **Symmetry scans on `𝔽_16 × 𝔽_81` and coordinate shifts (Python):**
   - Order 2 (`β^40 = -1`): `2`; order 3 (`a_exp = 5`): `23`; order 4 (`β^20`): `6`; order 5
     (`a_exp = 3, b_exp = 16`): `26`; orders 8, 10, 16 acting on `B`: `6` (because `β^(m/2) = -1`
     collapses pairs to `0`).
   - Cyclic `shift4`: `27` (1 below `SidonReduction`'s `28`); `signed shift4 (ord 8)`: `6`;
     `swap 2-blocks (ord 2)`: `25`; `cyclic shift3 (ord 3)`: `24`; `shift2_a × shift3_b (ord 6)`: `13`;
     sign-change single orbit greedy: `6`. None reached `29`.
3. **Small exact control `(ℤ / 2) ^ 2 × (ℤ / 3) ^ 2` (`n = 36`, `√n = 6`):**
   Exhaustive backtracking gives exact max **`6`** under **both** strict Sidon and `IsBabaiSosSidon`
   (allowing `2 s = 2 t`). Witness:
   `[(0,0,0,0), (0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0), (1,1,1,1)]`.
   All `B`-projections are distinct (`e_b ∈ {0, 1}`), and the `A`-fiber sizes are `[3, 1, 1, 1]`.

## 15. Direction #3: Non-orbit ansatze in `WittEight(𝔽_{2^d})` and `WittEight(F) × F`

Testing non-orbit constructions in `WittEight F` (with `s₂ = x₂ + y₂ + x₁ y₁ + x₀ y₀ (x₁ + y₁) + x₀ y₀ (x₀² + y₀²)`)
under true `IsBabaiSosSidon` (allowing `2 s = 2 t`):

1. **Separable fiber obstruction:** any set `S = {(x, y, f(x) + g(y)) : x ∈ X, y ∈ Y}` with
   `|X| ≥ 2` and `|Y| ≥ 2` collides identically on `(x₁, y₁) + (x₂, y₂) = (x₁, y₂) + (x₂, y₁)` in
   all three Witt coordinates.
2. **Two-element fibers `{(x, x^r y, x^k y) : x ∈ 𝔽_16^*, y ∈ {0, 1}}` (`|S| = 30`):**
   Exhaustive check over all `(r, k)` finds `0` zero-bad sets and exactly `1` near-miss (`bad = 1` at
   `(r, k) = (8, 14)`, leaving at most `29`, well below `SidonThreeOrbitsAll`'s `46`).
3. **Four-element fibers `{(x, x^r y, x^k y²) : x ∈ 𝔽_16^*, y ∈ 𝔽_4}` (`|S| = 60`):**
   Exhaustive check over all `(r, k)` hits a sharp wall: minimum `bad = 288` (at `(r, k) = (4, 10)`).
   Separable/cubic terms (`y³`, `x³ + y³`, `x y² + x² y`) are worse (`463–845`).
4. **Attempting to drop the norm coordinate in `SidonWittEightNorm`:**
   In `WittEight F × F` (order `|F|^4`, `|S| = |F| (|F| - 1) ≈ √n`), the ansatz
   `{(⟨x, x y, f(x, y)⟩, y) : x ∈ F^*, y ∈ F}` fails because one `F`-coordinate (`c₂`) cannot
   recover the `x₁ = x₃` rigidity supplied by `y σ y + c x σ y`:
   - `f = 0`: `bad = 3` (`𝔽_4`), `189` (`𝔽_8`), `5265` (`𝔽_16`).
   - All monomials `c x^i y^j`: best `bad = 3` (`𝔽_4`), `133` (`𝔽_8`).
   - All quadratic/cubic forms `a x y + b x² y + d x y² + e x² y²` on `𝔽_4`: `0` zero-bad hits (best `bad = 3`).
   - Norm-like substitutions (`y σ y`, `x σ y`, `y σ y + 3 x σ y`, etc.) on `𝔽_16`: `bad = 4353–11835`.

## 16. Direction #4: Spectral, LP, slice-rank, and tensor barriers for `t = c √n`

Summary of exact barriers explaining why standard spectral, LP, coding, and tensor methods
(including Family 379-style asymptotic rank on `G^k`) do not beat `√n`:

1. **2-point Delsarte / Lovász `ϑ` / Fourier-PSD barrier:**
   On any abelian group `G` of order `n`, `f(0) = t`, `f(x) = t(t - 1)/(n - 1)` (`x ≠ 0`) satisfies
   `f̂(0) = t²`, `f̂(χ) = t(n - t)/(n - 1) > 0` for all `χ ≠ 0`, and `f(x) ≤ 1` iff `t(t - 1) ≤ n - 1`
   (i.e. `t ≤ √n + 1/2`). Allowing `f(x) ≤ 2` on `G[2] \ {0}` only relaxes the feasible set.
   Thus no 2-point Fourier-PSD bound on `S - S` alone can beat `√n + 1/2`.
2. **`S + S` convolution LP barrier:**
   The constant function `r(x) = t² / n` satisfies `0 ≤ r ≤ 2`, `r̂ ≥ 0`, `∑ r = t²` for all
   `t ≤ √(2 n)`. On `G \ 2 G`, the parity restriction `r(x) ∈ {0, 2}` has convex hull `[0, 2]`, so
   it adds nothing to the LP relaxation.
3. **Exact `E = G \ (S - S)` / character-modulus obstructions:**
   For `|S| = t`, `|Ŝ(χ)|² = (t - 1) - Ê(χ)` (`χ ≠ 0`). Obstructions in `(ℤ / p²)^k` (Zhou;
   Pott–Schmidt–Zhou) and mixed-order groups (Blokhuis–Jungnickel–Schmidt) need `|E| = O(√n)` to
   constrain `|Ŝ(χ)|`. At `t = 0.01 √n`, `|E| = (1 - 10⁻⁴) n`, leaving `|Ê(χ)|` unconstrained.
4. **Slice rank / Ellenberg–Gijswijt / Croot–Lev–Pach:**
   In `G = (ℤ / 2)^m × (ℤ / 3)^m` (`n = 6^m`), `3`-AP-freeness holds on each `(ℤ / 3)^m` fiber
   (`c₃ = 2.755105`), giving `|S| ≤ (2 c₃)^m = 5.510209^m = n^0.9525`. Even 4-variable CLP monomial
   counting in `(ℤ / 3)^m` yields `min_{0<t<1} (1 + t + t²) / √t = 2.46264^m = n^0.8203`
   (at `t = (-1 + √13)/6`), far above `√3 = 1.7321`.
5. **Flattening / Strassen asymptotic rank (Family 379 style):**
   For `M_{(a,b),(c,d)} = 1_{a+b=c+d}`, the restriction `M|_{S² × S²}` is a direct sum of `1 × 1`
   and rank-1 `2 × 2` blocks, so `rank_𝔽(M|_{S² × S²}) = |S + S| = t(t + 1)/2` over **every** field
   `𝔽`, while `T_G(x, y, z) = 1_{x+y=z}` is diagonalized by the Fourier transform `ℂ[G] ≅ ℂ^n`
   and has asymptotic rank `n`. Hence `k`-fold tensor powers give only `t(t + 1)/2 ≤ n` (`t ≤ √(2 n)`).
6. **Coding-theory / `B₂` Hamming bound:**
   In `(ℤ / 2)^d`, a Sidon set is equivalent to a codimension-`(d + 1)` binary code of minimum
   distance `≥ 5` (`1 + t + C(t, 2) ≤ 2^(d+1)` ⇒ `t ≤ √(2 n)`). In `(ℤ / p)^d` (`p` odd), Sidon
   forbids only `(+1, +1, -1, -1)` dependencies (weaker than `d_min ≥ 5`).
7. **2-torsion modification to Fourier 4th moment:**
   Under `IsBabaiSosSidon`, letting `m₂` be the number of unordered pairs in `S` differing by
   `G[2] \ {0}`, `E(S) = 2 t² - t + 2 m₂`. In `(ℤ / 2)^a × (ℤ / 3)^b`, `m₂ = ∑_b C(e_b, 2) ≤ 2^a - 1`,
   so `t⁴ / n ≤ 2 t² - t + 2(2^a - 1)`, still tight to `Θ(√n)`.

## 17. Direction #5: Analysis of PR #290's `(ℤ / 4)^k × (ℤ / 2)^k` sets (`8, 20, 42`) and APN-seed `S₀ = {(0, y, y³)}`

In `W₂(F) × F ≃+ (ℤ / 4)^k × (ℤ / 2)^k` (`q = 2^k`, `n = q³`, `√n = q^(3/2)`):

1. **Mod-2 fiber counting allows `√n` (unlike `(ℤ / 4)^k`):**
   Each `c₀`-fiber `S_{c₀}` lies in `{0} × F × F ≅ (ℤ / 2)^(2k)` of size `q²`, giving
   `∑_{c₀} C(d_{c₀}, 2) + |supp(d)| ≤ q²` and `∑_{{c₀, c₀+s}} d_{c₀} d_{c₀+s} ≤ q²` (`s ≠ 0`),
   which permits constant fiber size `D ≈ √(2 q)` (`t ≈ √2 · q^(3/2)`).
2. **Exhaustive orbit & maximality checks:**
   - `SidonTwoOrbits` (`2 q - 1` elements: `7, 15, 31`) is **inclusion-maximal** in the whole group
     `W₂(F) × F` for `k = 2, 3, 4` (zero single elements can be added).
   - For `k = 2`, the unique orbit-union hitting `8` uses weight `w = 0`:
     `[(0,0,0), (0,0,1), (1,0,2), (1,2,3)]` (sizes `[1, 1, 3, 3]`); for `k = 3, 4` no analogous
     `w = 0` pair exists.
   - For `k = 3`, across all `w ∈ {0, …, 6}`, there are `0` three-orbit unions of size `3(q - 1) = 21`
     (nor `3 q - 2 = 22` with `{0}`).
3. **New APN-seed observation (`S₀ = {(0, y, y³) : y ∈ F}` for odd `k`):**
   Inside `H = {0} × F × F ≅ (ℤ / 2)^(2k)`, the Gold APN parabola `S₀ = {(0, y, y³) : y ∈ F}` has
   size `q`, is a Babai–Sós Sidon set (for odd `k`, `y ↦ y³` is a bijection), and its distinct-pair
   sumset `S₀ + S₀` lies **entirely** in the half-space `Tr(x / s³) = 1` (verified for `k = 3`:
   `28 / 28`; `k = 5`: `496 / 496`), missing all of `Tr(x / s³) = 0`.
   - Every single `(a t², b t)` orbit (`q² / q²`: `64` for `k = 3`, `1024` for `k = 5`) is compatible
     with `S₀` (same for `y ↦ y⁻¹`), immediately giving `2 q - 1`.
   - **Greedy extension from `S₀` (Python):** reaches **`20`** for `k = 3` (`8 + 4 × 3`, matching
     PR #290's C++ best, `|S|/q = 2.500`) and **`82`** for `k = 5` (`32 + 50`, beating `2 q - 1 = 63`
     by `+19`, `|S|/q = 2.562`; pure random greedy with 25,000 tries reaches `80`, `2.500`).
   - **Algebraic second-layer tests all fail at `3 q - 2` / `2 q`:**
     - `S₀ ∪ T₁ ∪ T₂` (`T₁ = {(t, 0, 0)}`, all `(r, a, b)`): `0` hits for `k = 3`, `0` hits for `k = 5` (`r = 1` and pure `c₁ = 0`).
     - `S₀ ∪ S₁` with `S₁ = {(1, z, g(z))}` (`g` monomial or polynomial in `z`): `0` hits for `k = 3, 5` (max greedy `|S₁| = 4` in `c₀ = 1` for `k = 3`).
4. **Honest reading of `8, 20, 42, 82`:**
   For `k = 2, 3, 4, 5` (`q = 4, 8, 16, 32`), the ratios `|S| / q` are `2.00, 2.50, 2.625, 2.562`,
   matching pure random greedy (`2.50` at `k = 5`) and the `Θ((n log n)^(1/3))` scale
   (`(ln n)^(1/3) = 1.61, 1.84, 2.03, 2.18`). There is no evidence of a `3 q - 2` algebraic family
   or a `√n` construction from these sets.

## Sources (for §§14–17)

- L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
- J. S. Ellenberg, D. Gijswijt, *On large subsets of `𝔽_q^n` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343.
- E. Croot, V. F. Lev, P. P. Pach, *Progression-free sets in `ℤ_4^n` are exponentially small*,
  Ann. of Math. 185 (2017), 331–337.
- J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, C. Umans, *On cap sets
  and the group-theoretic approach to matrix multiplication*, Discrete Anal. 2017:3.
- Y. Zhou, *`(2^n, 2^n, 2^n, 1)` relative difference sets and their representations*, J. Combin.
  Designs 21 (2013), 563–584; A. Pott, K.-U. Schmidt, Y. Zhou, *Semifields, relative difference
  sets, and bent functions*, Algebraic Curves and Finite Fields (2014).
- A. Blokhuis, D. Jungnickel, B. Schmidt, *Proof of the prime power conjecture for projective planes
  of order `n` with abelian collineation groups of order `n²`*, Proc. Amer. Math. Soc. 130 (2002),
  1473–1476.
- `notes/problems/green31-above-cube-root.md` (PR #290: `scripts/sidon_mixed_orbits.py`,
  `scripts/sidon_babai_sos_mixed.cpp`, counting bounds `9, 24, 66`).

## 18. Follow-up explorations: `(ℤ / 25)^m` closed (`≥ 0.08 √n`), double parabola in `AG(2, h)`, and 3-point SDP barrier

1. **`(ℤ / 25)^m` closed (`p = 5`, PR #299 — `MusicConjectures/Chords/SidonClocksOfTwentyFive.lean`):**
   - In `WittFive F ≃+ (Fin m → ZMod 25)` over `F = 𝔽_{5^m}`, the carry is
     `S₁(x, y) = -x y (x + y)(x² + x y + y²) = -s t (s² - t)` (`s = x + y`, `t = x y`).
   - For a half-set `H ⊆ F` and any nonzero `c : ZMod 5`,
     `S_c = {(x, 0) : x ∈ H, Algebra.trace (ZMod 5) F (x²) = c}` is both **strict** and
     **Babai–Sós** Sidon: `s = 0` is impossible (`0 ∉ S_c`), `t₁ = t₂` gives `{a, b} = {d, e}`,
     and `t₁ + t₂ = s²` implies `a² + b² + d² + e² = 0`, contradicting `Tr = 4 c ≠ 0` in `ZMod 5`.
   - Bijection `(x, y) ↦ (x - y, x + y)` gives exact `5 ∑_c N_c² = q² + 4 q` (`q = 5^m`);
     Cauchy–Schwarz on `c ≠ 0` gives `(5 N₀ - q)² ≤ 16 q`, yielding:
     - `25 * #S ≥ 2 * 5^m` (`≥ 0.08 √n`) for every `m ≥ 1`, and
     - `10 * #S + Nat.sqrt (5^m) + 1 ≥ 5^m` (`(0.1 - o(1)) √n`).
   - Verified `STRICT_SIDON = True` (`bad = 0`) on `m = 1, 2, 3, 4` (`1, 3, 15, 65`).
   - Maximum 4-sum-free subset of `ZMod 5` (with repeats) has size `1`, so `A = {c}` is optimal.
   - `WittFive(F) × F × F` (`(ℤ/25)^m × (ℤ/5)^(2m)`): `(x, y², y, x y)` and `(x, x y, y, y²)`
     have `bad = 0` on `GF(25)` only because `|S_c| = 3` (no cross-`x` pairs); on `GF(125)` (`48`
     cross-`x` pairs in `S_c`), both have collisions.
2. **Other odd primes `(ℤ / p²)^m` (`p = 7, 11`):**
   - For `p = 7`, exact carry identity: `S₁(x, y) = -s t (s² - t)²`.
   - `Tr(x²) = c` is `bad = 0` on `GF(49)` (`3`) and `GF(343)` (`21, 21, 28`), but fails on
     `GF(2401)` (`|S| = 175`, `bad = 19–27`, matching the random prediction `175⁴ / (8 · 2401²) = 20.3`).
   - `Tr(x⁴) = c` (`bad = 32–46`) and `Tr(x⁶) = c` (`bad = 23–37`) likewise fail on `GF(2401)`.
     `(Tr(x²), Tr(x⁴))` gives `36/42` zero-bad pairs with best `|S| = 33` (`33 / 2401 = 0.0137`).
   - Monomial shifts `(x, c x^e)` on `H`: `0` zero-bad hits on `GF(49)` (and `bad = 943` for
     `c x⁷`, `1187–1202` for `c x⁻¹` on `GF(343)`).
   - For `p = 11`, `Tr(x²) = c` on `GF(121)` gives `|S| = 5`, `bad = 0` (small field).
3. **Double parabola in `AG(2, h)` (PR #301 — `MusicConjectures/Chords/SidonMixingParabola.lean`):**
   - Greedy probes for `max |W|` in `AG(2, h)` (no 4 collinear points summing to `0`, counting bound
     `|W|(|W| - 1) ≤ 2 h (h² - 1)`): `h = 4`: `9` (`ub = 11`); `h = 8`: `23` (`ub = 32`);
     `h = 16`: `47` (`ub = 90`, `|W|/h^1.5` drops `1.125 → 1.016 → 0.734`).
   - Exact family `W = {a + a² ω | a ∈ K} ∪ {a + α a² ω | a ∈ K}` (`α ∈ K \ {0, 1}`, `h = 2^m ≥ 4`)
     has `|W| = 2 h - 1` and avoids all bad parallelograms, giving
     `2^(2m) * (2 * 2^m - 1) = 2 n^(3/8) - n^(1/4)` in `(ℤ/4)^(2m) × (ℤ/2)^(4m)` for all `m ≥ 2`.
   - `3`-parabola unions exist at `h = 8` (`9` triples, e.g. `{1, 2, 4}`, `|W| = 22`), but `0` exist
     at `h = 16`.
4. **Odd-`a` / odd-`p` `SidonWittEightNorm` tests:**
   - Char 2: `h(x, y) = y³ + c x² y` gives `bad = 0` at `GF(8)` (`c = 1`) only as a small-field
     accident (`GF(16)` has `min_bad = 270`, `GF(32)` has `bad ≥ 20`).
   - Odd `p = 3`: `WittTwo`'s carry is cubic (`-x y (x + y)`), so `S₁(x₁, x₂) - S₁(x₃, x₄) = -(x₁ + x₂) v₁ w₁`
     depends on `x₁ + x₂`; even in `𝔽_9⁴`, `g = x y + a x²`, `h = y σ y + c x σ y` leaves `5`
     `diff_x` collisions.
5. **`(ℤ / 2)^a × (ℤ / 3)^b` (`b = β a`) pairing exponent table:**
   - `β = 0.50`: `pair 3 → 2` `0.3895`; `β = 0.80`: `pair 2 → 3` `0.3898`; `β = 0.90`: `0.3970`;
     `β = 1.00`: exact optimum `0.3978` at `c = u = β / 3` (`pair 3 → 2` is `0.3467`);
     `β = 1.50`: `0.3827`; `β = 2.00`: pure `𝔽_3` `0.3801`; `β = 3.00`: pure `𝔽_3` `0.4131`.
6. **3-point 3-AP-free SDP barrier:**
   - The PSD matrix `M_{g, h} = #{(a, b, c) ∈ S³ : a - b = g, a - c = h}` with the 3-AP-free zero
     pattern `M_{g, -g} = 0` (`2 g ≠ 0`) admits the symmetric uniform point (`M_{0,0} = t`,
     `M_{0,g} = M_{g,g} = p₂ = t(t-1)/(n-1)`, `M_{g,h} = α = p₂(t-2)/(n-3)` for `h ≠ 0, g, -g`),
     with eigenvalues `p₂ > 0`, `p₂ - 2 α > 0`, and Schur complement `0` on the all-ones vector.
     Strictly PSD-feasible up to `t(t - 1) ≤ n - 1` (`t ≤ √n + 1/2`), verified on
     `n = 36, 64, 512, 1296`.
7. **Status of earlier PRs and Lean items:**
   - Merged on `main`: PR #292 (`SidonClassCount.lean`, exact `3 · 2^k - 2` bound with a full mod-2
     class), PR #295 (swaps/SAT/smooth), PR #296 (larger moves in `(ℤ/8)^4` and a set of `44`
     with order-7 symmetry), Hasse bound in `SidonReduction.lean`, Tau Ceti imports and
     quadratic-twist dichotomy in `SidonGenusTwo.lean`.
   - Open PRs: PR #293 (`SidonWittEightNorm`), PR #297 (these notes), PR #299
     (`SidonClocksOfTwentyFive`), PR #301 (`SidonMixingParabola`).

## Sources (for §18)

- L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
- Y. Zhou (2013); A. Pott, K.-U. Schmidt, Y. Zhou (2014) (nonexistence of exact `√n` relative
  difference sets in `(ℤ / p²)^k`, `p ≥ 5`).
- `MusicConjectures/Chords/SidonClocksOfNine.lean`, `MusicConjectures/Chords/SidonMixing.lean`,
  `MusicConjectures/Chords/SidonClocksOfTwentyFive.lean` (PR #299),
  `MusicConjectures/Chords/SidonMixingParabola.lean` (PR #301).

## 19. `0.12 √n` upgrade for `(ℤ / 25)^m`, `p = 7` / `W₃` probes, `(ℤ / 25)^m × (ℤ / 5)^r` pairing, and `constantterm/gln` check

1. **4-sum-free hyperplane slicing in `(ℤ / 25)^m` (PR #305 — `MusicConjectures/Chords/SidonClocksOfTwentyFiveCone.lean`):**
   - `SidonClocksOfTwentyFive.lean` (PR #299) uses only that `x₁² + x₂² + x₃² + x₄² ≠ 0` (and `0`
     is excluded), not that `Tr(x²)` is constant. Thus any 4-sum-free subset `A ⊆ F \ {0}` works.
   - Strong induction on `#H` (slice along a nonzero coordinate functional `φ`, keep the largest
     of the 4 nonzero fibers `H_c`, recurse on `ker φ ∩ H`) yields a 4-sum-free `A ⊆ H` with
     `4 * #A ≥ #H` for every finite `H ⊆ V \ {0}` in a finite-dimensional `ZMod 5`-vector space.
   - On the `(5^m - 1) / 2` nonzero squares in `𝔽_{5^m}`, this gives:
     - `8 * #S + 1 ≥ 5^m` (`(0.125 - o(1)) √n`) for every `m ≥ 1`, and
     - `25 * #S ≥ 3 * 5^m` (`≥ 0.12 √n`) for every `m ≥ 1` (50% improvement over `0.08`).
   - Propagated to `SidonReduction.lean` (`B = 144`, since `(3 / 25) / √144 = 0.01`, covering
     `(ℤ / 25)^m × (ℤ / 5)^b` for `b ≤ 3`, as `5³ = 125 ≤ 144`).
2. **Pairing `WittFive(F)` with `(ZMod 5)^r` (idea, not yet in Lean):**
   - In `WittFive(F) × (ZMod 5)^r`, take `S = {((x, 0), φ(x²)) : x ∈ half F, φ(x²) ∈ H_r}` where
     `H_r ⊆ (ZMod 5)^r \ {0}` satisfies `H_r ∩ (-H_r) = ∅` (size `(5^r - 1) / 2`).
   - Whenever `t₁ + t₂ = s²`, we get both `φ(a²) + φ(b²) + φ(d²) + φ(e²) = 0` (from the carry) and
     `φ(a²) + φ(b²) = φ(d²) + φ(e²)` (from the `(ZMod 5)^r` coordinate), forcing
     `φ(a²) + φ(b²) = 0`, contradicting `H_r ∩ (-H_r) = ∅` (and `0` plus a 4-sum-free subset of
     `ker φ ∩ H` can also be included).
   - This gives densities `≈ (5^r - 1) / (4 · 5^r) · 5^m`: `0.20 / √5 ≈ 0.0894 √n` (`r = 1`),
     `0.24 / 5 = 0.0480 √n` (`r = 2`), `0.248 / √125 ≈ 0.0222 √n` (`r = 3`, more than 2× Green's
     `0.01`), and `≈ 0.009992 √n` (`r = 4`, just `0.000008` shy of `0.01`).
   - Using `L` = one representative per `𝔽₅ˣ`-line `{x, 2x, 3x, 4x}` (`|L ∪ {0}| = (5^m + 3) / 4`),
     `S = {((x, 0), x²) : x ∈ L ∪ {0}}` is Sidon in `WittFive(F) × F` (since `a² + b² = 0 ⇔ b = ±2 a`).
3. **`p = 7` (`(ℤ / 49)^m`) and `p = 5` (`W₃(𝔽_{5^m})`) follow-up probes:**
   - For `p = 7`, `S₁(x, y) = -s t (s² - t)²`. Writing `u = x y / s²` and `z = u - 3`, the
     depressed cubic is `z³ + 2 z + 5 (mod 7)`, so collisions obey the irreducible conic
     `z₁² + z₁ z₂ + z₂² + 2 = 0` rather than a linear equation like `p = 5`'s `u₁ + u₂ = 1`.
   - Every `cone(x^e)` (`e = 2..6`) collides on `GF(7⁴)` (`bad = 36..119`); affine hyperplane
     `x₃ = 1` (`|S| = 343, bad = 2328`), `cone(x¹)` (`|S| = 400, bad = 2570`), and monomial
     sections `cone(x²) + x^e` (`bad = 36..53`) all collide on `GF(7⁴)`.
   - Multiplicative 6th powers (`d = 6`, `|H| = 2801`) collide on `GF(7⁵)` (`bad = 10`; `bad = 0`
     on `GF(7³)` was sparsity).
   - Greedy Sidon subsets of `half(𝔽_{7^m})`: `19 / 49` (`m = 2`) and `82 / 343` (`m = 3`).
   - For `p = 5` in `W₃(𝔽_{5^m})`, `GR(125, 2)` half-Teichmüller has `12` elements with `bad = 0`,
     confirming pure Teichmüller lifts remain at `|T| = q = n^(1/3)`.
4. **Check of [`constantterm/gln`](https://github.com/constantterm/gln) (Lean `v4.34.1`, ~1.24 GB, ~129k files):**
   - Nothing in code search directly addresses Sidon / `B₂` / Babai–Sós / relative difference sets,
     so it does not help directly with the open families (`(ℤ / 49)^m`, `(ℤ / 8)^m`, mixing).
   - Small `ForMathlib/` files worth noting as potential ports (since `v4.34.1 ≠ v4.37.0` and the
     repo is far too large to import directly):
     - `ForMathlib/NumberTheory/PrimeNumberTheorem/Theorems.lean` (PNT: `psi_div_tendsto_one`,
       `theta_div_tendsto_one`, `primeCounting_mul_log_div_tendsto_one`) — already suffices to
       replace Bertrand's postulate in `SidonBox.lean` and `SidonNoteClock.lean` (`4 → 1 + ε`,
       `8 → 2 + ε`, moving the finite cutoffs from 11 factors / `1250 · e` to ~13 / `5000 · e`,
       without closing the infinite open region).
     - `ForMathlib/WittVector/SecondCoeff.lean` (general length-2 Witt carry `WittVector.carry p a b`
       for all primes `p`).
     - `ForMathlib/Combinatorics/CardBound.lean` (`Set.CardLE`, `MvPolynomial.cardLE_of_grid_subset`),
       `ForMathlib/Arithmetic/DivisorBound.lean`, and `ForMathlib/FieldTheory/FiniteNormTrace.lean`.
   - **Verification caveat:** the repo is an anonymous December 2026 drop claiming RH/GRH/Langlands
     reciprocity (`GaussianModel/Foundations/RiemannHypothesisAndCodes.lean`,
     `Results/Clauses/LFunctions/GrandRiemannHypothesis/Main.lean`) still undergoing independent
     compilation checks and human auditing of definitions (`Challenge.lean`). Do not import or cite
     its RH/GRH claims as verified theorems in `music-conjectures`.
5. **PR status:** PR #293, #299, #301, #303, #304, #305 are all squash-merged into `main`.

## Sources (for §19)

- `MusicConjectures/Chords/SidonClocksOfTwentyFiveCone.lean` (PR #305).
- `MusicConjectures/Chords/SidonReduction.lean` (PR #304).
- [`constantterm/gln`](https://github.com/constantterm/gln) (`ForMathlib/NumberTheory/PrimeNumberTheorem/Theorems.lean`,
  `ForMathlib/WittVector/SecondCoeff.lean`, `ForMathlib/Combinatorics/CardBound.lean`).

## 20. Structure of PR #307's `936` set in `(ℤ / 8)^8` and the `((k + 3) / 3)(2^k - 1) + 1` ansatz

In `GR(8, k)` (`k` even, `3 ∣ (2^k - 1)`, `C = ⟨ξ³⟩` of size `(2^k - 1) / 3`), PR #307 found the
`936`-element set (`11 · 85 + 1`, `3.66 · 2^8`) for `k = 8` (`f = x^8 + x^4 + x^3 + x^2 + 1`):

```
S(a, b) = {0} ∪ 2 (T* \ C) ∪ 5 C ∪ ⋃_{i=0..k-1} σ^i (ξ C (1 + 2 ξ^a + 4 ξ^b))
```

with `(a, b) = (127, 186)`. Independent Python checks:

1. **Strict Sidon:** `S(127, 186)` at `k = 8` is **strictly** Sidon (`bad = 0, bad_strict = 0`,
   size `936`).
2. **Mod-4 and `5 = 1 + 4` duality:**
   - All `936` elements are distinct modulo `4`.
   - `a = 127 = 2^7 - 1 ≡ -2⁻¹ (mod 255)`, so `ξ (1 + 2 ξ^127) ≡ ξ + 2 ξ^{1/2} (mod 4)`. In
     `WittEight` coordinates `(x₀, x₁, x₂)`, the `8` orbits `s_i = σ^i(ξ C u)` are
     `{(t, α_i t², β_i t⁴) : t ∈ ξ^{2^i} C}` with `α_i = ξ^{-2^i}` (`Tr(ξ^127) = 0`,
     `Tr(ξ^186) = 1`, `1 + 186 = 187 = 11 · 17` so `ξ · ξ^186 ∈ 𝔽₁₆ˣ`).
   - Across all `255` values of `b` with `a = 127` and `5 C`, **`b = 186` is unique**.
   - Multiplying by `5 = 1 + 4` swaps `5 C ↔ 1 C` and sends `ξ^b ↦ ξ^b + 1`. In `𝔽₂₅₆`,
     `ξ^186 + 1 = ξ^61`, and scanning all `255` values of `b` with `1 C` and `a = 127` finds the
     unique hit `b = 61`.
3. **Trace hyperplane at `2 t + 4 y`:**
   - At `2 · 1 (mod 4)`: `56` pairs hit `2 · 1 + 4 y` (`55` from `2(T*\C) + 2(T*\C)`, `1` from
     `5 C + 5 C`), all `56` distinct mod `8` and all with `Tr(y) = 0`.
   - At `2 · ξ (mod 4)`: `68` pairs hit `2 · ξ + 4 y` (`1` from `0 + 2 ξ`, `57` from
     `2(T*\C) + 2(T*\C)`, `10` from `s_i + s_j`: 4 doubles `s₀+s₀, s₂+s₂, s₄+s₄, s₆+s₆` and 6
     cross-pairs `s₀+s₂, s₀+s₆, s₁+s₅, s₂+s₄, s₃+s₇, s₄+s₆`), all `68` distinct mod `8` and all
     with `Tr(y / ξ) = 0`.
   - Reason: for any `a, b ∈ T*` with `a + b = t`, `2 a + 2 b = 2 t + 4 √(a b)` has
     `Tr(√(a b) / t) = Tr((a / t)(1 + a / t)) = 0` automatically; `0 + 2 t` and `5 + 5` give
     `y = 0`; and `s_i + s_i` gives `y / t = ξ^127` with `Tr(ξ^127) = 0`. Thus the entire
     `2^(k-1)`-element half-space `Tr(y / t) = 1` at `2 t (mod 4)` is untouched by `S + S`.
4. **Analogous sets at `k = 4, 6, 10`:**
   - `k = 4` (`f = x⁴ + x + 1`, `7 · 5 + 1 = 36`): `0` hits across all `(a, b) ∈ [0, 14]²`.
   - `k = 6` (`f = x⁶ + x + 1`, `9 · 21 + 1 = 190`): **4** hits across all `13 × 63 = 819`
     Frobenius-representative pairs `(a, b)` with `5 C`: `(7, 54)` (`Tr(y/ξ) = 0` split on `17`
     pairs), `(11, 7)`, `(23, 36)`, `(23, 45)` (`Tr(y) = 0` split on `16` pairs). Smaller than the
     best known `218` (PR #306).
   - `k = 10` (`f = x¹⁰ + x³ + 1`, `13 · 341 + 1 = 4434`): `0` hits for `a = 511 = 2^9 - 1` across
     `130` tested values of `b` (`b < 100` or `33 ∣ (b + 1)`). Since `k = 6` succeeded at
     `a = 7, 11, 23` rather than `31 = 2^5 - 1`, `a = 511` alone does not rule out `k = 10`.
5. **Merged PR status:** PRs #293, #298, #299, #301, #302, #303, #304, #305, #306, #307, #308,
   #309 are all squash-merged into `main`.

## Sources (for §20)

- PR #306 (`notes/problems/green31-above-cube-root.md`: `218` in `(ℤ / 8)^6`, `395` in `(ℤ / 8)^7`).
- PR #307 (`notes/problems/green31-above-cube-root.md`: `936` in `(ℤ / 8)^8`, `28` in `(ℤ / 2)^4 × (ℤ / 3)^4`).
- `MusicConjectures/Chords/SidonThreeOrbitsAll.lean` (PR #285).

## 21. Langlands program assessment, the `2 g`-rank bound, and geometric follow-up checks

1. **Why global Langlands / RH / Ramanujan bounds are mostly orthogonal:**
   - The open families in `GreenSidon.lean` (now 17 cases after PR #314) are mostly **bounded
     exponent, growing rank** (`(ℤ / p²) ^ k` for `p ≥ 7`, `(ℤ / 8) ^ k`,
     `(ℤ / 4) ^ a × (ℤ / 2) ^ b`, `(ℤ / 9) ^ a × (ℤ / 3) ^ b`,
     `(ℤ / 25) ^ m × (ℤ / 5) ^ b` for `b ≥ 4`, `(ℤ / 2) ^ a × (ℤ / 3) ^ b`), plus
     `(ℤ / p) ^ k` for odd `k ≥ 13`, `p → ∞`.
   - **Prime distribution (RH / GRH):** even RH only replaces Bertrand's postulate
     (`√N ≤ q ≤ 2 √N`) with a short-interval prime gap — which PNT already gives asymptotically
     without RH or Langlands. In `notes/problems/green31-sidon-open-region.md`, this only turns
     `4 → 1 + ε` and `8 → 2 + ε` (moving the cutoffs from 11 cyclic factors / `1250 · e` to
     ~13 / `5000 · e`); the factor-of-`2` loss per cyclic factor remains.
   - **Spectral / Ramanujan cancellation:** square-root cancellation (`|1̂_A(χ)| ≤ K n^(1/4)` for
     `χ ≠ 1`, or optimal `2 √(d - 1)` eigenvalues for Ramanujan Cayley graphs via
     Jacquet–Langlands) leaves additive energy `E(A) = Θ(n) = Θ(|A|²)` when `|A| ≈ √n`. Random
     alteration drops back to `n^(1/3)`. Spectral purity bounds collisions and builds expanders,
     but cannot by itself eliminate all collisions at size `c √n`.

2. **What parts of the Langlands ecosystem *could* help (and their exact scope):**
   - **Function-field geometry (`Sym²(X) ⤏ A`, Honda–Tate, Katz–Sarnak):** every non-elementary
     `√n` construction we have embeds a half-dimensional variety `X` into an algebraic group `A`
     so `(x, y) ↦ x + y` is generically 2-to-1 (genus 0: `F × F`, tori; genus 1: `W.Point × F`,
     `GenJacTwo W`; genus 2: `ClassGroup(y² = f)` / `y² + h y = f`). Honda–Tate theory classifies
     the abelian group structures `A(𝔽_q)` of abelian varieties over `𝔽_q`, and Katz–Sarnak /
     Sato–Tate controls their Frobenius distributions in families.
   - **`ℓ`-adic sheaves and Deligne / Katz exponential-sum bounds:** generalizes the Hasse-bound
     curve counts used in `SidonThreeOrbitsAll.lean` (Kloosterman and cubic Artin–Schreier
     curves) to higher-genus / higher-dimensional families, and gives upper bounds on candidate
     ansätze (still subject to the Fourier-flatness barrier for forcing zero collisions).
   - **Theta lifts / orthogonal & symplectic groups:** useful for lattices, sphere packings, and
     `B₂`-code/metric reformulations, though no known construction converts them into a `0.01 √n`
     Sidon set in a fixed-exponent abelian group.

3. **Key structural constraint (`2 g`-cyclic-factor bound):**
   - For any abelian variety `A` of dimension `g` over `𝔽_q`, `A[ℓ](𝔽̄_q) ≅ (ℤ / ℓ) ^ (2 g)` for
     every prime `ℓ ≠ p`, and the `p`-rank is at most `g`. Hence `A(𝔽_q)` is a product of **at
     most `2 g` cyclic groups**.
   - For **`g ≤ 5`**, `2 g ≤ 10 ≤ 11`, so **every** `A(𝔽_q)` is already covered by Case 3
     (`k ≤ 11`) of `GreenSidon.lean` (though genus-2 Jacobians remain useful for their `c ≈ 1/2`
     constant without Bertrand loss).
   - To escape Case 3 geometrically, a construction must use **either** an additive/unipotent
     factor `𝔾_a` (generalized Jacobians with cusps / higher-order moduli, as in `GenJacTwo W`
     and `W.Point × F`) **or** an abelian variety of dimension **`g ≥ 6`** (requiring a
     `≥ 3`-dimensional subvariety `X ⊆ A` with `Sym²(X) ⤏ A`).

4. **Concrete follow-up checks:**
   - **Abel–Prym on a bielliptic genus-3 curve `C → E` (`dim Prym = 2`):**
     - If `C` is hyperelliptic (`y² = f(x²)`, `τ(x, y) = (-x, y)`), `Prym(C / E)` is isogenous to
       the genus-2 Jacobian of `u² = t f(t)` (already known).
     - If `C` is a smooth plane quartic with involution `τ` (`[x : y : z] ↦ [-x : y : z]`), any
       line `L` meeting `C` in four points `{P₁, P₂, P₃, P₄}` gives
       `P₁ + P₂ + P₃ + P₄ ~ K_C ~ τ(P₁) + τ(P₂) + τ(P₃) + τ(P₄)`, forcing
       `[P₁ - τ(P₁)] + [P₂ - τ(P₂)] = [τ(P₃) - P₃] + [τ(P₄) - P₄]` in `Prym(C / E)`. Thus the
       Abel–Prym map `P ↦ [P - τ(P)]` is generically 2-to-1 on pairs rather than Sidon.
   - **Nodal generalized Jacobians `J_{[P₁]+[P₂]}(E)` (`0 → 𝔽_qˣ → J_m(E) → E(𝔽_q) → 0`):**
     order `(q - 1) · |E(𝔽_q)| ≈ q²`, and `E(𝔽_q) \ {P₁, P₂}` embeds as a Sidon set of size
     `≈ q`, but `J_m(E)` has at most `3` cyclic factors (already covered by Case 3). Only
     cuspidal/higher-order moduli (`𝔾_a`) escape `k ≤ 11`.
   - **Surface maps `S = {((x, g(x, y)), y, h(x, y))}` in `W₂(F) × F × F` (`(ℤ/4)^m × (ℤ/2)^(2m)`, `|S| = q² = √n`):**
     - `(y³, x y)`: `bad = 224` on `GF(8)` (`56` allowed Babai–Sós doubles `2(x, y) = 2(x, 0)` +
       `168` genuine `diff_x` collisions, e.g. `(1, 0) + (2, 4) = (0, 5) + (3, 1)`), and
       `bad = 1920` (`240 + 1680`) on `GF(16)`.
     - `(x y, y³)`, `(y³, x y + y³)`, `(y³, x² y)`, `(y³, x y²)`, `(y⁵, x y)`, `(x y², y³)`,
       `(x² y, y³)` all have `bad = 344..1008` on `GF(8)` and `6512..16320` on `GF(16)`.
     - Parameter sweeps `(y³ + c x² y, x y + d y³)`, `(y³ + c x³, x y + d x³)` (`0` zero-bad hits
       on `GF(8)`), and `(y³ + c x y, x y² + e y³)` (`min_bad = 320` at `(0, 1)`).
   - **`p = 7, 11, 13` Witt carry & `GF(7⁴)` greedy scaling:**
     - `carry(x, 1 - x)` equals `-u (1 - u)` (`p = 5`) and `-u (1 - u)²` (`p = 7`), but `p = 11`
       and `p = 13` do not follow `-u (1 - u) ^ ((p - 3) / 2)`.
     - Greedy Sidon subset of `half(𝔽_{7^4})` in `WittSeven`: `298 / 2401 = 0.1241 q` (down from
       `0.3878 q` at `m = 2`, `0.2391 q` at `m = 3`), tracking `1.66 · n^(1/3)` (vs.
       `1.67 · n^(1/3)` at `m = 3`).
5. **Status:** PR #314 is squash-merged into `main`; `GreenSidon.abelianStatement_of` now has **17 cases** (adding `(ℤ / 25) ^ m` with index `≤ 144` and `(ℤ / 25) ^ m × (ℤ / 5) ^ 3` with index `≤ 4`).

## Sources (for §21)

- N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Ann. of Math. Stud. 116 (1988).
- J. Tate, *Endomorphisms of abelian varieties over finite fields* (1966); T. Honda (1968).
- J.-P. Serre, *Algebraic Groups and Class Fields*, Ch. V (generalized Jacobians).
- PR #314 (`MusicConjectures/Chords/GreenSidon.lean`, 17 cases).

## 22. Ceiling for `(ℤ / 25)^m × (ℤ / 5)^4`, `(ℤ / 2)^4 × (ℤ / 3)^4` fiber/symmetry checks, and `(ℤ / 8)^9..10` update

1. **Exact ceiling of `((x, 0), φ(x²))` in `(ℤ / 25)^m × (ℤ / 5)^4`:**
   - For any `ZMod 5`-linear map `φ : F →ₗ[ZMod 5] (ZMod 5)^4` and any `H₄ ⊆ (ZMod 5)^4 \ {0}`
     with `H₄ ∩ (-H₄) = ∅`, we have `|H₄| ≤ (5⁴ - 1) / 2 = 312`.
   - Thus `S₁ = {((x, 0), φ(x²)) : x ∈ half F, φ(x²) ∈ H₄}` has expected size
     `(312 / 1250) · 5^m = 0.2496 · 5^m`, and a 4-sum-free subset `A₀ ⊆ ker φ ∩ half F` adds at
     most `(1 / 4) / 1250 · 5^m = 0.0002 · 5^m`.
   - Total ceiling is **`(312 + 0.25) / 1250 = 0.2498 · 5^m = 0.009992 √n`**, short of
     `0.25 · 5^m = 0.01 √n` by `0.0002 · 5^m`.
   - Chernoff/binomial tail check over the `5^(4 m)` linear maps `φ` shows random fluctuation
     clears `0.25 · 5^m` up to `m ≤ 11` (`S₁` alone) and `m ≤ 12` (`S₁ ∪ A₀`), not as `m → ∞`.
     Crossing `0.01` for all `m` via this route requires density `1 / 2` (rather than `1 / 4`)
     inside `ker φ ∩ half F` in `WittFive(F)`.

2. **`(ℤ / 2)^4 × (ℤ / 3)^4` (`n = 1296`, `28 ≤ max ≤ 36`) fiber & symmetry checks:**
   - **Fiber inequalities** (`d_a = |S_a|` over `a ∈ (ℤ / 2)^4`, `m_s = ∑_a d_a d_{a+s}`,
     `o_s ∈ {0, 1}` counting overlaps `b ∈ S_a ∩ S_{a+s}`):
     - `m₀ - t ≤ 80`, `m_s ≤ 80 + 2 o_s` (`s ≠ 0`), `∑_{s ≠ 0} o_s ≤ 15`, and
       `(m₀ - t) / 2 ≤ 81 - U` where `U = |⋃_a S_a| ≥ t - ∑ o_s`.
     - Combining gives `t(t - 1) ≤ 6^k + 2^k - 2` — identical to the plain Babai–Sós counting
       bound (`ub = 3, 6, 15, 36` for `k = 1, 2, 3, 4`). Adding the `S + S` double constraint does
       not tighten `ub` below `36` at `k = 4`.
   - **Exact analysis of PR #307's `28`-set:**
     - Valid Babai–Sós, **not** strict (`22` distinct doubles out of `28`).
     - Linear symmetry group is exactly `ℤ / 4` (cyclic shift of the 4 digits; no sign flip, no
       reversal). Cyclic orbits have sizes `[1, 1, 2, 4, 4, 4, 4, 4, 4]` with fixed points
       `(2, 2, 2, 2)`, `(3, 3, 3, 3)` and size-2 orbit `{(3, 0, 3, 0), (0, 3, 0, 3)}`.
     - Fiber sizes: `d_a = [5, 2×8, 1×7]` (`m₀ = 64`, `m₀ - t = 36`, `m_s ∈ [44, 52]`,
       `∑ o_s = 7`, `|⋃ S_a| = 22`).
     - `2`-part Fourier coefficients `f_α = ∑_a (-1)^⟨α, a⟩ d_a` (`α ≠ 0`):
       `[-6×4, -2×4, 0×2, 4×5]`.
   - **Symmetry & local searches (Python):**
     - Orbit-union greedy across `D_4` (`17`), `negacyc` (`6`), `cyc3` (`24`), `swap2` (`25`),
       `cyc + neg2` (`6`), `rot2 + neg2` (`6`), `cyc + sw_neg` (`14`), `cyclic` (`27`).
     - `28`-set is inclusion-maximal (`0` direct extensions); `15,552` free (non-symmetric)
       `1..3`-out / greedy-in moves starting from `28` reached `best = 28`.
     - Random greedy baseline in `(ℤ / 2)^k × (ℤ / 3)^k`: `k = 2 → 6` (300 trials, `ub = 6`),
       `k = 3 → 13` (100 trials, `ub = 15`), `k = 4 → 24` (20 trials, `ub = 36`).

3. **Other recent results on `main`:**
   - PR #323 is squash-merged: `SidonReduction.IsMinimalOpen` now excludes `IsTwentyFiveCore`
     (`3 / 25`, index `≤ 144`) and `IsTwentyFiveProdCubeCore` (`0.02`, index `≤ 4`), matching all
     **17 cases** of `GreenSidon.abelianStatement_of`.
   - `notes/problems/green31-above-cube-root.md` records **`2045`** in `(ℤ / 8)^9` and
     **`3814`** in `(ℤ / 8)^10`; across `k = 6..10`, ratios `|S| / (2^k · k^(1/3))` are
     `1.87, 1.61, 1.83, 1.92, 1.73`, tracking `(n log n)^(1/3)` with no exponent gain.

## Sources (for §22)

- PR #323 (`MusicConjectures/Chords/SidonReduction.lean`).
- `notes/problems/green31-above-cube-root.md` (`2045` in `(ℤ / 8)^9`, `3814` in `(ℤ / 8)^10`).

## 23. Closing the `WittFive` track: `ker φ ∩ half F` scaling and cone extensions

To test whether the missing `0.0002 · 5^m` for `(ℤ / 25)^m × (ℤ / 5)^4` (`0.009992 √n` vs.
`0.01 √n` in §22) can be recovered inside `K₀ = {x ∈ half F \ {0} : φ(x²) = 0}`:

1. **Nonzero carry `((x, y_x), 0)` on `S₀` breaks cross-collision immunity:**
   - With `y = 0` on both `S₁` and `S₀`, every cross-pair collision `p₁ + p₂ = p₃ + p₄` with
     `p₁, p₃ ∈ S₀`, `p₂, p₄ ∈ S₁` gives `φ(x₂²) = φ(x₄²)` and `φ(x₂²) + φ(x₄²) = 0`, forcing
     `2 φ(x₂²) = 0` (impossible).
   - Once `y_x ≠ 0` on `S₀`, the carry equation becomes
     `carry(x₁, x₂) + y₁ = carry(x₃, x₄) + y₃`, so `y₁ - y₃` can cancel
     `carry(x₃, x₄) - carry(x₁, x₂)` and create cross-collisions.

2. **`y = 0` collision scaling inside `K₀ = ker φ ∩ half F` (codimension `d`):**
   - For a collision `a + b = d + e` with `a² + b² + d² + e² = 0` in `K₀`, once `a, b, d ∈ K₀`,
     `e² = -(a² + b² + d²)` is automatically in `ker φ`, giving the random collision prediction
     `pred = |K₀|⁴ / (8 · q² / 5^d)`.
   - Exact Python counts in `WittFive(𝔽_{5^m})`:

     | Field | `d` | `|K₀|` | `coll` | `pred` | Greedy in `K₀` |
     | --- | --- | --- | --- | --- | --- |
     | `GF(5⁵)` | `1` | `312` | `743` | `606.5` | `179` (`0.5737 · |K₀|`) |
     | `GF(5⁵)` | `2` | `62` | `5` | `4.7` | `58` (`0.9355 · |K₀|`) |
     | `GF(5⁶)` | `2` | `312` | `142` | `121.3` | `247` (`0.7917 · |K₀|`) |
     | `GF(5⁶)` | `3` | `72` | `0` | `1.7` | `72` (`1.0000 · |K₀|`) |

   - The observed counts track `pred` closely. For fixed `d = 4`, `E[coll] = |K₀|⁴ / (8 q² / 625)`
     exceeds `|K₀|` once `q > 2.5 × 10⁷` (`m ≥ 11`). Thus small-`m` deletion clears `0.01 √n`
     (`m ≤ 10`), not `m → ∞`. (Similarly, taking `K_d` at the bottom of the recursive cone clears
     `coll = 0` at `d ≈ (2 / 3) m`, adding only `Θ(5^(m/3)) = o(5^m)`.)

3. **`WittFive` greedy & cone-extension scaling in `(ℤ / 25)^m`:**
   - Pure greedy in `half(𝔽_{5^m})`: `10 / 12` (`0.8333`) at `m = 2`, `35 / 62` (`0.5645`) at
     `m = 3`, `117 / 312` (`0.3750`) at `m = 4`.
   - Greedy extension from the 4-sum-free cone:
     - `GF(5⁴)`: `cone = 78` (`0.2500 · |half|`) → `110` (`0.3526 · |half|`, `+32` added;
       `106` compatible with `cone` alone).
     - `GF(5⁵)`: `cone = 408` (`0.2612 · |half|`) → `497` (`0.3182 · |half|`, `+89` added;
       `88 / 89` in `ker φ₀`, matching the finite-size `K₀` sparsity above).

4. **Clean stopping point for the `WittFive` track:**
   - Formally proved and merged in `GreenSidon.lean` (17 cases) and
     `SidonReduction.IsMinimalOpen`: `(ℤ / 25)^m` (`≥ 0.12 √n`, asymptotically `0.125 √n`,
     index `≤ 144`) and `(ℤ / 25)^m × (ℤ / 5)^3` (`≥ 0.0222 √n`, index `≤ 4`).
   - Pushing beyond `0.125 √n` in `(ℤ / 25)^m`, closing `(ℤ / 25)^m × (ℤ / 5)^b` (`b ≥ 4`), or
     cracking `(ℤ / 49)^m` / `(ℤ / 8)^m` / high-rank mixing requires a new mechanism outside
     these `WittFive` / cone / linear-pairing constructions.

## Sources (for §23)

- PR #299 (`SidonClocksOfTwentyFive.lean`), PR #305 (`SidonClocksOfTwentyFiveCone.lean`),
  PR #309 (`SidonClocksOfTwentyFiveProd.lean`), PR #314 (`GreenSidon.lean`, 17 cases),
  PR #323 (`SidonReduction.lean`).
