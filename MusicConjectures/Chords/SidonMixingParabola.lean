module

public import MusicConjectures.Chords.SidonMixing
public import MusicConjectures.Chords.SidonTwoOrbits
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Double-parabola subsets of `AG(2, h)` and `2 n ^ (3 / 8) - n ^ (1 / 4)` in `(ℤ / 4) ^ (2 m) × (ℤ / 2) ^ (4 m)`

`MusicConjectures/Chords/SidonMixing.lean` (`WittTwo.exists_isBabaiSosSidon_normSection`) produces
a Babai–Sós Sidon set of size `|F| * |W|` in `WittTwo F × F × F` (order `n = |F| ^ 4`) for any
finite field `F` of characteristic `2` with an involution `σ`, any `c ≠ 1` with `c * σ c = 1`, and
any subset `W ⊆ F` containing no bad parallelogram `y, y + v, y + w, y + v + w` with
`v ≠ 0, w ≠ 0, v ≠ w`, and `v * σ w + σ v * w = 0`.

Geometrically, letting `K = {x ∈ F : σ x = x}` (`|K| = h`, `|F| = h²`) and choosing `ω ∈ F \ K`,
the condition `v * σ w + σ v * w = 0` says `v` and `w` are `K`-collinear, so `W` avoids all
`4`-point zero-sums on every `K`-affine line in `AG(2, h)`.

For any `α ∈ K \ {0, 1}` (which exists whenever `|K| ≥ 4`), the **double parabola**

  `W = {a + a² ω | a ∈ K} ∪ {a + (α a²) ω | a ∈ K}`

has size `2 h - 1` and contains **no** `4`-point collinear zero-sum:
- A vertical line hits each parabola at most once (`≤ 2` points total).
- A non-vertical line `b = s a + t` hits `{b = a²}` in at most `2` points (with sum of `a`-coords
  `s` when there are `2`) and `{b = α a²}` in at most `2` points (with sum `s / α` when there are
  `2`). Four collinear points summing to `0` must take `2` from each parabola, forcing
  `s + s / α = 0`. Since `α ≠ 1`, `s = 0`, which forces the two points on `{b = a²}` to coincide.

Instantiating with `F = 𝔽_{2^(2m)}` (`h = 2 ^ m ≥ 4`, `m ≥ 2`) yields a Babai–Sós Sidon set of
size **`2 ^ (2 m) * (2 * 2 ^ m - 1) = 2 n ^ (3 / 8) - n ^ (1 / 4)`** in
`(ℤ / 4) ^ (2 m) × (ℤ / 2) ^ (4 m)` for every `m ≥ 2`.

## Sources

* `MusicConjectures/Chords/SidonMixing.lean` (`WittTwo.exists_isBabaiSosSidon_normSection`).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
-/

@[expose] public section

open Finset

namespace SidonMixingParabola

variable {F : Type*} [Field F] [CharP F 2]

/-- In characteristic `2`, a quadratic `α a² + s a + t = 0` (`α ≠ 0`) with three distinct roots
cannot exist, and two distinct roots satisfy `a₁ + a₂ = s / α`. -/
private lemma quad_roots_sum {α s t a₁ a₂ : F} (hne : a₁ ≠ a₂)
    (h1 : α * a₁ ^ 2 + s * a₁ + t = 0) (h2 : α * a₂ ^ 2 + s * a₂ + t = 0) :
    α * (a₁ + a₂) = s := by
  have h2z : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsub : (a₁ + a₂) * (α * (a₁ + a₂) + s) = 0 := by
    have hdiff : α * a₁ ^ 2 + s * a₁ + t - (α * a₂ ^ 2 + s * a₂ + t) = 0 := by
      rw [h1, h2, sub_self]
    grind
  have hne' : a₁ + a₂ ≠ 0 := fun h0 => hne (CharTwo.add_eq_zero.1 h0)
  have hlin : α * (a₁ + a₂) + s = 0 := (mul_eq_zero.1 hsub).resolve_left hne'
  exact CharTwo.add_eq_zero.1 hlin

/-- In characteristic `2`, a nonzero quadratic `α a² + s a + t` cannot vanish at three pairwise
distinct points. -/
private lemma not_three_quad_roots {α s t a₁ a₂ a₃ : F} (hα : α ≠ 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : α * a₁ ^ 2 + s * a₁ + t = 0) (h2 : α * a₂ ^ 2 + s * a₂ + t = 0)
    (h3 : α * a₃ ^ 2 + s * a₃ + t = 0) : False := by
  have e1 := quad_roots_sum h12 h1 h2
  have e2 := quad_roots_sum h13 h1 h3
  have : α * (a₂ - a₃) = 0 := by linear_combination e1 - e2
  exact h23 (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hα))

/-- The double parabola `{a + a² ω | a ∈ K} ∪ {a + α a² ω | a ∈ K}` inside `F`, where
`K = {x : F | σ x = x}`. -/
def doubleParabola [Fintype F] [DecidableEq F] (σ : F →+* F) (ω α : F) : Finset F :=
  let K := univ.filter fun x : F => σ x = x
  (K.image fun a => a + a ^ 2 * ω) ∪ (K.image fun a => a + α * a ^ 2 * ω)

omit [CharP F 2] in
/-- Any two distinct representations `a₁ + b₁ ω = a₂ + b₂ ω` with `aᵢ, bᵢ ∈ K` and `ω ∉ K` agree
coordinatewise. -/
private lemma coord_eq_of_fixed {σ : F →+* F} {ω : F} (hω : σ ω ≠ ω)
    {a₁ b₁ a₂ b₂ : F} (ha1 : σ a₁ = a₁) (hb1 : σ b₁ = b₁) (ha2 : σ a₂ = a₂) (hb2 : σ b₂ = b₂)
    (heq : a₁ + b₁ * ω = a₂ + b₂ * ω) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hσeq := congrArg σ heq
  simp only [map_add, map_mul, ha1, hb1, ha2, hb2] at hσeq
  have hdiff : (b₁ - b₂) * (σ ω - ω) = 0 := by linear_combination hσeq - heq
  have hb : b₁ = b₂ := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right (sub_ne_zero.2 hω))
  exact ⟨by linear_combination heq - hb * ω, hb⟩

omit [CharP F 2] in
/-- Exact cardinality `2 * |K| - 1` of the double parabola when `σ α = α`, `α ≠ 1`, `ω ∉ K`. -/
theorem card_doubleParabola [Fintype F] [DecidableEq F] (σ : F →+* F) {ω α : F}
    (hω : σ ω ≠ ω) (hαK : σ α = α) (hα1 : α ≠ 1) :
    #(doubleParabola σ ω α) = 2 * #(univ.filter fun x : F => σ x = x) - 1 := by
  let K := univ.filter fun x : F => σ x = x
  let P1 := K.image fun a => a + a ^ 2 * ω
  let P2 := K.image fun a => a + α * a ^ 2 * ω
  have hfix_sq : ∀ {a : F}, a ∈ K → σ (a ^ 2) = a ^ 2 := fun ha => by
    rw [map_pow, (mem_filter.1 ha).2]
  have h1 : #P1 = #K := card_image_of_injOn fun a ha b hb heq =>
    (coord_eq_of_fixed hω (mem_filter.1 ha).2 (hfix_sq ha) (mem_filter.1 hb).2 (hfix_sq hb) heq).1
  have h2 : #P2 = #K := card_image_of_injOn fun a ha b hb heq =>
    (coord_eq_of_fixed hω (mem_filter.1 ha).2 (by rw [map_mul, hαK, hfix_sq ha])
      (mem_filter.1 hb).2 (by rw [map_mul, hαK, hfix_sq hb]) heq).1
  have hinter : P1 ∩ P2 = {0} := by
    ext z
    simp only [mem_inter, mem_singleton, P1, P2, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, heq⟩⟩
      obtain ⟨rfl, hsq⟩ := coord_eq_of_fixed hω (mem_filter.1 hb).2
        (by rw [map_mul, hαK, hfix_sq hb]) (mem_filter.1 ha).2 (hfix_sq ha) heq
      have hfac : (α - 1) * b ^ 2 = 0 := by linear_combination hsq
      have hb0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hα1))
      simp [hb0]
    · rintro rfl
      have h0K : (0 : F) ∈ K := mem_filter.2 ⟨mem_univ _, map_zero σ⟩
      exact ⟨⟨0, h0K, by simp⟩, ⟨0, h0K, by simp⟩⟩
  have hcard := card_union_add_card_inter P1 P2
  rw [h1, h2, hinter, card_singleton] at hcard
  change #(P1 ∪ P2) = 2 * #K - 1
  omega

/-- **Double parabola avoids all bad parallelograms:** for any field `F` of characteristic `2`
with an involution `σ`, any `ω` with `σ ω ≠ ω`, and any `α ∈ K \ {0, 1}`, the double parabola
satisfies the hypothesis of `WittTwo.exists_isBabaiSosSidon_normSection`. -/
theorem no_bad_parallelogram_doubleParabola [Fintype F] [DecidableEq F] (σ : F →+* F)
    (hσ : ∀ x, σ (σ x) = x) {ω α : F} (hω : σ ω ≠ ω)
    (hαK : σ α = α) (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (y v w : F) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hcol : v * σ w + σ v * w = 0)
    (m1 : y ∈ doubleParabola σ ω α) (m2 : y + v ∈ doubleParabola σ ω α)
    (m3 : y + w ∈ doubleParabola σ ω α) (m4 : y + v + w ∈ doubleParabola σ ω α) : False := by
  have h2z : (2 : F) = 0 := CharTwo.two_eq_zero
  -- Express any `z : F` as `a + b * ω` with `a, b ∈ K`.
  have hdecomp : ∀ z : F, ∃ a b : F, σ a = a ∧ σ b = b ∧ z = a + b * ω := fun z => by
    have hd : σ ω + ω ≠ 0 := fun h0 => hω (CharTwo.add_eq_zero.1 h0)
    let b := (σ z + z) / (σ ω + ω)
    let a := z + b * ω
    have hb : σ b = b := by
      dsimp [b]
      simp only [map_div₀, map_add, hσ z, hσ ω]
      congr 1 <;> ring
    have ha : σ a = a := by
      dsimp [a]
      simp only [map_add, map_mul, hb]
      have hmul : b * (σ ω + ω) = σ z + z := div_mul_cancel₀ _ hd
      grind
    exact ⟨a, b, ha, hb, by dsimp [a]; linear_combination -b * ω * h2z⟩
  -- For `x ∈ W`, recover `(a, b)` with `b = a²` or `b = α a²`.
  have hmem_W : ∀ {a b : F}, σ a = a → σ b = b →
      a + b * ω ∈ doubleParabola σ ω α → b = a ^ 2 ∨ b = α * a ^ 2 := by
    intro a b ha hb hz
    simp only [doubleParabola, mem_union, mem_image, mem_filter, mem_univ, true_and] at hz
    rcases hz with ⟨a', ha', heq⟩ | ⟨a', ha', heq⟩
    · obtain ⟨rfl, hb'⟩ := coord_eq_of_fixed hω ha' (by rw [map_pow, ha']) ha hb heq
      exact .inl hb'.symm
    · obtain ⟨rfl, hb'⟩ := coord_eq_of_fixed hω ha' (by rw [map_mul, hαK, map_pow, ha']) ha hb heq
      exact .inr hb'.symm
  -- Decompose `y, v, w` in the `K`-basis `{1, ω}`.
  obtain ⟨ya, yb, hya, hyb, hy_eq⟩ := hdecomp y
  obtain ⟨va, vb, hva, hvb, hv_eq⟩ := hdecomp v
  obtain ⟨wa, wb, hwa, hwb, hw_eq⟩ := hdecomp w
  -- Collinearity `v * σ w + σ v * w = 0` gives `va * wb = vb * wa`.
  have hdet : va * wb = vb * wa := by
    have hcalc : v * σ w + σ v * w = (va * wb + vb * wa) * (σ ω + ω) := by
      rw [hv_eq, hw_eq]
      simp only [map_add, map_mul, hva, hvb, hwa, hwb]
      linear_combination (va * wa + vb * wb * ω * σ ω) * h2z
    rw [hcalc] at hcol
    have hd : σ ω + ω ≠ 0 := fun h0 => hω (CharTwo.add_eq_zero.1 h0)
    exact CharTwo.add_eq_zero.1 ((mul_eq_zero.1 hcol).resolve_right hd)
  -- The four points' `K`-coordinates.
  have p1_eq : y = ya + yb * ω := hy_eq
  have p2_eq : y + v = (ya + va) + (yb + vb) * ω := by rw [hy_eq, hv_eq]; ring
  have p3_eq : y + w = (ya + wa) + (yb + wb) * ω := by rw [hy_eq, hw_eq]; ring
  have p4_eq : y + v + w = (ya + va + wa) + (yb + vb + wb) * ω := by
    rw [hy_eq, hv_eq, hw_eq]; ring
  let a1 := ya; let a2 := ya + va; let a3 := ya + wa; let a4 := ya + va + wa
  let b1 := yb; let b2 := yb + vb; let b3 := yb + wb; let b4 := yb + vb + wb
  have c1 : b1 = a1 ^ 2 ∨ b1 = α * a1 ^ 2 := hmem_W hya hyb (p1_eq ▸ m1)
  have c2 : b2 = a2 ^ 2 ∨ b2 = α * a2 ^ 2 :=
    hmem_W (by rw [map_add, hya, hva]) (by rw [map_add, hyb, hvb]) (p2_eq ▸ m2)
  have c3 : b3 = a3 ^ 2 ∨ b3 = α * a3 ^ 2 :=
    hmem_W (by rw [map_add, hya, hwa]) (by rw [map_add, hyb, hwb]) (p3_eq ▸ m3)
  have c4 : b4 = a4 ^ 2 ∨ b4 = α * a4 ^ 2 :=
    hmem_W (by dsimp [a4]; rw [map_add, map_add, hya, hva, hwa])
      (by dsimp [b4]; rw [map_add, map_add, hyb, hvb, hwb]) (p4_eq ▸ m4)
  -- Vertical case `va = 0`: then `wa = 0` (since `vb ≠ 0` and `va * wb = vb * wa`), so all 4
  -- points share `a = ya`, contradicting that `b` can take at most 2 values `{ya², α ya²}`.
  by_cases hva0 : va = 0
  · have hvb0 : vb ≠ 0 := fun h0 => hv (by rw [hv_eq, hva0, h0]; simp)
    have hwa0 : wa = 0 := (mul_eq_zero.1 (by rw [← hdet, hva0, zero_mul])).resolve_left hvb0
    have ha_eq : a2 = a1 ∧ a3 = a1 :=
      ⟨by dsimp [a1, a2]; rw [hva0, add_zero], by dsimp [a1, a3]; rw [hwa0, add_zero]⟩
    have hwb0 : wb ≠ 0 := fun h0 => hw (by rw [hw_eq, hwa0, h0]; simp)
    have hvw_b : vb ≠ wb := fun h0 => hvw (by rw [hv_eq, hw_eq, hva0, hwa0, h0])
    have hne12 : b1 ≠ b2 := fun h => hvb0 (by dsimp [b1, b2] at h; grind)
    have hne13 : b1 ≠ b3 := fun h => hwb0 (by dsimp [b1, b3] at h; grind)
    have hne23 : b2 ≠ b3 := fun h => hvw_b (by dsimp [b2, b3] at h; grind)
    rw [ha_eq.1] at c2; rw [ha_eq.2] at c3
    rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3
    · exact hne12 (h1.trans h2.symm)
    · exact hne12 (h1.trans h2.symm)
    · exact hne13 (h1.trans h3.symm)
    · exact hne23 (h2.trans h3.symm)
    · exact hne23 (h2.trans h3.symm)
    · exact hne13 (h1.trans h3.symm)
    · exact hne12 (h1.trans h2.symm)
    · exact hne12 (h1.trans h2.symm)
  -- Non-vertical case `va ≠ 0`: line is `b = s * a + t` with `s = vb / va`, `t = yb + s * ya`.
  let s := vb / va
  let t := yb + s * ya
  have hwa0 : wa ≠ 0 := fun h0 => by
    have hwb0 : wb = 0 := (mul_eq_zero.1 (by rw [hdet, h0, mul_zero])).resolve_left hva0
    exact hw (by rw [hw_eq, h0, hwb0]; simp)
  have hvwa : va ≠ wa := fun h0 => by
    have hwb_eq : vb = wb := mul_left_cancel₀ hva0 (by rw [hdet, h0, mul_comm])
    exact hvw (by rw [hv_eq, hw_eq, h0, hwb_eq])
  have hline : ∀ i, (i = 1 → b1 = s * a1 + t) ∧ (i = 2 → b2 = s * a2 + t) ∧
      (i = 3 → b3 = s * a3 + t) ∧ (i = 4 → b4 = s * a4 + t) := fun _ => by
    have hvb_eq : vb = s * va := by dsimp [s]; rw [div_mul_cancel₀ _ hva0]
    have hwb_eq : wb = s * wa := by
      dsimp [s]; field_simp [hva0]; linear_combination hdet
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · dsimp [a1, b1, t]; linear_combination -s * ya * h2z
    · dsimp [a2, b2, t]; rw [hvb_eq]; linear_combination -s * ya * h2z
    · dsimp [a3, b3, t]; rw [hwb_eq]; linear_combination -s * ya * h2z
    · dsimp [a4, b4, t]; rw [hvb_eq, hwb_eq]; linear_combination -s * ya * h2z
  have hl1 : b1 = s * a1 + t := (hline 1).1 rfl
  have hl2 : b2 = s * a2 + t := (hline 2).2.1 rfl
  have hl3 : b3 = s * a3 + t := (hline 3).2.2.1 rfl
  have hl4 : b4 = s * a4 + t := (hline 4).2.2.2 rfl
  -- All four `a`-coordinates are pairwise distinct.
  have ha12 : a1 ≠ a2 := fun h => hva0 (by dsimp [a1, a2] at h; grind)
  have ha13 : a1 ≠ a3 := fun h => hwa0 (by dsimp [a1, a3] at h; grind)
  have ha14 : a1 ≠ a4 := fun h => hvwa (by dsimp [a1, a4] at h; grind)
  have ha23 : a2 ≠ a3 := fun h => hvwa (by dsimp [a2, a3] at h; grind)
  have ha24 : a2 ≠ a4 := fun h => hwa0 (by dsimp [a2, a4] at h; grind)
  have ha34 : a3 ≠ a4 := fun h => hva0 (by dsimp [a3, a4] at h; grind)
  -- Convert each `cᵢ` to a root of `q₁(a) = a² + s a + t` or `q₂(a) = α a² + s a + t`.
  have q1 : ∀ {a b : F}, b = s * a + t → b = a ^ 2 → 1 * a ^ 2 + s * a + t = 0 :=
    fun hb h => by grind
  have q2 : ∀ {a b : F}, b = s * a + t → b = α * a ^ 2 → α * a ^ 2 + s * a + t = 0 :=
    fun hb h => by grind
  have hsum4 : a1 + a2 + a3 + a4 = 0 := by
    dsimp [a1, a2, a3, a4]; grind
  -- Helper: when `{x, y}` are roots of `q₁` and `{z, u}` are roots of `q₂` with `x+y+z+u = 0`.
  have hfinish : ∀ {x y z u : F}, x ≠ y → z ≠ u →
      x + y + z + u = 0 →
      1 * x ^ 2 + s * x + t = 0 → 1 * y ^ 2 + s * y + t = 0 →
      α * z ^ 2 + s * z + t = 0 → α * u ^ 2 + s * u + t = 0 → False := by
    intro x y z u hxy hzu hsum hx hy hz hu
    have hs1 : x + y = s := by simpa using quad_roots_sum hxy hx hy
    have hs2 : α * (z + u) = s := quad_roots_sum hzu hz hu
    have hzu_eq : z + u = s := by grind
    rw [hzu_eq] at hs2
    have hfac : (α - 1) * s = 0 := by linear_combination hs2
    have hs0 : s = 0 := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hα1)
    rw [hs0] at hs1
    exact hxy (CharTwo.add_eq_zero.1 hs1)
  -- Case split on which parabola each of the 4 points lies on (`16` trivial cases).
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;>
    rcases c3 with h3 | h3 <;> rcases c4 with h4 | h4
  · exact not_three_quad_roots one_ne_zero ha12 ha13 ha23 (q1 hl1 h1) (q1 hl2 h2) (q1 hl3 h3)
  · exact not_three_quad_roots one_ne_zero ha12 ha13 ha23 (q1 hl1 h1) (q1 hl2 h2) (q1 hl3 h3)
  · exact not_three_quad_roots one_ne_zero ha12 ha14 ha24 (q1 hl1 h1) (q1 hl2 h2) (q1 hl4 h4)
  · exact hfinish ha12 ha34 hsum4 (q1 hl1 h1) (q1 hl2 h2) (q2 hl3 h3) (q2 hl4 h4)
  · exact not_three_quad_roots one_ne_zero ha13 ha14 ha34 (q1 hl1 h1) (q1 hl3 h3) (q1 hl4 h4)
  · exact hfinish ha13 ha24 (by linear_combination hsum4) (q1 hl1 h1) (q1 hl3 h3) (q2 hl2 h2) (q2 hl4 h4)
  · exact hfinish ha14 ha23 (by linear_combination hsum4) (q1 hl1 h1) (q1 hl4 h4) (q2 hl2 h2) (q2 hl3 h3)
  · exact not_three_quad_roots hα0 ha23 ha24 ha34 (q2 hl2 h2) (q2 hl3 h3) (q2 hl4 h4)
  · exact not_three_quad_roots one_ne_zero ha23 ha24 ha34 (q1 hl2 h2) (q1 hl3 h3) (q1 hl4 h4)
  · exact hfinish ha23 ha14 (by linear_combination hsum4) (q1 hl2 h2) (q1 hl3 h3) (q2 hl1 h1) (q2 hl4 h4)
  · exact hfinish ha24 ha13 (by linear_combination hsum4) (q1 hl2 h2) (q1 hl4 h4) (q2 hl1 h1) (q2 hl3 h3)
  · exact not_three_quad_roots hα0 ha13 ha14 ha34 (q2 hl1 h1) (q2 hl3 h3) (q2 hl4 h4)
  · exact hfinish ha34 ha12 (by linear_combination hsum4) (q1 hl3 h3) (q1 hl4 h4) (q2 hl1 h1) (q2 hl2 h2)
  · exact not_three_quad_roots hα0 ha12 ha14 ha24 (q2 hl1 h1) (q2 hl2 h2) (q2 hl4 h4)
  · exact not_three_quad_roots hα0 ha12 ha13 ha23 (q2 hl1 h1) (q2 hl2 h2) (q2 hl3 h3)
  · exact not_three_quad_roots hα0 ha12 ha13 ha23 (q2 hl1 h1) (q2 hl2 h2) (q2 hl3 h3)

end SidonMixingParabola

namespace Finset

/-- **Double-parabola `2 n ^ (3 / 8) - n ^ (1 / 4)` theorem in `(ℤ / 4) ^ (2 m) × (ℤ / 2) ^ (4 m)`:**
for every `m ≥ 2`, the group of order `n = 2 ^ (8 m)` contains a Babai–Sós Sidon set of size
`2 ^ (2 m) * (2 * 2 ^ m - 1)`, nearly twice the explicit `|W| = h` parabola bound. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_double_parabola (m : ℕ) (hm : 2 ≤ m) :
    ∃ S : Finset ((Fin (2 * m) → ZMod 4) × (Fin (4 * m) → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (2 * m) * (2 * 2 ^ m - 1) := by
  classical
  let a := 2 * m
  let h := 2 ^ m
  let F := GaloisField 2 a
  have : Fintype F := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod 2) F = a := GaloisField.finrank 2 (by omega)
  have hcard : Fintype.card F = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]
  have hcard_eq : Fintype.card F = h * h := by
    rw [hcard]; dsimp [h, a]; rw [← pow_add]; congr 1; omega
  let σ : F →+* F := iterateFrobenius F 2 m
  have hσ_apply : ∀ x : F, σ x = x ^ h := fun x => rfl
  have hσ : ∀ x : F, σ (σ x) = x := fun x => by
    rw [hσ_apply, hσ_apply, ← pow_mul, ← hcard_eq]
    exact FiniteField.pow_card x
  -- Cardinality of fixed field `K = {x : F | x ^ h = x}` is `h`.
  let K : Finset F := univ.filter fun x : F => σ x = x
  have hK_card : #K = h := by
    have hdiv : h ∣ Fintype.card F := ⟨h, hcard_eq⟩
    have hle : #K ≤ h := by
      have hroots : K ⊆ (Polynomial.X ^ h - Polynomial.X : Polynomial F).roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simpa [Polynomial.IsRoot, sub_eq_zero, hσ_apply] using (mem_filter.1 hx).2
        · intro hp
          have := congrArg (fun p : Polynomial F => p.coeff h) hp
          have hh1 : 1 < h := by
            dsimp [h]; exact Nat.one_lt_pow (by omega) (by norm_num)
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_of_ne_one hh1.ne'] at this
      calc #K ≤ (Polynomial.X ^ h - Polynomial.X : Polynomial F).roots.toFinset.card :=
            card_le_card hroots
        _ ≤ (Polynomial.X ^ h - Polynomial.X : Polynomial F).roots.card :=
            Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ h - Polynomial.X : Polynomial F).natDegree :=
            Polynomial.card_roots' _
        _ = h := by
            have hh1 : 1 < h := by
              dsimp [h]; exact Nat.one_lt_pow (by omega) (by norm_num)
            exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
              (by rw [Polynomial.natDegree_X_pow (R := F), Polynomial.natDegree_X (R := F)]; exact hh1)).trans
              (Polynomial.natDegree_X_pow (R := F) h)
    have hge : h ≤ #K := by
      have hdvd : (h - 1) ∣ (Fintype.card F - 1) := by
        refine ⟨h + 1, ?_⟩
        have hh1 : 1 ≤ h := Nat.one_le_pow m 2 (by norm_num)
        have hc1 : 1 ≤ Fintype.card F := Fintype.card_pos
        zify [hh1, hc1]; rw [hcard_eq]; push_cast; ring
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      let u : Fˣ := g ^ ((Fintype.card F - 1) / (h - 1))
      have hord_u : orderOf u = h - 1 := by
        rw [orderOf_pow g, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
        exact Nat.div_div_self hdvd (Nat.sub_ne_zero_of_lt
          (by rw [hcard_eq]; have : 2 ≤ h := Nat.le_self_pow (by omega) 2; nlinarith))
      have hpows_sub : ((range (h - 1)).image fun k => ((u ^ k : Fˣ) : F)) ⊆ K.erase 0 := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := mem_image.1 hx
        refine mem_erase.2 ⟨Units.ne_zero _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        rw [hσ_apply]
        have hupow : u ^ (h - 1) = 1 := by rw [← hord_u]; exact pow_orderOf_eq_one u
        have h1 : (u ^ k) ^ (h - 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hupow, one_pow]
        have hval : ((u ^ k : Fˣ) : F) ^ (h - 1) = 1 := by
          simpa using congrArg (fun z : Fˣ => (z : F)) h1
        have hh1 : 1 ≤ h := Nat.one_le_pow m 2 (by norm_num)
        calc ((u ^ k : Fˣ) : F) ^ h = ((u ^ k : Fˣ) : F) ^ (h - 1) * ((u ^ k : Fˣ) : F) := by
              rw [← pow_succ, Nat.sub_add_cancel hh1]
          _ = ((u ^ k : Fˣ) : F) := by rw [hval, one_mul]
      have hinj : Set.InjOn (fun k => ((u ^ k : Fˣ) : F)) (range (h - 1)) := by
        intro i hi j hj heq
        have huij : u ^ i = u ^ j := Units.ext heq
        have hmod := pow_eq_pow_iff_modEq.1 huij
        rw [hord_u] at hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hi),
          Nat.mod_eq_of_lt (mem_range.1 hj)] at hmod
        exact hmod
      have h0K : (0 : F) ∈ K := mem_filter.2 ⟨mem_univ _, map_zero σ⟩
      have hsub_card : h - 1 ≤ #(K.erase 0) := by
        calc h - 1 = #(range (h - 1)) := (card_range _).symm
          _ = #((range (h - 1)).image fun k => ((u ^ k : Fˣ) : F)) :=
              (card_image_of_injOn hinj).symm
          _ ≤ #(K.erase 0) := card_le_card hpows_sub
      rw [card_erase_of_mem h0K] at hsub_card
      have hK_pos : 1 ≤ #K := card_pos.2 ⟨0, h0K⟩
      exact (Nat.sub_le_sub_iff_right hK_pos).1 hsub_card
    exact le_antisymm hle hge
  -- Pick `ω ∈ F \ K` (since `#K = h < h² = |F|`).
  have hω_ex : ∃ ω : F, σ ω ≠ ω := by
    have hlt : #K < #(univ : Finset F) := by
      rw [hK_card, card_univ, hcard_eq]
      have hh4 : 4 ≤ h := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      exact lt_mul_of_one_lt_right (by omega : 0 < h) (by omega : 1 < h)
    obtain ⟨ω, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨ω, by simpa [K] using hnot⟩
  obtain ⟨ω, hω⟩ := hω_ex
  -- Pick `α ∈ K \ {0, 1}` (since `#K = h ≥ 4 > 2`).
  have hα_ex : ∃ α : F, σ α = α ∧ α ≠ 0 ∧ α ≠ 1 := by
    have hlt : #({0, 1} : Finset F) < #K := by
      rw [hK_card]
      have h2 : #({0, 1} : Finset F) ≤ 2 := card_le_two
      have hh4 : 4 ≤ h := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    obtain ⟨α, hαK, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨α, (mem_filter.1 hαK).2, hnot.1, hnot.2⟩
  obtain ⟨α, hαK, hα0, hα1⟩ := hα_ex
  -- Pick `c ≠ 1` with `c * σ c = 1` (norm-1 subgroup has order `h + 1 ≥ 5`).
  have hc_ex : ∃ c : F, c ≠ 1 ∧ c * σ c = 1 := by
    have hdiv : (h + 1) ∣ (Fintype.card F - 1) := by
      refine ⟨h - 1, ?_⟩
      have hh1 : 1 ≤ h := Nat.one_le_pow m 2 (by norm_num)
      have hc1 : 1 ≤ Fintype.card F := Fintype.card_pos
      zify [hh1, hc1]; rw [hcard_eq]; push_cast; ring
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    let u : Fˣ := g ^ ((Fintype.card F - 1) / (h + 1))
    have hord_u : orderOf u = h + 1 := by
      rw [orderOf_pow g, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdiv)]
      exact Nat.div_div_self hdiv (Nat.sub_ne_zero_of_lt
        (by rw [hcard_eq]; have : 2 ≤ h := Nat.le_self_pow (by omega) 2; nlinarith))
    have hne1 : (u : F) ≠ 1 := by
      intro he; have : u = 1 := Units.ext he
      rw [this, orderOf_one] at hord_u
      have : 4 ≤ h := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    have hnorm : (u : F) * σ (u : F) = 1 := by
      rw [hσ_apply, ← pow_succ']
      simpa using congrArg (fun z : Fˣ => (z : F)) (show u ^ (h + 1) = 1 by
        rw [← hord_u]; exact pow_orderOf_eq_one u)
    exact ⟨u, hne1, hnorm⟩
  obtain ⟨c, hc1, hc⟩ := hc_ex
  let W := SidonMixingParabola.doubleParabola σ ω α
  obtain ⟨S, hS, hScard⟩ := WittTwo.exists_isBabaiSosSidon_normSection σ hσ hc hc1 W
    (SidonMixingParabola.no_bad_parallelogram_doubleParabola σ hσ hω hαK hα0 hα1)
  have hWcard : #W = 2 * h - 1 := by
    rw [SidonMixingParabola.card_doubleParabola σ hω hαK hα1, hK_card]
  -- Map `WittTwo F × F × F ≃+ (Fin (2 * m) → ZMod 4) × (Fin (4 * m) → ZMod 2)`.
  let e1 : WittTwo F ≃+ (Fin a → ZMod 4) := (WittTwo.addEquivPiZModFour hrank).symm
  let bF := Module.finBasis (ZMod 2) F
  let eF : F ≃+ (Fin a → ZMod 2) :=
    (bF.equivFun.trans (LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2)
      (finCongr hrank))).toAddEquiv
  let eProd : (Fin a → ZMod 2) × (Fin a → ZMod 2) ≃+ (Fin (4 * m) → ZMod 2) :=
    { toFun := fun p i => if hi : i.1 < a then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - a, by dsimp [a] at *; omega⟩
      invFun := fun f => (fun i => f ⟨i.1, by dsimp [a] at *; omega⟩,
        fun i => f ⟨a + i.1, by dsimp [a] at *; omega⟩)
      left_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext (funext fun i => by simp [i.2]) (funext fun i => ?_)
        have hnot : ¬ (a + i.1 < a) := by omega
        simp [hnot]
      right_inv := fun f => funext fun i => by
        by_cases hi : i.1 < a
        · simp [hi]
        · simp [hi, show a + (i.1 - a) = i.1 by omega]
      map_add' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => funext fun i => by
        by_cases hi : i.1 < a <;> simp [hi] }
  let e : WittTwo F × F × F ≃+ (Fin (2 * m) → ZMod 4) × (Fin (4 * m) → ZMod 2) :=
    e1.prodCongr ((eF.prodCongr eF).trans eProd)
  refine ⟨S.image e, hS.image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, hScard, hcard, hWcard]

end Finset
