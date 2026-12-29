module

public import KnownResults.Combinatorics.Additive.SidonClocksOfFour
public import KnownResults.Combinatorics.Additive.SidonCubes
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import MusicConjectures.Chords.SidonMixing

/-!
# Hermitian norm sections: Sidon sets of size `Ω(n ^ (13 / 32))` in `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)`

`MusicConjectures/Chords/SidonMixing.lean` proves (`WittTwo.exists_isBabaiSosSidon_normSection`)
that for a finite field `F` of characteristic `2` with an involution `σ`, any `c ≠ 1` with
`c * σ c = 1`, and any `W : Finset F` with no bad parallelogram (`y, y + v, y + w, y + v + w`
with `v ≠ w` nonzero and `v * σ w + σ v * w = 0`), the group `WittTwo F × F × F` (of order
`|F| ^ 4`) contains a Babai–Sós Sidon set of size `|F| * |W|`.

When `|F| = h ^ 2 = r ^ 4` (`r = 2 ^ t`, `t ≥ 1`), the fixed field `K = {x : F | σ x = x}` has
order `h = r ^ 2` with an involution `τ x = x ^ r` fixing `E` of order `r = 2 ^ t`. Writing
`F = K + ω K` (`ω ∉ K`), the condition `v * σ w + σ v * w = 0` says the four points lie on an
affine `K`-line in `K × K`.

Take the Hermitian curve `U = {(u, v) ∈ K × K | u + τ u = v * τ v}` (`|U| = r ^ 3 = h ^ (3 / 2)`):

* Every **non-vertical** `K`-line `u = m v + b` meets `U` in points where `(v + τ m)` lies in a
  norm fiber `{w ∈ K | w * τ w = c₀}` (`c₀ ≠ 0`), which is a **strict Sidon set** in `(K, +)`
  (`isBabaiSosSidon_norm_eq`).
* Every **vertical** line `v = v₀` meets `U` in a translate `u_{v₀} + E` of the subfield `E`.

Restricting each vertical line to a translate of a Babai–Sós Sidon set `A ⊆ E` gives
`|W| = |K| * |A| = r ^ 2 * |A|` with zero bad parallelograms. Taking `A` to be the cubic Sidon
curve `{(x, x ^ 3)}` in a subfield `𝔽_{2 ^ s} × 𝔽_{2 ^ s} ⊆ E` (`s = t / 2`) yields
`|S| = 2 ^ (6 t + t / 2)` in `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)` (order `n = 2 ^ (16 t)`):
exponent **`13 / 32 = 0.40625`** (exact for even `t`, within `√2` for odd `t`), strictly beating
the `2`-torsion subgroup bound `n ^ (3 / 8) = n ^ 0.375` by `n ^ (1 / 32)`.

## Sources

* `notes/problems/green31-mixing-testbed.md` (the norm-section reduction).
* `notes/problems/green31-exotic-directions.md` (this Hermitian construction).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
-/

@[expose] public section

open Finset Polynomial

namespace SidonHermitian

/-! ### Norm fibers in characteristic two are strict Sidon sets -/

/-- In a field `K` of characteristic `2` with a ring endomorphism `τ`, any norm fiber
`{w ∈ K | w * τ w = c₀}` with `c₀ ≠ 0` is strictly Sidon under addition:
`w₁ + w₂ = w₃ + w₄` forces `{w₁, w₂} = {w₃, w₄}` (or `w₁ = w₂ ∧ w₃ = w₄`). -/
theorem norm_eq_add_eq_cases {K : Type*} [Field K] [CharP K 2] (τ : K →+* K)
    {c₀ : K} (hc₀ : c₀ ≠ 0) {w₁ w₂ w₃ w₄ : K}
    (h1 : w₁ * τ w₁ = c₀) (h2 : w₂ * τ w₂ = c₀)
    (h3 : w₃ * τ w₃ = c₀) (h4 : w₄ * τ w₄ = c₀)
    (hadd : w₁ + w₂ = w₃ + w₄) :
    (w₁ = w₃ ∧ w₂ = w₄) ∨ (w₁ = w₄ ∧ w₂ = w₃) ∨ (w₁ = w₂ ∧ w₃ = w₄) := by
  by_cases h12 : w₁ = w₂
  · right; right
    refine ⟨h12, ?_⟩
    have hz : w₃ + w₄ = 0 := by rw [← hadd, h12, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.1 hz
  have h12_ne : w₁ + w₂ ≠ 0 := fun h => h12 (CharTwo.add_eq_zero.1 h)
  have hw1 : w₁ ≠ 0 := fun h => hc₀ (by rw [← h1, h, zero_mul])
  have hw2 : w₂ ≠ 0 := fun h => hc₀ (by rw [← h2, h, zero_mul])
  have hw3 : w₃ ≠ 0 := fun h => hc₀ (by rw [← h3, h, zero_mul])
  have hw4 : w₄ ≠ 0 := fun h => hc₀ (by rw [← h4, h, zero_mul])
  have ht1 : τ w₁ = c₀ * w₁⁻¹ := by field_simp [hw1]; rw [← h1]; ring
  have ht2 : τ w₂ = c₀ * w₂⁻¹ := by field_simp [hw2]; rw [← h2]; ring
  have ht3 : τ w₃ = c₀ * w₃⁻¹ := by field_simp [hw3]; rw [← h3]; ring
  have ht4 : τ w₄ = c₀ * w₄⁻¹ := by field_simp [hw4]; rw [← h4]; ring
  have hτadd : τ w₁ + τ w₂ = τ w₃ + τ w₄ := by rw [← map_add, hadd, map_add]
  have hinv : w₁⁻¹ + w₂⁻¹ = w₃⁻¹ + w₄⁻¹ := by
    apply mul_left_cancel₀ hc₀
    calc c₀ * (w₁⁻¹ + w₂⁻¹) = τ w₁ + τ w₂ := by rw [mul_add, ← ht1, ← ht2]
      _ = τ w₃ + τ w₄ := hτadd
      _ = c₀ * (w₃⁻¹ + w₄⁻¹) := by rw [mul_add, ← ht3, ← ht4]
  have hmul_eq : (w₁ + w₂) * (w₃ * w₄) = (w₃ + w₄) * (w₁ * w₂) := by
    have := congrArg (fun x => w₁ * w₂ * w₃ * w₄ * x) hinv
    field_simp [hw1, hw2, hw3, hw4] at this
    linear_combination this
  rw [← hadd] at hmul_eq
  have hprod : w₃ * w₄ = w₁ * w₂ := mul_left_cancel₀ h12_ne hmul_eq
  have hfac : (w₁ + w₃) * (w₁ + w₄) = 0 := by grind
  rcases mul_eq_zero.1 hfac with h | h
  · left
    have e : w₁ = w₃ := CharTwo.add_eq_zero.1 h
    exact ⟨e, by rw [e] at hadd; exact add_left_cancel hadd⟩
  · right; left
    have e : w₁ = w₄ := CharTwo.add_eq_zero.1 h
    exact ⟨e, by rw [e, add_comm w₃] at hadd; exact add_left_cancel hadd⟩

/-! ### The Hermitian curve subset `W` has no bad parallelograms -/

/-- Given a field `F` of characteristic `2` with an involution `σ` fixing a subfield `K`, an
involution `τ ≠ id` on `K`, and a Babai–Sós Sidon set `A ⊆ K` contained in the fixed field of
`τ`, the Hermitian construction produces a `Finset F` of size `|K| * |A|` with no bad
parallelogram for `WittTwo.exists_isBabaiSosSidon_normSection`. -/
theorem exists_hermitian_good_finset {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (σ : F →+* F) (hσ_ne : ∃ ω : F, σ ω ≠ ω)
    (K : Subfield F) [Fintype K] [DecidableEq K] (hK : ∀ x : F, x ∈ K ↔ σ x = x)
    (τ : K →+* K) (hτ : ∀ x, τ (τ x) = x) (hτ_ne : ∃ α : K, τ α ≠ α)
    (A : Finset K) (hA_fix : ∀ a ∈ A, τ a = a) (hA_sidon : A.IsBabaiSosSidon) :
    ∃ W : Finset F, #W = Fintype.card K * #A ∧
      ∀ y v w : F, v ≠ 0 → w ≠ 0 → v ≠ w → v * σ w + σ v * w = 0 →
        y ∈ W → y + v ∈ W → y + w ∈ W → y + v + w ∉ W := by
  classical
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨ω, hω⟩ := hσ_ne
  obtain ⟨α, hα⟩ := hτ_ne
  have ht0_ne : α + τ α ≠ 0 := fun h => hα (CharTwo.add_eq_zero.1 h).symm
  have ht0_fix : τ (α + τ α) = α + τ α := by rw [map_add, hτ, add_comm]
  -- Explicit trace section: u₀ v satisfies u₀ v + τ (u₀ v) = v * τ v.
  let u₀ : K → K := fun v => v * τ v * (α * (α + τ α)⁻¹)
  have hu₀ : ∀ v : K, u₀ v + τ (u₀ v) = v * τ v := fun v => by
    have hnorm : τ (v * τ v) = v * τ v := by rw [map_mul, hτ, mul_comm]
    dsimp only [u₀]
    rw [map_mul, hnorm, map_mul, map_inv₀, ht0_fix, ← mul_add, ← add_mul,
      mul_inv_cancel₀ ht0_ne, mul_one]
  -- Linear independence of {1, ω} over K.
  have hlin : ∀ u v : K, (u : F) + ω * (v : F) = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hv : v = 0
    · subst hv; simp only [ZeroMemClass.coe_zero, mul_zero, add_zero] at huv
      exact ⟨ZeroMemClass.coe_eq_zero.1 huv, rfl⟩
    · exfalso
      have hsu : σ (u : F) = (u : F) := (hK u).1 u.2
      have hsv : σ (v : F) = (v : F) := (hK v).1 v.2
      have h1 : σ ((u : F) + ω * (v : F)) = 0 := by rw [huv, map_zero]
      rw [map_add, map_mul, hsu, hsv] at h1
      have h2 : (ω + σ ω) * (v : F) = 0 := by grind
      rcases mul_eq_zero.1 h2 with h | h
      · exact hω (CharTwo.add_eq_zero.1 h).symm
      · exact hv (ZeroMemClass.coe_eq_zero.1 h)
  have hlin_eq : ∀ u₁ v₁ u₂ v₂ : K,
      (u₁ : F) + ω * (v₁ : F) = (u₂ : F) + ω * (v₂ : F) → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ heq
    have h := hlin (u₁ + u₂) (v₁ + v₂) (by
      push_cast; linear_combination heq + ((u₂ : F) + ω * (v₂ : F)) * h2F)
    exact ⟨CharTwo.add_eq_zero.1 h.1, CharTwo.add_eq_zero.1 h.2⟩
  let φ : K × K → F := fun p => (u₀ p.1 + p.2 : K) + ω * (p.1 : K)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ h
    obtain ⟨hu, hv⟩ := hlin_eq _ _ _ _ h
    subst hv
    exact Prod.ext rfl (add_left_cancel hu)
  let W : Finset F := (univ ×ˢ A).image φ
  refine ⟨W, ?_, ?_⟩
  · rw [card_image_of_injective _ hφ_inj, card_product, card_univ]
  · intro y v w hv hw hvw hbad m1 m2 m3 m4
    simp only [W, mem_image, mem_product, mem_univ, true_and, φ] at m1 m2 m3 m4
    obtain ⟨⟨v₁, a₁⟩, ha₁, hp1⟩ := m1
    obtain ⟨⟨v₃, a₃⟩, ha₃, hp3⟩ := m2
    obtain ⟨⟨v₄, a₄⟩, ha₄, hp4⟩ := m3
    obtain ⟨⟨v₂, a₂⟩, ha₂, hp2⟩ := m4
    set u₁ : K := u₀ v₁ + a₁
    set u₂ : K := u₀ v₂ + a₂
    set u₃ : K := u₀ v₃ + a₃
    set u₄ : K := u₀ v₄ + a₄
    have hU : ∀ {u v a : K}, u = u₀ v + a → a ∈ A → u + τ u = v * τ v := by
      intro u v a h ha
      rw [h, map_add, hA_fix a ha]
      calc u₀ v + a + (τ (u₀ v) + a) = (u₀ v + τ (u₀ v)) + (a + a) := by ring
        _ = v * τ v := by rw [hu₀ v, CharTwo.add_self_eq_zero, add_zero]
    have hU1 : u₁ + τ u₁ = v₁ * τ v₁ := hU rfl ha₁
    have hU2 : u₂ + τ u₂ = v₂ * τ v₂ := hU rfl ha₂
    have hU3 : u₃ + τ u₃ = v₃ * τ v₃ := hU rfl ha₃
    have hU4 : u₄ + τ u₄ = v₄ * τ v₄ := hU rfl ha₄
    -- Sum relation: p₁ + p₂ = p₃ + p₄
    have hsumF : (u₁ + u₂ : K) + ω * (v₁ + v₂ : K) = (u₃ + u₄ : K) + ω * (v₃ + v₄ : K) := by
      push_cast; grind
    obtain ⟨hsu, hsv⟩ := hlin_eq _ _ _ _ hsumF
    -- Express v, w in K × K coordinates
    have hv_eq : v = ((u₁ + u₃ : K) : F) + ω * ((v₁ + v₃ : K) : F) := by
      push_cast; grind
    have hw_eq : w = ((u₁ + u₄ : K) : F) + ω * ((v₁ + v₄ : K) : F) := by
      push_cast; grind
    -- From v * σ w + σ v * w = 0, q := w / v lies in K.
    have hσq : σ (w * v⁻¹) = w * v⁻¹ := by
      have hsv_ne : σ v ≠ 0 := by rwa [map_ne_zero_iff σ σ.injective]
      rw [map_mul, map_inv₀]
      field_simp [hv, hsv_ne]
      exact CharTwo.add_eq_zero.1 (by grind)
    let lam : K := ⟨w * v⁻¹, (hK _).2 hσq⟩
    have hw_lam : w = (lam : F) * v := by
      change w = (w * v⁻¹) * v
      rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
    have hlam_rel : ((u₁ + u₄ : K) : F) + ω * ((v₁ + v₄ : K) : F) =
        ((lam * (u₁ + u₃) : K) : F) + ω * ((lam * (v₁ + v₃) : K) : F) := by
      rw [← hw_eq, hw_lam, hv_eq]; push_cast; ring
    obtain ⟨hlam_u, hlam_v⟩ := hlin_eq _ _ _ _ hlam_rel
    -- Distinctness of (vᵢ, uᵢ)
    have h13_ne : u₁ ≠ u₃ ∨ v₁ ≠ v₃ := by
      by_contra h; push Not at h
      exact hv (by rw [hv_eq, h.1, h.2, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; simp)
    have h14_ne : u₁ ≠ u₄ ∨ v₁ ≠ v₄ := by
      by_contra h; push Not at h
      exact hw (by rw [hw_eq, h.1, h.2, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; simp)
    have h34_ne : u₃ ≠ u₄ ∨ v₃ ≠ v₄ := by
      by_contra h; push Not at h
      have h34F : (u₃ : F) + ω * (v₃ : F) = (u₄ : F) + ω * (v₄ : F) := by rw [h.1, h.2]
      exact hvw (by grind)
    by_cases hv13 : v₁ = v₃
    · -- Vertical line: all vᵢ equal v₁, contradicting A.IsBabaiSosSidon.
      have hv14 : v₁ = v₄ := by
        have : v₁ + v₄ = 0 := by rw [hlam_v, hv13, CharTwo.add_self_eq_zero, mul_zero]
        exact CharTwo.add_eq_zero.1 this
      have hv12 : v₁ = v₂ := by
        rw [hv13, ← hv14] at hsv
        exact (add_left_cancel hsv).symm
      subst hv13 hv14 hv12
      have ha12 : a₁ + a₂ = a₃ + a₄ := by
        dsimp only [u₁, u₂, u₃, u₄] at hsu
        grind
      have hsid := hA_sidon a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ ha12
      rcases hsid with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, e2⟩
      · exact h13_ne.elim (fun h => h (by dsimp only [u₁, u₃]; rw [e1])) (fun h => h rfl)
      · exact h14_ne.elim (fun h => h (by dsimp only [u₁, u₄]; rw [e1])) (fun h => h rfl)
      · exact h34_ne.elim (fun h => h (by dsimp only [u₃, u₄]; rw [e2])) (fun h => h rfl)
    · -- Non-vertical line: all (uᵢ, vᵢ) lie on u = m * v + b.
      have hdv_ne : v₁ + v₃ ≠ 0 := fun h => hv13 (CharTwo.add_eq_zero.1 h)
      let m : K := (u₁ + u₃) * (v₁ + v₃)⁻¹
      let b : K := u₁ + m * v₁
      have hm1 : u₁ = m * v₁ + b := by
        dsimp only [b]; linear_combination -m * v₁ * h2K
      have hm3 : u₃ = m * v₃ + b := by
        dsimp only [m, b]
        have : (u₁ + u₃) * (v₁ + v₃)⁻¹ * (v₁ + v₃) = u₁ + u₃ := inv_mul_cancel_right₀ hdv_ne _
        linear_combination -this - u₁ * h2K
      have hm4 : u₄ = m * v₄ + b := by
        have hstep : u₁ + u₄ = m * (v₁ + v₄) := by
          rw [hlam_u, hlam_v]
          have hmv : m * (v₁ + v₃) = u₁ + u₃ := inv_mul_cancel_right₀ hdv_ne _
          calc lam * (u₁ + u₃) = lam * (m * (v₁ + v₃)) := by rw [hmv]
            _ = m * (lam * (v₁ + v₃)) := by ring
        calc u₄ = u₁ + (u₁ + u₄) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          _ = u₁ + m * (v₁ + v₄) := by rw [hstep]
          _ = m * v₄ + (u₁ + m * v₁) := by ring
      have hm2 : u₂ = m * v₂ + b := by
        have hu2 : u₂ = u₁ + u₃ + u₄ := by
          calc u₂ = u₁ + (u₁ + u₂) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
            _ = u₁ + (u₃ + u₄) := by rw [hsu]
            _ = u₁ + u₃ + u₄ := by ring
        have hv2 : v₂ = v₁ + v₃ + v₄ := by
          calc v₂ = v₁ + (v₁ + v₂) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
            _ = v₁ + (v₃ + v₄) := by rw [hsv]
            _ = v₁ + v₃ + v₄ := by ring
        rw [hu2, hv2, hm1, hm3, hm4]
        calc m * v₁ + b + (m * v₃ + b) + (m * v₄ + b)
            = m * (v₁ + v₃ + v₄) + b + (b + b) := by ring
          _ = m * (v₁ + v₃ + v₄) + b := by rw [CharTwo.add_self_eq_zero, add_zero]
      let c₀ : K := m * τ m + b + τ b
      have hnorm : ∀ {u v : K}, u + τ u = v * τ v → u = m * v + b →
          (v + τ m) * τ (v + τ m) = c₀ := by
        intro u v huv hline
        rw [map_add, hτ]
        have h1 : m * v + b + (τ m * τ v + τ b) = v * τ v := by
          have := huv; rw [hline, map_add, map_mul] at this; exact this
        have h2 : v * τ v + (m * v + τ m * τ v) = b + τ b := by
          calc v * τ v + (m * v + τ m * τ v)
              = (m * v + b + (τ m * τ v + τ b)) + (m * v + τ m * τ v) := by rw [h1]
            _ = (b + τ b) + ((m * v + m * v) + (τ m * τ v + τ m * τ v)) := by ring
            _ = b + τ b := by
                rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
        calc (v + τ m) * (τ v + m)
            = m * τ m + (v * τ v + (m * v + τ m * τ v)) := by ring
          _ = m * τ m + (b + τ b) := by rw [h2]
          _ = c₀ := by dsimp only [c₀]; ring
      have hn1 := hnorm hU1 hm1
      have hn2 := hnorm hU2 hm2
      have hn3 := hnorm hU3 hm3
      have hn4 := hnorm hU4 hm4
      have hc₀_ne : c₀ ≠ 0 := by
        intro h0
        have eq0 : ∀ {w : K}, w * τ w = 0 → w = 0 := fun hw => by
          rcases mul_eq_zero.1 hw with h | h
          · exact h
          · exact (map_eq_zero_iff τ τ.injective).1 h
        have e1 : v₁ + τ m = 0 := eq0 (hn1.trans h0)
        have e3 : v₃ + τ m = 0 := eq0 (hn3.trans h0)
        exact hv13 (add_right_cancel (e1.trans e3.symm))
      have hw_add : (v₁ + τ m) + (v₂ + τ m) = (v₃ + τ m) + (v₄ + τ m) := by
        linear_combination hsv
      have hcases := norm_eq_add_eq_cases τ hc₀_ne hn1 hn2 hn3 hn4 hw_add
      rcases hcases with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, e2⟩
      · exact hv13 (add_right_cancel e1)
      · have hv14 : v₁ = v₄ := add_right_cancel e1
        exact h14_ne.elim (fun h => h (by rw [hm1, hm4, hv14])) (fun h => h hv14)
      · have hv12 : v₁ = v₂ := add_right_cancel e1
        have hv34 : v₃ = v₄ := add_right_cancel e2
        have hu34 : u₃ = u₄ := by rw [hm3, hm4, hv34]
        exact h34_ne.elim (fun h => h hu34) (fun h => h hv34)

/-! ### Instantiation on `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)` -/

/-- A fixed field `{x : F | x ^ (2 ^ d) = x}` of the `d`-th Frobenius power in a finite field
`F` of characteristic `2` with `|F| = 2 ^ m` (`1 ≤ d`, `d ∣ m`) has cardinality `2 ^ d`. -/
private theorem card_fixed_frob_pow {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] {d m : ℕ} (hd : 1 ≤ d) (hcard : Fintype.card F = 2 ^ m) (hdm : d ∣ m) :
    #(univ.filter fun x : F => x ^ (2 ^ d) = x) = 2 ^ d := by
  let q := 2 ^ d
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  have hm_pos : 1 ≤ m := by
    have := Fintype.one_lt_card (α := F); rw [hcard] at this
    by_contra h; push Not at h; interval_cases m; omega
  have hq : 2 ≤ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hm2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
  let p : F[X] := X ^ q - X
  let P : F[X] := X ^ (2 ^ m) - X
  have hp_deg : p.natDegree = q := by
    dsimp only [p]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp; omega
  have hP_deg : P.natDegree = 2 ^ m := by
    dsimp only [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp; omega
  have hp_ne : p ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hp_deg; omega
  have hP_ne : P ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hP_deg; omega
  have hp_dvd : p ∣ P := by
    dsimp only [p, P, q]
    have hpow_dvd : 2 ^ d - 1 ∣ 2 ^ m - 1 := by
      have : 2 ^ d - 1 ∣ (2 ^ d) ^ (m / d) - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 (m / d)
      rwa [← pow_mul, Nat.mul_div_cancel' hdm] at this
    have hX : (X ^ (2 ^ d - 1) - 1 : F[X]) ∣ (X ^ (2 ^ m - 1) - 1 : F[X]) := by
      obtain ⟨k, hk⟩ := hpow_dvd
      rw [hk, pow_mul]
      simpa using sub_dvd_pow_sub_pow (X ^ (2 ^ d - 1) : F[X]) (1 : F[X]) k
    have hpd : (X ^ (2 ^ d) - X : F[X]) = X * (X ^ (2 ^ d - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hPm : (X ^ (2 ^ m) - X : F[X]) = X * (X ^ (2 ^ m - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpd, hPm]
    exact mul_dvd_mul_left X hX
  have hP_roots : P.roots = univ.val := by
    have hle : univ.val ≤ P.roots := by
      rw [Multiset.le_iff_subset univ.nodup]
      intro x _
      rw [mem_roots hP_ne, IsRoot.def]
      dsimp only [P]
      simp [← hcard, FiniteField.pow_card]
    have hcard_le : P.roots.card ≤ univ.val.card :=
      (Polynomial.card_roots' P).trans (by rw [hP_deg, ← hcard]; rfl)
    exact (Multiset.eq_of_le_of_card_le hle hcard_le).symm
  have hp_nodup : p.roots.Nodup := by
    exact Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hP_ne hp_dvd) (hP_roots ▸ univ.nodup)
  have hP_splits : P.Splits := by
    rw [Polynomial.splits_iff_card_roots, hP_roots, show univ.val.card = Fintype.card F from rfl,
      hcard, hP_deg]
  have hp_splits : p.Splits := hP_splits.of_dvd hP_ne hp_dvd
  have hcard_roots : p.roots.card = q := by
    have := Polynomial.splits_iff_card_roots.1 hp_splits
    rw [hp_deg] at this; exact this
  have hfin_eq : (univ.filter fun x : F => x ^ (2 ^ d) = x) = p.roots.toFinset := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def,
      p, q, eval_sub, eval_pow, eval_X, sub_eq_zero]
  rw [hfin_eq, Multiset.toFinset_card_of_nodup hp_nodup, hcard_roots]

/-- Helper: in any finite field `F` of characteristic `2` with `|F| = 2 ^ (4 * t)` (`t ≥ 1`),
the fixed field of `σ x = x ^ (2 ^ (2 * t))` has cardinality `2 ^ (2 * t)`, and its fixed field
under `τ x = x ^ (2 ^ t)` has cardinality `2 ^ t`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_hermitian_of_subfield
    {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F] {t : ℕ} (ht : 1 ≤ t)
    (hcard : Fintype.card F = 2 ^ (4 * t))
    (K : Subfield F) [Fintype K] [DecidableEq K]
    (hK : ∀ x : F, x ∈ K ↔ x ^ (2 ^ (2 * t)) = x) (hKcard : Fintype.card K = 2 ^ (2 * t))
    (E : Subfield K) [Fintype E] [DecidableEq E]
    (hE : ∀ x : K, x ∈ E ↔ x ^ (2 ^ t) = x) (hEcard : Fintype.card E = 2 ^ t)
    (A : Finset E) (hA_sidon : A.IsBabaiSosSidon) :
    ∃ S : Finset ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (6 * t) * #A := by
  classical
  let h := 2 ^ (2 * t)
  let r := 2 ^ t
  let σ : F →+* F := iterateFrobenius F 2 (2 * t)
  have hσ_app : ∀ x : F, σ x = x ^ h := fun x => iterateFrobenius_def 2 (2 * t) x
  have hσ_inv : ∀ x : F, σ (σ x) = x := fun x => by
    rw [hσ_app, hσ_app, ← pow_mul]
    have hm : h * h = 2 ^ (4 * t) := by
      dsimp only [h]; rw [← pow_add]; congr 1; omega
    rw [hm, ← hcard, FiniteField.pow_card]
  have hσ_ne : ∃ ω : F, σ ω ≠ ω := by
    by_contra hall; push Not at hall
    have : ∀ x : F, x ∈ K := fun x => (hK x).2 (by rw [← hσ_app]; exact hall x)
    have hge : Fintype.card F ≤ Fintype.card K :=
      Fintype.card_le_of_injective (fun x => ⟨x, this x⟩) (fun _ _ h => congrArg Subtype.val h)
    rw [hcard, hKcard] at hge
    have : 2 ^ (2 * t) < 2 ^ (4 * t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  let τ : K →+* K := iterateFrobenius K 2 t
  have hτ_app : ∀ x : K, τ x = x ^ r := fun x => iterateFrobenius_def 2 t x
  have hτ_inv : ∀ x : K, τ (τ x) = x := fun x => by
    rw [hτ_app, hτ_app, ← pow_mul]
    have hm : r * r = 2 ^ (2 * t) := by
      dsimp only [r]; rw [← pow_add]; congr 1; omega
    rw [hm, ← hKcard, FiniteField.pow_card]
  have hτ_ne : ∃ α : K, τ α ≠ α := by
    by_contra hall; push Not at hall
    have : ∀ x : K, x ∈ E := fun x => (hE x).2 (by rw [← hτ_app]; exact hall x)
    have hge : Fintype.card K ≤ Fintype.card E :=
      Fintype.card_le_of_injective (fun x => ⟨x, this x⟩) (fun _ _ h => congrArg Subtype.val h)
    rw [hKcard, hEcard] at hge
    have : 2 ^ t < 2 ^ (2 * t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- Existence of c ∈ F with c * σ c = 1 and c ≠ 1 (roots of X^(h+1) - 1 in F*).
  have hc_ex : ∃ c : F, c * σ c = 1 ∧ c ≠ 1 := by
    have hdiv : h + 1 ∣ Fintype.card F - 1 := by
      rw [hcard]
      have : 2 ^ (4 * t) = h * h := by dsimp only [h]; rw [← pow_add]; congr 1; omega
      rw [this]
      refine ⟨h - 1, ?_⟩
      have hpos : 1 ≤ h := Nat.one_le_pow _ _ (by norm_num)
      zify [hpos, show 1 ≤ h * h by nlinarith]
      ring
    have hcyc : IsCyclic Fˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    obtain ⟨k, hk⟩ := hdiv
    let u : Fˣ := g ^ k
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0; interval_cases k; simp at hk
      have h2m : 2 ≤ Fintype.card F := by
        rw [hcard]
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hord_u : orderOf u = h + 1 := by
      rw [orderOf_pow_of_dvd hk_pos.ne' (by rw [hord, hk]; exact dvd_mul_left _ _),
        hord, hk, Nat.mul_div_cancel _ hk_pos]
    have hu_ne : (u : F) ≠ 1 := by
      intro h1
      have : u = 1 := Units.ext h1
      rw [this, orderOf_one] at hord_u
      have : 4 ≤ h := by
        dsimp only [h]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨(u : F), ?_, hu_ne⟩
    rw [hσ_app, ← pow_succ']
    have := congrArg Units.val (hord_u ▸ pow_orderOf_eq_one u)
    simpa [Units.val_pow_eq_pow_val] using this
  obtain ⟨c, hc, hc1⟩ := hc_ex
  let AK : Finset K := A.image Subtype.val
  have hAK_card : #AK = #A := card_image_of_injective _ Subtype.val_injective
  have hAK_fix : ∀ a ∈ AK, τ a = a := by
    intro a ha
    simp only [AK, mem_image] at ha
    obtain ⟨b, _, rfl⟩ := ha
    rw [hτ_app]
    exact (hE b.1).1 b.2
  have hAK_sidon : AK.IsBabaiSosSidon :=
    hA_sidon.image_of_injective E.subtype.toAddMonoidHom Subtype.val_injective
  obtain ⟨W, hWcard, hW⟩ := exists_hermitian_good_finset σ hσ_ne K
    (fun x => by rw [hK x, hσ_app]) τ hτ_inv hτ_ne AK hAK_fix hAK_sidon
  obtain ⟨S₀, hS₀, hS₀card⟩ := WittTwo.exists_isBabaiSosSidon_normSection σ hσ_inv hc hc1 W hW
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hrank : Module.finrank (ZMod 2) F = 4 * t := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, ZMod.card] at this
    exact Nat.pow_right_injective (by norm_num) this.symm
  let eW : WittTwo F ≃+ (Fin (4 * t) → ZMod 4) := (WittTwo.addEquivPiZModFour hrank).symm
  let bF := Module.finBasisOfFinrankEq (ZMod 2) F hrank
  let eF : F ≃+ (Fin (4 * t) → ZMod 2) := bF.equivFun.toAddEquiv
  let eFF : (F × F) ≃+ (Fin (8 * t) → ZMod 2) :=
    (eF.prodCongr eF).trans
      { toFun := fun p i =>
          if hi : i.val < 4 * t then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - 4 * t, by omega⟩
        invFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun i => f ⟨i.val + 4 * t, by omega⟩)
        left_inv := fun p => Prod.ext (by ext i; simp [i.isLt])
          (by ext i; simp [show ¬ (i.val + 4 * t < 4 * t) by omega])
        right_inv := fun f => by
          ext i; dsimp; split_ifs with hi
          · rfl
          · congr 1; apply Fin.ext; dsimp; omega
        map_add' := fun p q => by ext i; dsimp; split_ifs <;> rfl }
  let eAll : (WittTwo F × F × F) ≃+ ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)) :=
    eW.prodCongr eFF
  refine ⟨S₀.image eAll, hS₀.image_of_injective eAll.toAddMonoidHom eAll.injective, ?_⟩
  rw [card_image_of_injective _ eAll.injective, hS₀card, hWcard, hAK_card, hcard, hKcard,
    ← mul_assoc, ← pow_add, show 4 * t + 2 * t = 6 * t by omega]

/-- **Main Hermitian norm-section theorem:** for every `t ≥ 1`, the group
`(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)` (of order `n = 2 ^ (16 t)`) carries a Babai–Sós Sidon set of
size `2 ^ (6 t + t / 2)` (and `2 ^ 7 = 128` for `t = 1`).
In particular:
* for every even `t = 2 s`, `#S = 2 ^ (13 s)` and `#S ^ 32 = n ^ 13` (exponent `13 / 32 = 0.40625`),
* for every `t ≥ 1`, `2 ^ 16 * #S ^ 32 ≥ n ^ 13` (i.e. `#S ≥ n ^ (13 / 32) / √2`),
strictly beating the `2`-torsion subgroup bound `n ^ (3 / 8) = n ^ 0.375` by `n ^ (1 / 32)`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_hermitian (t : ℕ) (ht : 1 ≤ t) :
    ∃ S : Finset ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (6 * t + t / 2) := by
  classical
  let F := GaloisField 2 (4 * t)
  have := Fintype.ofFinite F
  have hFcard : Fintype.card F = 2 ^ (4 * t) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (4 * t) (by omega)]
  let σ : F →+* F := iterateFrobenius F 2 (2 * t)
  have hσ_app : ∀ x : F, σ x = x ^ (2 ^ (2 * t)) := fun x => iterateFrobenius_def 2 (2 * t) x
  let K : Subfield F :=
    { carrier := {x : F | σ x = x}
      mul_mem' := fun hx hy => by change σ (_ * _) = _; rw [map_mul, hx, hy]
      one_mem' := map_one σ
      add_mem' := fun hx hy => by change σ (_ + _) = _; rw [map_add, hx, hy]
      zero_mem' := map_zero σ
      neg_mem' := fun hx => by change σ (-_) = _; rw [map_neg, hx]
      inv_mem' := fun {x} hx => by change σ x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
  have : Fintype K := Fintype.ofFinite K
  have hK : ∀ x : F, x ∈ K ↔ x ^ (2 ^ (2 * t)) = x := fun x => by
    change σ x = x ↔ _; rw [hσ_app]
  have hKcard : Fintype.card K = 2 ^ (2 * t) := by
    let S : Finset F := univ.filter fun x : F => x ^ (2 ^ (2 * t)) = x
    have hc := card_fixed_frob_pow (F := F) (d := 2 * t) (m := 4 * t) (by omega) hFcard ⟨2, by ring⟩
    have hEq : Fintype.card K = #S := by
      have hS : Fintype.card {x : F // x ∈ S} = #S := Fintype.card_of_subtype S (fun _ => Iff.rfl)
      rw [← hS]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, by simp [S, (hK x).1 hx]⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (hK x).2 (by simpa [S] using hx)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hEq, hc]
  let τ : K →+* K := iterateFrobenius K 2 t
  have hτ_app : ∀ x : K, τ x = x ^ (2 ^ t) := fun x => iterateFrobenius_def 2 t x
  let E : Subfield K :=
    { carrier := {x : K | τ x = x}
      mul_mem' := fun hx hy => by change τ (_ * _) = _; rw [map_mul, hx, hy]
      one_mem' := map_one τ
      add_mem' := fun hx hy => by change τ (_ + _) = _; rw [map_add, hx, hy]
      zero_mem' := map_zero τ
      neg_mem' := fun hx => by change τ (-_) = _; rw [map_neg, hx]
      inv_mem' := fun {x} hx => by change τ x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
  have : Fintype E := Fintype.ofFinite E
  have hE : ∀ x : K, x ∈ E ↔ x ^ (2 ^ t) = x := fun x => by
    change τ x = x ↔ _; rw [hτ_app]
  have hEcard : Fintype.card E = 2 ^ t := by
    let S : Finset K := univ.filter fun x : K => x ^ (2 ^ t) = x
    have hc := card_fixed_frob_pow (F := K) (d := t) (m := 2 * t) ht hKcard ⟨2, by ring⟩
    have hEq : Fintype.card E = #S := by
      have hS : Fintype.card {x : K // x ∈ S} = #S := Fintype.card_of_subtype S (fun _ => Iff.rfl)
      rw [← hS]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, by simp [S, (hE x).1 hx]⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (hE x).2 (by simpa [S] using hx)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hEq, hc]
  -- Build an additive Babai–Sós Sidon set A ⊆ E of size 2 ^ (t / 2).
  let s := t / 2
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · -- t = 1: s = 0, take A = {0} of size 1 = 2^0.
    obtain ⟨S, hS, hSc⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_hermitian_of_subfield ht hFcard
      K hK hKcard E hE hEcard {0} (by simp [Finset.IsBabaiSosSidon])
    exact ⟨S, hS, by rw [hSc, card_singleton, mul_one, show t / 2 = 0 from hs0, add_zero]⟩
  · -- t ≥ 2: embed G × G (G = 𝔽_{2^s}) additively into E and take cubicSidonFinset G.
    let G := GaloisField 2 s
    have := Fintype.ofFinite G
    let : Algebra (ZMod 2) E := ZMod.algebra E 2
    have hGcard : Fintype.card G = 2 ^ s := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 s hs_pos.ne']
    have hErank : Module.finrank (ZMod 2) E = t := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
      rw [hEcard, ZMod.card] at this
      exact Nat.pow_right_injective (by norm_num) this.symm
    have hGrank : Module.finrank (ZMod 2) G = s := GaloisField.finrank 2 hs_pos.ne'
    let bE := Module.finBasisOfFinrankEq (ZMod 2) E hErank
    let bG := Module.finBasisOfFinrankEq (ZMod 2) G hGrank
    let eE : E ≃+ (Fin t → ZMod 2) := bE.equivFun.toAddEquiv
    let eG : G ≃+ (Fin s → ZMod 2) := bG.equivFun.toAddEquiv
    let emb : (G × G) →+ E :=
      eE.symm.toAddMonoidHom.comp
        { toFun := fun p i =>
            if h1 : i.val < s then eG p.1 ⟨i.val, h1⟩
            else if h2 : i.val < 2 * s then eG p.2 ⟨i.val - s, by omega⟩
            else 0
          map_zero' := by ext i; dsimp; split_ifs <;> simp
          map_add' := fun p q => by ext i; dsimp; split_ifs <;> simp }
    have hemb_inj : Function.Injective emb := by
      intro p q hpq
      have hfun := eE.symm.injective hpq
      ext1
      · apply eG.injective; ext j
        have := congrFun hfun ⟨j.val, by omega⟩
        simpa [j.isLt] using this
      · apply eG.injective; ext j
        have := congrFun hfun ⟨j.val + s, by omega⟩
        simpa [show ¬ (j.val + s < s) by omega, show j.val + s < 2 * s by omega] using this
    let A : Finset E := (Finset.cubicSidonFinset G).image emb
    have hA_sidon : A.IsBabaiSosSidon :=
      (Finset.isBabaiSosSidon_cubicSidonFinset G).image_of_injective emb hemb_inj
    have hA_card : #A = 2 ^ s := by
      rw [card_image_of_injective _ hemb_inj, Finset.card_cubicSidonFinset, hGcard]
    obtain ⟨S, hS, hSc⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_hermitian_of_subfield ht hFcard
      K hK hKcard E hE hEcard A hA_sidon
    exact ⟨S, hS, by rw [hSc, hA_card, ← pow_add]⟩

/-- Power-bound form of `exists_isBabaiSosSidon_pi_zmod_four_two_hermitian`:
for every `t ≥ 1`, letting `n = |((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2))| = 2 ^ (16 * t)`,
there is a Babai–Sós Sidon set `S` with `2 ^ 16 * #S ^ 32 ≥ n ^ 13` (and `#S ^ 32 = n ^ 13` for
every even `t`). -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_pow_bound (t : ℕ) (ht : 1 ≤ t) :
    ∃ S : Finset ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)),
      S.IsBabaiSosSidon ∧
      (Fintype.card ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2))) ^ 13 ≤
        2 ^ 16 * #S ^ 32 := by
  obtain ⟨S, hS, hSc⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_hermitian t ht
  refine ⟨S, hS, ?_⟩
  have hn : Fintype.card ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)) = 2 ^ (16 * t) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  rw [hn, hSc, ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Strip corollary (left side, `b ≤ 8 t`):** passing to a coset of the subgroup
`(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ b` of index `2 ^ (8 t - b)` inside `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)`
gives a Babai–Sós Sidon set `S` with `2 ^ (6 t + t / 2) ≤ 2 ^ (8 t - b) * #S`.
For `7 t < b ≤ 8 t` (`1.75 a < b ≤ 2 a`), this strictly beats the `2`-torsion bound
`2 ^ ((4 t + b) / 2)`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_of_le (t b : ℕ) (ht : 1 ≤ t) (hb : b ≤ 8 * t) :
    ∃ S : Finset ((Fin (4 * t) → ZMod 4) × (Fin b → ZMod 2)),
      S.IsBabaiSosSidon ∧ 2 ^ (6 * t + t / 2) ≤ 2 ^ (8 * t - b) * #S := by
  classical
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_hermitian t ht
  let proj : ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)) →+ (Fin (8 * t - b) → ZMod 2) :=
    { toFun := fun p i => p.2 ⟨b + i.val, by omega⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcard_cod : Fintype.card (Fin (8 * t - b) → ZMod 2) = 2 ^ (8 * t - b) := by
    simp [ZMod.card]
  have hsum : ∑ c : Fin (8 * t - b) → ZMod 2, #(S₀.filter fun p => proj p = c) = #S₀ := by
    rw [← card_biUnion]
    · congr 1; ext p; simp
    · intro c₁ _ c₂ _ hne
      exact disjoint_left.2 fun p h1 h2 => hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hex : ∃ c : Fin (8 * t - b) → ZMod 2,
      #S₀ ≤ 2 ^ (8 * t - b) * #(S₀.filter fun p => proj p = c) := by
    by_contra hall; push Not at hall
    have hlt : ∑ c : Fin (8 * t - b) → ZMod 2,
        2 ^ (8 * t - b) * #(S₀.filter fun p => proj p = c) <
        ∑ _c : Fin (8 * t - b) → ZMod 2, #S₀ :=
      sum_lt_sum_of_nonempty univ_nonempty fun c _ => hall c
    rw [← mul_sum, hsum, sum_const, card_univ, hcard_cod, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := hex
  let Fset := S₀.filter fun p => proj p = c
  have hFne : Fset.Nonempty := by
    by_contra he
    have h0 : #Fset = 0 := by rw [Finset.not_nonempty_iff_eq_empty.1 he, card_empty]
    have hc' : #S₀ ≤ 2 ^ (8 * t - b) * #Fset := hc
    rw [h0, mul_zero, hS₀card] at hc'
    exact (Nat.pow_pos (by norm_num : 0 < 2)).not_ge hc'
  obtain ⟨p₀, hp₀⟩ := hFne
  have hp₀_eq : proj p₀ = c := (mem_filter.1 hp₀).2
  let trunc : ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)) →+
      ((Fin (4 * t) → ZMod 4) × (Fin b → ZMod 2)) :=
    { toFun := fun p => (p.1, fun i => p.2 ⟨i.val, by omega⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Set.InjOn (fun p => trunc (p - p₀)) (Fset : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : proj p₁ = c := (mem_filter.1 hp₁).2
    have h2 : proj p₂ = c := (mem_filter.1 hp₂).2
    have hsub := congrArg Prod.fst heq
    have hsub2 := congrArg Prod.snd heq
    ext i
    · have := congrFun hsub i; simpa [trunc] using sub_left_injective this
    · by_cases hi : i.val < b
      · have := congrFun hsub2 ⟨i.val, hi⟩; simpa [trunc] using sub_left_injective this
      · have e1 := congrFun h1 ⟨i.val - b, by omega⟩
        have e2 := congrFun h2 ⟨i.val - b, by omega⟩
        change p₁.2 ⟨b + (i.val - b), by omega⟩ = c ⟨i.val - b, by omega⟩ at e1
        change p₂.2 ⟨b + (i.val - b), by omega⟩ = c ⟨i.val - b, by omega⟩ at e2
        have hidx : (⟨b + (i.val - b), by omega⟩ : Fin (8 * t)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at e1 e2
        exact e1.trans e2.symm
  let S' := Fset.image fun p => p - p₀
  have hS'_sidon : S'.IsBabaiSosSidon := by
    intro a ha b' hb' c' hc' d hd hab
    simp only [S', mem_image] at ha hb' hc' hd
    obtain ⟨x₁, hx₁, rfl⟩ := ha
    obtain ⟨x₂, hx₂, rfl⟩ := hb'
    obtain ⟨x₃, hx₃, rfl⟩ := hc'
    obtain ⟨x₄, hx₄, rfl⟩ := hd
    have heq' : x₁ + x₂ = x₃ + x₄ := by
      have h1 := congrArg (fun z => z + 2 • p₀) hab
      have h2 : (x₁ - p₀) + (x₂ - p₀) + 2 • p₀ = x₁ + x₂ := by abel
      have h3 : (x₃ - p₀) + (x₄ - p₀) + 2 • p₀ = x₃ + x₄ := by abel
      rw [h2, h3] at h1; exact h1
    rcases hS₀ x₁ (mem_filter.1 hx₁).1 x₂ (mem_filter.1 hx₂).1 x₃ (mem_filter.1 hx₃).1
        x₄ (mem_filter.1 hx₄).1 heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  have htrunc_inj : Set.InjOn trunc (S' : Set _) := by
    intro a ha b hb h
    simp only [S', mem_coe, mem_image] at ha hb
    obtain ⟨x₁, hx₁, rfl⟩ := ha
    obtain ⟨x₂, hx₂, rfl⟩ := hb
    exact congrArg (fun p => p - p₀) (hinj hx₁ hx₂ h)
  refine ⟨S'.image trunc, ?_, ?_⟩
  · intro a ha b hb c' hc' d hd hab
    simp only [mem_image] at ha hb hc' hd
    obtain ⟨x₁, hx₁, rfl⟩ := ha
    obtain ⟨x₂, hx₂, rfl⟩ := hb
    obtain ⟨x₃, hx₃, rfl⟩ := hc'
    obtain ⟨x₄, hx₄, rfl⟩ := hd
    have hproj_eq : ∀ {x : (Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)},
        x ∈ S' → proj x = 0 := by
      intro x hx
      simp only [S', mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [map_sub, (mem_filter.1 hy).2, hp₀_eq, sub_self]
    have hsum_eq : x₁ + x₂ = x₃ + x₄ := by
      ext i
      · have := congrFun (congrArg Prod.fst hab) i; simpa [trunc] using this
      · by_cases hi : i.val < b
        · have := congrFun (congrArg Prod.snd hab) ⟨i.val, hi⟩; simpa [trunc] using this
        · have hidx : (⟨b + (i.val - b), by omega⟩ : Fin (8 * t)) = i := Fin.ext (by dsimp; omega)
          have e1 := congrFun (hproj_eq hx₁) ⟨i.val - b, by omega⟩
          have e2 := congrFun (hproj_eq hx₂) ⟨i.val - b, by omega⟩
          have e3 := congrFun (hproj_eq hx₃) ⟨i.val - b, by omega⟩
          have e4 := congrFun (hproj_eq hx₄) ⟨i.val - b, by omega⟩
          change x₁.2 ⟨b + (i.val - b), by omega⟩ = 0 at e1
          change x₂.2 ⟨b + (i.val - b), by omega⟩ = 0 at e2
          change x₃.2 ⟨b + (i.val - b), by omega⟩ = 0 at e3
          change x₄.2 ⟨b + (i.val - b), by omega⟩ = 0 at e4
          rw [hidx] at e1 e2 e3 e4
          simp [e1, e2, e3, e4]
    rcases hS'_sidon x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · rw [card_image_of_injOn htrunc_inj,
      show #S' = #Fset from card_image_of_injective _ (Equiv.subRight p₀).injective]
    exact hS₀card ▸ hc

/-- **Strip corollary (right side, `8 t ≤ b`):** embedding `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ (8 t)`
into `(ℤ / 4) ^ (4 t) × (ℤ / 2) ^ b` preserves the Sidon set of size `2 ^ (6 t + t / 2)`.
For `8 t ≤ b < 9 t` (`2 a ≤ b < 2.25 a`), this strictly beats the `2`-torsion bound
`2 ^ ((4 t + b) / 2)`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_of_ge (t b : ℕ) (ht : 1 ≤ t) (hb : 8 * t ≤ b) :
    ∃ S : Finset ((Fin (4 * t) → ZMod 4) × (Fin b → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (6 * t + t / 2) := by
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_hermitian t ht
  let emb : ((Fin (4 * t) → ZMod 4) × (Fin (8 * t) → ZMod 2)) →+
      ((Fin (4 * t) → ZMod 4) × (Fin b → ZMod 2)) :=
    { toFun := fun p => (p.1, fun i => if hi : i.val < 8 * t then p.2 ⟨i.val, hi⟩ else 0)
      map_zero' := by ext i <;> simp
      map_add' := fun p q => by
        ext i
        · rfl
        · dsimp; split_ifs <;> rfl }
  have hemb_inj : Function.Injective emb := by
    intro p q h
    ext i
    · exact congrFun (congrArg Prod.fst h) i
    · have := congrFun (congrArg Prod.snd h) ⟨i.val, by omega⟩
      simpa [emb, i.isLt] using this
  exact ⟨S₀.image emb, hS₀.image_of_injective emb hemb_inj,
    (card_image_of_injective _ hemb_inj).trans hS₀card⟩

/-- **General-`a` Hermitian theorem (removes `4 ∣ a`):** for every `a ≥ 4` and `b` with
`8 * (a / 4) ≤ b`, `(ℤ / 4) ^ a × (ℤ / 2) ^ b` contains a Babai–Sós Sidon set of size
`2 ^ (6 * (a / 4) + a / 8)`, obtained by embedding `(ℤ / 4) ^ (4 * (a / 4)) × (ℤ / 2) ^ b`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_of_any_a_ge (a b : ℕ) (ha : 4 ≤ a)
    (hb : 8 * (a / 4) ≤ b) :
    ∃ S : Finset ((Fin a → ZMod 4) × (Fin b → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (6 * (a / 4) + a / 8) := by
  let t := a / 4
  have ht : 1 ≤ t := by omega
  have h4t : 4 * t ≤ a := Nat.mul_div_le a 4
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_of_ge t b ht hb
  let emb : ((Fin (4 * t) → ZMod 4) × (Fin b → ZMod 2)) →+
      ((Fin a → ZMod 4) × (Fin b → ZMod 2)) :=
    { toFun := fun p => (fun i => if hi : i.val < 4 * t then p.1 ⟨i.val, hi⟩ else 0, p.2)
      map_zero' := by ext i <;> simp
      map_add' := fun p q => by
        ext i
        · dsimp; split_ifs <;> rfl
        · rfl }
  have hemb_inj : Function.Injective emb := by
    intro p q h
    ext i
    · have := congrFun (congrArg Prod.fst h) ⟨i.val, by omega⟩
      simpa [emb, i.isLt] using this
    · exact congrFun (congrArg Prod.snd h) i
  refine ⟨S₀.image emb, hS₀.image_of_injective emb hemb_inj, ?_⟩
  rw [card_image_of_injective _ hemb_inj, hS₀card, show t / 2 = a / 8 by omega]

/-- **General-`a` Hermitian theorem (left side, `b ≤ 8 * (a / 4)`):** for every `a ≥ 4` and
`b ≤ 8 * (a / 4)`, `(ℤ / 4) ^ a × (ℤ / 2) ^ b` contains a Babai–Sós Sidon set `S` with
`2 ^ (6 * (a / 4) + a / 8) ≤ 2 ^ (8 * (a / 4) - b) * #S`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_of_any_a_le (a b : ℕ) (ha : 4 ≤ a)
    (hb : b ≤ 8 * (a / 4)) :
    ∃ S : Finset ((Fin a → ZMod 4) × (Fin b → ZMod 2)),
      S.IsBabaiSosSidon ∧ 2 ^ (6 * (a / 4) + a / 8) ≤ 2 ^ (8 * (a / 4) - b) * #S := by
  let t := a / 4
  have ht : 1 ≤ t := by omega
  have h4t : 4 * t ≤ a := Nat.mul_div_le a 4
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_isBabaiSosSidon_pi_zmod_four_two_of_le t b ht hb
  let emb : ((Fin (4 * t) → ZMod 4) × (Fin b → ZMod 2)) →+
      ((Fin a → ZMod 4) × (Fin b → ZMod 2)) :=
    { toFun := fun p => (fun i => if hi : i.val < 4 * t then p.1 ⟨i.val, hi⟩ else 0, p.2)
      map_zero' := by ext i <;> simp
      map_add' := fun p q => by
        ext i
        · dsimp; split_ifs <;> rfl
        · rfl }
  have hemb_inj : Function.Injective emb := by
    intro p q h
    ext i
    · have := congrFun (congrArg Prod.fst h) ⟨i.val, by omega⟩
      simpa [emb, i.isLt] using this
    · exact congrFun (congrArg Prod.snd h) i
  refine ⟨S₀.image emb, hS₀.image_of_injective emb hemb_inj, ?_⟩
  rw [card_image_of_injective _ hemb_inj, ← show t / 2 = a / 8 by omega]
  exact hS₀card

end SidonHermitian
