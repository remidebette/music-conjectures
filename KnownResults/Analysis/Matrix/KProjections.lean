module

public import KnownResults.Analysis.Matrix.EqualProjections

/-!
# `k ≥ 3` Hermitian matrices summing to 1 with a common `E_t - E_t²`

Generalizes `Matrix.ThreeProjections` to any finite index type `τ` with `3 ≤ Fintype.card τ`:
if `E : τ → Matrix n n ℂ` are positive semidefinite Hermitian matrices with `∑ t, E t = 1` and
`E t - E t * E t = Z` for one common matrix `Z`, then:

1. `Matrix.KProjections.eigenvalues_mem`: every eigenvalue of every `E t` belongs to
   `{0, 1 / k, 1}` (where `k = Fintype.card τ`).
2. `Matrix.KProjections.trace_eq_div_add_nat`: there is `m : ℕ`
   (the multiplicity of `1 / k`, satisfying `(k - 1) / k² * m = Z.trace.re`) such that for every
   `t : τ` there is `r : ℕ` with `(E t).trace.re = m / k + r`.

The proof is identical to `ThreeProjections`: for any `0 < μ < 1 / 2`, an eigenvector `v ≠ 0` of
`E s` with eigenvalue `1 - μ` yields `‖v‖² = ∑ t, Re⟨v, E t v⟩ ≥ (1 - μ + (k - 1) * μ) ‖v‖² =
(1 + (k - 2) * μ) ‖v‖² > ‖v‖²`, contradiction since `k ≥ 3`.
-/

@[expose] public section

namespace Matrix

namespace KProjections

open EqualProjections
open scoped ComplexOrder MatrixOrder

variable {n τ : Type*} [Fintype n] [DecidableEq n] [Fintype τ] [DecidableEq τ]

omit [DecidableEq n] in
private lemma re_star_dotProduct_self_pos {u : n → ℂ} (hu : u ≠ 0) :
    0 < RCLike.re (star u ⬝ᵥ u) := by
  rcases (re_star_dotProduct_self_nonneg u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu
    refine dotProduct_star_self_eq_zero.1 ?_
    have h0 : (star u ⬝ᵥ u).im = 0 := by
      have := (RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg u)).2
      simpa using this
    exact Complex.ext (by simpa using h.symm) h0

omit [DecidableEq n] in
private lemma quad_of_Z_eig {E Z : Matrix n n ℂ} (hZ : E - E * E = Z)
    {u : n → ℂ} {μ : ℝ} (hZu : Z *ᵥ u = ((μ * (1 - μ) : ℝ) : ℂ) • u) :
    E *ᵥ (E *ᵥ u) - ((μ + (1 - μ) : ℝ) : ℂ) • (E *ᵥ u) + ((μ * (1 - μ) : ℝ) : ℂ) • u = 0 := by
  have h1 : E *ᵥ u - E *ᵥ (E *ᵥ u) = ((μ * (1 - μ) : ℝ) : ℂ) • u := by
    rw [← hZ, sub_mulVec, ← mulVec_mulVec] at hZu
    exact hZu
  ext j
  have hj := congrFun h1 j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
  push_cast at hj ⊢
  linear_combination -hj

/-- **Every eigenvalue of every `E t` belongs to `{0, 1 / k, 1}`** for `k = Fintype.card τ ≥ 3`. -/
theorem eigenvalues_mem (hk : 3 ≤ Fintype.card τ)
    (E : τ → Matrix n n ℂ) (Z : Matrix n n ℂ)
    (hH : ∀ t, (E t).IsHermitian)
    (hpsd : ∀ t, ∀ v : n → ℂ, 0 ≤ RCLike.re (star v ⬝ᵥ (E t *ᵥ v)))
    (hZ : ∀ t, E t - E t * E t = Z)
    (hsum : ∑ t, E t = 1)
    (t : τ) (i : n) :
    (hH t).eigenvalues i = 0 ∨ (hH t).eigenvalues i = 1 / (Fintype.card τ : ℝ) ∨
      (hH t).eigenvalues i = 1 := by
  set k : ℕ := Fintype.card τ
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsum_re : ∀ v : n → ℂ, ∑ s : τ, RCLike.re (star v ⬝ᵥ (E s *ᵥ v)) = RCLike.re (star v ⬝ᵥ v) := by
    intro v
    have h1 : (∑ s : τ, E s) *ᵥ v = v := by rw [hsum, one_mulVec]
    calc ∑ s : τ, RCLike.re (star v ⬝ᵥ (E s *ᵥ v))
        = RCLike.re (star v ⬝ᵥ (∑ s : τ, E s *ᵥ v)) := by
            rw [dotProduct_sum, map_sum]
      _ = RCLike.re (star v ⬝ᵥ ((∑ s : τ, E s) *ᵥ v)) := by
            congr 2; ext j; simp [mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
      _ = RCLike.re (star v ⬝ᵥ v) := by rw [h1]
  -- Helper: no eigenvector of any `E s` can have eigenvalue `1 - μ` for `0 < μ < 1 / 2`.
  have hno_upper : ∀ {s : τ} {v : n → ℂ} {μ : ℝ}, v ≠ 0 → 0 < μ → μ < 1 / 2 →
      E s *ᵥ v = ((1 - μ : ℝ) : ℂ) • v → False := by
    intro s v μ hv hμ0 hμ1 hEv
    have hZv : Z *ᵥ v = ((μ * (1 - μ) : ℝ) : ℂ) • v := by
      rw [← hZ s, sub_mulVec, ← mulVec_mulVec, hEv, mulVec_smul, hEv]
      ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hge : ∀ s' : τ, μ * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (E s' *ᵥ v)) := fun s' =>
      le_re_of_quadratic (hH s') (by linarith : μ < 1 - μ) (quad_of_Z_eig (hZ s') hZv)
    have hself : RCLike.re (star v ⬝ᵥ (E s *ᵥ v)) = (1 - μ) * RCLike.re (star v ⬝ᵥ v) := by
      rw [hEv, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
    have hrest : ∑ s' ∈ Finset.univ.erase s, μ * RCLike.re (star v ⬝ᵥ v) ≤
        ∑ s' ∈ Finset.univ.erase s, RCLike.re (star v ⬝ᵥ (E s' *ᵥ v)) :=
      Finset.sum_le_sum fun s' _ => hge s'
    have htot := hsum_re v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hself] at htot
    have hcard_er : (Finset.univ.erase s).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hrest
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega); simpa using this
    rw [hcast] at hrest
    have hpos := re_star_dotProduct_self_pos hv
    nlinarith [mul_pos (show (0 : ℝ) < (k : ℝ) - 2 by linarith) hμ0]
  set l := (hH t).eigenvalues i
  set u : n → ℂ := ⇑((hH t).eigenvectorBasis i)
  have hu : E t *ᵥ u = (l : ℂ) • u := by
    rw [(hH t).mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hu0 : u ≠ 0 := fun h => ((hH t).eigenvectorBasis.orthonormal.ne_zero i) (by
    ext j; exact congrFun h j)
  have hpos : 0 < RCLike.re (star u ⬝ᵥ u) := re_star_dotProduct_self_pos hu0
  have hl_ge0 : 0 ≤ l := by
    have h1 := hpsd t u
    rw [hu, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex] at h1
    nlinarith
  have hl_le1 : l ≤ 1 := by
    have h1 : RCLike.re (star u ⬝ᵥ (E t *ᵥ u)) ≤ RCLike.re (star u ⬝ᵥ u) := by
      rw [← hsum_re u]
      exact Finset.single_le_sum (fun s _ => hpsd s u) (Finset.mem_univ t)
    rw [hu, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex] at h1
    nlinarith
  by_cases h0 : l = 0
  · exact Or.inl h0
  by_cases h1 : l = 1
  · exact Or.inr (Or.inr h1)
  have hl0 : 0 < l := lt_of_le_of_ne hl_ge0 (Ne.symm h0)
  have hl1 : l < 1 := lt_of_le_of_ne hl_le1 h1
  set μ := min l (1 - l)
  have hμ0 : 0 < μ := lt_min hl0 (by linarith)
  have hμ_le : μ ≤ 1 / 2 := by
    dsimp [μ]; rcases le_total l (1 - l) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hZu : Z *ᵥ u = ((μ * (1 - μ) : ℝ) : ℂ) • u := by
    have hμ_eq : μ * (1 - μ) = l * (1 - l) := by
      dsimp [μ]; rcases le_total l (1 - l) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; ring
    rw [hμ_eq, ← hZ t, sub_mulVec, ← mulVec_mulVec, hu, mulVec_smul, hu]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  -- Eliminate `μ = 1 / 2`.
  by_cases hμ_half : μ = 1 / 2
  · exfalso
    have heq_half : ∀ s : τ, E s *ᵥ u = ((1 / 2 : ℝ) : ℂ) • u := by
      intro s
      have hq := quad_of_Z_eig (hZ s) hZu
      rw [hμ_half] at hq
      set w := E s *ᵥ u - ((1 / 2 : ℝ) : ℂ) • u
      have hw : E s *ᵥ w - ((1 / 2 : ℝ) : ℂ) • w = 0 := by
        ext j
        have hj := congrFun hq j
        simp only [w, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul] at hj ⊢
        push_cast at hj ⊢
        linear_combination hj
      have hw0 : star w ⬝ᵥ w = 0 := by
        have ew : star w = star (E s *ᵥ u) - ((1 / 2 : ℝ) : ℂ) • star u := by
          simp only [w, star_sub, star_smul,
            show star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) from Complex.conj_ofReal _]
        rw [ew, sub_dotProduct, smul_dotProduct, star_mulVec_dotProduct (hH s)]
        have : E s *ᵥ w = ((1 / 2 : ℝ) : ℂ) • w := sub_eq_zero.1 hw
        rw [this, dotProduct_smul, smul_eq_mul, sub_self]
      exact sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 hw0)
    have htot := hsum_re u
    have hterm : ∀ s : τ, RCLike.re (star u ⬝ᵥ (E s *ᵥ u)) = (1 / 2 : ℝ) * RCLike.re (star u ⬝ᵥ u) := fun s => by
      rw [heq_half s, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
    rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
    nlinarith
  have hμ_lt_half : μ < 1 / 2 := lt_of_le_of_ne hμ_le hμ_half
  -- Eliminate `1 / k < μ < 1 / 2`.
  have hμ_le_inv : μ ≤ 1 / (k : ℝ) := by
    by_contra hgt; push Not at hgt
    have hge : ∀ s : τ, μ * RCLike.re (star u ⬝ᵥ u) ≤ RCLike.re (star u ⬝ᵥ (E s *ᵥ u)) := fun s =>
      le_re_of_quadratic (hH s) (by linarith : μ < 1 - μ) (quad_of_Z_eig (hZ s) hZu)
    have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hge s
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_re u] at hsum_le
    have h1 : (1 : ℝ) < (k : ℝ) * μ := by
      have := mul_lt_mul_of_pos_left hgt hkpos
      field_simp [hkpos.ne'] at this; linarith
    nlinarith
  -- Eliminate `0 < μ < 1 / k`.
  have hμ_eq_inv : μ = 1 / (k : ℝ) := by
    by_contra hne; have hμ_lt : μ < 1 / (k : ℝ) := lt_of_le_of_ne hμ_le_inv hne
    by_cases hall : ∀ s : τ, E s *ᵥ u = (μ : ℂ) • u
    · have htot := hsum_re u
      have hterm : ∀ s : τ, RCLike.re (star u ⬝ᵥ (E s *ᵥ u)) = μ * RCLike.re (star u ⬝ᵥ u) := fun s => by
        rw [hall s, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
      rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
      have h1 : (k : ℝ) * μ < 1 := by
        have := mul_lt_mul_of_pos_left hμ_lt hkpos
        field_simp [hkpos.ne'] at this; linarith
      nlinarith
    · push Not at hall
      obtain ⟨s, hs⟩ := hall
      set v := E s *ᵥ u - (μ : ℂ) • u
      have hv0 : v ≠ 0 := sub_ne_zero.2 hs
      have hEv : E s *ᵥ v = ((1 - μ : ℝ) : ℂ) • v := by
        have hq := quad_of_Z_eig (hZ s) hZu
        ext j
        have hj := congrFun hq j
        simp only [v, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul] at hj ⊢
        push_cast at hj ⊢
        linear_combination hj
      exact hno_upper hv0 hμ0 hμ_lt_half hEv
  -- Now `μ = 1 / k`, so `l = 1 / k` or `l = 1 - 1 / k`; rule out `1 - 1 / k` via `hno_upper`.
  rcases le_total l (1 - l) with h | h
  · right; left; have : l = μ := (min_eq_left h).symm; linarith
  · exfalso
    have hl_eq : l = 1 - μ := by
      have : 1 - l = μ := (min_eq_right h).symm; linarith
    rw [hl_eq] at hu
    exact hno_upper hu0 hμ0 hμ_lt_half hu

/-- **Trace identity:** for `k = Fintype.card τ ≥ 3`, there is `m : ℕ` such that
`(m : ℝ) = (k² / (k - 1)) * Z.trace.re` and for every `t : τ`, there is `r : ℕ` with
`(E t).trace.re = m / k + r`. -/
theorem trace_eq_div_add_nat (hk : 3 ≤ Fintype.card τ)
    (E : τ → Matrix n n ℂ) (Z : Matrix n n ℂ)
    (hH : ∀ t, (E t).IsHermitian)
    (hpsd : ∀ t, ∀ v : n → ℂ, 0 ≤ RCLike.re (star v ⬝ᵥ (E t *ᵥ v)))
    (hZ : ∀ t, E t - E t * E t = Z)
    (hsum : ∑ t, E t = 1) :
    ∃ m : ℕ, (m : ℝ) = ((Fintype.card τ : ℝ) ^ 2 / ((Fintype.card τ : ℝ) - 1)) * (Z.trace).re ∧
      ∀ t, ∃ r : ℕ, (E t).trace.re = (m : ℝ) / (Fintype.card τ : ℝ) + (r : ℝ) := by
  classical
  set k : ℕ := Fintype.card τ
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have htr_E : ∀ t, (E t).trace.re = ∑ i : n, (hH t).eigenvalues i := fun t => by
    have := (hH t).trace_eq_sum_eigenvalues
    rw [this]; simp [Complex.re_sum]
  have htr_sq : ∀ t, (E t * E t).trace.re = ∑ i : n, ((hH t).eigenvalues i) ^ 2 := fun t => by
    have hspec := (hH t).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hmul : E t * E t = ((hH t).eigenvectorUnitary : Matrix n n ℂ) *
        (diagonal (RCLike.ofReal ∘ fun i => ((hH t).eigenvalues i) ^ 2)) *
        (star ((hH t).eigenvectorUnitary : Matrix n n ℂ)) := by
      conv_lhs => rw [hspec]
      calc ((hH t).eigenvectorUnitary : Matrix n n ℂ) *
            diagonal (RCLike.ofReal ∘ (hH t).eigenvalues) *
            star ((hH t).eigenvectorUnitary : Matrix n n ℂ) *
            (((hH t).eigenvectorUnitary : Matrix n n ℂ) *
            diagonal (RCLike.ofReal ∘ (hH t).eigenvalues) *
            star ((hH t).eigenvectorUnitary : Matrix n n ℂ))
          = ((hH t).eigenvectorUnitary : Matrix n n ℂ) *
            diagonal (RCLike.ofReal ∘ (hH t).eigenvalues) *
            (star ((hH t).eigenvectorUnitary : Matrix n n ℂ) * ((hH t).eigenvectorUnitary : Matrix n n ℂ)) *
            diagonal (RCLike.ofReal ∘ (hH t).eigenvalues) *
            star ((hH t).eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = ((hH t).eigenvectorUnitary : Matrix n n ℂ) *
            (diagonal (RCLike.ofReal ∘ (hH t).eigenvalues) * diagonal (RCLike.ofReal ∘ (hH t).eigenvalues)) *
            star ((hH t).eigenvectorUnitary : Matrix n n ℂ) := by
            rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((hH t).eigenvectorUnitary : Matrix n n ℂ) *
            diagonal (RCLike.ofReal ∘ fun i => ((hH t).eigenvalues i) ^ 2) *
            star ((hH t).eigenvectorUnitary : Matrix n n ℂ) := by
            rw [diagonal_mul_diagonal]
            congr 3; ext j; simp [sq]
    rw [hmul, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
    simp [Complex.re_sum, show ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 from fun r => by norm_cast]
  have htr_Z : ∀ t, Z.trace.re = ∑ i : n, ((hH t).eigenvalues i - ((hH t).eigenvalues i) ^ 2) := fun t => by
    rw [← hZ t, trace_sub, Complex.sub_re, htr_E t, htr_sq t, ← Finset.sum_sub_distrib]
  have hne : Nonempty τ := Fintype.card_pos_iff.1 (by omega)
  let t₀ := Classical.arbitrary τ
  let mOf : τ → ℕ := fun t => (Finset.univ.filter fun i : n => (hH t).eigenvalues i = 1 / (k : ℝ)).card
  let rOf : τ → ℕ := fun t => (Finset.univ.filter fun i : n => (hH t).eigenvalues i = 1).card
  set c : ℝ := ((k : ℝ) - 1) / (k : ℝ) ^ 2
  have hc_pos : 0 < c := div_pos hk1pos (sq_pos_of_pos hkpos)
  have hZ_eq : ∀ t, Z.trace.re = c * (mOf t : ℝ) := by
    intro t
    rw [htr_Z t]
    have hterm : ∀ i : n,
        (hH t).eigenvalues i - ((hH t).eigenvalues i) ^ 2 =
          if (hH t).eigenvalues i = 1 / (k : ℝ) then c else 0 := by
      intro i
      rcases eigenvalues_mem hk E Z hH hpsd hZ hsum t i with h | h | h
      · rw [h, ite_eq_right (by positivity)]; ring
      · rw [h, ite_eq_left rfl]; dsimp [c]; change 1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 = ((k : ℝ) - 1) / (k : ℝ) ^ 2
        field_simp [hkpos.ne']
      · rw [h, ite_eq_right (by
          intro heq
          have : (k : ℝ) = 1 := by field_simp [hkpos.ne'] at heq; linarith
          linarith)]; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  refine ⟨mOf t₀, ?_, fun t => ⟨rOf t, ?_⟩⟩
  · rw [hZ_eq t₀]; dsimp [c]; field_simp [hkpos.ne', hk1pos.ne']
  · have hm_eq : mOf t = mOf t₀ := by
      have h1 := (hZ_eq t).symm.trans (hZ_eq t₀)
      have h2 : (mOf t : ℝ) = (mOf t₀ : ℝ) := mul_left_cancel₀ hc_pos.ne' h1
      exact_mod_cast h2
    rw [htr_E t]
    have hterm : ∀ i : n,
        (hH t).eigenvalues i =
          (if (hH t).eigenvalues i = 1 / (k : ℝ) then 1 / (k : ℝ) else 0) +
          (if (hH t).eigenvalues i = 1 then (1 : ℝ) else 0) := by
      intro i
      have hne1 : (1 : ℝ) / (k : ℝ) ≠ 1 := by
        intro heq; have : (k : ℝ) = 1 := by field_simp [hkpos.ne'] at heq; linarith
        linarith
      rcases eigenvalues_mem hk E Z hH hpsd hZ hsum t i with h | h | h
      · simp [h]
      · rw [h, ite_eq_left rfl, ite_eq_right hne1, add_zero]
      · rw [h, ite_eq_right hne1.symm, ite_eq_left rfl, zero_add]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    change (mOf t : ℝ) * (1 / (k : ℝ)) + (rOf t : ℝ) * 1 = (mOf t₀ : ℝ) / (k : ℝ) + (rOf t : ℝ)
    rw [hm_eq]; ring

end KProjections

end Matrix
