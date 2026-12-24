module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Projections that differ only on the diagonal blocks are equal

Let `k > 0` and let `D_t`, for `t` in a set of at least 3 indices, be Hermitian matrices with
`k D_t - D_t² = Z` for one matrix `Z`, with `∑_t D_t ≤ k` and every `D_t < k` as quadratic forms.
Then all the `D_t` are equal (`TilingCanons.EqualProjections.eq_of_sum_le`).

In Uyar's setting `Q_t = D_t + E` are `k` times orthogonal projections, `D_t` their parts on the
diagonal blocks and `E` the common rest, and `Z` is the diagonal part of `E²`: the lemma says that
the `Q_t` coincide.

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 4 p. 6.

**The proof.** Let `u` be an eigenvector of `D_t` with eigenvalue `λ`. Then `Z u = λ (k - λ) u`,
so for every `s` the vector `u` is killed by `(D_s - λ)(D_s - (k - λ))`, and the quadratic form of
`D_s` at `u` is at least the smaller root times `|u|²` (`le_re_of_quadratic`). If `λ > k / 2`,
summing over `s` gives more than `k |u|²`. So `k / 2 - D_t` is positive semidefinite, with square
`k² / 4 - Z`, the same for every `t`; a positive semidefinite square root is unique. Uyar's proof
splits instead along the eigenspaces of `Z`.
-/

@[expose] public section

namespace TilingCanons

namespace EqualProjections

open Matrix Unitary
open scoped ComplexOrder MatrixOrder

variable {n τ : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem star_mulVec_dotProduct {D : Matrix n n ℂ} (hD : D.IsHermitian) (u v : n → ℂ) :
    star (D *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (D *ᵥ v) := by
  rw [star_mulVec, hD.eq, ← dotProduct_mulVec]

omit [DecidableEq n] in
theorem re_star_dotProduct_self_nonneg (v : n → ℂ) : 0 ≤ RCLike.re (star v ⬝ᵥ v) :=
  RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg v) |>.1

omit [DecidableEq n] in
/-- **The quadratic form at a vector killed by `(D - m)(D - M)`**, for `m < M` real, is at least
`m |u|²`. -/
theorem le_re_of_quadratic {D : Matrix n n ℂ} (hD : D.IsHermitian) {u : n → ℂ} {m M : ℝ}
    (hmM : m < M) (h : D *ᵥ (D *ᵥ u) - ((m + M : ℝ) : ℂ) • (D *ᵥ u) + ((m * M : ℝ) : ℂ) • u = 0) :
    m * RCLike.re (star u ⬝ᵥ u) ≤ RCLike.re (star u ⬝ᵥ (D *ᵥ u)) := by
  set v := D *ᵥ u - (m : ℂ) • u
  have hv : D *ᵥ v = (M : ℂ) • v := by
    simp only [v, mulVec_sub, mulVec_smul]
    have := congrArg (· + ((m + M : ℝ) : ℂ) • (D *ᵥ u) - ((m * M : ℝ) : ℂ) • u) h
    simp only [zero_add] at this
    rw [show D *ᵥ (D *ᵥ u) = ((m + M : ℝ) : ℂ) • (D *ᵥ u) - ((m * M : ℝ) : ℂ) • u by
      rw [← this]; abel]
    push_cast
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e1 : star v = star (D *ᵥ u) - (m : ℂ) • star u := by
    simp only [v]
    rw [star_sub, star_smul, show star (m : ℂ) = (m : ℂ) from Complex.conj_ofReal m]
  have h1 : star v ⬝ᵥ v = ((M - m : ℝ) : ℂ) * (star u ⬝ᵥ v) := by
    rw [e1, sub_dotProduct, smul_dotProduct, star_mulVec_dotProduct hD, hv, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h2 : star u ⬝ᵥ v = star u ⬝ᵥ (D *ᵥ u) - (m : ℂ) * (star u ⬝ᵥ u) := by
    simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h3 := re_star_dotProduct_self_nonneg v
  rw [h1, h2, RCLike.re_to_complex, Complex.re_ofReal_mul] at h3
  have h4 : 0 ≤ (star u ⬝ᵥ (D *ᵥ u) - (m : ℂ) * (star u ⬝ᵥ u)).re := by
    by_contra hneg
    have hneg' := not_le.1 hneg
    nlinarith
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at h4
  simp only [RCLike.re_to_complex]
  linarith

/-- **Lemma 4.** -/
theorem eq_of_sum_le (T : Finset τ) (hT : 3 ≤ T.card) (D : τ → Matrix n n ℂ) (Z : Matrix n n ℂ)
    {k : ℝ} (hH : ∀ t ∈ T, (D t).IsHermitian) (hZ : ∀ t ∈ T, (k : ℂ) • D t - D t * D t = Z)
    (hsum : ∀ v : n → ℂ,
      RCLike.re (star v ⬝ᵥ ((∑ t ∈ T, D t) *ᵥ v)) ≤ k * RCLike.re (star v ⬝ᵥ v))
    (hlt : ∀ t ∈ T, ∀ v : n → ℂ, v ≠ 0 →
      RCLike.re (star v ⬝ᵥ (D t *ᵥ v)) < k * RCLike.re (star v ⬝ᵥ v)) :
    ∀ t ∈ T, ∀ s ∈ T, D t = D s := by
  classical
  -- every eigenvalue of every `D t` is at most `k / 2`
  have heig : ∀ t (ht : t ∈ T) i, (hH t ht).eigenvalues i ≤ k / 2 := by
    intro t ht i
    by_contra hlam
    have hlam' : k / 2 < (hH t ht).eigenvalues i := not_le.1 hlam
    set l := (hH t ht).eigenvalues i
    set u : n → ℂ := ⇑((hH t ht).eigenvectorBasis i)
    have hu : D t *ᵥ u = (l : ℂ) • u := by
      rw [(hH t ht).mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hu0 : u ≠ 0 := fun h => ((hH t ht).eigenvectorBasis.orthonormal.ne_zero i) (by
      ext j
      exact congrFun h j)
    have hpos : 0 < RCLike.re (star u ⬝ᵥ u) := by
      rcases (re_star_dotProduct_self_nonneg u).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hu0
        refine dotProduct_star_self_eq_zero.1 ?_
        have h0 : (star u ⬝ᵥ u).im = 0 := by
          have := (RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg u)).2
          simpa using this
        exact Complex.ext (by simpa using h.symm) h0
    have hZu : Z *ᵥ u = ((k * l - l * l : ℝ) : ℂ) • u := by
      rw [← hZ t ht, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hu, mulVec_smul, hu]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hsb : ∀ s ∈ T, (k - l) * RCLike.re (star u ⬝ᵥ u) ≤ RCLike.re (star u ⬝ᵥ (D s *ᵥ u)) := by
      intro s hs
      refine le_re_of_quadratic (m := k - l) (M := l) (hH s hs) (by linarith) ?_
      have h1 : D s *ᵥ (D s *ᵥ u) = (k : ℂ) • (D s *ᵥ u) - Z *ᵥ u := by
        rw [← hZ s hs, sub_mulVec, smul_mulVec, mulVec_mulVec]
        abel
      rw [h1, hZu]
      push_cast
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have htt : RCLike.re (star u ⬝ᵥ (D t *ᵥ u)) = l * RCLike.re (star u ⬝ᵥ u) := by
      rw [hu, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, RCLike.re_to_complex,
        Complex.re_ofReal_mul]
    have hsumu : RCLike.re (star u ⬝ᵥ ((∑ s ∈ T, D s) *ᵥ u)) =
        ∑ s ∈ T, RCLike.re (star u ⬝ᵥ (D s *ᵥ u)) := by
      rw [sum_mulVec, dotProduct_sum, map_sum]
    have hlow : l * RCLike.re (star u ⬝ᵥ u) + (T.card - 1) * ((k - l) * RCLike.re (star u ⬝ᵥ u)) ≤
        RCLike.re (star u ⬝ᵥ ((∑ s ∈ T, D s) *ᵥ u)) := by
      rw [hsumu, ← Finset.add_sum_erase T _ ht, htt]
      have h2 := Finset.card_nsmul_le_sum (T.erase t) _ _ fun s hs' =>
        hsb s (Finset.mem_of_mem_erase hs')
      rw [Finset.card_erase_of_mem ht, nsmul_eq_mul] at h2
      have h3 : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by lia : 1 ≤ T.card)]; simp
      rw [h3] at h2
      linarith
    have hup := hsum u
    have hlt' := hlt t ht u hu0
    rw [htt] at hlt'
    have hT' : (3 : ℝ) ≤ T.card := by exact_mod_cast hT
    have hkl : l < k := lt_of_mul_lt_mul_right hlt' hpos.le
    nlinarith
  -- so `k / 2 - D t` is positive semidefinite
  have hS : ∀ t (ht : t ∈ T), 0 ≤ ((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t := by
    intro t ht
    rw [nonneg_iff_posSemidef]
    have hspec := (hH t ht).spectral_theorem
    have h1 : ((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t =
        conjStarAlgAut ℂ _ (hH t ht).eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ fun i => k / 2 - (hH t ht).eigenvalues i)) := by
      conv_lhs => rw [hspec]
      rw [show diagonal (RCLike.ofReal ∘ fun i => k / 2 - (hH t ht).eigenvalues i) =
          ((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
            diagonal (RCLike.ofReal ∘ (hH t ht).eigenvalues) by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]]
      rw [map_sub, map_smul, map_one]
    rw [h1]
    simp only [conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
      posSemidef_diagonal_iff, Function.comp_apply]
    intro i
    have := heig t ht i
    exact RCLike.ofReal_nonneg.2 (by linarith)
  -- with the same square, they are equal
  have hsq : ∀ t ∈ T, (((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t) *
      (((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t) =
        ((k ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Z := by
    intro t ht
    rw [← hZ t ht]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul]
    rw [show ((k / 2 : ℝ) : ℂ) * ((k / 2 : ℝ) : ℂ) = ((k ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (k : ℂ) • D t = ((k / 2 : ℝ) : ℂ) • D t + ((k / 2 : ℝ) : ℂ) • D t by
        rw [← add_smul]; push_cast; ring_nf]
    abel
  have hsqrt : ∀ t (ht : t ∈ T), CFC.sqrt (((k ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Z) =
      ((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t := by
    intro t ht
    have h0 : 0 ≤ ((k ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Z := by
      rw [← hsq t ht]
      have hsa : IsSelfAdjoint (((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t) :=
        (hS t ht).isSelfAdjoint
      have := star_mul_self_nonneg (((k / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D t)
      rwa [hsa.star_eq] at this
    exact (CFC.sqrt_eq_iff _ _ h0 (hS t ht)).2 (hsq t ht)
  intro t ht s hs
  have := (hsqrt t ht).symm.trans (hsqrt s hs)
  simpa using this

end EqualProjections

end TilingCanons
