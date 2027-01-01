module

public import MusicConjectures.Metre.SevenTwenty.KProjections

/-!
# Projections that differ only in their diagonal blocks

Let `Q t`, `t : τ`, be `k ≥ 3` Hermitian projections on a finite index set cut into `k` blocks (`grp`). Suppose that
outside the diagonal blocks they have the same entries, and that their diagonal blocks add up to the identity.
Then (`exists_re_trace_block`) there are one natural number `m` and natural numbers `r u t` with

`tr (block u of Q t) = m / k + r u t`,

the same `m` for all the blocks and all the projections: `m` counts the eigenvalues `1 / k` of a block and `r u t` its
eigenvalues `1`; there are no others but `0` (`eigenvalues_blockPart`). The numbers `r u t` of a block are all `0`
exactly when this block of every `Q t` is `1 / k` times the identity.

This is the matrix part of the argument on the classes of a spectral pair modulo a prime
(`SpectralSinglePrimeBlocks.lean`), on its own; `KProjections.lean` has the two steps it starts from.
-/

@[expose] public section

namespace Matrix

namespace KProjections

open scoped ComplexOrder

variable {n τ : Type*} [Fintype n] [DecidableEq n] [Fintype τ] [DecidableEq τ]

/-- The diagonal blocks of a matrix, for the blocks given by `grp`. -/
def blockPart (grp : n → τ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => if grp i = grp j then X i j else 0

section

variable {grp : n → τ}

omit [Fintype n] [DecidableEq n] [Fintype τ] in
theorem blockPart_apply_of_eq {X : Matrix n n ℂ} {i j : n} (h : grp i = grp j) :
    blockPart grp X i j = X i j := by simp [blockPart, h]

omit [Fintype n] [DecidableEq n] [Fintype τ] in
theorem blockPart_apply_of_ne {X : Matrix n n ℂ} {i j : n} (h : grp i ≠ grp j) :
    blockPart grp X i j = 0 := by simp [blockPart, h]

omit [Fintype n] [DecidableEq n] [Fintype τ] in
theorem isHermitian_blockPart {X : Matrix n n ℂ} (h : X.IsHermitian) : (blockPart grp X).IsHermitian := by
  ext i j
  rw [conjTranspose_apply]
  by_cases hij : grp i = grp j
  · rw [blockPart_apply_of_eq hij, blockPart_apply_of_eq hij.symm]
    exact h.apply i j
  · rw [blockPart_apply_of_ne hij, blockPart_apply_of_ne (Ne.symm hij), star_zero]

omit [DecidableEq n] [Fintype τ] [DecidableEq τ] in
/-- A product of a matrix of diagonal blocks and a matrix without them has no diagonal blocks. -/
private theorem mul_apply_eq_zero {X Y : Matrix n n ℂ}
    (h : ∀ i l j, grp i = grp j → X i l = 0 ∨ Y l j = 0) {i j : n} (hij : grp i = grp j) : (X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ => by rcases h i l j hij with h | h <;> simp [h]

omit [DecidableEq n] in
theorem posSemidef_blockPart {X : Matrix n n ℂ} (h : X.PosSemidef) : (blockPart grp X).PosSemidef := by
  classical
  have h1 : blockPart grp X = ∑ u, (diagonal fun i => if grp i = u then (1 : ℂ) else 0)ᴴ * X *
      diagonal fun i => if grp i = u then (1 : ℂ) else 0 := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply, blockPart, of_apply]
    rw [Finset.sum_eq_single (grp i) (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
    by_cases hij : grp i = grp j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [h1]
  exact posSemidef_sum _ fun u _ => h.conjTranspose_mul_mul_same _

/-- A polynomial identity for a Hermitian matrix can be checked on its eigenvalues. -/
private theorem eq_zero_of_mulVec_eigenvectorBasis {X W : Matrix n n ℂ} (hX : X.IsHermitian)
    (h : ∀ i, W *ᵥ (hX.eigenvectorBasis i).ofLp = 0) : W = 0 := by
  have h1 : W * (hX.eigenvectorUnitary : Matrix n n ℂ) = 0 := by
    ext i j
    have h2 := congrFun (h j) i
    rw [← hX.eigenvectorUnitary_mulVec, mulVec_mulVec, mulVec_single_one] at h2
    exact h2
  have h3 := congrArg (· * star (hX.eigenvectorUnitary : Matrix n n ℂ)) h1
  simpa [Matrix.mul_assoc] using h3

end

variable {grp : n → τ} {Q : τ → Matrix n n ℂ}

section Setting

variable (hQH : ∀ t, (Q t).IsHermitian) (hQ2 : ∀ t, Q t * Q t = Q t)
  (hoff : ∀ s t i j, grp i ≠ grp j → Q s i j = Q t i j)
  (hsum : ∀ i j, grp i = grp j → ∑ t, Q t i j = if i = j then 1 else 0)

include hQ2 hoff in
omit [DecidableEq n] [Fintype τ] in
/-- `D - D²` is the same for the diagonal blocks `D` of all the projections. -/
theorem blockPart_sub_mul_self (s t : τ) :
    blockPart grp (Q t) - blockPart grp (Q t) * blockPart grp (Q t) =
      blockPart grp ((Q s - blockPart grp (Q s)) * (Q s - blockPart grp (Q s))) := by
  have hH : Q s - blockPart grp (Q s) = Q t - blockPart grp (Q t) := by
    ext i j
    by_cases hij : grp i = grp j
    · simp [blockPart_apply_of_eq hij]
    · simp [blockPart_apply_of_ne hij, hoff s t i j hij]
  rw [hH]
  set D := blockPart grp (Q t)
  have h1 : D - D * D + (Q t - D - D * (Q t - D) - (Q t - D) * D) = (Q t - D) * (Q t - D) := by
    have h := hQ2 t
    simp only [mul_sub, sub_mul, h]
    abel
  have hD : ∀ i j, grp i ≠ grp j → D i j = 0 := fun i j => blockPart_apply_of_ne
  have hE : ∀ i j, grp i = grp j → (Q t - D) i j = 0 := fun i j h => by
    simp [D, blockPart_apply_of_eq h]
  ext i j
  by_cases hij : grp i = grp j
  · rw [blockPart_apply_of_eq hij, ← h1, Matrix.add_apply, Matrix.sub_apply (Q t - D - _), Matrix.sub_apply (Q t - D), hE i j hij,
      mul_apply_eq_zero (X := D) (Y := Q t - D) (grp := grp) (fun i l j h => ?_) hij,
      mul_apply_eq_zero (X := Q t - D) (Y := D) (grp := grp) (fun i l j h => ?_) hij]
    · simp
    · by_cases hl : grp i = grp l
      · exact Or.inl (hE _ _ hl)
      · exact Or.inr (hD _ _ fun h' => hl (h.trans h'.symm))
    · by_cases hl : grp i = grp l
      · exact Or.inr (hE _ _ (hl.symm.trans h))
      · exact Or.inl (hD _ _ hl)
  · rw [blockPart_apply_of_ne hij, Matrix.sub_apply, hD i j hij, zero_sub, neg_eq_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : grp i = grp l
    · rw [hD l j fun h => hij (hl.trans h), mul_zero]
    · rw [hD i l hl, zero_mul]

include hsum in
omit [Fintype n] in
theorem sum_blockPart : ∑ t, blockPart grp (Q t) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : grp i = grp j
  · simp only [blockPart_apply_of_eq hij, hsum i j hij, Matrix.one_apply]
  · simp only [blockPart_apply_of_ne hij, Finset.sum_const_zero]
    rw [one_apply_ne fun h => hij (congrArg grp h)]

include hQH hQ2 in
omit [DecidableEq n] in
theorem posSemidef_blockPart_proj (t : τ) : (blockPart grp (Q t)).PosSemidef := by
  refine posSemidef_blockPart ?_
  have h := posSemidef_conjTranspose_mul_self (Q t)
  rwa [(hQH t).eq, hQ2 t] at h

include hQ2 hoff hsum in
/-- **The eigenvalues of the diagonal blocks** are `0`, `1 / k` and `1`. -/
theorem eigenvalues_blockPart (hk : 3 ≤ Fintype.card τ) (t : τ) (i : n) :
    (isHermitian_blockPart (grp := grp) (hQH t)).eigenvalues i = 0 ∨
    (isHermitian_blockPart (grp := grp) (hQH t)).eigenvalues i = 1 / (Fintype.card τ : ℝ) ∨
      (isHermitian_blockPart (grp := grp) (hQH t)).eigenvalues i = 1 :=
  eigenvalues_mem hk (fun t => blockPart grp (Q t)) _ (fun t => isHermitian_blockPart (hQH t))
    (fun t v => (Complex.nonneg_iff.1 ((posSemidef_blockPart_proj hQH hQ2 t).dotProduct_mulVec_nonneg v)).1)
    (fun s => blockPart_sub_mul_self hQ2 hoff t s) (sum_blockPart hsum) t i

end Setting

/-- The common difference `D - D²` of the diagonal blocks, up to a factor a projection. -/
private theorem exists_projection (hk : 3 ≤ Fintype.card τ) (hQH : ∀ t, (Q t).IsHermitian)
    (hQ2 : ∀ t, Q t * Q t = Q t) (hoff : ∀ s t i j, grp i ≠ grp j → Q s i j = Q t i j)
    (hsum : ∀ i j, grp i = grp j → ∑ t, Q t i j = if i = j then 1 else 0) :
    ∃ P : Matrix n n ℂ, P.IsHermitian ∧ P * P = P ∧ (∀ i j, grp i ≠ grp j → P i j = 0) ∧
      ∀ t, blockPart grp (Q t) - blockPart grp (Q t) * blockPart grp (Q t) =
        (((Fintype.card τ : ℝ) - 1) / (Fintype.card τ : ℝ) ^ 2 : ℝ) • P := by
  obtain ⟨t₀⟩ : Nonempty τ := Fintype.card_pos_iff.1 (by lia)
  have hk3 : (3 : ℝ) ≤ (Fintype.card τ : ℝ) := by exact_mod_cast hk
  set k : ℝ := (Fintype.card τ : ℝ)
  have hk0 : k ≠ 0 := by positivity
  have hk1 : k - 1 ≠ 0 := by linarith
  set D := blockPart grp (Q t₀)
  have hD : D.IsHermitian := isHermitian_blockPart (hQH t₀)
  set c : ℝ := k ^ 2 / (k - 1)
  refine ⟨c • (D - D * D), ?_, ?_, fun i j hij => ?_, fun t => ?_⟩
  · have h : (D * D).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hD.eq]
    rw [IsHermitian, conjTranspose_smul, (hD.sub h).eq, star_trivial]
  · rw [← sub_eq_zero]
    refine eq_zero_of_mulVec_eigenvectorBasis hD fun i => ?_
    set v := (hD.eigenvectorBasis i).ofLp
    set l := hD.eigenvalues i
    have h1 : D *ᵥ v = l • v := hD.mulVec_eigenvectorBasis i
    have h2 : (c • (D - D * D)) *ᵥ v = (c * (l - l * l)) • v := by
      rw [smul_mulVec, sub_mulVec, ← mulVec_mulVec, h1, mulVec_smul, h1, smul_smul, ← sub_smul, smul_smul]
    rw [sub_mulVec, ← mulVec_mulVec, h2, mulVec_smul, h2, smul_smul, ← sub_smul]
    have h3 : c * (l - l * l) * (c * (l - l * l)) - c * (l - l * l) = 0 := by
      rcases eigenvalues_blockPart hQH hQ2 hoff hsum hk t₀ i with h | h | h <;>
        rw [show l = _ from h]
      · simp
      · have : c * (1 / k - 1 / k * (1 / k)) = 1 := by simp only [c]; field_simp
        rw [this]; norm_num
      · simp
    rw [h3, zero_smul]
  · rw [Matrix.smul_apply, blockPart_sub_mul_self hQ2 hoff t₀ t₀, blockPart_apply_of_ne hij, smul_zero]
  · rw [smul_smul, show (k - 1) / k ^ 2 * c = 1 by simp only [c]; field_simp, one_smul,
      blockPart_sub_mul_self hQ2 hoff t₀ t, blockPart_sub_mul_self hQ2 hoff t₀ t₀]

omit [DecidableEq n] in
/-- Outside the diagonal blocks, the square of the common part `H` is `(1 - 2 / k) H`. -/
private theorem card_mul_mul_self_apply
    (hQ2 : ∀ t, Q t * Q t = Q t) {H : Matrix n n ℂ} (hH : ∀ t, Q t = blockPart grp (Q t) + H)
    (hone : ∀ M : Matrix n n ℂ, (∑ t, blockPart grp (Q t)) * M = M ∧ M * (∑ t, blockPart grp (Q t)) = M)
    {i j : n} (hij : grp i ≠ grp j) :
    (Fintype.card τ : ℂ) * (H * H) i j = ((Fintype.card τ : ℂ) - 2) * H i j := by
  have h1 : ∀ t, (blockPart grp (Q t) * H) i j + (H * blockPart grp (Q t)) i j + (H * H) i j = H i j := by
    intro t
    have h := congrFun (congrFun (hQ2 t) i) j
    have hDD : (blockPart grp (Q t) * blockPart grp (Q t)) i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : grp i = grp l
      · rw [blockPart_apply_of_ne fun h => hij (hl.trans h), mul_zero]
      · rw [blockPart_apply_of_ne hl, zero_mul]
    rw [hH t] at h
    simp only [add_mul, mul_add, Matrix.add_apply] at h
    rw [hDD, blockPart_apply_of_ne hij] at h
    linear_combination h
  have h2 := Finset.sum_congr (rfl : (Finset.univ : Finset τ) = _) fun t _ => h1 t
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [← Matrix.sum_apply, ← Finset.sum_mul, (hone H).1, ← Matrix.sum_apply, ← Finset.mul_sum, (hone H).2] at h2
  linear_combination h2

/-- **One number for all the blocks.** Let `Q t` be `k ≥ 3` Hermitian projections with the same entries outside the
diagonal blocks, and with diagonal blocks that add up to the identity. There are `m` and `r u t` such that the block
`u` of `Q t` has the trace `m / k + r u t`; the second equation is on `tr (D - D²)` for this block `D`. -/
theorem exists_re_trace_block (hk : 3 ≤ Fintype.card τ) (hQH : ∀ t, (Q t).IsHermitian)
    (hQ2 : ∀ t, Q t * Q t = Q t) (hoff : ∀ s t i j, grp i ≠ grp j → Q s i j = Q t i j)
    (hsum : ∀ i j, grp i = grp j → ∑ t, Q t i j = if i = j then 1 else 0) :
    ∃ m : ℕ, ∃ r : τ → τ → ℕ,
      (∀ u t, ∑ i with grp i = u, (Q t i i).re = m / (Fintype.card τ : ℝ) + r u t) ∧
      ∀ u t, ∑ i with grp i = u, ((Q t i i).re - ∑ j with grp j = u, ‖Q t i j‖ ^ 2) =
        ((Fintype.card τ : ℝ) - 1) / (Fintype.card τ : ℝ) ^ 2 * m := by
  obtain ⟨P, hPH, hP2, hP0, hZ⟩ := exists_projection hk hQH hQ2 hoff hsum
  obtain ⟨t₀⟩ : Nonempty τ := Fintype.card_pos_iff.1 (by lia)
  have hk3 : (3 : ℝ) ≤ Fintype.card τ := by exact_mod_cast hk
  have hk0 : (Fintype.card τ : ℝ) ≠ 0 := by positivity
  have hk1 : (Fintype.card τ : ℝ) - 1 ≠ 0 := by linarith
  have hkC : (Fintype.card τ : ℂ) ≠ 0 := by exact_mod_cast hk0
  set H := Q t₀ - blockPart grp (Q t₀)
  have hH0 : ∀ i j, grp i = grp j → H i j = 0 := fun i j h => by simp [H, blockPart_apply_of_eq h]
  have hHH : H.IsHermitian := (hQH t₀).sub (isHermitian_blockPart (hQH t₀))
  have hQ : ∀ t, Q t = blockPart grp (Q t) + H := fun t => by
    ext i j
    by_cases hij : grp i = grp j
    · simp [blockPart_apply_of_eq hij, hH0 i j hij]
    · simp [H, blockPart_apply_of_ne hij, hoff t t₀ i j hij]
  have hZH : blockPart grp (H * H) = (((Fintype.card τ : ℝ) - 1) / (Fintype.card τ : ℝ) ^ 2 : ℝ) • P := by
    rw [← hZ t₀, blockPart_sub_mul_self hQ2 hoff t₀ t₀]
  -- `H` lives on the image of `P`
  have hHP : H * P = H := by
    have h1 : H * (1 - P) = 0 := by
      rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
        hPH.eq, hHH.eq, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
      have h2 : (1 - P) * (1 - P) = 1 - P := by
        rw [mul_sub, sub_mul, sub_mul, hP2]
        simp
      rw [h2, ← Matrix.mul_assoc]
      have h3 : (H * H * (1 - P)).trace = (blockPart grp (H * H) * (1 - P)).trace := by
        simp only [trace, diag_apply, Matrix.mul_apply (M := H * H), Matrix.mul_apply (M := blockPart grp (H * H))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : grp i = grp j
        · rw [blockPart_apply_of_eq hij]
        · have : (1 - P) j i = 0 := by
            rw [Matrix.sub_apply, hP0 j i (Ne.symm hij), Matrix.one_apply_ne fun h => hij (congrArg grp h.symm),
              sub_zero]
          rw [this, mul_zero, mul_zero]
      rw [h3, hZH, Matrix.smul_mul, mul_sub, hP2, mul_one, sub_self, smul_zero, trace_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  have hPH' : P * H = H := by
    have h := congrArg conjTranspose hHP
    rwa [conjTranspose_mul, hPH.eq, hHH.eq] at h
  have hH2 : H * H = (((Fintype.card τ : ℂ) - 2) / Fintype.card τ) • H +
      (((Fintype.card τ : ℂ) - 1) / (Fintype.card τ : ℂ) ^ 2) • P := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : grp i = grp j
    · have h := congrFun (congrFun hZH i) j
      rw [blockPart_apply_of_eq hij] at h
      rw [h, hH0 i j hij, Matrix.smul_apply, Complex.real_smul]
      push_cast
      ring
    · rw [hP0 i j hij, mul_zero, add_zero, div_mul_eq_mul_div, eq_div_iff hkC, mul_comm]
      exact card_mul_mul_self_apply hQ2 hQ
        (fun M => by rw [sum_blockPart hsum]; exact ⟨one_mul M, mul_one M⟩) hij
  -- the projection `H + P / k`
  have hR2 : (H + (Fintype.card τ : ℂ)⁻¹ • P) * (H + (Fintype.card τ : ℂ)⁻¹ • P) =
      H + (Fintype.card τ : ℂ)⁻¹ • P := by
    rw [add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_mul_smul_comm, hHP, hPH', hP2, hH2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  let Pu : τ → Matrix n n ℂ := fun u => of fun i j => if grp i = u ∧ grp j = u then P i j else 0
  have hPu0 : ∀ u i j, (grp i ≠ u ∨ grp j ≠ u) → Pu u i j = 0 := fun u i j h => by
    simp only [Pu, of_apply]
    exact ite_eq_right fun h' => h.elim (fun h => h h'.1) fun h => h h'.2
  have htr := equal_trace_of_block_projection (by lia) grp (H + (Fintype.card τ : ℂ)⁻¹ • P) Pu
    (hHH.add (by rw [IsHermitian, conjTranspose_smul, hPH.eq]; simp)) hR2
    (fun u => by
      ext i j
      simp only [conjTranspose_apply, Pu, of_apply, and_comm (a := grp j = u)]
      split_ifs
      · exact hPH.apply i j
      · exact star_zero _)
    (fun u => by
      ext i j
      by_cases h : grp i = u ∧ grp j = u
      · have h2 := congrFun (congrFun hP2 i) j
        simp only [Pu, of_apply, ite_eq_left h]
        rw [← h2, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : grp l = u
        · simp [h, hl]
        · rw [hP0 i l fun h' => hl (h'.symm.trans h.1)]
          simp [hl]
      · rw [hPu0 u i j (not_and_or.1 h), Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rcases not_and_or.1 h with h | h
        · rw [hPu0 u i l (Or.inl h), zero_mul]
        · rw [hPu0 u l j (Or.inr h), mul_zero]) hPu0
    (fun u i j hi hj => by simp [Pu, hi, hj, hH0 i j (hi.trans hj.symm)])
  -- the block `u`, as a matrix on its own rows
  have hblock : ∀ u, ∃ m : ℕ, (m : ℝ) = (Pu u).trace.re ∧
      ∀ t, ∃ r : ℕ, ∑ i with grp i = u, (Q t i i).re = m / (Fintype.card τ : ℝ) + r := by
    intro u
    let f : {i // grp i = u} → n := Subtype.val
    have hf : ∀ i j : {i // grp i = u}, grp (f i) = grp (f j) := fun i j => i.2.trans j.2.symm
    have hsumf : ∀ g : n → ℂ, ∑ i : {i // grp i = u}, g (f i) = ∑ i with grp i = u, g i := fun g =>
      (Finset.sum_subtype _ (by simp) g).symm
    have hsq : ∀ t, (blockPart grp (Q t)).submatrix f f * (blockPart grp (Q t)).submatrix f f =
        (blockPart grp (Q t) * blockPart grp (Q t)).submatrix f f := fun t => by
      ext i j
      rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply]
      refine (hsumf fun l => blockPart grp (Q t) (f i) l * blockPart grp (Q t) l (f j)).trans ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      rw [blockPart_apply_of_ne fun h => hl (by simpa using h.symm.trans i.2), zero_mul]
    obtain ⟨m, hm, hr⟩ := trace_eq_div_add_nat hk (fun t => (blockPart grp (Q t)).submatrix f f)
      (((((Fintype.card τ : ℝ) - 1) / (Fintype.card τ : ℝ) ^ 2 : ℝ) • P).submatrix f f)
      (fun t => (isHermitian_blockPart (hQH t)).submatrix f)
      (fun t v => (Complex.nonneg_iff.1
        (((posSemidef_blockPart_proj hQH hQ2 t).submatrix f).dotProduct_mulVec_nonneg v)).1)
      (fun t => by rw [hsq, ← hZ t]; rfl)
      (by
        ext i j
        have h := congrFun (congrFun (sum_blockPart (grp := grp) hsum) (f i)) (f j)
        rw [Matrix.sum_apply] at h ⊢
        refine h.trans ?_
        simp only [Matrix.one_apply, f, Subtype.ext_iff])
    refine ⟨m, ?_, fun t => ?_⟩
    · have h1 : (Pu u).trace = (P.submatrix f f).trace := by
        simp only [trace, diag_apply, submatrix_apply]
        rw [hsumf fun i => P i i, Finset.sum_filter]
        simp [Pu]
      rw [hm, h1, submatrix_smul, Pi.smul_apply, Pi.smul_apply, trace_smul, Complex.smul_re, smul_eq_mul]
      field_simp
    · obtain ⟨r, hr⟩ := hr t
      refine ⟨r, hr ▸ ?_⟩
      simp only [trace, diag_apply, submatrix_apply]
      rw [hsumf fun i => blockPart grp (Q t) i i, Complex.re_sum]
      simp [blockPart]
  obtain ⟨m, hm, -⟩ := hblock t₀
  have hmu : ∀ u, ∀ t, ∃ r : ℕ, ∑ i with grp i = u, (Q t i i).re = m / (Fintype.card τ : ℝ) + r := fun u => by
    obtain ⟨m', hm', h⟩ := hblock u
    obtain rfl : m' = m := by
      have : (m' : ℝ) = m := by rw [hm, hm', htr, htr]
      exact_mod_cast this
    exact h
  choose r hr using hmu
  refine ⟨m, r, hr, fun u t => ?_⟩
  have h1 : (m : ℝ) = ∑ i with grp i = u, (P i i).re := by
    rw [hm, htr, ← htr u, trace, Complex.re_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply, Pu, of_apply, and_self]
    split_ifs <;> simp
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h2 := congrArg Complex.re (congrFun (congrFun (hZ t) i) i)
  rw [Matrix.smul_apply, Complex.smul_re, smul_eq_mul] at h2
  rw [← h2, Matrix.sub_apply, Complex.sub_re, blockPart_apply_of_eq rfl, Matrix.mul_apply, Complex.re_sum,
    Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi' := (Finset.mem_filter.1 hi).2
  by_cases hj : grp j = u
  · have hij : grp i = grp j := hi'.trans hj.symm
    rw [ite_eq_left hj, blockPart_apply_of_eq hij, blockPart_apply_of_eq hij.symm, ← (hQH t).apply j i,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · rw [ite_eq_right hj, blockPart_apply_of_ne fun h => hj (h.symm.trans hi'), zero_mul, Complex.zero_re]

/-- **When no block has the eigenvalue 0.** If the diagonal blocks of every projection are invertible, they are all
`1 / k` times the identity: their eigenvalues are at least `1 / k`, and their traces add up to that of the identity. -/
theorem blockPart_eq_of_injective (hk : 3 ≤ Fintype.card τ) (hQH : ∀ t, (Q t).IsHermitian)
    (hQ2 : ∀ t, Q t * Q t = Q t) (hoff : ∀ s t i j, grp i ≠ grp j → Q s i j = Q t i j)
    (hsum : ∀ i j, grp i = grp j → ∑ t, Q t i j = if i = j then 1 else 0)
    (hinj : ∀ t v, blockPart grp (Q t) *ᵥ v = 0 → v = 0) (t : τ) :
    blockPart grp (Q t) = (Fintype.card τ : ℂ)⁻¹ • (1 : Matrix n n ℂ) := by
  have hk3 : (3 : ℝ) ≤ Fintype.card τ := by exact_mod_cast hk
  have hk0 : (Fintype.card τ : ℝ) ≠ 0 := by positivity
  let hD := fun t => isHermitian_blockPart (grp := grp) (hQH t)
  have hge : ∀ t i, (Fintype.card τ : ℝ)⁻¹ ≤ (hD t).eigenvalues i := fun t i => by
    rcases eigenvalues_blockPart hQH hQ2 hoff hsum hk t i with h | h | h
    · have h1 := (hD t).mulVec_eigenvectorBasis i
      rw [show (hD t).eigenvalues i = 0 from h, zero_smul] at h1
      have h2 := hinj t _ h1
      have h3 := (hD t).eigenvectorBasis.orthonormal.ne_zero i
      exact absurd (by ext j; exact congrFun h2 j) h3
    · exact (h.trans (one_div _)).ge
    · rw [show (hD t).eigenvalues i = 1 from h]
      exact inv_le_one_of_one_le₀ (by linarith)
  have htr : ∑ t, ∑ i, (hD t).eigenvalues i = ∑ _t : τ, ∑ _i : n, (Fintype.card τ : ℝ)⁻¹ := by
    have h1 : ∀ t, ((∑ i, (hD t).eigenvalues i : ℝ) : ℂ) = (blockPart grp (Q t)).trace := fun t => by
      rw [(hD t).trace_eq_sum_eigenvalues]
      push_cast
      rfl
    have h2 : ((∑ t, ∑ i, (hD t).eigenvalues i : ℝ) : ℂ) = Fintype.card n := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun t _ => h1 t, ← trace_sum, sum_blockPart hsum, trace_one]
    have h3 : ∑ t, ∑ i, (hD t).eigenvalues i = Fintype.card n := by exact_mod_cast h2
    rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have h1 := (Finset.sum_eq_sum_iff_of_le fun t _ => Finset.sum_le_sum fun i _ => hge t i).1 htr.symm t
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_sum_iff_of_le fun i _ => hge t i).1 h1
  rw [← sub_eq_zero]
  refine eq_zero_of_mulVec_eigenvectorBasis (hD t) fun i => ?_
  rw [sub_mulVec, (hD t).mulVec_eigenvectorBasis i, ← h2 i (Finset.mem_univ _), smul_mulVec, one_mulVec, sub_eq_zero]
  ext j
  simp

/-- **When there is no eigenvalue 1.** With the numbers of `exists_re_trace_block`, those of a block `u` are all `0`
exactly when this block of every projection is `1 / k` times the identity. -/
theorem forall_eq_zero_iff (hk : 3 ≤ Fintype.card τ)
    (hsum : ∀ i j, grp i = grp j → ∑ t, Q t i j = if i = j then 1 else 0) {m : ℕ} {r : τ → τ → ℕ} {u : τ}
    (h1 : ∀ t, ∑ i with grp i = u, (Q t i i).re = m / (Fintype.card τ : ℝ) + r u t)
    (h2 : ∀ t, ∑ i with grp i = u, ((Q t i i).re - ∑ j with grp j = u, ‖Q t i j‖ ^ 2) =
      ((Fintype.card τ : ℝ) - 1) / (Fintype.card τ : ℝ) ^ 2 * m) :
    (∀ t, r u t = 0) ↔ ∀ t i j, grp i = u → grp j = u →
      Q t i j = if i = j then (Fintype.card τ : ℂ)⁻¹ else 0 := by
  have hk3 : (3 : ℝ) ≤ Fintype.card τ := by exact_mod_cast hk
  have hk0 : (Fintype.card τ : ℝ) ≠ 0 := by positivity
  have hk1 : (Fintype.card τ : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · intro hr t i j hi hj
    -- the block has `m` rows
    have hcard : ((Finset.univ.filter fun i => grp i = u).card : ℝ) = m := by
      have h := Finset.sum_congr (rfl : (Finset.univ : Finset τ) = _) fun t _ => h1 t
      rw [Finset.sum_comm] at h
      have h3 : ∀ i, ∑ t, (Q t i i).re = 1 := fun i => by
        rw [← Complex.re_sum, hsum i i rfl, ite_eq_left rfl, Complex.one_re]
      simp only [h3, hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_zero, add_zero] at h
      rw [h]
      field_simp
    have h3 : ∑ i with grp i = u, ∑ j with grp j = u, ‖Q t i j - if i = j then (Fintype.card τ : ℂ)⁻¹ else 0‖ ^ 2
        = 0 := by
      have h4 : ∀ i ∈ Finset.univ.filter fun i => grp i = u, ∑ j with grp j = u,
          ‖Q t i j - if i = j then (Fintype.card τ : ℂ)⁻¹ else 0‖ ^ 2 =
          ((Fintype.card τ : ℝ)⁻¹) ^ 2 + (1 - 2 * (Fintype.card τ : ℝ)⁻¹) * (Q t i i).re -
            ((Q t i i).re - ∑ j with grp j = u, ‖Q t i j‖ ^ 2) := fun i hi => by
        have h5 : ∀ j, ‖Q t i j - if i = j then (Fintype.card τ : ℂ)⁻¹ else 0‖ ^ 2 = ‖Q t i j‖ ^ 2 +
            if i = j then ((Fintype.card τ : ℝ)⁻¹) ^ 2 - 2 * (Fintype.card τ : ℝ)⁻¹ * (Q t i i).re else 0 := by
          intro j
          split_ifs with hij
          · subst hij
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
              show (Fintype.card τ : ℂ)⁻¹ = (((Fintype.card τ : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
              Complex.normSq_ofReal, Complex.conj_ofReal, Complex.re_mul_ofReal]
            ring
          · simp
        simp only [h5, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi]
        ring
      rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, h2 t, Finset.sum_add_distrib, ← Finset.mul_sum, h1 t,
        hr t, Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      field_simp
      ring
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h3 i
      (by simpa using hi)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h4 j (by simpa using hj)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
  · intro hQ t
    set S := Finset.univ.filter fun i => grp i = u
    have h3 : ∀ i ∈ S, (Q t i i).re = (Fintype.card τ : ℝ)⁻¹ := fun i hi => by
      have hi := (Finset.mem_filter.1 hi).2
      rw [hQ t i i hi hi, ite_eq_left rfl,
        show (Fintype.card τ : ℂ)⁻¹ = (((Fintype.card τ : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have h4 : ∀ i ∈ S, ∑ j ∈ S, ‖Q t i j‖ ^ 2 = ((Fintype.card τ : ℝ)⁻¹) ^ 2 := fun i hi => by
      have h5 : ∀ j ∈ S, ‖Q t i j‖ ^ 2 = if i = j then ((Fintype.card τ : ℝ)⁻¹) ^ 2 else 0 := fun j hj => by
        rw [hQ t i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h5, Finset.sum_ite_eq, ite_eq_left hi]
    have h5 := h1 t
    have h6 := h2 t
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul] at h5
    rw [Finset.sum_congr rfl fun i hi => by rw [h3 i hi, h4 i hi], Finset.sum_const, nsmul_eq_mul] at h6
    have h7 : (S.card : ℝ) = m := by
      field_simp at h6
      exact h6
    rw [h7, div_eq_mul_inv] at h5
    exact_mod_cast (by linarith : (r u t : ℝ) = 0)

omit [DecidableEq n] [Fintype τ] in
/-- **When there is no eigenvalue `1 / k`.** If the number `m` of `exists_re_trace_block` is `0`, the projections have
only their diagonal blocks. -/
theorem apply_eq_zero_of_eq_zero (hQH : ∀ t, (Q t).IsHermitian) (hQ2 : ∀ t, Q t * Q t = Q t) {t : τ} {u : τ}
    (h : ∑ i with grp i = u, ((Q t i i).re - ∑ j with grp j = u, ‖Q t i j‖ ^ 2) = 0) {i j : n}
    (hi : grp i = u) (hj : grp j ≠ u) : Q t i j = 0 := by
  have h1 : ∀ i, (Q t i i).re - ∑ j with grp j = u, ‖Q t i j‖ ^ 2 = ∑ j with grp j ≠ u, ‖Q t i j‖ ^ 2 := fun i => by
    have h2 : (Q t i i).re = ∑ j, ‖Q t i j‖ ^ 2 := by
      conv_lhs => rw [← hQ2 t, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hQH t).apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => grp j = u]
    exact add_sub_cancel_left _ _
  simp only [h1] at h
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h i
    (by simpa using hi)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 j (by simpa using hj)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

end KProjections

end Matrix
