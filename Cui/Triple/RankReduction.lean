module

public import Cui.Triple.OddLift
public import Cui.Triple.PrefixPhase
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank under evaluation at an odd root in characteristic two

Choose a maximal nonsingular minor after reduction. Its determinant is
the evaluation of the same integral polynomial as the complex minor.
Consequently that complex minor cannot vanish. This works for rectangular
matrices, including empty index sets, without a rank-preservation hypothesis.
-/

@[expose] public section

namespace TriplePriority

open Matrix Polynomial ZMod AddChar

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Transport a nonzero minor through two coefficient maps. The only
requirement on the maps is inclusion of their kernels. -/
theorem rank_map_le_of_ker {R F K : Type*} [CommRing R] [Field F] [Field K]
    (f : R →+* F) (g : R →+* K) (hfg : ∀ x : R, f x = 0 → g x = 0)
    (W : Matrix I J R) :
    (W.map g).rank ≤ (W.map f).rank := by
  classical
  let V := W.map g
  obtain ⟨κ, r, hr, hrspan, hrind⟩ := exists_linearIndependent' K V.row
  let _ := Fintype.ofInjective r hr
  let A := V.submatrix r id
  have hV : V.rank = Fintype.card κ := by
    rw [← finrank_span_range_row, ← hrspan, finrank_span_eq_card hrind]
  have hA : A.rank = Fintype.card κ := LinearIndependent.rank_matrix (M := A) hrind
  obtain ⟨ν, c, hc, hcspan, hcind⟩ := exists_linearIndependent' K A.col
  let _ := Fintype.ofInjective c hc
  have hν : A.rank = Fintype.card ν := by
    rw [← finrank_span_range_col, ← hcspan, finrank_span_eq_card hcind]
  let e : κ ≃ ν := Fintype.equivOfCardEq (hA.symm.trans hν)
  have hminor : (V.submatrix r (c ∘ e)).det ≠ 0 := by
    apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    exact hcind.comp e e.injective
  have hg : g (W.submatrix r (c ∘ e)).det ≠ 0 := by
    rw [RingHom.map_det]
    exact hminor
  have hf : ((W.map f).submatrix r (c ∘ e)).det ≠ 0 := by
    have h : f (W.submatrix r (c ∘ e)).det ≠ 0 := fun hz => hg (hfg _ hz)
    rw [RingHom.map_det] at h
    exact h
  exact hV.trans_le ((Matrix.rank_of_det_ne_zero hf).symm.trans_le
    (Matrix.rank_submatrix_le (W.map f) r (c ∘ e)))

variable {N M c : ℕ} [NeZero N] {K : Type*} [Field K] [CharP K 2]


/-- Simultaneous evaluation at one primitive root on the odd part cannot
increase the rank of an integral polynomial matrix. -/
theorem rank_odd_aeval_le (hN : N = 2^c*M) (ho : Odd M)
    {w : K} (hw : IsPrimitiveRoot w M) (W : Matrix I J ℤ[X]) :
    (W.map ((aeval (R := ℤ) w).toRingHom)).rank ≤
      (W.map ((aeval (R := ℤ) (stdAddChar (1 : ZMod N))).toRingHom)).rank :=
  rank_map_le_of_ker (R := ℤ[X]) (F := ℂ) (K := K) ((aeval (R := ℤ) (stdAddChar (1 : ZMod N))).toRingHom)
    ((aeval (R := ℤ) w).toRingHom)
    (odd_aeval_zero hN ho hw) W

/-- The set of summands and the frequency may vary entry by entry.
The residue-field root w must be the same across the whole matrix. -/
theorem rank_reduced_masks_le (hN : N = 2^c*M) (ho : Odd M)
    {w : K} (hw : IsPrimitiveRoot w M)
    (C : I → J → Finset (ZMod N)) (u : I → J → ZMod N)
    (P : I → J → Prop) [DecidableRel P] :
    (Matrix.of fun i j => if P i j then ∑ z ∈ C i j, w ^ (z * u i j).val else 0).rank ≤
      (Matrix.of fun i j => if P i j then mask (C i j) (u i j) else 0).rank := by
  let W : Matrix I J ℤ[X] := Matrix.of fun i j =>
    if P i j then ∑ z ∈ C i j, (Polynomial.X : ℤ[X]) ^ (z * u i j).val else 0
  have hK : W.map ((aeval (R := ℤ) w).toRingHom) =
      Matrix.of fun i j => if P i j then ∑ z ∈ C i j, w ^ (z * u i j).val else 0 := by
    ext i j
    change aeval w (W i j) = _
    by_cases h : P i j <;> simp [W, h]
  have hC : W.map ((aeval (R := ℤ) (stdAddChar (1 : ZMod N))).toRingHom) =
      Matrix.of fun i j => if P i j then mask (C i j) (u i j) else 0 := by
    ext i j
    change aeval (stdAddChar (1 : ZMod N)) (W i j) = _
    by_cases h : P i j
    · simp only [W, Matrix.of_apply, ite_eq_left h, map_sum, map_pow, aeval_X,
        ← map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, mask]
    · simp [W, h]
  rw [← hK, ← hC]
  exact rank_odd_aeval_le hN ho hw W

/-- The off-block matrix of one fixed column prefix with an arbitrary
selection of rows and columns. The complex entries are unnormalized. -/
theorem rank_reduced_prefix_le (hN : N = 2^c*M) (ho : Odd M)
    {w : K} (hw : IsPrimitiveRoot w M) (B : Finset (ZMod N)) (D b : ℕ)
    (x : I → ZMod N) (y : J → ZMod N) (P : I → J → Prop) [DecidableRel P] :
    (Matrix.of fun i j => if P i j then
      ∑ z ∈ prefixSet B D b, w ^ (z * (x i - y j)).val else 0).rank ≤
    (Matrix.of fun i j => if P i j then mask (prefixSet B D b) (x i - y j) else 0).rank :=
  rank_reduced_masks_le hN ho hw (fun _ _ => prefixSet B D b) (fun i j => x i - y j) P

end TriplePriority
