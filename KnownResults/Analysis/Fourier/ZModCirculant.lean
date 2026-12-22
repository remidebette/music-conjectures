module

public import KnownResults.Analysis.Fourier.ZModPeriodicSet
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Circulant matrices on `ℤ/N`: determinant, Fourier eigenvalues, and periodicity

For a chord (or rhythm) `S : Finset (ZMod N)` on an `N`-note clock, its circulant adjacency
matrix `(circulantMatrix S) g h = if h - g ∈ S then 1 else 0` is diagonalized by Mathlib's
discrete Fourier transform `ZMod.dft` (`ZMod.dft_circulantMatrix_mulVec`), with eigenvalues
`dft 1_S (-k)`. Consequently:

* `(circulantMatrix S).det = ∏ k, dft 1_S k` (`ZMod.det_circulantMatrix`);
* the circulant matrix is invertible iff no Fourier coefficient of `S` vanishes
  (`ZMod.det_circulantMatrix_ne_zero_iff`);
* every periodic chord (in particular every nontrivial subgroup `H : AddSubgroup (ZMod N)`,
  such as the augmented triad or diminished seventh on 12 notes) has a singular circulant matrix
  (`ZMod.det_circulantMatrix_eq_zero_of_vadd_eq_self`,
  `ZMod.det_circulantMatrix_eq_zero_of_subgroup_ne_bot`).

## Sources

* [MathOverflow 98958](https://mathoverflow.net/questions/98958) (B. Steinberg, 2012) and Left to Solve
  [`mo-98958`](https://lefttosolve.com/p/mo-98958) (`@caa1982`, `lefttosolve2/open-math-agents`
  PR `#87937`, 2026-11-29, subgroup singularity); notes in `notes/problems/mo-98958.md`.
* P. J. Davis, *Circulant Matrices*, Wiley (1979), Thm 3.2.2, pp. 72–73 (every circulant is
  diagonalized by the Fourier matrix, with eigenvalues `p(ω^j)`: `dft_circulantMatrix_mulVec`,
  `det_circulantMatrix`).
* E. Amiot, *Music Through Fourier Space* (Springer, 2016), Thm 3.28 p. 67 (a set is periodic iff the
  complement of the zeros of its Fourier transform lies in a proper subgroup).

## Lean: what exists

* Mathlib provides `Matrix.circulant` (`Mathlib/LinearAlgebra/Matrix/Circulant.lean`) and
  `ZMod.dft` (`Mathlib/Analysis/Fourier/ZMod.lean`), without DFT diagonalization or determinant
  factorization for circulant matrices; Tau Ceti has neither.
* PaperLib (v4.36.0, AI-written and agent-reviewed, not importable from `KnownResults`) formalizes
  DFT eigenvalues and unitary circulant diagonalization over `Fin N` in
  `PaperLib/LinearAlgebra/Matrix/CirculantDFT.lean` (`Matrix.dftCirculantEigenvalue`,
  `Matrix.dftMatrix`) and `PaperLib/LinearAlgebra/Matrix/CirculantSpectral.lean`.

PaperLib's statements are on `Fin N` with explicit exponentials; using them here would need a
translation from `ZMod N` to `Fin N` and from `ZMod.stdAddChar` to `Complex.exp`, so this file
stays on Mathlib's `ZMod.dft`.

Ours: the standalone Mathlib-only `ZMod.dft` diagonalization and determinant characterization on
`ZMod N`, yielding the `mo-98958` subgroup singularity statement as a corollary.
-/

@[expose] public section

open scoped Pointwise Matrix

namespace ZMod

/-- The `{0, 1}`-circulant matrix of a chord `S` on `ZMod N`: entry `(g, h)` is `1` when `h - g ∈ S`
and `0` otherwise. -/
def circulantMatrix {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun g h => if h - g ∈ S then 1 else 0

/-- Circulant multiplication acts diagonally in Fourier space: the `k`-th DFT coefficient of
`circulantMatrix S *ᵥ v` is `dft 1_S (-k) * dft v k`. -/
theorem dft_circulantMatrix_mulVec {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (v : ZMod N → ℂ) (k : ZMod N) :
    dft (circulantMatrix S *ᵥ v) k =
      dft ((S : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) (-k) * dft v k := by
  simp only [dft_apply, Matrix.mulVec, dotProduct, circulantMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, smul_eq_mul, Set.indicator_apply, Finset.mem_coe,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc
    ∑ g : ZMod N, stdAddChar (-(g * k)) * ∑ h : ZMod N, (if h - g ∈ S then v h else 0)
        = ∑ g : ZMod N, ∑ h : ZMod N,
            if h - g ∈ S then stdAddChar (-(g * k)) * v h else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    _ = ∑ h : ZMod N, ∑ g : ZMod N,
            if h - g ∈ S then stdAddChar (-(g * k)) * v h else 0 := Finset.sum_comm
    _ = ∑ h : ZMod N, ∑ x ∈ S, stdAddChar (-((h - x) * k)) * v h := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun g _ => h - g) ?_ ?_ ?_ ?_
          · intro g hg
            exact (Finset.mem_filter.mp hg).2
          · intro g₁ _ g₂ _ h12
            exact sub_right_inj.mp h12
          · intro x hx
            refine ⟨h - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [sub_sub_cancel]; exact hx
            · rw [sub_sub_cancel]
          · intro g _
            rw [sub_sub_cancel]
    _ = (∑ x ∈ S, stdAddChar (-(x * -k))) * ∑ h : ZMod N, stdAddChar (-(h * k)) * v h := by
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← mul_assoc]
          congr 1
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring

/-- **Determinant of a circulant matrix on `ℤ/N`.** `(circulantMatrix S).det` equals the product
of the discrete Fourier transform of `1_S` over all frequencies `k : ZMod N`. -/
theorem det_circulantMatrix {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (circulantMatrix S).det =
      ∏ k : ZMod N, dft ((S : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k := by
  let e : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) := dft
  let d : ZMod N → ℂ := fun k => dft ((S : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) (-k)
  have hconj :
      (e : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)) ∘ₗ (circulantMatrix S).toLin' ∘ₗ
          (e.symm : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)) =
        (Matrix.diagonal d).toLin' := by
    refine LinearMap.ext fun w => funext fun k => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change dft (circulantMatrix S *ᵥ e.symm w) k = (Matrix.diagonal d *ᵥ w) k
    rw [dft_circulantMatrix_mulVec]
    have hw : dft (e.symm w) = w := e.apply_symm_apply w
    rw [hw, Matrix.mulVec_diagonal]
  have hdet := congrArg LinearMap.det hconj
  rw [LinearMap.det_conj, Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.det_mulVecLin,
    Matrix.det_mulVecLin, Matrix.det_diagonal] at hdet
  rw [hdet]
  exact Fintype.prod_equiv (Equiv.neg (ZMod N)) _ _ fun k => by rfl

/-- **Invertibility criterion:** the circulant matrix of `S` is invertible iff no Fourier
coefficient of `1_S` vanishes. -/
theorem det_circulantMatrix_ne_zero_iff {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (circulantMatrix S).det ≠ 0 ↔
      ∀ k : ZMod N, dft ((S : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k ≠ 0 := by
  rw [det_circulantMatrix, Finset.prod_ne_zero_iff]
  simp

/-- **Periodic chords have singular circulant matrices.** If `t ≠ 0` and `t +ᵥ S = S`, then rows
`0` and `-t` of `circulantMatrix S` coincide, so its determinant is `0`. -/
theorem det_circulantMatrix_eq_zero_of_vadd_eq_self {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {t : ZMod N} (ht : t ≠ 0) (hS : t +ᵥ S = S) :
    (circulantMatrix S).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := (0 : ZMod N)) (j := t) ht.symm ?_
  funext h
  simp only [circulantMatrix, Matrix.of_apply, sub_zero]
  have hmem : h - t ∈ S ↔ h ∈ S := by
    rw [← Finset.vadd_mem_vadd_finset_iff t, hS, vadd_eq_add, add_sub_cancel]
  simp [hmem]

/-- **Subgroups other than `{0}` give singular circulant matrices** (`mo-98958`): in music, any
chord forming a nontrivial subgroup of `ZMod N` (tritone, augmented triad, diminished seventh,
whole-tone scale on 12 notes) has a singular circulant matrix. -/
theorem det_circulantMatrix_eq_zero_of_subgroup_ne_bot {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {H : AddSubgroup (ZMod N)} (hSH : (S : Set (ZMod N)) = H)
    (hH : H ≠ ⊥) :
    (circulantMatrix S).det = 0 := by
  have hex : ∃ t ∈ H, t ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (eq_bot_iff.mpr fun t ht => h t ht)
  obtain ⟨t, htH, ht0⟩ := hex
  refine det_circulantMatrix_eq_zero_of_vadd_eq_self ht0 ?_
  ext x
  rw [Finset.mem_vadd_finset]
  simp only [← Finset.mem_coe, hSH, SetLike.mem_coe, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact H.add_mem htH hy
  · intro hx
    exact ⟨x - t, H.sub_mem hx htH, add_sub_cancel t x⟩

end ZMod
