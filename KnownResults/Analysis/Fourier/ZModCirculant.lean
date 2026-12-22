module

public import KnownResults.Analysis.Fourier.ZModPeriodicSet
public import TauCeti.Analysis.Fourier.ZMod.Matrix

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

* Mathlib provides `Matrix.circulant` and `ZMod.dft`, with `ZMod.dft_comp_neg`.
* Tau Ceti diagonalizes every complex circulant on `ZMod N` by the Fourier matrix
  (`TauCeti.dftMatrix_mul_circulant`) and computes its determinant, characteristic polynomial and
  spectrum (`TauCeti.det_circulant`, `TauCeti.isUnit_circulant_iff`, `TauCeti.spectrum_circulant`,
  in `TauCeti/Analysis/Fourier/ZMod/Matrix.lean`). The first two results here are read off from
  them through `circulantMatrix_eq_circulant`.

Ours: the `{0, 1}`-matrix of a chord in the orientation `h - g ∈ S`, and the singularity of the
circulant matrix of a periodic chord or of a subgroup other than `{0}`, the `mo-98958` statement.
-/

@[expose] public section

open scoped Pointwise Matrix

namespace ZMod

/-- The `{0, 1}`-circulant matrix of a chord `S` on `ZMod N`: entry `(g, h)` is `1` when `h - g ∈ S`
and `0` otherwise. -/
def circulantMatrix {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun g h => if h - g ∈ S then 1 else 0

/-- `circulantMatrix S` is Mathlib's `Matrix.circulant` of the indicator of `-S`: its entry
`(g, h)` depends only on `g - h`. -/
theorem circulantMatrix_eq_circulant {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    circulantMatrix S =
      Matrix.circulant fun x => (S : Set (ZMod N)).indicator (1 : ZMod N → ℂ) (-x) := by
  ext g h
  simp [circulantMatrix, Matrix.circulant_apply, Set.indicator_apply]

/-- Circulant multiplication acts diagonally in Fourier space: the `k`-th DFT coefficient of
`circulantMatrix S *ᵥ v` is `dft 1_S (-k) * dft v k`. From Tau Ceti's
`TauCeti.dftMatrix_mul_circulant`. -/
theorem dft_circulantMatrix_mulVec {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (v : ZMod N → ℂ) (k : ZMod N) :
    dft (circulantMatrix S *ᵥ v) k =
      dft ((S : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) (-k) * dft v k := by
  have h := congrArg (fun M => (M *ᵥ v) k)
    (TauCeti.dftMatrix_mul_circulant
      fun x => (S : Set (ZMod N)).indicator (1 : ZMod N → ℂ) (-x))
  simp only [← Matrix.mulVec_mulVec, TauCeti.dftMatrix_mulVec, Matrix.mulVec_diagonal] at h
  rw [circulantMatrix_eq_circulant, h, dft_comp_neg]

/-- **Determinant of a circulant matrix on `ℤ/N`.** `(circulantMatrix S).det` equals the product
of the discrete Fourier transform of `1_S` over all frequencies `k : ZMod N`. From Tau Ceti's
`TauCeti.det_circulant`. -/
theorem det_circulantMatrix {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (circulantMatrix S).det =
      ∏ k : ZMod N, dft ((S : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k := by
  rw [circulantMatrix_eq_circulant, TauCeti.det_circulant, dft_comp_neg]
  exact Fintype.prod_equiv (Equiv.neg (ZMod N)) _ _ fun k => rfl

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
