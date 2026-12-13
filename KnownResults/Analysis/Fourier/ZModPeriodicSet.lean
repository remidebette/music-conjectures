module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.Fourier.ZMod

/-!
# A set of `ℤ/N` is periodic exactly when its Fourier transform lives on a subgroup

In music: a chord (or rhythm) `A` on a note clock of `N` notes (or a pulse cycle of `N` pulses) is kept by the
transposition `t` exactly when every frequency `k` at which its Fourier coefficient does not
vanish satisfies `t * k = 0`. On 12 notes, the chords kept by a transposition are what music
theory calls, after Messiaen, modes of limited transposition (Amiot, p. 14 and p. 103, below); this
says which
Fourier coefficients they may have: a set kept by the tritone `t = 6` has its nonzero coefficients
at even `k` only.

## Statement here

* `ZMod.dft_comp_sub`: translating a function by `t` multiplies its discrete Fourier transform
  at `k` by `e(-t k)` (`stdAddChar (-(t * k))`).
* `ZMod.vadd_finset_eq_self_iff_dft`: for `A : Finset (ZMod N)`, `t +ᵥ A = A` iff
  `t * k = 0` for every `k` with `𝓕 1_A (k) ≠ 0`, where `1_A` is the indicator of `A` with values
  in `ℂ` and `𝓕` is Mathlib's `ZMod.dft`.

The source states it with the proper subgroup that holds the support (the frequencies `k` with
`t * k = 0` form the subgroup `{k | t * k = 0}`, proper when `t ≠ 0`); we state the form for one
given `t`, which says which `t` are periods.

## Sources

* E. Amiot, *Music Through Fourier Space* (Springer, 2016),
  doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): Thm 3.28 p. 67
  (a subset of `ℤ_n` is periodic iff the complement of the zero set of its Fourier transform lies
  in a proper subgroup; in practice, `A` is `n/p`-periodic iff `p` divides every `k` outside the
  zero set), footnote 20 (the period divides `n`); p. 14 (the Fourier transform of a set
  repeated `k` times, used for the modes of limited transposition) and p. 103 (maximally even sets
  with a smaller period are those modes).

Ours: the Lean statements and proofs.
-/

@[expose] public section

open scoped Pointwise

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- Translating by `t` multiplies the discrete Fourier transform at `k` by `e(-t k)`. -/
theorem dft_comp_sub (Φ : ZMod N → ℂ) (t k : ZMod N) :
    dft (fun x => Φ (x - t)) k = stdAddChar (-(t * k)) * dft Φ k := by
  simp only [dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun j => ?_
  simp only [Equiv.subRight_apply]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 1
  congr 1
  ring

/-- Amiot, Thm 3.28: `t` is a period of `A` iff `t * k = 0` at every frequency `k` where the
Fourier transform of the indicator of `A` does not vanish. -/
theorem vadd_finset_eq_self_iff_dft (A : Finset (ZMod N)) (t : ZMod N) :
    t +ᵥ A = A ↔
      ∀ k, dft ((A : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k ≠ 0 → t * k = 0 := by
  set f : ZMod N → ℂ := (A : Set (ZMod N)).indicator 1 with hf
  have hmem : ∀ x, x ∈ t +ᵥ A ↔ x - t ∈ A := by
    intro x
    rw [Finset.mem_vadd_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨x - t, h, by simp⟩
  -- Step 1: `t` is a period iff the translate of the indicator is the indicator.
  have h1 : t +ᵥ A = A ↔ (fun x => f (x - t)) = f := by
    constructor
    · intro h
      funext x
      simp only [hf, Set.indicator_apply, Finset.mem_coe, Pi.one_apply, ← hmem, h]
    · intro hg
      ext x
      rw [hmem]
      have hx := congrFun hg x
      simp only [hf, Set.indicator_apply, Finset.mem_coe, Pi.one_apply] at hx
      by_cases ha : x - t ∈ A <;> by_cases hb : x ∈ A <;> simp [ha, hb] at hx ⊢
  -- Step 2: compare Fourier transforms, frequency by frequency.
  have key : ∀ k, stdAddChar (-(t * k)) * dft f k = dft f k ↔ (dft f k ≠ 0 → t * k = 0) := by
    intro k
    constructor
    · intro h hF
      have he : stdAddChar (-(t * k)) = stdAddChar (0 : ZMod N) := by
        rw [AddChar.map_zero_eq_one]
        exact mul_right_cancel₀ hF (h.trans (one_mul _).symm)
      exact neg_eq_zero.mp (injective_stdAddChar he)
    · intro h
      by_cases hF : dft f k = 0
      · rw [hF, mul_zero]
      · rw [h hF, neg_zero, AddChar.map_zero_eq_one, one_mul]
  rw [h1, ← (dft : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ)).injective.eq_iff, funext_iff]
  simp only [dft_comp_sub]
  exact forall_congr' key

end ZMod
