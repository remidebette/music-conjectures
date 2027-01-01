module

public import Cui.Triple.PrefixOff
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A common rank bound for all reflected prefixes

Horizontal concatenation keeps the same left factor. The final matrix
uses the original unnormalised character sums so its entries are integral.
-/

@[expose] public section

namespace TriplePriority
open Matrix Finset ZMod

variable {N p s t M : ℕ} [NeZero N] [NeZero p] {A B : Finset (ZMod N)}

/-- Assemble the prefix factors into a single matrix, with one block of
columns for each residue. Clearing the normalization uses a row index as
the witness of nonemptiness, so this includes the empty case. -/
theorem complexCross_factor (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬p ∣ M) (f : A → Fin p)
    (hf : ∀ x, (f x).val = digit p s x.val) (Z : Matrix A A ℂ)
    (hfactor : ∀ j : Fin p, ∃ R : Matrix A A ℂ,
      offBlock f (digitProj A B p t j.val) = Z * R) :
    ∃ W : Matrix A (ZMod (p^(t+1)) × A) ℂ,
      (Matrix.of fun (x : A) (bz : ZMod (p^(t+1)) × A) =>
        if x.val.val % p^(s+1) ≠ bz.2.val.val % p^(s+1)
        then mask (prefixSet B (p^(t+1)) bz.1.val) (x.val-bz.2.val)
        else 0) = Z * W := by
  have h (b : ZMod (p^(t+1))) :
      ∃ R : Matrix A A ℂ, crossProj A B p s t b.val = Z * R := by
    obtain ⟨j,hj⟩ := crossProj_factor hs hp hN hM f hf b.val (ZMod.val_lt b)
    obtain ⟨R,hR⟩ := hfactor j
    exact ⟨R * colProj A (prefixSet B (p^t) (b.val % p^t)),
      by rw [hj,hR,Matrix.mul_assoc]⟩
  choose R hR using h
  let V : Matrix A (ZMod (p^(t+1)) × A) ℂ :=
    Matrix.of fun y bz => R bz.1 y bz.2
  refine ⟨(A.card : ℂ) • V, ?_⟩
  rw [Matrix.mul_smul]
  ext x bz
  have hA : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x.val,x.property⟩).ne'
  have he : (Z * V) x bz = (Z * R bz.1) x bz.2 := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [Matrix.of_apply,Matrix.smul_apply,he, ← hR, crossProj, Matrix.of_apply,
    smul_eq_mul, colProj_apply]
  split
  · rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  · rw [mul_zero]

theorem complexCross_rank_le (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬p ∣ M) (f : A → Fin p)
    (hf : ∀ x, (f x).val = digit p s x.val) (Z : Matrix A A ℂ)
    (hfactor : ∀ j : Fin p, ∃ R : Matrix A A ℂ,
      offBlock f (digitProj A B p t j.val) = Z * R) :
    (Matrix.of fun (x : A) (bz : ZMod (p^(t+1)) × A) =>
      if x.val.val % p^(s+1) ≠ bz.2.val.val % p^(s+1)
      then mask (prefixSet B (p^(t+1)) bz.1.val) (x.val-bz.2.val)
      else 0).rank ≤ Z.rank := by
  obtain ⟨W,hW⟩ := complexCross_factor hs hp hN hM f hf Z hfactor
  rw [hW]
  exact Matrix.rank_mul_le_left Z W

end TriplePriority
