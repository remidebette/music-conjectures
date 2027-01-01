module

public import Cui.Triple.OffBlock
public import Cui.Triple.DigitProj
public import Cui.Triple.SpectralCuts

/-!
# Off-diagonal blocks for an exact reflected prefix

The prefix projection factors through the digit projection and its parent.
The latter preserves the whole reflected row prefix, so taking the
off-diagonal part only affects the digit projection.
-/

@[expose] public section

namespace TriplePriority
open Matrix Finset ZMod

variable {N p s t M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

noncomputable def crossProj (A B : Finset (ZMod N)) (p s t b : ℕ) : Matrix A A ℂ :=
  Matrix.of fun x z ↦ if x.val.val % p^(s+1) ≠ z.val.val % p^(s+1)
    then colProj A (prefixSet B (p^(t+1)) b) x z else 0

theorem prefix_digit_factor (hs : SpectralPair A B) (hp : p.Prime)
    {b : ℕ} (hb : b < p^(t+1)) :
    ∃ j : Fin p, colProj A (prefixSet B (p^(t+1)) b) =
      digitProj A B p t j.val * colProj A (prefixSet B (p^t) (b % p^t)) := by
  let j : Fin p := ⟨b / p^t, (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
    (by rwa [← pow_succ'])⟩
  have he : b % p^t + j.val * p^t = b := by
    rw [mul_comm j.val]
    exact Nat.mod_add_div b _
  have heq (y : ZMod N) : y.val % p^(t+1) = b ↔
      y.val % p^t = b % p^t ∧ digit p t y = j.val := by
    simpa only [he,digit] using
      child_residue_iff hp.pos (Nat.mod_lt b (pow_pos hp.pos t)) y.val j
  refine ⟨j, ?_⟩
  rw [digitProj, colProj_mul hs (C := B.filter fun y => digit p t y = j.val)
    (D := prefixSet B (p^t) (b%p^t)) (filter_subset _ _) (filter_subset _ _)]
  apply congrArg (colProj A)
  ext y
  simp only [prefixSet,mem_inter,mem_filter,heq]
  tauto

omit [NeZero N] in
theorem predigit_recover (hp : p.Prime) {x y : ZMod N}
    (hl : x.val % p^s = y.val % p^s) (hf : digit p s x = digit p s y) :
    x.val % p^(s+1) = y.val % p^(s+1) := by
  let i : Fin p := ⟨digit p s y,Nat.mod_lt _ hp.pos⟩
  have hh := Nat.mod_lt y.val (pow_pos hp.pos s)
  have h1 := (child_residue_iff hp.pos hh x.val i).mpr ⟨hl,hf⟩
  have h2 := (child_residue_iff hp.pos hh y.val i).mpr ⟨rfl,rfl⟩
  exact h1.trans h2.symm

theorem crossProj_factor (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬p ∣ M) (f : A → Fin p)
    (hf : ∀ x, (f x).val = digit p s x.val) (b : ℕ) (hb : b < p^(t+1)) :
    ∃ j : Fin p, crossProj A B p s t b =
      offBlock f (digitProj A B p t j.val) * colProj A (prefixSet B (p^t) (b % p^t)) := by
  obtain ⟨j,hj⟩ := prefix_digit_factor hs hp hb
  let P := colProj A (prefixSet B (p^t) (b % p^t))
  let Q := digitProj A B p t j.val
  have hfac : N = p^t*(p^(s+1)*M) := by rw [hN, pow_succ, pow_succ]; ring
  have hparent (x z : A) (hn : x.val.val % p^(s+1) ≠ z.val.val % p^(s+1)) : P x z = 0 :=
    spectral_cross_zero hs hp hfac hM (Nat.mod_lt b (pow_pos hp.pos t)) hn
  have hpart (x y : A) (he : x.val.val % p^(s+1) = y.val.val % p^(s+1)) : f x = f y := by
    apply Fin.ext
    rw [hf,hf,digit_eq_mod,digit_eq_mod,he]
  have hdiff (x y : A) (he : x.val.val % p^(s+1) ≠ y.val.val % p^(s+1))
      (he' : f x = f y) : Q x y = 0 := by
    apply digitProj_support hs hp hN hM x y j
    exact fun hl => he (predigit_recover hp hl (by rw [← hf,← hf,he']))
  refine ⟨j,?_⟩
  ext x z
  rw [crossProj, Matrix.of_apply, hj]
  change (if x.val.val % p^(s+1) ≠ z.val.val % p^(s+1) then (Q*P) x z else 0) =
    (offBlock f Q * P) x z
  rw [Matrix.mul_apply,Matrix.mul_apply]
  by_cases he : x.val.val % p^(s+1) = z.val.val % p^(s+1)
  · rw [ite_eq_right (not_not.mpr he)]
    symm
    apply sum_eq_zero
    intro y _
    by_cases hy : y.val.val % p^(s+1) = z.val.val % p^(s+1)
    · rw [offBlock_apply,ite_eq_left (hpart x y (he.trans hy.symm)),zero_mul]
    · rw [hparent y z hy,mul_zero]
  · rw [ite_eq_left he]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y.val.val % p^(s+1) = z.val.val % p^(s+1)
    · rw [offBlock_apply]
      by_cases hh : f x = f y
      · rw [ite_eq_left hh,hdiff x y (fun h => he (h.trans hy)) hh]
      · rw [ite_eq_right hh]
    · rw [hparent y z hy,mul_zero,mul_zero]

end TriplePriority
