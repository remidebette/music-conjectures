module

public import Cui.Triple.SignFactor
public import Cui.Triple.DigitProj
public import Mathlib.Data.List.FinRange

/-!
# Integrality of the simultaneous digit replacement

The rightmost matrix in the product acts first. At any later cut, all
earlier weights are constant on the shorter row prefixes preserved by
that cut. Thus each entry acquires a product of algebraic integers,
with no normalization factor left over.
-/

@[expose] public section

namespace TriplePriority
open Matrix Finset ZMod AddChar

variable {N p a M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

noncomputable def rawL (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  Matrix.of fun x y => stdAddChar (x.val*y.val)

theorem rawL_gram (hs : SpectralPair A B) :
    rawL A B * (rawL A B)ᴴ = (A.card : ℂ) • 1 := by
  have hstar (u : ZMod N) : star (stdAddChar u) = stdAddChar (-u) := by
    rw [Complex.star_def, stdAddChar_apply, ← Circle.coe_inv_eq_conj, stdAddChar_apply,
      map_neg_eq_inv]
  ext x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rawL, Matrix.of_apply, hstar,
    ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  rw [sum_coe_sort B (fun y => stdAddChar ((x.val-z.val)*y))]
  by_cases he : x = z
  · simp [he,hs.1]
  rw [ite_eq_right he,mul_zero]
  simpa only [mul_comm (x.val-z.val)] using
    hs.symm.2 _ x.property _ z.property (fun h => he (Subtype.ext h))

variable [NeZero p]

/-- Weight picked up by the entry (x,y) at column position i. -/
noncomputable def entryWeight (d : Fin a → DigitSystem A p)
    (x : A) (y : B) (i : Fin a) : ℂ :=
  signScale (d i) ((d i).f x) ⟨digit p i.val y.val, Nat.mod_lt _ (NeZero.pos p)⟩

theorem signFactor_rawL (hs : SpectralPair A B)
    (d : Fin a → DigitSystem A p)
    (hQ : ∀ i j, (d i).Q j = digitProj A B p i.val j.val)
    (i : Fin a) (x : A) (y : B) :
    (signFactor (d i) * rawL A B) x y = entryWeight d x y i * rawL A B x y := by
  let l : Fin p := ⟨digit p i.val y.val,Nat.mod_lt _ (NeZero.pos p)⟩
  have h (j : Fin p) : ((d i).Q j * rawL A B) x y =
      if digit p i.val y.val = j.val then rawL A B x y else 0 := by
    rw [hQ,Matrix.mul_apply]
    exact digitProj_apply_column hs p i.val j.val x y
  rw [signFactor, Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.mul_assoc,signDiag,Matrix.diagonal_mul,h]
  rw [sum_eq_single_of_mem l (mem_univ l)]
  · rw [ite_eq_left (show digit p i.val y.val = l.val from rfl)]
    rfl
  · intro j _ hj
    rw [ite_eq_right (show digit p i.val y.val ≠ j.val from fun h => hj (Fin.ext h.symm)),mul_zero]

theorem signFactor_support (hs : SpectralPair A B)
    (hp : p.Prime) (hN : N = p^a*M) (hM : ¬ p ∣ M)
    (d : Fin a → DigitSystem A p)
    (hQ : ∀ i j, (d i).Q j = digitProj A B p i.val j.val)
    (i : Fin a) (x z : A)
    (hne : x.val.val % p^(a-1-i.val) ≠ z.val.val % p^(a-1-i.val)) :
    signFactor (d i) x z = 0 := by
  have he : N = p^(i.val+1)*(p^(a-1-i.val)*M) := by
    rw [← mul_assoc, ← pow_add, show i.val+1+(a-1-i.val) = a by omega, ← hN]
  rw [signFactor, Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [signDiag, Matrix.diagonal_mul, hQ, digitProj_support hs hp he hM x z j hne, mul_zero]

omit [NeZero N] in
private theorem weights_preserved (d : Fin a → DigitSystem A p)
    (hf : ∀ i x, ((d i).f x).val = digit p (a-1-i.val) x.val)
    (i : Fin a) (l : List (Fin a)) (hl : ∀ j ∈ l, i < j)
    (x z : A) (y : B)
    (he : x.val.val % p^(a-1-i.val) = z.val.val % p^(a-1-i.val)) :
    (l.map (entryWeight d x y)).prod = (l.map (entryWeight d z y)).prod := by
  apply congrArg List.prod
  refine List.map_congr_left fun j hj => ?_
  have hij := hl j hj
  have hd : p^(a-1-j.val+1) ∣ p^(a-1-i.val) := pow_dvd_pow p (by omega)
  have h : (d j).f x = (d j).f z := by
    apply Fin.ext
    rw [hf,hf,digit_eq_mod,digit_eq_mod,← Nat.mod_mod_of_dvd x.val.val hd,he,
      Nat.mod_mod_of_dvd z.val.val hd]
  rw [entryWeight,entryWeight,h]

/-- Ordered replacement multiplies each original entry by its own
scalar weights, without summing over alternative digit choices. -/
theorem sign_product_entry (hs : SpectralPair A B)
    (hp : p.Prime) (hN : N = p^a*M) (hM : ¬ p ∣ M)
    (d : Fin a → DigitSystem A p)
    (hf : ∀ i x, ((d i).f x).val = digit p (a-1-i.val) x.val)
    (hQ : ∀ i j, (d i).Q j = digitProj A B p i.val j.val)
    (l : List (Fin a)) (hl : l.Pairwise (· < ·)) (x : A) (y : B) :
    ((l.map fun i => signFactor (d i)).prod * rawL A B) x y =
      (l.map (entryWeight d x y)).prod * rawL A B x y := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_apply,
      List.map_cons, List.prod_cons]
    calc
      _ = (l.map (entryWeight d x y)).prod * (signFactor (d i) * rawL A B) x y := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply sum_congr rfl
        intro z _
        rw [ih hl z]
        by_cases he : x.val.val % p^(a-1-i.val) = z.val.val % p^(a-1-i.val)
        · rw [weights_preserved d hf i l hi x z y he, mul_left_comm]
        · rw [signFactor_support hs hp hN hM d hQ i x z he, zero_mul, zero_mul,mul_zero]
      _ = _ := by rw [signFactor_rawL hs d hQ, mul_left_comm, ← mul_assoc]

theorem sign_product_integral (hs : SpectralPair A B)
    (hp : p.Prime) (hN : N = p^a*M) (hM : ¬ p ∣ M)
    (d : Fin a → DigitSystem A p)
    (hf : ∀ i x, ((d i).f x).val = digit p (a-1-i.val) x.val)
    (hQ : ∀ i j, (d i).Q j = digitProj A B p i.val j.val)
    (hint : ∀ i j k, IsIntegral ℤ ((d i).θ j k)) :
    ∀ x y, IsIntegral ℤ (((List.ofFn (fun i => signFactor (d i))).prod * rawL A B) x y) := by
  intro x y
  have hwt (i) : IsIntegral ℤ (entryWeight d x y i) := by
    unfold entryWeight signScale
    apply IsIntegral.mul
    · unfold cutSign
      split
      · exact isIntegral_one.neg
      · exact isIntegral_one
    exact IsIntegral.map_of_comp_eq (RingHom.id ℤ) (starRingEnd ℂ) (by ext; simp) (hint _ _ _)
  have hprod (l : List (Fin a)) : IsIntegral ℤ (l.map (entryWeight d x y)).prod := by
    induction l with
    | nil => exact isIntegral_one
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact (hwt i).mul ih
  rw [List.ofFn_eq_map, sign_product_entry hs hp hN hM d hf hQ _ (List.pairwise_lt_finRange a)]
  exact (hprod _).mul ((primitive_value (x.val*y.val)).isIntegral (addOrderOf_pos _))

end TriplePriority
