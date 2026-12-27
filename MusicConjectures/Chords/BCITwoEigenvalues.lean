module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Data.ZMod.Basic

/-!
# Functions on a cycle with two eigenvalues

Let `T` be a function on `ZMod N` with values in a field, whose convolution square is `k δ₀ + l T`.
Its character sums are then roots of `x ^ 2 = k + l x`: there are at most two of them.

* `exists_multiplicity_of_conv_self`: if moreover `T 0 = 0`, the sum of these `N` character sums is
  0, so `m θ₁ + (N - m) θ₂ = 0` for the two roots and some `m ≤ N`.
* `eq_zero_of_conv_self_eq_zero`: if `N` is not 0 in the field, a function whose convolution square
  is 0 is 0.
* `twoEigen_of_conv_self`: the same condition for `k = N - 1`, computed in the field with `p`
  elements.
* `eq_zero_of_two_eigenvalues_thirty`: the case `N = 30`, where `l` is a sum of 28 seventh roots of
  1, in the fields with 211, 421 and 631 elements; `eq_zero_of_two_eigenvalues_seventy`: the case
  `N = 70`, where `l` is a sum of 68 cube roots of 1.
* `sumsFive_eq_false`: a check for `N = 105`, where `l` is a sum of 103 signs.

They exclude, in finite fields, the exceptional graphs that could come with a chord on 210 notes.
-/

@[expose] public section

open Finset

namespace ZMod

variable {F : Type*} [Field F] {N : ℕ} [NeZero N]

/-- The character sum of a convolution. -/
theorem sum_conv_mul_addChar (S T : ZMod N → F) (ψ : AddChar (ZMod N) F) :
    ∑ r, (∑ x, S x * T (r - x)) * ψ r = (∑ x, S x * ψ x) * ∑ x, T x * ψ x := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
  ring

/-- **Multiplicities.** Let `T` vanish at 0 and have the convolution square `k δ₀ + l T`, over a
field with a primitive character of `ZMod N`. Then the two roots `θ₁`, `θ₂` of `x ^ 2 = k + l x`
satisfy `m θ₁ + (N - m) θ₂ = 0` for some `m ≤ N`. -/
theorem exists_multiplicity_of_conv_self {ψ : AddChar (ZMod N) F} (hψ : ψ.IsPrimitive)
    {T : ZMod N → F} {k l : F} (h0 : T 0 = 0)
    (hT : ∀ r, ∑ x, T x * T (r - x) = (if r = 0 then k else 0) + l * T r) :
    ∃ θ : F, ∃ m ≤ N, θ * θ = k + l * θ ∧ (m : F) * θ + ((N - m : ℕ) : F) * (l - θ) = 0 := by
  classical
  let e : ZMod N → F := fun i => ∑ x, T x * AddChar.mulShift ψ i x
  have he : ∀ i, e i * e i = k + l * e i := fun i => by
    rw [← sum_conv_mul_addChar]
    simp_rw [hT, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' univ, ite_eq_left (mem_univ _), AddChar.map_zero_eq_one, mul_one,
      Finset.mul_sum]
    simp_rw [mul_assoc]
  have hsum : ∑ i, e i = 0 := by
    simp only [e, AddChar.mulShift_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum]
    by_cases hx : x = 0
    · rw [hx, h0, zero_mul]
    · rw [AddChar.sum_mulShift x hψ, ite_eq_right hx, Nat.cast_zero, mul_zero]
  have hor : ∀ i, e i = if e i = e 0 then e 0 else l - e 0 := fun i => by
    split_ifs with h
    · exact h
    · have h1 : (e i - e 0) * (e i - (l - e 0)) = 0 := by
        linear_combination he i - he 0
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h))
  refine ⟨e 0, #{i | e i = e 0}, (card_le_univ _).trans_eq (ZMod.card N), he 0, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => hor i, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hc : #{i | ¬ e i = e 0} = N - #{i | e i = e 0} := by
    have := Finset.card_filter_add_card_filter_not (s := univ) (fun i => e i = e 0)
    rw [card_univ, ZMod.card] at this
    omega
  rwa [hc] at hsum

/-- **No nilpotent function.** Over a field where `N` is not 0, a function on `ZMod N` whose
convolution square is 0 is 0. -/
theorem eq_zero_of_conv_self_eq_zero {ψ : AddChar (ZMod N) F} (hψ : ψ.IsPrimitive)
    (hN : (N : F) ≠ 0) {T : ZMod N → F} (hT : ∀ r, ∑ x, T x * T (r - x) = 0) (r : ZMod N) :
    T r = 0 := by
  classical
  have he : ∀ i, ∑ x, T x * AddChar.mulShift ψ i x = 0 := fun i => by
    rw [← mul_self_eq_zero, ← sum_conv_mul_addChar]
    simp [hT]
  have h1 : ∑ i, (∑ x, T x * AddChar.mulShift ψ i x) * ψ (i * -r) = N * T r := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp_rw [AddChar.mulShift_apply, mul_assoc, ← AddChar.map_add_eq_mul]
      simp [ZMod.card, mul_comm]
    · intro x _ hx
      simp_rw [AddChar.mulShift_apply, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add]
      rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ, ite_eq_right, Nat.cast_zero, mul_zero]
      rwa [← sub_eq_add_neg, sub_eq_zero]
    · simp
  simp_rw [he, zero_mul, Finset.sum_const_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hN

/-! ### Finite checks -/

/-- Some `θ` modulo `p` has `θ ^ 2 = N - 1 + l θ` and `m θ + (N - m) (l - θ) = 0`, `m ≤ N`. -/
def twoEigen (N p l : ℕ) : Bool :=
  (List.range p).any fun t => (t * t) % p == (N - 1 + l * t) % p &&
    (List.range (N + 1)).any fun m => (m * t + (N - m) * (l + (p - t))) % p == 0

/-- The condition of `exists_multiplicity_of_conv_self`, computed. -/
theorem twoEigen_of_conv_self {p : ℕ} [Fact p.Prime] {η : ZMod p} (hη : IsPrimitiveRoot η N)
    {T : ZMod N → ZMod p} {l : ℕ} (h0 : T 0 = 0)
    (hT : ∀ r, ∑ x, T x * T (r - x) = (if r = 0 then ((N - 1 : ℕ) : ZMod p) else 0) + l * T r) :
    twoEigen N p l = true := by
  obtain ⟨θ, m, hm, h1, h2⟩ := exists_multiplicity_of_conv_self
    (AddChar.zmodChar_primitive_of_primitive_root N hη) h0 hT
  have hθ := ZMod.val_lt θ
  have hθ' : ((p - θ.val : ℕ) : ZMod p) = -θ := by
    rw [Nat.cast_sub hθ.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [twoEigen, List.any_eq_true]
  refine ⟨θ.val, List.mem_range.2 hθ, ?_⟩
  rw [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨?_, m, List.mem_range.2 (Nat.lt_succ_of_le hm), ?_⟩
  · refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
    rw [Nat.cast_mul, Nat.cast_add (N - 1), Nat.cast_mul, ZMod.natCast_zmod_val, h1]
  · rw [beq_iff_eq]
    refine Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (N - m), Nat.cast_add l, hθ',
      ZMod.natCast_zmod_val, ← sub_eq_add_neg, h2]

/-- `l = c₀ + ∑ cⱼ (z ^ j + z ^ (7 - j))`, `j = 1, 2, 3`, with `c₀ + 2 (c₁ + c₂ + c₃) = 28`, modulo
`p`. -/
def lam30 (p z c₁ c₂ c₃ : ℕ) : ℕ :=
  (28 - 2 * (c₁ + c₂ + c₃) + c₁ * (z + z ^ 6 % p) + c₂ * (z ^ 2 % p + z ^ 5 % p) +
    c₃ * (z ^ 3 % p + z ^ 4 % p)) % p

/-- **The finite check for 30 parts of 7 notes.** The condition of
`exists_multiplicity_of_conv_self` in the three fields leaves only `l = 28`. -/
theorem eq_zero_of_two_eigenvalues_thirty : ∀ c₁ c₂ c₃ : Fin 15,
    c₁.val + c₂.val + c₃.val ≤ 14 →
    twoEigen 30 211 (lam30 211 171 c₁ c₂ c₃) = true →
    twoEigen 30 421 (lam30 421 370 c₁ c₂ c₃) = true →
    twoEigen 30 631 (lam30 631 269 c₁ c₂ c₃) = true → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  decide +kernel

/-- `l = c₀ + c₁ (z + z ^ 2)`, with `c₀ + 2 c₁ = 68`, modulo `p`. -/
def lam70 (p z c₁ : ℕ) : ℕ := (68 - 2 * c₁ + c₁ * (z + z ^ 2 % p)) % p

/-- **The finite check for 70 parts of 3 notes.** Only `l = 68` is left. -/
theorem eq_zero_of_two_eigenvalues_seventy : ∀ c₁ : Fin 35,
    twoEigen 70 211 (lam70 211 14 c₁) = true → twoEigen 70 421 (lam70 421 20 c₁) = true →
    twoEigen 70 631 (lam70 631 43 c₁) = true → c₁ = 0 := by
  decide +kernel

/-- The three equations of the case of 105 parts, for the sums `x`, `y`, `z`, `z`, `y` over the
classes modulo 5. -/
def sumsFive (x y z : ℤ) : Bool :=
  x * x + 2 * (y * y) + 2 * (z * z) == 104 + 5 * x &&
    2 * (x * y) + 2 * (z * y) + z * z == 5 * y && 2 * (x * z) + y * y + 2 * (z * y) == 5 * z

/-- **The finite check for 105 parts of 2 notes.** The sums `y`, `z` over 21 signs are odd. -/
theorem sumsFive_eq_false : ∀ (a : Fin 43) (b c : Fin 22),
    sumsFive (a.val - 21) (2 * b.val - 21) (2 * c.val - 21) = false := by
  decide +kernel

end ZMod
