module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import MusicConjectures.Chords.Sandpile

/-!
# Circulant cokernels as quotients of `ℤ[y]`

On the note clock `Z/n`, a matrix built from the steps `shift s` is a circulant: it acts on
`ℤ^(Z/n) = ℤ[y]/(yⁿ − 1)` (the vector `v` read as `∑ v a · y^a`) as multiplication by a
polynomial `P`, its **symbol**, and its cokernel over ℤ is `ℤ[y]/(yⁿ − 1, P)` (as groups). The
step `shift s` has symbol `y^(−s)`. This is the passage, in the proof of Theorem H
(`notes/problems/sandpile-conjecture-h.md`, "Setting"), from the integer Laplacians to modules
over the group ring `ℤ[y]/(yⁿ − 1)` of the note clock.

`Sandpile.IsCircSymbol M P` says that `M` acts as `P`; it holds for `1`, the steps, and is
kept by sums, differences, multiples and products. `Sandpile.intCokernelEquivOfIsCircSymbol`
is the cokernel.
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Sandpile

variable {n : ℕ} [NeZero n]

/-- The ideal `(yⁿ − 1)` of `ℤ[y]`, the variable named `X`. -/
noncomputable abbrev cycIdeal (n : ℕ) : Ideal ℤ[X] := Ideal.span {X ^ n - 1}

theorem cyc_monic (n : ℕ) [NeZero n] : (X ^ n - 1 : ℤ[X]).Monic :=
  monic_X_pow_sub_one (NeZero.ne n)

/-- A vector on the note clock as a polynomial of degree less than `n`: `v ↦ ∑ v a · y^a`. -/
noncomputable def toPoly (n : ℕ) [NeZero n] : (ZMod n → ℤ) →+ ℤ[X] where
  toFun v := ∑ a : ZMod n, monomial a.val (v a)
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

theorem toPoly_apply (v : ZMod n → ℤ) : toPoly n v = ∑ a : ZMod n, monomial a.val (v a) := rfl

theorem degree_cyc (n : ℕ) [NeZero n] : (X ^ n - 1 : ℤ[X]).degree = n := by
  simpa using degree_X_pow_sub_C (NeZero.pos n) (1 : ℤ)

theorem coeff_toPoly (v : ZMod n → ℤ) (k : ℕ) :
    (toPoly n v).coeff k = if k < n then v (k : ZMod n) else 0 := by
  rw [toPoly_apply, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem (k : ZMod n) (Finset.mem_univ _) fun b _ hb => ?_]
    · rw [ZMod.val_cast_of_lt hk, coeff_monomial_same]
    · rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr]
      intro h
      exact absurd (by rw [h, ZMod.natCast_zmod_val]) hb
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr]
    intro h
    exact absurd (h ▸ ZMod.val_lt b) hk

theorem degree_toPoly_lt (v : ZMod n → ℤ) : (toPoly n v).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPoly, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- Only `0` has a multiple of `yⁿ − 1` as polynomial. -/
theorem eq_zero_of_toPoly_mem (v : ZMod n → ℤ) (h : toPoly n v ∈ cycIdeal n) : v = 0 := by
  have h0 : toPoly n v = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (Ideal.mem_span_singleton.mp h) ?_
    rw [degree_cyc]
    exact degree_toPoly_lt v
  funext a
  have := congrArg (fun p : ℤ[X] => p.coeff a.val) h0
  simp only [coeff_toPoly, coeff_zero, ite_eq_left_iff.mpr (fun h => absurd (ZMod.val_lt a) h), ZMod.natCast_zmod_val] at this
  exact this

/-- Every polynomial is a vector modulo `yⁿ − 1`. -/
theorem exists_toPoly_sub_mem (f : ℤ[X]) : ∃ v, f - toPoly n v ∈ cycIdeal n := by
  refine ⟨fun a => (f %ₘ (X ^ n - 1)).coeff a.val, ?_⟩
  have hv : toPoly n (fun a => (f %ₘ (X ^ n - 1)).coeff a.val) = f %ₘ (X ^ n - 1) := by
    ext k
    rw [coeff_toPoly]
    split_ifs with hk
    · rw [ZMod.val_cast_of_lt hk]
    · refine (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonic_lt _ (cyc_monic n))
        ?_)).symm
      rw [degree_cyc]
      exact_mod_cast Nat.le_of_not_lt hk
  have hd := modByMonic_add_div f (X ^ n - 1)
  rw [hv, show f - f %ₘ (X ^ n - 1) = (X ^ n - 1) * (f /ₘ (X ^ n - 1)) by
    linear_combination -hd]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- `M` acts on `ℤ[y]/(yⁿ − 1)` as multiplication by `P`. -/
def IsCircSymbol (M : Matrix (ZMod n) (ZMod n) ℤ) (P : ℤ[X]) : Prop :=
  ∀ v, Ideal.Quotient.mk (cycIdeal n) (toPoly n (M *ᵥ v)) =
    Ideal.Quotient.mk (cycIdeal n) (P * toPoly n v)

theorem isCircSymbol_one : IsCircSymbol (1 : Matrix (ZMod n) (ZMod n) ℤ) 1 := by
  intro v; rw [Matrix.one_mulVec, one_mul]

theorem IsCircSymbol.add {M M' : Matrix (ZMod n) (ZMod n) ℤ} {P P' : ℤ[X]}
    (h : IsCircSymbol M P) (h' : IsCircSymbol M' P') : IsCircSymbol (M + M') (P + P') := by
  intro v; rw [Matrix.add_mulVec, map_add, map_add, h, h', add_mul, map_add]

theorem IsCircSymbol.neg {M : Matrix (ZMod n) (ZMod n) ℤ} {P : ℤ[X]}
    (h : IsCircSymbol M P) : IsCircSymbol (-M) (-P) := by
  intro v; rw [Matrix.neg_mulVec, map_neg, map_neg, h, neg_mul, map_neg]

theorem IsCircSymbol.sub {M M' : Matrix (ZMod n) (ZMod n) ℤ} {P P' : ℤ[X]}
    (h : IsCircSymbol M P) (h' : IsCircSymbol M' P') : IsCircSymbol (M - M') (P - P') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

theorem IsCircSymbol.mul {M M' : Matrix (ZMod n) (ZMod n) ℤ} {P P' : ℤ[X]}
    (h : IsCircSymbol M P) (h' : IsCircSymbol M' P') : IsCircSymbol (M * M') (P * P') := by
  intro v
  rw [← Matrix.mulVec_mulVec, h, map_mul, h', ← map_mul, mul_assoc]

theorem IsCircSymbol.nsmul {M : Matrix (ZMod n) (ZMod n) ℤ} {P : ℤ[X]}
    (h : IsCircSymbol M P) (k : ℕ) : IsCircSymbol (k • M) (k • P) := by
  intro v
  rw [Matrix.smul_mulVec, map_nsmul, map_nsmul, h, smul_mul_assoc, map_nsmul]

theorem IsCircSymbol.sum {ι : Type*} (s : Finset ι) {M : ι → Matrix (ZMod n) (ZMod n) ℤ}
    {P : ι → ℤ[X]} (h : ∀ i ∈ s, IsCircSymbol (M i) (P i)) :
    IsCircSymbol (∑ i ∈ s, M i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- In the group ring, `y^(a.val)` is a character of the note clock: `yⁿ = 1`. -/
theorem mk_X_pow_val_add (a b : ZMod n) :
    Ideal.Quotient.mk (cycIdeal n) (X ^ (a + b).val) =
      Ideal.Quotient.mk (cycIdeal n) (X ^ a.val) * Ideal.Quotient.mk (cycIdeal n) (X ^ b.val) := by
  have h1 : (Ideal.Quotient.mk (cycIdeal n) X) ^ n = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (cycIdeal n)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [map_pow, map_pow, map_pow, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h1]

/-- **The step `shift s` has symbol `y^(−s)`.** -/
theorem isCircSymbol_shift (s : ZMod n) : IsCircSymbol (shift s) (X ^ (-s).val) := by
  intro v
  have hv : shift s *ᵥ v = fun a => v (a + s) := by
    funext a
    rw [Matrix.mulVec, dotProduct,
      Finset.sum_eq_single_of_mem (a + s) (Finset.mem_univ _) fun b _ hb => by
        simp [shift_apply, hb]]
    simp [shift_apply]
  rw [hv, toPoly_apply, toPoly_apply, Finset.mul_sum, map_sum, map_sum,
    ← (Equiv.subRight s).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, ← C_mul_X_pow_eq_monomial, map_mul]
  rw [sub_eq_neg_add, mk_X_pow_val_add]
  ring

/-- **The cokernel of a circulant**: `ℤ^(Z/n) / M ℤ^(Z/n) ≅ ℤ[y]/(yⁿ − 1, P)` for `M` of
symbol `P`. -/
noncomputable def intCokernelEquivOfIsCircSymbol {M : Matrix (ZMod n) (ZMod n) ℤ} {P : ℤ[X]}
    (h : IsCircSymbol M P) :
    Matrix.intCokernel M ≃+ ℤ[X] ⧸ Ideal.span {X ^ n - 1, P} := by
  let J : Ideal ℤ[X] := Ideal.span {X ^ n - 1, P}
  let ψ : (ZMod n → ℤ) →ₗ[ℤ] ℤ[X] ⧸ J :=
    ((Ideal.Quotient.mk J).toAddMonoidHom.comp (toPoly n)).toIntLinearMap
  have hψ (v) : ψ v = Ideal.Quotient.mk J (toPoly n v) := rfl
  have hcyc : cycIdeal n ≤ J := Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, hv⟩ := exists_toPoly_sub_mem (n := n) f
    exact ⟨v, by rw [hψ, Ideal.Quotient.eq]; exact J.neg_mem_iff.mp (by
      rw [neg_sub]; exact hcyc hv)⟩
  have hker : LinearMap.ker ψ = LinearMap.range M.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, LinearMap.mem_range]
    constructor
    · intro hv
      obtain ⟨g, k, hgk⟩ := Ideal.mem_span_pair.mp hv
      obtain ⟨u, hu⟩ := exists_toPoly_sub_mem (n := n) k
      refine ⟨u, ?_⟩
      rw [Matrix.mulVecLin_apply]
      have hu' := (Ideal.Quotient.eq (I := cycIdeal n)).mpr hu
      have h1 : Ideal.Quotient.mk (cycIdeal n) (toPoly n (M *ᵥ u)) =
          Ideal.Quotient.mk (cycIdeal n) (toPoly n v) := by
        have hX : Ideal.Quotient.mk (cycIdeal n) (X ^ n - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h u, ← hgk]
        simp only [map_add, map_mul, hX, hu']
        ring
      have := eq_zero_of_toPoly_mem (n := n) (M *ᵥ u - v) (by
        rw [map_sub]; exact Ideal.Quotient.eq.mp h1)
      exact sub_eq_zero.mp this
    · rintro ⟨u, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have h1 := Ideal.Quotient.eq.mp (h u)
      have : toPoly n (M *ᵥ u) = (toPoly n (M *ᵥ u) - P * toPoly n u) + P * toPoly n u := by ring
      rw [this]
      exact J.add_mem (hcyc h1) (J.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hsurj)).toAddEquiv

/-! ### The note graph's symbol -/

theorem isCircSymbol_biadj (c : Fin 3 → ZMod n) :
    IsCircSymbol (biadj c) (∑ i, X ^ (-(c i)).val) :=
  IsCircSymbol.sum _ fun i _ => isCircSymbol_shift (c i)

theorem isCircSymbol_biadj_transpose (c : Fin 3 → ZMod n) :
    IsCircSymbol (biadj c)ᵀ (∑ i, X ^ (c i).val) := by
  rw [biadj_transpose]
  refine IsCircSymbol.sum _ fun i _ => ?_
  simpa using isCircSymbol_shift (-(c i))

/-- The note graph's Laplacian `9 − Bᵀ B` has symbol `9 − b b*`, `b = ∑ y^(c i)`. -/
theorem isCircSymbol_lapNote (c : Fin 3 → ZMod n) :
    IsCircSymbol (lapNote c) (9 - (∑ i, X ^ (c i).val) * ∑ i, X ^ (-(c i)).val) := by
  have h := ((isCircSymbol_one (n := n)).nsmul 9).sub
    ((isCircSymbol_biadj_transpose c).mul (isCircSymbol_biadj c))
  rw [← eq_sub_of_add_eq' (biadj_mul_add_lapNote c),
    show ((9 : ℕ) • (1 : ℤ[X])) = 9 by norm_num] at h
  exact h

/-- Two generators that agree up to units modulo `a` give the same ideal with `a`. -/
theorem span_pair_eq_of_mk {R : Type*} [CommRing R] {a p q u v : R}
    (hq : Ideal.Quotient.mk (Ideal.span {a}) q = Ideal.Quotient.mk _ (u * p))
    (hp : Ideal.Quotient.mk (Ideal.span {a}) p = Ideal.Quotient.mk _ (v * q)) :
    Ideal.span {a, p} = Ideal.span {a, q} := by
  have key : ∀ {p q u : R}, Ideal.Quotient.mk (Ideal.span {a}) q = Ideal.Quotient.mk _ (u * p) →
      q ∈ Ideal.span {a, p} := by
    intro p q u h
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h)
    exact Ideal.mem_span_pair.mpr ⟨g, u, by linear_combination hg⟩
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro x (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact key hp
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact key hq

omit [NeZero n] in
theorem mk_X_pow_natCast_val (t : ℕ) :
    Ideal.Quotient.mk (cycIdeal n) (X ^ (t : ZMod n).val) = Ideal.Quotient.mk _ (X ^ t) := by
  have h1 : (Ideal.Quotient.mk (cycIdeal n) X) ^ n = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (cycIdeal n)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [map_pow, map_pow, ZMod.val_natCast, ← pow_eq_pow_mod _ h1]

theorem mk_X_pow_neg_mul (t : ℕ) :
    Ideal.Quotient.mk (cycIdeal n) (X ^ (-(t : ZMod n)).val) * Ideal.Quotient.mk _ (X ^ t) = 1 := by
  rw [← mk_X_pow_natCast_val (n := n) t, ← mk_X_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero, map_one]

/-- The symbol of Step 1 in the variable `y` (named `X`): `b · y^(t + t') b* − 9 y^(t + t')`. -/
noncomputable def noteSymbol (t t' : ℕ) : ℤ[X] :=
  (1 + X ^ t + X ^ t') * (X ^ t' + X ^ t + X ^ (t + t')) - 9 * X ^ (t + t')

theorem span_lapNote_eq (t t' : ℕ) :
    Ideal.span {X ^ n - 1, 9 - (∑ i, X ^ ((![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) i).val) *
      ∑ i, X ^ (-((![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) i)).val} =
      Ideal.span {X ^ n - 1, noteSymbol t t'} := by
  have hu := mk_X_pow_neg_mul (n := n) t
  have hu' := mk_X_pow_neg_mul (n := n) t'
  have ht := mk_X_pow_natCast_val (n := n) t
  have ht' := mk_X_pow_natCast_val (n := n) t'
  refine span_pair_eq_of_mk (u := -(X ^ (t + t'))) (v := -(X ^ (-(t : ZMod n)).val *
    X ^ (-(t' : ZMod n)).val)) ?_ ?_
  · simp only [noteSymbol, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_zero, ZMod.val_zero,
      pow_zero, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat, ht, ht', pow_add]
    simp only [map_pow] at hu hu' ⊢
    linear_combination (-(Ideal.Quotient.mk (cycIdeal n) X) ^ t' *
      (1 + (Ideal.Quotient.mk (cycIdeal n) X) ^ t + (Ideal.Quotient.mk (cycIdeal n) X) ^ t')) * hu +
      (-(Ideal.Quotient.mk (cycIdeal n) X) ^ t * (1 + (Ideal.Quotient.mk (cycIdeal n) X) ^ t +
        (Ideal.Quotient.mk (cycIdeal n) X) ^ t')) * hu'
  · simp only [noteSymbol, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_zero, ZMod.val_zero,
      pow_zero, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat, ht, ht', pow_add]
    simp only [map_pow] at hu hu' ⊢
    set ξ := Ideal.Quotient.mk (cycIdeal n) (X : ℤ[X])
    set u := Ideal.Quotient.mk (cycIdeal n) (X : ℤ[X]) ^ (-(t : ZMod n)).val
    set u' := Ideal.Quotient.mk (cycIdeal n) (X : ℤ[X]) ^ (-(t' : ZMod n)).val
    linear_combination ((1 + ξ ^ t + ξ ^ t') * (u' + u' * ξ ^ t') - 9 * u' * ξ ^ t') * hu +
      ((1 + ξ ^ t + ξ ^ t') * (u + 1) - 9) * hu'

/-- `((1 + z)ⁿ − 1)/z = ∑_{i < n} (1 + z)^i`, over `ℤ`. -/
noncomputable def geomZ (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, (1 + X) ^ i

/-- **The note graph in the variable `z = y − 1`**: for `R` with `y^(t + t') (b b* − 9) = z² R`
(Step 1, `Sandpile.symbol_eq_X_sq_mul`), the cokernel of the note graph's Laplacian is
`ℤ[z]/(z w, z² R)`, `w = ((1 + z)ⁿ − 1)/z`. -/
noncomputable def intCokernelLapNoteEquiv (t t' : ℕ) (R : ℤ[X])
    (hR : (1 + (X + 1) ^ t + (X + 1) ^ t') * ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) -
      9 * (X + 1) ^ (t + t') = X ^ 2 * R) :
    Matrix.intCokernel (lapNote ![0, (t : ZMod n), (t' : ZMod n)]) ≃+
      ℤ[X] ⧸ Ideal.span {X * geomZ n, X * (X * R)} :=
  (intCokernelEquivOfIsCircSymbol (isCircSymbol_lapNote _)).trans
    (Ideal.quotientEquiv _ _ (taylorEquiv (1 : ℤ)).toRingEquiv (by
      have hX : ((taylorEquiv (1 : ℤ)).toRingEquiv : ℤ[X] →+* ℤ[X]) X = X + 1 := by
        change taylor 1 X = X + 1
        rw [taylor_X, map_one]
      rw [span_lapNote_eq, Ideal.map_span, Set.image_pair]
      congr 2
      · have := geom_sum_mul (1 + X : ℤ[X]) n
        rw [add_sub_cancel_left] at this
        simp only [map_sub, map_pow, map_one, hX, geomZ]
        rw [mul_comm, this, add_comm]
      · simp only [noteSymbol, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, hX]
        rw [hR, ← mul_assoc, ← pow_two])).toAddEquiv

end Sandpile
