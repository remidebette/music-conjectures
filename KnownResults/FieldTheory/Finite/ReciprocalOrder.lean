module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Algebra.Polynomial.Order.Reverse
public import TauCeti.Algebra.Polynomial.Reverse.Involution
public import TauCeti.FieldTheory.Finite.Irreducible.Order
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# The orders of the factors of a self-reciprocal polynomial

The *order* of a polynomial `f` with `f 0 ≠ 0` over a finite field is the least `e > 0` for which
`f` divides `X ^ e - 1` (`Polynomial.order`, of Tau Ceti). Let the field have `q` elements.

* `exists_order_dvd_of_associated_reverse`: if the set of the roots of `χ`, with multiplicity, is
  closed under `x ↦ x⁻¹`, then the orders of the irreducible factors of `χ` all divide `2 N` for
  some `N ≤ (q + 1) ^ h`, where `2 h` is at most the degree of `χ`, and at most the degree minus 2
  if `χ` has a square factor.
* `exists_order_dvd_of_associated_map_reverse`: if `q = k ^ 2` and the roots are closed under
  `x ↦ x⁻ᵏ`, then the orders all divide some `N ≤ (k + 1) ^ h`, where `h` is at most the degree of
  `χ`, and less than the degree if `χ` has a square factor.

They bound the orders of the isometries of a bilinear or of a hermitian form. An irreducible factor
that is its own reciprocal has an even degree `2 b` and an order that divides `q ^ b + 1`, but for
`X - 1` and `X + 1`; the others come in pairs.

R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997, chapter 3,
section 1, pp. 84–91 (orders and reciprocal polynomials). B. Huppert, *Singer-Zyklen in klassischen
Gruppen*, Math. Z. 117 (1970), 141–150 (the irreducible isometries).
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid

/-! ### A count on a finite set with an involution -/

/-- Let `t` be a finite set closed under an involution, with an order `o i` and a weight `w i` for
each element. If the orders are bounded in terms of the weights, then a number `N` bounded in terms
of the sum of the weights is a common multiple of the orders, up to the factor `c`. -/
theorem Finset.exists_common_multiple_of_involution {ι : Type*} [DecidableEq ι] (star : ι → ι)
    (o w : ι → ℕ) (β c : ℕ) (free : ι → Prop) [DecidablePred free] (t : Finset ι)
    (h1 : ∀ i ∈ t, star i ∈ t) (h2 : ∀ i ∈ t, star (star i) = i) (h3 : ∀ i ∈ t, 0 < o i)
    (h4 : ∀ i ∈ t, free i → star i = i ∧ o i ∣ c)
    (h5 : ∀ i ∈ t, ¬ free i → star i = i → ∃ a, w i = 2 * a ∧ o i ≤ β ^ a)
    (h6 : ∀ i ∈ t, star i ≠ i → o (star i) = o i ∧ w (star i) = w i ∧ o i ≤ β ^ w i) :
    ∃ N h, 0 < N ∧ N ≤ β ^ h ∧ 2 * h ≤ ∑ i ∈ t with ¬ free i, w i ∧ (∀ i ∈ t, o i ∣ c * N) ∧
      ∀ r : ℕ, r.Prime → r ∣ N → ∃ i ∈ t, r ∣ o i := by
  induction t using Finset.strongInduction with
  | H t ih =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨1, 0, one_pos, by simp, by simp, by simp, fun r hr h =>
        (hr.one_lt.ne' (Nat.dvd_one.1 h)).elim⟩
    by_cases hs : star i = i
    · -- one element
      have h7 : ∀ j ∈ t.erase i, star j ∈ t.erase i := fun j hj => by
        obtain ⟨hj1, hj2⟩ := Finset.mem_erase.1 hj
        exact Finset.mem_erase.2 ⟨fun h => hj1 (by rw [← h2 j hj2, h, hs]), h1 j hj2⟩
      obtain ⟨N, h, hN, hNh, hh, hd, hr⟩ := ih (t.erase i) (Finset.erase_ssubset hi) h7
        (fun j hj => h2 j (Finset.mem_of_mem_erase hj))
        (fun j hj => h3 j (Finset.mem_of_mem_erase hj))
        (fun j hj => h4 j (Finset.mem_of_mem_erase hj))
        (fun j hj => h5 j (Finset.mem_of_mem_erase hj))
        (fun j hj => h6 j (Finset.mem_of_mem_erase hj))
      by_cases hf : free i
      · refine ⟨N, h, hN, hNh, hh.trans (Finset.sum_le_sum_of_subset
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _))), fun j hj => ?_,
          fun r hr1 hr2 => ?_⟩
        · by_cases hji : j = i
          · subst hji; exact (h4 j hj hf).2.mul_right _
          · exact hd j (Finset.mem_erase.2 ⟨hji, hj⟩)
        · obtain ⟨j, hj, hj'⟩ := hr r hr1 hr2
          exact ⟨j, Finset.mem_of_mem_erase hj, hj'⟩
      · obtain ⟨a, ha, ha'⟩ := h5 i hi hf hs
        refine ⟨o i * N, a + h, Nat.mul_pos (h3 i hi) hN, by
          rw [pow_add]; exact Nat.mul_le_mul ha' hNh, ?_, fun j hj => ?_, fun r hr1 hr2 => ?_⟩
        · rw [Finset.filter_erase] at hh
          rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨hi, hf⟩), ha]
          omega
        · by_cases hji : j = i
          · subst hji; exact (Dvd.intro _ rfl).mul_left _
          · rw [mul_left_comm]
            exact (hd j (Finset.mem_erase.2 ⟨hji, hj⟩)).mul_left _
        · rcases (Nat.Prime.dvd_mul hr1).1 hr2 with h | h
          · exact ⟨i, hi, h⟩
          · obtain ⟨j, hj, hj'⟩ := hr r hr1 h
            exact ⟨j, Finset.mem_of_mem_erase hj, hj'⟩
    · -- two elements
      obtain ⟨ho, hw, hb⟩ := h6 i hi hs
      have hsub : (t.erase i).erase (star i) ⊆ t :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hsi : star i ∈ t.erase i := Finset.mem_erase.2 ⟨hs, h1 i hi⟩
      have hfi : ¬ free i := fun h => hs (h4 i hi h).1
      have hfsi : ¬ free (star i) := fun h =>
        hs ((h4 _ (h1 i hi) h).1.symm.trans (h2 i hi))
      have h7 : ∀ j ∈ (t.erase i).erase (star i), star j ∈ (t.erase i).erase (star i) :=
        fun j hj => by
          obtain ⟨hj1, hj2⟩ := Finset.mem_erase.1 hj
          obtain ⟨hj2, hj3⟩ := Finset.mem_erase.1 hj2
          refine Finset.mem_erase.2 ⟨fun h => hj2 ?_, Finset.mem_erase.2 ⟨fun h => hj1 ?_,
            h1 j hj3⟩⟩
          · rw [← h2 j hj3, h, h2 i hi]
          · rw [← h2 j hj3, h]
      obtain ⟨N, h, hN, hNh, hh, hd, hr⟩ := ih _
        ((Finset.erase_ssubset hsi).trans (Finset.erase_ssubset hi)) h7
        (fun j hj => h2 j (hsub hj)) (fun j hj => h3 j (hsub hj)) (fun j hj => h4 j (hsub hj))
        (fun j hj => h5 j (hsub hj)) (fun j hj => h6 j (hsub hj))
      refine ⟨o i * N, w i + h, Nat.mul_pos (h3 i hi) hN, by
        rw [pow_add]; exact Nat.mul_le_mul hb hNh, ?_, fun j hj => ?_, fun r hr1 hr2 => ?_⟩
      · rw [Finset.filter_erase, Finset.filter_erase] at hh
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨hi, hfi⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2
            ⟨hs, Finset.mem_filter.2 ⟨h1 i hi, hfsi⟩⟩), hw]
        omega
      · by_cases hji : j = i
        · subst hji; exact (Dvd.intro _ rfl).mul_left _
        by_cases hjs : j = star i
        · subst hjs; rw [ho]; exact (Dvd.intro _ rfl).mul_left _
        · rw [mul_left_comm]
          exact (hd j (Finset.mem_erase.2 ⟨hjs, Finset.mem_erase.2 ⟨hji, hj⟩⟩)).mul_left _
      · rcases (Nat.Prime.dvd_mul hr1).1 hr2 with h | h
        · exact ⟨i, hi, h⟩
        · obtain ⟨j, hj, hj'⟩ := hr r hr1 h
          exact ⟨j, hsub hj, hj'⟩

/-- With a repeated element, the sum over the distinct elements loses at least 2. -/
theorem Multiset.sum_toFinset_add_two_le {ι : Type*} [DecidableEq ι] (star : ι → ι) (w : ι → ℕ)
    (free : ι → Prop) [DecidablePred free] (s : Multiset ι) (h1 : s.map star = s)
    (h3 : ∀ i ∈ s, 0 < w i)
    (h5 : ∀ i ∈ s, ¬ free i → star i = i → 2 ≤ w i) (hs : ¬ s.Nodup) :
    ∑ i ∈ s.toFinset with ¬ free i, w i + 2 ≤ (s.map w).sum := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ≤ s.count i := by
    by_contra! hc
    exact hs (Multiset.nodup_iff_count_le_one.2 fun i => by have := hc i; omega)
  have his : i ∈ s := Multiset.count_pos.1 (by omega)
  have hcs : s.count i ≤ s.count (star i) := by
    conv_rhs => rw [← h1]
    rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun j hj => by rw [← hj])
  -- the repeated elements
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.1 s.dedup_le
  have hmem : ∀ j, 2 ≤ s.count j → j ∈ r := fun j hj => by
    rw [hr, Multiset.count_add] at hj
    have := Multiset.nodup_iff_count_le_one.1 s.nodup_dedup j
    exact Multiset.count_pos.1 (by omega)
  have hsum : (s.map w).sum = ∑ j ∈ s.toFinset, w j + (r.map w).sum := by
    conv_lhs => rw [hr, Multiset.map_add, Multiset.sum_add]
    rfl
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not s.toFinset (fun j => ¬ free j) w]
  have hwi := h3 i his
  by_cases hf : free i
  · have h7 : w i ≤ ∑ j ∈ s.toFinset with ¬ ¬ free j, w j :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 his, not_not.2 hf⟩)
    have h8 : w i ≤ (r.map w).sum :=
      Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem w (hmem i hi))
    omega
  by_cases hsi : star i = i
  · have h8 : w i ≤ (r.map w).sum :=
      Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem w (hmem i hi))
    have := h5 i his hf hsi
    omega
  · have hst : star i ∈ s := Multiset.count_pos.1 (by omega)
    have h8 := h3 _ hst
    obtain ⟨r', hr'⟩ := Multiset.exists_cons_of_mem (hmem i hi)
    have h9 : star i ∈ r' := by
      have := hmem (star i) (by omega)
      rw [hr', Multiset.mem_cons] at this
      exact this.resolve_left hsi
    have h10 : w (star i) ≤ (r'.map w).sum :=
      Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem w h9)
    rw [hr', Multiset.map_cons, Multiset.sum_cons]
    omega

/-! ### One irreducible factor -/

namespace Irreducible

variable {F : Type*} [Field F] [Finite F] {P : F[X]}

/-- An irreducible polynomial whose set of roots is closed under `x ↦ x⁻¹` has order 1 or 2, or an
even degree `2 b` and an order that divides `q ^ b + 1`. -/
theorem order_dvd_of_associated_reverse (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0)
    (h : Associated P.reverse P) :
    P.order ∣ 2 ∨ ∃ b, P.natDegree = 2 * b ∧ P.order ∣ Nat.card F ^ b + 1 := by
  classical
  have := Fintype.ofFinite F
  have : Fact (Irreducible P) := ⟨hP⟩
  let x := AdjoinRoot.root P
  have hx : aeval x P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hx0 : x ≠ 0 := by
    intro hc
    rw [hc, aeval_def, eval₂_at_zero] at hx
    exact h0 ((map_eq_zero _).1 hx)
  have hy : aeval x⁻¹ P = 0 := by
    have h1 := P.eval₂_inv_reverse_mul_pow (algebraMap F (AdjoinRoot P)) hx0
    rw [← aeval_def, ← aeval_def, hx, mul_eq_zero] at h1
    exact aeval_eq_zero_of_dvd_aeval_eq_zero h.dvd (h1.resolve_right (pow_ne_zero _ hx0))
  obtain ⟨j, hj, hjx⟩ : ∃ j < P.natDegree, x ^ Fintype.card F ^ j = x⁻¹ := by
    have h1 : x⁻¹ ∈ P.aroots (AdjoinRoot P) := mem_aroots.2 ⟨hP.ne_zero, hy⟩
    rw [TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx] at h1
    simpa using h1
  have h2 : P.natDegree ∣ 2 * j := by
    rw [← TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx, two_mul, pow_add, pow_mul, hjx,
      inv_pow, hjx, inv_inv]
  obtain ⟨m, hm⟩ := h2
  have hm2 : m < 2 := by
    by_contra! hc
    have := Nat.mul_le_mul_left P.natDegree hc
    omega
  rw [order_eq_orderOf_root]
  interval_cases m
  · obtain rfl : j = 0 := by omega
    left
    rw [orderOf_dvd_iff_pow_eq_one, sq]
    rw [pow_zero, pow_one] at hjx
    exact (congrArg (x * ·) hjx).trans (mul_inv_cancel₀ hx0)
  · right
    refine ⟨j, by omega, ?_⟩
    rw [orderOf_dvd_iff_pow_eq_one, Nat.card_eq_fintype_card, pow_succ, hjx]
    exact inv_mul_cancel₀ hx0

/-- Let `σ` be the automorphism `a ↦ a ^ k` of a field with `k ^ 2` elements. An irreducible
polynomial of degree `a` whose set of roots is closed under `x ↦ x⁻ᵏ` has an order that divides
`k ^ a + 1`. -/
theorem order_dvd_of_associated_map_reverse {k : ℕ} (hk : Nat.card F = k ^ 2) (σ : F ≃+* F)
    (hσ : ∀ a, σ a = a ^ k) (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0)
    (h : Associated (P.reverse.map (σ : F →+* F)) P) : P.order ∣ k ^ P.natDegree + 1 := by
  classical
  have := Fintype.ofFinite F
  have : Fact (Irreducible P) := ⟨hP⟩
  obtain ⟨p, hp⟩ := CharP.exists F
  have hpp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hpE : CharP (AdjoinRoot P) p := charP_of_injective_algebraMap (algebraMap F _).injective p
  obtain ⟨i, hi⟩ : ∃ i, k = p ^ i := by
    obtain ⟨m, -, hm⟩ := FiniteField.card F p
    rw [← Nat.card_eq_fintype_card, hk] at hm
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hpp.out).1 (hm ▸ dvd_pow_self k two_ne_zero)
    exact ⟨i, hi⟩
  let x := AdjoinRoot.root P
  let φ : AdjoinRoot P →+* AdjoinRoot P := iterateFrobenius _ p i
  have hφ : ∀ z, φ z = z ^ k := fun z => by rw [hi]; exact iterateFrobenius_def ..
  have hx : aeval x P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hx0 : x ≠ 0 := by
    intro hc
    rw [hc, aeval_def, eval₂_at_zero] at hx
    exact h0 ((map_eq_zero _).1 hx)
  have hy : aeval (φ x⁻¹) P = 0 := by
    have h1 := P.eval₂_inv_reverse_mul_pow (algebraMap F (AdjoinRoot P)) hx0
    rw [← aeval_def x P, hx, mul_eq_zero] at h1
    have h2 := congrArg φ (h1.resolve_right (pow_ne_zero _ hx0))
    rw [map_zero, hom_eval₂] at h2
    refine aeval_eq_zero_of_dvd_aeval_eq_zero h.dvd ?_
    rw [aeval_def, eval₂_map, ← h2]
    congr 1
    ext a
    simp only [RingHom.comp_apply, hφ, RingHom.coe_coe, hσ, map_pow]
  have hq : Fintype.card F = k ^ 2 := by rw [← Nat.card_eq_fintype_card, hk]
  have hself : x ^ Fintype.card F ^ P.natDegree = x :=
    (TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx).2 dvd_rfl
  -- an exponent between 1 and the degree
  obtain ⟨j, hj0, hj, hjx⟩ : ∃ j, 0 < j ∧ j ≤ P.natDegree ∧ x ^ Fintype.card F ^ j = φ x⁻¹ := by
    have h1 : φ x⁻¹ ∈ P.aroots (AdjoinRoot P) := mem_aroots.2 ⟨hP.ne_zero, hy⟩
    rw [TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx, Multiset.mem_map] at h1
    obtain ⟨j, hj, hjx⟩ := h1
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨_, hP.natDegree_pos, le_rfl, by rw [hself, ← hjx, pow_zero, pow_one]⟩
    · exact ⟨j, hj0, (Multiset.mem_range.1 hj).le, hjx⟩
  have h3 : x ^ k ^ (2 * j - 1) = x⁻¹ := by
    refine φ.injective ?_
    rw [← hjx, hφ, ← pow_mul, ← pow_succ, hq, ← pow_mul]
    congr 2
    omega
  have h4 : P.natDegree ∣ 2 * j - 1 := by
    rw [← TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx, hq, ← pow_mul, two_mul, pow_add,
      pow_mul, h3, inv_pow, h3, inv_inv]
  have h5 : 2 * j - 1 = P.natDegree := by
    obtain ⟨m, hm⟩ := h4
    have hm2 : m < 2 := by
      by_contra! hc
      have := Nat.mul_le_mul_left P.natDegree hc
      omega
    interval_cases m <;> omega
  rw [order_eq_orderOf_root, orderOf_dvd_iff_pow_eq_one, ← h5, pow_succ, h3]
  exact inv_mul_cancel₀ hx0

end Irreducible

/-! ### The reciprocal of a polynomial -/

namespace Polynomial

section Reciprocal

variable {F : Type*} [Field F]

/-- The reversed polynomial, with the automorphism `σ` applied to the coefficients. -/
noncomputable def mapReverse (σ : F ≃+* F) (P : F[X]) : F[X] := P.reverse.map (σ : F →+* F)

variable (σ : F ≃+* F)

theorem mapReverse_mul (P Q : F[X]) :
    mapReverse σ (P * Q) = mapReverse σ P * mapReverse σ Q := by
  rw [mapReverse, reverse_mul_of_domain, Polynomial.map_mul]; rfl

theorem mapReverse_one : mapReverse σ 1 = 1 := by
  rw [mapReverse, ← C_1, reverse_C, map_C, map_one]

theorem mapReverse_multiset_prod (s : Multiset F[X]) :
    mapReverse σ s.prod = (s.map (mapReverse σ)).prod := by
  induction s using Multiset.induction with
  | empty => simp [mapReverse_one]
  | cons a s ih => rw [Multiset.prod_cons, mapReverse_mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem coeff_zero_mapReverse_ne_zero {P : F[X]} (hP : P ≠ 0) : (mapReverse σ P).coeff 0 ≠ 0 := by
  rw [mapReverse, coeff_map, coeff_zero_reverse]
  exact (_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP)

theorem mapReverse_mapReverse (hσ : ∀ a, σ (σ a) = a) {P : F[X]} (h0 : P.coeff 0 ≠ 0) :
    mapReverse σ (mapReverse σ P) = P := by
  have h1 : (P.reverse.map (σ : F →+* F)).reverse = P.reverse.reverse.map (σ : F →+* F) :=
    reverse_map_of_leadingCoeff_ne_zero _ ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 fun h => h0 (by
      rw [reverse_eq_zero] at h; rw [h, coeff_zero])))
  rw [mapReverse, mapReverse, h1, reverse_reverse_of_coeff_zero_ne_zero h0, Polynomial.map_map]
  refine Eq.trans ?_ P.map_id
  congr 1
  exact RingHom.ext hσ

theorem isUnit_mapReverse {P : F[X]} (hP : IsUnit P) : IsUnit (mapReverse σ P) := by
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 hP
  rw [mapReverse, reverse_C, map_C]
  exact isUnit_C.2 (hu.map _)

theorem associated_mapReverse {P Q : F[X]} (h : Associated P Q) :
    Associated (mapReverse σ P) (mapReverse σ Q) := by
  obtain ⟨u, rfl⟩ := h
  rw [mapReverse_mul]
  exact (associated_mul_isUnit_right_iff (isUnit_mapReverse σ u.isUnit)).2 (Associated.refl _)

theorem irreducible_mapReverse (hσ : ∀ a, σ (σ a) = a) {P : F[X]} (hP : Irreducible P)
    (h0 : P.coeff 0 ≠ 0) : Irreducible (mapReverse σ P) := by
  have key : ∀ Q : F[X], Q.coeff 0 ≠ 0 → IsUnit (mapReverse σ Q) → IsUnit Q := fun Q hQ h => by
    rw [← mapReverse_mapReverse σ hσ hQ]; exact isUnit_mapReverse σ h
  refine ⟨fun h => hP.not_isUnit (key P h0 h), fun a b hab => ?_⟩
  have h1 := coeff_zero_mapReverse_ne_zero σ hP.ne_zero
  rw [hab, mul_coeff_zero] at h1
  have h2 : P = mapReverse σ a * mapReverse σ b := by
    rw [← mapReverse_mul, ← hab, mapReverse_mapReverse σ hσ h0]
  exact (hP.isUnit_or_isUnit h2).imp (key a (left_ne_zero_of_mul h1))
    (key b (right_ne_zero_of_mul h1))

theorem order_eq_of_associated {P Q : F[X]} (h : Associated P Q) : P.order = Q.order :=
  Nat.dvd_right_iff_eq.1 fun n => by
    rw [← dvd_X_pow_sub_one_iff_order_dvd, ← dvd_X_pow_sub_one_iff_order_dvd, h.dvd_iff_dvd_left]

theorem order_mapReverse {P : F[X]} (h0 : P.coeff 0 ≠ 0) : (mapReverse σ P).order = P.order := by
  rw [← order_reverse h0]
  refine Nat.dvd_right_iff_eq.1 fun n => ?_
  have h := map_dvd_map' (σ : F →+* F) (x := P.reverse) (y := X ^ n - 1)
  rw [← dvd_X_pow_sub_one_iff_order_dvd, ← dvd_X_pow_sub_one_iff_order_dvd, ← h, mapReverse,
    Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]

theorem natDegree_mapReverse {P : F[X]} (h0 : P.coeff 0 ≠ 0) :
    (mapReverse σ P).natDegree = P.natDegree := by
  rw [mapReverse, natDegree_map, reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr h0),
    Nat.sub_zero]

/-! ### All the factors -/

variable [Finite F]

/-- The common part of the two theorems below. -/
theorem exists_order_dvd_aux (hσ : ∀ a, σ (σ a) = a) {χ : F[X]} (h0 : χ.coeff 0 ≠ 0)
    (h : Associated (mapReverse σ χ) χ) (m β c : ℕ) (hm : 0 < m) (hβ : Nat.card F ≤ β ^ m)
    (hfix : ∀ P : F[X], Irreducible P → P.coeff 0 ≠ 0 → Associated (mapReverse σ P) P →
      P.order ∣ c ∨ ∃ a, m * P.natDegree = 2 * a ∧ P.order ≤ β ^ a) :
    ∃ N h, 0 < N ∧ N ≤ β ^ h ∧ 2 * h ≤ m * χ.natDegree ∧ N.Coprime (Nat.card F) ∧
      (∀ P : F[X], Irreducible P → P ∣ χ → P.order ∣ c * N) ∧
      (¬ Squarefree χ → 2 * h + 2 ≤ m * χ.natDegree) := by
  classical
  have hχ : χ ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  let s := normalizedFactors χ
  let star : F[X] → F[X] := fun P => normalize (mapReverse σ P)
  let free : F[X] → Prop := fun P => P.order ∣ c ∧ star P = P
  let w : F[X] → ℕ := fun P => m * P.natDegree
  have hirr : ∀ P ∈ s, Irreducible P := fun P hP => irreducible_of_normalized_factor P hP
  have hcoeff : ∀ {P : F[X]}, P ∣ χ → P.coeff 0 ≠ 0 := by
    rintro P ⟨Q, rfl⟩
    rw [mul_coeff_zero] at h0
    exact left_ne_zero_of_mul h0
  have hP0 : ∀ P ∈ s, P.coeff 0 ≠ 0 := fun P hP => hcoeff (dvd_of_mem_normalizedFactors hP)
  have hstar : s.map star = s := by
    have h1 : normalizedFactors (s.map (mapReverse σ)).prod =
        (s.map (mapReverse σ)).map normalize := by
      refine normalizedFactors_prod_eq _ fun P hP => ?_
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hP
      exact irreducible_mapReverse σ hσ (hirr Q hQ) (hP0 Q hQ)
    rw [Multiset.map_map] at h1
    refine h1.symm.trans (Associated.normalizedFactors_eq ?_)
    rw [← mapReverse_multiset_prod]
    exact (associated_mapReverse σ (prod_normalizedFactors hχ)).trans h
  have hassoc : ∀ P, Associated (star P) (mapReverse σ P) := fun P => normalize_associated _
  have hstar2 : ∀ P ∈ s, star (star P) = P := fun P hP => by
    have h1 := associated_mapReverse σ (hassoc P)
    rw [mapReverse_mapReverse σ hσ (hP0 P hP)] at h1
    exact (normalize_eq_normalize_iff_associated.2 h1).trans (normalize_normalized_factor P hP)
  have hdeg : (s.map w).sum = m * χ.natDegree := by
    have h1 := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hχ))
    rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors χ)] at h1
    rw [← h1, ← Multiset.sum_map_mul_left]
  have hpos : ∀ P ∈ s, 0 < P.order := fun P hP =>
    Nat.pos_of_ne_zero fun h => hP0 P hP (order_eq_zero_iff.1 h)
  have hle : ∀ P ∈ s, P.order ≤ β ^ w P := fun P hP => by
    refine (Nat.le_of_dvd ?_ ((hirr P hP).order_dvd_card_pow_sub_one (hP0 P hP))).trans
      ((Nat.sub_le _ _).trans ?_)
    · exact Nat.sub_pos_of_lt (Nat.one_lt_pow (hirr P hP).natDegree_pos.ne' Finite.one_lt_card)
    · rw [pow_mul]; exact Nat.pow_le_pow_left hβ _
  have hfix' : ∀ P ∈ s, ¬ free P → star P = P → ∃ a, w P = 2 * a ∧ P.order ≤ β ^ a :=
    fun P hP hf hs => (hfix P (hirr P hP) (hP0 P hP) (by
      have := hassoc P; rw [hs] at this; exact this.symm)).resolve_left fun h => hf ⟨h, hs⟩
  obtain ⟨N, k, hN, hNk, hk, hd, hr⟩ := s.toFinset.exists_common_multiple_of_involution star
    Polynomial.order w β c free
    (fun P hP => by
      rw [Multiset.mem_toFinset] at hP ⊢
      rw [← hstar]; exact Multiset.mem_map_of_mem _ hP)
    (fun P hP => hstar2 P (Multiset.mem_toFinset.1 hP))
    (fun P hP => hpos P (Multiset.mem_toFinset.1 hP))
    (fun P _ hf => ⟨hf.2, hf.1⟩)
    (fun P hP => hfix' P (Multiset.mem_toFinset.1 hP))
    (fun P hP _ => by
      rw [Multiset.mem_toFinset] at hP
      refine ⟨(order_eq_of_associated (hassoc P)).trans (order_mapReverse σ (hP0 P hP)), ?_,
        hle P hP⟩
      change m * _ = m * _
      rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hassoc P)),
        natDegree_mapReverse σ (hP0 P hP)])
  refine ⟨N, k, hN, hNk, ?_, ?_, fun P hP hPχ => ?_, fun hsq => ?_⟩
  · refine hk.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_)
    rw [← hdeg, Finset.sum_multiset_map_count]
    refine Finset.sum_le_sum fun P hP => ?_
    exact Nat.le_mul_of_pos_left _ (Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP))
  · refine Nat.Coprime.symm (Nat.coprime_of_dvd' fun r hr1 hr2 hr3 => ?_)
    obtain ⟨P, hP, hPr⟩ := hr r hr1 hr3
    rw [Multiset.mem_toFinset] at hP
    have h1 := hPr.trans ((hirr P hP).order_dvd_card_pow_sub_one (hP0 P hP))
    have h2 : r ∣ Nat.card F ^ P.natDegree := hr2.trans (dvd_pow_self _ (hirr P hP).natDegree_pos.ne')
    have h3 := (Nat.dvd_sub h2 h1)
    rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ Nat.card_pos)] at h3
  · obtain ⟨Q, hQ, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hχ hP hPχ
    rw [order_eq_of_associated hPQ]
    exact hd Q (Multiset.mem_toFinset.2 hQ)
  · refine (Nat.add_le_add_right hk 2).trans ?_
    rw [← hdeg]
    refine s.sum_toFinset_add_two_le star w free hstar
      (fun P hP => Nat.mul_pos hm (hirr P hP).natDegree_pos) (fun P hP hf hs => ?_) fun hn => ?_
    · obtain ⟨a, ha, -⟩ := hfix' P hP hf hs
      have := Nat.mul_pos hm (hirr P hP).natDegree_pos
      change 0 < w P at this
      omega
    · exact hsq ((squarefree_iff_nodup_normalizedFactors hχ).2 hn)

/-- **The orders of the factors of a self-reciprocal polynomial** `χ`, over a field with `q`
elements. They all divide `2 N`, for some `N ≤ (q + 1) ^ h` with `2 h` at most the degree of `χ`,
and at most the degree minus 2 if `χ` has a square factor. -/
theorem exists_order_dvd_of_associated_reverse {χ : F[X]} (h0 : χ.coeff 0 ≠ 0)
    (h : Associated χ.reverse χ) :
    ∃ N h, 0 < N ∧ N ≤ (Nat.card F + 1) ^ h ∧ 2 * h ≤ χ.natDegree ∧ N.Coprime (Nat.card F) ∧
      (∀ P : F[X], Irreducible P → P ∣ χ → P.order ∣ 2 * N) ∧
      (¬ Squarefree χ → 2 * h + 2 ≤ χ.natDegree) := by
  have hid : ∀ P : F[X], mapReverse (RingEquiv.refl F) P = P.reverse := fun P => P.reverse.map_id
  have := exists_order_dvd_aux (RingEquiv.refl F) (fun _ => rfl) h0 (by rwa [hid]) 1
    (Nat.card F + 1) 2 one_pos (by simp) fun P hP hP0 hPr => ?_
  · simpa only [one_mul] using this
  · rw [hid] at hPr
    refine (hP.order_dvd_of_associated_reverse hP0 hPr).imp_right ?_
    rintro ⟨b, hb, hb'⟩
    have hb0 : b ≠ 0 := by have := hP.natDegree_pos; omega
    refine ⟨b, by rw [one_mul, hb], (Nat.le_of_dvd (Nat.succ_pos _) hb').trans ?_⟩
    simpa using pow_add_pow_le (Nat.zero_le (Nat.card F)) (Nat.zero_le 1) hb0

/-- **The hermitian case.** Let `F` have `k ^ 2` elements, and let `σ` be the automorphism
`a ↦ a ^ k`. If the roots of `χ`, with multiplicity, are closed under `x ↦ x⁻ᵏ`, then the orders of
the irreducible factors of `χ` all divide some `N ≤ (k + 1) ^ h` with `h` at most the degree of `χ`,
and less than the degree if `χ` has a square factor. -/
theorem exists_order_dvd_of_associated_map_reverse {k : ℕ} (hk : Nat.card F = k ^ 2)
    (hσ : ∀ a, σ a = a ^ k) {χ : F[X]} (h0 : χ.coeff 0 ≠ 0)
    (h : Associated (χ.reverse.map (σ : F →+* F)) χ) :
    ∃ N h, 0 < N ∧ N ≤ (k + 1) ^ h ∧ h ≤ χ.natDegree ∧ N.Coprime (Nat.card F) ∧
      (∀ P : F[X], Irreducible P → P ∣ χ → P.order ∣ N) ∧
      (¬ Squarefree χ → h + 1 ≤ χ.natDegree) := by
  have := Fintype.ofFinite F
  have hσσ : ∀ a, σ (σ a) = a := fun a => by
    rw [hσ, hσ, ← pow_mul, ← sq, ← hk, Nat.card_eq_fintype_card, FiniteField.pow_card]
  obtain ⟨N, j, h1, h2, h3, h4, h5, h6⟩ := exists_order_dvd_aux σ hσσ h0 h 2 (k + 1) 1 two_pos
    (hk.trans_le (Nat.pow_le_pow_left (Nat.le_succ k) 2)) fun P hP hP0 hPr => .inr
      ⟨P.natDegree, rfl, (Nat.le_of_dvd (Nat.succ_pos _)
        (hP.order_dvd_of_associated_map_reverse hk σ hσ hP0 hPr)).trans (by
          simpa using pow_add_pow_le (Nat.zero_le k) (Nat.zero_le 1) hP.natDegree_pos.ne')⟩
  exact ⟨N, j, h1, h2, by omega, h4, by simpa only [one_mul] using h5, fun h => by
    have := h6 h; omega⟩

end Reciprocal

/-! ### From the factors to the polynomial -/

variable {F : Type*} [Field F]

/-- If the orders of the irreducible factors of a squarefree polynomial `χ` divide `M`, then `χ`
divides `X ^ M - 1`. -/
theorem dvd_X_pow_sub_one_of_squarefree {χ : F[X]} (hχ : Squarefree χ) {M : ℕ}
    (h : ∀ P : F[X], Irreducible P → P ∣ χ → P.order ∣ M) : χ ∣ X ^ M - 1 := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 : (X ^ M - 1 : F[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hM (1 : F)
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hχ.ne_zero h1,
    Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hχ.ne_zero).1 hχ)]
  intro P hP
  rw [mem_normalizedFactors_iff' hχ.ne_zero] at hP
  rw [mem_normalizedFactors_iff' h1]
  exact ⟨hP.1, hP.2.1, (dvd_X_pow_sub_one_iff_order_dvd _ _).2 (h P hP.1 hP.2.2)⟩

/-- If the orders of the irreducible factors of `χ` divide `M`, then `χ` divides
`X ^ (M * p ^ j) - 1` for some `j`, where `p` is the characteristic. -/
theorem exists_dvd_X_pow_sub_one (p : ℕ) [Fact p.Prime] [CharP F p] {χ : F[X]} (hχ : χ ≠ 0) {M : ℕ}
    (h : ∀ P : F[X], Irreducible P → P ∣ χ → P.order ∣ M) :
    ∃ j, χ ∣ X ^ (M * p ^ j) - 1 := by
  classical
  let s := normalizedFactors χ
  have h1 : ∀ t : Multiset F[X], (∀ P ∈ t, P ∣ X ^ M - 1) → t.prod ∣ (X ^ M - 1) ^ t.card := by
    intro t ht
    induction t using Multiset.induction with
    | empty => simp
    | cons P t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_dvd_mul (ht P (Multiset.mem_cons_self _ _))
        (ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ))
  refine ⟨s.card, (prod_normalizedFactors hχ).symm.dvd.trans ((h1 s fun P hP => ?_).trans ?_)⟩
  · exact (dvd_X_pow_sub_one_iff_order_dvd _ _).2
      (h P (irreducible_of_normalized_factor P hP) (dvd_of_mem_normalizedFactors hP))
  · rw [pow_mul, ← one_pow (p ^ s.card), ← sub_pow_char_pow]
    simpa using pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

end Polynomial
