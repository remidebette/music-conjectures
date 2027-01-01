module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Class sizes modulo a power of a prime

Let `A` be a rhythm on `n` pulses, `p` a prime, `M` a number that `p` does not divide, `m` a divisor of `M`, `k ≥ 0` and `T` a finite
set of exponents larger than `k`.

* `card_class_modEq_pow`: suppose that `Φ_{p^i d}` divides the mask of `A` for each divisor `d` of `M` that does not divide `m`
  and each `i ∈ T`. Then two classes of `A` modulo `M p^k` that agree modulo `m p^k` have the same number of points modulo `p ^ |T|`.
* `card_class_eq_of_cyclotomic_dvd`: if `Φ_{p^(i+1)}` divides the mask of `A`, two classes of `A` modulo `p^(i+1)` that agree
  modulo `p^i` have the same number of points.
* `card_class_five_eq_twelve`: for 60 onsets, as on 1440 pulses, if `Φ_80`, `Φ_160` and two of `Φ_2`, `Φ_4`, `Φ_8` divide the mask,
  the classes modulo 5 have 12 points each.

For `m = 1`, `k = 0` and one exponent, the first statement is `card_class_modEq`, where the exponent may also change with `d`.

Proof. The points of one class modulo `S = M p^k` give a polynomial `F_u`. Let `ζ` be a root of unity of order `p^i`, `i ∈ T`. For
`ω ^ S = 1` and `ω ^ (m p^k) ≠ 1`, the order of `ω ζ` is `p^i d` with `d ∣ M`, `¬ d ∣ m`, so `∑_u F_u(ζ) ω^u`, the mask at `ω ζ`, is 0.
So `F_u(ζ)` depends on `u` modulo `m p^k` only. Then `F_u - F_v` is a multiple of `Φ_{p^i}` for each `i ∈ T`, and `Φ_{p^i}(1) = p`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

variable {n : ℕ}

/-- The polynomial of the points of `A` in the class `u` modulo `s`. -/
private noncomputable def classPoly (A : Finset (ZMod n)) (s u : ℕ) : ℤ[X] :=
  ∑ a ∈ A with a.val % s = u, X ^ a.val

private theorem classPoly_eval_one (A : Finset (ZMod n)) (s u : ℕ) :
    (classPoly A s u).eval 1 = (A.filter fun a => a.val % s = u).card := by
  simp [classPoly, eval_finsetSum]

/-- The mask at `ω ζ`, where `ω ^ s = 1`, by the classes modulo `s`. -/
private theorem aeval_setMaskPoly_mul {s : ℕ} (hs : 0 < s) (A : Finset (ZMod n)) {ω : ℂ} (hω : ω ^ s = 1) (ζ : ℂ) :
    aeval (ω * ζ) (setMaskPoly A) = ∑ u ∈ Finset.range s, aeval ζ (classPoly A s u) * ω ^ u := by
  classical
  rw [setMaskPoly_def, map_sum,
    ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range s) (g := fun a => a.val % s)
      fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hs)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [classPoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : ω ^ a.val = ω ^ u := by
    rw [← (Finset.mem_filter.1 ha).2]
    exact pow_eq_pow_mod _ hω
  simp only [map_pow, aeval_X, mul_pow, h1, mul_comm]

/-- If the sums of `f` against the `S`-th roots of unity that are not `R`-th roots are zero, `f` is periodic modulo `R`. -/
private theorem eq_of_sum_mul_pow_eq_zero {R c : ℕ} (hR : 0 < R) (hc : 0 < c) (f : ℕ → ℂ)
    (h : ∀ ω : ℂ, ω ^ (R * c) = 1 → ω ^ R ≠ 1 → ∑ u ∈ Finset.range (R * c), f u * ω ^ u = 0) {u v : ℕ} (hu : u < R * c)
    (hv : v < R * c) (huv : u % R = v % R) : f u = f v := by
  classical
  have hS : 0 < R * c := Nat.mul_pos hR hc
  set G : ℂ[X] := ∑ u ∈ Finset.range (R * c), C (f u) * X ^ u with hG
  have hcoeff : ∀ i < R * c, G.coeff i = f i := fun i hi => by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]
  set H : ℂ[X] := ∑ j ∈ Finset.range c, (X ^ R) ^ j with hH
  have hHX : (X ^ R - 1) * H = X ^ (R * c) - 1 := by rw [hH, mul_geom_sum, pow_mul]
  have hX0 : (X ^ R - 1 : ℂ[X]) ≠ 0 := (monic_X_pow_sub_C (1 : ℂ) hR.ne').ne_zero
  have hdiv : (X ^ (R * c) - 1 : ℂ[X]) ∣ (X ^ R - 1) * G := by
    rw [X_pow_sub_one_eq_prod hS (Complex.isPrimitiveRoot_exp _ hS.ne')]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => pairwise_coprime_X_sub_C Function.injective_id hab) fun ω hω => ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_mul]
    by_cases h1 : ω ^ R = 1
    · simp [h1]
    · have h2 := h ω ((mem_nthRootsFinset hS _).1 hω) h1
      rw [hG, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X, h2, mul_zero]
  rw [← hHX] at hdiv
  obtain ⟨Q, hQ⟩ := (mul_dvd_mul_iff_left hX0).1 hdiv
  -- the quotient has degree less than `R`
  have hQR : ∀ i, R ≤ i → Q.coeff i = 0 := by
    intro i hi
    by_contra hne
    have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [h0, coeff_zero])
    have hm : H.Monic := by
      have h3 : (X ^ (R * c) - 1 : ℂ[X]).Monic := monic_X_pow_sub_C (1 : ℂ) hS.ne'
      rw [← hHX] at h3
      exact (monic_X_pow_sub_C (1 : ℂ) hR.ne').of_mul_monic_left h3
    have h4 : (X ^ R - 1 : ℂ[X]).natDegree + H.natDegree = R * c := by
      rw [← natDegree_mul hX0 hm.ne_zero, hHX]
      exact natDegree_X_pow_sub_C (a := (1 : ℂ))
    have h5 : (X ^ R - 1 : ℂ[X]).natDegree = R := natDegree_X_pow_sub_C (a := (1 : ℂ))
    have h6 : G.natDegree = H.natDegree + Q.natDegree := by rw [hQ, natDegree_mul hm.ne_zero hQ0]
    have h7 : G.natDegree ≤ R * c - 1 := natDegree_sum_le_of_forall_le _ _ fun a ha =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 ha; lia)
    have h8 := le_natDegree_of_ne_zero hne
    lia
  have hper : ∀ w < R * c, f w = Q.coeff (w % R) := by
    intro w hw
    have hwR := Nat.div_add_mod w R
    have hwc : w / R < c := Nat.div_lt_of_lt_mul hw
    rw [← hcoeff w hw, hQ, hH, Finset.sum_mul, finsetSum_coeff, Finset.sum_eq_single (w / R)]
    · rw [← pow_mul, coeff_X_pow_mul', ite_eq_left (Nat.mul_div_le w R)]
      congr 1
      lia
    · intro j _ hj
      rw [← pow_mul, coeff_X_pow_mul']
      split_ifs with h9
      · refine hQR _ ?_
        have h10 : j < w / R := lt_of_le_of_ne ((Nat.le_div_iff_mul_le hR).2 (by rwa [mul_comm])) hj
        have h11 : R * (j + 1) ≤ w := (Nat.mul_le_mul_left R h10).trans (Nat.mul_div_le w R)
        rw [Nat.mul_succ] at h11
        lia
      · rfl
    · exact fun h9 => absurd (Finset.mem_range.2 hwc) h9
  rw [hper u hu, hper v hv, huv]

/-- A polynomial divisible by `Φ_{p^i}` for each `i ∈ T`, `0 ∉ T`, has a value at 1 divisible by `p ^ |T|`. -/
private theorem pow_card_dvd_eval_one {p : ℕ} (hp : p.Prime) {T : Finset ℕ} (hT : 0 ∉ T) {F : ℤ[X]}
    (h : ∀ i ∈ T, cyclotomic (p ^ i) ℤ ∣ F) : (p : ℤ) ^ T.card ∣ F.eval 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ i ∈ T, cyclotomic (p ^ i) ℤ ∣ F :=
    Finset.prod_dvd_of_isRelPrime (fun i _ j _ hij => by
      refine ((cyclotomic.irreducible (pow_pos hp.pos i)).isRelPrime_iff_not_dvd).2 fun hd => hij ?_
      have h3 := eq_of_monic_of_associated (cyclotomic.monic _ ℤ) (cyclotomic.monic _ ℤ)
        ((cyclotomic.irreducible (pow_pos hp.pos i)).associated_of_dvd (cyclotomic.irreducible (pow_pos hp.pos j)) hd)
      exact Nat.pow_right_injective hp.two_le (cyclotomic_injective h3)) h
  have h2 := eval_dvd (x := 1) h1
  rw [eval_prod] at h2
  refine Eq.dvd ?_ |>.trans h2
  rw [Finset.prod_congr rfl fun i hi => ?_, Finset.prod_const]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 : i = 0 => hT (h0 ▸ hi))
  exact eval_one_cyclotomic_prime_pow k

section Main

variable {p M m k : ℕ} {A : Finset (ZMod n)} {T : Finset ℕ}

/-- The order of `ω ζ`, `ζ` of order `p ^ i` and `ω` in the `M p ^ k`-th roots of unity, `k < i`. -/
private theorem exists_orderOf_mul (hp : p.Prime) (hpM : ¬ p ∣ M) {i : ℕ} (hki : k < i) {ω ζ : ℂ}
    (hω : ω ^ (M * p ^ k) = 1) (hζ : IsPrimitiveRoot ζ (p ^ i)) :
    ∃ d, d ∣ M ∧ orderOf (ω * ζ) = p ^ i * d ∧ (m ∣ M → d ∣ m → ω ^ (m * p ^ k) = 1) := by
  have hpow : ∀ j, k ≤ j → ω ^ (M * p ^ j) = 1 := fun j hj => by
    rw [← Nat.sub_add_cancel hj, pow_add, mul_left_comm, pow_mul', hω, one_pow]
  have h1 : orderOf (ω * ζ) ∣ p ^ i * M := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [mul_pow, mul_comm (p ^ i) M, hpow i hki.le, one_mul, mul_comm M, pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨y, d, hy, hd, hyd⟩ := (Nat.dvd_mul).1 h1
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
  have hbi : b = i := by
    by_contra hne
    have h2 : p ^ b * d ∣ M * p ^ (i - 1) := by
      rw [mul_comm M]
      exact mul_dvd_mul (pow_dvd_pow p (by lia)) hd
    have h3 : (ω * ζ) ^ (M * p ^ (i - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.1 (hyd ▸ h2)
    rw [mul_pow, hpow (i - 1) (by lia), one_mul] at h3
    have h4 := (hζ.pow_eq_one_iff_dvd _).1 h3
    have h5 : p ^ (i - 1) * p ∣ p ^ (i - 1) * M := by
      rwa [← pow_succ, Nat.sub_add_cancel (by lia : 1 ≤ i), mul_comm _ M]
    exact hpM (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h5)
  subst hbi
  refine ⟨d, hd, hyd.symm, fun hm hdm => ?_⟩
  have h2 : (ω * ζ) ^ (p ^ b * m) = 1 := orderOf_dvd_iff_pow_eq_one.1 (hyd ▸ mul_dvd_mul_left _ hdm)
  rw [mul_pow, pow_mul ζ, hζ.pow_eq_one, one_pow, mul_one] at h2
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hω)
  refine orderOf_dvd_iff_pow_eq_one.1 (h3.trans ?_)
  have h4 : Nat.Coprime (p ^ (b - k)) M := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM).pow_left _
  obtain ⟨e, rfl⟩ := hm
  have h5 : Nat.Coprime (p ^ (b - k)) e := h4.coprime_mul_left_right
  rw [show p ^ b * m = m * p ^ k * p ^ (b - k) by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hki.le, mul_comm], show m * e * p ^ k = m * p ^ k * e by ring,
    Nat.gcd_mul_left, h5.gcd_eq_one, mul_one]

private theorem aeval_mul_eq_zero {i d : ℕ} {ω ζ : ℂ} (h0 : 0 < p ^ i * d) (ho : orderOf (ω * ζ) = p ^ i * d)
    (h : cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) : aeval (ω * ζ) (setMaskPoly A) = 0 := by
  obtain ⟨Q, hQ⟩ := h
  have h2 : IsPrimitiveRoot (ω * ζ) (p ^ i * d) := ho ▸ IsPrimitiveRoot.orderOf _
  rw [hQ, map_mul, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, map_cyclotomic,
    (h2.isRoot_cyclotomic h0).eq_zero, zero_mul]

private theorem cyclotomic_dvd_of_aeval_eq_zero {q : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) {F : ℤ[X]}
    (h : aeval ζ F = 0) : cyclotomic q ℤ ∣ F := by
  rw [cyclotomic_eq_minpoly hζ hq]
  exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hq) h

/-- **Class sizes modulo a power of a prime.** -/
theorem card_class_modEq_pow (hp : p.Prime) (hpM : ¬ p ∣ M) (hm : m ∣ M) (hT : ∀ i ∈ T, k < i)
    (h : ∀ i ∈ T, ∀ d, d ∣ M → ¬ d ∣ m → cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) {u v : ℕ}
    (hu : u < M * p ^ k) (hv : v < M * p ^ k) (huv : u % (m * p ^ k) = v % (m * p ^ k)) :
    (A.filter fun a => a.val % (M * p ^ k) = u).card ≡ (A.filter fun a => a.val % (M * p ^ k) = v).card
      [MOD p ^ T.card] := by
  have hS : 0 < M * p ^ k := by lia
  have hM : 0 < M := Nat.pos_of_mul_pos_right hS
  rw [Nat.modEq_iff_dvd, ← classPoly_eval_one, ← classPoly_eval_one, ← eval_sub, Nat.cast_pow]
  refine pow_card_dvd_eval_one hp (fun h0 => absurd (hT 0 h0) (Nat.not_lt_zero _)) fun i hi => ?_
  have hζ := Complex.isPrimitiveRoot_exp (p ^ i) (pow_pos hp.pos i).ne'
  refine cyclotomic_dvd_of_aeval_eq_zero (pow_pos hp.pos i) hζ ?_
  obtain ⟨e, he⟩ := hm
  have hSe : M * p ^ k = m * p ^ k * e := by rw [he]; ring
  have hme : 0 < m * p ^ k ∧ 0 < e := by
    rw [hSe] at hS
    exact ⟨Nat.pos_of_mul_pos_right hS, Nat.pos_of_mul_pos_left hS⟩
  rw [map_sub, sub_eq_zero]
  refine (eq_of_sum_mul_pow_eq_zero hme.1 hme.2 (fun w => aeval _ (classPoly A (M * p ^ k) w)) (fun ω hω h1 => ?_)
    (hSe ▸ hu) (hSe ▸ hv) huv).symm
  rw [← hSe] at hω ⊢
  rw [← aeval_setMaskPoly_mul hS A hω]
  obtain ⟨d, hd, ho, h2⟩ := exists_orderOf_mul (m := m) hp hpM (hT i hi) hω hζ
  exact aeval_mul_eq_zero (Nat.mul_pos (pow_pos hp.pos i) (Nat.pos_of_dvd_of_pos hd hM)) ho
    (h i hi d hd fun h3 => h1 (h2 ⟨e, he⟩ h3))

/-- **Equal classes at one level**: if `Φ_{p^(i+1)}` divides the mask, two classes modulo `p ^ (i + 1)` that agree modulo
`p ^ i` have the same number of points. -/
theorem card_class_eq_of_cyclotomic_dvd {i : ℕ} (hp : p.Prime) (h : cyclotomic (p ^ (i + 1)) ℤ ∣ setMaskPoly A) {u v : ℕ}
    (hu : u < p ^ (i + 1)) (hv : v < p ^ (i + 1)) (huv : u % p ^ i = v % p ^ i) :
    (A.filter fun a => a.val % p ^ (i + 1) = u).card = (A.filter fun a => a.val % p ^ (i + 1) = v).card := by
  have key : ∀ w, aeval (1 : ℂ) (classPoly A (p ^ (i + 1)) w) = (A.filter fun a => a.val % p ^ (i + 1) = w).card :=
    fun w => by simp [classPoly]
  have h1 := eq_of_sum_mul_pow_eq_zero (pow_pos hp.pos i) hp.pos
    (fun w => aeval (1 : ℂ) (classPoly A (p ^ (i + 1)) w)) (fun ω hω hω1 => by
      rw [← pow_succ] at hω ⊢
      rw [← aeval_setMaskPoly_mul (pow_pos hp.pos _) A hω]
      have : Fact p.Prime := ⟨hp⟩
      have ho : orderOf (ω * 1) = p ^ (i + 1) * 1 := by rw [mul_one, mul_one]; exact orderOf_eq_prime_pow hω1 hω
      exact aeval_mul_eq_zero (by rw [mul_one]; exact pow_pos hp.pos _) ho (by rwa [mul_one]))
    (by rwa [← pow_succ]) (by rwa [← pow_succ]) huv
  simp only [key] at h1
  exact_mod_cast h1

end Main

/-! ### 60 onsets, as on 1440 pulses -/

private theorem card_filter_mod {A : Finset (ZMod n)} {s w : ℕ} (hs : s ∣ 40) :
    (A.filter fun a => a.val % s = w).card =
      ∑ u ∈ Finset.range 40, if u % s = w then (A.filter fun a => a.val % 40 = u).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => a.val % 40) (t := Finset.range 40) fun a _ =>
    Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by decide)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.filter_filter]
  split_ifs with h
  · refine congrArg _ (Finset.filter_congr fun a _ => and_iff_right_of_imp fun h1 => ?_)
    rw [← h, ← h1, Nat.mod_mod_of_dvd _ hs]
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ h1 => h ?_)
    rw [← h1.1, ← h1.2, Nat.mod_mod_of_dvd _ hs]

open Finset in
private theorem five_arith (f : ℕ → ℕ) (h4 : ∀ u < 40, f u % 4 = f (u % 8) % 4) (h1 : ∑ u ∈ range 40, f u = 60)
    (N : ℕ → ℕ) (hN : ∀ j, N j = ∑ i ∈ range 5, f (j + 8 * i))
    (h : (N 0 + N 2 + N 4 + N 6 = N 1 + N 3 + N 5 + N 7 ∧ N 0 + N 4 = N 2 + N 6 ∧ N 1 + N 5 = N 3 + N 7) ∨
      (N 0 + N 2 + N 4 + N 6 = N 1 + N 3 + N 5 + N 7 ∧ N 0 = N 4 ∧ N 1 = N 5 ∧ N 2 = N 6 ∧ N 3 = N 7) ∨
      ((N 0 + N 4 = N 2 + N 6 ∧ N 1 + N 5 = N 3 + N 7) ∧ N 0 = N 4 ∧ N 1 = N 5 ∧ N 2 = N 6 ∧ N 3 = N 7))
    (C : ℕ → ℕ) (hC : ∀ w, C w = ∑ i ∈ range 8, f (w + 5 * i)) : ∀ w < 5, C w = 12 := by
  have hr : ∀ j < 8, N j % 4 = f j % 4 := fun j hj => by
    have a0 := h4 j (by lia); have a1 := h4 (j + 8) (by lia); have a2 := h4 (j + 16) (by lia)
    have a3 := h4 (j + 24) (by lia); have a4 := h4 (j + 32) (by lia)
    rw [hN]; simp only [sum_range_succ, sum_range_zero]
    rw [show (j + 8) % 8 = j by lia] at a1; rw [show (j + 16) % 8 = j by lia] at a2
    rw [show (j + 24) % 8 = j by lia] at a3; rw [show (j + 32) % 8 = j by lia] at a4
    norm_num; lia
  have hge : ∀ u < 40, f (u % 8) % 4 ≤ f u := fun u hu => (h4 u hu) ▸ Nat.mod_le _ _
  have hCge : ∀ w < 5, ∑ j ∈ range 8, N j % 4 ≤ C w := fun w hw => by
    rw [hC]
    have b := fun i (hi : i < 8) => hge (w + 5 * i) (by lia)
    have b0 := b 0 (by lia); have b1 := b 1 (by lia); have b2 := b 2 (by lia); have b3 := b 3 (by lia)
    have b4 := b 4 (by lia); have b5 := b 5 (by lia); have b6 := b 6 (by lia); have b7 := b 7 (by lia)
    rw [sum_congr rfl fun j hj => hr j (mem_range.1 hj)]
    interval_cases w <;> simp only [sum_range_succ, sum_range_zero] at * <;> norm_num at * <;> lia
  have hCs : C 0 + C 1 + C 2 + C 3 + C 4 = 60 := by
    rw [← h1]; simp only [hC, sum_range_succ, sum_range_zero]; norm_num; lia
  have hNs : N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 = 60 := by
    rw [← h1]; simp only [hN, sum_range_succ, sum_range_zero]; norm_num; lia
  have h12 : 12 ≤ ∑ j ∈ range 8, N j % 4 := by
    clear hr hge hCge h4 hN hC h1 hCs
    simp only [sum_range_succ, sum_range_zero]
    generalize N 0 = a at *; generalize N 1 = b at *; generalize N 2 = c at *; generalize N 3 = d at *
    generalize N 4 = e at *; generalize N 5 = g at *; generalize N 6 = i at *; generalize N 7 = k at *
    have key : ∀ x y : ℕ, x + y = 15 → 3 ≤ x % 4 + y % 4 := fun x y h => by lia
    obtain h | h | h := h
    · have := key a e (by lia); have := key b g (by lia); have := key c i (by lia); have := key d k (by lia); lia
    · obtain ⟨h0, rfl, rfl, rfl, rfl⟩ := h
      have := key a c (by lia); have := key b d (by lia); lia
    · obtain ⟨⟨h0, h0'⟩, rfl, rfl, rfl, rfl⟩ := h
      have := key a b (by lia); have := key c d (by lia); lia
  have c0 := hCge 0 (by lia); have c1 := hCge 1 (by lia); have c2 := hCge 2 (by lia)
  have c3 := hCge 3 (by lia); have c4 := hCge 4 (by lia)
  intro w hw; interval_cases w <;> lia

/-- **60 onsets**: if `Φ_80`, `Φ_160` and two of `Φ_2`, `Φ_4`, `Φ_8` divide the mask, the classes modulo 5 have 12 points each.
On 1440 pulses this leaves, for 60 onsets and these orders, only equal classes. -/
theorem card_class_five_eq_twelve {A : Finset (ZMod n)} (hA : A.card = 60) (h80 : cyclotomic 80 ℤ ∣ setMaskPoly A)
    (h160 : cyclotomic 160 ℤ ∣ setMaskPoly A)
    (h : (cyclotomic 2 ℤ ∣ setMaskPoly A ∧ cyclotomic 4 ℤ ∣ setMaskPoly A) ∨
      (cyclotomic 2 ℤ ∣ setMaskPoly A ∧ cyclotomic 8 ℤ ∣ setMaskPoly A) ∨
      (cyclotomic 4 ℤ ∣ setMaskPoly A ∧ cyclotomic 8 ℤ ∣ setMaskPoly A)) {w : ℕ} (hw : w < 5) :
    (A.filter fun a => a.val % 5 = w).card = 12 := by
  -- the classes modulo 40 that agree modulo 8 have the same size modulo 4
  have h4 : ∀ u < 40, (A.filter fun a => a.val % 40 = u).card % 4 = (A.filter fun a => a.val % 40 = u % 8).card % 4 :=
    fun u hu => card_class_modEq_pow (p := 2) (M := 5) (m := 1) (k := 3) (T := {4, 5}) Nat.prime_two (by decide)
      (one_dvd _) (by simp) (fun i hi d hd hd1 => by
        obtain rfl | rfl := (Nat.dvd_prime Nat.prime_five).1 hd
        · exact absurd (dvd_refl 1) hd1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          obtain rfl | rfl := hi
          exacts [h80, h160]) hu (by lia) (by lia)
  have h2 : cyclotomic 2 ℤ ∣ setMaskPoly A →
      (A.filter fun a => a.val % 2 = 0).card = (A.filter fun a => a.val % 2 = 1).card := fun h =>
    card_class_eq_of_cyclotomic_dvd (p := 2) (i := 0) Nat.prime_two h (by decide) (by decide) (by decide)
  have h4' : cyclotomic 4 ℤ ∣ setMaskPoly A → ∀ j < 2,
      (A.filter fun a => a.val % 4 = j).card = (A.filter fun a => a.val % 4 = j + 2).card := fun h j hj =>
    card_class_eq_of_cyclotomic_dvd (p := 2) (i := 1) Nat.prime_two h (by lia) (by lia) (by lia)
  have h8 : cyclotomic 8 ℤ ∣ setMaskPoly A → ∀ j < 4,
      (A.filter fun a => a.val % 8 = j).card = (A.filter fun a => a.val % 8 = j + 4).card := fun h j hj =>
    card_class_eq_of_cyclotomic_dvd (p := 2) (i := 2) Nat.prime_two h (by lia) (by lia) (by lia)
  have h1 : ∑ u ∈ Finset.range 40, (A.filter fun a => a.val % 40 = u).card = 60 := by
    rw [← hA]
    exact (Finset.card_eq_sum_card_fiberwise fun a _ =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by decide)))).symm
  simp only [card_filter_mod (show 2 ∣ 40 by decide)] at h2
  simp only [card_filter_mod (show 4 ∣ 40 by decide)] at h4'
  simp only [card_filter_mod (show 8 ∣ 40 by decide)] at h8
  rw [card_filter_mod (show 5 ∣ 40 by decide)]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ u, (A.filter fun a => a.val % 40 = u).card = f u := ⟨_, fun _ => rfl⟩
  simp only [hf] at h4 h1 h2 h4' h8 ⊢
  have hmod5 : (∑ u ∈ Finset.range 40, if u % 5 = w then f u else 0) = ∑ i ∈ Finset.range 8, f (w + 5 * i) := by
    interval_cases w <;> simp [Finset.sum_range_succ]
  rw [hmod5]
  refine five_arith f h4 h1 (fun j => ∑ i ∈ Finset.range 5, f (j + 8 * i)) (fun _ => rfl) ?_
    (fun w => ∑ i ∈ Finset.range 8, f (w + 5 * i)) (fun _ => rfl) w hw
  have e4 := fun h => And.intro (h4' h 0 (by decide)) (h4' h 1 (by decide))
  have e8 := fun h => And.intro (h8 h 0 (by decide)) (And.intro (h8 h 1 (by decide))
    (And.intro (h8 h 2 (by decide)) (h8 h 3 (by decide))))
  clear h4 h4' h8 h1 hmod5 h80 h160 hA
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ := h
  · have a1 := h2 h
    have a2 := e4 h'
    clear h2 e4 e8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2 ⊢
    norm_num at a1 a2 ⊢
    lia
  · have a1 := h2 h
    have a2 := e8 h'
    clear h2 e4 e8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2 ⊢
    norm_num at a1 a2 ⊢
    lia
  · have a1 := e4 h
    have a2 := e8 h'
    clear h2 e4 e8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1 a2 ⊢
    norm_num at a1 a2 ⊢
    lia

end TilingCanons
