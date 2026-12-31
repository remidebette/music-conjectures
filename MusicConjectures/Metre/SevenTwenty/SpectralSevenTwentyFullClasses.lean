module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Full classes modulo 80 and 144 for 60 onsets on 720 pulses

For a spectral pair `(A, B)` of size `60` in `ℤ/720`:

1. **Mod-`p` cyclotomic reduction** (`TilingCanons.dvd_card_class_of_cyclotomic_dvd`):
   If `p` is prime, `p ∤ m`, `m ∣ n`, `p ∣ |B|`, and for every `d > 1` dividing `m` there is `k : ℕ`
   such that `Φ_{p^k * d} ∣ setMaskPoly B`, then `p` divides the size of every residue class of
   `B` modulo `m`.
2. **Class-size bound modulo `80`** (`TilingCanons.card_class_80_le_three`):
   Since `9 ∤ 60`, every residue class of `A` or `B` modulo `80` has at most `3` elements.
3. **Full classes imply tiling**:
   - Modulo `80` (`TilingCanons.isTiling_of_full_80`): if every nonempty class of `A` or `B`
     modulo `80` has `3` elements, then `A` tiles.
   - Modulo `144` (`TilingCanons.isTiling_of_full_144`): if every nonempty class of `A` or `B`
     modulo `144` has `5` elements, then `A` tiles.
4. **Missing orders** (`TilingCanons.exists_missing_order_80`, `TilingCanons.exists_missing_order_144`):
   If `A` does not tile, then there exists `d > 1` dividing `80` such that no difference of `A`
   has order `d`, `3 * d`, or `9 * d` (and similarly for `B`), and there exists `d > 1` dividing
   `144` such that no difference of `A` has order `d` or `5 * d` (and similarly for `B`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-! ### Mod-`p` cyclotomic reduction -/

section ModPReduction

/-- In `(ZMod p)[X]`, `Φ_d ∣ Φ_{p^k * d}` whenever `p` is prime and `p ∤ d`. -/
theorem cyclotomic_dvd_cyclotomic_pow_mul {p d : ℕ} [hp : Fact p.Prime] (hd : ¬ p ∣ d) (k : ℕ) :
    cyclotomic d (ZMod p) ∣ cyclotomic (p ^ k * d) (ZMod p) := by
  have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero p)
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : expand (ZMod p) p (cyclotomic (p ^ k * d) (ZMod p)) =
        cyclotomic (p ^ k * d) (ZMod p) ^ p := by
      refine Polynomial.induction_on' (cyclotomic (p ^ k * d) (ZMod p)) ?_ ?_
      · intro f g hf hg; rw [map_add, hf, hg, add_pow_char]
      · intro n a; rw [expand_monomial, monomial_pow, ZMod.pow_card]
    by_cases hk : k = 0
    · subst hk
      simp only [pow_zero, one_mul] at hmul ⊢
      have hexp : cyclotomic (p * d) (ZMod p) * cyclotomic d (ZMod p) =
          expand (ZMod p) p (cyclotomic d (ZMod p)) := by
        have h1 := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp.out hd (R := ZMod p)
        rw [mul_comm d p] at h1
        exact h1.symm
      rw [hmul] at hexp
      have hp2 : 2 ≤ p := hp.out.two_le
      have hne : cyclotomic d (ZMod p) ≠ 0 := (cyclotomic.monic d (ZMod p)).ne_zero
      have hpow : cyclotomic d (ZMod p) ^ p = cyclotomic d (ZMod p) ^ (p - 1) * cyclotomic d (ZMod p) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      rw [hpow] at hexp
      have heq : cyclotomic (p * d) (ZMod p) = cyclotomic d (ZMod p) ^ (p - 1) :=
        mul_right_cancel₀ hne hexp
      rw [show p ^ (0 + 1) * d = p * d by ring, heq]
      exact dvd_pow_self _ (by omega : p - 1 ≠ 0)
    · have hexp : cyclotomic (p ^ (k + 1) * d) (ZMod p) =
          expand (ZMod p) p (cyclotomic (p ^ k * d) (ZMod p)) := by
        have hdv : p ∣ p ^ k * d := dvd_mul_of_dvd_left (dvd_pow_self p hk) d
        have h1 := Polynomial.cyclotomic_expand_eq_cyclotomic hp.out hdv (R := ZMod p)
        rw [show p ^ k * d * p = p ^ (k + 1) * d by ring] at h1
        exact h1.symm
      rw [hexp, hmul]
      exact dvd_trans ih (dvd_pow_self _ hp.out.ne_zero)

/-- **Mod-`p` cyclotomic reduction.** If `p` is prime, `p ∤ m`, `m ∣ n`, `p ∣ |B|`, and for every
`d > 1` dividing `m` there exists `k : ℕ` with `Φ_{p^k * d} ∣ setMaskPoly B`, then `p` divides
the size of every residue class of `B` modulo `m`. -/
theorem dvd_card_class_of_cyclotomic_dvd {n p m : ℕ} [NeZero n] [hp : Fact p.Prime]
    (hpm : ¬ p ∣ m) {B : Finset (ZMod n)} (hB : p ∣ B.card)
    (hcyc : ∀ d ∈ m.divisors, 1 < d → ∃ k : ℕ, cyclotomic (p ^ k * d) ℤ ∣ setMaskPoly B)
    (r : ℕ) :
    p ∣ (B.filter fun b => b.val % m = r % m).card := by
  have hm0 : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let c : ℕ → ℕ := fun j => (B.filter fun b => b.val % m = j).card
  let Q : (ZMod p)[X] := ∑ j ∈ Finset.range m, C (c j : ZMod p) * X ^ j
  -- Every `Φ_d` dividing `X^m - 1` divides `Q` in `(ZMod p)[X]`
  have hΦ_dvd : ∀ d ∈ m.divisors, cyclotomic d (ZMod p) ∣ Q := by
    intro d hd
    have hdm : d ∣ m := (Nat.mem_divisors.1 hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
    by_cases hd1 : d = 1
    · subst hd1
      rw [cyclotomic_one]
      refine Polynomial.dvd_iff_isRoot.2 ?_
      change Q.eval 1 = 0
      have hQ1 : Q.eval 1 = (∑ j ∈ Finset.range m, c j : ℕ) := by
        dsimp only [Q]
        rw [← Polynomial.coe_evalRingHom, map_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hQ1]
      have hsum : ∑ j ∈ Finset.range m, c j = B.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.range m)
          (g := fun b : ZMod n => b.val % m)
          (fun b _ => Finset.mem_range.2 (Nat.mod_lt _ hm_pos)) (fun _ => 1)]
        exact Finset.sum_congr rfl fun j _ => by simp [c]
      rw [hsum]
      exact (ZMod.natCast_eq_zero_iff B.card p).2 hB
    · have hgt : 1 < d := by omega
      obtain ⟨k, hk⟩ := hcyc d hd hgt
      have hpd : ¬ p ∣ d := fun h => hpm (h.trans hdm)
      have h1 : cyclotomic (p ^ k * d) (ZMod p) ∣ (setMaskPoly B).map (Int.castRingHom (ZMod p)) := by
        rw [← map_cyclotomic (p ^ k * d) (Int.castRingHom (ZMod p))]
        exact map_dvd _ hk
      have h2 : cyclotomic d (ZMod p) ∣ (setMaskPoly B).map (Int.castRingHom (ZMod p)) :=
        (cyclotomic_dvd_cyclotomic_pow_mul hpd k).trans h1
      have h3 : cyclotomic d (ZMod p) ∣ (X ^ m - 1 : (ZMod p)[X]) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hm_pos (ZMod p)]
        exact Finset.dvd_prod_of_mem _ hd
      have hmod : (X ^ m - 1 : (ZMod p)[X]) ∣ (setMaskPoly B).map (Int.castRingHom (ZMod p)) - Q := by
        rw [setMaskPoly_def, Polynomial.map_sum]
        have hfib : ∑ b ∈ B, (X ^ b.val : (ZMod p)[X]) =
            ∑ j ∈ Finset.range m, ∑ b ∈ B.filter (fun b => b.val % m = j), (X ^ b.val : (ZMod p)[X]) :=
          (Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.range m)
            (g := fun b : ZMod n => b.val % m)
            (fun b _ => Finset.mem_range.2 (Nat.mod_lt _ hm_pos)) _).symm
        simp only [Polynomial.map_pow, map_X]
        rw [hfib, show Q = ∑ j ∈ Finset.range m,
            ∑ _b ∈ B.filter (fun b => b.val % m = j), (X ^ j : (ZMod p)[X]) by
          simp [Q, c, Finset.sum_const, nsmul_eq_mul]]
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun b hb => ?_
        have hbj : b.val % m = j := (Finset.mem_filter.1 hb).2
        have hb_eq : b.val = j + m * (b.val / m) := by
          have := Nat.div_add_mod b.val m; omega
        rw [hb_eq, pow_add, pow_mul, ← mul_sub_one]
        refine dvd_mul_of_dvd_right ?_ _
        have := sub_dvd_pow_sub_pow (X ^ m : (ZMod p)[X]) 1 (b.val / m)
        simpa using this
      exact (dvd_sub_right h2).1 (h3.trans hmod)
  -- The `Φ_d` are pairwise coprime since `X^m - 1` is separable over `ZMod p`
  have hsep : (X ^ m - 1 : (ZMod p)[X]).Separable := by
    have hm_ne : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).1 hpm
    rw [Polynomial.Separable, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero]
    refine ⟨-1, C (m : ZMod p)⁻¹ * X, ?_⟩
    have hx : X ^ (m - 1) * X = (X ^ m : (ZMod p)[X]) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hC : C (m : ZMod p)⁻¹ * (m : (ZMod p)[X]) = 1 := by
      rw [show (m : (ZMod p)[X]) = C (m : ZMod p) by simp, ← map_mul, inv_mul_cancel₀ hm_ne, map_one]
    calc (-1 : (ZMod p)[X]) * (X ^ m - 1) + C (m : ZMod p)⁻¹ * X * ((m : (ZMod p)[X]) * X ^ (m - 1))
        = -(X ^ m) + 1 + (C (m : ZMod p)⁻¹ * (m : (ZMod p)[X])) * (X ^ (m - 1) * X) := by ring
      _ = -(X ^ m) + 1 + 1 * X ^ m := by rw [hC, hx]
      _ = 1 := by ring
  have hprod_eq : ∏ d ∈ m.divisors, cyclotomic d (ZMod p) = X ^ m - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hm_pos (ZMod p)
  have hpw : (m.divisors : Set ℕ).Pairwise (fun d₁ d₂ => IsCoprime (cyclotomic d₁ (ZMod p)) (cyclotomic d₂ (ZMod p))) := by
    intro d₁ hd₁ d₂ hd₂ hne
    have hmem : cyclotomic d₁ (ZMod p) * cyclotomic d₂ (ZMod p) ∣ ∏ d ∈ m.divisors, cyclotomic d (ZMod p) := by
      have h1 : ({d₁, d₂} : Finset ℕ) ⊆ m.divisors := by
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hd₁
        · exact (Finset.mem_singleton.1 hx) ▸ hd₂
      simpa [Finset.prod_pair hne] using Finset.prod_dvd_prod_of_subset _ _ _ h1
    rw [hprod_eq] at hmem
    obtain ⟨u, v, huv⟩ := hsep.of_dvd hmem
    refine ⟨u * cyclotomic d₂ (ZMod p) + v * derivative (cyclotomic d₂ (ZMod p)),
      v * derivative (cyclotomic d₁ (ZMod p)), ?_⟩
    rw [Polynomial.derivative_mul] at huv
    linear_combination huv
  have hXm_dvd : (X ^ m - 1 : (ZMod p)[X]) ∣ Q := by
    rw [← hprod_eq]
    exact Finset.prod_dvd_of_coprime hpw hΦ_dvd
  -- `deg Q < m`, so `Q = 0`
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hdeg : (X ^ m - 1 : (ZMod p)[X]).natDegree ≤ Q.natDegree :=
      Polynomial.natDegree_le_of_dvd hXm_dvd hne
    have hdeg_lhs : (X ^ m - 1 : (ZMod p)[X]).natDegree = m := by
      rw [show (1 : (ZMod p)[X]) = C 1 by rfl, Polynomial.natDegree_X_pow_sub_C]
    have hdeg_rhs : Q.natDegree < m := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hm_pos, fun j hj => ?_⟩
      have hj' := Finset.mem_range.1 hj
      calc (C (c j : ZMod p) * X ^ j).natDegree
          ≤ (C (c j : ZMod p)).natDegree + (X ^ j : (ZMod p)[X]).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + j := by simp
        _ < m := by omega
    omega
  have hcoeff : Q.coeff (r % m) = 0 := by rw [hQ_zero, coeff_zero]
  have hr_mem : r % m ∈ Finset.range m := Finset.mem_range.2 (Nat.mod_lt r hm_pos)
  have hQ_coeff : Q.coeff (r % m) = (c (r % m) : ZMod p) := by
    dsimp only [Q]
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single (r % m)]
    · simp
    · intro j _ hj; rw [ite_eq_right hj.symm, mul_zero]
    · intro h; exact absurd hr_mem h
  rw [hQ_coeff] at hcoeff
  exact (ZMod.natCast_eq_zero_iff (c (r % m)) p).1 hcoeff

end ModPReduction

/-! ### Helper: order of a difference in `ℤ/720` -/

/-- The order of `x : ZMod n` (as `n / gcd(x.val, n)`). -/
def diffOrd (n : ℕ) (x : ZMod n) : ℕ := n / Nat.gcd x.val n

/-- For a spectral pair `(A, B)` on `ℤ/n`, any difference `a₁ ≠ a₂` in `A` gives
`cyclotomic (diffOrd n (a₁ - a₂)) ℤ ∣ setMaskPoly B`. -/
theorem cyclotomic_diffOrd_dvd_of_isSpectralPair {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (h : ZMod.IsSpectralPair A B) {a₁ a₂ : ZMod n} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) :
    cyclotomic (diffOrd n (a₁ - a₂)) ℤ ∣ setMaskPoly B :=
  cyclotomic_dvd_of_isSpectralPair h.symm ha₁ ha₂ hne

/-- If `d` is a positive divisor of `80` and `B` has a difference of order `3` and one of order `9`,
then `9 ∣ B.card`. Hence for `|B| = 60`, at most one of `Φ_3, Φ_9` divides `setMaskPoly B`. -/
theorem not_both_three_nine_720 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) :
    ¬ (cyclotomic 3 ℤ ∣ setMaskPoly B ∧ cyclotomic 9 ℤ ∣ setMaskPoly B) := by
  rintro ⟨h3, h9⟩
  have hdv := pow_card_levels_dvd (p := 3) (k := 2) Nat.prime_three (by norm_num : 3 ^ 2 ∣ 720) B
  have hsub : ({1, 2} : Finset ℕ) ⊆ levels 3 2 B := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mem_levels.2 ⟨by simp, by simpa using h3⟩
    · rw [Finset.mem_singleton.1 hi]
      exact mem_levels.2 ⟨by simp, by simpa using h9⟩
  have hcard : 2 ≤ (levels 3 2 B).card := by
    simpa using Finset.card_le_card hsub
  have h9dv : 9 ∣ B.card := (show 3 ^ 2 ∣ 3 ^ (levels 3 2 B).card from pow_dvd_pow 3 hcard).trans hdv
  rw [← h.card_eq, hA] at h9dv
  omega

/-- **Class-size bound modulo `80` for `60` onsets on `720` pulses.**
Every class of `A` (and symmetrically `B`) modulo `80` has at most `3` elements. -/
theorem card_class_80_le_three {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (r : ℕ) :
    (A.filter fun a => a.val % 80 = r).card ≤ 3 := by
  set C := A.filter fun a => a.val % 80 = r
  have hnb := not_both_three_nine_720 h hA
  have hmod_iff_dvd : ∀ {m : ℕ}, m ∣ 720 → ∀ (x y : ZMod 720), m ∣ (x - y).val ↔ x.val % m = y.val % m := by
    intro m hm x y
    have hval : (x - y).val = (x.val + (720 - y.val)) % 720 := by
      rw [show x - y = ((x.val + (720 - y.val) : ℕ) : ZMod 720) by
        push_cast; rw [Nat.cast_sub y.val_lt.le, show ((720 : ℕ) : ZMod 720) = 0 from ZMod.natCast_self 720,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring]
      exact ZMod.val_natCast 720 _
    have hcast : ((x.val + (720 - y.val) : ℕ) : ZMod m) = (x.val : ZMod m) - (y.val : ZMod m) := by
      push_cast; rw [Nat.cast_sub y.val_lt.le,
        show ((720 : ℕ) : ZMod m) = 0 from (ZMod.natCast_eq_zero_iff 720 m).2 hm]; ring
    rw [hval, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hm, ← Nat.dvd_iff_mod_eq_zero,
      ← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero]
    exact ZMod.natCast_eq_natCast_iff' x.val y.val m
  have hord : ∀ a₁ ∈ C, ∀ a₂ ∈ C, a₁ ≠ a₂ → diffOrd 720 (a₁ - a₂) = 3 ∨ diffOrd 720 (a₁ - a₂) = 9 := by
    intro a₁ ha₁ a₂ ha₂ hne
    have h80_1 : a₁.val % 80 = r := (Finset.mem_filter.1 ha₁).2
    have h80_2 : a₂.val % 80 = r := (Finset.mem_filter.1 ha₂).2
    have h80_sub : 80 ∣ (a₁ - a₂).val := (hmod_iff_dvd (by norm_num) a₁ a₂).2 (h80_1.trans h80_2.symm)
    have hg_dv : 80 ∣ Nat.gcd (a₁ - a₂).val 720 := Nat.dvd_gcd h80_sub (by norm_num)
    have hne_val : (a₁ - a₂).val ≠ 0 := by
      intro hz; exact hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 hz))
    have hg_lt : Nat.gcd (a₁ - a₂).val 720 < 720 := by
      by_contra hge
      have hge' : 720 ≤ Nat.gcd (a₁ - a₂).val 720 := by omega
      have hle' := Nat.gcd_le_left 720 (Nat.pos_of_ne_zero hne_val)
      have := (a₁ - a₂).val_lt; omega
    have hq_dv : diffOrd 720 (a₁ - a₂) ∣ 9 := by
      obtain ⟨k, hk⟩ := hg_dv
      have hk_dv : k ∣ 9 := by
        have := Nat.gcd_dvd_right (a₁ - a₂).val 720
        rw [hk] at this
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 80) this
      dsimp [diffOrd]; rw [hk, show 720 = 80 * 9 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)]
      exact Nat.div_dvd_of_dvd hk_dv
    have hq_ne1 : diffOrd 720 (a₁ - a₂) ≠ 1 := by
      dsimp [diffOrd]
      have hle := Nat.gcd_dvd_right (a₁ - a₂).val 720
      have hpos := Nat.gcd_pos_of_pos_right (a₁ - a₂).val (by norm_num : 0 < 720)
      intro h1
      have : Nat.gcd (a₁ - a₂).val 720 = 720 := by
        have := Nat.div_mul_cancel hle; rw [h1, one_mul] at this; exact this
      omega
    have := Nat.le_of_dvd (by norm_num) hq_dv
    interval_cases hq : diffOrd 720 (a₁ - a₂) <;> norm_num at hq_dv <;> tauto
  -- Either no `a₁ ≠ a₂` in `C` (card ≤ 1), or all have order 3 (same mod 240, card ≤ 3),
  -- or all have order 9 (distinct mod 3, card ≤ 3).
  by_cases h3 : ∃ a₁ ∈ C, ∃ a₂ ∈ C, a₁ ≠ a₂ ∧ diffOrd 720 (a₁ - a₂) = 3
  · obtain ⟨a₁, ha₁, a₂, ha₂, hne, h3d⟩ := h3
    have hcyc3 : cyclotomic 3 ℤ ∣ setMaskPoly B := by
      rw [← h3d]; exact cyclotomic_diffOrd_dvd_of_isSpectralPair h (Finset.mem_filter.1 ha₁).1 (Finset.mem_filter.1 ha₂).1 hne
    have hno9 : ∀ b₁ ∈ C, ∀ b₂ ∈ C, b₁ ≠ b₂ → diffOrd 720 (b₁ - b₂) = 3 := by
      intro b₁ hb₁ b₂ hb₂ hbne
      rcases hord b₁ hb₁ b₂ hb₂ hbne with h' | h'
      · exact h'
      · exfalso; exact hnb ⟨hcyc3, by
          rw [← h']; exact cyclotomic_diffOrd_dvd_of_isSpectralPair h
            (Finset.mem_filter.1 hb₁).1 (Finset.mem_filter.1 hb₂).1 hbne⟩
    have hinj : Set.InjOn (fun a : ZMod 720 => a.val / 240) C := by
      intro b₁ hb₁ b₂ hb₂ heq
      by_contra hbne
      have h3eq := hno9 b₁ hb₁ b₂ hb₂ hbne
      have h240 : 240 ∣ (b₁ - b₂).val := by
        have hpos := Nat.gcd_pos_of_pos_right (b₁ - b₂).val (by norm_num : 0 < 720)
        have hdv := Nat.gcd_dvd_right (b₁ - b₂).val 720
        have hg : Nat.gcd (b₁ - b₂).val 720 = 240 := by
          dsimp [diffOrd] at h3eq
          have := Nat.div_mul_cancel hdv; rw [h3eq] at this; omega
        rw [← hg]; exact Nat.gcd_dvd_left _ _
      have hmod : b₁.val % 240 = b₂.val % 240 := (hmod_iff_dvd (by norm_num) b₁ b₂).1 h240
      have hdiv : b₁.val / 240 = b₂.val / 240 := heq
      exact hbne (ZMod.val_injective 720 (by
        have h1 := Nat.div_add_mod b₁.val 240
        have h2 := Nat.div_add_mod b₂.val 240
        omega))
    have hsub : C.image (fun a : ZMod 720 => a.val / 240) ⊆ Finset.range 3 := by
      intro k hk; obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (by have := b.val_lt; omega)
    calc C.card = (C.image (fun a : ZMod 720 => a.val / 240)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 3).card := Finset.card_le_card hsub
      _ = 3 := Finset.card_range 3
  · have hinj : Set.InjOn (fun a : ZMod 720 => a.val % 3) C := by
      intro b₁ hb₁ b₂ hb₂ heq
      by_contra hbne
      have h9eq : diffOrd 720 (b₁ - b₂) = 9 := by
        rcases hord b₁ hb₁ b₂ hb₂ hbne with h' | h'
        · exact absurd ⟨b₁, hb₁, b₂, hb₂, hbne, h'⟩ h3
        · exact h'
      have hg : Nat.gcd (b₁ - b₂).val 720 = 80 := by
        dsimp [diffOrd] at h9eq
        have hdv := Nat.gcd_dvd_right (b₁ - b₂).val 720
        have := Nat.div_mul_cancel hdv; rw [h9eq] at this; omega
      have h240 : 240 ∣ (b₁ - b₂).val := by
        have h3dv : 3 ∣ (b₁ - b₂).val := (hmod_iff_dvd (by norm_num) b₁ b₂).2 heq
        have h80dv : 80 ∣ (b₁ - b₂).val := by rw [← hg]; exact Nat.gcd_dvd_left _ _
        exact (show Nat.Coprime 3 80 by norm_num).mul_dvd_of_dvd_of_dvd h3dv h80dv
      have h240g : 240 ∣ Nat.gcd (b₁ - b₂).val 720 := Nat.dvd_gcd h240 (by norm_num)
      rw [hg] at h240g; norm_num at h240g
    have hsub : C.image (fun a : ZMod 720 => a.val % 3) ⊆ Finset.range 3 := by
      intro k hk; obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
    calc C.card = (C.image (fun a : ZMod 720 => a.val % 3)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 3).card := Finset.card_le_card hsub
      _ = 3 := Finset.card_range 3

/-- **If all nonempty classes of `B` mod `80` are NOT full (size `3`), then `A` misses an order
`d > 1` dividing `80` (no difference of order `d`, `3 * d`, or `9 * d`).** -/
theorem exists_missing_order_80_of_not_full {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnotfull : ∃ r : ℕ, (B.filter fun b => b.val % 80 = r % 80).card ≠ 0 ∧
      (B.filter fun b => b.val % 80 = r % 80).card ≠ 3) :
    ∃ d ∈ (80 : ℕ).divisors, 1 < d ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
        diffOrd 720 (a₁ - a₂) ≠ d ∧ diffOrd 720 (a₁ - a₂) ≠ 3 * d ∧ diffOrd 720 (a₁ - a₂) ≠ 9 * d := by
  by_contra hall
  push Not at hall
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcyc : ∀ d ∈ (80 : ℕ).divisors, 1 < d → ∃ k : ℕ, cyclotomic (3 ^ k * d) ℤ ∣ setMaskPoly B := by
    intro d hd hgt
    obtain ⟨a₁, ha₁, a₂, ha₂, hne, hord⟩ := hall d hd hgt
    have hc := cyclotomic_diffOrd_dvd_of_isSpectralPair h ha₁ ha₂ hne
    by_cases h1 : diffOrd 720 (a₁ - a₂) = d
    · exact ⟨0, by simpa [h1] using hc⟩
    · by_cases h2 : diffOrd 720 (a₁ - a₂) = 3 * d
      · exact ⟨1, by simpa [h2] using hc⟩
      · have h3 : diffOrd 720 (a₁ - a₂) = 9 * d := hord h1 h2
        exact ⟨2, by simpa [h3] using hc⟩
  obtain ⟨r, hne0, hne3⟩ := hnotfull
  have h3dvd : 3 ∣ (B.filter fun b => b.val % 80 = r % 80).card :=
    dvd_card_class_of_cyclotomic_dvd (by norm_num) (B := B)
      (by rw [← h.card_eq, hA]; norm_num) hcyc r
  have hle3 : (B.filter fun b => b.val % 80 = r % 80).card ≤ 3 :=
    card_class_80_le_three h.symm (by rw [← h.card_eq, hA]) (r % 80)
  omega

/-- **If all nonempty classes of `B` mod `144` are NOT full (size `5`), then `A` misses an order
`d > 1` dividing `144` (no difference of order `d` or `5 * d`).** -/
theorem exists_missing_order_144_of_not_full {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnotfull : ∃ r : ℕ, (B.filter fun b => b.val % 144 = r % 144).card ≠ 0 ∧
      (B.filter fun b => b.val % 144 = r % 144).card ≠ 5) :
    ∃ d ∈ (144 : ℕ).divisors, 1 < d ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
        diffOrd 720 (a₁ - a₂) ≠ d ∧ diffOrd 720 (a₁ - a₂) ≠ 5 * d := by
  by_contra hall
  push Not at hall
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc : ∀ d ∈ (144 : ℕ).divisors, 1 < d → ∃ k : ℕ, cyclotomic (5 ^ k * d) ℤ ∣ setMaskPoly B := by
    intro d hd hgt
    obtain ⟨a₁, ha₁, a₂, ha₂, hne, hord⟩ := hall d hd hgt
    have hc := cyclotomic_diffOrd_dvd_of_isSpectralPair h ha₁ ha₂ hne
    by_cases h1 : diffOrd 720 (a₁ - a₂) = d
    · exact ⟨0, by simpa [h1] using hc⟩
    · have h2 : diffOrd 720 (a₁ - a₂) = 5 * d := hord h1
      exact ⟨1, by simpa [h2] using hc⟩
  obtain ⟨r, hne0, hne5⟩ := hnotfull
  have h5dvd : 5 ∣ (B.filter fun b => b.val % 144 = r % 144).card :=
    dvd_card_class_of_cyclotomic_dvd (by norm_num) (B := B)
      (by rw [← h.card_eq, hA]; norm_num) hcyc r
  have hle5 : (B.filter fun b => b.val % 144 = r % 144).card ≤ 5 := by
    have hinj : Set.InjOn (fun b : ZMod 720 => b.val / 144) (B.filter fun b => b.val % 144 = r % 144) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_filter.1 hb₁).2
      have h2 := (Finset.mem_filter.1 hb₂).2
      have hdiv : b₁.val / 144 = b₂.val / 144 := heq
      exact ZMod.val_injective 720 (by
        have := Nat.div_add_mod b₁.val 144; have := Nat.div_add_mod b₂.val 144; omega)
    have hsub : (B.filter fun b => b.val % 144 = r % 144).image (fun b : ZMod 720 => b.val / 144) ⊆ Finset.range 5 := by
      intro k hk; obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (by have := b.val_lt; omega)
    calc (B.filter fun b => b.val % 144 = r % 144).card
        = ((B.filter fun b => b.val % 144 = r % 144).image (fun b : ZMod 720 => b.val / 144)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 5).card := Finset.card_le_card hsub
      _ = 5 := Finset.card_range 5
  omega

end TilingCanons
