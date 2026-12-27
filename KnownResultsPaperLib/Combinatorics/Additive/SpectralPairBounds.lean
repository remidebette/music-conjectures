module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts

/-!
# Additional pair-count bounds for spectral rhythms

General lemmas complementing `SpectralPairCounts.lean`:

* `pairsDvd_le_of_standard`: if no difference of `A` has an order occurring in a standard set `S`
  of `ℤ/m`, then translates of `S` inside each class modulo `n / m` are disjoint, so
  `pairsDvd A (n / m) ≤ (m / S.card) * A.card`; the empty `S` gives `m * A.card`.
* `le_pairsDvd_even`: by convexity of `u ↦ u²`, `b (a + 1)² + (s - b) a² ≤ pairsDvd A s` where
  `a = A.card / s` and `b = A.card % s`.
* `pairsGcd_eq_zero_or_two_le`: for `d ∣ n`, `d ≠ 1`, ordered pairs come in opposite pairs
  `(x, y)` and `(y, x)`, so `pairsGcd A (n / d)` is either `0` or at least `2`.
-/

@[expose] public section

namespace TilingCanons

open ZMod

section Bounds

variable {n : ℕ} [NeZero n]

/-- For any divisor `d ≠ 1` of `n`, `pairsGcd A (n / d)` is either `0` or at least `2`. -/
theorem pairsGcd_eq_zero_or_two_le (A : Finset (ZMod n)) {d : ℕ} (hd : d ∣ n) (hd1 : d ≠ 1) :
    pairsGcd A (n / d) = 0 ∨ 2 ≤ pairsGcd A (n / d) := by
  classical
  have hne_g : n / d ≠ n := by
    intro heq
    have hdiv : n / (n / d) = d := Nat.div_div_self hd (NeZero.ne n)
    rw [heq, Nat.div_self (NeZero.pos n)] at hdiv
    exact hd1 hdiv.symm
  unfold pairsGcd
  set S := (A ×ˢ A).filter fun p => Nat.gcd (p.1 - p.2).val n = n / d
  by_cases hS : S.card = 0
  · exact Or.inl hS
  · right
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hS)
    have hxym := Finset.mem_filter.1 hxy
    have hxy_ne : x ≠ y := by
      intro heq; subst heq
      have h1 := hxym.2
      simp only [sub_self, ZMod.val_zero, Nat.gcd_zero_left] at h1
      exact hne_g h1.symm
    have hyx : (y, x) ∈ S := Finset.mem_filter.2
      ⟨Finset.mk_mem_product (Finset.mem_product.1 hxym.1).2 (Finset.mem_product.1 hxym.1).1, by
        rw [ZMod.gcd_val_sub_comm dvd_rfl, hxym.2]⟩
    exact Finset.one_lt_card.2 ⟨(x, y), hxy, (y, x), hyx, fun he => hxy_ne (congrArg Prod.fst he)⟩

/-- The greatest common divisor of an integer and `n`, through its residue. -/
theorem gcd_val_intCast (z : ℤ) : Nat.gcd (z : ZMod n).val n = Int.gcd z n := by
  rw [← Int.gcd_natCast_natCast, ZMod.val_intCast, Int.gcd_emod]

/-- **Standard-set class bound.** Let `m ∣ n` and let `S : Finset ℕ` define a standard set in
`ℤ/m`. If no difference of `A` has an order of a nonzero difference of that standard set, then
every class modulo `n / m` contains at most `m / ∏ s ∈ S, s.minFac` points of `A`, so
`pairsDvd A (n / m) ≤ (m / ∏ s ∈ S, s.minFac) * A.card`. -/
theorem pairsDvd_le_of_standard {m : ℕ} (hm : m ∣ n) [NeZero m] {S : Finset ℕ}
    (hS : S ⊆ m.divisors.filter IsPrimePow) (A : Finset (ZMod n))
    (hno : ∀ g ∈ m.divisors.erase m, (∀ p ∈ m.primeFactors, ∀ v, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g →
      p ^ (v + 1) ∣ m → p ^ (v + 1) ∈ S) → pairsGcd A (n / (m / g)) = 0) :
    pairsDvd A (n / m) ≤ (m / ∏ s ∈ S, s.minFac) * A.card := by
  classical
  obtain ⟨k, rfl⟩ := hm
  have hm0 : 0 < m := NeZero.pos m
  have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (m * k)))
  rw [Nat.mul_div_cancel_left _ hm0, ← card_spectrumStandardSet hS,
    pairsDvd_eq_sum_sq (dvd_mul_left k m), card_eq_sum_class_of_dvd (dvd_mul_left k m) A,
    Finset.mul_sum]
  set C := spectrumStandardSet m S
  have hC : 0 < C.card := by
    rw [card_spectrumStandardSet hS]
    exact Finset.prod_pos fun s _ => s.minFac_pos
  refine Finset.sum_le_sum fun y _ => sq (Finset.card _) ▸ Nat.mul_le_mul_right _
    ((Nat.le_div_iff_mul_le hC).2 ?_)
  -- the translates `a + k C`, for `a` in one class modulo `k`, are disjoint in that class
  rw [← Finset.card_product]
  have h1 := Finset.card_le_card_of_injOn
    (s := (A.filter fun a => a.val % k = y) ×ˢ C) (t := Finset.range m)
    (fun x => (x.1 + ((k * x.2.val : ℕ) : ZMod (m * k))).val / k)
    (fun x _ => by simpa using Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq (mul_comm m k))) ?_
  · simpa using h1
  have hk (a : ZMod (m * k)) (c : ZMod m) :
      (a + ((k * c.val : ℕ) : ZMod (m * k))).val % k = a.val % k := by
    rw [← dvd_val_sub_iff (dvd_mul_left k m), add_sub_cancel_left, ZMod.val_natCast,
      Nat.dvd_mod_iff (dvd_mul_left k m)]
    exact dvd_mul_right _ _
  rintro ⟨a, c⟩ hx ⟨a', c'⟩ hx' hxx
  obtain ⟨ha, hc⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
  obtain ⟨ha', hc'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx')
  obtain ⟨ha, hay⟩ := Finset.mem_filter.1 ha
  obtain ⟨ha', hay'⟩ := Finset.mem_filter.1 ha'
  dsimp only at *
  have h2 : a + ((k * c.val : ℕ) : ZMod (m * k)) = a' + ((k * c'.val : ℕ) : ZMod (m * k)) :=
    ZMod.val_injective _ (by
      rw [← Nat.div_add_mod (ZMod.val (a + _)) k, hxx, hk, hay, ← hay', ← hk a' c',
        Nat.div_add_mod])
  have h3 : Nat.gcd (a - a').val (m * k) = Nat.gcd (c' - c).val m * k := by
    have e1 : a - a' = (((c'.val - c.val : ℤ) * k : ℤ) : ZMod (m * k)) := by
      push_cast at h2 ⊢
      linear_combination h2
    have e2 : c' - c = ((c'.val - c.val : ℤ) : ZMod m) := by simp
    rw [e1, gcd_val_intCast, e2, gcd_val_intCast, Nat.cast_mul, Int.gcd_mul_right, Int.natAbs_natCast]
  obtain ⟨hgm, hall⟩ := mem_of_mem_divSet_standard (mem_divSet_iff.2 ⟨c', hc', c, hc, rfl⟩)
  by_cases hg : Nat.gcd (c' - c).val m = m
  · obtain rfl : c' = c := sub_eq_zero.1 ((ZMod.val_eq_zero _).1
      (Nat.eq_zero_of_dvd_of_lt (Nat.gcd_eq_right_iff_dvd.1 hg) (ZMod.val_lt _)))
    rw [add_left_injective _ h2]
  · have h4 := hno _ (Finset.mem_erase.2 ⟨hg, Nat.mem_divisors.2 ⟨hgm, hm0.ne'⟩⟩) hall
    rw [pairsGcd, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h4
    refine absurd ?_ (h4 (Finset.mk_mem_product ha ha'))
    obtain ⟨u, hu⟩ := hgm
    have hg0 : 0 < Nat.gcd (c' - c).val m := Nat.gcd_pos_of_pos_right _ hm0
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hm0)
    rw [h3, Nat.div_eq_of_eq_mul_right hg0 hu, Nat.div_eq_of_eq_mul_left hu0]
    nth_rw 1 [hu]
    ring

/-- **Evenness lower bound.** For any `s ∣ n`, `pairsDvd A s` is minimized when the `A.card` points
are spread as evenly as possible over the `s` residue classes modulo `s`. -/
theorem le_pairsDvd_even {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    let a := A.card / s
    let b := A.card % s
    b * (a + 1) ^ 2 + (s - b) * a ^ 2 ≤ pairsDvd A s := by
  classical
  dsimp only
  set a := A.card / s
  set b := A.card % s
  set f : ℕ → ℕ := fun y => (A.filter fun x => x.val % s = y).card
  have hsum : ∑ y ∈ Finset.range s, f y = A.card := (card_eq_sum_class_of_dvd hs A).symm
  have hsq : ∑ y ∈ Finset.range s, f y ^ 2 = pairsDvd A s := (pairsDvd_eq_sum_sq hs A).symm
  have hsum_ineq : ∀ y ∈ Finset.range s,
      (2 * a + 1 : ℤ) * f y - a * (a + 1) ≤ (f y : ℤ) ^ 2 := by
    intro y _
    have : ((f y : ℤ) - a) * ((f y : ℤ) - (a + 1)) ≥ 0 := by
      by_cases h1 : (f y : ℤ) ≤ a
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  have htot : ∑ y ∈ Finset.range s, ((2 * a + 1 : ℤ) * f y - a * (a + 1)) ≤
      ∑ y ∈ Finset.range s, (f y : ℤ) ^ 2 := Finset.sum_le_sum hsum_ineq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  have hsumZ : (∑ y ∈ Finset.range s, (f y : ℤ)) = (A.card : ℤ) := by exact_mod_cast hsum
  have hsqZ : (∑ y ∈ Finset.range s, (f y : ℤ) ^ 2) = (pairsDvd A s : ℤ) := by exact_mod_cast hsq
  rw [hsumZ, hsqZ] at htot
  have hcard : (A.card : ℤ) = (s : ℤ) * a + b := by
    have := Nat.div_add_mod A.card s
    have : s * a + b = A.card := by simpa [a, b] using this
    exact_mod_cast this.symm
  have hb_le : b ≤ s := (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hs (NeZero.pos n))).le
  have hlhs : ((b * (a + 1) ^ 2 + (s - b) * a ^ 2 : ℕ) : ℤ) =
      (2 * a + 1 : ℤ) * A.card - (s : ℤ) * (a * (a + 1)) := by
    rw [hcard]
    zify [hb_le]
    ring
  zify
  push_cast at hlhs
  linarith

end Bounds

end TilingCanons
