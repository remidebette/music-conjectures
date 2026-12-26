module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts

/-!
# Additional pair-count bounds for spectral rhythms

General lemmas complementing `SpectralPairCounts.lean`:

* `pairsDvd_le_div`: every class modulo `n / m` has at most `m` elements, so `pairsDvd A (n / m) ≤ m * A.card`.
* `pairsDvd_le_of_standard`: if no difference of `A` has an order occurring in a standard set `S`
  of `ℤ/m`, then translates of `S` inside each class modulo `n / m` are disjoint, so
  `pairsDvd A (n / m) ≤ (m / S.card) * A.card`.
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

private lemma gcd_neg_val (x : ZMod n) : Nat.gcd (-x).val n = Nat.gcd x.val n := by
  rw [ZMod.neg_val]
  split_ifs with h0
  · simp [h0]
  · have hsub : ∀ v w : ℕ, Nat.gcd v (v + w) = Nat.gcd w (v + w) := fun v w => by
      rw [Nat.gcd_add_self_right, add_comm v w, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hv : x.val + (n - x.val) = n := Nat.add_sub_cancel' (ZMod.val_lt x).le
    have h := hsub x.val (n - x.val)
    rw [hv] at h
    exact h.symm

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
        rw [show y - x = -(x - y) by ring, gcd_neg_val, hxym.2]⟩
    exact Finset.one_lt_card.2 ⟨(x, y), hxy, (y, x), hyx, fun he => hxy_ne (congrArg Prod.fst he)⟩

/-- Every residue class modulo `n / m` has at most `m` elements. -/
theorem card_class_le_div {m : ℕ} (hm : m ∣ n) (A : Finset (ZMod n)) (y : ℕ) :
    (A.filter fun a => a.val % (n / m) = y).card ≤ m := by
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos n)
  have hnm : n / m ∣ n := Nat.div_dvd_of_dvd hm
  have hnm0 : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hm) hm0
  calc (A.filter fun a => a.val % (n / m) = y).card
      ≤ (Finset.range m).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val / (n / m)) ?_ ?_
        · intro a _
          refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
          have hlt : a.val < m * (n / m) := by
            rw [Nat.mul_div_cancel' hm]; exact ZMod.val_lt a
          exact Nat.div_lt_of_lt_mul (mul_comm m (n / m) ▸ hlt)
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
          have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
          have hval : a.val = b.val := by
            have h1 := Nat.mod_add_div a.val (n / m)
            have h2 := Nat.mod_add_div b.val (n / m)
            dsimp only at hab
            rw [ha', hab] at h1
            rw [hb'] at h2
            exact h1.symm.trans h2
          exact ZMod.val_injective n hval
    _ = m := Finset.card_range m

/-- `pairsDvd A (n / m) ≤ m * A.card`. -/
theorem pairsDvd_le_div {m : ℕ} (hm : m ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A (n / m) ≤ m * A.card := by
  have hnm : n / m ∣ n := Nat.div_dvd_of_dvd hm
  rw [pairsDvd_eq_sum_sq hnm, card_eq_sum_class_of_dvd hnm A, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sq]
  exact Nat.mul_le_mul_right _ (card_class_le_div hm A y)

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
  have hm0 : 0 < m := NeZero.pos m
  have hnm : n / m ∣ n := Nat.div_dvd_of_dvd hm
  have hnm0 : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hm) hm0
  set C := spectrumStandardSet m S
  have hCcard : C.card = ∏ s ∈ S, s.minFac := card_spectrumStandardSet hS
  have hCpos : 0 < C.card := by
    rw [hCcard]
    refine Finset.prod_pos fun s hs => ?_
    have hsp := (Finset.mem_filter.1 (hS hs)).2
    exact (Nat.minFac_prime hsp.ne_one).pos
  have hcl : ∀ y : ℕ, (A.filter fun a => a.val % (n / m) = y).card * C.card ≤ m := by
    intro y
    set F := A.filter fun a => a.val % (n / m) = y
    set Q : Finset (ZMod m) := F.image fun a => ((a.val / (n / m) : ℕ) : ZMod m)
    have hQcard : Q.card = F.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      have hlt : ∀ z : ZMod n, z.val / (n / m) < m := fun z =>
        Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.mul_div_cancel' hm]; exact ZMod.val_lt z)
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hv
      have hval : a.val = b.val := by
        have h1 := Nat.mod_add_div a.val (n / m)
        have h2 := Nat.mod_add_div b.val (n / m)
        rw [ha', hv] at h1
        rw [hb'] at h2
        exact h1.symm.trans h2
      exact ZMod.val_injective n hval
    have hdisj : (divSet Q ∩ divSet C) ⊆ {m} := by
      intro g hg
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨hgQ, hgC⟩ := Finset.mem_inter.1 hg
      obtain ⟨hgm, hall⟩ := mem_divSet_spectrumStandardSet_iff.1 hgC
      have hg0 : g ≠ 0 := fun h0 => NeZero.ne m (Nat.eq_zero_of_zero_dvd (h0 ▸ hgm))
      have hz := hno g (Finset.mem_erase.2 ⟨hne, Nat.mem_divisors.2 ⟨hgm, NeZero.ne m⟩⟩)
        fun p hp v h1 h2 h3 => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          rw [hpp.pow_dvd_iff_le_factorization hg0] at h1 h2
          rw [hpp.pow_dvd_iff_le_factorization (NeZero.ne m)] at h3
          have h4 : v = g.factorization p := by omega
          rcases hall p hp with h5 | h5
          · omega
          · rwa [h4]
      obtain ⟨q₁, hq₁, q₂, hq₂, hqq⟩ := mem_divSet_iff.1 hgQ
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 hq₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 hq₂
      have ha₁m := (Finset.mem_filter.1 ha₁).2
      have ha₂m := (Finset.mem_filter.1 ha₂).2
      have ha₁A := (Finset.mem_filter.1 ha₁).1
      have ha₂A := (Finset.mem_filter.1 ha₂).1
      have hsub_val : (a₁ - a₂).val = ((((a₁.val / (n / m) : ℕ) : ZMod m) -
          ((a₂.val / (n / m) : ℕ) : ZMod m)).val) * (n / m) := by
        have hlt₁ : a₁.val / (n / m) < m :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.mul_div_cancel' hm]; exact ZMod.val_lt a₁)
        have hlt₂ : a₂.val / (n / m) < m :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.mul_div_cancel' hm]; exact ZMod.val_lt a₂)
        have hmod1 := Nat.mod_add_div a₁.val (n / m)
        have hmod2 := Nat.mod_add_div a₂.val (n / m)
        rw [ha₁m] at hmod1
        rw [ha₂m] at hmod2
        have hcast : a₁ - a₂ = (((((a₁.val / (n / m) : ℕ) : ZMod m) -
            ((a₂.val / (n / m) : ℕ) : ZMod m)).val * (n / m) : ℕ) : ZMod n) := by
          have h1 : (a₁ : ZMod n) = (y : ZMod n) + (((a₁.val / (n / m)) * (n / m) : ℕ) : ZMod n) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val a₁, ← hmod1]
            rw [Nat.cast_add, mul_comm]
          have h2 : (a₂ : ZMod n) = (y : ZMod n) + (((a₂.val / (n / m)) * (n / m) : ℕ) : ZMod n) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val a₂, ← hmod2]
            rw [Nat.cast_add, mul_comm]
          have hsub_eq : a₁ - a₂ =
              (((a₁.val / (n / m)) * (n / m) : ℕ) : ZMod n) -
              (((a₂.val / (n / m)) * (n / m) : ℕ) : ZMod n) := by
            conv_lhs => rw [h1, h2]
            abel
          rw [hsub_eq]
          set k₁ : ℕ := a₁.val / (n / m)
          set k₂ : ℕ := a₂.val / (n / m)
          set z : ZMod m := (k₁ : ZMod m) - (k₂ : ZMod m)
          have hcong : ((z.val : ℤ) - ((k₁ : ℤ) - (k₂ : ℤ))) % (m : ℤ) = 0 := by
            have h0 : (((z.val : ℤ) - ((k₁ : ℤ) - (k₂ : ℤ)) : ℤ) : ZMod m) = 0 := by
              push_cast
              rw [ZMod.natCast_zmod_val]
              simp [z]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0 |> Int.emod_eq_zero_of_dvd
          obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hcong
          have hfin : ((z.val : ℤ) * ((n / m : ℕ) : ℤ) -
              ((k₁ : ℤ) * ((n / m : ℕ) : ℤ) - (k₂ : ℤ) * ((n / m : ℕ) : ℤ))) =
              t * (n : ℤ) := by
            have hmn : (m : ℤ) * ((n / m : ℕ) : ℤ) = (n : ℤ) := by
              exact_mod_cast Nat.mul_div_cancel' hm
            calc _ = ((z.val : ℤ) - ((k₁ : ℤ) - (k₂ : ℤ))) * ((n / m : ℕ) : ℤ) := by ring
              _ = ((m : ℤ) * t) * ((n / m : ℕ) : ℤ) := by rw [ht]
              _ = t * ((m : ℤ) * ((n / m : ℕ) : ℤ)) := by ring
              _ = t * (n : ℤ) := by rw [hmn]
          have hzeq := congrArg (Int.cast (R := ZMod n)) hfin
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
            mul_zero] at hzeq
          have htarget : (((z.val * (n / m) : ℕ) : ZMod n) -
              ((k₁ * (n / m) : ℕ) : ZMod n) +
              ((k₂ * (n / m) : ℕ) : ZMod n)) = 0 := by
            push_cast
            linear_combination hzeq
          linear_combination -htarget
        rw [hcast, ZMod.val_natCast_of_lt]
        have hltz := ZMod.val_lt (((a₁.val / (n / m) : ℕ) : ZMod m) - ((a₂.val / (n / m) : ℕ) : ZMod m))
        calc _ < m * (n / m) := Nat.mul_lt_mul_of_pos_right hltz hnm0
          _ = n := Nat.mul_div_cancel' hm
      have hgcd : Nat.gcd (a₁ - a₂).val n = n / (m / g) := by
        rw [hsub_val]
        conv_lhs => rhs; rw [← Nat.mul_div_cancel' hm]
        rw [Nat.gcd_mul_right, hqq]
        have hg_mul : g * (m / g) = m := Nat.mul_div_cancel' hgm
        have hmg_dvd : m / g ∣ n := (Nat.div_dvd_of_dvd hgm).trans hm
        have hmgt : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm0 hgm) (Nat.pos_of_ne_zero hg0)
        refine Nat.eq_of_mul_eq_mul_right hmgt ?_
        calc g * (n / m) * (m / g) = g * (m / g) * (n / m) := by ring
          _ = m * (n / m) := by rw [hg_mul]
          _ = n := Nat.mul_div_cancel' hm
          _ = n / (m / g) * (m / g) := (Nat.div_mul_cancel hmg_dvd).symm
      rw [pairsGcd, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz (Finset.mk_mem_product ha₁A ha₂A) hgcd
    have hmul : (Q ×ˢ C).card ≤ (Finset.univ : Finset (ZMod m)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2) (fun _ _ => Finset.mem_univ _) ?_
      intro ⟨q₁, c₁⟩ h₁ ⟨q₂, c₂⟩ h₂ heq
      have h1 := Finset.mem_product.1 (Finset.mem_coe.1 h₁)
      have h2 := Finset.mem_product.1 (Finset.mem_coe.1 h₂)
      have hdiff : q₁ - q₂ = c₂ - c₁ := by
        have : q₁ + c₁ = q₂ + c₂ := heq
        linear_combination this
      have hmem : Nat.gcd (q₁ - q₂).val m ∈ divSet Q ∩ divSet C :=
        Finset.mem_inter.2 ⟨mem_divSet_iff.2 ⟨q₁, h1.1, q₂, h2.1, rfl⟩,
          mem_divSet_iff.2 ⟨c₂, h2.2, c₁, h1.2, by rw [← hdiff]⟩⟩
      have hgm := Finset.mem_singleton.1 (hdisj hmem)
      have hqeq : q₁ = q₂ := sub_eq_zero.1 ((ZMod.val_eq_zero _).1
        (Nat.eq_zero_of_dvd_of_lt (hgm.symm.dvd.trans (Nat.gcd_dvd_left _ _)) (ZMod.val_lt _)))
      have hceq : c₁ = c₂ := by rw [hqeq] at heq; exact add_left_cancel heq
      exact Prod.ext hqeq hceq
    rw [Finset.card_product, hQcard, Finset.card_univ, ZMod.card] at hmul
    exact hmul
  rw [pairsDvd_eq_sum_sq hnm, card_eq_sum_class_of_dvd hnm A, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sq]
  have hdiv_le : (A.filter fun a => a.val % (n / m) = y).card ≤ m / C.card :=
    Nat.le_div_iff_mul_le hCpos |>.2 (hcl y)
  rw [← hCcard]
  exact Nat.mul_le_mul_right _ hdiv_le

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
