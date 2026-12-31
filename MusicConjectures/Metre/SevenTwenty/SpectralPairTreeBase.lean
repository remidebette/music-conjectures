module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction

/-!
# Pair-count identities and bounds for `SpectralPairTree`

This file supplements `SpectralPairCounts.lean` with the additional definitions and lemmas
(`pairsDvd`, `power`, `sum_power`, `pairsDvd_eq_sum_sq`, `card_class_modEq_of_mul`,
`le_pairsDvd_add`, `pairsDvd_le`) used by `SpectralPairBounds.lean` and `SpectralPairTree.lean`.
They are extracted from commit `90a07029` so `SpectralPairCounts.lean` remains untouched.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Counts

variable {n : ℕ} [NeZero n]

/-- The number of ordered pairs of `A` that agree modulo `e`. -/
def pairsDvd (A : Finset (ZMod n)) (e : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x => e ∣ (x.1 - x.2).val).card

/-- The sum of `|A(ζ)|²` over the roots of unity `ζ` of order `d`. -/
noncomputable def power (A : Finset (ZMod n)) (d : ℕ) : ℝ :=
  ∑ ξ : ZMod n with n / Nat.gcd ξ.val n = d, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ)))

theorem power_nonneg (A : Finset (ZMod n)) (d : ℕ) : 0 ≤ power A d :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem power_eq_zero {A : Finset (ZMod n)} {d : ℕ} (h : cyclotomic d ℤ ∣ setMaskPoly A) :
    power A d = 0 :=
  Finset.sum_eq_zero fun ξ hξ => by
    rw [Complex.normSq_eq_zero, sum_stdAddChar_neg_eq_zero_iff, (Finset.mem_filter.1 hξ).2]
    exact h

theorem pairsDvd_eq_sum {e : ℕ} (he : e ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A e = ∑ g ∈ n.divisors with e ∣ g, pairsGcd A g := by
  classical
  unfold pairsDvd pairsGcd
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Nat.gcd (x.1 - x.2).val n)
    (t := n.divisors.filter (e ∣ ·))]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact ((Finset.mem_filter.1 hg).2.trans h.symm.dvd).trans (Nat.gcd_dvd_left _ _)
  · intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨Nat.gcd_dvd_right _ _, NeZero.ne n⟩, Nat.dvd_gcd hx' he⟩)

theorem pairsGcd_self (A : Finset (ZMod n)) : pairsGcd A n = A.card := by
  classical
  unfold pairsGcd
  rw [← Finset.card_image_of_injective A (f := fun a => (a, a)) fun a b h => congrArg Prod.fst h]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩
    have h1 : n ∣ (a - b).val := h.symm.dvd.trans (Nat.gcd_dvd_left _ _)
    have h2 := (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _))
    exact ⟨a, ha, rfl, sub_eq_zero.1 h2⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨⟨hc, hc⟩, by simp⟩

omit [NeZero n] in
theorem pairsDvd_one (A : Finset (ZMod n)) : pairsDvd A 1 = A.card ^ 2 := by
  simp [pairsDvd, sq]

/-- **Parseval on a subgroup.** -/
theorem sum_power {e : ℕ} (he : e ∣ n) (A : Finset (ZMod n)) :
    ∑ d ∈ e.divisors, power A d = e * pairsDvd A e := by
  classical
  obtain ⟨l, hl⟩ := he
  have hn := NeZero.pos n
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hl; lia
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hl; lia
  have : NeZero e := ⟨he0.ne'⟩
  have hen : e ∣ n := ⟨l, hl⟩
  have hnl : n = l * e := hl.trans (mul_comm _ _)
  have hmem : ∀ ξ : ZMod n, n / Nat.gcd ξ.val n ∈ e.divisors ↔ l ∣ ξ.val := by
    intro ξ
    have hg0 : 0 < Nat.gcd ξ.val n := Nat.gcd_pos_of_pos_right _ hn
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right ξ.val n
    have hq : n / Nat.gcd ξ.val n = c := Nat.div_eq_of_eq_mul_right hg0 hc
    rw [hq, Nat.mem_divisors, and_iff_left he0.ne']
    constructor
    · rintro ⟨k, rfl⟩
      refine Dvd.dvd.trans ⟨k, ?_⟩ (Nat.gcd_dvd_left ξ.val n)
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at he0
      refine Nat.eq_of_mul_eq_mul_right hc0 ?_
      rw [← hc, hnl]; ring
    · intro h
      obtain ⟨k, hk⟩ := Nat.dvd_gcd h (Dvd.intro_left e hl.symm)
      refine ⟨k, Nat.eq_of_mul_eq_mul_left hl0 ?_⟩
      rw [← hnl, hc, hk]; ring
  have h1 : ∑ d ∈ e.divisors, power A d =
      ∑ ξ : ZMod n with l ∣ ξ.val, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) := by
    unfold power
    rw [Finset.sum_fiberwise_eq_sum_filter]
    exact Finset.sum_congr (Finset.filter_congr fun ξ _ => hmem ξ) fun _ _ => rfl
  have h2 : ∀ x : ZMod n, ∑ ξ : ZMod n with l ∣ ξ.val, (stdAddChar (x * ξ) : ℂ) =
      if e ∣ x.val then (e : ℂ) else 0 := by
    intro x
    have h3 : ∑ ξ : ZMod n with l ∣ ξ.val, (stdAddChar (x * ξ) : ℂ) =
        ∑ t : ZMod e, stdAddChar (t * ZMod.castHom hen (ZMod e) x) := by
      refine Finset.sum_bij' (fun ξ _ => ((ξ.val / l : ℕ) : ZMod e))
        (fun t _ => ((l * t.val : ℕ) : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro t _
        have h4 : l * t.val < n := by
          rw [hnl]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hl0
        rw [Finset.mem_filter, ZMod.val_natCast_of_lt h4]
        exact ⟨Finset.mem_univ _, dvd_mul_right _ _⟩
      · intro ξ hξ
        have h5 := (Finset.mem_filter.1 hξ).2
        have h6 : ξ.val / l < e := Nat.div_lt_of_lt_mul (hnl ▸ ξ.val_lt)
        rw [ZMod.val_natCast_of_lt h6, Nat.mul_div_cancel' h5, ZMod.natCast_zmod_val]
      · intro t _
        have h4 : l * t.val < n := by
          rw [hnl]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hl0
        rw [ZMod.val_natCast_of_lt h4, Nat.mul_div_cancel_left _ hl0, ZMod.natCast_zmod_val]
      · intro ξ hξ
        have h5 := (Finset.mem_filter.1 hξ).2
        conv_lhs => rw [eq_intCast_mul_of_dvd h5]
        rw [stdAddChar_mul_mul hnl hen, mul_comm]
        norm_cast
    rw [h3, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar e), ZMod.card]
    have h7 : ZMod.castHom hen (ZMod e) x = 0 ↔ e ∣ x.val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    simp only [h7]
    push_cast
    rfl
  rw [h1, ← Complex.ofReal_inj, Complex.ofReal_sum]
  have h8 : ∀ ξ : ZMod n, ((Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) : ℝ) : ℂ) =
      ∑ x ∈ A ×ˢ A, stdAddChar ((x.1 - x.2) * ξ) := by
    intro ξ
    rw [← Complex.mul_conj, map_sum, mul_comm, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h8]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pairsDvd]
  push_cast
  ring

/-- A pair of a spectrum gives a divisor of the mask. -/
theorem pairsGcd_eq_zero {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) {g : ℕ}
    (hg : g ≠ n) (hd : ¬ cyclotomic (n / g) ℤ ∣ setMaskPoly A) : pairsGcd B g = 0 := by
  unfold pairsGcd
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx h1
  obtain ⟨hb, hb'⟩ := Finset.mem_product.1 hx
  refine hd (h1 ▸ cyclotomic_dvd_of_isSpectralPair h hb hb' fun h2 => hg ?_)
  rw [← h1, h2, sub_self, ZMod.val_zero, Nat.gcd_zero_left]

end Counts

section Classes

variable {n : ℕ} [NeZero n]

/-- The pairs that agree modulo `s` are counted by the classes modulo `s`. -/
theorem pairsDvd_eq_sum_sq {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A s = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card ^ 2 := by
  classical
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs (NeZero.pos n)
  unfold pairsDvd
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x.1.val % s) (t := Finset.range s)
    fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hs0))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, dvd_val_sub_iff hs]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩
    exact ⟨⟨ha, h2⟩, hb, h1 ▸ h2⟩
  · rintro ⟨⟨ha, h1⟩, hb, h2⟩
    exact ⟨⟨⟨ha, hb⟩, h1.trans h2.symm⟩, h1⟩

theorem card_eq_sum_class_of_dvd {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    A.card = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_range.2
    (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hs (NeZero.pos n))))

/-- The common residue is the one that the size gives. -/
theorem card_class_modEq_of_mul {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)}
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) {α : ℕ}
    (hα : s * α ≡ A.card [MOD p]) {y : ℕ} (hy : y < s) :
    (A.filter fun a => a.val % s = y).card ≡ α [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  have h1 := congrArg (Nat.cast (R := ZMod p)) (card_eq_sum_class_of_dvd hs A)
  rw [Nat.cast_sum, Finset.sum_congr rfl fun y hy => hc y (Finset.mem_range.1 hy),
    ← (ZMod.natCast_eq_natCast_iff _ _ _).2 hα, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_mul] at h1
  have hs0 : (s : ZMod p) ≠ 0 := fun h2 => hps ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  rw [← ZMod.natCast_eq_natCast_iff, hc y hy, mul_left_cancel₀ hs0 h1]

/-- So many pairs agree modulo `s`. The bound is sharp when the classes have `α` or `α + p`
points. -/
theorem le_pairsDvd_add {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)}
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) {α : ℕ}
    (hα : s * α ≡ A.card [MOD p]) :
    (2 * α + p) * A.card ≤ pairsDvd A s + s * (α * (α + p)) := by
  have h3 : s * (α * (α + p)) = ∑ _y ∈ Finset.range s, α * (α + p) := by simp
  rw [pairsDvd_eq_sum_sq hs, h3, ← Finset.sum_add_distrib, card_eq_sum_class_of_dvd hs A,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.1
    (card_class_modEq_of_mul hp hps hs h hα (Finset.mem_range.1 hy)).symm)
  generalize (A.filter fun a => a.val % s = y).card = u at ht
  have h4 : (u : ℤ) = α + p * t := by linarith
  have h5 : 0 ≤ t * (t - 1) := by
    rcases le_or_gt t 0 with h6 | h6
    · exact mul_nonneg_of_nonpos_of_nonpos h6 (by lia)
    · exact mul_nonneg h6.le (by lia)
  zify
  rw [h4]
  nlinarith [mul_nonneg (sq_nonneg (p : ℤ)) h5]

/-- The classes modulo the cofactor of a prime are small. -/
theorem pairsDvd_le {p k r : ℕ} [NeZero (p ^ k * r)] (hp : p.Prime) (hr : 0 < r)
    (hpr : p.Coprime r) {A B : Finset (ZMod (p ^ k * r))} (h : ZMod.IsSpectralPair A B) {v : ℕ}
    (hv : ¬ p ^ (v + 1) ∣ A.card) : pairsDvd B r ≤ p ^ v * A.card := by
  rw [pairsDvd_eq_sum_sq (dvd_mul_left r _), h.card_eq,
    card_eq_sum_class_of_dvd (dvd_mul_left r (p ^ k)) B, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sq]
  refine Nat.mul_le_mul_right _ ((card_class_le hp hr hpr h y).trans
    (Nat.pow_le_pow_right hp.pos ?_))
  by_contra h1
  exact hv ((pow_dvd_pow p (by lia)).trans (pow_card_levels_dvd hp (dvd_mul_right _ r) A))

end Classes

end TilingCanons
