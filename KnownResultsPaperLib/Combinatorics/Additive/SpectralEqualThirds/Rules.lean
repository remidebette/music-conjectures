module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralClassMissing
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralBinaryPlace
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTiling
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralEqualThirds.Sides

/-!
# The facts that the case trees of `EqualThirds720` use

Let `(A, B)` be a spectral pair of 60 onsets on 720 pulses, `B` with 20 onsets in each class modulo `3` and
`A` not, that do not both tile.

* `TilingCanons.ClassPairs.EqualThirds.occurs_nine`: `B` has a difference of order `9`; `A` has none, and `B` has
  none of order `3`.
* `TilingCanons.ClassPairs.EqualThirds.card_nine_eq`: each class of `A` modulo `3` is cut in three equal parts by the
  classes modulo `9`.
* `TilingCanons.ClassPairs.EqualThirds.rules_spec`: the rules of the case trees.
* `TilingCanons.ClassPairs.EqualThirds.false_of_steps`: so steps that check are a contradiction.
-/

@[expose] public section

namespace TilingCanons.ClassPairs

open ZMod

/-- What is supposed of the pair. -/
structure EqualThirds (A B : Finset (ZMod 720)) : Prop where
  pair : ZMod.IsSpectralPair A B
  card_left : A.card = 60
  right : pairsDvd B 3 = 1200
  left : pairsDvd A 3 ≠ 1200
  not_tile : ¬ ((∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C)

/-! ### Orders and power sums -/

/-- An order that occurs in `B` makes a power sum of `A` zero. -/
theorem power_zero {A B : Finset (ZMod 720)} (h : ZMod.IsSpectralPair A B) {e : ℕ} (he : e ∣ 720)
    (he1 : e ≠ 1) (h0 : pairsGcd B (720 / e) ≠ 0) : power A e = 0 := by
  refine power_eq_zero (by_contra fun h12 => h0 (pairsGcd_eq_zero h (fun h13 => he1 ?_) ?_))
  · have h14 := Nat.div_mul_cancel he
    rw [h13] at h14
    lia
  · rwa [Nat.div_div_self he (by norm_num)]

theorem cyclotomic_of_occurs {A B : Finset (ZMod 720)} (h : ZMod.IsSpectralPair A B) {e : ℕ} (he : e ∣ 720)
    (he1 : e ≠ 1) (h0 : pairsGcd B (720 / e) ≠ 0) : Polynomial.cyclotomic e ℤ ∣ setMaskPoly A := by
  refine by_contra fun h12 => h0 (pairsGcd_eq_zero h (fun h13 => he1 ?_) ?_)
  · have h14 := Nat.div_mul_cancel he
    rw [h13] at h14
    lia
  · rwa [Nat.div_div_self he (by norm_num)]

/-- A difference of order `e` occurs. -/
theorem pairsGcd_ne_zero {A : Finset (ZMod 720)} {a a' : ZMod 720} (ha : a ∈ A) (ha' : a' ∈ A) {e : ℕ}
    (h : 720 / Nat.gcd (a - a').val 720 = e) : pairsGcd A (720 / e) ≠ 0 := by
  classical
  rw [pairsGcd, Finset.card_ne_zero]
  exact ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mk_mem_product ha ha', by
    rw [← h, Nat.div_div_self (Nat.gcd_dvd_right _ _) (by norm_num)]⟩⟩

theorem pairsGcd_eq_zero_of_forall {A : Finset (ZMod 720)} {e : ℕ} (he : e ∣ 720) (he1 : e ≠ 1)
    (h : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → diffOrd 720 (a - a') ≠ e) : pairsGcd A (720 / e) = 0 := by
  classical
  rw [pairsGcd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, a'⟩ hx h1
  obtain ⟨ha, ha'⟩ := Finset.mem_product.1 hx
  dsimp only at h1
  have h2 : 720 / Nat.gcd (a - a').val 720 = e := by rw [h1, Nat.div_div_self he (by norm_num)]
  refine h a ha a' ha' (fun h3 => he1 ?_) h2
  rw [← h2, h3, sub_self, ZMod.val_zero, Nat.gcd_zero_left]

/-! ### Classes modulo 3 and 9 -/

theorem sum_card_three {A : Finset (ZMod 720)} (hA : A.card = 60) :
    (A.filter fun a => a.val % 3 = 0).card + (A.filter fun a => a.val % 3 = 1).card +
      (A.filter fun a => a.val % 3 = 2).card = 60 := by
  have h := card_eq_sum_class_of_dvd (s := 3) (by norm_num) A
  rw [hA] at h
  simpa [Finset.sum_range_succ] using h.symm

theorem pairsDvd_three (A : Finset (ZMod 720)) : pairsDvd A 3 =
    (A.filter fun a => a.val % 3 = 0).card ^ 2 + (A.filter fun a => a.val % 3 = 1).card ^ 2 +
      (A.filter fun a => a.val % 3 = 2).card ^ 2 := by
  rw [pairsDvd_eq_sum_sq (by norm_num)]
  simp [Finset.sum_range_succ]

/-- `1200 = 3 · 20²` means equal classes. -/
theorem card_three_eq {A : Finset (ZMod 720)} (hA : A.card = 60) :
    pairsDvd A 3 = 1200 ↔ ∀ t < 3, (A.filter fun a => a.val % 3 = t).card = 20 := by
  have h1 := sum_card_three hA
  rw [pairsDvd_three]
  generalize h2 : (A.filter fun a => a.val % 3 = 0).card = x at *
  generalize h3 : (A.filter fun a => a.val % 3 = 1).card = y at *
  generalize h4 : (A.filter fun a => a.val % 3 = 2).card = z at *
  constructor
  · intro h
    have h5 : ((x : ℤ) - 20) ^ 2 + ((y : ℤ) - 20) ^ 2 + ((z : ℤ) - 20) ^ 2 = 0 := by
      have h6 : (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 = 1200 := by exact_mod_cast h
      have h7 : (x : ℤ) + y + z = 60 := by exact_mod_cast h1
      linear_combination h6 - 40 * h7
    have hx : (x : ℤ) - 20 = 0 := by nlinarith [sq_nonneg ((x : ℤ) - 20), sq_nonneg ((y : ℤ) - 20), sq_nonneg ((z : ℤ) - 20)]
    have hy : (y : ℤ) - 20 = 0 := by nlinarith [sq_nonneg ((x : ℤ) - 20), sq_nonneg ((y : ℤ) - 20), sq_nonneg ((z : ℤ) - 20)]
    have hz : (z : ℤ) - 20 = 0 := by nlinarith [sq_nonneg ((x : ℤ) - 20), sq_nonneg ((y : ℤ) - 20), sq_nonneg ((z : ℤ) - 20)]
    intro t ht
    interval_cases t <;> lia
  · intro h
    have hx := h 0 (by norm_num)
    have hy := h 1 (by norm_num)
    have hz := h 2 (by norm_num)
    rw [← h2, ← h3, ← h4, hx, hy, hz]
    norm_num

theorem sum_third (A : Finset (ZMod 720)) (t : Fin 3) :
    ∑ a ∈ A, third t (label 1 a) = (A.filter fun a => a.val % 3 = t.val).card := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (label 1 a).val / 3 = a.val % 3 := by simp [label]; lia
  simp only [third, h]
  split_ifs <;> simp

/-- The power sum of order `3` through the classes. -/
theorem power_three_eq_zero (A : Finset (ZMod 720)) (hA : A.card = 60) :
    power A 3 = 0 ↔ ∀ t < 3, (A.filter fun a => a.val % 3 = t).card = 20 := by
  have h := power_eq 1 A (k := 1) (q := 1) (by norm_num) (by decide)
  have h1 := sum_card_three hA
  have hs := fun t : Fin 3 => sum_third A t
  rw [show 3 ^ 1 * 1 = 3 from rfl] at h
  rw [h]
  simp only [squares, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, classForm_ord_one, Pi.sub_apply,
    Finset.sum_sub_distrib, hs]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, one_mul, Int.cast_eq_zero]
  generalize h2 : (A.filter fun a => a.val % 3 = 0).card = x at *
  generalize h3 : (A.filter fun a => a.val % 3 = 1).card = y at *
  generalize h4 : (A.filter fun a => a.val % 3 = 2).card = z at *
  constructor
  · intro h
    have h5 : ((x : ℤ) - y) * (x - y) + ((x - z) * (x - z) + (y - z) * (y - z)) = 0 := by
      have h6 : ((x : ℝ) - y) * (x - y) + ((x - z) * (x - z) + (y - z) * (y - z)) = 0 := by simpa using h
      exact_mod_cast h6
    have hx : (x : ℤ) - y = 0 := by nlinarith [mul_self_nonneg ((x : ℤ) - y), mul_self_nonneg ((x : ℤ) - z), mul_self_nonneg ((y : ℤ) - z)]
    have hy : (x : ℤ) - z = 0 := by nlinarith [mul_self_nonneg ((x : ℤ) - y), mul_self_nonneg ((x : ℤ) - z), mul_self_nonneg ((y : ℤ) - z)]
    intro t ht
    interval_cases t <;> lia
  · intro h
    have hx := h 0 (by norm_num)
    have hy := h 1 (by norm_num)
    have hz := h 2 (by norm_num)
    rw [h2] at hx; rw [h3] at hy; rw [h4] at hz
    subst hx hy hz
    norm_num

/-- If the power sum of order `9` is zero, the three parts of a class modulo `3` are equal. -/
theorem card_part_eq {A : Finset (ZMod 720)} (h : power A 9 = 0) {i j : ℕ} (hi : i < 9) (hj : j < 9)
    (hij : i % 3 = j % 3) : (A.filter fun a => a.val % 9 = i).card = (A.filter fun a => a.val % 9 = j).card := by
  have h1 := part_nine_eq (A := A) (q := 1) (by decide) h (ξ := 0) (by simp [freq]) hi hj hij
  simpa [part] using h1

/-- A class modulo `3` through its parts. -/
theorem card_three_eq_sum (A : Finset (ZMod 720)) (s : Fin 3) :
    (A.filter fun a => a.val % 3 = s.val).card = (A.filter fun a => a.val % 9 = s.val).card +
      (A.filter fun a => a.val % 9 = s.val + 3).card + (A.filter fun a => a.val % 9 = s.val + 6).card := by
  classical
  have := s.isLt
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h, h1⟩; simp only [h, true_and]; lia
    · rintro ((⟨h, h1⟩ | ⟨h, h1⟩) | ⟨h, h1⟩) <;> exact ⟨h, by lia⟩
  · rw [Finset.disjoint_left]; intro a; simp only [Finset.mem_union, Finset.mem_filter]; lia
  · rw [Finset.disjoint_left]; intro a; simp only [Finset.mem_filter]; lia

namespace EqualThirds

variable {A B : Finset (ZMod 720)}

theorem card_right (h : EqualThirds A B) : B.card = 60 := h.pair.card_eq.symm.trans h.card_left

theorem card_third (h : EqualThirds A B) : ∀ t < 3, (B.filter fun b => b.val % 3 = t).card = 20 :=
  (card_three_eq h.card_right).1 h.right

theorem power_three (h : EqualThirds A B) : power B 3 = 0 := (power_three_eq_zero B h.card_right).2 h.card_third

theorem not_three (h : EqualThirds A B) : pairsGcd B (720 / 3) = 0 := by
  by_contra h1
  exact h.left ((card_three_eq h.card_left).2 ((power_three_eq_zero A h.card_left).1
    (power_zero h.pair (by norm_num) (by norm_num) h1)))

theorem not_nine (h : EqualThirds A B) : pairsGcd A (720 / 9) = 0 := by
  by_contra h1
  have h2 := power_zero h.pair.symm (by norm_num) (by norm_num) h1
  have h3 := card_three_eq_sum B 0
  have h4 := h.card_third 0 (by norm_num)
  have h5 := card_part_eq h2 (i := 0) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have h6 := card_part_eq h2 (i := 0) (j := 6) (by norm_num) (by norm_num) (by norm_num)
  simp only [Fin.val_zero, zero_add] at h3
  lia

/-- Neither side has full classes modulo `80`. -/
theorem missing_80 (h : EqualThirds A B) (s : Bool) : ∃ d ∈ (80 : ℕ).divisors, 1 < d ∧
    ∀ a ∈ (bif s then A else B), ∀ a' ∈ (bif s then A else B), a ≠ a' →
      diffOrd 720 (a - a') ≠ d ∧ diffOrd 720 (a - a') ≠ 3 * d ∧ diffOrd 720 (a - a') ≠ 9 * d := by
  have key : ∀ S : Finset (ZMod 720), (S = A ∨ S = B) → ∃ r : ℕ, (S.filter fun b => b.val % 80 = r % 80).card ≠ 0 ∧
      (S.filter fun b => b.val % 80 = r % 80).card ≠ 3 := fun S hS => by
    by_contra! hn
    have h1 : ∀ r : ℕ, (S.filter fun b => b.val % 80 = r % 80).card = 0 ∨
      (S.filter fun b => b.val % 80 = r % 80).card = 3 := fun r => or_iff_not_imp_left.2 (hn r)
    refine h.not_tile ?_
    rcases hS with rfl | rfl
    · exact ⟨isTiling_of_full_80_720 h.pair h.card_left (Or.inr h1),
        isTiling_of_full_80_720 h.pair.symm h.card_right (Or.inl h1)⟩
    · exact ⟨isTiling_of_full_80_720 h.pair h.card_left (Or.inl h1),
        isTiling_of_full_80_720 h.pair.symm h.card_right (Or.inr h1)⟩
  cases s
  · exact exists_missing_order_80_of_not_full h.pair.symm h.card_right (key A (Or.inl rfl))
  · exact exists_missing_order_80_of_not_full h.pair h.card_left (key B (Or.inr rfl))

/-- Neither side has full classes modulo `144`. -/
theorem missing_144 (h : EqualThirds A B) (s : Bool) : ∃ d ∈ (144 : ℕ).divisors, 1 < d ∧
    ∀ a ∈ (bif s then A else B), ∀ a' ∈ (bif s then A else B), a ≠ a' →
      diffOrd 720 (a - a') ≠ d ∧ diffOrd 720 (a - a') ≠ 5 * d := by
  have key : ∀ S : Finset (ZMod 720), (S = A ∨ S = B) → ∃ r : ℕ, (S.filter fun b => b.val % 144 = r % 144).card ≠ 0 ∧
      (S.filter fun b => b.val % 144 = r % 144).card ≠ 5 := fun S hS => by
    by_contra! hn
    have h1 : ∀ r : ℕ, (S.filter fun b => b.val % 144 = r % 144).card = 0 ∨
      (S.filter fun b => b.val % 144 = r % 144).card = 5 := fun r => or_iff_not_imp_left.2 (hn r)
    refine h.not_tile ?_
    rcases hS with rfl | rfl
    · exact ⟨isTiling_of_full_144_720 h.pair h.card_left (Or.inr h1),
        isTiling_of_full_144_720 h.pair.symm h.card_right (Or.inl h1)⟩
    · exact ⟨isTiling_of_full_144_720 h.pair h.card_left (Or.inl h1),
        isTiling_of_full_144_720 h.pair.symm h.card_right (Or.inr h1)⟩
  cases s
  · exact exists_missing_order_144_of_not_full h.pair.symm h.card_right (key A (Or.inl rfl))
  · exact exists_missing_order_144_of_not_full h.pair h.card_left (key B (Or.inr rfl))

theorem order_of_mod_eq : ∀ t : ZMod 720, t ≠ 0 → 80 ∣ t.val →
    720 / Nat.gcd t.val 720 = 3 ∨ 720 / Nat.gcd t.val 720 = 9 := by decide +kernel

/-- `B` has a difference of order `9`: at most `40` classes modulo `80` are used, so two onsets are in the
same one. -/
theorem occurs_nine (h : EqualThirds A B) : pairsGcd B (720 / 9) ≠ 0 := by
  classical
  obtain ⟨d, hd, hd1, h1⟩ := h.missing_80 false
  simp only [Bool.cond_false] at h1
  set f := ZMod.castHom (show 80 ∣ 720 by norm_num) (ZMod 80)
  have h2 : ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ f b = f b' := by
    by_contra! hn
    have hinj : Set.InjOn f B := fun b hb b' hb' hbb => by_contra fun hne => hn b hb b' hb' hne hbb
    have hc := Finset.card_image_of_injOn hinj
    have hdis : Disjoint (B.image f) ((B.image f).image (· + ((80 / d : ℕ) : ZMod 80))) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hx'
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
      have h3 : f (b - b') = ((80 / d : ℕ) : ZMod 80) := by rw [map_sub, ← hxy]; ring
      have h4 : ∀ d ∈ (80 : ℕ).divisors, 1 < d → ∀ t : ZMod 720, t.val % 80 = 80 / d →
          t ≠ 0 ∧ (720 / Nat.gcd t.val 720 = d ∨ 720 / Nat.gcd t.val 720 = 3 * d ∨ 720 / Nat.gcd t.val 720 = 9 * d) := by
        decide +kernel
      have h5 : (b - b').val % 80 = 80 / d := by
        have h6 := congrArg ZMod.val h3
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (Nat.div_lt_self (by norm_num) hd1)] at h6
        exact h6
      obtain ⟨h6, h7⟩ := h4 d hd hd1 _ h5
      obtain ⟨h8, h9, h10⟩ := h1 b hb b' hb' (sub_ne_zero.1 h6)
      rcases h7 with h7 | h7 | h7
      exacts [h8 h7, h9 h7, h10 h7]
    have h3 := Finset.card_le_univ (B.image f ∪ (B.image f).image (· + ((80 / d : ℕ) : ZMod 80)))
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ (add_left_injective _), hc,
      h.card_right, ZMod.card] at h3
    lia
  obtain ⟨b, hb, b', hb', hne, h2⟩ := h2
  have h3 : 80 ∣ (b - b').val := by
    have h4 : f (b - b') = 0 := by rw [map_sub, h2, sub_self]
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h4
  rcases order_of_mod_eq _ (sub_ne_zero.2 hne) h3 with h4 | h4
  · exact absurd h.not_three (pairsGcd_ne_zero hb hb' h4)
  · exact pairsGcd_ne_zero hb hb' h4

/-- The parts of `A`. -/
theorem card_nine_eq (h : EqualThirds A B) (s u : Fin 3) :
    3 * (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card = (A.filter fun a => a.val % 3 = s.val).card := by
  have h1 := power_zero h.pair (by norm_num) (by norm_num) h.occurs_nine
  have h2 := card_three_eq_sum A s
  have := s.isLt
  have := u.isLt
  have h3 := fun j hj h9 => card_part_eq h1 (i := s.val + 3 * u.val) (j := j) (by lia) hj h9
  rw [h2, ← h3 s.val (by lia) (by lia), ← h3 (s.val + 3) (by lia) (by lia), ← h3 (s.val + 6) (by lia) (by lia)]
  ring

theorem card_choice (h : EqualThirds A B) (c : Fin 3 → Fin 3) : (choice A c).card = 20 := by
  have h1 := sum_choice A c fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.sum_univ_three] at h1
  have h2 : (choice A c).card = (A.filter fun a => a.val % 9 = (0 : Fin 3).val + 3 * (c 0).val).card +
    (A.filter fun a => a.val % 9 = (1 : Fin 3).val + 3 * (c 1).val).card +
      (A.filter fun a => a.val % 9 = (2 : Fin 3).val + 3 * (c 2).val).card := by exact_mod_cast h1
  have h3 := h.card_nine_eq 0 (c 0)
  have h4 := h.card_nine_eq 1 (c 1)
  have h5 := h.card_nine_eq 2 (c 2)
  have h6 := sum_card_three h.card_left
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2 h3 h4 h5
  lia

/-! ### The rules -/

/-- The two sides, `A` first. -/
def _root_.TilingCanons.ClassPairs.twoSides (A B : Finset (ZMod 720)) (s : Bool) : Finset (ZMod 720) :=
  bif s then A else B

theorem pair_twoSides (h : EqualThirds A B) : ∀ s, ZMod.IsSpectralPair (twoSides A B s) (twoSides A B !s)
  | true => h.pair
  | false => h.pair.symm

theorem card_twoSides (h : EqualThirds A B) : ∀ s, (twoSides A B s).card = 60
  | true => h.card_left
  | false => h.card_right

theorem orders_80 (h : EqualThirds A B) (s : Bool) : ∃ d ∈ [2, 4, 5, 8, 10, 16, 20, 40, 80],
    pairsGcd (twoSides A B s) (720 / d) = 0 ∧ pairsGcd (twoSides A B s) (720 / (3 * d)) = 0 ∧
      pairsGcd (twoSides A B s) (720 / (9 * d)) = 0 := by
  obtain ⟨d, hd, hd1, h1⟩ := h.missing_80 s
  have h2 : ∀ d ∈ (80 : ℕ).divisors, 1 < d → d ∈ [2, 4, 5, 8, 10, 16, 20, 40, 80] ∧ d ∣ 720 ∧ 3 * d ∣ 720 ∧
      9 * d ∣ 720 := by decide +kernel
  obtain ⟨h3, h4, h5, h6⟩ := h2 d hd hd1
  exact ⟨d, h3, pairsGcd_eq_zero_of_forall h4 (by lia) fun a ha a' ha' hne => (h1 a ha a' ha' hne).1,
    pairsGcd_eq_zero_of_forall h5 (by lia) fun a ha a' ha' hne => (h1 a ha a' ha' hne).2.1,
    pairsGcd_eq_zero_of_forall h6 (by lia) fun a ha a' ha' hne => (h1 a ha a' ha' hne).2.2⟩

theorem orders_144 (h : EqualThirds A B) (s : Bool) :
    ∃ d ∈ [2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144],
      pairsGcd (twoSides A B s) (720 / d) = 0 ∧ pairsGcd (twoSides A B s) (720 / (5 * d)) = 0 := by
  obtain ⟨d, hd, hd1, h1⟩ := h.missing_144 s
  have h2 : ∀ d ∈ (144 : ℕ).divisors, 1 < d → d ∈ [2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144] ∧ d ∣ 720 ∧
      5 * d ∣ 720 := by decide +kernel
  obtain ⟨h3, h4, h5⟩ := h2 d hd hd1
  exact ⟨d, h3, pairsGcd_eq_zero_of_forall h4 (by lia) fun a ha a' ha' hne => (h1 a ha a' ha' hne).1,
    pairsGcd_eq_zero_of_forall h5 (by lia) fun a ha a' ha' hne => (h1 a ha a' ha' hne).2⟩

/-- Three powers of `2` do not all occur, nor `3` and `9`. -/
theorem not_forall_pow (h : EqualThirds A B) (s : Bool) {p k : ℕ} (hp : p.Prime) (hk : p ^ k ∣ 720)
    {I : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ k) (hc : ¬ p ^ I.card ∣ 60) :
    ∃ i ∈ I, pairsGcd (twoSides A B s) (720 / p ^ i) = 0 := by
  by_contra! hn
  have h1 := h.pair_twoSides (!s)
  rw [Bool.not_not] at h1
  have hsub : I ⊆ levels p k (twoSides A B !s) := fun i hi => mem_levels.2 ⟨hI i hi,
    cyclotomic_of_occurs h1 ((pow_dvd_pow p (hI i hi).2).trans hk)
      (Nat.one_lt_pow (by have := (hI i hi).1; lia) hp.one_lt).ne' (hn i hi)⟩
  refine hc ((pow_dvd_pow p (Finset.card_le_card hsub)).trans ?_)
  rw [← h.card_twoSides !s]
  exact pow_card_levels_dvd hp hk _

/-- `A` uses the two upper binary places. -/
theorem binary_place (h : EqualThirds A B) (first : Bool) :
    ∃ o ∈ [1, 3, 5, 9, 15, 45], pairsGcd A (720 / ((bif first then 16 else 8) * o)) ≠ 0 := by
  by_contra! hn
  have key : ∀ (first : Bool) (t : ZMod 720), ¬ BinaryPlace.Allowed first t.val →
      ∃ o ∈ [1, 3, 5, 9, 15, 45], 720 / Nat.gcd t.val 720 = (bif first then 16 else 8) * o := by decide +kernel
  refine h.not_tile (isTiling_of_binary_place (A := A) (B := B) h.pair
    (Finset.card_pos.1 (by rw [h.card_left]; norm_num)) first fun a ha a' ha' => by_contra fun h1 => ?_)
  obtain ⟨o, ho, h2⟩ := key first (a - a') h1
  exact pairsGcd_ne_zero ha ha' h2 (hn o ho)

theorem order_of_three : ∀ t : ZMod 720, 3 ∣ t.val → t ≠ 0 → 720 / Nat.gcd t.val 720 = 3 ∨
    80 / Nat.gcd t.val 80 ∈ [2, 4, 5, 8, 10, 16, 20, 40, 80] ∧
      (720 / Nat.gcd t.val 720 = 80 / Nat.gcd t.val 80 ∨ 720 / Nat.gcd t.val 720 = 3 * (80 / Nat.gcd t.val 80)) := by
  decide +kernel

theorem order_of_nine : ∀ t : ZMod 720, 9 ∣ t.val → t ≠ 0 →
    80 / Nat.gcd t.val 80 ∈ [2, 4, 5, 8, 10, 16, 20, 40, 80] ∧
      720 / Nat.gcd t.val 720 = 80 / Nat.gcd t.val 80 := by
  decide +kernel

theorem order_of_not_three : ∀ t : ZMod 720, ¬ 3 ∣ t.val →
    720 / Nat.gcd t.val 720 = 9 * (80 / Nat.gcd t.val 80) := by
  decide +kernel

theorem order_mul_dvd : ∀ t : ZMod 720, 9 * (80 / Nat.gcd t.val 80) ∣ 720 ∧ 3 * (80 / Nat.gcd t.val 80) ∣ 720 := by
  decide +kernel

/-- An order `d` or `3 d` of `B` occurs without `9 d`. -/
theorem left_rule (h : EqualThirds A B) : ∃ d ∈ [2, 4, 5, 8, 10, 16, 20, 40, 80],
    pairsGcd B (720 / (9 * d)) = 0 ∧ (pairsGcd B (720 / d) ≠ 0 ∨ pairsGcd B (720 / (3 * d)) ≠ 0) := by
  by_contra! hn
  refine h.not_tile (isTiling_of_choice h.card_left h.card_right h.card_choice fun c t ht =>
    isSpectralPair_choice_of_left h.pair h.card_third (h.card_choice c) (fun b hb b' hb' hne h3 => ?_) ht)
  rcases order_of_three _ h3 (sub_ne_zero.2 hne) with h6 | ⟨h5, h6⟩
  · exact absurd h.not_three (pairsGcd_ne_zero hb hb' h6)
  · refine power_zero h.pair (order_mul_dvd _).1 (by lia) fun h7 => ?_
    obtain ⟨h8, h9⟩ := hn _ h5 h7
    rcases h6 with h6 | h6
    · exact pairsGcd_ne_zero hb hb' h6 h8
    · exact pairsGcd_ne_zero hb hb' h6 h9

/-- An order `d` of `A` occurs without `3 d`. -/
theorem right_rule (h : EqualThirds A B) : ∃ d ∈ [2, 4, 5, 8, 10, 16, 20, 40, 80],
    pairsGcd A (720 / (3 * d)) = 0 ∧ pairsGcd A (720 / d) ≠ 0 := by
  by_contra! hn
  refine h.not_tile (isTiling_of_choice h.card_left h.card_right h.card_choice fun c t ht =>
    isSpectralPair_choice_of_right h.pair h.card_third (h.card_choice c) (fun a ha a' ha' hne h3 => ?_)
      (fun a ha a' ha' h3 => ?_) ht)
  · obtain ⟨h5, h6⟩ := order_of_nine _ h3 (sub_ne_zero.2 hne)
    exact power_zero h.pair.symm (order_mul_dvd _).2 (by lia) fun h7 => pairsGcd_ne_zero ha ha' h6 (hn _ h5 h7)
  · exact power_zero h.pair.symm (order_mul_dvd _).1 (by lia)
      (pairsGcd_ne_zero ha ha' (order_of_not_three _ h3))

private theorem rule0 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 0 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.orders_80 true
  simp only [twoSides, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.cond_true] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  rcases h1 with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ |
    ⟨e₁, e₂, e₃⟩ <;>
    simp [e₁, e₂, e₃]

private theorem rule1 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 1 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.orders_80 false
  simp only [twoSides, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.cond_false] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  rcases h1 with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ |
    ⟨e₁, e₂, e₃⟩ <;>
    simp [e₁, e₂, e₃]

private theorem rule2 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 2 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.orders_144 true
  simp only [twoSides, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.cond_true] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  rcases h1 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ |
    ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    simp [e₁, e₂]

private theorem rule3 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 3 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.orders_144 false
  simp only [twoSides, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.cond_false] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  rcases h1 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ |
    ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    simp [e₁, e₂]

private theorem rule4 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 4 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.not_forall_pow true (k := 4) (I := {1, 2, 3}) Nat.prime_two (by norm_num) (by decide) (by decide)
  have h2 := h.not_forall_pow true (k := 4) (I := {1, 2, 4}) Nat.prime_two (by norm_num) (by decide) (by decide)
  have h3 := h.not_forall_pow true (k := 4) (I := {1, 3, 4}) Nat.prime_two (by norm_num) (by decide) (by decide)
  have h4 := h.not_forall_pow true (k := 4) (I := {2, 3, 4}) Nat.prime_two (by norm_num) (by decide) (by decide)
  simp only [twoSides, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Bool.cond_true]
    at h1 h2 h3 h4
  norm_num only at h1 h2 h3 h4
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

private theorem rule5 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 5 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.not_forall_pow false (k := 4) (I := {1, 2, 3}) Nat.prime_two (by norm_num) (by decide) (by decide)
  have h2 := h.not_forall_pow false (k := 4) (I := {1, 2, 4}) Nat.prime_two (by norm_num) (by decide) (by decide)
  have h3 := h.not_forall_pow false (k := 4) (I := {1, 3, 4}) Nat.prime_two (by norm_num) (by decide) (by decide)
  have h4 := h.not_forall_pow false (k := 4) (I := {2, 3, 4}) Nat.prime_two (by norm_num) (by decide) (by decide)
  simp only [twoSides, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Bool.cond_false]
    at h1 h2 h3 h4
  norm_num only at h1 h2 h3 h4
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

private theorem rule6 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 6 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.not_forall_pow true (k := 2) (I := {1, 2}) Nat.prime_three (by norm_num) (by decide) (by decide)
  simp only [twoSides, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Bool.cond_true] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

private theorem rule7 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 7 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.not_forall_pow false (k := 2) (I := {1, 2}) Nat.prime_three (by norm_num) (by decide) (by decide)
  simp only [twoSides, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Bool.cond_false] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

private theorem rule8 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 8 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.binary_place true
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.cond_true] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

private theorem rule9 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 9 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.binary_place false
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.cond_false] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

private theorem rule10 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 10 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.left_rule
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  rcases h1 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ |
    ⟨e₁, e₂⟩ <;>
    rcases e₂ with e₂ | e₂ <;> simp [e₁, e₂]

private theorem rule11 (h : EqualThirds A B) : ¬ ∀ l ∈ rules720.getD 11 [], ∃ k ∈ l, Lit (twoSides A B) k := by
  have h1 := h.right_rule
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h1
  norm_num only at h1
  norm_num [rules720, Lit, litSide, ord, orders720, twoSides, Nat.blt, Nat.ble]
  grind

/-- **The rules hold.** -/
theorem rules_spec (h : EqualThirds A B) :
    ∀ R ∈ rules720, ¬ ∀ l ∈ R, ∃ k ∈ l, Lit (twoSides A B) k := by
  intro R hR
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  rw [← List.getD_eq_getElem _ [] hi]
  have h12 : i < 12 := hi
  interval_cases i
  exacts [h.rule0, h.rule1, h.rule2, h.rule3, h.rule4, h.rule5, h.rule6, h.rule7, h.rule8, h.rule9, h.rule10,
    h.rule11]

/-! ### The descriptions of the sides -/

theorem sideOk_left (h : EqualThirds A B) {x y z : ℕ} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ s : Fin 3, (A.filter fun a => a.val % 3 = s.val).card = 3 * ![x, y, z] (σ s)) :
    SideOk (sideA x y z) σ A where
  fam_lt := by change ∀ l l', famA l l' < 9; decide
  part := by
    change ∀ l l', [1, 1, 1, 3, 3, 3, 9, 9, 9].getD (famA l l') 0 = _
    decide
  mass φ _ := by
    classical
    have h1 : ∀ s u : Fin 3, (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card = ![x, y, z] (σ s) :=
      fun s u => by have := h.card_nine_eq s u; have := hσ s; lia
    have h2 : ∀ l : Fin 9, ((A.filter fun a => label σ a = l).card : ℤ) = [(x : ℤ), x, x, y, y, y, z, z, z].getD l.val 0 := by
      intro l
      have h3 := h1 (σ.symm ⟨l.val / 3, by lia⟩) ⟨l.val % 3, by lia⟩
      rw [Equiv.apply_symm_apply] at h3
      have h4 : (A.filter fun a => label σ a = l) = A.filter fun a =>
          a.val % 9 = (σ.symm ⟨l.val / 3, by lia⟩).val + 3 * (l.val % 3) := by
        refine Finset.filter_congr fun a _ => ?_
        have h5 : σ ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ = ⟨l.val / 3, by lia⟩ ↔
            a.val % 3 = (σ.symm ⟨l.val / 3, by lia⟩).val := by
          rw [← Equiv.eq_symm_apply, Fin.ext_iff]
        rw [Fin.ext_iff] at h5
        have h6 := (σ.symm ⟨l.val / 3, by lia⟩).isLt
        have h7 := (σ ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).isLt
        rw [Fin.ext_iff]
        simp only [label] at h5 h7 ⊢
        constructor
        · intro h8; have := h5.1 (by lia); lia
        · intro h8; have := h5.2 (by lia); lia
      rw [h4, h3]
      fin_cases l <;> rfl
    rw [← Finset.sum_fiberwise A (label σ), Side.sum, ← List.sum_ofFn, List.ofFn_eq_map]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const, nsmul_eq_mul, h2]
    rfl
  thirds := fun h => by cases h
  shapes := by
    have h1 : ∀ sh ∈ (sideA 0 0 0).shapes, sh.Ok (sideA 0 0 0) := by decide +kernel
    exact h1

theorem sideOk_right (h : EqualThirds A B) : SideOk sideB 1 B where
  fam_lt := by change ∀ l l', famB l l' < 9; decide
  part := by
    change ∀ l l', [1, 3, 9].getD (famB l l') 0 = _
    decide
  mass φ hφ := by
    classical
    have hφ := hφ rfl
    have h1 : ∀ s : Fin 3, ∑ a ∈ B with a.val % 3 = s.val, φ (label 1 a) = 20 * φ ⟨3 * s.val, by lia⟩ := fun s => by
      rw [Finset.sum_congr rfl fun a ha => ?_, Finset.sum_const, h.card_third s.val s.isLt, nsmul_eq_mul]
      · rfl
      · rw [hφ]
        have h2 := (Finset.mem_filter.1 ha).2
        congr 1
        rw [Fin.ext_iff]
        simp only [base, label, Equiv.Perm.coe_one, id]
        lia
    rw [← Finset.sum_fiberwise B (fun a => (⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3))]
    simp only [Fin.ext_iff, h1, Fin.sum_univ_three]
    have h3 : ∀ f : Fin 9 → ℤ, sideB.sum f = 20 * f 0 + 20 * f 3 + 20 * f 6 := fun f => by
      simp [Side.sum, sideB, List.finRange_succ]; ring
    rw [h3]
    rfl
  thirds := fun _ => h.power_three
  shapes := by decide +kernel

theorem root_spec (h : EqualThirds A B) : ∀ k ∈ root720, Lit (twoSides A B) k := by
  have h1 := h.not_nine
  have h2 := h.not_three
  have h3 := h.occurs_nine
  norm_num only at h1 h2 h3
  simp only [root720, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  exacts [h1, h2, h3]

theorem mem_of_testBit_maskOf {l : List ℕ} {b : ℕ} (h : (maskOf l).testBit b) : b ∈ l := by
  induction l with
  | nil => simp [maskOf] at h
  | cons k l ih =>
    rw [maskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at h
    rcases h with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self

/-- **Steps that check, the last with an empty mask, are a contradiction.** -/
theorem false_of_steps (h : EqualThirds A B) {x y z : ℕ} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ s : Fin 3, (A.filter fun a => a.val % 3 = s.val).card = 3 * ![x, y, z] (σ s))
    {r₁ r₂ r₃ : PackedFarkas.Table CFact} (h₁ : RowsOk (sideA x y z) true r₁) (h₂ : RowsOk (sideA x y z) true r₂)
    (h₃ : RowsOk (sideA x y z) true r₃) {T : Steps}
    (hT : T.check (checker720 r₁ r₂ r₃) T rules720 (maskOf root720) 0 = true) {n : ℕ} (h0 : T.mask n = 0) :
    False := by
  have hV : PairOk (twoSides A B) (fun s => bif s then σ else 1) (sides x y z) :=
    { pair := h.pair_twoSides
      side := fun s => by
        cases s
        · exact h.sideOk_right
        · exact h.sideOk_left hσ }
  refine Steps.mask_spec (V := twoSides A B) (fun r c hl hc => not_forall_of_cert hV (checker720_ok h₁ h₂ h₃ r)
    h.root_spec hl hc) h.rules_spec (fun b hb => h.root_spec b (mem_of_testBit_maskOf hb)) hT n fun b hb => ?_
  rw [h0] at hb
  simp at hb

end EqualThirds

end TilingCanons.ClassPairs
