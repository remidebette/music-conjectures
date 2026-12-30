module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralClassForms

/-!
# Numbers of pairs by class and by order on 720 pulses

`720 = 9 · 80`. The pairs of different onsets of a rhythm `A` are sorted twice: by the order `d ∣ 80` of
their difference modulo `80`, and by the classes modulo `9` of the two onsets. The classes modulo `9` carry
labels `3 s + u`, with `s` for the class modulo `3` (`TilingCanons.ClassPairs.label`, where the three `s`
may be permuted), and a family is a function of the two labels.

* `TilingCanons.ClassPairs.sum_eq`: a sum of forms `classForm A q w w'` with weights that depend only on the
  labels is a combination of these numbers of pairs, if the sum of the products of the weights depends
  only on the family.
* `TilingCanons.ClassPairs.power_eq`: the power sums of orders `q`, `3 q` and `9 q`, `q ∣ 80`, are sums
  of such squares. So if one of them is zero, each square is zero (`classForm_eq_zero_of_power`).
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace ClassPairs

/-- The label `3 σ(s) + u` of an onset in the class `s + 3 u` modulo `9`. -/
def label (σ : Equiv.Perm (Fin 3)) (a : ZMod 720) : Fin 9 :=
  ⟨3 * (σ ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val + a.val % 9 / 3, by
    have := (σ ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).isLt
    lia⟩

/-- The families for a rhythm with different classes modulo `3`: `s` for the pairs in one class modulo
`9`, `3 + s` for the other pairs in one class modulo `3`, `6`, `7`, `8` for the pairs in the classes `01`,
`02`, `12`. -/
def famA (l l' : Fin 9) : ℕ :=
  if l = l' then l.val / 3 else if l.val / 3 = l'.val / 3 then 3 + l.val / 3 else 5 + l.val / 3 + l'.val / 3

/-- The families for a rhythm with even classes: same class modulo `9`, modulo `3`, or neither. -/
def famB (l l' : Fin 9) : ℕ := if l = l' then 0 else if l.val / 3 = l'.val / 3 then 1 else 2

/-- The number of pairs of different onsets of the family `f` whose difference has a part modulo `80` of
order `d`. -/
def count (σ : Equiv.Perm (Fin 3)) (fam : Fin 9 → Fin 9 → ℕ) (A : Finset (ZMod 720)) (f d : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x => x.1 ≠ x.2 ∧ fam (label σ x.1) (label σ x.2) = f ∧
    80 / Nat.gcd (x.1 - x.2).val 80 = d).card

/-- The orders modulo `80`. -/
def orders80 : List ℕ := [1, 2, 4, 5, 8, 10, 16, 20, 40, 80]

theorem ramanujanSum_gcd {q : ℕ} (hq : q ∣ 80) (x : ℕ) :
    ramanujanSum q (Nat.gcd x 720) = ramanujanSum q (Nat.gcd x 80) := by
  unfold ramanujanSum
  refine Finset.sum_congr (Finset.filter_congr fun e he => ?_) fun _ _ => rfl
  have h1 : e ∣ 80 := (Nat.dvd_of_mem_divisors he).trans hq
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, and_iff_left h1, and_iff_left (h1.trans (by norm_num))]

/-- **Forms through counts.** -/
theorem sum_eq {F : ℕ} (σ : Equiv.Perm (Fin 3)) {fam : Fin 9 → Fin 9 → ℕ} (hF : ∀ l l', fam l l' < F)
    (A : Finset (ZMod 720)) {q : ℕ} (hq : q ∣ 80) {W : List ((Fin 9 → ℤ) × (Fin 9 → ℤ))} {g : ℕ → ℤ}
    (hg : ∀ l l', (W.map fun w => w.1 l * w.2 l').sum = g (fam l l')) :
    (W.map fun w => classForm A q (fun a => w.1 (label σ a)) fun a => w.2 (label σ a)).sum =
      ramanujanSum q 80 * ∑ a ∈ A, g (fam (label σ a) (label σ a)) +
        ∑ f ∈ Finset.range F, ∑ d ∈ orders80.toFinset, g f * ramanujanSum q (80 / d) * count σ fam A f d := by
  classical
  have h1 : (W.map fun w => classForm A q (fun a => w.1 (label σ a)) fun a => w.2 (label σ a)).sum =
      ∑ x ∈ A ×ˢ A, g (fam (label σ x.1) (label σ x.2)) *
        ramanujanSum q (Nat.gcd (x.1 - x.2).val 80) := by
    simp only [← hg]
    clear hg
    induction W with
    | nil => simp
    | cons w W ih =>
      rw [List.map_cons, List.sum_cons, ih, classForm, ← Finset.sum_product', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ramanujanSum_gcd hq, List.map_cons, List.sum_cons]
      ring
  have h2 : ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 = x.2), g (fam (label σ x.1) (label σ x.2)) *
      ramanujanSum q (Nat.gcd (x.1 - x.2).val 80) =
      ramanujanSum q 80 * ∑ a ∈ A, g (fam (label σ a) (label σ a)) := by
    rw [Finset.mul_sum, ← Finset.diag_eq_filter, Finset.sum_diag]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  have h3 : ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 ≠ x.2), g (fam (label σ x.1) (label σ x.2)) *
      ramanujanSum q (Nat.gcd (x.1 - x.2).val 80) =
      ∑ f ∈ Finset.range F, ∑ d ∈ orders80.toFinset,
        g f * ramanujanSum q (80 / d) * count σ fam A f d := by
    have hd : orders80.toFinset = Nat.divisors 80 := by decide +kernel
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.range F ×ˢ orders80.toFinset)
      (g := fun x => (fam (label σ x.1) (label σ x.2), 80 / Nat.gcd (x.1 - x.2).val 80))
      fun x _ => Finset.mem_product.2 ⟨Finset.mem_range.2 (hF _ _), by
        rw [hd]
        exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), by norm_num⟩⟩]
    refine Finset.sum_congr rfl fun fd _ => ?_
    rw [Finset.sum_congr rfl fun x hx => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    swap
    · exact g fd.1 * ramanujanSum q (80 / fd.2)
    · congr 2
      rw [count, Finset.filter_filter]
      simp only [Prod.ext_iff]
    · have h4 := (Finset.mem_filter.1 hx).2
      rw [← h4, Nat.div_div_self (Nat.gcd_dvd_right _ _) (by norm_num)]
  rw [h1, ← h2, ← h3, Finset.sum_filter_add_sum_filter_not]

/-! ### The power sums of the orders `q`, `3 q`, `9 q` -/

/-- The weight `1` on the label `l`. -/
def one (l : Fin 9) : Fin 9 → ℤ := fun l' => if l' = l then 1 else 0

/-- The weight `1` on the labels of the class `s`. -/
def third (s : Fin 3) : Fin 9 → ℤ := fun l => if l.val / 3 = s.val then 1 else 0

/-- The weights whose squares sum to the power sum of order `q`, `3 q`, `9 q` (up to a factor), for
`k = 0, 1, 2`. -/
def squares : ℕ → List (Fin 9 → ℤ)
  | 0 => [fun _ => 1]
  | 1 => [third 0 - third 1, third 0 - third 2, third 1 - third 2]
  | _ => [one 0 - one 1, one 0 - one 2, one 1 - one 2, one 3 - one 4, one 3 - one 5, one 4 - one 5,
      one 6 - one 7, one 6 - one 8, one 7 - one 8]

theorem ramanujanSum_pow_mul : ∀ k < 3, ∀ q ∈ orders80, ∀ g ∈ Nat.divisors 720,
    ramanujanSum (3 ^ k * q) g = (if k = 0 then 1 else if k = 1 then (if 3 ∣ g then 2 else -1) else
      if 9 ∣ g then 6 else if 3 ∣ g then -3 else 0) * ramanujanSum q g := by
  decide +kernel

theorem dvd_sub_iff (σ : Equiv.Perm (Fin 3)) (a a' : ZMod 720) :
    (9 ∣ (a - a').val ↔ label σ a = label σ a') ∧
      (3 ∣ (a - a').val ↔ (label σ a).val / 3 = (label σ a').val / 3) := by
  have h : (a - a').val = (a.val + (720 - a'.val)) % 720 := by
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
    split_ifs with h0
    · subst h0; simp
    · rfl
  have h2 := a'.val_lt
  have h3 : ∀ s s' : Fin 3, σ s = σ s' ↔ s = s' := fun s s' => σ.injective.eq_iff
  have h4 := h3 ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨a'.val % 3, Nat.mod_lt _ (by norm_num)⟩
  rw [Fin.ext_iff, Fin.ext_iff] at h4
  simp only [label, Fin.ext_iff, h]
  constructor <;> constructor <;> intro h5 <;> lia

theorem power_eq (σ : Equiv.Perm (Fin 3)) (A : Finset (ZMod 720)) {k q : ℕ} (hk : k < 3)
    (hq : q ∈ orders80) : power A (3 ^ k * q) = (if k = 2 then 3 else 1 : ℝ) *
      (((squares k).map fun w => classForm A q (fun a => w (label σ a)) fun a => w (label σ a)).sum : ℤ) := by
  classical
  have hq' : ∀ k < 3, ∀ q ∈ orders80, 3 ^ k * q ∣ 720 := by decide +kernel
  have h1 : ((squares k).map fun w => classForm A q (fun a => w (label σ a)) fun a => w (label σ a)).sum =
      ∑ x ∈ A ×ˢ A, ((squares k).map fun w => w (label σ x.1) * w (label σ x.2)).sum *
        ramanujanSum q (Nat.gcd (x.1 - x.2).val 720) := by
    generalize squares k = W
    induction W with
    | nil => simp
    | cons w W ih =>
      rw [List.map_cons, List.sum_cons, ih, classForm, ← Finset.sum_product', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [List.map_cons, List.sum_cons]
      ring
  have h2 : ∀ k < 3, ∀ l l' : Fin 9, (if k = 2 then 3 else 1 : ℤ) *
      ((squares k).map fun w => w l * w l').sum = if k = 0 then 1 else if k = 1 then
        (if l.val / 3 = l'.val / 3 then 2 else -1) else
          if l = l' then 6 else if l.val / 3 = l'.val / 3 then -3 else 0 := by decide +kernel
  rw [power_eq_sum A (hq' k hk q hq), sum_pairsGcd A fun g => (ramanujanSum (3 ^ k * q) g : ℝ), h1]
  have h3 : (if k = 2 then 3 else 1 : ℝ) = ((if k = 2 then 3 else 1 : ℤ) : ℝ) := by split_ifs <;> simp
  rw [h3, ← Int.cast_mul, ← Int.cast_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ramanujanSum_pow_mul k hk q hq _ (Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, by norm_num⟩),
    ← mul_assoc, h2 k hk]
  simp only [Nat.dvd_gcd_iff, (dvd_sub_iff σ x.1 x.2).1, (dvd_sub_iff σ x.1 x.2).2,
    show (3 : ℕ) ∣ 720 by norm_num, show (9 : ℕ) ∣ 720 by norm_num, and_true]

/-- **If a power sum is zero, each of its squares is.** -/
theorem classForm_eq_zero_of_power (σ : Equiv.Perm (Fin 3)) {A : Finset (ZMod 720)} {k q : ℕ}
    (hk : k < 3) (hq : q ∈ orders80) (h : power A (3 ^ k * q) = 0) {w : Fin 9 → ℤ} (hw : w ∈ squares k)
    (w' : ZMod 720 → ℤ) : classForm A q (fun a => w (label σ a)) w' = 0 := by
  have hq' : ∀ q ∈ orders80, q ∣ 720 := by decide +kernel
  rw [power_eq σ A hk hq, mul_eq_zero, or_iff_right (by split_ifs <;> norm_num), Int.cast_eq_zero] at h
  refine classForm_sum_eq_zero (hq' q hq) (l := (squares k).map fun w a => w (label σ a)) ?_ _
    (List.mem_map_of_mem hw) w'
  rw [List.map_map]
  exact h

end ClassPairs

end TilingCanons
