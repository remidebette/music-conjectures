module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralClassCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyOrd9
import all KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyOrd9

/-!
# One class modulo 9 in each class modulo 3

Let `(A, B)` be a spectral pair of 60 onsets on 720 pulses, `B` with 20 onsets in each class modulo `3`,
and each class of `A` modulo `3` cut in three equal parts by the classes modulo `9`. Take for `X` one of
these parts in each class, 20 onsets, and for `Y` one class of `B` modulo `3`, 20 onsets too.

* `TilingCanons.ClassPairs.isSpectralPair_choice_of_left`: `(X, Y)` is a spectral pair if, for each
  `d > 1` dividing `80`, `B` has a difference of order `9 d`, or none of order `d` or `3 d`.
* `TilingCanons.ClassPairs.isSpectralPair_choice_of_right`: the same if, for each such `d`, `A` has a
  difference of order `3 d`, or none of order `d`.
* `TilingCanons.ClassPairs.isTiling_of_choice`: if all these `(X, Y)` are spectral pairs, `A` and `B` tile.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow

namespace ClassPairs

/-- The sum over the onsets of `A` in the class `r` modulo `m`. -/
noncomputable def part (A : Finset (ZMod 720)) (m r : ℕ) (ξ : ZMod 720) : ℂ :=
  ∑ a ∈ A with a.val % m = r, stdAddChar (a * ξ)

theorem dvd_of_mem_orders : ∀ {q : ℕ}, q ∈ orders80 → q ∣ 720 := by
  have h : ∀ q ∈ orders80, q ∣ 720 := by decide +kernel
  exact fun {q} hq => h q hq

/-- If the power sum of order `9 q` is zero, the three parts of a class modulo `3` are equal at the
frequencies of order `q`. -/
theorem part_nine_eq {A : Finset (ZMod 720)} {q : ℕ} (hq : q ∈ orders80) (h : power A (9 * q) = 0)
    {ξ : ZMod 720} (hξ : ξ ∈ freq 720 q) {i j : ℕ} (hi : i < 9) (hj : j < 9) (hij : i % 3 = j % 3) :
    part A 9 i ξ = part A 9 j ξ := by
  classical
  have key : ∀ l l' : Fin 9, one l - one l' ∈ squares 2 → ∀ i j : ℕ, i < 9 → j < 9 →
      l.val = 3 * (i % 3) + i / 3 → l'.val = 3 * (j % 3) + j / 3 → part A 9 i ξ = part A 9 j ξ := by
    intro l l' hl i j hi hj h1 h2
    have h3 := classForm_eq_zero_of_power 1 (k := 2) (by norm_num) hq h hl
      (fun a => (one l - one l') (label 1 a))
    have h4 := weighted_eq_zero (dvd_of_mem_orders hq) h3 hξ
    rw [← sub_eq_zero, ← h4, part, part, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      weighted]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h5 : ∀ (l : Fin 9) (i : ℕ), i < 9 → l.val = 3 * (i % 3) + i / 3 →
        (label 1 a = l ↔ a.val % 9 = i) := fun l i hi h1 => by
      rw [Fin.ext_iff]
      simp only [label, Equiv.Perm.one_apply]
      lia
    simp only [Pi.sub_apply, one, h5 l i hi h1, h5 l' j hj h2]
    split_ifs <;> simp
  have h9 : i = j ∨ (i < j) ∨ (j < i) := by lia
  have hm : ∀ i j : Fin 9, i < j → i.val % 3 = j.val % 3 → ∃ l l' : Fin 9,
      one l - one l' ∈ squares 2 ∧ l.val = 3 * (i.val % 3) + i.val / 3 ∧
        l'.val = 3 * (j.val % 3) + j.val / 3 := by decide +kernel
  rcases h9 with rfl | h9 | h9
  · rfl
  · obtain ⟨l, l', h1, h2, h3⟩ := hm ⟨i, hi⟩ ⟨j, hj⟩ h9 hij
    exact key l l' h1 i j hi hj h2 h3
  · obtain ⟨l, l', h1, h2, h3⟩ := hm ⟨j, hj⟩ ⟨i, hi⟩ h9 hij.symm
    exact (key l l' h1 j i hj hi h2 h3).symm

/-- If the power sum of order `3 q` is zero, the three classes modulo `3` are equal at the frequencies
of order `q`. -/
theorem part_three_eq {A : Finset (ZMod 720)} {q : ℕ} (hq : q ∈ orders80) (h : power A (3 * q) = 0)
    {ξ : ZMod 720} (hξ : ξ ∈ freq 720 q) {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    part A 3 i ξ = part A 3 j ξ := by
  classical
  have key : ∀ l l' : Fin 3, third l - third l' ∈ squares 1 → part A 3 l ξ = part A 3 l' ξ := by
    intro l l' hl
    have h3 := classForm_eq_zero_of_power 1 (k := 1) (by norm_num) hq h hl
      (fun a => (third l - third l') (label 1 a))
    have h4 := weighted_eq_zero (dvd_of_mem_orders hq) h3 hξ
    rw [← sub_eq_zero, ← h4, part, part, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      weighted]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h5 : ∀ l : Fin 3, ((label 1 a).val / 3 = l.val ↔ a.val % 3 = l.val) := fun l => by
      simp only [label, Equiv.Perm.one_apply]
      lia
    simp only [Pi.sub_apply, third, h5]
    split_ifs <;> simp
  have h01 := key 0 1 (by simp [squares])
  have h02 := key 0 2 (by simp [squares])
  have h0 : ∀ i < 3, part A 3 i ξ = part A 3 0 ξ := fun i hi => by
    interval_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm
  rw [h0 i hi, h0 j hj]

/-- The frequency `81 ξ` is the part of `ξ` modulo `80`. -/
theorem mem_freq_mul (ξ : ZMod 720) : 81 * ξ ∈ freq 720 (80 / Nat.gcd ξ.val 80) := by
  revert ξ
  unfold freq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel

theorem gcd_mem_orders (ξ : ZMod 720) : 80 / Nat.gcd ξ.val 80 ∈ orders80 := by
  revert ξ
  decide +kernel

/-- The other part of a multiple of `3` sees only the class modulo `3`. -/
theorem stdAddChar_split_three {ξ : ZMod 720} (hξ : 3 ∣ ξ.val) (a : ZMod 720) :
    (stdAddChar (a * ξ) : ℂ) = stdAddChar (((a.val % 3 : ℕ) : ZMod 720) * (-80 * ξ)) * stdAddChar (a * (81 * ξ)) := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  obtain ⟨k, hk⟩ := hξ
  have h1 : ξ = 3 * (k : ZMod 720) := by
    rw [← ZMod.natCast_zmod_val ξ, hk]; push_cast; ring
  have h2 : a = 3 * ((a.val / 3 : ℕ) : ZMod 720) + ((a.val % 3 : ℕ) : ZMod 720) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.div_add_mod a.val 3]
    push_cast; ring
  have h3 : (720 : ZMod 720) = 0 := ZMod.natCast_self 720
  rw [h1]
  linear_combination (-240 * (k : ZMod 720)) * h2 - (((a.val / 3 : ℕ) : ZMod 720) * k) * h3

/-- The other part sees only the class modulo `9`. -/
theorem stdAddChar_split_nine (ξ a : ZMod 720) :
    (stdAddChar (a * ξ) : ℂ) = stdAddChar (((a.val % 9 : ℕ) : ZMod 720) * (-80 * ξ)) * stdAddChar (a * (81 * ξ)) := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  have h2 : a = 9 * ((a.val / 9 : ℕ) : ZMod 720) + ((a.val % 9 : ℕ) : ZMod 720) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.div_add_mod a.val 9]
    push_cast; ring
  have h3 : (720 : ZMod 720) = 0 := ZMod.natCast_self 720
  linear_combination (-80 * ξ) * h2 - (((a.val / 9 : ℕ) : ZMod 720) * ξ) * h3

/-- One part modulo `9` in each class modulo `3`. -/
def choice (A : Finset (ZMod 720)) (c : Fin 3 → Fin 3) : Finset (ZMod 720) :=
  A.filter fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val

theorem sum_choice (A : Finset (ZMod 720)) (c : Fin 3 → Fin 3) (f : ZMod 720 → ℂ) :
    ∑ a ∈ choice A c, f a = ∑ s : Fin 3, ∑ a ∈ A with a.val % 9 = s.val + 3 * (c s).val, f a := by
  classical
  rw [← Finset.sum_fiberwise (choice A c) (fun a => (⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)) f]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  have h1 := s.isLt
  simp only [choice, Finset.mem_filter, and_assoc]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨h, rfl⟩; exact h
  · have h2 : (⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = s := Fin.ext (by dsimp; lia)
    exact ⟨by rw [h2]; have := congrArg Fin.val h2; dsimp at this; lia, h2⟩

theorem sum_thirds (A : Finset (ZMod 720)) (f : ZMod 720 → ℂ) :
    ∑ a ∈ A, f a = ∑ s : Fin 3, ∑ u : Fin 3, ∑ a ∈ A with a.val % 9 = s.val + 3 * u.val, f a := by
  classical
  rw [← Finset.sum_fiberwise A (fun a => (⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)) f]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_fiberwise _ (fun a : ZMod 720 => (⟨a.val % 9 / 3, by lia⟩ : Fin 3)) f]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  have h1 := s.isLt
  simp only [Finset.mem_filter, and_assoc, Fin.ext_iff]
  refine and_congr_right fun _ => ?_
  lia

/-- **First case.** -/
theorem isSpectralPair_choice_of_left {A B : Finset (ZMod 720)} (h : ZMod.IsSpectralPair A B)
    (hB : ∀ t < 3, (B.filter fun b => b.val % 3 = t).card = 20) {c : Fin 3 → Fin 3}
    (hc : (choice A c).card = 20)
    (h9 : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 3 ∣ (b - b').val →
      power A (9 * (80 / Nat.gcd (b - b').val 80)) = 0) {t : ℕ} (ht : t < 3) :
    ZMod.IsSpectralPair (choice A c) (B.filter fun b => b.val % 3 = t) := by
  classical
  refine ZMod.isSpectralPair_iff.2 ⟨by rw [hc, hB t ht], fun b hb b' hb' hne => ?_⟩
  obtain ⟨hb, hbt⟩ := Finset.mem_filter.1 hb
  obtain ⟨hb', hbt'⟩ := Finset.mem_filter.1 hb'
  have h3 : 3 ∣ (b - b').val := by
    have := (dvd_sub_iff 1 b b').2
    simp only [label, Equiv.Perm.one_apply] at this
    rw [this]; lia
  have h0 := h9 b hb b' hb' hne h3
  have h1 := h.sum_stdAddChar_sub_eq_zero hb hb' hne
  set ξ := b - b'
  set v : ℕ → ℂ := fun r => stdAddChar (((r % 3 : ℕ) : ZMod 720) * (-80 * ξ))
  have h4 : ∀ r < 9, ∑ a ∈ A with a.val % 9 = r, (stdAddChar (a * ξ) : ℂ) = v r * part A 9 r (81 * ξ) := by
    intro r _
    rw [part, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h6 := (Finset.mem_filter.1 ha).2
    rw [stdAddChar_split_three h3, show a.val % 3 = r % 3 by lia]
  have h5 : ∀ s u : Fin 3, ∑ a ∈ A with a.val % 9 = s.val + 3 * u.val, (stdAddChar (a * ξ) : ℂ) =
      ∑ a ∈ A with a.val % 9 = s.val + 3 * (c s).val, stdAddChar (a * ξ) := fun s u => by
    have h6 := s.isLt
    have h7 := u.isLt
    have h8 := (c s).isLt
    rw [h4 _ (by lia), h4 _ (by lia), part_nine_eq (gcd_mem_orders ξ) h0 (mem_freq_mul ξ)
      (by lia : s.val + 3 * u.val < 9) (by lia : s.val + 3 * (c s).val < 9) (by lia)]
    simp only [v, show (s.val + 3 * u.val) % 3 = (s.val + 3 * (c s).val) % 3 by lia]
  rw [sum_thirds] at h1
  simp only [h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [sum_choice]
  rw [← Finset.smul_sum, smul_eq_zero] at h1
  exact h1.resolve_left (by norm_num)

/-- **Second case.** -/
theorem isSpectralPair_choice_of_right {A B : Finset (ZMod 720)} (h : ZMod.IsSpectralPair A B)
    (hB : ∀ t < 3, (B.filter fun b => b.val % 3 = t).card = 20) {c : Fin 3 → Fin 3}
    (hc : (choice A c).card = 20)
    (h3 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → 9 ∣ (a - a').val →
      power B (3 * (80 / Nat.gcd (a - a').val 80)) = 0)
    (h9 : ∀ a ∈ A, ∀ a' ∈ A, ¬ 3 ∣ (a - a').val →
      power B (9 * (80 / Nat.gcd (a - a').val 80)) = 0) {t : ℕ} (ht : t < 3) :
    ZMod.IsSpectralPair (choice A c) (B.filter fun b => b.val % 3 = t) := by
  classical
  refine ZMod.IsSpectralPair.symm (ZMod.isSpectralPair_iff.2
    ⟨by rw [hc, hB t ht], fun a ha a' ha' hne => ?_⟩)
  obtain ⟨ha, hac⟩ := Finset.mem_filter.1 ha
  obtain ⟨ha', hac'⟩ := Finset.mem_filter.1 ha'
  have hd := dvd_sub_iff 1 a a'
  simp only [label, Equiv.Perm.one_apply, Fin.ext_iff] at hd
  have h1 := h.symm.sum_stdAddChar_sub_eq_zero ha ha' hne
  by_cases hs : 3 ∣ (a - a').val
  · have h90 : 9 ∣ (a - a').val := by
      rw [hd.1]
      have h4 : a.val % 3 = a'.val % 3 := by have := hd.2.1 hs; lia
      have h5 : (⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) =
        ⟨a'.val % 3, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext h4
      rw [h5] at hac
      lia
    have h0 := h3 a ha a' ha' hne h90
    set ξ := a - a'
    have h6 : 81 * ξ = ξ := by
      obtain ⟨k, hk⟩ := h90
      have h1 : ξ = 9 * (k : ZMod 720) := by
        rw [← ZMod.natCast_zmod_val ξ, hk]; push_cast; ring
      have h3 : (720 : ZMod 720) = 0 := ZMod.natCast_self 720
      rw [h1]; linear_combination (k : ZMod 720) * h3
    have h7 := mem_freq_mul ξ
    rw [h6] at h7
    have h8 : ∀ s : Fin 3, part B 3 s ξ = part B 3 t ξ := fun s =>
      part_three_eq (gcd_mem_orders ξ) h0 h7 s.isLt ht
    have h10 : ∑ b ∈ B, (stdAddChar (b * ξ) : ℂ) = ∑ s : Fin 3, part B 3 s ξ := by
      rw [← Finset.sum_fiberwise B (fun a => (⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3))]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ fun _ _ => rfl
      simp only [Fin.ext_iff]
    rw [h10, Finset.sum_congr rfl fun s _ => h8 s, Finset.sum_const, smul_eq_zero] at h1
    exact h1.resolve_left (by simp)
  · have h0 := h9 a ha a' ha' hs
    set ξ := a - a'
    have h4 : ∑ b ∈ B with b.val % 3 = t, (stdAddChar (b * ξ) : ℂ) =
        ∑ u : Fin 3, ∑ b ∈ B with b.val % 9 = t + 3 * u.val, stdAddChar (b * ξ) := by
      rw [← Finset.sum_fiberwise _ (fun a : ZMod 720 => (⟨a.val % 9 / 3, by lia⟩ : Fin 3))]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [Finset.mem_filter, and_assoc, Fin.ext_iff]
      refine and_congr_right fun _ => ?_
      have := u.isLt
      lia
    have h5 : ∀ u : Fin 3, ∑ b ∈ B with b.val % 9 = t + 3 * u.val, (stdAddChar (b * ξ) : ℂ) =
        stdAddChar ((t : ZMod 720) * (-80 * ξ)) * part B 9 t (81 * ξ) *
          (stdAddChar (-240 * ξ)) ^ u.val := fun u => by
      have h6 := u.isLt
      rw [← part_nine_eq (gcd_mem_orders ξ) h0 (mem_freq_mul ξ) (by lia : t + 3 * u.val < 9)
        (by lia : t < 9) (by lia), part, ← AddChar.map_nsmul_eq_pow, mul_right_comm,
        ← AddChar.map_add_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have h7 : ((t + 3 * u.val : ℕ) : ZMod 720) * (-80 * ξ) =
          (t : ZMod 720) * (-80 * ξ) + u.val • (-240 * ξ) := by
        rw [nsmul_eq_mul]; push_cast; ring
      rw [stdAddChar_split_nine, (Finset.mem_filter.1 hb).2, h7]
    have h6 : (stdAddChar (-240 * ξ) : ℂ) ≠ 1 := fun h6 => by
      rw [← AddChar.map_zero_eq_one (ψ := (stdAddChar : AddChar (ZMod 720) ℂ))] at h6
      have h7 := injective_stdAddChar h6
      refine hs ?_
      have h8 : ∀ ξ : ZMod 720, -240 * ξ = 0 → 3 ∣ ξ.val := by decide +kernel
      exact h8 ξ h7
    have h7 : (stdAddChar (-240 * ξ) : ℂ) ^ 3 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      have h3 : (720 : ZMod 720) = 0 := ZMod.natCast_self 720
      rw [show ((3 : ℕ) : ZMod 720) * (-240 * ξ) = 0 by push_cast; linear_combination -ξ * h3,
        AddChar.map_zero_eq_one]
    rw [h4, Finset.sum_congr rfl fun u _ => h5 u, ← Finset.mul_sum, mul_eq_zero]
    right
    rw [Fin.sum_univ_three]
    have h8 : ((stdAddChar (-240 * ξ) : ℂ) - 1) *
        (stdAddChar (-240 * ξ) ^ 0 + stdAddChar (-240 * ξ) ^ 1 + stdAddChar (-240 * ξ) ^ 2) = 0 := by
      linear_combination h7
    exact (mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 h6)

/-- **The tilings.** -/
theorem isTiling_of_choice {A B : Finset (ZMod 720)} (hA : A.card = 60) (hB : B.card = 60)
    (hc : ∀ c, (choice A c).card = 20)
    (h : ∀ c, ∀ t < 3, ZMod.IsSpectralPair (choice A c) (B.filter fun b => b.val % 3 = t)) :
    (∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C := by
  classical
  refine ⟨isTiling_of_forall_choice hA fun c => ⟨hc c, h c 0 (by norm_num)⟩, ?_⟩
  have h80dvd : 80 ∣ 720 := by norm_num
  obtain ⟨D, hD⟩ := hasCommonComplements_of_card_primeFactors_le_two primeFactors_80_le_two
    ((choice A 0).image fun β => ZMod.castHom h80dvd (ZMod 80) β * (invP (3 ^ 2) 80 : ZMod 80))
  have hBt : ∀ t < 3, (B.filter fun b => b.val % 3 = t).card = 20 := fun t ht => by
    rw [← (h 0 t ht).card_eq, hc]
  have hT : ∀ t < 3, Set.InjOn (ZMod.castHom h80dvd (ZMod 80)) (B.filter fun b => b.val % 3 = t) ∧
      IsTiling ((B.filter fun b => b.val % 3 = t).image (ZMod.castHom h80dvd (ZMod 80))) D :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := image_mod80_spectral (h 0 t ht).symm (hBt t ht)
      exact ⟨h1, hD _ ((Finset.card_pos.1 (by rw [hBt t ht]; norm_num)).image _) h2⟩
  have hD_card : D.card = 4 := by
    have h0 := (hT 0 (by norm_num)).2.card_mul_card
    rw [Finset.card_image_of_injOn (hT 0 (by norm_num)).1, hBt 0 (by norm_num)] at h0
    lia
  let S3 : Finset (ZMod 9) := {0, 3, 6}
  refine ⟨Finset.univ.filter fun t => ZMod.castHom h80dvd (ZMod 80) t ∈ D ∧
    ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t ∈ S3, isTiling_of_card_of_inj ?_ ?_⟩
  · rw [card_filter_mod9_mod80, show S3.card = 3 by decide, hD_card, hB]
  intro b hb b' hb' t ht t' ht' heq
  obtain ⟨ht, ht3⟩ := (Finset.mem_filter.1 ht).2
  obtain ⟨ht', ht3'⟩ := (Finset.mem_filter.1 ht').2
  have h93 : ∀ x : ZMod 720, ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) x ∈ S3 → x.val % 3 = 0 := by
    decide +kernel
  have hm : b.val % 3 = b'.val % 3 := by
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_add, ZMod.val_add] at h1
    have h2 := h93 t ht3
    have h3 := h93 t' ht3'
    lia
  have hlt : b'.val % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨h1, h2⟩ := hT _ hlt
  have hb1 := (Finset.mem_filter (p := fun b : ZMod 720 => b.val % 3 = b'.val % 3)).2 ⟨hb, hm⟩
  have hb2 := (Finset.mem_filter (p := fun b : ZMod 720 => b.val % 3 = b'.val % 3)).2 ⟨hb', rfl⟩
  have h3 := (isTiling_iff_existsUnique.1 h2 (ZMod.castHom h80dvd (ZMod 80) (b + t))).unique
    (y₁ := (ZMod.castHom h80dvd (ZMod 80) b, ZMod.castHom h80dvd (ZMod 80) t))
    (y₂ := (ZMod.castHom h80dvd (ZMod 80) b', ZMod.castHom h80dvd (ZMod 80) t'))
    ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb1, ht⟩, (map_add _ b t).symm⟩
    ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb2, ht'⟩, by rw [heq, map_add]⟩
  exact h1 hb1 hb2 (congrArg Prod.fst h3)

end ClassPairs

end TilingCanons
