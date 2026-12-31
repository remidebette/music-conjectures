module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneDigit
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq

/-!
# Erasing one binary place, from 720 to 360 pulses

Let `(A, B)` be a spectral pair on `720 = 16 · 45` pulses. If no difference of `A` is `2` modulo `4`, or if
none is odd, one binary digit of the residues of `A` modulo `16` says nothing: drop it, and drop the digit of
the residues of `B` that goes with it. The pair left is a spectral pair on `8 · 45 = 360` pulses, where the
sets with one spectrum have a common complement. So `A` and `B` both tile
(`TilingCanons.isTiling_of_binary_place`).

**The reason.** For two onsets of `A`, sort the onsets `b` of `B` by the value `t` modulo `16` of the product
of the two differences. Orthogonality for all the odd twists says that the sums over the values `t` and
`t + 8` are equal (`TilingCanons.BinaryPlace.sum_eq_zero`). After the digits are dropped, the product modulo
`8` is a function of `t` that changes by `4` when `t` changes by `8`: a finite check
(`TilingCanons.BinaryPlace.drop_spec`).
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow Digits

namespace BinaryPlace

/-- Sum of the odd characters of `ℤ/16`. -/
theorem sum_odd (x : ZMod 16) : ∑ k ∈ Finset.range 8, (stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * x) : ℂ) =
    if x = 0 then 8 else if x = 8 then -8 else 0 := by
  have h1 : ∀ k : ℕ, (stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * x) : ℂ) =
      stdAddChar x * stdAddChar (2 * x) ^ k := fun k => by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 1
    rw [nsmul_eq_mul]; push_cast; ring
  simp only [h1, ← Finset.mul_sum]
  have h8 : (stdAddChar (8 : ZMod 16) : ℂ) = -1 := by
    have h2 : (stdAddChar (8 : ZMod 16) : ℂ) ^ 2 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show 2 • (8 : ZMod 16) = 0 by decide, AddChar.map_zero_eq_one]
    refine (mul_self_eq_one_iff.1 (by rw [← sq]; exact h2)).resolve_left fun h => ?_
    rw [← AddChar.map_zero_eq_one (ψ := (stdAddChar : AddChar (ZMod 16) ℂ))] at h
    exact absurd (injective_stdAddChar h) (by decide)
  by_cases hx : 2 * x = 0
  · have h3 : ∀ x : ZMod 16, 2 * x = 0 → x = 0 ∨ x = 8 := by decide
    rw [hx, AddChar.map_zero_eq_one]
    rcases h3 x hx with rfl | rfl
    · simp
    · rw [h8]; simp [show (8 : ZMod 16) ≠ 0 by decide]
  · have h4 : (stdAddChar (2 * x) : ℂ) ≠ 1 := fun h => by
      rw [← AddChar.map_zero_eq_one (ψ := (stdAddChar : AddChar (ZMod 16) ℂ))] at h
      exact hx (injective_stdAddChar h)
    have h5 : (stdAddChar (2 * x) : ℂ) ^ 8 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show ∀ x : ZMod 16, 8 • (2 * x) = 0 by decide,
        AddChar.map_zero_eq_one]
    have h6 : ∑ k ∈ Finset.range 8, (stdAddChar (2 * x) : ℂ) ^ k = 0 := by
      rw [geom_sum_eq h4, h5, sub_self, zero_div]
    have h7 : x ≠ 0 := by rintro rfl; exact hx (mul_zero _)
    have h9 : x ≠ 8 := by rintro rfl; exact hx (by decide)
    rw [h6, mul_zero, ite_eq_right h7, ite_eq_right h9]

/-- **Sums over the values `t` and `t + 8` are equal**, so a function that changes sign between them
gives the sum zero. -/
theorem sum_eq_zero {κ : Type*} {B : Finset κ} {f : κ → ℂ} {s : κ → ZMod 16} {h : κ → ZMod 8}
    (hR : ∀ u : ℕ, ¬ 2 ∣ u → ∑ b ∈ B, stdAddChar ((u : ZMod 16) * s b) * f b = 0)
    (h0 : ∀ b ∈ B, ∀ b' ∈ B, s b' = s b → h b' = h b)
    (h8 : ∀ b ∈ B, ∀ b' ∈ B, s b' = s b + 8 → h b' = h b + 4) :
    ∑ b ∈ B, stdAddChar (h b) * f b = 0 := by
  classical
  have h4 : ∀ x : ZMod 8, (stdAddChar (x + 4) : ℂ) = -stdAddChar x := fun x => by
    have h2 : (stdAddChar (4 : ZMod 8) : ℂ) ^ 2 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, show 2 • (4 : ZMod 8) = 0 by decide, AddChar.map_zero_eq_one]
    have h3 : (stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
      refine (mul_self_eq_one_iff.1 (by rw [← sq]; exact h2)).resolve_left fun h => ?_
      rw [← AddChar.map_zero_eq_one (ψ := (stdAddChar : AddChar (ZMod 8) ℂ))] at h
      exact absurd (injective_stdAddChar h) (by decide)
    rw [AddChar.map_add_eq_mul, h3, mul_neg_one]
  -- the sums over the values
  have hT : ∀ t, ∑ b ∈ B with s b = t, f b = ∑ b ∈ B with s b = t + 8, f b := fun t => by
    have h1 : ∑ k ∈ Finset.range 8, stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * -t) *
        ∑ b ∈ B, stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * s b) * f b = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hR _ (by lia), mul_zero]
    simp only [Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ b ∈ B, ∑ k ∈ Finset.range 8, stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * -t) *
        (stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * s b) * f b) =
        8 * ((if s b = t then f b else 0) - if s b = t + 8 then f b else 0) := fun b _ => by
      have h3 := sum_odd (s b - t)
      have h5 : ∀ k : ℕ, stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * -t) *
          (stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * s b) * f b) =
          stdAddChar (((2 * k + 1 : ℕ) : ZMod 16) * (s b - t)) * f b := fun k => by
        rw [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
      simp only [h5]
      rw [← Finset.sum_mul, h3]
      have h9 : s b - t = 0 ↔ s b = t := sub_eq_zero
      have h10 : s b - t = 8 ↔ s b = t + 8 := by rw [sub_eq_iff_eq_add, add_comm]
      simp only [h9, h10]
      have h6 : t ≠ t + 8 := fun h => absurd (left_eq_add.1 h) (by decide)
      split_ifs with h7 h8 h8
      · exact absurd (h7.symm.trans h8) h6
      · ring
      · ring
      · ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  set g : ZMod 16 → ℂ := fun t => ∑ b ∈ B with s b = t, stdAddChar (h b) * f b
  have hg : ∀ t, g (t + 8) = -g t := fun t => by
    by_cases hn : ∃ b ∈ B, s b = t
    · obtain ⟨b₀, hb₀, rfl⟩ := hn
      have h1 : g (s b₀) = stdAddChar (h b₀) * ∑ b ∈ B with s b = s b₀, f b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [h0 b₀ hb₀ b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2]
      have h2 : g (s b₀ + 8) = stdAddChar (h b₀ + 4) * ∑ b ∈ B with s b = s b₀ + 8, f b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [h8 b₀ hb₀ b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2]
      rw [h1, h2, h4, ← hT, neg_mul]
    · have h1 : (B.filter fun b => s b = t) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun b hb hs => hn ⟨b, hb, hs⟩
      by_cases hn' : ∃ b ∈ B, s b = t + 8
      · obtain ⟨b₀, hb₀, hb1⟩ := hn'
        have h2 : g (t + 8) = stdAddChar (h b₀) * ∑ b ∈ B with s b = t + 8, f b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [h0 b₀ hb₀ b (Finset.mem_filter.1 hb).1 ((Finset.mem_filter.1 hb).2.trans hb1.symm)]
        rw [h2, ← hT, h1]
        simp only [g, h1]
        simp
      · have h2 : (B.filter fun b => s b = t + 8) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun b hb hs => hn' ⟨b, hb, hs⟩
        simp only [g, h1, h2]
        simp
  have h1 : ∑ b ∈ B, stdAddChar (h b) * f b = ∑ t, g t := (Finset.sum_fiberwise B s _).symm
  have h2 : ∑ t, g t = -∑ t, g t := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (8 : ZMod 16)) g]
    simp only [Equiv.coe_addRight, hg, Finset.sum_neg_distrib]
  rw [h1]
  linear_combination (1 / 2 : ℂ) * h2

/-- Drops the digit of place `0` (`first`) or `1` of a residue modulo `16`. -/
def dropRow (first : Bool) (z : ZMod 16) : ZMod 8 :=
  if first then ((z.val / 2 : ℕ) : ZMod 8) else ((z.val % 2 + 2 * (z.val / 4) : ℕ) : ZMod 8)

/-- Drops the digit of place `3` (`first`) or `2`. -/
def dropCol (first : Bool) (w : ZMod 16) : ZMod 8 :=
  if first then ((w.val % 8 : ℕ) : ZMod 8) else ((w.val % 4 + 4 * (w.val / 8) : ℕ) : ZMod 8)

/-- The differences that do not occur: odd, or `2` modulo `4`. -/
def Allowed (first : Bool) (t : ℕ) : Prop := if first then t % 2 = 0 else t % 4 ≠ 2

instance (first : Bool) (t : ℕ) : Decidable (Allowed first t) := by unfold Allowed; infer_instance

/-- **The finite check.** -/
theorem drop_spec : ∀ (first : Bool) (z z' : ZMod 16), Allowed first (z - z').val → ∀ c c' : ZMod 16,
    ((z - z') * c' = (z - z') * c →
      (dropRow first z - dropRow first z') * dropCol first c' =
        (dropRow first z - dropRow first z') * dropCol first c) ∧
    ((z - z') * c' = (z - z') * c + 8 →
      (dropRow first z - dropRow first z') * dropCol first c' =
        (dropRow first z - dropRow first z') * dropCol first c + 4) := by
  decide +kernel

theorem mul_four_of_odd {u : ℕ} (hu : ¬ 2 ∣ u) : (u : ZMod 8) * 4 = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by lia⟩
  have h : (8 : ZMod 8) = 0 := ZMod.natCast_self 8
  push_cast
  linear_combination (k : ZMod 8) * h

/-- **The pair left is orthogonal.** -/
theorem rowOrth_drop {ι κ : Type*} {A : Finset ι} {B : Finset κ} {x : ι → ZMod 45} {y : κ → ZMod 45}
    {z : ι → ZMod (2 ^ 4)} {w : κ → ZMod (2 ^ 4)} (hrow : RowOrth A B x y 4 z w) {first : Bool}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Allowed first (z a - z a').val) (z₀ w₀ : ZMod (2 ^ 4)) :
    RowOrth (p := 2) A B x y 3 (fun a => dropRow first z₀ - dropRow first (z₀ - z a))
      fun b => dropCol first w₀ - dropCol first (w₀ - w b) := by
  intro u hu a ha a' ha' haa
  have h1 := drop_spec first (z₀ - z a') (z₀ - z a)
    (by rw [show z₀ - z a' - (z₀ - z a) = z a - z a' by ring]; exact hA a ha a' ha')
  have h2 : ∀ c : ZMod (2 ^ 4), (z₀ - z a' - (z₀ - z a)) * (w₀ - c) =
      (z a - z a') * w₀ - (z a - z a') * c := fun c => by ring
  refine sum_eq_zero (s := fun b => (z a - z a') * w b) (fun u hu => ?_) (fun b _ b' _ h => ?_)
    fun b _ b' _ h => ?_
  · rw [← hrow u hu a ha a' ha' haa]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc]
  · have h3 := (h1 (w₀ - w b) (w₀ - w b')).1 (by rw [h2, h2, h])
    linear_combination -(u : ZMod 8) * h3
  · have h3 := (h1 (w₀ - w b) (w₀ - w b')).2 (by
      have h16 : (16 : ZMod (2 ^ 4)) = 0 := ZMod.natCast_self 16
      rw [h2, h2, h]; linear_combination -h16)
    have h8 : (8 : ZMod (2 ^ 3)) = 0 := ZMod.natCast_self 8
    linear_combination -(u : ZMod 8) * h3 - mul_four_of_odd hu + h8 * (-1 : ZMod 8)

end BinaryPlace

open BinaryPlace

/-- **A binary place that no difference uses.** On 720 pulses, let `A` have a spectrum `B`. If no
difference of `A` is odd, or if none is `2` modulo `4`, both sets tile. -/
theorem isTiling_of_binary_place {A B : Finset (ZMod (2 ^ 4 * 45))} (h : ZMod.IsSpectralPair A B)
    (hA0 : A.Nonempty) (first : Bool)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Allowed first (a - a').val) :
    (∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpb : Nat.Coprime 2 45 := by norm_num
  have hrow := (rowOrth_of_isSpectralPair (e := 4) hpb h).1
  have hA0' : A.card ≠ 0 := (Finset.card_pos.2 hA0).ne'
  have hB0 : B.card ≠ 0 := h.card_eq ▸ hA0'
  have h360 : HasCommonComplements (2 ^ 3 * 45) := HasCommonComplements.of_eq
    (hasCommonComplements_pow_two_mul_prime_mul_prime_sq (a := 3) Nat.prime_five Nat.prime_three
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  set z := modP (2 ^ 4) 45
  set x := modB (2 ^ 4) 45
  set w : ZMod (2 ^ 4 * 45) → ZMod (2 ^ 4) := fun t =>
    modP (2 ^ 4) 45 t * (invB 2 4 45 : ZMod (2 ^ 4))
  set y : ZMod (2 ^ 4 * 45) → ZMod 45 := fun t => modB (2 ^ 4) 45 t * (invP (2 ^ 4) 45 : ZMod 45)
  have hA' : ∀ a ∈ A, ∀ a' ∈ A, Allowed first (z a - z a').val := fun a ha a' ha' => by
    have h1 := hA a ha a' ha'
    have h2 : (z a - z a').val = (a - a').val % 16 := by
      rw [← map_sub]
      conv_lhs => rw [← ZMod.natCast_zmod_val (a - a'), map_natCast]
      exact ZMod.val_natCast 16 _
    unfold Allowed at h1 ⊢
    rw [h2]
    split_ifs at h1 ⊢ <;> lia
  choose F hF1 hF2 using fun t => exists_modP_modB (m := 3) hpb (dropRow first (z t)) (x t)
  choose G hG1 hG2 using exists_dual (m := 3) hpb (fun β => dropCol first (w β)) y
  have hcode : ∀ g g', Set.InjOn (fun a => F g - F (g - a)) A ∧
      Set.InjOn (fun b => G g' - G (g' - b)) B ∧ ZMod.IsSpectralPair
        (A.image fun a => F g - F (g - a)) (B.image fun b => G g' - G (g' - b)) := fun g g' => by
    refine isSpectralPair_image_of_rowOrth hpb h.card_eq hB0
      (rowOrth_drop hrow hA' (z g) (w g')) (fun a _ a' _ => ?_) fun b => ?_
    · simp only [map_sub, hF1, hF2]
      exact ⟨trivial, by ring⟩
    · simp only [map_sub, sub_mul, hG1, hG2]
      refine ⟨?_, ?_⟩
      · simp only [w, map_sub, sub_mul]
      · simp only [y, map_sub, sub_mul]; ring
  constructor
  · obtain ⟨T, hT⟩ := h360 (B.image fun b => G 0 - G (0 - b))
    exact ⟨_, isTiling_filter_of_sub fun g => ⟨(hcode g 0).1, hT _ (hA0.image _) (hcode g 0).2.2⟩⟩
  · obtain ⟨T, hT⟩ := h360 (A.image fun a => F 0 - F (0 - a))
    exact ⟨_, isTiling_filter_of_sub fun g => ⟨(hcode 0 g).2.1,
      hT _ ((Finset.card_pos.1 (Nat.pos_of_ne_zero hB0)).image _) (hcode 0 g).2.2.symm⟩⟩

end TilingCanons
