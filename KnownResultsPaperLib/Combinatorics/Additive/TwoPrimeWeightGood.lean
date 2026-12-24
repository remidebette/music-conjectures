module

public import KnownResultsPaperLib.Combinatorics.Additive.TwoPrimeWeightDigit

/-!
# A set with a weight has the divisors of a tile

For two primes `p` and `q`, a set with a weight on a cycle of `p ^ K * q ^ H` pulses is good
(`IsWeight.good`): its size is the product of a prime `p` or `q` for each level, the divisors at
two levels multiply, and every divisor comes from a level.

The proof is an induction on `K + H`. Either a digit is determined and can be deleted, or the
transform vanishes off the multiples of `p` (or of `q`) and the slices are shorter; the case left
is that of `exists_determined`.

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, Theorem 1.2 and its proof in section 7.
-/

@[expose] public section

namespace TilingCanons.TwoPrime

variable {p q K H : ℕ} {S : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℝ}

/-- A cycle of `q ^ H` pulses. -/
theorem IsWeight.good_zero_left (hp : 0 < p) (hq : 1 < q) (h : IsWeight p q 0 H S f) :
    Good p q 0 H S := by
  have hL : levL p q 0 S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
    have := (mem_levL.1 hi).1
    lia
  have hq0 : 0 < q := by lia
  have h1 := h.card_le_digits (I := ∅) (J := levR p q H S) hp hq0 (by simp)
    (fun j hj => (mem_levR.1 hj).1) fun i hi j hj hij hf => by
      obtain rfl : i = 0 := by lia
      exact Or.inr (mem_levR.2 ⟨by lia, h.div 0 le_rfl j hj hij hf⟩)
  have h2 := Nat.le_of_dvd (h.nonempty hp hq0).card_pos (pow_levR_dvd (p := p) (H := H) hq0)
  refine ⟨?_, by simp [hL], fun i hi j hj hij hd => ?_⟩
  · rw [hL]
    simp only [Finset.card_empty, pow_zero, one_mul] at h1 ⊢
    exact le_antisymm h1 h2
  · obtain rfl : i = 0 := by lia
    exact Or.inr (mem_levR.2 ⟨by lia, hd⟩)

/-- When the transform vanishes at the units and not everywhere off `p`, `Φ_q` divides the mask. -/
theorem IsWeight.div_zero_one (hq : 1 < q) (h : IsWeight p q K H S f) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (h00 : tr p q K H f 0 0 = 0) (hrow : ∃ b ≤ H, tr p q K H f 0 b ≠ 0) : Div p q S 0 1 := by
  by_contra hno
  have h01 : f 0 1 = 0 := by
    by_contra h1
    exact hno (h.div 0 (Nat.zero_le K) 1 hH (by lia) h1)
  have hn := row_nonneg h hK
  have h1 := avg_nonneg hq hn (Nat.zero_le H)
  rw [tr_zero_left hK, tr1_of_lt hH, pow_zero, one_mul, zero_add, h01, zero_sub, sub_neg_eq_add]
    at h00
  have h2 : avg q (fun j => f 0 j - f 1 j) 0 = 0 := by
    have := h.nonneg 1 1
    linarith
  obtain ⟨b, hb, h3⟩ := hrow
  rw [tr_zero_left hK] at h3
  exact h3 (tr1_eq_zero_of_avg hq hn h2 (Nat.zero_le b) hb)

/-- Two points that differ modulo `p` and modulo `q`, when no class modulo `p` or modulo `q`
contains the whole set. -/
theorem exists_unit_difference (h1 : ¬ Determined q 0 S) (h2 : ¬ Determined p 0 (swap S)) :
    ∃ s ∈ S, ∃ s' ∈ S, ¬ s.1 ≡ s'.1 [MOD p] ∧ ¬ s.2 ≡ s'.2 [MOD q] := by
  unfold Determined at h1 h2
  push Not at h1 h2
  obtain ⟨t, ht, t', ht', -, h1⟩ := h1
  obtain ⟨s, hs, s', hs', -, h2⟩ := h2
  rw [zero_add, pow_one] at h1 h2
  rw [mem_swap] at hs hs'
  by_contra hcon
  push Not at hcon
  have h3 := hcon _ hs _ hs' h2
  obtain ⟨u, hu, h4⟩ : ∃ u ∈ S, ¬ s.1 ≡ u.2 [MOD q] := by
    by_cases h5 : s.1 ≡ t.2 [MOD q]
    · exact ⟨t', ht', fun h6 => h1 (h5.symm.trans h6)⟩
    · exact ⟨t, ht, h5⟩
  have h5 : s.2 ≡ u.1 [MOD p] := by
    by_contra h6
    exact h4 (hcon _ hs _ hu h6)
  have h6 : s'.2 ≡ u.1 [MOD p] := by
    by_contra h7
    exact h4 (h3.trans (hcon _ hs' _ hu h7))
  exact h2 (h5.trans h6.symm)

/-- **A set with a weight is good** (Fan, Kiss, Theorem 1.2). -/
theorem IsWeight.good (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : IsWeight p q K H S f) :
    Good p q K H S := by
  obtain ⟨n, hn⟩ : ∃ n, K + H = n := ⟨_, rfl⟩
  induction n generalizing K H S f with
  | zero =>
    obtain rfl : K = 0 := by lia
    exact h.good_zero_left hp.pos hq.one_lt
  | succ n ih =>
    have hS := h.nonempty hp.pos hq.pos
    have hS' : (TwoPrime.swap S).Nonempty := by
      rw [← Finset.card_pos, card_swap]
      exact hS.card_pos
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact h.good_zero_left hp.pos hq.one_lt
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · simpa using (h.swap.good_zero_left hq.pos hp.one_lt).swap
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    obtain ⟨H, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at *
    -- a determined digit is deleted
    have hdelR : ∀ u ≤ H, Determined q u S → Good p q (K + 1) (H + 1) S := fun u hu hdet =>
      good_of_del hq.one_lt hS hu hdet (ih (h.del hq.one_lt hS hu hdet) (by lia))
    have hdelL : Determined p 0 (TwoPrime.swap S) → Good p q (K + 1) (H + 1) S := fun hdet => by
      have h1 := (h.swap.del hp.one_lt hS' (Nat.zero_le K) hdet).swap
      have h2 := (ih h1 (by lia)).swap
      rw [swap_swap] at h2
      simpa using (good_of_del hp.one_lt hS' (Nat.zero_le K) hdet h2).swap
    by_cases h1 : Determined q 0 S
    · exact hdelR 0 (Nat.zero_le H) h1
    by_cases h2 : Determined p 0 (TwoPrime.swap S)
    · exact hdelL h2
    -- the transform vanishes at the units
    have h00 : tr p q (K + 1) (H + 1) f 0 0 = 0 := by
      obtain ⟨s, hs, s', hs', h3, h4⟩ := exists_unit_difference h1 h2
      have h5 := h.tr_eq_zero hs hs' fun he => h3 (he ▸ rfl)
      rwa [agree_eq (a := 0) hK (by simp [Nat.modEq_one]) (by simpa using h3),
        agree_eq (a := 0) hH (by simp [Nat.modEq_one]) (by simpa using h4)] at h5
    -- the slices
    by_cases hrow : ∀ b ≤ H + 1, tr p q (K + 1) (H + 1) f 0 b = 0
    · exact good_of_slices hp hq hpq.ne h hrow fun c hc =>
        ih (h.slice hp.pos hq.one_lt hrow hc) (by lia)
    by_cases hcol : ∀ a ≤ K + 1, tr p q (K + 1) (H + 1) f a 0 = 0
    · have hcol' : ∀ a ≤ K + 1, tr q p (H + 1) (K + 1) (fun j i => f i j) 0 a = 0 :=
        fun a ha => by rw [← tr_swap, hcol a ha]
      have h3 := good_of_slices hq hp hpq.ne' h.swap hcol' fun c hc => by
        simpa using (ih (h.swap.slice hq.pos hp.one_lt hcol' hc).swap (by lia)).swap
      simpa using h3.swap
    push Not at hrow hcol
    have h01 := h.div_zero_one hq.one_lt hK hH h00 hrow
    have h10 : Div p q S 1 0 := div_swap.1 (h.swap.div_zero_one hp.one_lt hH hK
      (by rw [← tr_swap, h00]) (by
        obtain ⟨a, ha, h3⟩ := hcol
        exact ⟨a, ha, by rwa [← tr_swap]⟩))
    obtain ⟨u, hu, hdet⟩ := exists_determined hp hq hpq h (mem_levL.2 ⟨by lia, h10⟩)
      (mem_levR.2 ⟨by lia, h01⟩) hrow hcol
    exact hdelR u (by lia) hdet

end TilingCanons.TwoPrime
