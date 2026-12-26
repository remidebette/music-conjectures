module

public import MusicConjectures.Chords.BCICyclicStepAddTwo
public import MusicConjectures.Chords.BCIPrimeSucc
public import KnownResults.Combinatorics.Additive.SelfConjugatePrime

/-!
# BCI for 195 notes, with no hypothesis

195 = 13 · 15 is a product `ℓ (ℓ + 2)`, where neither `ℓ + 1 = 14` nor `ℓ + 2 = 15` is a power of a
prime. So the first step of the chain holds for a group that keeps a partition (`blockStep_addTwo`,
`BCICyclicStepAddTwo.lean`). A primitive group would come from a difference set, and there are only
the trivial ones (`onlyTrivialDifferenceSets_195`): another one, or its complement, would have 97
notes. Modulo 7, the numbers of its notes in the classes modulo 65 would all be 3, because
`7 ^ 6 = -1` modulo 65 (`ZMod.dvd_of_dvd_correlations`). There are only three notes in a class, so
the chord would have all the 195 notes. The other steps are on fewer points and come from Sylow's
theorem.

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, section 8.
-/

@[expose] public section

open Finset

namespace OrbitCover.TwicePrime

/-- The note that is `j` modulo 65 and `i` modulo 3. -/
def note195 (j : ZMod 65) (i : ZMod 3) : ZMod 195 := ((66 * j.val + 130 * i.val : ℕ) : ZMod 195)

theorem note195_eq (j : ZMod 65) (i : ZMod 3) : note195 j i = note195 j 0 + note195 0 i := by
  simp [note195]

theorem note195_add (j d : ZMod 65) (i c : ZMod 3) :
    note195 (j + d) (i + c) = note195 j i + note195 d c := by
  have h1 : ∀ j d : ZMod 65, note195 (j + d) 0 = note195 j 0 + note195 d 0 := by decide +kernel
  have h2 : ∀ i c : ZMod 3, note195 0 (i + c) = note195 0 i + note195 0 c := by decide +kernel
  rw [note195_eq (j + d), h1, h2, note195_eq j i, note195_eq d c]
  ring

theorem sum_note195 (g : ZMod 195 → ℤ) : ∑ y, g y = ∑ j, ∑ i, g (note195 j i) := by
  have h1 : ∀ y : ZMod 195, note195 (y.val : ZMod 65) (y.val : ZMod 3) = y := by decide +kernel
  have h2 : Function.Bijective fun x : ZMod 65 × ZMod 3 => note195 x.1 x.2 :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ⟨(_, _), h1 y⟩, by
      simp [ZMod.card]⟩
  rw [← h2.sum_comp, Fintype.sum_prod_type]

/-- **195 notes.** -/
theorem onlyTrivialDifferenceSets_195 : OnlyTrivialDifferenceSets 195 := by
  refine onlyTrivialDifferenceSets_of_half fun A l hl hA => ?_
  have h1 := card_mul_card_of_diffCount_eq hl
  have h2 : A.card ≤ 1 ∨ A.card = 97 ∧ l = 48 := by
    generalize A.card = k at *
    have : k ≤ 97 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right fun ⟨hk, hl48⟩ => ?_
  -- the number of notes in each class modulo 65
  set E : ZMod 65 → ℤ := fun j => ∑ i, ind A (note195 j i) with hE
  have hsum : ∑ j, E j = 97 := by rw [← sum_note195, sum_ind, hk]; norm_num
  have hcorr : ∀ d, ∑ j, E (j + d) * E j = if d = 0 then 193 else 144 := by
    intro d
    have h3 : ∀ j, E (j + d) * E j =
        ∑ c, ∑ i, ind A (note195 j i + note195 d c) * ind A (note195 j i) := by
      intro j
      rw [Finset.sum_comm, hE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      exact congrArg (· * _) ((Equiv.sum_comp (Equiv.addLeft i) fun x =>
        ind A (note195 (j + d) x)).symm.trans
          (Finset.sum_congr rfl fun c _ => by rw [Equiv.coe_addLeft, note195_add]))
    have h4 : ∀ c, (diffCount A (note195 d c) : ℤ) = if d = 0 ∧ c = 0 then 97 else 48 := by
      intro c
      have h5 : ∀ d c, note195 d c = 0 → d = 0 ∧ c = 0 := by decide +kernel
      split_ifs with h
      · rw [h.1, h.2, show note195 0 0 = 0 by decide, diffCount_zero, hk]; norm_num
      · rw [hl _ fun h6 => h (h5 d c h6), hl48]; norm_num
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_comm, Finset.sum_congr rfl fun c _ =>
      ((sum_note195 fun y => ind A (y + note195 d c) * ind A y).symm.trans
        (sum_ind_mul A _)).trans (h4 c)]
    by_cases hd : d = 0
    · simp only [hd, true_and]; decide
    · simp only [hd, false_and]; decide
  -- modulo 7
  have h7 : ∀ j, (7 : ℤ) ∣ E j - 3 := by
    refine ZMod.dvd_of_dvd_correlations (p := 7) (j := 6) (f := fun j => E j - 3) (by norm_num)
      (by norm_num) (by decide) fun d => ?_
    have h3 : ∑ j, E (j + d) = 97 := (Equiv.sum_comp (Equiv.addRight d) E).trans hsum
    have h4 : ∑ j, (E (j + d) - 3) * (E j - 3) = (if d = 0 then 193 else 144) + 3 := by
      have h5 : ∀ j, (E (j + d) - 3) * (E j - 3) =
          E (j + d) * E j - 3 * E (j + d) - 3 * E j + 9 := fun j => by ring
      simp_rw [h5, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, hsum,
        hcorr]
      simp [ZMod.card]
      ring
    rw [h4]
    split_ifs <;> norm_num
  have h3 : ∀ j, E j = 3 := by
    intro j
    have h4 : 0 ≤ E j ∧ E j ≤ 3 := by
      have h5 : ∀ y, 0 ≤ ind A y ∧ ind A y ≤ 1 := fun y => by
        simp only [ind]; split_ifs <;> norm_num
      refine ⟨Finset.sum_nonneg fun i _ => (h5 _).1, ?_⟩
      exact (Finset.sum_le_sum fun i _ => (h5 (note195 j i)).2).trans (by simp [ZMod.card])
    have := h7 j
    omega
  simp [h3, ZMod.card] at hsum

end OrbitCover.TwicePrime

namespace OrbitCover.Squarefree

open TwicePrime

theorem hasTwoPrimes_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) :
    HasTwoPrimes (q * r) := ⟨q, r, hq, hr, hqr, dvd_mul_right q r, dvd_mul_left r q⟩

/-- **195 notes.** -/
theorem isBCI_195 : IsBCI 195 := by
  refine isBCI_of_blockStep (ℓ := 13) (m := 15) (by norm_num) (by norm_num) (by norm_num)
    (fun q hq hqd => ?_)
    (blockStep_addTwo (ℓ := 13) (by norm_num) (by norm_num)
      (hasTwoPrimes_mul (q := 2) (r := 7) (by norm_num) (by norm_num) (by norm_num))
      (hasTwoPrimes_mul (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num)))
    (by norm_num) ?_ onlyTrivialDifferenceSets_195 fun d hd => ?_
  · rcases (Nat.Prime.dvd_mul hq).1 (show q ∣ 3 * 5 from hqd) with h | h
    · exact (Nat.le_of_dvd (by norm_num) h).trans_lt (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) h).trans_lt (by norm_num)
  · rw [show 195 = 13 * (3 * 5) by norm_num, Nat.squarefree_mul (by norm_num),
      Nat.squarefree_mul (by norm_num)]
    exact ⟨(by norm_num : Nat.Prime 13).squarefree, Nat.prime_three.squarefree,
      Nat.prime_five.squarefree⟩
  · have hd' : d ∈ Nat.divisors 15 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide +kernel] at hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl | rfl | rfl
    · exact cyclicStep_prime_pow Nat.prime_two 0
    · simpa using cyclicStep_prime_pow Nat.prime_three 1
    · simpa using cyclicStep_prime_pow Nat.prime_five 1
    · exact cyclicStep_mul_of_lt (ℓ := 5) (e := 3) Nat.prime_five (by norm_num)

end OrbitCover.Squarefree
