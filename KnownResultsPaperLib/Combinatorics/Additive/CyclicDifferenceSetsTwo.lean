module

public import KnownResultsPaperLib.Combinatorics.Additive.CyclicDifferenceSets
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Cyclic difference sets on 210, 220, 231, 260, 273 and 286 notes

This continues `CyclicDifferenceSets.lean`: a difference set on `n` notes is a chord
in which each nonzero interval occurs the same number `l` of times.

* On 210, 220, 231, 260 and 286 notes the only ones are trivial: at most one note, or at least
  `n - 1` (`onlyTrivialDifferenceSets_220`, …).
* On 273 notes there are others, with 17 notes (and their complements, with 256): the lines of the
  projective plane over the field with 16 elements (J. Singer, *A theorem in finite projective
  geometry and some applications to number theory*, Trans. Amer. Math. Soc. 43 (1938), 377–385).
  They are all affine images `x ↦ t x + h` of one of them (`exists_affine_singer273`).

The numbers `k` of notes left by `k (k - 1) = l (n - 1)` are excluded by the numbers of notes in the
classes modulo a divisor of `n`, with a self-conjugate prime (220, 260, 231 with 70 and 115 notes),
or by a multiplier (286, 273, 231 with 46 notes). The cases of 70 notes among 231 and
of 77 among 210 use a self-conjugate prime that also divides the number of classes, through moments
(`not_isDifferenceSet_of_seven`).

The proofs are our own. The notion `Finset.IsDifferenceSet` is PaperLib's (AI-written and
agent-reviewed).
-/

@[expose] public section

open Finset

namespace ZMod

/-! ### 220 and 260 notes: a self-conjugate prime -/

/-- **220 notes.** -/
theorem onlyTrivialDifferenceSets_220 : OnlyTrivialDifferenceSets 220 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 73 ∧ l = 24 := by
    have : k ≤ 110 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro ⟨rfl, rfl⟩
  let φ : ZMod 220 ≃+* ZMod 44 × ZMod 5 :=
    (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 44) (n := 5) (by norm_num))
  have h3 : ∀ j, classSum φ (ind A) j = 5 := by
    intro j
    have := classSum_facts φ hA (p := 7) (j := 5) (by norm_num) (by norm_num) (by decide) 5
      (by norm_num) (by norm_num) j
    push_cast at this
    omega
  have hsum := sum_classSum φ (ind A)
  rw [sum_ind, hA.card] at hsum
  simp [h3, ZMod.card] at hsum

/-- **260 notes.** -/
theorem onlyTrivialDifferenceSets_260 : OnlyTrivialDifferenceSets 260 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 112 ∧ l = 48 := by
    have : k ≤ 130 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro ⟨rfl, rfl⟩
  let φ : ZMod 260 ≃+* ZMod 65 × ZMod 4 :=
    (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 65) (n := 4) (by norm_num))
  have hp : ((2 : ℕ) : ZMod 65) ^ 6 = -1 := by decide
  have hcorr := sum_classSum_mul φ (ind A) (sum_ind_mul_of_isDifferenceSet hA)
  -- the numbers of notes in the classes are even, and so are their halves
  choose E hE using fun j => (classSum_facts φ hA (p := 2) (j := 6) Nat.prime_two (by norm_num) hp 0
    (by norm_num) (by norm_num) j).1
  have hE2 : ∀ j, (2 : ℤ) ∣ E j := dvd_of_dvd_correlations (p := 2) (j := 6) Nat.prime_two
    (by norm_num) hp fun d => by
      have h3 : 4 * ∑ x, E (x + d) * E x = if d = 0 then 256 else 192 := by
        rw [Finset.mul_sum, ← (by norm_num : ((112 : ℕ) : ℤ) + ((4 : ℕ) - 1) * (48 : ℕ) = 256),
          ← (by norm_num : ((4 : ℕ) : ℤ) * (48 : ℕ) = 192), ← hcorr d]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sub_zero (classSum φ (ind A) (j + d)), ← sub_zero (classSum φ (ind A) j), hE, hE]
        push_cast; ring
      split_ifs at h3 <;> push_cast <;> omega
  -- so each class has 0 or 4 notes, and the sum of the squares is four times the sum
  have h4 : ∀ j, classSum φ (ind A) (j + 0) * classSum φ (ind A) j = 4 * classSum φ (ind A) j := by
    intro j
    obtain ⟨-, h5, h6⟩ := classSum_facts φ hA (p := 2) (j := 6) Nat.prime_two (by norm_num) hp 0
      (by norm_num) (by norm_num) j
    have h7 := hE j
    have h8 := hE2 j
    rw [add_zero]
    push_cast at h6 h7
    rcases (by omega : classSum φ (ind A) j = 0 ∨ classSum φ (ind A) j = 4) with h | h <;> rw [h]
    norm_num
  have h5 := hcorr 0
  simp_rw [h4, ← Finset.mul_sum, sum_classSum, sum_ind, hA.card] at h5
  norm_num at h5

/-! ### 286 notes -/

/-- One element in each orbit of `x ↦ 2 x` on `ZMod 143`. -/
def rep143 : Fin 5 → ZMod 143 := ![0, 11, 13, 1, 5]

/-- The orbits of `x ↦ 2 x` on `ZMod 143`, numbered. -/
def idx143 (x : ZMod 143) : Fin 5 :=
  if x = 0 then 0 else if x.val % 11 = 0 then 1 else if x.val % 13 = 0 then 2 else
    if ∃ j < 60, x = 2 ^ j then 3 else 4

/-- **286 notes.** -/
theorem onlyTrivialDifferenceSets_286 : OnlyTrivialDifferenceSets 286 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = l + 56 ∨ k = l + 69 ∨ k = l + 2 ^ 6 := by
    have : k ≤ 143 := by omega
    interval_cases k <;> omega
  rcases h2 with h2 | rfl | rfl | rfl
  · exact h2
  · obtain ⟨F, -, -, h⟩ := exists_halfDifference (w := 143) (by decide) hA
    exact absurd ⟨_, (sq _).symm.trans h |>.symm⟩ (by decide +kernel : ¬ IsSquare ((56 : ℕ) : ℤ))
  · obtain ⟨F, -, -, h⟩ := exists_halfDifference (w := 143) (by decide) hA
    exact absurd ⟨_, (sq _).symm.trans h |>.symm⟩ (by decide +kernel : ¬ IsSquare ((69 : ℕ) : ℤ))
  exfalso
  obtain ⟨F, hF, hF2, hcorr, -⟩ := exists_signed (w := 143) (by decide) hA
  have hrep : ∀ x, F x = F (rep143 (idx143 x)) := fun x => by
    have : ∀ x : ZMod 143, ∃ j < 60, rep143 (idx143 x) = 2 ^ j * x := by decide +kernel
    obtain ⟨j, -, hj⟩ := this x
    rw [hj, eq_of_pow_mul hF2]
  have hc : ∀ i, (univ.filter fun x => idx143 x = i).card = ![1, 12, 10, 60, 60] i := by
    decide +kernel
  have hsq := hcorr 0
  simp only [add_zero, ite_true] at hsq
  rw [sum_eq_sum_reps (fun x => by rw [← hrep x]) hc, Fin.sum_univ_five] at hsq
  have key : ∀ a ∈ Icc (-1 : ℤ) 1, ∀ b ∈ Icc (-1 : ℤ) 1, ∀ c ∈ Icc (-1 : ℤ) 1,
      ∀ d ∈ Icc (-1 : ℤ) 1, ∀ e ∈ Icc (-1 : ℤ) 1,
      1 * (a * a) + 12 * (b * b) + 10 * (c * c) + 60 * (d * d) + 60 * (e * e) ≠ 2 ^ 6 := by
    decide +kernel
  exact key _ (hF _) _ (hF _) _ (hF _) _ (hF _) _ (hF _) hsq

/-! ### 273 notes -/

/-- One element in each orbit of `x ↦ 2 x` on `ZMod 273`: six small orbits, and 21 of 12 notes. -/
def rep273 : Fin 6 ⊕ Fin 21 → ZMod 273 :=
  Sum.elim ![0, 91, 39, 117, 13, 65] ![1, 3, 5, 7, 9, 11, 17, 19, 21, 23, 25, 27, 29, 33, 41,
    49, 51, 57, 59, 67, 97]

/-- The orbits of `x ↦ 2 x` on `ZMod 273`, numbered. -/
def idx273 (x : ZMod 273) : Fin 6 ⊕ Fin 21 :=
  (((List.finRange 6).map Sum.inl ++ (List.finRange 21).map Sum.inr).find? fun i =>
    (List.range 12).any fun j => rep273 i = 2 ^ j * x).getD (Sum.inl 0)

/-- The orbit of `r` by `x ↦ 2 x`. -/
def orb273 (r : ZMod 273) : Finset (ZMod 273) := (range 12).image fun j => 2 ^ j * r

/-- A difference set with 17 notes: the lines of the projective plane over the field with 16
elements (J. Singer). -/
def singer273 : Finset (ZMod 273) := orb273 91 ∪ orb273 117 ∪ orb273 1

theorem idx273_eq_iff : ∀ i x, idx273 x = i ↔ x ∈ orb273 (rep273 i) := by decide +kernel

/-- **273 notes**: a difference set with 17 notes is an affine image of `singer273`. -/
theorem exists_affine_singer273 {A : Finset (ZMod 273)} (hA : A.IsDifferenceSet 273 17 1) :
    ∃ t h : ZMod 273, IsUnit t ∧ ∀ x, x ∈ A ↔ t * x + h ∈ singer273 := by
  obtain ⟨h, hh⟩ := exists_translate hA (p := 2) (a := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  set F : ZMod 273 → ℤ := fun x => ind A (x + h) with hF
  have hF2 : ∀ x, F (2 * x) = F x := fun x => by simpa [hF] using hh x
  have hF01 : ∀ x, F x = 0 ∨ F x = 1 := fun x => ind_eq_zero_or_one A _
  have hsumF : ∑ x, F x = 17 := sum_translate hA h
  have hcorrF : ∀ d, ∑ x, F (x + d) * F x = if d = 0 then ((17 : ℕ) : ℤ) else (1 : ℕ) :=
    sum_translate_mul hA h
  have hrep : ∀ x, F x = F (rep273 (idx273 x)) := fun x => by
    obtain ⟨j, -, hj⟩ := mem_image.1 ((idx273_eq_iff _ x).1 rfl)
    rw [← eq_of_pow_mul hF2 j (rep273 _), hj]
  have hc : ∀ i, (univ.filter fun x => idx273 x = i).card =
      Sum.elim ![1, 2, 3, 3, 6, 6] (fun _ => 12) i := fun i => by
    rw [filter_congr fun x _ => idx273_eq_iff i x, filter_univ_mem]
    revert i
    decide +kernel
  have hsum := (sum_eq_sum_reps hrep hc).symm.trans hsumF
  rw [Fintype.sum_sum_type, Fin.sum_univ_six] at hsum
  -- the orbits of 12 notes in the translate
  set P : Finset (Fin 21) := {i | F (rep273 (.inr i)) = 1} with hP
  have hs : ∑ i : Fin 21, F (rep273 (.inr i)) = #P := by
    rw [hP, card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hF01 (rep273 (.inr i)) with h1 | h1 <;> simp [h1]
  simp only [Sum.elim_inr, ← Finset.mul_sum, hs] at hsum
  -- the differences of the notes of an explicit translate
  have hT : ∀ T : Finset (ZMod 273), (∀ x, F x = 1 ↔ x ∈ T) → ∀ d ≠ 0,
      #{x ∈ T | x + d ∈ T} = 1 := by
    intro T hT d hd
    have h1 := hcorrF d
    rw [ite_eq_right hd] at h1
    have h2 : ∀ x, F (x + d) * F x = if x ∈ T ∧ x + d ∈ T then 1 else 0 := fun x => by
      simp only [← hT]
      rcases hF01 (x + d) with h3 | h3 <;> rcases hF01 x with h4 | h4 <;> simp [h3, h4]
    simp_rw [h2, Finset.sum_boole] at h1
    rw [← filter_univ_mem T, filter_filter]
    simpa using h1
  have hidx : ∀ x, F x = 1 ↔ F (rep273 (idx273 x)) = 1 := fun x => by rw [← hrep x]
  have h91 : F (rep273 (.inl 1)) = 1 ∧ F (rep273 (.inl 0)) = 0 ∧
      (F (rep273 (.inl 2)) = 1 ∧ F (rep273 (.inl 3)) = 0 ∨
        F (rep273 (.inl 2)) = 0 ∧ F (rep273 (.inl 3)) = 1) ∧
      (F (rep273 (.inl 4)) = 0 ∧ F (rep273 (.inl 5)) = 0 ∧ #P = 1 ∨
        F (rep273 (.inl 4)) = 1 ∧ F (rep273 (.inl 5)) = 1 ∧ #P = 0) := by
    simp at hsum
    have := hF01 (rep273 (.inl 0))
    have := hF01 (rep273 (.inl 1))
    have := hF01 (rep273 (.inl 2))
    have := hF01 (rep273 (.inl 3))
    have := hF01 (rep273 (.inl 4))
    have := hF01 (rep273 (.inl 5))
    omega
  obtain ⟨h1, h0, h23, h45⟩ := h91
  obtain ⟨b, hb, hb'⟩ : ∃ b : Fin 6, (b = 2 ∨ b = 3) ∧
      ∀ i : Fin 6, i ≠ 4 → i ≠ 5 → (F (rep273 (.inl i)) = 1 ↔ i = 1 ∨ i = b) := by
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine ⟨2, .inl rfl, fun i h4 h5 => ?_⟩
      fin_cases i
      exacts [by simp [h0], by simp [h1], by simp [h2], by simp [h3], absurd rfl h4, absurd rfl h5]
    · refine ⟨3, .inr rfl, fun i h4 h5 => ?_⟩
      fin_cases i
      exacts [by simp [h0], by simp [h1], by simp [h2], by simp [h3], absurd rfl h4, absurd rfl h5]
  rcases h45 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
  · -- one orbit of 12 notes
    obtain ⟨i, hi⟩ := card_eq_one.1 h6
    set T := orb273 91 ∪ orb273 (rep273 (.inl b)) ∪ orb273 (rep273 (.inr i)) with hTdef
    have hFT : ∀ x, F x = 1 ↔ x ∈ T := fun x => by
      rw [hidx, hTdef, mem_union, mem_union, show (91 : ZMod 273) = rep273 (.inl 1) from rfl,
        ← idx273_eq_iff, ← idx273_eq_iff, ← idx273_eq_iff]
      rcases idx273 x with y | y
      · simp only [Sum.inl.injEq, reduceCtorEq, or_false]
        by_cases hy4 : y = 4
        · subst hy4; rw [h4]; rcases hb with rfl | rfl <;> decide
        by_cases hy5 : y = 5
        · subst hy5; rw [h5]; rcases hb with rfl | rfl <;> decide
        exact hb' y hy4 hy5
      · have : y ∈ P ↔ y = i := by rw [hi, mem_singleton]
        simpa [hP] using this
    have key : ∀ b : Fin 6, b = 2 ∨ b = 3 → ∀ i : Fin 21,
        (∀ d ∈ ({1, 3, 5} : Finset (ZMod 273)),
          #{x ∈ orb273 91 ∪ orb273 (rep273 (.inl b)) ∪ orb273 (rep273 (.inr i)) |
            x + d ∈ orb273 91 ∪ orb273 (rep273 (.inl b)) ∪ orb273 (rep273 (.inr i))} = 1) →
        ∃ t ∈ ({41, 17, 97, 5, 59, 19, 1, 25, 23, 11, 67, 29} : Finset (ZMod 273)),
          (orb273 91 ∪ orb273 (rep273 (.inl b)) ∪ orb273 (rep273 (.inr i))).image (t * ·) =
            singer273 := by decide +kernel
    obtain ⟨t, ht, htT⟩ := key b hb i fun d hd => hT T hFT d (by
      revert hd; revert d; decide +kernel)
    have hu : IsUnit t := by
      have : ∀ t ∈ ({41, 17, 97, 5, 59, 19, 1, 25, 23, 11, 67, 29} : Finset (ZMod 273)),
        t ^ 12 = 1 := by decide +kernel
      exact IsUnit.of_pow_eq_one (this t ht) (by norm_num)
    refine ⟨t, -(t * h), hu, fun x => ?_⟩
    have h7 : x ∈ A ↔ F (x - h) = 1 := by simp [hF, ind]
    rw [h7, hFT, ← htT, show t * x + -(t * h) = t * (x - h) by ring]
    exact ((hu.mul_right_injective).mem_finset_image).symm
  · -- no such orbit: the translate has only multiples of 13
    exfalso
    have hFT : ∀ x, F x = 1 ↔ x ∈ orb273 91 ∪ orb273 (rep273 (.inl b)) ∪ (orb273 13 ∪ orb273 65) :=
      fun x => by
        rw [hidx, mem_union, mem_union, mem_union, show (91 : ZMod 273) = rep273 (.inl 1) from rfl,
          show (13 : ZMod 273) = rep273 (.inl 4) from rfl,
          show (65 : ZMod 273) = rep273 (.inl 5) from rfl,
          ← idx273_eq_iff, ← idx273_eq_iff, ← idx273_eq_iff, ← idx273_eq_iff]
        rcases idx273 x with y | y
        · simp only [Sum.inl.injEq]
          by_cases hy4 : y = 4
          · simp [hy4, h4]
          by_cases hy5 : y = 5
          · simp [hy5, h5]
          simpa [hy4, hy5] using hb' y hy4 hy5
        · have : y ∉ P := by simp [card_eq_zero.1 h6]
          simpa [hP] using this
    have h7 := hT _ hFT 1 (by decide)
    revert h7
    rcases hb with rfl | rfl <;> decide +kernel

/-! ### 210 and 231 notes -/

/-- **Moments.** Let `F` be an integer function on `ZMod w × ZMod p`, `p` a prime self-conjugate
modulo `w` (`p ^ j = -1`), with all its correlations multiples of `p`. Then for `2 i < p` and each
`y`, the moment `∑ t, F (y, t) t ^ i` is a multiple of `p`.

By induction on `i`: in the sum of the correlations at `(d, s)` times `s ^ (2 i)`, over `s`, the
binomial formula leaves modulo `p` only `(2 i).choose i` times the correlation at `d` of the moment
`i`, and `dvd_of_dvd_correlations` applies to that moment. -/
theorem dvd_moment_of_dvd_correlations {w p j : ℕ} [NeZero w] [Fact p.Prime] (hj : j ≠ 0)
    (hpj : (p : ZMod w) ^ j = -1) {F : ZMod w × ZMod p → ℤ}
    (h : ∀ d, (p : ℤ) ∣ ∑ x, F (x + d) * F x) (i : ℕ) (hi : 2 * i < p) (y : ZMod w) :
    (p : ℤ) ∣ ∑ t : ZMod p, F (y, t) * (t.val : ℤ) ^ i := by
  have hp : p.Prime := Fact.out
  induction i using Nat.strong_induction_on generalizing y with
  | _ i ih =>
  let M : ℕ → ZMod w → ZMod p := fun m y => ∑ t : ZMod p, (F (y, t) : ZMod p) * t ^ m
  have hM : ∀ m y, ((∑ t : ZMod p, F (y, t) * (t.val : ℤ) ^ m : ℤ) : ZMod p) =
      M m y := fun m y => by
    simp [M]
  have hM0 : ∀ m < i, ∀ y, M m y = 0 := fun m hm y => by
    rw [← hM, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ih m hm (by omega) y
  refine dvd_of_dvd_correlations (f := fun y => ∑ t : ZMod p, F (y, t) * (t.val : ℤ) ^ i) hp hj hpj
    (fun d => ?_) y
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp_rw [Int.cast_mul, hM]
  -- the sum of the correlations, with weights
  have h1 : ∑ s : ZMod p, s ^ (2 * i) *
      ∑ y, ∑ t : ZMod p, (F (y + d, t + s) : ZMod p) * F (y, t) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (h (d, s))
    rw [Fintype.sum_prod_type] at h2
    push_cast at h2
    simp only [Prod.mk_add_mk] at h2
    rw [h2, mul_zero]
  have h2 : ∑ s : ZMod p, s ^ (2 * i) *
      ∑ y, ∑ t : ZMod p, (F (y + d, t + s) : ZMod p) * F (y, t) =
      ∑ y, ∑ m ∈ range (2 * i + 1),
        ((2 * i).choose m : ZMod p) * (-1) ^ (2 * i - m) * (M m (y + d) * M (2 * i - m) y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    have h3 : ∀ t : ZMod p, ∑ s : ZMod p, s ^ (2 * i) * ((F (y + d, t + s) : ZMod p) * F (y, t)) =
        ∑ m ∈ range (2 * i + 1), ((2 * i).choose m : ZMod p) * (-1) ^ (2 * i - m) *
          (M m (y + d) * (F (y, t) * t ^ (2 * i - m))) := fun t => by
      rw [← Equiv.sum_comp (Equiv.subRight t)]
      simp only [Equiv.subRight_apply, add_sub_cancel, M, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [neg_pow t]
      ring
    simp_rw [h3]
    rw [Finset.sum_comm]
    simp only [M, Finset.mul_sum]
  rw [h2] at h1
  have h4 : ∀ y, ∑ m ∈ range (2 * i + 1),
      ((2 * i).choose m : ZMod p) * (-1) ^ (2 * i - m) * (M m (y + d) * M (2 * i - m) y) =
      ((2 * i).choose i : ZMod p) * (-1) ^ i * (M i (y + d) * M i y) := fun y => by
    rw [Finset.sum_eq_single_of_mem i (mem_range.2 (by omega)) fun m hm hmi => ?_]
    · rw [show 2 * i - i = i by omega]
    · rcases lt_or_gt_of_ne hmi with h5 | h5
      · rw [hM0 m h5, zero_mul, mul_zero]
      · rw [hM0 (2 * i - m) (by rw [mem_range] at hm; omega), mul_zero, mul_zero]
  simp_rw [h4] at h1
  rw [← Finset.mul_sum] at h1
  refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (fun h5 => ?_) (by simp))
  rw [ZMod.natCast_eq_zero_iff] at h5
  exact hi.not_ge ((hp.dvd_factorial).1 (h5.trans
    ⟨_, ((mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial (by omega))).symm⟩))

/-- Seven numbers from 0 to 3 whose moments 0, 1, 2 and 3 are multiples of 7 are equal. -/
theorem eq_of_moments_seven (c : Fin 7 → Fin 4)
    (h : ∀ i ∈ range 4, (∑ t : Fin 7, (c t).val * t.val ^ i) % 7 = 0) (t : Fin 7) : c t = c 0 := by
  have key : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : Fin 4,
      (x₀.val + x₁ + x₂ + x₃ + x₄ + x₅ + x₆) % 7 = 0 →
      (x₁.val + x₂ * 2 + x₃ * 3 + x₄ * 4 + x₅ * 5 + x₆ * 6) % 7 = 0 →
      (x₁.val + x₂ * 4 + x₃ * 9 + x₄ * 16 + x₅ * 25 + x₆ * 36) % 7 = 0 →
      (x₁.val + x₂ * 8 + x₃ * 27 + x₄ * 64 + x₅ * 125 + x₆ * 216) % 7 = 0 →
      x₁ = x₀ ∧ x₂ = x₀ ∧ x₃ = x₀ ∧ x₄ = x₀ ∧ x₅ = x₀ ∧ x₆ = x₀ := by decide +kernel
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp [Fin.sum_univ_seven] at h0 h1 h2 h3
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := key (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    h0 h1 h2 h3
  fin_cases t
  exacts [rfl, e1, e2, e3, e4, e5, e6]

/-- **No difference set by the moments modulo 7.** On `21 w` notes, `w` prime to 21, let 7 be
self-conjugate modulo `w`. If 7 divides `l` and `k - l`, with `k ≠ l`, no chord is a difference set
with the numbers `k`, `l`.

The numbers of notes in the classes modulo `7 w` are from 0 to 3, with correlations multiples of 7.
By the moments they do not depend on the coordinate modulo 7, and then two of the correlations,
`k + 2 l` and `3 l`, would be equal. -/
theorem not_isDifferenceSet_of_seven {n w j k l : ℕ} [NeZero n] [NeZero w] (hn : n = w * 7 * 3)
    (h7 : w.Coprime 7) (h3 : (w * 7).Coprime 3) (hj : j ≠ 0) (hpj : (7 : ZMod w) ^ j = -1)
    (hl : (7 : ℤ) ∣ l) (hk : (7 : ℤ) ∣ k - l) (hkl : k ≠ l) {A : Finset (ZMod n)} :
    ¬ A.IsDifferenceSet n k l := by
  intro hA
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let φ : ZMod n ≃+* ZMod (w * 7) × ZMod 3 := (ringEquivCongr hn).trans (chineseRemainder h3)
  let ψ : ZMod (w * 7) ≃+* ZMod w × ZMod 7 := chineseRemainder h7
  let G : ZMod w × ZMod 7 → ℤ := fun x => classSum φ (ind A) (ψ.symm x)
  have hG : ∀ d, ∑ x, G (x + d) * G x = if d = 0 then (k : ℤ) - l + 3 * l else 3 * l := fun d => by
    have h3 := sum_classSum_mul φ (ind A) (sum_ind_mul_of_isDifferenceSet hA) (ψ.symm d)
    rw [← ψ.symm.toEquiv.sum_comp] at h3
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_add,
      map_eq_zero_iff _ ψ.symm.injective] at h3
    rw [h3]
    split_ifs <;> push_cast <;> ring
  have hb : ∀ x, 0 ≤ G x ∧ G x ≤ 3 := fun x =>
    ⟨Finset.sum_nonneg fun i _ => by simp only [ind]; split_ifs <;> norm_num,
      (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by
        simp only [ind]; split_ifs <;> norm_num).trans (by simp [ZMod.card])⟩
  have hconst : ∀ y t, G (y, t) = G (y, 0) := fun y t => by
    have h4 := eq_of_moments_seven (fun t => ⟨(G (y, (t : ZMod 7))).toNat, by
      have := (hb (y, (t : ZMod 7))).2; omega⟩) (fun i hi => ?_) t
    · have h5 := congrArg Fin.val h4
      have := (hb (y, t)).1
      have := (hb (y, 0)).1
      change (G (y, t)).toNat = (G (y, 0)).toNat at h5
      omega
    · have h5 := dvd_moment_of_dvd_correlations (w := w) (p := 7) (j := j) hj
        (by exact_mod_cast hpj) (F := G)
        (fun d => by rw [hG]; push_cast; split_ifs <;> omega) i
        (by rw [mem_range] at hi; omega) y
      refine Nat.dvd_iff_mod_eq_zero.1 (Int.natCast_dvd_natCast.1 ?_)
      convert h5 using 1
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Int.toNat_of_nonneg (hb _).1]
      rfl
  have h5 := hG (0, 1)
  have h6 := hG 0
  have h7 : ∀ x, G (x + (0, 1)) = G (x + 0) := fun x => by
    obtain ⟨y, t⟩ := x
    simp only [Prod.mk_add_mk, add_zero]
    rw [hconst, hconst y t]
  simp_rw [h7] at h5
  rw [h6, ite_eq_left rfl, ite_eq_right fun h => absurd (congrArg Prod.snd h) (by simp)] at h5
  omega

/-- **210 notes.** The count leaves 77 notes, up to half of them; `7 ^ 2 = -1` modulo 10. -/
theorem onlyTrivialDifferenceSets_210 : OnlyTrivialDifferenceSets 210 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 77 ∧ l = 28 := by
    have : k ≤ 105 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro ⟨rfl, rfl⟩
  exact not_isDifferenceSet_of_seven (w := 10) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) hA

/-- One element in each orbit of `x ↦ 37 x` on `ZMod 77`. -/
def rep77' : Fin 9 → ZMod 77 := ![0, 7, 14, 11, 33, 1, 2, 3, 6]

/-- The orbits of `x ↦ 37 x` on `ZMod 77`, numbered. -/
def idx77' (x : ZMod 77) : Fin 9 :=
  ((List.finRange 9).find? fun i => (List.range 15).any fun j => rep77' i = 37 ^ j * x).getD 0

/-- **231 notes.** -/
theorem onlyTrivialDifferenceSets_231 : OnlyTrivialDifferenceSets 231 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 46 ∧ l = 9 ∨ k = 70 ∧ l = 21 ∨ k = 115 ∧ l = 57 := by
    have : k ≤ 115 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  let φ : ZMod 231 ≃+* ZMod 77 × ZMod 3 :=
    (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 77) (n := 3) (by norm_num))
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · -- 46 notes: the multiplier 37
    obtain ⟨h, hh⟩ := exists_translate hA (p := 37) (a := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    set F : ZMod 231 → ℤ := fun x => ind A (x + h) with hF
    have hF37 : ∀ x, F (37 * x) = F x := fun x => by simpa [hF] using hh x
    have hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun x => by
      rcases ind_eq_zero_or_one A (x + h) with h3 | h3 <;> simp [hF, h3]
    have hD1 : ∑ j, classSum φ F j = 46 := (sum_classSum φ F).trans (sum_translate hA h)
    have hD2 := sum_classSum_mul φ F (sum_translate_mul hA h) 0
    simp only [add_zero, ite_true] at hD2
    have hD37 : ∀ j, classSum φ F (37 * j) = classSum φ F j := fun j => by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hF37 (φ.symm (j, i))]
      congr 1
      apply φ.injective
      rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply, map_ofNat]
      refine Prod.ext rfl ?_
      change i = 37 * i
      rw [show (37 : ZMod 3) = 1 from rfl, one_mul]
    have hrep : ∀ x, classSum φ F x = classSum φ F (rep77' (idx77' x)) := fun x => by
      have : ∀ x : ZMod 77, ∃ j < 15, rep77' (idx77' x) = 37 ^ j * x := by decide +kernel
      obtain ⟨j, -, hj⟩ := this x
      rw [hj, eq_of_pow_mul hD37]
    have hc : ∀ i, (univ.filter fun x => idx77' x = i).card =
        ![1, 5, 5, 3, 3, 15, 15, 15, 15] i := by
      decide +kernel
    rw [sum_eq_sum_reps hrep hc] at hD1
    rw [sum_eq_sum_reps (fun x => by rw [← hrep x]) hc] at hD2
    have hb : ∀ j, classSum φ F j ∈ Icc (0 : ℤ) 3 := fun j => mem_Icc.2
      ⟨Finset.sum_nonneg fun i _ => (hF01 _).1,
        (Finset.sum_le_sum fun i _ => (hF01 _).2).trans (by simp [ZMod.card])⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hD1 hD2
    have key : ∀ a ∈ Icc (0 : ℤ) 3, ∀ b ∈ Icc (0 : ℤ) 3, ∀ c ∈ Icc (0 : ℤ) 3, ∀ d ∈ Icc (0 : ℤ) 3,
        15 * (a * a + b * b + c * c + d * d) ≤ 64 →
        ∀ s ∈ Icc (0 : ℤ) 3, ∀ t ∈ Icc (0 : ℤ) 3, ∀ u ∈ Icc (0 : ℤ) 3, ∀ v ∈ Icc (0 : ℤ) 3,
        ∀ x ∈ Icc (0 : ℤ) 3, x + 5 * s + 5 * t + 3 * u + 3 * v + 15 * (a + b + c + d) = 46 →
        x * x + 5 * (s * s) + 5 * (t * t) + 3 * (u * u) + 3 * (v * v) +
          15 * (a * a + b * b + c * c + d * d) ≠ 64 := by decide +kernel
    have e := fun i : Fin 9 => hb (rep77' i)
    have hn := fun i : Fin 9 => mul_self_nonneg (classSum φ F (rep77' i))
    simp at hD1 hD2
    refine key _ (e 5) _ (e 6) _ (e 7) _ (e 8) ?_ _ (e 1) _ (e 2) _ (e 3) _ (e 4) _ (e 0) ?_ ?_
    · have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4
      simp at *
      linarith
    · simp at *
      linarith
    · simp at *
      linarith
  · -- 70 notes: the prime 7, self-conjugate modulo 11, by the moments
    exact not_isDifferenceSet_of_seven (w := 11) (j := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) hA
  · -- 115 notes: the classes modulo 3 have an odd number of notes
    let ψ : ZMod 231 ≃+* ZMod 3 × ZMod 77 :=
      (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 3) (n := 77) (by norm_num))
    choose E hE using fun j => (classSum_facts ψ hA (p := 2) (j := 1) Nat.prime_two (by norm_num)
      (by decide) 1 (by norm_num) (by norm_num) j).1
    have h3 := sum_classSum ψ (ind A)
    rw [sum_ind, hA.card] at h3
    have h4 := sum_classSum_mul ψ (ind A) (sum_ind_mul_of_isDifferenceSet hA) 0
    simp only [add_zero, ite_true] at h4
    have hE' : ∀ j, classSum ψ (ind A) j = 2 * E j + 1 := fun j => by
      have := hE j; push_cast at this; omega
    simp_rw [hE'] at h3 h4
    have h5 : ∑ j, E j = 56 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
      simp [ZMod.card] at h3
      omega
    have h6 : ∑ j, E j * E j = 1055 := by
      have h7 : ∀ j, (2 * E j + 1) * (2 * E j + 1) = 4 * (E j * E j) + 4 * E j + 1 := fun j => by
        ring
      simp_rw [h7, Finset.sum_add_distrib, ← Finset.mul_sum, h5] at h4
      simp [ZMod.card] at h4
      omega
    have h7 : (2 : ℤ) ∣ ∑ j, (E j * E j - E j) := Finset.dvd_sum fun j _ => by
      rw [← mul_sub_one]
      exact (Int.even_mul_pred_self (E j)).two_dvd
    rw [Finset.sum_sub_distrib, h5, h6] at h7
    revert h7
    decide

end ZMod
