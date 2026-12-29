module

public import KnownResultsPaperLib.Combinatorics.Additive.DifferenceSet
public import KnownResults.Combinatorics.Additive.CyclicMultiplier
public import KnownResults.Combinatorics.Additive.SelfConjugatePrime
public import Mathlib.Data.Int.Interval

/-!
# No cyclic difference sets on 70, 105, 154, 165 and 195 notes

A difference set (`Finset.IsDifferenceSet`, `DifferenceSet.lean`) with at most one note, or at least
`n - 1`, is *trivial*. `ZMod.OnlyTrivialDifferenceSets n` says that there are no others on the note
clock of `n` notes. It is proved here for `n = 70`, `105`, `154`, `165` and `195`
(`ZMod.onlyTrivialDifferenceSets_70`, …), and for `n - 1` prime
(`ZMod.onlyTrivialDifferenceSets_of_prime`, from `Finset.IsDifferenceSet.trivial_of_prime_pred`).

The counting identity `k (k - 1) = l (n - 1)` leaves, up to complement, the parameters (70, 24, 8),
(105, 40, 15), (154, 18, 2), (165, 41, 10) and (195, 97, 48). The proofs for 70, 154 and 165 use
multipliers (`KnownResults/Combinatorics/Additive/CyclicMultiplier.lean`), those for 105 and 195 a
self-conjugate prime
(`KnownResults/Combinatorics/Additive/SelfConjugatePrime.lean`):

* *70 = 2 · 35 and 154 = 2 · 77* (`ZMod.exists_signed`). The difference of the chord and of its
  slide by half an octave, on the even notes, is a function `F` on `ZMod 35` or `ZMod 77` with
  values `-1`, `0`, `1`, whose correlations are 16 at 0 and 0 elsewhere. Some translate of `F` is
  constant on the orbits of `x ↦ 2 x`. The sizes of these orbits exclude 35, and one correlation
  excludes 77.
* *165 = 15 · 11.* Some translate of the chord is kept by `x ↦ 31 x`. So the number `d` of its notes
  in a class modulo 15 is 0 or 1 modulo 5, and `(d - 1) (d - 5) ≥ 0`. The sum of these fifteen
  numbers is `-30`.
* *105 = 21 · 5.* The numbers of notes in the classes modulo 21 are multiples of 5, because
  `5 ^ 3 = -1` modulo 21. So they are 0 or 5, and the sum of their squares is 5 · 40, not 100.
* *195 = 65 · 3.* Modulo 7, the numbers of notes in the classes modulo 65 are all 3, because
  `7 ^ 6 = -1` modulo 65. There are only three notes in a class, so the chord has all the notes.

## Source

The complete list of the parameters of the cyclic difference sets with `k ≤ 100` is in L. D.
Baumert, *Cyclic Difference Sets*, Lecture Notes in Mathematics 182, Springer, 1971, as cited by L.
D. Baumert, D. M. Gordon, "On the existence of cyclic difference sets with small parameters",
arXiv:math/0304502, section 1. The proofs here are our own; only the theorems named above are used.

## Lean: what exists

PaperLib defines `Finset.IsDifferenceSet` (AI-written and agent-reviewed); it has no result on these
numbers, nor have Mathlib and Tau Ceti.
-/

@[expose] public section

open Finset

namespace ZMod

/-- The only difference sets on `n` notes have at most one note, or at least `n - 1`. -/
def OnlyTrivialDifferenceSets (n : ℕ) [NeZero n] : Prop :=
  ∀ (A : Finset (ZMod n)) (k l : ℕ), A.IsDifferenceSet n k l → k ≤ 1 ∨ n - 1 ≤ k

variable {n : ℕ} [NeZero n]

/-- **For `n - 1` prime, a difference set is trivial.** -/
theorem onlyTrivialDifferenceSets_of_prime (hn : (n - 1).Prime) : OnlyTrivialDifferenceSets n :=
  fun _ _ _ hA => by rcases hA.trivial_of_prime_pred hn with h | h | h | h <;> omega

/-- The indicator function of a chord. -/
def ind (A : Finset (ZMod n)) (x : ZMod n) : ℤ := if x ∈ A then 1 else 0

theorem sum_ind (A : Finset (ZMod n)) : ∑ x, ind A x = #A := by simp [ind]

/-- The correlations of the indicator function count the differences. -/
theorem sum_ind_mul (A : Finset (ZMod n)) (d : ZMod n) :
    ∑ x, ind A (x + d) * ind A x = #{p ∈ A ×ˢ A | p.1 - p.2 = d} := by
  have h1 : ∀ x, ind A (x + d) * ind A x = if x + d ∈ A ∧ x ∈ A then 1 else 0 := fun x => by
    simp only [ind]; split_ifs <;> simp_all
  simp_rw [h1]
  rw [Finset.sum_boole]
  refine congrArg _ (card_bij (fun x _ => (x + d, x)) (fun x hx => ?_)
    (fun x _ y _ h => congrArg Prod.snd h) fun p hp => ?_)
  · simpa using hx
  · simp only [mem_filter, mem_product] at hp
    obtain ⟨hp, rfl⟩ := hp
    exact ⟨p.2, by simpa using hp, by simp⟩

theorem sum_ind_mul_of_isDifferenceSet {A : Finset (ZMod n)} {k l : ℕ}
    (hA : A.IsDifferenceSet n k l) (d : ZMod n) :
    ∑ x, ind A (x + d) * ind A x = if d = 0 then (k : ℤ) else l := by
  split_ifs with h
  · rw [← hA.card, ← sum_ind, h]
    exact sum_congr rfl fun x _ => by simp only [ind, add_zero]; split_ifs <;> simp
  · rw [sum_ind_mul, hA.card_filter_sub_eq h]

/-- **The complement of a difference set** is a difference set. -/
theorem isDifferenceSet_compl {A : Finset (ZMod n)} {k l : ℕ} (hA : A.IsDifferenceSet n k l) :
    Aᶜ.IsDifferenceSet n (n - k) (n - 2 * k + l : ℤ).toNat := by
  have h2 : ∀ d, d ≠ 0 → (#{p ∈ Aᶜ ×ˢ Aᶜ | p.1 - p.2 = d} : ℤ) = n - 2 * k + l := fun d hd => by
    have hi : ∀ x, ind Aᶜ x = 1 - ind A x := fun x => by
      by_cases hx : x ∈ A <;> simp [ind, hx]
    have hs : ∑ x, ind A (x + d) = k :=
      (Equiv.sum_comp (Equiv.addRight d) (ind A)).trans (by rw [sum_ind, hA.card])
    have h3 := sum_ind_mul_of_isDifferenceSet hA d
    rw [ite_eq_right hd] at h3
    rw [← sum_ind_mul]
    simp_rw [hi, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib, sum_ind, hs, h3]
    simp [hA.card]
    ring
  exact ⟨ZMod.card n, by rw [card_compl, ZMod.card, hA.card],
    fun d hd => by have := h2 d hd; omega⟩

/-- It is enough to look at the difference sets with at most `n / 2` notes. -/
theorem onlyTrivialDifferenceSets_of_half (h : ∀ (A : Finset (ZMod n)) (k l : ℕ),
    A.IsDifferenceSet n k l → 2 * k ≤ n → k ≤ 1) : OnlyTrivialDifferenceSets n := by
  intro A k l hA
  rcases le_or_gt (2 * k) n with h1 | h1
  · exact .inl (h A k l hA h1)
  have hle : k ≤ n := hA.card ▸ (card_le_univ A).trans_eq (ZMod.card n)
  have h3 := h Aᶜ _ _ (isDifferenceSet_compl hA) (by omega)
  omega

theorem sum_sum_mul {w : ℕ} [NeZero w] (F : ZMod w → ℤ) :
    ∑ d, ∑ x, F (x + d) * F x = (∑ x, F x) ^ 2 := by
  rw [Finset.sum_comm, sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * F x) (Equiv.sum_comp (Equiv.addLeft x) F)

/-! ### Twice an odd number of notes -/

section Even

variable {w : ℕ} [NeZero w]

/-- The even notes. -/
def evenNote (x : ZMod w) : ZMod (2 * w) := ((2 * x.val : ℕ) : ZMod (2 * w))

omit [NeZero w] in
theorem evenNote_eq_iff (a b : ℕ) :
    ((2 * a : ℕ) : ZMod (2 * w)) = ((2 * b : ℕ) : ZMod (2 * w)) ↔ (a : ZMod w) = b := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_left_cancel_iff' two_ne_zero

theorem evenNote_add (x y : ZMod w) : evenNote (x + y) = evenNote x + evenNote y := by
  rw [evenNote, evenNote, evenNote, ← Nat.cast_add, ← mul_add, evenNote_eq_iff]
  simp

theorem evenNote_injective : Function.Injective (evenNote (w := w)) := fun x y h => by
  simpa using (evenNote_eq_iff x.val y.val).1 h

theorem evenNote_add_half_ne (hw : Odd w) (x y : ZMod w) : evenNote x + w ≠ evenNote y := by
  intro h
  have := congrArg (ZMod.castHom (dvd_mul_right 2 w) (ZMod 2)) h
  rw [map_add, evenNote, evenNote, map_natCast, map_natCast, map_natCast] at this
  obtain ⟨t, rfl⟩ := hw
  push_cast at this
  rw [show (2 : ZMod 2) = 0 from rfl] at this
  simp at this

omit [NeZero w] in
theorem half_add_half : (w : ZMod (2 * w)) + w = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- A sum over the notes is a sum over the even notes and over the odd notes. -/
theorem sum_eq_sum_evenNote [NeZero (2 * w)] (hw : Odd w) (g : ZMod (2 * w) → ℤ) :
    ∑ y, g y = ∑ x, (g (evenNote x) + g (evenNote x + w)) := by
  let Φ : ZMod w ⊕ ZMod w → ZMod (2 * w) := Sum.elim evenNote fun x => evenNote x + w
  have hΦ : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨?_, by simp [ZMod.card, two_mul]⟩
    rintro (x | x) (y | y) h
    · exact congrArg _ (evenNote_injective h)
    · exact absurd h.symm (evenNote_add_half_ne hw y x)
    · exact absurd h (evenNote_add_half_ne hw x y)
    · exact congrArg _ (evenNote_injective (add_right_cancel h))
  rw [← hΦ.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- **A difference set on `2 w` notes, `w` odd, with `k - l = m`** gives a function on `ZMod w`
with values `-1`, `0`, `1`, with the correlation `m` at 0 and 0 elsewhere. So `m` is a square. -/
theorem exists_halfDifference [NeZero (2 * w)] (hw : Odd w) {A : Finset (ZMod (2 * w))} {l m : ℕ}
    (hA : A.IsDifferenceSet (2 * w) (l + m) l) :
    ∃ F : ZMod w → ℤ, (∀ x, F x ∈ Icc (-1 : ℤ) 1) ∧
      (∀ d, ∑ x, F (x + d) * F x = if d = 0 then (m : ℤ) else 0) ∧ (∑ x, F x) ^ 2 = m := by
  set f := ind A
  have hf : ∀ y, f y = 0 ∨ f y = 1 := fun y => by simp only [f, ind]; split_ifs <;> simp
  set F : ZMod w → ℤ := fun x => f (evenNote x) - f (evenNote x + w) with hF
  have hcorr : ∀ d, ∑ x, F (x + d) * F x = if d = 0 then (m : ℤ) else 0 := by
    intro d
    have h0 : evenNote (0 : ZMod w) = 0 := by simp [evenNote]
    have h1 := sum_ind_mul_of_isDifferenceSet hA (evenNote d)
    have h2 := sum_ind_mul_of_isDifferenceSet hA (evenNote d + w)
    rw [ite_eq_right (h0 ▸ evenNote_add_half_ne hw d 0)] at h2
    rw [sum_eq_sum_evenNote hw] at h1 h2
    have h3 : ∑ x, F (x + d) * F x =
        (if evenNote d = 0 then ((l + m : ℕ) : ℤ) else l) - l := by
      rw [← h1, ← h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e1 : evenNote x + (w : ZMod (2 * w)) + evenNote d = evenNote x + evenNote d + w := by
        ring
      have e2 : evenNote x + (w : ZMod (2 * w)) + (evenNote d + w) = evenNote x + evenNote d := by
        linear_combination half_add_half (w := w)
      have e3 : evenNote x + (evenNote d + (w : ZMod (2 * w))) = evenNote x + evenNote d + w := by
        ring
      simp only [hF, evenNote_add, e1, e2, e3]
      ring
    have h4 : evenNote d = 0 ↔ d = 0 := h0 ▸ evenNote_injective.eq_iff
    rw [h3]
    simp only [h4]
    split_ifs <;> push_cast <;> ring
  refine ⟨F, fun x => ?_, hcorr, by rw [← sum_sum_mul]; simp [hcorr]⟩
  rw [Finset.mem_Icc]
  rcases hf (evenNote x) with h1 | h1 <;> rcases hf (evenNote x + w) with h2 | h2 <;>
    simp only [hF, h1, h2] <;> norm_num

/-- If moreover `k - l = 2 ^ a`, some translate of the function is constant on the orbits of
`x ↦ 2 x`. -/
theorem exists_signed [NeZero (2 * w)] (hw : Odd w) {A : Finset (ZMod (2 * w))} {l a : ℕ}
    (hA : A.IsDifferenceSet (2 * w) (l + 2 ^ a) l) :
    ∃ F : ZMod w → ℤ, (∀ x, F x ∈ Icc (-1 : ℤ) 1) ∧ (∀ x, F (2 * x) = F x) ∧
      (∀ d, ∑ x, F (x + d) * F x = if d = 0 then 2 ^ a else 0) ∧ (∑ x, F x) ^ 2 = 2 ^ a := by
  obtain ⟨F, hF, hcorr, hsum⟩ := exists_halfDifference hw hA
  push_cast at hcorr hsum
  have h2w : Nat.Coprime 2 w := (Nat.coprime_two_left).2 hw
  obtain ⟨h, hh⟩ := exists_forall_mul_add_eq_of_prime_pow (f := F) (p := 2) (a := a) (l := 0)
    Nat.prime_two h2w (fun d => by rw [hcorr]; norm_num) (by
      have h1 : IsUnit (((∑ x, F x : ℤ) : ZMod w) ^ 2) := by
        rw [← Int.cast_pow, hsum]
        have := (ZMod.isUnit_iff_coprime (2 ^ a) w).2 (h2w.pow_left a)
        push_cast at this ⊢
        exact this
      exact (isUnit_pow_iff two_ne_zero).1 h1)
  refine ⟨fun x => F (x + h), fun x => hF _, fun x => by simpa using hh x, fun d => ?_, ?_⟩
  · rw [← hcorr d, ← Equiv.sum_comp (Equiv.addRight h) fun x => F (x + d) * F x]
    exact Finset.sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_right_comm]
  · rw [← hsum]
    exact congrArg (· ^ 2) (Equiv.sum_comp (Equiv.addRight h) F)

end Even

/-- **A difference set with `k - l = p ^ a`**, `p` a prime, `p` and `k` prime to `n`: the indicator
of some translate is constant on the orbits of `x ↦ p x`. -/
theorem exists_translate {A : Finset (ZMod n)} {k l p a : ℕ} (hA : A.IsDifferenceSet n k l)
    (hp : p.Prime) (hpn : p.Coprime n) (hk : k.Coprime n) (hkl : (k : ℤ) = p ^ a + l) :
    ∃ h : ZMod n, ∀ x, ind A (p * x + h) = ind A (x + h) :=
  exists_forall_mul_add_eq_of_prime_pow (a := a) (l := l) hp hpn
    (fun d => by rw [sum_ind_mul_of_isDifferenceSet hA, hkl]; split_ifs <;> simp)
    (by rw [sum_ind, hA.card, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime k n).2 hk)

theorem sum_translate {A : Finset (ZMod n)} {k l : ℕ} (hA : A.IsDifferenceSet n k l)
    (h : ZMod n) : ∑ x, ind A (x + h) = k :=
  (Equiv.sum_comp (Equiv.addRight h) (ind A)).trans (by rw [sum_ind, hA.card])

theorem sum_translate_mul {A : Finset (ZMod n)} {k l : ℕ} (hA : A.IsDifferenceSet n k l)
    (h d : ZMod n) : ∑ x, ind A (x + d + h) * ind A (x + h) = if d = 0 then (k : ℤ) else l := by
  rw [← sum_ind_mul_of_isDifferenceSet hA d,
    ← Equiv.sum_comp (Equiv.addRight h) fun x => ind A (x + d) * ind A x]
  exact Finset.sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_right_comm]

omit [NeZero n] in
theorem ind_eq_zero_or_one (A : Finset (ZMod n)) (x : ZMod n) : ind A x = 0 ∨ ind A x = 1 := by
  simp only [ind]; split_ifs <;> simp

/-- A sum of values that depend only on the class of the element. -/
theorem sum_eq_sum_reps {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] {F : α → ℤ}
    {idx : α → ι} {r : ι → α} {c : ι → ℕ} (hF : ∀ x, F x = F (r (idx x)))
    (hc : ∀ i, (univ.filter fun x => idx x = i).card = c i) :
    ∑ x, F x = ∑ i, (c i : ℤ) * F (r i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := univ) fun x _ => mem_univ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun x hx => (hF x).trans (congrArg (F ∘ r) (mem_filter.1 hx).2),
    Finset.sum_const, nsmul_eq_mul, hc]
  rfl

theorem eq_of_pow_mul {w : ℕ} {F : ZMod w → ℤ} {t : ZMod w} (h : ∀ x, F (t * x) = F x) (j : ℕ)
    (x : ZMod w) : F (t ^ j * x) = F x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, h, ih]

/-! ### 70 notes -/

/-- The orbits of `x ↦ 2 x` on `ZMod 35`, numbered. -/
def idx35 (x : ZMod 35) : Fin 6 :=
  if x = 0 then 0 else if x.val % 7 = 0 then 1 else
    if x.val % 5 = 0 then (if x.val % 7 ∈ [1, 2, 4] then 2 else 3) else
      if x.val % 7 ∈ [1, 2, 4] then 4 else 5

/-- One element in each orbit. -/
def rep35 : Fin 6 → ZMod 35 := ![0, 7, 15, 5, 1, 3]

/-- **70 notes.** -/
theorem onlyTrivialDifferenceSets_70 : OnlyTrivialDifferenceSets 70 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = l + 16 := by
    have : k ≤ 35 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro rfl
  obtain ⟨F, hF, hF2, hcorr, hsum⟩ := exists_signed (w := 35) (a := 4) (by decide) hA
  have hrep : ∀ x, F x = F (rep35 (idx35 x)) := fun x => by
    have : ∀ x : ZMod 35, ∃ j < 12, rep35 (idx35 x) = 2 ^ j * x := by decide +kernel
    obtain ⟨j, -, hj⟩ := this x
    rw [hj, eq_of_pow_mul hF2]
  have hc : ∀ i, (univ.filter fun x => idx35 x = i).card = ![1, 4, 3, 3, 12, 12] i := by
    decide +kernel
  have hsq := hcorr 0
  simp only [add_zero, ite_true] at hsq
  rw [sum_eq_sum_reps (fun x => by rw [← hrep x]) hc, Fin.sum_univ_six] at hsq
  rw [sum_eq_sum_reps hrep hc, Fin.sum_univ_six] at hsum
  have key : ∀ a ∈ Icc (-1 : ℤ) 1, ∀ b ∈ Icc (-1 : ℤ) 1, ∀ c ∈ Icc (-1 : ℤ) 1,
      ∀ d ∈ Icc (-1 : ℤ) 1, ∀ e ∈ Icc (-1 : ℤ) 1, ∀ f ∈ Icc (-1 : ℤ) 1,
      1 * (a * a) + 4 * (b * b) + 3 * (c * c) + 3 * (d * d) + 12 * (e * e) + 12 * (f * f) = 16 →
      (1 * a + 4 * b + 3 * c + 3 * d + 12 * e + 12 * f) ^ 2 ≠ 16 := by decide +kernel
  exact key _ (hF _) _ (hF _) _ (hF _) _ (hF _) _ (hF _) _ (hF _) hsq hsum

/-! ### 154 notes -/

/-- The orbits of `x ↦ 2 x` on `ZMod 77`, numbered. -/
def idx77 (x : ZMod 77) : Fin 6 :=
  if x = 0 then 0 else if x.val % 7 = 0 then 1 else
    if x.val % 11 = 0 then (if x.val % 7 ∈ [1, 2, 4] then 2 else 3) else
      if x.val % 7 ∈ [1, 2, 4] then 4 else 5

/-- One element in each orbit. -/
def rep77 : Fin 6 → ZMod 77 := ![0, 7, 11, 33, 1, 3]

/-- **154 notes.** -/
theorem onlyTrivialDifferenceSets_154 : OnlyTrivialDifferenceSets 154 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = l + 16 := by
    have : k ≤ 77 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro rfl
  obtain ⟨F, hF, hF2, hcorr, hsum⟩ := exists_signed (w := 77) (a := 4) (by decide) hA
  have hrep : ∀ x, F x = F (rep77 (idx77 x)) := fun x => by
    have : ∀ x : ZMod 77, ∃ j < 30, rep77 (idx77 x) = 2 ^ j * x := by decide +kernel
    obtain ⟨j, -, hj⟩ := this x
    rw [hj, eq_of_pow_mul hF2]
  have hc : ∀ i, (univ.filter fun x => idx77 x = i).card = ![1, 10, 3, 3, 30, 30] i := by
    decide +kernel
  have hsq := hcorr 0
  simp only [add_zero, ite_true] at hsq
  rw [sum_eq_sum_reps (fun x => by rw [← hrep x]) hc, Fin.sum_univ_six] at hsq
  rw [sum_eq_sum_reps hrep hc, Fin.sum_univ_six] at hsum
  have key : ∀ a ∈ Icc (-1 : ℤ) 1, ∀ b ∈ Icc (-1 : ℤ) 1, ∀ c ∈ Icc (-1 : ℤ) 1,
      ∀ d ∈ Icc (-1 : ℤ) 1, ∀ e ∈ Icc (-1 : ℤ) 1, ∀ f ∈ Icc (-1 : ℤ) 1,
      1 * (a * a) + 10 * (b * b) + 3 * (c * c) + 3 * (d * d) + 30 * (e * e) + 30 * (f * f) = 16 →
      (1 * a + 10 * b + 3 * c + 3 * d + 30 * e + 30 * f) ^ 2 = 16 →
      a = 0 ∧ b * b = 1 ∧ c = -b ∧ d = -b ∧ e = 0 ∧ f = 0 := by decide +kernel
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ :=
    key _ (hF _) _ (hF _) _ (hF _) _ (hF _) _ (hF _) _ (hF _) hsq hsum
  have hval : ∀ x, F x = F (rep77 1) * ![0, 1, -1, -1, 0, 0] (idx77 x) := fun x => by
    rw [hrep x]
    generalize idx77 x = i
    fin_cases i
    · simpa using h3
    · simp
    · simpa using h5
    · simpa using h6
    · simpa using h7
    · simpa using h8
  have h9 := hcorr 7
  have h10 : ∑ x : ZMod 77, (![0, 1, -1, -1, 0, 0] (idx77 (x + 7)) : ℤ) *
      ![0, 1, -1, -1, 0, 0] (idx77 x) = 9 := by decide +kernel
  have h11 : ∑ x, F (x + 7) * F x = 9 := by
    rw [← h10]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hval (x + 7), hval x]
    linear_combination (![0, 1, -1, -1, 0, 0] (idx77 (x + 7)) : ℤ) *
      ![0, 1, -1, -1, 0, 0] (idx77 x) * h4
  rw [h11, ite_eq_right (by decide)] at h9
  norm_num at h9

/-! ### The number of notes in each class -/

section Class

variable {w v : ℕ} [NeZero w] [NeZero v] (φ : ZMod n ≃+* ZMod w × ZMod v) (f : ZMod n → ℤ)

/-- The sum of `f` over the elements of class `j` modulo `w`, for `n = w v`, `w` prime to `v`. -/
def classSum (j : ZMod w) : ℤ := ∑ i, f (φ.symm (j, i))

theorem sum_classSum : ∑ j, classSum φ f j = ∑ y, f y := by
  rw [← φ.symm.toEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The class sums of a function with two correlations have two correlations. -/
theorem sum_classSum_mul {a b : ℤ} (hf : ∀ d, ∑ x, f (x + d) * f x = if d = 0 then a else b)
    (d : ZMod w) : ∑ j, classSum φ f (j + d) * classSum φ f j =
      if d = 0 then a + (v - 1) * b else v * b := by
  have h1 : ∀ j, classSum φ f (j + d) * classSum φ f j =
      ∑ c, ∑ i, f (φ.symm (j, i) + φ.symm (d, c)) * f (φ.symm (j, i)) := by
    intro j
    rw [Finset.sum_comm, classSum, classSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Equiv.sum_comp (Equiv.addLeft i)]
    simp only [← map_add, Prod.mk_add_mk, Equiv.coe_addLeft]
  have h2 : ∀ c, ∑ j, ∑ i, f (φ.symm (j, i) + φ.symm (d, c)) * f (φ.symm (j, i)) =
      if d = 0 ∧ c = 0 then a else b := fun c => by
    refine (sum_classSum φ fun y => f (y + φ.symm (d, c)) * f y).trans ((hf _).trans ?_)
    simp only [map_eq_zero_iff _ φ.symm.injective, Prod.mk_eq_zero]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm, Finset.sum_congr rfl fun c _ => h2 c]
  by_cases hd : d = 0
  · simp only [hd, true_and, ite_true]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod v)), Finset.sum_congr rfl fun c hc =>
      ite_eq_right (ne_of_mem_erase hc), Finset.sum_const, card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne v))]
    simp
  · simp [hd, ZMod.card]

end Class

/-! ### 165 notes -/

/-- The orbits of `i ↦ 9 i` on `ZMod 11`, numbered. -/
def idx11 (i : ZMod 11) : Fin 3 := if i = 0 then 0 else if i.val ∈ [1, 3, 4, 5, 9] then 1 else 2

/-- **165 notes.** -/
theorem onlyTrivialDifferenceSets_165 : OnlyTrivialDifferenceSets 165 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 41 ∧ l = 10 := by
    have : k ≤ 82 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro ⟨rfl, rfl⟩
  -- the translate kept by the multiplier
  obtain ⟨h, hh⟩ := exists_translate hA (p := 31) (a := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  set F : ZMod 165 → ℤ := fun x => ind A (x + h) with hF
  have hF31 : ∀ x, F (31 * x) = F x := fun x => by simpa [hF] using hh x
  have hF01 : ∀ x, F x = 0 ∨ F x = 1 := fun x => ind_eq_zero_or_one A _
  have hsumF : ∑ x, F x = 41 := sum_translate hA h
  have hcorrF : ∀ d, ∑ x, F (x + d) * F x = if d = 0 then ((41 : ℕ) : ℤ) else (10 : ℕ) :=
    sum_translate_mul hA h
  -- the number of notes in each class modulo 15
  let φ : ZMod 165 ≃+* ZMod 15 × ZMod 11 :=
    (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 15) (n := 11) (by norm_num))
  have hD1 := (sum_classSum φ F).trans hsumF
  have hD2 : ∑ j, classSum φ F j ^ 2 = 141 := by
    have := sum_classSum_mul φ F hcorrF 0
    simp only [add_zero, ← sq] at this
    rw [this]; norm_num
  have hD3 : ∀ j, 0 ≤ (classSum φ F j - 1) * (classSum φ F j - 5) := by
    intro j
    have h9 : ∀ i, F (φ.symm (j, 9 * i)) = F (φ.symm (j, i)) := fun i => by
      rw [← hF31 (φ.symm (j, i))]
      congr 1
      apply φ.injective
      rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply, map_ofNat]
      refine Prod.ext ?_ rfl
      change j = 31 * j
      rw [show (31 : ZMod 15) = 1 from rfl, one_mul]
    have hrep : ∀ i, F (φ.symm (j, i)) = F (φ.symm (j, ![0, 1, 2] (idx11 i))) := fun i => by
      have : ∀ i : ZMod 11, ∃ t < 5, ![0, 1, 2] (idx11 i) = 9 ^ t * i := by decide +kernel
      obtain ⟨t, -, ht⟩ := this i
      rw [ht, eq_of_pow_mul (F := fun i => F (φ.symm (j, i))) h9]
    have hc : ∀ i, (univ.filter fun x => idx11 x = i).card = ![1, 5, 5] i := by decide +kernel
    have h4 : classSum φ F j = _ := sum_eq_sum_reps hrep hc
    rw [Fin.sum_univ_three] at h4
    rw [h4]
    rcases hF01 (φ.symm (j, ![0, 1, 2] 0)) with h5 | h5 <;>
      rcases hF01 (φ.symm (j, ![0, 1, 2] 1)) with h6 | h6 <;>
        rcases hF01 (φ.symm (j, ![0, 1, 2] 2)) with h7 | h7 <;>
          rw [h5, h6, h7] <;> norm_num
  have h3 : ∑ j, (classSum φ F j - 1) * (classSum φ F j - 5) = -30 := by
    have h4 : ∀ j, (classSum φ F j - 1) * (classSum φ F j - 5) =
      classSum φ F j ^ 2 - 6 * classSum φ F j + 5 := fun j => by ring
    simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD1, hD2]
    simp [ZMod.card]
  have h4 := Finset.sum_nonneg fun j (_ : j ∈ univ) => hD3 j
  rw [h3] at h4
  norm_num at h4

/-! ### 105 and 195 notes: a self-conjugate prime -/

/-- Let `A` be a difference set on `w v` notes. If `p` is self-conjugate modulo `w` (`p ^ j = -1`),
the numbers of notes in the classes modulo `w` are all equal to `c` modulo `p`, when `p` divides the
two numbers of the hypothesis. The class sums are at least 0 and at most `v`. -/
theorem classSum_facts {w v : ℕ} [NeZero w] [NeZero v] (φ : ZMod n ≃+* ZMod w × ZMod v)
    {A : Finset (ZMod n)} {k l : ℕ} (hA : A.IsDifferenceSet n k l) {p j : ℕ} (hp : p.Prime)
    (hj : j ≠ 0) (hpj : (p : ZMod w) ^ j = -1) (c : ℤ) (h1 : (p : ℤ) ∣ k - l)
    (h2 : (p : ℤ) ∣ v * l - 2 * c * k + w * c ^ 2) (x : ZMod w) :
    (p : ℤ) ∣ classSum φ (ind A) x - c ∧ 0 ≤ classSum φ (ind A) x ∧ classSum φ (ind A) x ≤ v := by
  have hind : ∀ y, 0 ≤ ind A y ∧ ind A y ≤ 1 := fun y => by
    simp only [ind]; split_ifs <;> norm_num
  refine ⟨?_, Finset.sum_nonneg fun i _ => (hind _).1,
    (Finset.sum_le_sum fun i _ => (hind _).2).trans (by simp [ZMod.card])⟩
  have hsum : ∑ j, classSum φ (ind A) j = k := by rw [sum_classSum, sum_ind, hA.card]
  refine dvd_of_dvd_correlations (f := fun j => classSum φ (ind A) j - c) hp hj hpj (fun d => ?_) x
  have h3 : ∑ j, classSum φ (ind A) (j + d) = k :=
    (Equiv.sum_comp (Equiv.addRight d) _).trans hsum
  have h4 : ∀ j, (classSum φ (ind A) (j + d) - c) * (classSum φ (ind A) j - c) =
    classSum φ (ind A) (j + d) * classSum φ (ind A) j - c * classSum φ (ind A) (j + d)
      - c * classSum φ (ind A) j + c ^ 2 := fun j => by ring
  simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, hsum,
    sum_classSum_mul φ (ind A) (sum_ind_mul_of_isDifferenceSet hA)]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  split_ifs
  · convert dvd_add h1 h2 using 1; ring
  · convert h2 using 1; ring

/-- **105 notes.** -/
theorem onlyTrivialDifferenceSets_105 : OnlyTrivialDifferenceSets 105 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 40 ∧ l = 15 := by
    have : k ≤ 52 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro ⟨rfl, rfl⟩
  let φ : ZMod 105 ≃+* ZMod 21 × ZMod 5 :=
    (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 21) (n := 5) (by norm_num))
  have h3 := classSum_facts φ hA (p := 5) (j := 3) (by norm_num) (by norm_num) (by decide) 0
    (by norm_num) (by norm_num)
  -- each class has 0 or 5 notes, so the sum of the squares is five times the sum
  have h4 : ∀ j, classSum φ (ind A) (j + 0) * classSum φ (ind A) j = 5 * classSum φ (ind A) j := by
    intro j
    obtain ⟨⟨t, ht⟩, h5, h6⟩ := h3 j
    rw [add_zero]
    push_cast at ht h6
    rcases (by omega : classSum φ (ind A) j = 0 ∨ classSum φ (ind A) j = 5) with h | h <;> rw [h]
    norm_num
  have h5 := sum_classSum_mul φ (ind A) (sum_ind_mul_of_isDifferenceSet hA) 0
  simp_rw [h4, ← Finset.mul_sum, sum_classSum, sum_ind, hA.card] at h5
  norm_num at h5

/-- **195 notes.** -/
theorem onlyTrivialDifferenceSets_195 : OnlyTrivialDifferenceSets 195 := by
  refine onlyTrivialDifferenceSets_of_half fun A k l hA hk2 => ?_
  have h1 := hA.mul_sub_one_eq
  have h2 : k ≤ 1 ∨ k = 97 ∧ l = 48 := by
    have : k ≤ 97 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right ?_
  rintro ⟨rfl, rfl⟩
  let φ : ZMod 195 ≃+* ZMod 65 × ZMod 3 :=
    (ringEquivCongr (by norm_num)).trans (chineseRemainder (m := 65) (n := 3) (by norm_num))
  have h3 : ∀ j, classSum φ (ind A) j = 3 := by
    intro j
    have := classSum_facts φ hA (p := 7) (j := 6) (by norm_num) (by norm_num) (by decide) 3
      (by norm_num) (by norm_num) j
    push_cast at this
    omega
  have hsum := sum_classSum φ (ind A)
  rw [sum_ind, hA.card] at hsum
  simp [h3, ZMod.card] at hsum

end ZMod
