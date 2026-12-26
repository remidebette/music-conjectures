module

public import MusicConjectures.Chords.BCIPrimitive
public import KnownResults.Combinatorics.Additive.CyclicMultiplier

/-!
# No difference sets on 70, 154 and 165 notes

A chord `A` on `n` notes is a *difference set* when every interval `d ≠ 0` occurs the same number of
times as a difference of two of its notes. A chord with at most one note, or at least `n - 1`, is
one. `OnlyTrivialDifferenceSets n` says that there are no others. It is proved here for `n = 70`,
`154` and `165` (`onlyTrivialDifferenceSets_70`, …), and for `n - 1` prime
(`onlyTrivialDifferenceSets_of_prime`).

A difference set with `k ≤ n / 2` notes, `1 < k`, would have 24, 18 or 41 notes. The proofs use
multipliers (`KnownResults/Combinatorics/Additive/CyclicMultiplier.lean`):

* *70 = 2 · 35 and 154 = 2 · 77* (`exists_signed`). The difference of the chord and of its slide by
  half an octave, on the even notes, is a function `F` on `ZMod 35` or `ZMod 77` with values
  `-1`, `0`, `1`, whose correlations are 16 at 0 and 0 elsewhere. Some translate of `F` is constant
  on the orbits of `x ↦ 2 x`. The sizes of these orbits exclude 35, and one correlation excludes 77.
* *165 = 15 · 11.* Some translate of the chord is kept by `x ↦ 31 x`. So the number `d` of its notes
  in a class modulo 15 is 0 or 1 modulo 5, and `(d - 1) (d - 5) ≥ 0`. The sum of these fifteen
  numbers is `-30`.

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, section 7.
-/

@[expose] public section

open Finset

namespace OrbitCover.TwicePrime

/-- The only difference sets on `n` notes have at most one note, or at least `n - 1`. -/
def OnlyTrivialDifferenceSets (n : ℕ) [NeZero n] : Prop :=
  ∀ (A : Finset (ZMod n)) (l : ℕ), (∀ d : ZMod n, d ≠ 0 → diffCount A d = l) →
    A.card ≤ 1 ∨ n - 1 ≤ A.card

variable {n : ℕ} [NeZero n]

/-- Counting the differences of a chord. -/
theorem sum_diffCount (A : Finset (ZMod n)) : ∑ d, diffCount A d = A.card * A.card := by
  have h1 : ∀ d, diffCount A d = ∑ a ∈ A, if a - d ∈ A then 1 else 0 := fun d => by
    rw [diffCount, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_const_nat (m := A.card)]
  intro a _
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun d _ => a - d) (fun d hd => (Finset.mem_filter.1 hd).2)
    (fun d _ d' _ h => sub_right_injective h) fun b hb => ⟨a - b, ?_, sub_sub_cancel a b⟩
  simpa using hb

omit [NeZero n] in
theorem diffCount_zero (A : Finset (ZMod n)) : diffCount A 0 = A.card := by simp [diffCount]

/-- The relation between the number of notes of a difference set and its index. -/
theorem card_mul_card_of_diffCount_eq {A : Finset (ZMod n)} {l : ℕ}
    (hl : ∀ d : ZMod n, d ≠ 0 → diffCount A d = l) :
    A.card + (n - 1) * l = A.card * A.card := by
  have h1 := sum_diffCount A
  rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    Finset.sum_congr rfl fun d hd => hl d (Finset.ne_of_mem_erase hd), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul,
    diffCount_zero] at h1

/-- **For `n - 1` prime, a chord that is a difference set is trivial.** -/
theorem onlyTrivialDifferenceSets_of_prime (hn : (n - 1).Prime) : OnlyTrivialDifferenceSets n := by
  intro A l hl
  have h1 := card_mul_card_of_diffCount_eq hl
  by_contra! h
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
  rw [hm] at h1 h
  have h3 : n - 1 ∣ (m + 1) * m := ⟨l, by linarith [mul_add_one (m + 1) m]⟩
  rcases (Nat.Prime.dvd_mul hn).1 h3 with h4 | h4
  · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

/-- The indicator function of a chord. -/
def ind (A : Finset (ZMod n)) (x : ZMod n) : ℤ := if x ∈ A then 1 else 0

theorem sum_ind (A : Finset (ZMod n)) : ∑ x, ind A x = A.card := by simp [ind]

/-- The correlations of the indicator function count the differences. -/
theorem sum_ind_mul (A : Finset (ZMod n)) (d : ZMod n) :
    ∑ x, ind A (x + d) * ind A x = diffCount A d := by
  rw [← (Equiv.subRight d).sum_comp, diffCount, Finset.card_filter, Nat.cast_sum]
  simp only [Equiv.subRight_apply, sub_add_cancel, ind]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  rw [Finset.sum_eq_zero (s := univ.filter (· ∉ A))
    fun x hx => by rw [ite_eq_right (mem_filter.1 hx).2, zero_mul], add_zero,
    Finset.filter_mem_eq_inter, univ_inter]
  exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul]; push_cast; rfl

/-- It is enough to look at the chords with at most `n / 2` notes. -/
theorem onlyTrivialDifferenceSets_of_half
    (h : ∀ (A : Finset (ZMod n)) (l : ℕ), (∀ d : ZMod n, d ≠ 0 → diffCount A d = l) →
      2 * A.card ≤ n → A.card ≤ 1) : OnlyTrivialDifferenceSets n := by
  intro A l hl
  rcases le_or_gt (2 * A.card) n with h1 | h1
  · exact .inl (h A l hl h1)
  have hc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, ZMod.card]
  have hle : A.card ≤ n := (Finset.card_le_univ A).trans_eq (ZMod.card n)
  have h2 : ∀ d, (diffCount Aᶜ d : ℤ) = n - 2 * A.card + diffCount A d := fun d => by
    have hi : ∀ x, ind Aᶜ x = 1 - ind A x := fun x => by
      by_cases hx : x ∈ A <;> simp [ind, hx]
    have hs : ∑ x, ind A (x + d) = A.card :=
      (Equiv.sum_comp (Equiv.addRight d) (ind A)).trans (sum_ind A)
    rw [← sum_ind_mul, ← sum_ind_mul]
    simp_rw [hi, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib, sum_ind, hs]
    simp
    ring
  have h3 := h Aᶜ (n - 2 * A.card + l : ℤ).toNat (fun d hd => by
    have := h2 d
    rw [hl d hd] at this
    omega) (by omega)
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

/-- **A difference set on `2 w` notes, `w` odd, with `k - l = 16`** gives a function on `ZMod w`
with values `-1`, `0`, `1`, with the correlation 16 at 0 and 0 elsewhere, and constant on the
orbits of `x ↦ 2 x`. -/
theorem exists_signed [NeZero (2 * w)] (hw : Odd w) {A : Finset (ZMod (2 * w))} {l : ℕ}
    (hl : ∀ d, d ≠ 0 → diffCount A d = l) (hk : A.card = l + 16) :
    ∃ F : ZMod w → ℤ, (∀ x, F x ∈ Icc (-1 : ℤ) 1) ∧ (∀ x, F (2 * x) = F x) ∧
      (∀ d, ∑ x, F (x + d) * F x = if d = 0 then 16 else 0) ∧ (∑ x, F x) ^ 2 = 16 := by
  set f := ind A
  have hf : ∀ y, f y = 0 ∨ f y = 1 := fun y => by simp only [f, ind]; split_ifs <;> simp
  set F : ZMod w → ℤ := fun x => f (evenNote x) - f (evenNote x + w) with hF
  have hcorr : ∀ d, ∑ x, F (x + d) * F x = if d = 0 then 16 else 0 := by
    intro d
    have h1 := sum_ind_mul A (evenNote d)
    have h2 := sum_ind_mul A (evenNote d + w)
    rw [sum_eq_sum_evenNote hw] at h1 h2
    have h3 : ∑ x, F (x + d) * F x =
        (diffCount A (evenNote d) : ℤ) - diffCount A (evenNote d + w) := by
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
    have h0 : evenNote (0 : ZMod w) = 0 := by simp [evenNote]
    have h4 : evenNote d + (w : ZMod (2 * w)) ≠ 0 := h0 ▸ evenNote_add_half_ne hw d 0
    rw [h3, hl _ h4]
    split_ifs with h
    · rw [h, h0, diffCount_zero, hk]; push_cast; ring
    · rw [hl _ fun h5 => h (evenNote_injective (h5.trans h0.symm)), sub_self]
  have hsum : (∑ x, F x) ^ 2 = 16 := by rw [← sum_sum_mul]; simp [hcorr]
  have h2w : Nat.Coprime 2 w := (Nat.coprime_two_left).2 hw
  obtain ⟨h, hh⟩ := ZMod.exists_forall_mul_add_eq_of_prime_pow (f := F) (p := 2) (a := 4) (l := 0)
    Nat.prime_two h2w (dvd_zero _) (fun d => by rw [hcorr]; norm_num) (by
      have h1 : IsUnit (((∑ x, F x : ℤ) : ZMod w) ^ 2) := by
        rw [← Int.cast_pow, hsum]
        have := (ZMod.isUnit_iff_coprime (2 ^ 4) w).2 (h2w.pow_left 4)
        norm_num at this ⊢
        exact this
      exact (isUnit_pow_iff two_ne_zero).1 h1)
  refine ⟨fun x => F (x + h), fun x => ?_, fun x => by simpa using hh x, fun d => ?_, ?_⟩
  · rw [Finset.mem_Icc]
    rcases hf (evenNote (x + h)) with h1 | h1 <;> rcases hf (evenNote (x + h) + w) with h2 | h2 <;>
      simp only [hF, h1, h2] <;> norm_num
  · rw [← hcorr d, ← Equiv.sum_comp (Equiv.addRight h) fun x => F (x + d) * F x]
    exact Finset.sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_right_comm]
  · rw [← hsum]
    exact congrArg (· ^ 2) (Equiv.sum_comp (Equiv.addRight h) F)

end Even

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
  refine onlyTrivialDifferenceSets_of_half fun A l hl hA => ?_
  have h1 := card_mul_card_of_diffCount_eq hl
  have h2 : A.card ≤ 1 ∨ A.card = l + 16 := by
    generalize A.card = k at *
    have : k ≤ 35 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right fun hk => ?_
  obtain ⟨F, hF, hF2, hcorr, hsum⟩ := exists_signed (w := 35) (by decide) hl hk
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
  refine onlyTrivialDifferenceSets_of_half fun A l hl hA => ?_
  have h1 := card_mul_card_of_diffCount_eq hl
  have h2 : A.card ≤ 1 ∨ A.card = l + 16 := by
    generalize A.card = k at *
    have : k ≤ 77 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right fun hk => ?_
  obtain ⟨F, hF, hF2, hcorr, hsum⟩ := exists_signed (w := 77) (by decide) hl hk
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

/-! ### 165 notes -/

/-- The note that is `j` modulo 15 and `i` modulo 11. -/
def note165 (j : ZMod 15) (i : ZMod 11) : ZMod 165 := ((121 * j.val + 45 * i.val : ℕ) : ZMod 165)

/-- The orbits of `i ↦ 9 i` on `ZMod 11`, numbered. -/
def idx11 (i : ZMod 11) : Fin 3 := if i = 0 then 0 else if i.val ∈ [1, 3, 4, 5, 9] then 1 else 2

theorem sum_note165 (g : ZMod 165 → ℤ) : ∑ y, g y = ∑ j, ∑ i, g (note165 j i) := by
  have h1 : ∀ y : ZMod 165, note165 (y.val : ZMod 15) (y.val : ZMod 11) = y := by decide +kernel
  have h2 : Function.Bijective fun x : ZMod 15 × ZMod 11 => note165 x.1 x.2 :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ⟨(_, _), h1 y⟩, by
      simp [ZMod.card]⟩
  rw [← h2.sum_comp, Fintype.sum_prod_type]

/-- **165 notes.** -/
theorem onlyTrivialDifferenceSets_165 : OnlyTrivialDifferenceSets 165 := by
  refine onlyTrivialDifferenceSets_of_half fun A l hl hA => ?_
  have h1 := card_mul_card_of_diffCount_eq hl
  have h2 : A.card ≤ 1 ∨ A.card = 41 ∧ l = 10 := by
    generalize A.card = k at *
    have : k ≤ 82 := by omega
    interval_cases k <;> omega
  refine h2.resolve_right fun ⟨hk, hl10⟩ => ?_
  have hcorr : ∀ d, ∑ x, ind A (x + d) * ind A x = (if d = 0 then 31 else 0) + 10 := fun d => by
    rw [sum_ind_mul]
    split_ifs with h
    · rw [h, diffCount_zero, hk]; norm_num
    · rw [hl d h, hl10]; norm_num
  have hsum : ∑ x, ind A x = 41 := by rw [sum_ind, hk]; norm_num
  obtain ⟨h, hh⟩ := ZMod.exists_forall_mul_add_eq_of_prime (f := ind A) (p := 31) (l := 10)
    (by norm_num) (by norm_num) (by rw [hsum]; norm_num) (by simpa using hcorr) (by
      rw [hsum]
      exact (ZMod.isUnit_iff_coprime 41 165).2 (by norm_num))
  -- the translate kept by the multiplier
  set F : ZMod 165 → ℤ := fun x => ind A (x + h) with hF
  have hF31 : ∀ x, F (31 * x) = F x := fun x => by simpa [hF] using hh x
  have hF01 : ∀ x, F x = 0 ∨ F x = 1 := fun x => by
    simp only [hF, ind]; split_ifs <;> simp
  have hsumF : ∑ x, F x = 41 := (Equiv.sum_comp (Equiv.addRight h) (ind A)).trans hsum
  have hcorrF : ∀ d, ∑ x, F (x + d) * F x = (if d = 0 then 31 else 0) + 10 := fun d => by
    rw [← hcorr d, ← Equiv.sum_comp (Equiv.addRight h) fun x => ind A (x + d) * ind A x]
    exact Finset.sum_congr rfl fun x _ => by simp only [hF, Equiv.coe_addRight, add_right_comm]
  -- the number of notes in each class modulo 15
  set D : ZMod 15 → ℤ := fun j => ∑ i, F (note165 j i) with hD
  have hD1 : ∑ j, D j = 41 := by rw [← hsumF, sum_note165]
  have hD2 : ∑ j, D j ^ 2 = 141 := by
    have hadd : ∀ j i c, note165 j (i + c) = note165 j i + note165 0 c := by decide +kernel
    have h3 : ∀ j, D j ^ 2 = ∑ c, ∑ i, F (note165 j i + note165 0 c) * F (note165 j i) := by
      intro j
      rw [hD, ← sum_sum_mul fun i => F (note165 j i)]
      simp_rw [hadd]
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_comm, Finset.sum_congr rfl fun c _ =>
      (sum_note165 fun y => F (y + note165 0 c) * F y).symm.trans (hcorrF _)]
    decide +kernel
  have hD3 : ∀ j, 0 ≤ (D j - 1) * (D j - 5) := by
    intro j
    have h9 : ∀ j i, note165 j (9 * i) = 31 * note165 j i := by decide +kernel
    have hrep : ∀ i, F (note165 j i) = F (note165 j (![0, 1, 2] (idx11 i))) := fun i => by
      have : ∀ i : ZMod 11, ∃ t < 5, ![0, 1, 2] (idx11 i) = 9 ^ t * i := by decide +kernel
      obtain ⟨t, -, ht⟩ := this i
      rw [ht, eq_of_pow_mul (F := fun i => F (note165 j i)) fun i => by rw [h9, hF31]]
    have hc : ∀ i, (univ.filter fun x => idx11 x = i).card = ![1, 5, 5] i := by decide +kernel
    have h4 : D j = _ := sum_eq_sum_reps hrep hc
    rw [Fin.sum_univ_three] at h4
    rw [h4]
    rcases hF01 (note165 j (![0, 1, 2] 0)) with h5 | h5 <;>
      rcases hF01 (note165 j (![0, 1, 2] 1)) with h6 | h6 <;>
        rcases hF01 (note165 j (![0, 1, 2] 2)) with h7 | h7 <;>
          rw [h5, h6, h7] <;> norm_num
  have h3 : ∑ j, (D j - 1) * (D j - 5) = -30 := by
    have h4 : ∀ j, (D j - 1) * (D j - 5) = D j ^ 2 - 6 * D j + 5 := fun j => by ring
    simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD1, hD2]
    simp [ZMod.card]
  have h4 := Finset.sum_nonneg fun j (_ : j ∈ univ) => hD3 j
  rw [h3] at h4
  norm_num at h4

end OrbitCover.TwicePrime
