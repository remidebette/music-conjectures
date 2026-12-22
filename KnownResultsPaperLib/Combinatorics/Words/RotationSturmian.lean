module

public import PaperLibDropped.Combinatorics.Words.SturmianRotation
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Sturmian words are exactly the irrational rotation codings

A Sturmian word (`InfiniteWord.IsSturmianOneSided`, PaperLib) is an infinite word with exactly
`n + 1` factors of each length `n`. Code an irrational rotation of the circle by `θ ∈ (0, 1)`,
started at `x`, by writing `b` when the point lands in the arc of length `θ` just below `1` and
`a` otherwise (`IsLowerRotationCoding`, or `IsUpperRotationCoding` for the arc closed at the
other end; the definitions are PaperLib's, kept in `PaperLibDropped`).

**`InfiniteWord.isSturmianOneSided_iff_exists_rotation_coding`.** A word in two letters is
Sturmian exactly when it is such a coding of an irrational rotation, from any starting point.
PaperLib (`IsSturmianOneSided.exists_rotation_coding`, AI-written and agent-reviewed, in the
copy `PaperLibDropped/Combinatorics/Words/SturmianRotation.lean`) proves that a Sturmian word is
one; the converse, for every starting point `x`, is proved here. With PaperLib's
`isSturmianOneSided_iff_isBalancedWord_and_not_eventually_periodic` this completes the three-way
equivalence: Sturmian, balanced and aperiodic, irrational mechanical.

The proof is ours and elementary. In a rotation coding the letter `b` at time `k` is the jump
`F (k + 1) - F k` of `F k = ⌊x + k θ⌋` (or `⌈x + k θ⌉`), and `F k - k θ` stays in an interval of
length less than one (`discrepancy`). Two windows of the same length then hold numbers of `b`
that differ by less than two, hence by at most one (balance); and a word periodic from some
point on would make `F` grow by a fixed integer `m` every period `p`, forcing `p θ = m`, so `θ`
rational (aperiodicity).

**Musical reading.** Stack a generator interval without end, as a chain of fifths, and fold each
note back into the octave; write `b` when a step crosses the octave. With an irrational
generator, as a pure fifth (`log₂ (3/2)`) is, this is a rotation coding, so the word is Sturmian
(`MusicConjectures/Microtonal/FifthsSturmian.lean`). With a rational generator the word is
periodic, the case of maximally even scales (`KnownResults/Combinatorics/MaximallyEven/Mechanical.lean`).

## Sources

J. Berstel, P. Séébold, *Sturmian words*, ch. 2 of M. Lothaire, *Algebraic Combinatorics on
Words*, Cambridge Univ. Press 2002, https://doi.org/10.1017/CBO9781107326019.003: §2.1.2
"Mechanical words, rotations", and Thm 2.1.13 (Sturmian, balanced aperiodic and irrational
mechanical are equivalent).
-/

@[expose] public section

namespace InfiniteWord

variable {α : Type*}

/-- When each letter `b` of `w` is the jump `F (k + 1) - F k` of an integer sequence, the number
of `b` in a window is the rise of `F` across it. -/
theorem count_infSlice_eq_sub [DecidableEq α] {w : ℕ → α} {b : α} {F : ℕ → ℤ}
    (hF : ∀ k, ((if w k = b then 1 else 0 : ℕ) : ℤ) = F (k + 1) - F k) (i n : ℕ) :
    ((infSlice w i n).count b : ℤ) = F (i + n) - F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((infSlice w (i + n) 1).count b : ℤ) = F (i + n + 1) - F (i + n) := by
      rw [infSlice_one, ← hF]
      by_cases h : w (i + n) = b <;> simp [h]
    rw [infSlice_add, List.count_append, Nat.cast_add, ih, h1, ← add_assoc]
    ring

section Discrepancy

variable [DecidableEq α] {w : ℕ → α} {b : α} {F : ℕ → ℤ} {θ : ℝ}

/-- **Balance from bounded discrepancy.** If the letters `b` of `w` are the jumps of `F` and
`F k - k θ` stays within an interval of length less than one, `w` is `1`-balanced on `b`. -/
theorem isBalancedOnLetter_of_discrepancy
    (hF : ∀ k, ((if w k = b then 1 else 0 : ℕ) : ℤ) = F (k + 1) - F k)
    (hd : ∀ k l : ℕ, |((F k : ℝ) - k * θ) - ((F l : ℝ) - l * θ)| < 1) :
    IsBalancedOnLetter w b 1 := by
  rw [isBalancedOnLetter_iff]
  intro n i j
  rw [count_infSlice_eq_sub hF, count_infSlice_eq_sub hF]
  have h1 := abs_lt.1 (hd (i + n) (j + n))
  have h2 := abs_lt.1 (hd j i)
  have key : ((F (i + n) - F i - (F (j + n) - F j) : ℤ) : ℝ) < 2 := by
    push_cast at h1 h2 ⊢
    linarith [h1.2, h2.2]
  have : F (i + n) - F i - (F (j + n) - F j) < 2 := by exact_mod_cast key
  push_cast
  omega

/-- **Aperiodicity from bounded discrepancy.** If the letters `b` of `w` are the jumps of `F`,
`F k - k θ` stays within an interval of length less than one, and `θ` is irrational, `w` is not
periodic from any point on. -/
theorem not_isEventuallyPeriodicOneSided_of_discrepancy
    (hF : ∀ k, ((if w k = b then 1 else 0 : ℕ) : ℤ) = F (k + 1) - F k)
    (hd : ∀ k l : ℕ, |((F k : ℝ) - k * θ) - ((F l : ℝ) - l * θ)| < 1) (hθ : Irrational θ) :
    ¬ IsEventuallyPeriodicOneSided w := by
  rintro ⟨p, hp, N, hper⟩
  -- the rise of `F` over one period is the same from every point after `N`
  have hG : ∀ i, F (N + i + p) - F (N + i) = F (N + p) - F N := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e1 := hF (N + i + p)
      have e2 := hF (N + i)
      rw [show N + i + p = N + i + p from rfl, hper (N + i) (by omega)] at e1
      rw [show N + (i + 1) + p = N + i + p + 1 by omega, show N + (i + 1) = N + i + 1 by omega]
      linarith
  set m := F (N + p) - F N
  have hk : ∀ k : ℕ, F (N + k * p) = F N + k * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hG (k * p)
      rw [show N + (k + 1) * p = N + k * p + p by ring, ← sub_add_cancel (F (N + k * p + p))
        (F (N + k * p)), this, ih]
      push_cast; ring
  -- so `k (m - p θ)` stays in `(-1, 1)` for every `k`
  have hb : ∀ k : ℕ, |(k : ℝ) * ((m : ℝ) - p * θ)| < 1 := by
    intro k
    have := hd (N + k * p) N
    rw [hk k] at this
    push_cast at this
    convert this using 2
    ring
  have hzero : (m : ℝ) - p * θ = 0 := by
    by_contra hne
    obtain ⟨k, hk'⟩ := exists_nat_gt (1 / |(m : ℝ) - p * θ|)
    have hpos : 0 < |(m : ℝ) - p * θ| := abs_pos.2 hne
    have := hb k
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ hpos] at hk'
    linarith
  exact (hθ.natCast_mul (by omega : p ≠ 0)).ne_int m (by linarith)

end Discrepancy

section Codings

variable {x θ : ℝ}

/-- In a lower rotation coding, the letter `b` at time `k` is the jump of `⌊x + k θ⌋`. -/
theorem IsLowerRotationCoding.indicator_eq [DecidableEq α] {w : ℕ → α} {a b : α}
    (h : IsLowerRotationCoding w a b x θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    ((if w k = b then 1 else 0 : ℕ) : ℤ) = ⌊x + ((k + 1 : ℕ) : ℝ) * θ⌋ - ⌊x + (k : ℝ) * θ⌋ := by
  replace h := isLowerRotationCoding_iff.1 h
  set y := x + (k : ℝ) * θ
  have hy : x + ((k + 1 : ℕ) : ℝ) * θ = (Int.fract y + θ) + ⌊y⌋ := by
    rw [Int.fract]; push_cast; ring
  rw [hy, Int.floor_add_intCast, add_sub_cancel_right]
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  by_cases hb : w k = b
  · have : 1 - θ ≤ Int.fract y := ((h.2 k).2).1 hb
    simp only [hb, ↓reduceIte]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have : ¬ 1 - θ ≤ Int.fract y := fun h' => hb (((h.2 k).2).2 h')
    simp only [hb, ↓reduceIte]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

/-- In an upper rotation coding, the letter `b` at time `k` is the jump of `⌈x + k θ⌉`. -/
theorem IsUpperRotationCoding.indicator_eq [DecidableEq α] {w : ℕ → α} {a b : α}
    (h : IsUpperRotationCoding w a b x θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    ((if w k = b then 1 else 0 : ℕ) : ℤ) = ⌈x + ((k + 1 : ℕ) : ℝ) * θ⌉ - ⌈x + (k : ℝ) * θ⌉ := by
  replace h := isUpperRotationCoding_iff.1 h
  set y := x + (k : ℝ) * θ
  have hy : x + ((k + 1 : ℕ) : ℝ) * θ = (Int.fract y + θ) + ⌊y⌋ := by
    rw [Int.fract]; push_cast; ring
  have hc : ⌈y⌉ = ⌈Int.fract y⌉ + ⌊y⌋ := by rw [← Int.ceil_add_intCast, Int.fract_add_floor]
  rw [hy, Int.ceil_add_intCast, hc, add_sub_add_right_eq_sub]
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  by_cases hb : w k = b
  · simp only [hb, ↓reduceIte]
    rcases ((h.2 k).2).1 hb with h0 | hlt
    · rw [h0, zero_add, Int.ceil_zero, sub_zero]
      symm; rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    · have hpos : 0 < Int.fract y := by linarith
      have hc1 : ⌈Int.fract y⌉ = 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hc2 : ⌈Int.fract y + θ⌉ = 2 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [hc1, hc2]; norm_num
  · simp only [hb, ↓reduceIte]
    have hn := mt ((h.2 k).2).2 hb
    push Not at hn
    have hpos : 0 < Int.fract y := lt_of_le_of_ne hf0 (Ne.symm hn.1)
    have hc1 : ⌈Int.fract y⌉ = 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    have hc2 : ⌈Int.fract y + θ⌉ = 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [hn.2]
    rw [hc1, hc2]; norm_num

theorem floor_discrepancy (k l : ℕ) :
    |(((⌊x + (k : ℝ) * θ⌋ : ℤ) : ℝ) - k * θ) - (((⌊x + (l : ℝ) * θ⌋ : ℤ) : ℝ) - l * θ)| < 1 := by
  have := Int.floor_le (x + (k : ℝ) * θ)
  have := Int.lt_floor_add_one (x + (k : ℝ) * θ)
  have := Int.floor_le (x + (l : ℝ) * θ)
  have := Int.lt_floor_add_one (x + (l : ℝ) * θ)
  rw [abs_lt]; constructor <;> linarith

theorem ceil_discrepancy (k l : ℕ) :
    |(((⌈x + (k : ℝ) * θ⌉ : ℤ) : ℝ) - k * θ) - (((⌈x + (l : ℝ) * θ⌉ : ℤ) : ℝ) - l * θ)| < 1 := by
  have := Int.le_ceil (x + (k : ℝ) * θ)
  have := Int.ceil_lt_add_one (x + (k : ℝ) * θ)
  have := Int.le_ceil (x + (l : ℝ) * θ)
  have := Int.ceil_lt_add_one (x + (l : ℝ) * θ)
  rw [abs_lt]; constructor <;> linarith

/-- A word in two letters that is balanced on one of them is balanced. -/
theorem isBalancedWord_of_binary [DecidableEq α] {w : ℕ → α} {a b : α} (hab : a ≠ b)
    (hw : ∀ n : ℕ, w n = a ∨ w n = b) (hb : IsBalancedOnLetter w b 1) : IsBalancedWord w 1 := by
  rw [isBalancedWord_iff]
  intro c
  by_cases hcb : c = b
  · exact hcb ▸ hb
  by_cases hca : c = a
  · exact hca ▸ isBalancedOnLetter_of_binary hab.symm (fun n => (hw n).symm) hb
  rw [isBalancedOnLetter_iff]
  intro n i j
  have h0 : ∀ m, (infSlice w m n).count c = 0 := fun m => by
    rw [List.count_eq_zero]
    intro hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, hk, he⟩ := hx
    rw [getElem_infSlice] at he
    rcases hw (m + k) with h | h <;> rw [h] at he
    exacts [hca he.symm, hcb he.symm]
  simp [h0]

/-- **Irrational rotation codings are Sturmian**, from any starting point, lower or upper. -/
theorem isSturmianOneSided_of_rotation_coding [Finite α] [DecidableEq α] {w : ℕ → α} {a b : α}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ)
    (h : IsLowerRotationCoding w a b x θ ∨ IsUpperRotationCoding w a b x θ) :
    IsSturmianOneSided w := by
  have hab : a ≠ b := h.elim (fun h => (isLowerRotationCoding_iff.1 h).1) (fun h => (isUpperRotationCoding_iff.1 h).1)
  have hrange : ∀ n, w n = a ∨ w n = b := fun n => by
    rcases h with h | h
    · replace h := isLowerRotationCoding_iff.1 h
      by_cases hb : w n = b
      · exact Or.inr hb
      · exact Or.inl (((h.2 n).1).2 (by
          by_contra hlt; exact hb (((h.2 n).2).2 (not_lt.1 hlt))))
    · replace h := isUpperRotationCoding_iff.1 h
      by_cases hb : w n = b
      · exact Or.inr hb
      · refine Or.inl (((h.2 n).1).2 ?_)
        have hn := mt ((h.2 n).2).2 hb
        push Not at hn
        exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hn.1), hn.2⟩
  rw [isSturmianOneSided_iff_isBalancedWord_and_not_eventually_periodic]
  refine ⟨⟨a, b, hab, hrange⟩, ?_⟩
  rcases h with h | h
  · have hF := fun k => h.indicator_eq hθ0 hθ1 k
    exact ⟨isBalancedWord_of_binary hab hrange (isBalancedOnLetter_of_discrepancy hF floor_discrepancy),
      not_isEventuallyPeriodicOneSided_of_discrepancy hF floor_discrepancy hθ⟩
  · have hF := fun k => h.indicator_eq hθ0 hθ1 k
    exact ⟨isBalancedWord_of_binary hab hrange (isBalancedOnLetter_of_discrepancy hF ceil_discrepancy),
      not_isEventuallyPeriodicOneSided_of_discrepancy hF ceil_discrepancy hθ⟩

/-- **Sturmian words are the irrational rotation codings** (Berstel–Séébold, Thm 2.1.13): a word
in two letters `a ≠ b` is Sturmian exactly when it codes, lower or upper, a rotation of the
circle by an irrational `θ ∈ (0, 1)` from some starting point. -/
theorem isSturmianOneSided_iff_exists_rotation_coding [Finite α] [DecidableEq α] {w : ℕ → α}
    {a b : α} (hab : a ≠ b) (hrange : ∀ n, w n = a ∨ w n = b) :
    IsSturmianOneSided w ↔ ∃ x θ : ℝ, 0 < θ ∧ θ < 1 ∧ Irrational θ ∧
      (IsLowerRotationCoding w a b x θ ∨ IsUpperRotationCoding w a b x θ) := by
  constructor
  · intro hw
    obtain ⟨x, θ, -, -, h0, h1, hirr, -, hc⟩ := hw.exists_rotation_coding hab hrange
    exact ⟨x, θ, h0, h1, hirr, hc⟩
  · rintro ⟨x, θ, h0, h1, hirr, hc⟩
    exact isSturmianOneSided_of_rotation_coding h0 h1 hirr hc

end Codings

end InfiniteWord
