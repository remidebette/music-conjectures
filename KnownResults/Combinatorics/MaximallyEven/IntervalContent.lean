module

public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# How many intervals of each size a maximally even scale has

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811 (pages of the journal):

* Lemma 1.2, p. 103 (cited in the proof of Thm 1.11): the `d` intervals spanning `k` scale steps
  add up to `k` turns of the note clock, `c k` steps of it;
* Cor. 1.1 and 1.2, p. 102 (with Lemma 1.9, p. 107): in a maximally even set, an interval
  spanning `k` scale steps has `⌊c k / d⌋` or `⌊c k / d⌋ + 1` steps of the note clock;
* **Thm 1.11, pp. 117–118**: write `c k = d q + r` with `0 ≤ r < d`; of the `d` intervals
  spanning `k` scale steps, `r` have size `q + 1` and `d - r` have size `q` (and, by the
  complement, `r` intervals spanning `d - k` steps have size `c - q - 1`, `d - r` have `c - q`).

The sum is also Lemma 2 of J. Clough and G. Myerson, *Variety and multiplicity in diatonic
systems*, J. Music Theory 29 (1985) 249–270, https://doi.org/10.2307/843615 (p. 263:
every step of the note clock lies inside exactly `k` of the intervals spanning `k` scale steps).

Here, with the scales of `Defs.lean` (`a : ℤ → ℤ`, going round the note clock in `d` steps):

* `IsCyclic.sum_span`: the `d` intervals spanning `k` steps, from the notes `0, …, d - 1`, add up
  to `c k`; any `k : ℤ`, any scale going round in `d` steps, maximally even or not;
* `IsMaximallyEven.span_mem`: in a maximally even scale, each of them is `c k / d` (floor) or
  one more;
* `IsMaximallyEven.card_span_eq_add_one` and `IsMaximallyEven.card_span_eq` (Thm 1.11): exactly
  `c k % d` of them are the larger size and `d - c k % d` the smaller.

Differences from the paper: the paper takes `0 < k < d` and pitch-class sets; here `k` is any
integer and the intervals are counted from the notes `0, …, d - 1` of the endless scale (one turn).
The complement half of Thm 1.11 (its Lemma 1.16, p. 117) is the same statement for `-k` or
`d - k` and is not stated apart. The proofs are ours: the bound through the defect of `Defs.lean`,
the count by summing, as in the paper.
-/

@[expose] public section

namespace MaximallyEven

open Finset

variable {c : ℤ} {a : ℤ → ℤ}

/-- In a maximally even scale, an interval spanning `k` steps has `⌊c k / d⌋` steps of the note clock or one
more (Clough and Douthett, Cor. 1.1 and 1.2, p. 102). -/
theorem IsMaximallyEven.span_mem {d : ℤ} (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (k i : ℤ) :
    c * k / d ≤ span a k i ∧ span a k i ≤ c * k / d + 1 := by
  have e := defect_add_sub c d a k i
  have w1 := hme.defect_sub_lt hd hc (i + k) i
  have w2 := hme.defect_sub_lt hd hc i (i + k)
  have em := emod_add_mul_ediv' (c * k) d
  have r0 := Int.emod_nonneg (c * k) hd.ne'
  have r1 := Int.emod_lt_of_pos (c * k) hd
  constructor
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left (show span a k i + 1 ≤ c * k / d by omega) hd.le
    linarith
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left (show c * k / d + 2 ≤ span a k i by omega) hd.le
    linarith

variable {d : ℕ}

/-- Moving the start of a turn one note up adds one turn of the note clock to the sum of the notes. -/
theorem IsCyclic.sum_add_one (hc : IsCyclic c d a) (k : ℤ) :
    ∑ i ∈ range d, a ((i : ℤ) + (k + 1)) = ∑ i ∈ range d, a ((i : ℤ) + k) + c := by
  have h1 := sum_range_succ (fun i : ℕ => a ((i : ℤ) + k)) d
  have h2 := sum_range_succ' (fun i : ℕ => a ((i : ℤ) + k)) d
  have e : ∑ i ∈ range d, a (((i + 1 : ℕ) : ℤ) + k) = ∑ i ∈ range d, a ((i : ℤ) + (k + 1)) :=
    sum_congr rfl fun i _ => by congr 1; push_cast; ring
  have h0 : a (((0 : ℕ) : ℤ) + k) = a k := by simp
  have hdk : a ((d : ℤ) + k) = a k + c := by rw [add_comm (d : ℤ) k]; exact hc k
  linear_combination -e + h1 - h2 - h0 + hdk

/-- The notes of one turn, all moved `k` steps up, add up to `c k` more. -/
theorem IsCyclic.sum_add (hc : IsCyclic c d a) (k : ℤ) :
    ∑ i ∈ range d, a ((i : ℤ) + k) = ∑ i ∈ range d, a ((i : ℤ) + 0) + c * k := by
  induction k with
  | zero => ring
  | succ n ih => rw [hc.sum_add_one, ih]; ring
  | pred n ih =>
    have h := hc.sum_add_one (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at h
    linear_combination -h

/-- **The intervals spanning `k` steps add up to `k` turns** (Clough and Douthett, Lemma 1.2,
p. 103; Clough and Myerson, Lemma 2, p. 263): over one turn of any scale going round the note clock in
`d` steps, the sizes of the intervals spanning `k` scale steps add up to `c k`. -/
theorem IsCyclic.sum_span (hc : IsCyclic c d a) (k : ℤ) :
    ∑ i ∈ range d, span a k i = c * k := by
  unfold span
  rw [sum_sub_distrib, hc.sum_add k]
  have h0 : ∑ i ∈ range d, a ((i : ℤ) + 0) = ∑ i ∈ range d, a (i : ℤ) :=
    sum_congr rfl fun i _ => by rw [add_zero]
  rw [h0]
  ring

/-- **Clough and Douthett, Thm 1.11** (1991, pp. 117–118), larger size: in a maximally even
scale, `c k % d` of the `d` intervals spanning `k` steps (from the notes of one turn) have
`⌊c k / d⌋ + 1` steps of the note clock. -/
theorem IsMaximallyEven.card_span_eq_add_one (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (k : ℤ) :
    (((range d).filter (fun i : ℕ => span a k i = c * k / d + 1)).card : ℤ) = c * k % d := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hsum := hc.sum_span k
  have hpt : ∀ i ∈ range d, span a k i =
      c * k / d + (if span a k i = c * k / d + 1 then (1 : ℤ) else 0) := by
    intro i _
    have hb := hme.span_mem hd' hc k i
    generalize c * k / (d : ℤ) = q at hb ⊢
    split_ifs with h
    · exact h
    · omega
  rw [sum_congr rfl hpt, sum_add_distrib, sum_const, card_range, sum_boole] at hsum
  have em := emod_add_mul_ediv' (c * k) d
  simp only [nsmul_eq_mul] at hsum
  linarith

/-- **Clough and Douthett, Thm 1.11** (1991, pp. 117–118), smaller size: the other
`d - c k % d` intervals spanning `k` steps have `⌊c k / d⌋` steps of the note clock. -/
theorem IsMaximallyEven.card_span_eq (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (k : ℤ) :
    (((range d).filter (fun i : ℕ => span a k i = c * k / d)).card : ℤ) = d - c * k % d := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h1 := hme.card_span_eq_add_one hd hc k
  have hf : (range d).filter (fun i : ℕ => span a k i = c * k / d) =
      (range d).filter (fun i : ℕ => ¬ span a k i = c * k / d + 1) := by
    apply filter_congr
    intro i _
    have hb := hme.span_mem hd' hc k i
    generalize c * k / (d : ℤ) = q at hb ⊢
    constructor <;> intro h <;> omega
  have h2 := card_filter_add_card_filter_not (s := range d)
    (fun i : ℕ => span a k i = c * k / d + 1)
  rw [card_range] at h2
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h2
  push_cast at h3
  rw [hf]
  linarith

/-- Seven notes out of twelve, intervals spanning two steps (thirds): `12 · 2 = 7 · 3 + 3`, so
three of the seven thirds have four semitones (major) and four have three (minor). -/
example : (12 * 2 : ℤ) / 7 = 3 ∧ (12 * 2 : ℤ) % 7 = 3 := by decide +kernel

end MaximallyEven
