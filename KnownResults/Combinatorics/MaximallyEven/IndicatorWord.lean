module

public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The 0/1 word of a scale on the note clock: balanced exactly when maximally even

Walk up the note clock one step at a time and write `1` on a note of the scale, `0` elsewhere:
this is the *indicator word* of the scale (`indicator a`, a word indexed by `ℤ`). A word is
*balanced* (`IsBalanced`) when any two of its windows of the same length hold numbers of `1`s
that differ by at most one. The *lower mechanical word* of slope `d / c` and intercept given by
an integer `m` has letter `⌊(d (x + 1) - m - 1) / c⌋ - ⌊(d x - m - 1) / c⌋` at `x`.

Here (`isMaximallyEven_tfae`), for a scale `a` of `d` notes going once round a note clock of
`c ≥ d` notes in `d` steps (`IsCyclic`) and rising at each step (`StrictMono`), three conditions
are equivalent:

1. the scale is maximally even;
2. its indicator word is balanced;
3. its indicator word is a lower mechanical word of slope `d / c`.

Sources. E. D. Demaine, F. Gomez-Martin, H. Meijer, D. Rappaport, P. Taslakian, G. T. Toussaint,
T. Winograd, D. R. Wood, *The distance geometry of music*, Comput. Geom. 42 (2009) 429–454,
arXiv:0705.4085, Thm 4.1 p. 22 (arXiv pages), states the geometric form: the rhythms whose
`ℓ`-step distances all lie in `{⌊ℓ n / k⌋, ⌈ℓ n / k⌉}` are the rotations of the Clough–Douthett
rhythm. The form with words (balanced, mechanical, slope `d / c`) is target 2.2 of the closed
Tau Ceti roadmap 3456 (B. Koonce), copied in `notes/known/roadmap-3456/`.

Proof (ours). (1 ⇒ 3) by `isMaximallyEven_iff_exists_jFun` the scale is `⌊(c i + m) / d⌋`; the
point `x` is a note exactly when some multiple `c i` lies in `[d x - m, d x - m + d)`, there is at
most one as `d ≤ c`, and the number of multiples of `c` in that window is the floor difference
(`indicator_jFun`). (3 ⇒ 2) a window sum telescopes to a difference of two floors, which takes
at most two consecutive values for a fixed length. (2 ⇒ 1) needs only `StrictMono`: if two spans
of `k` steps were `σ ≥ τ + 2`, the window of length `τ + 1` from the lower note of the short span
holds `k + 1` notes, and the window of the same length just above the lower note of the long span
holds at most `k - 1`.

The names `indicator` and `IsBalanced` are ours; a balanced-word definition may later come from
Tau Ceti.
-/

@[expose] public section

namespace MaximallyEven

open Finset

open Classical in
/-- The 0/1 word marking the notes of the scale `a` on the note clock: `1` at a note of the
scale, `0` elsewhere. -/
noncomputable def indicator (a : ℤ → ℤ) (x : ℤ) : ℤ := if x ∈ Set.range a then 1 else 0

/-- A word on `ℤ` is balanced when two windows of the same length `n` have sums differing by at
most one. -/
def IsBalanced (w : ℤ → ℤ) : Prop :=
  ∀ (n : ℕ) (x y : ℤ), ∑ t ∈ range n, w (x + t) ≤ ∑ t ∈ range n, w (y + t) + 1

theorem indicator_of_mem {a : ℤ → ℤ} {x : ℤ} (h : x ∈ Set.range a) : indicator a x = 1 := by
  simp [indicator, h]

theorem indicator_of_notMem {a : ℤ → ℤ} {x : ℤ} (h : x ∉ Set.range a) : indicator a x = 0 := by
  simp [indicator, h]

theorem indicator_nonneg (a : ℤ → ℤ) (x : ℤ) : 0 ≤ indicator a x := by
  unfold indicator; split_ifs <;> norm_num

private theorem ediv_bounds {c : ℤ} (hc : 0 < c) (A : ℤ) : c * (A / c) ≤ A ∧ A < c * (A / c) + c := by
  have e := emod_add_mul_ediv' A c
  have r0 := Int.emod_nonneg A hc.ne'
  have r1 := Int.emod_lt_of_pos A hc
  constructor <;> linarith

/-- The indicator word of a J-function is the lower mechanical word of slope `d / c`. -/
theorem indicator_jFun {c d : ℤ} (hd : 0 < d) (hdc : d ≤ c) (m x : ℤ) :
    indicator (jFun c d m) x = (d * (x + 1) - m - 1) / c - (d * x - m - 1) / c := by
  have hc : 0 < c := lt_of_lt_of_le hd hdc
  set q := (d * x - m - 1) / c with hq
  set q' := (d * (x + 1) - m - 1) / c with hq'
  obtain ⟨b1, b2⟩ := ediv_bounds hc (d * x - m - 1)
  obtain ⟨b1', b2'⟩ := ediv_bounds hc (d * (x + 1) - m - 1)
  rw [← hq] at b1 b2
  rw [← hq'] at b1' b2'
  have h1 : q < q' + 1 := lt_of_mul_lt_mul_left (by linarith) hc.le
  have h2 : q' < q + 2 := lt_of_mul_lt_mul_left (by linarith) hc.le
  by_cases h : q' = q + 1
  · rw [indicator_of_mem ⟨q + 1, ?_⟩, h]
    · ring
    · rw [h] at b1' b2'
      unfold jFun
      exact ediv_eq_of_le_of_lt hd (by linarith) (by linarith)
  · have hqq : q' = q := by omega
    rw [indicator_of_notMem, hqq]
    · ring
    · rintro ⟨i, hi⟩
      unfold jFun at hi
      obtain ⟨e1, e2⟩ := ediv_bounds hd (c * i + m)
      rw [hi] at e1 e2
      rw [hqq] at b1' b2'
      have hi1 : q < i := lt_of_mul_lt_mul_left (by linarith) hc.le
      have : c * (q + 1) ≤ c * i := mul_le_mul_of_nonneg_left (by omega) hc.le
      linarith

/-- Window sums of a lower mechanical word of slope `d / c` telescope. -/
private theorem sum_mechanical {c d m : ℤ} (x : ℤ) (n : ℕ) :
    ∑ t ∈ range n, ((d * (x + t + 1) - m - 1) / c - (d * (x + t) - m - 1) / c) =
      (d * (x + n) - m - 1) / c - (d * x - m - 1) / c := by
  have := Finset.sum_range_sub (fun t : ℕ => (d * (x + t) - m - 1) / c) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [add_assoc]

/-- A lower mechanical word of slope `d / c` with `0 < c` is balanced. -/
theorem isBalanced_mechanical {c d : ℤ} (hc : 0 < c) (m : ℤ) :
    IsBalanced fun x => (d * (x + 1) - m - 1) / c - (d * x - m - 1) / c := by
  intro n x y
  have key : ∀ z, ∑ t ∈ range n, ((d * (z + t + 1) - m - 1) / c - (d * (z + t) - m - 1) / c) =
      ∑ t ∈ range n, (fun x => (d * (x + 1) - m - 1) / c - (d * x - m - 1) / c) (z + t) :=
    fun _ => rfl
  rw [← key, ← key, sum_mechanical, sum_mechanical]
  set A := d * x - m - 1
  set B := d * y - m - 1
  have eA : d * (x + n) - m - 1 = A + d * n := by ring
  have eB : d * (y + n) - m - 1 = B + d * n := by ring
  rw [eA, eB]
  obtain ⟨a1, a2⟩ := ediv_bounds hc A
  obtain ⟨a1', a2'⟩ := ediv_bounds hc (A + d * n)
  obtain ⟨b1, b2⟩ := ediv_bounds hc B
  obtain ⟨b1', b2'⟩ := ediv_bounds hc (B + d * n)
  have : (A + d * n) / c - A / c < (B + d * n) / c - B / c + 2 :=
    lt_of_mul_lt_mul_left (by linarith) hc.le
  omega

/-- A window of length `p + q` is a window of length `p` followed by one of length `q`. -/
private theorem sum_range_add_split (w : ℤ → ℤ) (x : ℤ) (p q : ℕ) :
    ∑ t ∈ range (p + q), w (x + t) =
      ∑ t ∈ range p, w (x + t) + ∑ t ∈ range q, w (x + p + t) := by
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast; rw [add_assoc]

/-- Between two consecutive notes of a rising scale there is exactly one note, the lower one. -/
private theorem sum_gap {a : ℤ → ℤ} (ha : StrictMono a) (j : ℤ) :
    ∑ t ∈ range (a (j + 1) - a j).toNat, indicator a (a j + t) = 1 := by
  have hlt := ha (lt_add_one j)
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (a (j + 1) - a j).toNat = g + 1 :=
    ⟨(a (j + 1) - a j).toNat - 1, by omega⟩
  rw [hg, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [indicator_of_mem ⟨j, rfl⟩]
  · intro t ht
    apply indicator_of_notMem
    rintro ⟨k, hk⟩
    have ht' := Finset.mem_range.1 ht
    have h1 : a j < a k := by rw [hk]; push_cast; omega
    have h2 : a k < a (j + 1) := by rw [hk]; push_cast; omega
    have := ha.lt_iff_lt.1 h1
    have := ha.lt_iff_lt.1 h2
    omega

/-- The window from a note up to (not including) the note `k` steps higher holds `k` notes. -/
private theorem sum_span {a : ℤ → ℤ} (ha : StrictMono a) (i : ℤ) :
    ∀ k : ℕ, ∑ t ∈ range (a (i + k) - a i).toNat, indicator a (a i + t) = k
  | 0 => by simp
  | k + 1 => by
    have h1 : a i ≤ a (i + k) := ha.monotone (by omega)
    have h2 := ha (lt_add_one (i + k))
    have e : (a (i + (k + 1 : ℕ)) - a i).toNat =
        (a (i + k) - a i).toNat + (a (i + k + 1) - a (i + k)).toNat := by
      push_cast; rw [← add_assoc]; omega
    rw [e, sum_range_add_split, sum_span ha i k]
    have e2 : a i + ((a (i + k) - a i).toNat : ℕ) = a (i + k) := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [e2, sum_gap ha]
    push_cast; ring

/-- Window sums of a nonnegative word grow with the length. -/
private theorem sum_le_sum_of_le {w : ℤ → ℤ} (hw : ∀ x, 0 ≤ w x) (x : ℤ) {p q : ℕ} (h : p ≤ q) :
    ∑ t ∈ range p, w (x + t) ≤ ∑ t ∈ range q, w (x + t) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun _ _ _ => hw _

/-- (2 ⇒ 1), for nonnegative steps. -/
private theorem span_le_of_isBalanced {a : ℤ → ℤ} (ha : StrictMono a)
    (hb : IsBalanced (indicator a)) (k : ℕ) (i j : ℤ) :
    span a k i ≤ span a k j + 1 := by
  unfold span
  by_contra hcon
  push Not at hcon
  have hj : a j ≤ a (j + k) := ha.monotone (by omega)
  set τ := (a (j + k) - a j).toNat with hτ
  set σ := (a (i + k) - a i).toNat with hσ
  have hτσ : τ + 1 ≤ σ - 1 := by omega
  -- the window of length `τ + 1` from `a j` holds `k + 1` notes
  have long : ∑ t ∈ range (τ + 1), indicator a (a j + t) = k + 1 := by
    rw [Finset.sum_range_succ, hτ, sum_span ha j k]
    rw [indicator_of_mem ⟨j + k, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩]
  -- the window of length `σ - 1` just above `a i` holds `k - 1` notes
  have hσ1 : σ = (σ - 1) + 1 := by omega
  have short : ∑ t ∈ range (σ - 1), indicator a (a i + 1 + t) + 1 = k := by
    have := sum_span ha i k
    rw [← hσ, hσ1, Finset.sum_range_succ'] at this
    rw [← this, indicator_of_mem ⟨i, by simp⟩]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast; ring_nf
  have mono := sum_le_sum_of_le (indicator_nonneg a) (a i + 1) hτσ
  have := hb (τ + 1) (a j) (a i + 1)
  omega

/-- (2 ⇒ 1): a rising scale whose indicator word is balanced is maximally even. -/
theorem isMaximallyEven_of_isBalanced {a : ℤ → ℤ} (ha : StrictMono a)
    (hb : IsBalanced (indicator a)) : IsMaximallyEven a := by
  intro k i j
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact span_le_of_isBalanced ha hb n i j
  · have := span_le_of_isBalanced ha hb n (j + -n) (i + -n)
    unfold span at this ⊢
    rw [show j + -(n : ℤ) + n = j by ring, show i + -(n : ℤ) + n = i by ring] at this
    linarith

/-- **Demaine et al., Thm 4.1** (2009, p. 22 of arXiv:0705.4085), in the word form of target 2.2
of the Tau Ceti roadmap 3456: for a rising scale of `d` notes going once round a note clock of
`c ≥ d` notes, being maximally even, having a balanced indicator word, and having as indicator
word a lower mechanical word of slope `d / c` are equivalent. -/
theorem isMaximallyEven_tfae {c d : ℤ} {a : ℤ → ℤ} (hd : 0 < d) (hdc : d ≤ c)
    (hc : IsCyclic c d a) (ha : StrictMono a) :
    List.TFAE [IsMaximallyEven a, IsBalanced (indicator a),
      ∃ m : ℤ, ∀ x, indicator a x = (d * (x + 1) - m - 1) / c - (d * x - m - 1) / c] := by
  tfae_have 1 → 3 := by
    intro hme
    obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).1 hme
    refine ⟨m, fun x => ?_⟩
    rw [show a = jFun c d m from funext hm]
    exact indicator_jFun hd hdc m x
  tfae_have 3 → 2 := by
    rintro ⟨m, hm⟩
    rw [show indicator a = _ from funext hm]
    exact isBalanced_mechanical (lt_of_lt_of_le hd hdc) m
  tfae_have 2 → 1 := isMaximallyEven_of_isBalanced ha
  tfae_finish

end MaximallyEven
