module

public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Myhill's property: a maximally even scale has it exactly when `c` and `d` are coprime

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811:

* Def. 1.12, p. 103, *Myhill's property*: every nonzero spectrum has exactly two elements (every
  interval spanning `k` scale steps, `d ∤ k`, comes in exactly two sizes);
* Lemma 1.3, p. 103: when `gcd(c, d) = 1`, no nonzero spectrum of a maximally even set is a single
  size;
* Thm 3.1 (A), (B), pp. 148–149: for maximally even sets, `gcd(c, d) = 1` exactly when the set
  has Myhill's property; `gcd(c, d) = d` exactly when every spectrum is a single size;
* Thm 1.11, p. 117 (in `IntervalContent.lean`): if `c k = d q + r`, `0 ≤ r < d`, then of the `d`
  intervals spanning `k` steps, `r` have size `q + 1` and `d - r` have size `q`.

Here:

* `IsMaximallyEven.span_eq_iff_dvd`: in a maximally even scale, all the intervals spanning `k`
  steps have one size exactly when `d ∣ c k` (and that size is then `c k / d`): the one-size
  spectra are the multiples of `d / gcd(c, d)`, which contains Lemma 1.3 and Thm 3.1 (B);
* `IsMaximallyEven.hasMyhillProperty_iff`: a maximally even scale has Myhill's property exactly
  when `c` and `d` are coprime (`IsCoprime c d`, Bézout over `ℤ`), the first equivalence of
  Thm 3.1 (A).

The paper has Myhill's property from J. Clough and G. Myerson, *Variety and multiplicity in
diatonic systems*, J. Music Theory 29 (1985) 249–270, https://doi.org/10.2307/843615 (the
property and Myhill's conjecture p. 262; Clough–Douthett, p. 100, call the construction of
their Thm 1.1, p. 99, the Clough–Myerson algorithm, and their Lemmas 1.4–1.5, p. 103, are proved
there). The proof of Clough–Myerson's Thm 2, p. 264, shows that Myhill's property forces
`gcd(c, d) = 1` for scales whose steps have two consecutive sizes, which maximally even scales
have: the direction "Myhill ⇒ coprime" of `hasMyhillProperty_iff`; their Thm 4, pp. 266–267,
gives the other direction for the scale `⌊k c / d⌋`. Myhill's property alone does not make a
scale maximally even (three adjacent notes on a note clock of seven have it); it is not stated
here. The proofs are ours, through the defect of `Defs.lean`.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ} {a : ℤ → ℤ}

/-- Myhill's property (Clough and Douthett 1991, Def. 1.12, p. 103): every interval spanning a
number of scale steps that is not a whole number of turns comes in exactly two sizes. -/
def HasMyhillProperty (d : ℤ) (a : ℤ → ℤ) : Prop :=
  ∀ k, ¬ d ∣ k → (∃ i j, span a k i ≠ span a k j) ∧
    ∀ i j l, span a k i = span a k j ∨ span a k i = span a k l ∨ span a k j = span a k l

/-- In a maximally even scale, the intervals spanning `k` steps all have one size exactly when
`d ∣ c k`. -/
theorem IsMaximallyEven.span_eq_iff_dvd (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (k : ℤ) : (∀ i j, span a k i = span a k j) ↔ d ∣ c * k := by
  constructor
  · intro h
    have hstep : ∀ i, defect c d a (i + k) = defect c d a i + (d * span a k 0 - c * k) := by
      intro i
      have := defect_add_sub c d a k i
      rw [h i 0] at this
      linear_combination this
    have hiter : ∀ n : ℕ,
        defect c d a ((n : ℤ) * k) = defect c d a 0 + n * (d * span a k 0 - c * k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k by push_cast; ring, hstep, ih]
        push_cast; ring
    obtain ⟨M, hM⟩ := exists_nat_add_one_eq hd
    have h1 := hiter (M + 1)
    rw [show ((M + 1 : ℕ) : ℤ) * k = 0 + k * d by push_cast; rw [← hM]; ring,
      hc.defect_add_mul] at h1
    push_cast at h1
    have h2 : ((M : ℤ) + 1) * (d * span a k 0 - c * k) = 0 := by linear_combination -h1
    rw [hM] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left hd.ne'
    exact ⟨span a k 0, by linear_combination -h3⟩
  · rintro ⟨t, ht⟩
    have key : ∀ i, span a k i = t := by
      intro i
      have e := defect_add_sub c d a k i
      have w1 := hme.defect_sub_lt hd hc (i + k) i
      have w2 := hme.defect_sub_lt hd hc i (i + k)
      rcases lt_trichotomy (span a k i) t with h | h | h
      · have := mul_le_mul_of_nonneg_left (show span a k i + 1 ≤ t by omega) hd.le
        exfalso
        linarith
      · exact h
      · have := mul_le_mul_of_nonneg_left (show t + 1 ≤ span a k i by omega) hd.le
        exfalso
        linarith
    intro i j
    rw [key i, key j]

/-- **Clough and Douthett, Lemma 1.3 and Thm 3.1 (A)** (1991, pp. 103, 148), on every note clock: a
maximally even scale has Myhill's property exactly when the sizes of the note clock and of the scale
are coprime. -/
theorem IsMaximallyEven.hasMyhillProperty_iff (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) : HasMyhillProperty d a ↔ IsCoprime c d := by
  constructor
  · intro hmy
    obtain ⟨G, hG⟩ : ∃ G : ℤ, G = (Int.gcd c d : ℤ) := ⟨_, rfl⟩
    have hbez : G = c * Int.gcdA c d + d * Int.gcdB c d := by rw [hG]; exact Int.gcd_eq_gcd_ab c d
    have hG0 : 0 ≤ G := by rw [hG]; positivity
    obtain ⟨d', hd'⟩ : G ∣ d := by
      rw [hG]; exact Int.gcd_dvd_right c d
    obtain ⟨c', hc'⟩ : G ∣ c := by
      rw [hG]; exact Int.gcd_dvd_left c d
    -- `k = d / G` spans a whole number of turns times `c / G`: one size only
    have hdvd : d ∣ c * d' := ⟨c', by linear_combination d' * hc' - c' * hd'⟩
    have hG1 : G = 1 := by
      by_cases hk : d ∣ d'
      · obtain ⟨t, ht⟩ := hk
        have h1 : d * (G * t) = d * 1 := by linear_combination -hd' - G * ht
        have h2 : G * t = 1 := mul_left_cancel₀ hd.ne' h1
        have hGne : G ≠ 0 := by rintro rfl; simp at h2
        have hG1' : 1 ≤ G := by omega
        have ht1 : 1 ≤ t := by
          by_contra h
          push Not at h
          nlinarith
        exact le_antisymm (by nlinarith) hG1'
      · obtain ⟨⟨i, j, hij⟩, -⟩ := hmy d' hk
        exact absurd ((hme.span_eq_iff_dvd hd hc d').2 hdvd i j) hij
    exact ⟨Int.gcdA c d, Int.gcdB c d, by linear_combination -hbez + hG1⟩
  · rintro ⟨u, v, huv⟩ k hk
    refine ⟨?_, fun i j l => ?_⟩
    · by_contra hall
      push Not at hall
      obtain ⟨t, ht⟩ := (hme.span_eq_iff_dvd hd hc k).1 hall
      exact hk ⟨u * t + v * k, by linear_combination (-k) * huv + u * ht⟩
    · have := hme k i j
      have := hme k j i
      have := hme k i l
      have := hme k l i
      have := hme k j l
      have := hme k l j
      omega

end MaximallyEven
