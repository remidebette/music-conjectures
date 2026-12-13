module

public import KnownResults.Combinatorics.MaximallyEven.Uniqueness
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# There are `c / gcd(c, d)` maximally even sets of `d` notes on a note clock of `c` notes

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811 (pages of the journal):

* Lemma 1.11, p. 110: the J-sets of mode indices `j g, j g + 1, …, j g + g - 1` are the same set
  (`g = gcd(c, d)`);
* Cor. 1.3, p. 112 and Cor. 1.4, p. 113 (through Lemmas 1.12–1.14): at most and at least
  `c / g` different sets;
* **Thm 1.9, pp. 113–114**: there are exactly `c / g` maximally even sets of `d` pitch classes
  on a note clock of `c` notes, those of mode indices `0, g, 2 g, …, c - g`. The paper adds (p. 114, after
  J. Rahn) that `c` divided by this count, `g`, is the number of transpositions that map such a
  set to itself.

Here, with the scales of `Defs.lean` (`a : ℤ → ℤ` read upward without end; two scales are the
same set of notes when one is the other read from another starting note, `b i = a (i + t)`):

* `IsMaximallyEven.add_period`: going up `d / g` scale steps is going up `c / g` steps of the note clock,
  from every note: a maximally even scale repeats itself after `1 / g` of a turn;
* `IsMaximallyEven.exists_reindex_iff`: transposing a maximally even scale by `u` steps of the note clock
  gives the same notes (read from another start) exactly when `c / g` divides `u`, so the
  transpositions that fix it are the `g` multiples of `c / g` on the note clock (Rahn's degree of
  symmetry);
* `IsMaximallyEven.exists_transpose_lt` and `IsMaximallyEven.eq_of_transpose`: every maximally
  even scale of the same `c` and `d` is, up to its starting note, one of the `c / g`
  transpositions `a + u`, `0 ≤ u < c / g`, of a given one, and these are pairwise different:
  **Thm 1.9**, the count `c / g`, in this language (`0 < c`, `0 < d`; no bound `d ≤ c`).

Differences from the paper: no `Finset (ZMod c)` here (the shape of the Tau Ceti roadmap,
https://github.com/TauCetiProject/TauCetiRoadmap/pull/3456, its item 1.3): a set of pitch classes
is the endless scale up to its starting note. For a scale that rises at each step (`d ≤ c`,
`jFun_lt_jFun_add_one`) this is the same as having the same set of notes: that bridge, and the
count as a number of sets of notes, are in `CountSets.lean`. The proofs are ours, through the defect of `Defs.lean`: if `a + u` is `a` read from note
`t`, the defect moves by the constant `d u - c t` at each jump of `t` notes, and it stays in a
window of width `d`, so `d u = c t`.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ} {a b : ℤ → ℤ}

/-- The numbers around `g = gcd(c, d)`: `g > 0`, `c = (c / g) g`, `d = (d / g) g`, and `c / g`
and `d / g` are coprime. -/
theorem gcd_facts (hd : 0 < d) :
    0 < (Int.gcd c d : ℤ) ∧ c / Int.gcd c d * Int.gcd c d = c ∧
      d / Int.gcd c d * Int.gcd c d = d ∧ IsCoprime (c / Int.gcd c d) (d / Int.gcd c d) := by
  have hpos : 0 < Int.gcd c d := Int.gcd_pos_of_ne_zero_right c hd.ne'
  refine ⟨by exact_mod_cast hpos, Int.ediv_mul_cancel (Int.gcd_dvd_left c d),
    Int.ediv_mul_cancel (Int.gcd_dvd_right c d), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact Int.gcd_div_gcd_div_gcd hpos

/-- A maximally even scale repeats itself, transposed by `c / g` steps of the note clock, every `d / g` scale
steps (`g = gcd(c, d)`). -/
theorem IsMaximallyEven.add_period (hme : IsMaximallyEven a) (hd : 0 < d) (hc : IsCyclic c d a)
    (i z : ℤ) : a (i + d / Int.gcd c d * z) = a i + c / Int.gcd c d * z := by
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).1 hme
  obtain ⟨-, hcg, hdg, -⟩ := gcd_facts (c := c) hd
  generalize (Int.gcd c d : ℤ) = g at hcg hdg ⊢
  generalize c / g = c' at hcg ⊢
  generalize d / g = d' at hdg ⊢
  rw [hm i, hm (i + d' * z)]
  unfold jFun
  rw [show c * (i + d' * z) + m = (c * i + m) + c' * z * d by
    linear_combination (-(d' * z)) * hcg + (c' * z) * hdg]
  rw [Int.add_mul_ediv_right _ _ hd.ne']

/-- **Transpositions that fix a maximally even scale** (Clough and Douthett, Thm 1.9 and the
remark after it, pp. 113–114): transposing by `u` steps of the note clock gives the same scale read from
another note exactly when `c / gcd(c, d)` divides `u`. -/
theorem IsMaximallyEven.exists_reindex_iff (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (u : ℤ) :
    (∃ t, ∀ i, a i + u = a (i + t)) ↔ c / Int.gcd c d ∣ u := by
  constructor
  · rintro ⟨t, ht⟩
    have hstep : ∀ i, defect c d a (i + t) = defect c d a i + (d * u - c * t) := by
      intro i
      unfold defect
      rw [← ht i]
      ring
    have hiter : ∀ n : ℕ, defect c d a ((n : ℤ) * t) = defect c d a 0 + n * (d * u - c * t) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℤ) * t = (n : ℤ) * t + t by push_cast; ring, hstep, ih]
        push_cast
        ring
    obtain ⟨M, hM⟩ := exists_nat_add_one_eq hd
    have h1 := hiter (M + 1)
    have w2 := hme.defect_sub_lt hd hc 0 (((M + 1 : ℕ) : ℤ) * t)
    have w1 := hme.defect_sub_lt hd hc (((M + 1 : ℕ) : ℤ) * t) 0
    push_cast at h1 w1 w2
    rw [hM] at h1 w1 w2
    have hz : d * u - c * t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := mul_le_mul_of_nonneg_left (show d * u - c * t ≤ -1 by linarith) hd.le
        linarith
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ d * u - c * t by linarith) hd.le
        linarith
    obtain ⟨hg0, hcg, hdg, hcop⟩ := gcd_facts (c := c) hd
    generalize (Int.gcd c d : ℤ) = g at hg0 hcg hdg hcop ⊢
    generalize c / g = c' at hcg hcop ⊢
    generalize d / g = d' at hdg hcop
    have h2 : (d' * u - c' * t) * g = 0 := by
      linear_combination u * hdg - t * hcg + hz
    have h3 : d' * u - c' * t = 0 := (mul_eq_zero.mp h2).resolve_right hg0.ne'
    exact hcop.dvd_of_dvd_mul_left ⟨t, by linear_combination h3⟩
  · rintro ⟨z, rfl⟩
    exact ⟨d / Int.gcd c d * z, fun i => (hme.add_period hd hc i z).symm⟩

/-- Every maximally even scale of the same size on the same note clock is one of the `c / g`
transpositions `a + u`, `0 ≤ u < c / g`, of a given one, read from some note (`g = gcd(c, d)`). -/
theorem IsMaximallyEven.exists_transpose_lt (hma : IsMaximallyEven a) (hmb : IsMaximallyEven b)
    (hc0 : 0 < c) (hd : 0 < d) (ha : IsCyclic c d a) (hb : IsCyclic c d b) :
    ∃ u, 0 ≤ u ∧ u < c / Int.gcd c d ∧ ∃ t, ∀ i, b i = a (i + t) + u := by
  obtain ⟨t, v, htv⟩ := hmb.exists_transpose hd hb ha hma
  obtain ⟨hg0, hcg, -, -⟩ := gcd_facts (c := c) hd
  have hc' : 0 < c / Int.gcd c d := by
    by_contra h
    push Not at h
    nlinarith
  have em := emod_add_mul_ediv' v (c / Int.gcd c d)
  refine ⟨v % (c / Int.gcd c d), Int.emod_nonneg _ hc'.ne', Int.emod_lt_of_pos _ hc',
    t + d / Int.gcd c d * (v / (c / Int.gcd c d)), fun i => ?_⟩
  rw [htv i, ← add_assoc, hma.add_period hd ha]
  linear_combination -em

/-- The `c / g` transpositions `a + u`, `0 ≤ u < c / g`, of a maximally even scale are pairwise
different, whatever note each is read from. With `exists_transpose_lt`: there are exactly
`c / gcd(c, d)` maximally even scales of `d` notes on a note clock of `c` notes, up to the starting note
(**Clough and Douthett, Thm 1.9**, pp. 113–114). -/
theorem IsMaximallyEven.eq_of_transpose (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) {u v : ℤ} (hu : 0 ≤ u) (hu' : u < c / Int.gcd c d) (hv : 0 ≤ v)
    (hv' : v < c / Int.gcd c d) (h : ∃ t, ∀ i, a i + u = a (i + t) + v) : u = v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨w, hw⟩ := (hme.exists_reindex_iff hd hc (u - v)).1
    ⟨t, fun i => by linear_combination ht i⟩
  generalize c / Int.gcd c d = c' at hu' hv' hw
  rcases lt_trichotomy w 0 with hw0 | hw0 | hw0
  · have := mul_le_mul_of_nonneg_left (show w ≤ -1 by omega) (show 0 ≤ c' by omega)
    linarith
  · rw [hw0, mul_zero] at hw
    linarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) (show 0 ≤ c' by omega)
    linarith

/-- Seven notes out of twelve: only transpositions by a multiple of twelve fix the scale, and
there are twelve diatonic scales; eight out of twelve (the octatonic): `12 / 4 = 3` of them. -/
example : (12 : ℤ) / Int.gcd 12 7 = 12 ∧ (12 : ℤ) / Int.gcd 12 8 = 3 := by decide +kernel

end MaximallyEven
