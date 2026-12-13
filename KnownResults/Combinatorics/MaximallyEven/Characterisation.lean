module

public import KnownResults.Combinatorics.MaximallyEven.Defs
public import Mathlib.Order.Int.LeastGreatest

/-!
# Maximally even scales are exactly the J-functions, on every note clock

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811:

* Thm 1.2, p. 102: every J-set is maximally even;
* Thm 1.4, p. 105: when `gcd(c, d) = 1`, every maximally even set is a J-set;
* Thm 1.5, p. 108: the same for every `c` and `d`.

Here (`isMaximallyEven_iff_exists_jFun`): a scale of `d` notes going once round a note clock of `c`
notes in `d` steps (`IsCyclic`) is maximally even exactly when it is a J-function
`i ↦ ⌊(c i + m) / d⌋` for some integer `m`. Any `c`, any `d > 0`; no `gcd` condition and no
bound `d ≤ c` (for `d > c` notes repeat, and the statement still holds). The half "J-functions are
maximally even" (`isMaximallyEven_jFun`) needs neither cyclicity nor anything on `c`.

Differences from the paper: sets of pitch classes there, scales read upward without end here
(`Defs.lean`); `m` any integer here, `0 ≤ m ≤ c - 1` there. The proof is ours, through the
*defect* `d · a i - c · i`. A J-function is a scale whose defect stays in a window `(m - d, m]`
(`eq_jFun_iff`, in `Defs.lean`). Maximal evenness bounds the swing of the defect by `d`: if the
defect rose by `d` or more over some `k` steps, every `k`-step would make it rise (the spans of `k`
differ by at most one), and after `d` of them, one whole turn later, it would be back where it
started and higher at once (`IsMaximallyEven.defect_sub_lt`).

Demaine et al., *The distance geometry of music*, Comput. Geom. 42 (2009), arXiv 0705.4085,
Thm 4.1 p. 22 (arXiv pages): for `2 ≤ k ≤ n`, the rhythms of
greatest evenness (sum of the chord distances between onsets) are the rotations of the
Clough–Douthett rhythm `{⌊i n / k⌋}` and are the rhythms whose `ℓ`-step distances all lie in
`{⌊ℓ n / k⌋, ⌈ℓ n / k⌉}` (their property (★)). Our `isMaximallyEven_iff_exists_jFun` is the
equivalence of (★) with being a J-function, for every mode index; the sum of distances is not
formalised here.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ} {a : ℤ → ℤ}

/-- A scale whose defect stays in a window of width `d` is maximally even. -/
theorem isMaximallyEven_of_defect (hd : 0 < d) {m : ℤ}
    (h : ∀ i, m - d < defect c d a i ∧ defect c d a i ≤ m) : IsMaximallyEven a := by
  intro k i j
  by_contra hlt
  have h2 : span a k j + 2 ≤ span a k i := by omega
  have h3 := mul_le_mul_of_nonneg_left h2 hd.le
  have e1 := defect_add_sub c d a k i
  have e2 := defect_add_sub c d a k j
  obtain ⟨p1, p2⟩ := h (i + k)
  obtain ⟨q1, q2⟩ := h i
  obtain ⟨r1, r2⟩ := h (j + k)
  obtain ⟨s1, s2⟩ := h j
  linarith

/-- Clough and Douthett, Thm 1.2 (p. 102), for every mode index: J-functions are maximally even. -/
theorem isMaximallyEven_jFun (hd : 0 < d) (c m : ℤ) : IsMaximallyEven (jFun c d m) :=
  isMaximallyEven_of_defect (c := c) hd ((eq_jFun_iff hd m).1 fun _ => rfl)

/-- A J-function goes once round the note clock in `d` steps. -/
theorem isCyclic_jFun (hd : 0 < d) (c m : ℤ) : IsCyclic c d (jFun c d m) := by
  intro i
  unfold jFun
  have e := emod_add_mul_ediv' (c * i + m) d
  have r0 := Int.emod_nonneg (c * i + m) hd.ne'
  have r1 := Int.emod_lt_of_pos (c * i + m) hd
  apply ediv_eq_of_le_of_lt hd <;> linarith

/-- A J-function rises at each step when the note clock has at least as many notes as the scale. -/
theorem jFun_lt_jFun_add_one (hd : 0 < d) (hdc : d ≤ c) (m i : ℤ) :
    jFun c d m i < jFun c d m (i + 1) := by
  unfold jFun
  have e := emod_add_mul_ediv' (c * i + m) d
  have r0 := Int.emod_nonneg (c * i + m) hd.ne'
  have r1 := Int.emod_lt_of_pos (c * i + m) hd
  have e' := emod_add_mul_ediv' (c * (i + 1) + m) d
  have r0' := Int.emod_nonneg (c * (i + 1) + m) hd.ne'
  have r1' := Int.emod_lt_of_pos (c * (i + 1) + m) hd
  by_contra h
  push Not at h
  have := mul_le_mul_of_nonneg_left h hd.le
  linarith

/-- In a maximally even scale the defect never swings by `d` or more. -/
theorem IsMaximallyEven.defect_sub_lt (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (p q : ℤ) : defect c d a p - defect c d a q < d := by
  obtain ⟨k, rfl⟩ : ∃ k, p = q + k := ⟨p - q, by ring⟩
  by_contra hpq
  push Not at hpq
  -- every `k`-step makes the defect rise
  have step : ∀ j, defect c d a j ≤ defect c d a (j + k) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left (hme k q j) hd.le
    have h2 := defect_add_sub c d a k q
    have h3 := defect_add_sub c d a k j
    linarith
  have chain : ∀ n : ℕ, defect c d a (q + k) ≤ defect c d a (q + k + n * k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : q + k + ((n + 1 : ℕ) : ℤ) * k = (q + k + (n : ℤ) * k) + k := by push_cast; ring
      rw [e]
      exact ih.trans (step _)
  -- `d` steps of `k` notes are `k` turns: the defect is back at `q`
  obtain ⟨M, hM⟩ := exists_nat_add_one_eq hd
  have h := chain M
  rw [show q + k + (M : ℤ) * k = q + k * d by rw [← hM]; ring, hc.defect_add_mul] at h
  linarith

/-- The defect of a maximally even scale stays in a window `(m - d, m]`. -/
theorem IsMaximallyEven.exists_defect_window (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) : ∃ m, ∀ i, m - d < defect c d a i ∧ defect c d a i ≤ m := by
  obtain ⟨m, ⟨i₀, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ i, defect c d a i = z)
    ⟨defect c d a 0 + d, fun z ⟨i, hi⟩ => by
      have := hme.defect_sub_lt hd hc i 0
      omega⟩
    ⟨_, 0, rfl⟩
  refine ⟨defect c d a i₀, fun i => ⟨?_, hmax _ ⟨i, rfl⟩⟩⟩
  have := hme.defect_sub_lt hd hc i₀ i
  linarith

/-- **Clough and Douthett, Thm 1.2 and Thm 1.5** (1991, pp. 102, 108), on every note clock: a scale
going round the note clock in `d` steps is maximally even exactly when it is a J-function. -/
theorem isMaximallyEven_iff_exists_jFun (hd : 0 < d) (hc : IsCyclic c d a) :
    IsMaximallyEven a ↔ ∃ m, ∀ i, a i = jFun c d m i := by
  constructor
  · intro hme
    obtain ⟨m, hm⟩ := hme.exists_defect_window hd hc
    exact ⟨m, (eq_jFun_iff hd m).2 hm⟩
  · rintro ⟨m, hm⟩
    exact isMaximallyEven_of_defect hd ((eq_jFun_iff hd m).1 hm)

end MaximallyEven
