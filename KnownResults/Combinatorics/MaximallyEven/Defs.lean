module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-!
# Scales on a note clock of any size: spans, maximal evenness, the J-function

The definitions shared by the files of `KnownResults/Combinatorics/MaximallyEven/`, after
J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811.

**Scales, read upward without end.** A note clock has `c` notes (12 for the usual one, 24 for
quarter tones); a scale takes `d` of them. Instead of a set of residues we take the notes of the
scale read upward forever, `a : ℤ → ℤ`: note `i` of the scale is the integer `a i`, and going up
`d` scale steps is going round the note clock once, `a (i + d) = a i + c` (`IsCyclic`). The pitch
classes of the scale are the `a i` modulo `c`. Nothing here asks for `a` to rise, or for
`0 < d ≤ c`, unless a theorem says so: `jFun_lt_jFun_add_one` gives the rise when `d ≤ c`.

**Spans.** `span a k i = a (i + k) - a i` is the size, in steps of the note clock, of the interval that
spans `k` scale steps from note `i` (Clough and Douthett's *clen* of the *dlen* `k`, p. 95). The
*spectrum* of `k` (p. 95) is the set of the values of `span a k`.

**Maximally even** (Clough and Douthett, Def. 1.7, p. 96): every spectrum is one integer or two
consecutive integers. Here, `IsMaximallyEven a`: any two spans of the same `k` differ by at
most one. The two say the same thing; we quantify over every `k : ℤ`, not only
`0 < k < d`, which is the same by periodicity and saves a case.

**The J-function** (Def. 1.8, p. 100): `J (i) = ⌊(c i + m) / d⌋`, `jFun c d m i`. The paper
takes `0 ≤ m ≤ c - 1` and `0 ≤ i < d` (the *J-set* of Def. 1.9 is the set of these values,
`m` its *mode index*); we take every integer for both. The bracket is
a floor, the one consistent with the paper's Cor. 1.1 and 1.2 (p. 102) and with Demaine et al.
(below), and it is Lean's `/` on `ℤ` for a positive divisor.

**The defect** `defect c d a i = d · a i - c · i` (our name, not the paper's) measures how far
note `i` is from the even place `c i / d`, scaled by `d`. Everything in these files goes
through it: a scale is a J-function exactly when its defect stays in a window of width `d`
(`MaximallyEven.eq_jFun_iff`), and maximally even exactly when it does (`Characterisation`).
-/

@[expose] public section

namespace MaximallyEven

/-- Going up `d` scale steps is going once round a note clock of `c` notes. -/
def IsCyclic (c d : ℤ) (a : ℤ → ℤ) : Prop := ∀ i, a (i + d) = a i + c

/-- The size, in steps of the note clock, of the interval spanning `k` scale steps from note `i`. -/
def span (a : ℤ → ℤ) (k i : ℤ) : ℤ := a (i + k) - a i

/-- Maximally even (Clough and Douthett 1991, Def. 1.7, p. 96): two intervals spanning the same
number of scale steps differ in size by at most one step of the note clock. -/
def IsMaximallyEven (a : ℤ → ℤ) : Prop := ∀ k i j, span a k i ≤ span a k j + 1

/-- Clough and Douthett's J-function (1991, Def. 1.8, p. 100): `⌊(c i + m) / d⌋`. -/
def jFun (c d m : ℤ) (i : ℤ) : ℤ := (c * i + m) / d

/-- How far note `i` is from its even place, times `d` (our name). -/
def defect (c d : ℤ) (a : ℤ → ℤ) (i : ℤ) : ℤ := d * a i - c * i

theorem defect_add_sub (c d : ℤ) (a : ℤ → ℤ) (k i : ℤ) :
    defect c d a (i + k) - defect c d a i = d * span a k i - c * k := by
  unfold defect span; ring

/-- Division with remainder on `ℤ`. -/
theorem emod_add_mul_ediv' (x d : ℤ) : x % d + d * (x / d) = x := Int.emod_add_mul_ediv x d

/-- Integer division by a positive number, from the two bounds. -/
theorem ediv_eq_of_le_of_lt {x d q : ℤ} (hd : 0 < d) (h1 : d * q ≤ x) (h2 : x < d * q + d) :
    x / d = q := by
  have e := emod_add_mul_ediv' x d
  have r0 := Int.emod_nonneg x hd.ne'
  have r1 := Int.emod_lt_of_pos x hd
  rcases lt_trichotomy (x / d) q with h | h | h
  · have : d * (x / d + 1) ≤ d * q := mul_le_mul_of_nonneg_left
      (by omega) hd.le
    exfalso
    linarith
  · exact h
  · have : d * (q + 1) ≤ d * (x / d) := mul_le_mul_of_nonneg_left
      (by omega) hd.le
    exfalso
    linarith

theorem exists_nat_add_one_eq {d : ℤ} (hd : 0 < d) : ∃ M : ℕ, (M : ℤ) + 1 = d :=
  ⟨(d - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩

variable {c d : ℤ} {a : ℤ → ℤ}

theorem IsCyclic.defect_add (h : IsCyclic c d a) (i : ℤ) :
    defect c d a (i + d) = defect c d a i := by
  unfold defect; rw [h i]; ring

theorem IsCyclic.defect_add_nat_mul (h : IsCyclic c d a) (i : ℤ) :
    ∀ n : ℕ, defect c d a (i + n * d) = defect c d a i
  | 0 => by simp
  | n + 1 => by
    have e : i + ((n + 1 : ℕ) : ℤ) * d = (i + (n : ℤ) * d) + d := by push_cast; ring
    rw [e, h.defect_add, h.defect_add_nat_mul i n]

/-- The defect comes back after any whole number of turns. -/
theorem IsCyclic.defect_add_mul (h : IsCyclic c d a) (i z : ℤ) :
    defect c d a (i + z * d) = defect c d a i := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact h.defect_add_nat_mul i n
  · have := h.defect_add_nat_mul (i + -(n : ℤ) * d) n
    rw [show i + -(n : ℤ) * d + (n : ℤ) * d = i by ring] at this
    exact this.symm

/-- A scale is the J-function of mode index `m` exactly when its defect stays in the window
`(m - d, m]`. -/
theorem eq_jFun_iff (hd : 0 < d) (m : ℤ) :
    (∀ i, a i = jFun c d m i) ↔ ∀ i, m - d < defect c d a i ∧ defect c d a i ≤ m := by
  constructor
  · intro h i
    have e := emod_add_mul_ediv' (c * i + m) d
    have r0 := Int.emod_nonneg (c * i + m) hd.ne'
    have r1 := Int.emod_lt_of_pos (c * i + m) hd
    unfold defect
    rw [h i]
    unfold jFun
    constructor <;> linarith
  · intro h i
    obtain ⟨h1, h2⟩ := h i
    unfold defect at h1 h2
    unfold jFun
    exact (ediv_eq_of_le_of_lt hd (by linarith) (by linarith)).symm

end MaximallyEven
