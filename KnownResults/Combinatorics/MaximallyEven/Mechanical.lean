module

public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Maximally even scales are the mechanical step words

A scale whose steps follow a straight line is maximally even, and every maximally even scale
does: read upward, the steps of a scale of `d` notes on a note clock of `c` notes are
`a (i + 1) - a i = ⌊(i + 1) α + ρ⌋ - ⌊i α + ρ⌋` with `α = c / d` and some real intercept `ρ`
exactly when the scale is maximally even (`isMaximallyEven_iff_exists_mechanical`). In the
language of words, the step word is the lower mechanical word of slope `c / d`.

Sources: E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*,
arXiv:math/0604210 (2006), proof of Thm 11, computes the steps of a maximally even scale as
`⌊(k + 1) c / d⌋ - ⌊k c / d⌋` (Thm 11, p. 9). E. D. Demaine et al., *The distance geometry of
music*, Comput. Geom. 42 (2009), arXiv:0705.4085, Thm 4.1, p. 22, property (⋆⋆) (proof pp. 23–28):
the sums of `ℓ` consecutive steps are `⌊ℓ c / d⌋` or `⌈ℓ c / d⌉`. The equivalence, stated for
every real intercept, is target 2.1 of the closed Tau Ceti roadmap copied in
`notes/known/roadmap-3456/`.

* `exists_floor_add_of_mechanical`: a scale with mechanical steps is the line itself, up to a
  constant.
* `IsMaximallyEven.of_mechanical`: mechanical steps make a maximally even scale (no periodicity
  needed).
* `jFun_eq_floor`: the J-function is the floor of the line of slope `c / d` and intercept `m / d`.
* `isMaximallyEven_iff_exists_mechanical`: the equivalence.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ} {a : ℤ → ℤ}

/-- A scale whose steps are those of the line `i ↦ i α + ρ` is that line's floor plus a
constant. -/
theorem exists_floor_add_of_mechanical {α ρ : ℝ}
    (h : ∀ i : ℤ, a (i + 1) - a i = ⌊(i + 1) * α + ρ⌋ - ⌊i * α + ρ⌋) :
    ∀ i : ℤ, a i = ⌊i * α + ρ⌋ + (a 0 - ⌊ρ⌋) := by
  intro i
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := h n
    push_cast at this ih ⊢
    omega
  | pred n ih =>
    have := h (-(n : ℤ) - 1)
    have e : (-(n : ℤ) - 1 + 1) = -(n : ℤ) := by ring
    rw [e] at this
    push_cast at this ih ⊢
    simp only [sub_add_cancel] at this
    omega

/-- Mechanical steps make a maximally even scale: every span of `k` steps is
`⌊k α⌋` or `⌊k α⌋ + 1`. -/
theorem IsMaximallyEven.of_mechanical {α ρ : ℝ}
    (h : ∀ i : ℤ, a (i + 1) - a i = ⌊(i + 1) * α + ρ⌋ - ⌊i * α + ρ⌋) : IsMaximallyEven a := by
  have hf := exists_floor_add_of_mechanical h
  have key : ∀ k i : ℤ, ⌊k * α⌋ ≤ span a k i ∧ span a k i ≤ ⌊k * α⌋ + 1 := by
    intro k i
    have e : span a k i = ⌊i * α + ρ + k * α⌋ - ⌊i * α + ρ⌋ := by
      unfold span; rw [hf (i + k), hf i]; push_cast; ring_nf
    rw [e]
    set x := i * α + ρ
    set y := (k : ℝ) * α
    have h1 := Int.floor_le (x + y)
    have h2 := Int.lt_floor_add_one (x + y)
    have h3 := Int.floor_le x
    have h4 := Int.lt_floor_add_one x
    have h5 := Int.floor_le y
    have h6 := Int.lt_floor_add_one y
    have lo : ((⌊y⌋ - 1 : ℤ) : ℝ) < ((⌊x + y⌋ - ⌊x⌋ : ℤ) : ℝ) := by push_cast; linarith
    have hi : ((⌊x + y⌋ - ⌊x⌋ : ℤ) : ℝ) < ((⌊y⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have lo' := Int.cast_lt.mp lo
    have hi' := Int.cast_lt.mp hi
    constructor <;> omega
  intro k i j
  have h1 := (key k i).2
  have h2 := (key k j).1
  linarith

/-- The J-function is the floor of the line of slope `c / d` and intercept `m / d`. -/
theorem jFun_eq_floor (hd : 0 < d) (m i : ℤ) :
    jFun c d m i = ⌊(i : ℝ) * ((c : ℝ) / d) + (m : ℝ) / d⌋ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (i : ℝ) * ((c : ℝ) / d) + (m : ℝ) / d = ((c * i + m : ℤ) : ℝ) / ((d : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [e]
  symm
  rw [Int.floor_eq_iff]
  unfold jFun
  constructor
  · rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast Int.ediv_mul_le (c * i + m) hd.ne'
  · rw [div_lt_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast Int.lt_ediv_add_one_mul_self (c * i + m) hd

/-- **Maximally even scales are the mechanical ones** (target 2.1 of the Tau Ceti roadmap;
Amiot, proof of Thm 11; Demaine et al., Thm 4.1 (⋆⋆)): a scale of `d` notes going once round a
note clock of `c` notes every `d` steps is maximally even exactly when its steps follow a line of
slope `c / d`. -/
theorem isMaximallyEven_iff_exists_mechanical (hd : 0 < d) (hc : IsCyclic c d a) :
    IsMaximallyEven a ↔ ∃ ρ : ℝ, ∀ i : ℤ,
      a (i + 1) - a i = ⌊(i + 1) * ((c : ℝ) / d) + ρ⌋ - ⌊i * ((c : ℝ) / d) + ρ⌋ := by
  constructor
  · intro hme
    obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).mp hme
    refine ⟨(m : ℝ) / d, fun i => ?_⟩
    rw [hm, hm, jFun_eq_floor hd, jFun_eq_floor hd]
    push_cast
    rfl
  · rintro ⟨ρ, h⟩
    exact IsMaximallyEven.of_mechanical h

end MaximallyEven
