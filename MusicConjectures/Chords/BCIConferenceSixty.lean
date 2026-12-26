module

public import MusicConjectures.Chords.BCIConference
public import MusicConjectures.Chords.OrbitCover

/-!
# The half chords on 60 notes

`affineEquiv_of_isHalfChord`: two half chords (`BCINotePairs.lean`) on 60 notes with the same number
of notes are affine images of each other.

By the multiplier 29 (`exists_sign_mul_eq`), the signs `g` of a half chord, translated so that they
vanish at 0 and 30, are given by the 15 signs `g 1`, …, `g 15`. A finite check of the `2 ^ 15` cases
(`mem_sixtySigns`) finds 16 solutions of seven quadratic equations. They are the functions
`x ↦ g₀ (u x + b)` for one of them, `u` prime to 60 and `b` = 0 or 30 (`exists_signOf_eq`).

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8, lemma 8.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Finset ZMod

/-! ### The finite check -/

/-- The sign of a truth value. -/
def bsign (b : Bool) : ℤ := bif b then 1 else -1

/-- The 16 solutions. -/
def sixtySigns : List (List Bool) :=
  [
   [true, true, true, false, false, true, true, true, false, false, false, false, false, false,
     false],
   [true, true, true, false, false, false, true, true, false, true, false, true, false, false,
     false],
   [true, true, false, true, true, true, true, true, true, false, false, false, false, true, true],
   [true, true, false, true, true, false, true, true, true, true, false, true, false, true, true],
   [true, false, true, true, false, true, true, false, false, false, false, false, false, true,
     false],
   [true, false, true, true, false, false, true, false, false, true, false, true, false, true,
     false],
   [true, false, false, false, true, true, true, false, true, false, false, false, false, false,
     true],
   [true, false, false, false, true, false, true, false, true, true, false, true, false, false,
     true],
   [false, true, true, true, false, true, false, true, false, false, true, false, true, true,
     false],
   [false, true, true, true, false, false, false, true, false, true, true, true, true, true,
     false],
   [false, true, false, false, true, true, false, true, true, false, true, false, true, false,
     true],
   [false, true, false, false, true, false, false, true, true, true, true, true, true, false,
     true],
   [false, false, true, false, false, true, false, false, false, false, true, false, true, false,
     false],
   [false, false, true, false, false, false, false, false, false, true, true, true, true, false,
     false],
   [false, false, false, true, true, true, false, false, true, false, true, false, true, true,
     true],
   [false, false, false, true, true, false, false, false, true, true, true, true, true, true,
     true]]

local notation "s" => bsign

/-- **The `2 ^ 15` cases.** -/
theorem mem_sixtySigns : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool,
    (s b0 * s b2 + s b1 * s b3 + s b2 * s b4 + s b3 * s b5 + s b4 * s b6 + s b5 * s b7 + s b6 * s
      b8 + s b7 * s b9 + s b8 * s b10 + s b9 * s b11 + s b10 * s b12 + s b11 * s b13 + s b12 * s
      b14 = 1) →
    (s b0 * s b4 + s b1 * s b5 + s b2 * s b6 + s b3 * s b7 + s b4 * s b8 + s b5 * s b9 + s b6 * s
      b10 + s b7 * s b11 + s b8 * s b12 + s b9 * s b13 + s b10 * s b14 - s b11 * s b13 - s b0 * s
      b2 = -1) →
    (s b0 * s b6 + s b1 * s b7 + s b2 * s b8 + s b3 * s b9 + s b4 * s b10 + s b5 * s b11 + s b6 *
      s b12 + s b7 * s b13 + s b8 * s b14 - s b9 * s b13 + s b10 * s b12 - s b0 * s b4 + s b1 * s
      b3 = 1) →
    (s b0 * s b8 + s b1 * s b9 + s b2 * s b10 + s b3 * s b11 + s b4 * s b12 + s b5 * s b13 + s b6
      * s b14 - s b7 * s b13 + s b8 * s b12 - s b9 * s b11 - s b0 * s b6 + s b1 * s b5 - s b2 * s
      b4 = -1) →
    (s b0 * s b10 + s b1 * s b11 + s b2 * s b12 + s b3 * s b13 + s b4 * s b14 - s b5 * s b13 + s
      b6 * s b12 - s b7 * s b11 + s b8 * s b10 - s b0 * s b8 + s b1 * s b7 - s b2 * s b6 + s b3 *
      s b5 = 1) →
    (s b0 * s b12 + s b1 * s b13 + s b2 * s b14 - s b3 * s b13 + s b4 * s b12 - s b5 * s b11 + s
      b6 * s b10 - s b7 * s b9 - s b0 * s b10 + s b1 * s b9 - s b2 * s b8 + s b3 * s b7 - s b4 * s
      b6 = -1) →
    (s b0 * s b14 - s b1 * s b13 + s b2 * s b12 - s b3 * s b11 + s b4 * s b10 - s b5 * s b9 + s b6
      * s b8 - s b0 * s b12 + s b1 * s b11 - s b2 * s b10 + s b3 * s b9 - s b4 * s b8 + s b5 * s
      b7 = 1) →
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ∈ sixtySigns := by
  decide +kernel

/-- The number of the sign that gives the sign of the note `x`. -/
def noteIdx (x : ZMod 60) : ℕ := min (x.val % 30) (30 - x.val % 30) - 1

/-- Whether it is given with the opposite sign. -/
def noteFlip (x : ZMod 60) : Bool :=
  decide (30 ≤ x.val) ^^ (decide (15 < x.val % 30) && x.val % 2 == 0)

/-- The signs of the 60 notes, from those of the notes 1, …, 15. -/
def signOf (l : List Bool) (x : ZMod 60) : ℤ :=
  if x.val % 30 = 0 then 0 else bsign (l.getD (noteIdx x) false ^^ noteFlip x)

/-- The first solution. -/
def sixtyRef : List Bool :=
  [true, true, true, false, false, true, true, true, false, false, false, false, false, false,
    false]

/-- The 16 solutions are one solution, up to `x ↦ u x + b`. -/
theorem exists_signOf_eq : ∀ l ∈ sixtySigns,
    ∃ t ∈ [((1 : ZMod 60), (1 : ZMod 60)), (7, 43), (11, 11), (13, 37), (17, 53), (19, 19),
      (23, 47),
      (29, 29), (31, 31), (37, 13), (41, 41), (43, 7), (47, 23), (49, 49), (53, 17), (59, 59)],
      ∃ b ∈ [(0 : ZMod 60), 30], t.1 * t.2 = 1 ∧
        ∀ x, signOf l x = signOf sixtyRef (t.1 * x + b) := by
  decide +kernel

theorem signOf_eq_zero : ∀ x : ZMod 60, signOf sixtyRef x = 0 ↔ x = 0 ∨ x = 30 := by
  decide +kernel

theorem noteIdx_spec : ∀ x : ZMod 60, x.val % 30 ≠ 0 → noteIdx x < 15 ∧
    ((noteFlip x = false ∧ (x = (noteIdx x + 1 : ℕ) ∨ x = 29 * (noteIdx x + 1 : ℕ))) ∨
      (noteFlip x = true ∧
        (x = (noteIdx x + 1 : ℕ) + 30 ∨ x = 29 * (noteIdx x + 1 : ℕ) + 30))) := by
  decide +kernel

/-! ### The signs of a half chord -/

/-- The reduction modulo 30. -/
def mod30 : ZMod 60 →+* ZMod 30 := ZMod.castHom (by norm_num) (ZMod 30)

theorem pairMap_mod30 : PairMap mod30 30 where
  ker := by decide +kernel
  ne := by decide

theorem mod30_eq_zero : ∀ x : ZMod 60, mod30 x = 0 ↔ x.val % 30 = 0 := by decide +kernel

set_option maxHeartbeats 500000 in
/-- The signs of the first fifteen notes are one of the 16 solutions. -/
theorem mem_of_signs {g : ZMod 60 → ℤ} (h0 : ∀ x, mod30 x = 0 → g x = 0)
    (hp : ∀ x y, y = x ∨ y = 29 * x → g y = g x)
    (hm : ∀ x y, y = x + 30 ∨ y = 29 * x + 30 → g y = -g x)
    {β : ℕ → Bool} (hβ : ∀ i < 15, g ((i + 1 : ℕ) : ZMod 60) = s (β i))
    (hhalf : ∀ d : ℕ, mod30 d ≠ 0 →
      ∑ k ∈ range 30, g ((k + d : ℕ) : ZMod 60) * g ((k : ℕ) : ZMod 60) = 0) :
    [β 0, β 1, β 2, β 3, β 4, β 5, β 6, β 7, β 8, β 9, β 10, β 11, β 12, β 13, β 14] ∈
      sixtySigns := by
  have hsq : ∀ b, s b * s b = 1 := by decide
  have f0 : g ((0 : ℕ) : ZMod 60) = 0 := h0 _ (by decide +kernel)
  have f1 : g ((1 : ℕ) : ZMod 60) = s (β 0) :=
    (hp ((0 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 0 (by norm_num))
  have f2 : g ((2 : ℕ) : ZMod 60) = s (β 1) :=
    (hp ((1 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 1 (by norm_num))
  have f3 : g ((3 : ℕ) : ZMod 60) = s (β 2) :=
    (hp ((2 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 2 (by norm_num))
  have f4 : g ((4 : ℕ) : ZMod 60) = s (β 3) :=
    (hp ((3 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 3 (by norm_num))
  have f5 : g ((5 : ℕ) : ZMod 60) = s (β 4) :=
    (hp ((4 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 4 (by norm_num))
  have f6 : g ((6 : ℕ) : ZMod 60) = s (β 5) :=
    (hp ((5 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 5 (by norm_num))
  have f7 : g ((7 : ℕ) : ZMod 60) = s (β 6) :=
    (hp ((6 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 6 (by norm_num))
  have f8 : g ((8 : ℕ) : ZMod 60) = s (β 7) :=
    (hp ((7 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 7 (by norm_num))
  have f9 : g ((9 : ℕ) : ZMod 60) = s (β 8) :=
    (hp ((8 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 8 (by norm_num))
  have f10 : g ((10 : ℕ) : ZMod 60) = s (β 9) :=
    (hp ((9 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 9 (by norm_num))
  have f11 : g ((11 : ℕ) : ZMod 60) = s (β 10) :=
    (hp ((10 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 10 (by norm_num))
  have f12 : g ((12 : ℕ) : ZMod 60) = s (β 11) :=
    (hp ((11 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 11 (by norm_num))
  have f13 : g ((13 : ℕ) : ZMod 60) = s (β 12) :=
    (hp ((12 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 12 (by norm_num))
  have f14 : g ((14 : ℕ) : ZMod 60) = s (β 13) :=
    (hp ((13 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 13 (by norm_num))
  have f15 : g ((15 : ℕ) : ZMod 60) = s (β 14) :=
    (hp ((14 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 14 (by norm_num))
  have f16 : g ((16 : ℕ) : ZMod 60) = -s (β 13) :=
    (hm ((13 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 13 (by norm_num)))
  have f17 : g ((17 : ℕ) : ZMod 60) = s (β 12) :=
    (hp ((12 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 12 (by norm_num))
  have f18 : g ((18 : ℕ) : ZMod 60) = -s (β 11) :=
    (hm ((11 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 11 (by norm_num)))
  have f19 : g ((19 : ℕ) : ZMod 60) = s (β 10) :=
    (hp ((10 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 10 (by norm_num))
  have f20 : g ((20 : ℕ) : ZMod 60) = -s (β 9) :=
    (hm ((9 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 9 (by norm_num)))
  have f21 : g ((21 : ℕ) : ZMod 60) = s (β 8) :=
    (hp ((8 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 8 (by norm_num))
  have f22 : g ((22 : ℕ) : ZMod 60) = -s (β 7) :=
    (hm ((7 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 7 (by norm_num)))
  have f23 : g ((23 : ℕ) : ZMod 60) = s (β 6) :=
    (hp ((6 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 6 (by norm_num))
  have f24 : g ((24 : ℕ) : ZMod 60) = -s (β 5) :=
    (hm ((5 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 5 (by norm_num)))
  have f25 : g ((25 : ℕ) : ZMod 60) = s (β 4) :=
    (hp ((4 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 4 (by norm_num))
  have f26 : g ((26 : ℕ) : ZMod 60) = -s (β 3) :=
    (hm ((3 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 3 (by norm_num)))
  have f27 : g ((27 : ℕ) : ZMod 60) = s (β 2) :=
    (hp ((2 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 2 (by norm_num))
  have f28 : g ((28 : ℕ) : ZMod 60) = -s (β 1) :=
    (hm ((1 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 1 (by norm_num)))
  have f29 : g ((29 : ℕ) : ZMod 60) = s (β 0) :=
    (hp ((0 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (hβ 0 (by norm_num))
  have f30 : g ((30 : ℕ) : ZMod 60) = 0 := h0 _ (by decide +kernel)
  have f31 : g ((31 : ℕ) : ZMod 60) = -s (β 0) :=
    (hm ((0 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 0 (by norm_num)))
  have f32 : g ((32 : ℕ) : ZMod 60) = -s (β 1) :=
    (hm ((1 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 1 (by norm_num)))
  have f33 : g ((33 : ℕ) : ZMod 60) = -s (β 2) :=
    (hm ((2 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 2 (by norm_num)))
  have f34 : g ((34 : ℕ) : ZMod 60) = -s (β 3) :=
    (hm ((3 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 3 (by norm_num)))
  have f35 : g ((35 : ℕ) : ZMod 60) = -s (β 4) :=
    (hm ((4 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 4 (by norm_num)))
  have f36 : g ((36 : ℕ) : ZMod 60) = -s (β 5) :=
    (hm ((5 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 5 (by norm_num)))
  have f37 : g ((37 : ℕ) : ZMod 60) = -s (β 6) :=
    (hm ((6 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 6 (by norm_num)))
  have f38 : g ((38 : ℕ) : ZMod 60) = -s (β 7) :=
    (hm ((7 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 7 (by norm_num)))
  have f39 : g ((39 : ℕ) : ZMod 60) = -s (β 8) :=
    (hm ((8 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 8 (by norm_num)))
  have f40 : g ((40 : ℕ) : ZMod 60) = -s (β 9) :=
    (hm ((9 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 9 (by norm_num)))
  have f41 : g ((41 : ℕ) : ZMod 60) = -s (β 10) :=
    (hm ((10 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 10 (by norm_num)))
  have f42 : g ((42 : ℕ) : ZMod 60) = -s (β 11) :=
    (hm ((11 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 11 (by norm_num)))
  have f43 : g ((43 : ℕ) : ZMod 60) = -s (β 12) :=
    (hm ((12 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 12 (by norm_num)))
  have f44 : g ((44 : ℕ) : ZMod 60) = -s (β 13) :=
    (hm ((13 + 1 : ℕ) : ZMod 60) _ (by decide)).trans (congrArg Neg.neg (hβ 13 (by norm_num)))
  have e2 := hhalf 2 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31] at e2
  have e4 := hhalf 4 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33] at e4
  have e6 := hhalf 6 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35] at e6
  have e8 := hhalf 8 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37] at e8
  have e10 := hhalf 10 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38,
      f39] at e10
  have e12 := hhalf 12 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38,
      f39, f40, f41] at e12
  have e14 := hhalf 14 (by decide +kernel)
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd,
    f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
      f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38,
      f39, f40, f41, f42, f43] at e14
  exact mem_sixtySigns (β 0) (β 1) (β 2) (β 3) (β 4) (β 5) (β 6) (β 7) (β 8)
    (β 9) (β 10) (β 11) (β 12) (β 13) (β 14)
    (by linarith [e2, hsq (β 13), hsq (β 0)])
    (by linarith [e4, hsq (β 12), hsq (β 1)])
    (by linarith [e6, hsq (β 11), hsq (β 2)])
    (by linarith [e8, hsq (β 10), hsq (β 3)])
    (by linarith [e10, hsq (β 9), hsq (β 4)])
    (by linarith [e12, hsq (β 8), hsq (β 5)])
    (by linarith [e14, hsq (β 7), hsq (β 6)])

/-- **The signs**: `g` is one function, up to `x ↦ u x + b`. -/
theorem exists_eq_signOf {g : ZMod 60 → ℤ} (hg : ∀ x, g (x + 30) = -g x)
    (h0 : ∀ x, mod30 x = 0 → g x = 0) (h1 : ∀ x, mod30 x ≠ 0 → g x = 1 ∨ g x = -1)
    (hc : ∀ d, mod30 d ≠ 0 → ∑ x, g (x + d) * g x = 0) :
    ∃ u v b : ZMod 60, u * v = 1 ∧ ∀ x, g x = signOf sixtyRef (u * x + b) := by
  -- the multiplier
  have h29 : ∀ x, g (29 * x) = g x := by
    obtain ⟨η, hη, h⟩ := exists_sign_mul_eq pairMap_mod30 (p := 29) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg h0 h1 hc
    have h15 := h 15
    rw [show ((29 : ℕ) : ZMod 60) * 15 = 15 by decide] at h15
    have : η = 1 := by
      rcases h1 15 (by decide +kernel) with e | e <;> rw [e] at h15 <;> linarith
    intro x
    have := h x
    rw [‹η = 1›, one_mul] at this
    exact this.symm
  have hp : ∀ x y, y = x ∨ y = 29 * x → g y = g x := by
    rintro x y (rfl | rfl)
    · rfl
    · exact h29 x
  have hm : ∀ x y, y = x + 30 ∨ y = 29 * x + 30 → g y = -g x := by
    rintro x y (rfl | rfl)
    · exact hg x
    · rw [hg, h29]
  -- the fifteen signs
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → Bool, ∀ i < 15, g ((i + 1 : ℕ) : ZMod 60) = s (β i) := by
    refine ⟨fun i => decide (g ((i + 1 : ℕ) : ZMod 60) = 1), fun i hi => ?_⟩
    have h2 : ∀ i < 15, mod30 ((i + 1 : ℕ) : ZMod 60) ≠ 0 := by decide +kernel
    change _ = bsign (decide (g ((i + 1 : ℕ) : ZMod 60) = 1))
    rcases h1 _ (h2 i hi) with e | e <;> rw [e] <;> rfl
  -- half of a correlation
  have hhalf : ∀ d : ℕ, mod30 d ≠ 0 →
      ∑ k ∈ range 30, g ((k + d : ℕ) : ZMod 60) * g ((k : ℕ) : ZMod 60) = 0 := by
    intro d hd
    have h2 := hc d hd
    have h3 : ∑ x : ZMod 60, g (x + d) * g x =
        ∑ k ∈ range (30 + 30), g ((k + d : ℕ) : ZMod 60) * g ((k : ℕ) : ZMod 60) := by
      refine sum_nbij' ZMod.val (fun k => (k : ZMod 60))
        (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun _ _ => mem_univ _)
        (fun x _ => ZMod.natCast_zmod_val x)
        (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk)) fun x _ => ?_
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h3, sum_range_add] at h2
    have h4 : ∀ k : ℕ, g ((30 + k + d : ℕ) : ZMod 60) * g ((30 + k : ℕ) : ZMod 60) =
        g ((k + d : ℕ) : ZMod 60) * g ((k : ℕ) : ZMod 60) := fun k => by
      rw [show ((30 + k + d : ℕ) : ZMod 60) = (k + d : ℕ) + 30 by push_cast; ring,
        show ((30 + k : ℕ) : ZMod 60) = (k : ℕ) + 30 by push_cast; ring, hg, hg]
      ring
    simp_rw [h4] at h2
    linarith
  have hmem := mem_of_signs h0 hp hm hβ hhalf
  obtain ⟨⟨u, v⟩, -, b, -, huv, hx⟩ := exists_signOf_eq _ hmem
  refine ⟨u, v, b, huv, fun x => ?_⟩
  rw [← hx]
  by_cases h30 : x.val % 30 = 0
  · rw [h0 x ((mod30_eq_zero x).2 h30), signOf, ite_eq_left h30]
  · obtain ⟨hi, h2⟩ := noteIdx_spec x h30
    have h3 : ∀ i < 15, [β 0, β 1, β 2, β 3, β 4, β 5, β 6, β 7, β 8, β 9, β 10, β 11,
        β 12, β 13, β 14].getD i false = β i := by
      intro i hi
      interval_cases i <;> rfl
    rw [signOf, ite_eq_right h30, h3 _ hi]
    rcases h2 with ⟨e, h2⟩ | ⟨e, h2⟩
    · rw [hp _ _ h2, hβ _ hi, e, Bool.xor_false]
    · rw [hm _ _ h2, hβ _ hi, e, Bool.xor_true]
      cases β (noteIdx x) <;> rfl

/-- The signs of a half chord. -/
theorem IsHalfChord.exists_signs {A : Finset (ZMod 60)} {r : ZMod 60}
    (hA : IsHalfChord mod30 30 A r) :
    ∃ u v b : ZMod 60, u * v = 1 ∧ ∀ x, sgn 30 A (x + r) = signOf sixtyRef (u * x + b) := by
  have hπ := pairMap_mod30
  refine exists_eq_signOf (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) fun d hd => ?_
  · rw [add_right_comm, hπ.sgn_add]
  · have := hA.other (x + r) (by rw [map_add, hx, zero_add])
    simp [sgn, ind, this]
  · have := hA.one (x + r) (by simpa using hx)
    by_cases h : x + r ∈ A <;> simp [sgn, ind, this, h]
  · have h1 := hπ.sum_sgn_mul A d
    rw [hA.diff d hd, sub_self, mul_zero, ← Equiv.sum_comp (Equiv.addRight r)] at h1
    rw [← h1]
    exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_right_comm]

/-- **Two half chords on 60 notes** with the same number of notes are affine images of each
other. -/
theorem affineEquiv_of_isHalfChord {A B : Finset (ZMod 60)} {r r' : ZMod 60}
    (hA : IsHalfChord mod30 30 A r) (hB : IsHalfChord mod30 30 B r') (hAB : #A = #B) :
    AffineEquiv A B := by
  have hπ := pairMap_mod30
  obtain ⟨u, v, b, huv, h1⟩ := hA.exists_signs
  obtain ⟨u', v', b', huv', h2⟩ := hB.exists_signs
  -- `y ↦ m y + c` carries the signs of `B` to those of `A`
  obtain ⟨m, m', c, hm, hs⟩ : ∃ m m' c : ZMod 60, m * m' = 1 ∧
      ∀ y, sgn 30 A (m * y + c) = sgn 30 B y := by
    refine ⟨v * u', v' * u, v * (b' - b - u' * r') + r, by linear_combination u * v * huv' + huv,
      fun y => ?_⟩
    have h3 := h2 (y - r')
    rw [sub_add_cancel] at h3
    rw [h3, show v * u' * y + (v * (b' - b - u' * r') + r) = v * (u' * (y - r') + b' - b) + r by
      ring, h1]
    congr 1
    linear_combination (u' * (y - r') + b' - b) * huv
  refine ⟨m', m, -(m' * c), by rw [mul_comm]; exact hm, ?_⟩
  set B' := A.image fun x => m' * x + -(m' * c) with hB'
  have hmem : ∀ y, y ∈ B' ↔ m * y + c ∈ A := fun y => by
    rw [hB', mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [show m * (m' * x + -(m' * c)) + c = x by linear_combination (x - c) * hm]
    · exact fun h => ⟨_, h, by linear_combination y * hm⟩
  have hcard : #B' = #B := by
    rw [← hAB]
    refine card_image_of_injective _ fun x y hxy => ?_
    have := congrArg (m * ·) (add_right_cancel hxy)
    simp only [← mul_assoc, hm, one_mul] at this
    exact this
  -- outside of the pair of `r'`, the two chords are the same
  have hout : ∀ y, mod30 y ≠ mod30 r' → (y ∈ B' ↔ y ∈ B) := fun y hy => by
    have h3 := hs y
    have h4 := hB.one y hy
    rw [hmem]
    simp only [sgn, ind, h4] at h3
    by_cases h5 : y ∈ B <;> by_cases h6 : m * y + c ∈ A <;> by_cases h7 : m * y + c + 30 ∈ A <;>
      simp [h5, h6, h7] at h3 ⊢
  have hin : ∀ y, mod30 y = mod30 r' → (y ∈ B' ↔ r' ∈ B') ∧ (y ∈ B ↔ r' ∈ B) := by
    have h3 : r' + 30 ∈ B ↔ r' ∈ B := hB.other r' rfl
    have h4 : r' + 30 ∈ B' ↔ r' ∈ B' := by
      have h5 := hs r'
      have h6 : m * 30 = 30 := by
        have : ∀ m m' : ZMod 60, m * m' = 1 → m * 30 = 30 := by decide +kernel
        exact this m m' hm
      rw [hmem, hmem, mul_add, h6, add_right_comm]
      simp only [sgn, ind, h3] at h5
      by_cases h6 : m * r' + c ∈ A <;> by_cases h7 : m * r' + c + 30 ∈ A <;>
        simp [h6, h7] at h5 ⊢
    intro y hy
    rcases hπ.eq_iff.1 hy with rfl | rfl
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨h4, h3⟩
  have hsub : B' ⊆ B ∨ B ⊆ B' := by
    by_cases h3 : r' ∈ B
    · refine .inl fun y hy => ?_
      by_cases h4 : mod30 y = mod30 r'
      · exact (hin y h4).2.2 h3
      · exact (hout y h4).1 hy
    · refine .inr fun y hy => ?_
      by_cases h4 : mod30 y = mod30 r'
      · exact absurd ((hin y h4).2.1 hy) h3
      · exact (hout y h4).2 hy
  rcases hsub with h3 | h3
  · exact eq_of_subset_of_card_le h3 hcard.ge
  · exact (eq_of_subset_of_card_le h3 hcard.le).symm

end OrbitCover.Squarefree
