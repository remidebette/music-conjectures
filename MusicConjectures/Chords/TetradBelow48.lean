module

public import MusicConjectures.Chords.TetradTo26
public import MusicConjectures.Chords.TetradTo30
public import MusicConjectures.Chords.TetradTo36
public import MusicConjectures.Chords.TetradTo44
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

/-!
# Four-note chords on every number of degrees below 48

**When 8 does not divide `n` and `n < 48`, two chords of four notes on `n` degrees whose orbit
covers have isomorphic nerves are affinely equivalent** (`tetradNerveConverse_of_lt`): by L. Babai's
theorem when `n` is prime (`tetradNerveConverse_prime`), and by the finite check
`tetradNerveConverse_of_counts` when it is not.

This is the case `n < 48` of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic
Haar graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof. For the multiples of 8 the statement is false.
-/

@[expose] public section

open Finset

namespace OrbitCover

set_option maxHeartbeats 4000000 in
/-- **On 45 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_fortyFive : TetradNerveConverse 45 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 21) 5 (by norm_num)
    [1, 3, 5, 9, 15] 0 (by decide +kernel)
    [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 19, 22, 23, 26, 28, 29, 31, 32, 34, 37, 38, 41, 43, 44]
    (by decide +kernel)
    []
    [{0, 1, 2, 16}, {0, 1, 2, 19}, {0, 1, 3, 16}, {0, 1, 5, 19}, {0, 1, 6, 7}, {0, 1, 6, 27},
      {0, 1, 7, 8}, {0, 1, 8, 9}, {0, 1, 8, 30}, {0, 1, 8, 38}, {0, 1, 9, 18}, {0, 1, 9, 19},
      {0, 1, 9, 26}, {0, 1, 9, 28}, {0, 1, 9, 36}, {0, 1, 10, 19}, {0, 1, 10, 20},
      {0, 1, 15, 19}, {0, 1, 15, 30}, {0, 1, 19, 20}, {0, 1, 19, 25}, {0, 3, 9, 21},
      {0, 3, 9, 33}, {0, 3, 12, 15}, {0, 3, 12, 30}, {0, 3, 15, 30}, {0, 5, 15, 30},
      {0, 9, 18, 27}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 46 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_fortySix : TetradNerveConverse 46 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2] 23 (by decide +kernel)
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45]
    (by decide +kernel)
    [{0, 1, 23, 24}]
    [{0, 1, 2, 11}, {0, 1, 2, 24}, {0, 1, 3, 23}, {0, 1, 3, 24}, {0, 1, 4, 23}, {0, 1, 4, 24},
      {0, 1, 5, 23}, {0, 1, 5, 24}, {0, 1, 6, 7}, {0, 1, 6, 22}, {0, 1, 6, 29}, {0, 1, 6, 41},
      {0, 1, 7, 8}, {0, 1, 7, 30}, {0, 1, 8, 23}, {0, 1, 11, 23}, {0, 1, 11, 36},
      {0, 1, 12, 35}, {0, 1, 17, 23}, {0, 1, 18, 24}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- **On fewer than 48 degrees, not a multiple of 8, the nerve determines every chord of four
notes** up to an affine map. -/
theorem tetradNerveConverse_of_lt {n : ℕ} [NeZero n] (h8 : ¬ 8 ∣ n) (hn : n < 48) :
    TetradNerveConverse n := by
  by_cases hp : n.Prime
  · exact tetradNerveConverse_prime hp
  by_cases h1 : n = 1
  · intro A _ hA
    have := card_le_univ A
    rw [ZMod.card, hA] at this
    omega
  have h0 := NeZero.ne n
  have hc : n = 4 ∨ n = 6 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 15 ∨ n = 18 ∨ n = 20 ∨
      n = 21 ∨ n = 22 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 30 ∨ n = 33 ∨ n = 34 ∨
      n = 35 ∨ n = 36 ∨ n = 38 ∨ n = 39 ∨ n = 42 ∨ n = 44 ∨ n = 45 ∨ n = 46 := by
    interval_cases n <;> first | omega | exact absurd (by norm_num) hp
  clear h0
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tetradNerveConverse_four
  · exact tetradNerveConverse_six
  · exact tetradNerveConverse_nine
  · exact tetradNerveConverse_ten
  · exact tetradNerveConverse_twelve
  · exact tetradNerveConverse_fourteen
  · exact tetradNerveConverse_fifteen
  · exact tetradNerveConverse_eighteen
  · exact tetradNerveConverse_twenty
  · exact tetradNerveConverse_twentyOne
  · exact tetradNerveConverse_twentyTwo
  · exact tetradNerveConverse_twentyFive
  · exact tetradNerveConverse_twentySix
  · exact tetradNerveConverse_twentySeven
  · exact tetradNerveConverse_twentyEight
  · exact tetradNerveConverse_thirty
  · exact tetradNerveConverse_thirtyThree
  · exact tetradNerveConverse_thirtyFour
  · exact tetradNerveConverse_thirtyFive
  · exact tetradNerveConverse_thirtySix
  · exact tetradNerveConverse_thirtyEight
  · exact tetradNerveConverse_thirtyNine
  · exact tetradNerveConverse_fortyTwo
  · exact tetradNerveConverse_fortyFour
  · exact tetradNerveConverse_fortyFive
  · exact tetradNerveConverse_fortySix

end OrbitCover
