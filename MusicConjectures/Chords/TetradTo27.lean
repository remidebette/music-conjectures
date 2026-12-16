module

public import MusicConjectures.Chords.TetradCounts
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

/-!
# Four-note chords on at most 27 degrees

On 4, 6, 9, 10, 12, 14, 15, 18, 20, 21, 22, 25, 26 and 27 degrees, the nerve of the orbit cover
determines a chord of four notes up to an affine map, by the finite check
`tetradNerveConverse_of_counts`. The lists are the chords with a period and the chords with no
period that the check leaves, one in each affine class.

With the prime numbers of degrees (`tetradNerveConverse_prime`, by L. Babai's theorem), this settles
the numbers of degrees up to 27 that 8 does not divide (`tetradNerveConverse_of_le`). All the larger
numbers are in `TetradNerve`.
-/

@[expose] public section

open Finset

namespace OrbitCover

set_option maxHeartbeats 4000000 in
/-- **On 4 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_four : TetradNerveConverse 4 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1] 2 (by decide +kernel)
    [1, 3]
    (by decide +kernel)
    [{0, 1, 2, 3}]
    []
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 6 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_six : TetradNerveConverse 6 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 2] 3 (by decide +kernel)
    [1, 5]
    (by decide +kernel)
    [{0, 1, 3, 4}]
    [{0, 1, 2, 4}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 9 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_nine : TetradNerveConverse 9 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 3] 0 (by decide +kernel)
    [1, 2, 4, 5, 7, 8]
    (by decide +kernel)
    []
    [{0, 1, 3, 6}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 10 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_ten : TetradNerveConverse 10 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 2] 5 (by decide +kernel)
    [1, 3, 7, 9]
    (by decide +kernel)
    [{0, 1, 5, 6}]
    [{0, 1, 2, 6}, {0, 1, 3, 4}, {0, 2, 4, 6}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 12 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twelve : TetradNerveConverse 12 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 2, 3, 4] 6 (by decide +kernel)
    [1, 5, 7, 11]
    (by decide +kernel)
    [{0, 1, 6, 7}, {0, 2, 6, 8}, {0, 3, 6, 9}]
    [{0, 1, 2, 7}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 7}, {0, 1, 4, 7}, {0, 1, 4, 8},
      {0, 1, 5, 6}, {0, 2, 4, 8}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 14 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_fourteen : TetradNerveConverse 14 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 2] 7 (by decide +kernel)
    [1, 3, 5, 9, 11, 13]
    (by decide +kernel)
    [{0, 1, 7, 8}]
    [{0, 1, 2, 8}, {0, 1, 4, 6}, {0, 2, 4, 8}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 15 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_fifteen : TetradNerveConverse 15 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 3, 5] 0 (by decide +kernel)
    [1, 2, 4, 7, 8, 11, 13, 14]
    (by decide +kernel)
    []
    [{0, 1, 3, 7}, {0, 1, 3, 11}, {0, 1, 4, 5}, {0, 1, 4, 10}, {0, 1, 5, 10}, {0, 3, 6, 9}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 18 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_eighteen : TetradNerveConverse 18 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 2, 3, 6] 9 (by decide +kernel)
    [1, 5, 7, 11, 13, 17]
    (by decide +kernel)
    [{0, 1, 9, 10}, {0, 3, 9, 12}]
    [{0, 1, 2, 10}, {0, 1, 3, 10}, {0, 1, 6, 10}, {0, 1, 6, 12}, {0, 2, 6, 12}, {0, 3, 6, 12}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 20 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twenty : TetradNerveConverse 20 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 2, 4, 5] 10 (by decide +kernel)
    [1, 3, 7, 9, 11, 13, 17, 19]
    (by decide +kernel)
    [{0, 1, 10, 11}, {0, 2, 10, 12}, {0, 5, 10, 15}]
    [{0, 1, 2, 11}, {0, 1, 3, 10}, {0, 1, 3, 14}, {0, 1, 4, 11}, {0, 1, 4, 13}, {0, 1, 5, 9},
      {0, 1, 5, 10}, {0, 1, 5, 11}, {0, 1, 5, 15}, {0, 1, 6, 11}, {0, 1, 6, 12}, {0, 1, 9, 10},
      {0, 2, 4, 12}, {0, 2, 6, 8}, {0, 4, 8, 12}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 21 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentyOne : TetradNerveConverse 21 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 3, 7] 0 (by decide +kernel)
    [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20]
    (by decide +kernel)
    []
    [{0, 1, 3, 8}, {0, 1, 4, 14}, {0, 1, 4, 16}, {0, 1, 7, 13}, {0, 1, 7, 14}, {0, 1, 8, 9},
      {0, 3, 6, 12}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 22 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentyTwo : TetradNerveConverse 22 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 2] 11 (by decide +kernel)
    [1, 3, 5, 7, 9, 13, 15, 17, 19, 21]
    (by decide +kernel)
    [{0, 1, 11, 12}]
    [{0, 1, 2, 12}, {0, 1, 6, 17}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 25 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentyFive : TetradNerveConverse 25 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 5] 0 (by decide +kernel)
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24]
    (by decide +kernel)
    []
    [{0, 1, 4, 22}, {0, 5, 10, 15}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 26 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentySix : TetradNerveConverse 26 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 2] 13 (by decide +kernel)
    [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25]
    (by decide +kernel)
    [{0, 1, 13, 14}]
    [{0, 1, 2, 14}, {0, 1, 3, 9}, {0, 1, 3, 13}, {0, 1, 5, 6}, {0, 1, 5, 14}, {0, 1, 7, 20},
      {0, 2, 6, 18}, {0, 2, 6, 22}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 27 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentySeven : TetradNerveConverse 27 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 5) 1 (by norm_num)
    [1, 3, 9] 0 (by decide +kernel)
    [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26]
    (by decide +kernel)
    []
    [{0, 1, 9, 18}, {0, 3, 9, 18}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- **On at most 27 degrees, not a multiple of 8, the nerve determines every chord of four notes**
up to an affine map. -/
theorem tetradNerveConverse_of_le {n : ℕ} [NeZero n] (h8 : ¬ 8 ∣ n) (hn : n ≤ 27) :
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
      n = 21 ∨ n = 22 ∨ n = 25 ∨ n = 26 ∨ n = 27 := by
    interval_cases n <;> first | omega | exact absurd (by norm_num) hp
  clear h0
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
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

end OrbitCover
