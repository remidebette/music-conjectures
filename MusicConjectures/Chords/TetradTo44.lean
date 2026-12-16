module

public import MusicConjectures.Chords.TetradCounts

/-!
# Four-note chords on 38 to 44 degrees

On 38, 39, 42 and 44 degrees, the nerve of the orbit cover determines a chord of four notes up to an
affine map, by the finite check `tetradNerveConverse_of_counts`. The lists are the chords with a
period and the chords with no period that the check leaves, one in each affine class. The result is
stated once for all numbers of degrees below 48 in `TetradBelow48`.
-/

@[expose] public section

open Finset

namespace OrbitCover

set_option maxHeartbeats 4000000 in
/-- **On 38 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirtyEight : TetradNerveConverse 38 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2] 19 (by decide +kernel)
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 25, 27, 29, 31, 33, 35, 37]
    (by decide +kernel)
    [{0, 1, 19, 20}]
    [{0, 1, 2, 20}, {0, 1, 3, 19}, {0, 1, 3, 20}, {0, 1, 4, 19}, {0, 1, 5, 19}, {0, 1, 6, 7},
      {0, 1, 7, 11}, {0, 1, 7, 20}, {0, 1, 8, 19}, {0, 1, 8, 20}, {0, 1, 9, 19},
      {0, 1, 10, 29}, {0, 2, 6, 16}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 39 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirtyNine : TetradNerveConverse 39 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 3, 13] 0 (by decide +kernel)
    [1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 19, 20, 22, 23, 25, 28, 29, 31, 32, 34, 35, 37, 38]
    (by decide +kernel)
    []
    [{0, 1, 2, 14}, {0, 1, 3, 14}, {0, 1, 4, 26}, {0, 1, 6, 7}, {0, 1, 6, 14}, {0, 1, 6, 31},
      {0, 1, 7, 26}, {0, 1, 7, 27}, {0, 1, 7, 33}, {0, 1, 13, 25}, {0, 1, 13, 26},
      {0, 1, 14, 15}, {0, 1, 14, 18}, {0, 1, 16, 22}, {0, 3, 9, 27}, {0, 3, 9, 33}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 42 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_fortyTwo : TetradNerveConverse 42 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2, 3, 6, 7, 14] 21 (by decide +kernel)
    [1, 5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41]
    (by decide +kernel)
    [{0, 1, 21, 22}, {0, 3, 21, 24}, {0, 7, 21, 28}]
    [{0, 1, 2, 15}, {0, 1, 2, 22}, {0, 1, 3, 21}, {0, 1, 3, 22}, {0, 1, 3, 29}, {0, 1, 4, 14},
      {0, 1, 4, 21}, {0, 1, 4, 22}, {0, 1, 6, 7}, {0, 1, 6, 12}, {0, 1, 6, 18}, {0, 1, 6, 22},
      {0, 1, 6, 24}, {0, 1, 6, 27}, {0, 1, 6, 29}, {0, 1, 6, 30}, {0, 1, 6, 36}, {0, 1, 6, 37},
      {0, 1, 7, 8}, {0, 1, 7, 13}, {0, 1, 7, 14}, {0, 1, 7, 19}, {0, 1, 7, 21}, {0, 1, 7, 22},
      {0, 1, 7, 28}, {0, 1, 7, 35}, {0, 1, 7, 36}, {0, 1, 8, 15}, {0, 1, 8, 21}, {0, 1, 8, 22},
      {0, 1, 8, 29}, {0, 1, 8, 30}, {0, 1, 8, 35}, {0, 1, 9, 21}, {0, 1, 9, 22}, {0, 1, 9, 29},
      {0, 1, 9, 30}, {0, 1, 10, 14}, {0, 1, 10, 31}, {0, 1, 10, 33}, {0, 1, 11, 32},
      {0, 1, 12, 13}, {0, 1, 12, 22}, {0, 1, 12, 29}, {0, 1, 13, 14}, {0, 1, 13, 15},
      {0, 1, 13, 21}, {0, 1, 13, 28}, {0, 1, 14, 16}, {0, 1, 14, 22}, {0, 1, 14, 28},
      {0, 1, 15, 16}, {0, 1, 15, 21}, {0, 1, 15, 22}, {0, 2, 6, 16}, {0, 2, 8, 28},
      {0, 2, 8, 32}, {0, 2, 9, 16}, {0, 2, 9, 18}, {0, 2, 9, 30}, {0, 2, 9, 35},
      {0, 2, 14, 26}, {0, 2, 14, 28}, {0, 2, 16, 18}, {0, 3, 6, 24}, {0, 3, 12, 18},
      {0, 6, 12, 24}, {0, 7, 14, 28}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 44 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_fortyFour : TetradNerveConverse 44 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2, 4, 11] 22 (by decide +kernel)
    [1, 3, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 37, 39, 41, 43]
    (by decide +kernel)
    [{0, 1, 22, 23}, {0, 2, 22, 24}, {0, 11, 22, 33}]
    [{0, 1, 2, 12}, {0, 1, 2, 23}, {0, 1, 3, 22}, {0, 1, 3, 23}, {0, 1, 4, 22}, {0, 1, 4, 23},
      {0, 1, 5, 22}, {0, 1, 5, 23}, {0, 1, 6, 7}, {0, 1, 6, 17}, {0, 1, 6, 22}, {0, 1, 6, 23},
      {0, 1, 6, 28}, {0, 1, 6, 39}, {0, 1, 7, 8}, {0, 1, 7, 22}, {0, 1, 8, 23}, {0, 1, 11, 21},
      {0, 1, 11, 22}, {0, 1, 11, 23}, {0, 1, 11, 33}, {0, 1, 12, 13}, {0, 1, 12, 23},
      {0, 1, 12, 24}, {0, 1, 13, 22}, {0, 1, 14, 23}, {0, 1, 21, 22}, {0, 2, 4, 24},
      {0, 2, 12, 34}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

end OrbitCover
