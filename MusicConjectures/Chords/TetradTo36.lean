module

public import MusicConjectures.Chords.TetradCounts

/-!
# Four-note chords on 33 to 36 degrees

On 33, 34, 35 and 36 degrees, the nerve of the orbit cover determines a chord of four notes up to an
affine map, by the finite check `tetradNerveConverse_of_counts`. The lists are the chords with a
period and the chords with no period that the check leaves, one in each affine class. The result is
stated once for all numbers of degrees below 48 in `TetradBelow48`.
-/

@[expose] public section

open Finset

namespace OrbitCover

set_option maxHeartbeats 4000000 in
/-- **On 33 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirtyThree : TetradNerveConverse 33 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 3, 11] 0 (by decide +kernel)
    [1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 19, 20, 23, 25, 26, 28, 29, 31, 32]
    (by decide +kernel)
    []
    [{0, 1, 2, 12}, {0, 1, 3, 23}, {0, 1, 4, 11}, {0, 1, 6, 22}, {0, 1, 6, 23}, {0, 1, 6, 28},
      {0, 1, 7, 11}, {0, 1, 10, 11}, {0, 1, 10, 22}, {0, 1, 11, 22}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 34 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirtyFour : TetradNerveConverse 34 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2] 17 (by decide +kernel)
    [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33]
    (by decide +kernel)
    [{0, 1, 17, 18}]
    [{0, 1, 2, 18}, {0, 1, 3, 17}, {0, 1, 3, 18}, {0, 1, 4, 17}, {0, 1, 6, 17}, {0, 1, 9, 26},
      {0, 1, 10, 18}, {0, 1, 13, 14}, {0, 1, 13, 17}, {0, 2, 8, 10}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 35 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirtyFive : TetradNerveConverse 35 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 17) 4 (by norm_num)
    [1, 5, 7] 0 (by decide +kernel)
    [1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34]
    (by decide +kernel)
    []
    [{0, 1, 5, 15}, {0, 1, 5, 29}, {0, 1, 6, 7}, {0, 1, 6, 14}, {0, 1, 6, 21}, {0, 1, 7, 11},
      {0, 1, 7, 14}, {0, 1, 7, 15}, {0, 1, 7, 21}, {0, 1, 8, 14}, {0, 1, 8, 15},
      {0, 1, 11, 16}, {0, 5, 10, 20}, {0, 7, 14, 21}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 36 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirtySix : TetradNerveConverse 36 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2, 3, 4, 6, 9, 12] 18 (by decide +kernel)
    [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]
    (by decide +kernel)
    [{0, 1, 18, 19}, {0, 2, 18, 20}, {0, 3, 18, 21}, {0, 6, 18, 24}, {0, 9, 18, 27}]
    [{0, 1, 2, 13}, {0, 1, 2, 19}, {0, 1, 3, 18}, {0, 1, 3, 19}, {0, 1, 4, 18}, {0, 1, 4, 19},
      {0, 1, 5, 18}, {0, 1, 5, 19}, {0, 1, 6, 7}, {0, 1, 6, 12}, {0, 1, 6, 18}, {0, 1, 6, 19},
      {0, 1, 6, 24}, {0, 1, 9, 17}, {0, 1, 9, 18}, {0, 1, 9, 19}, {0, 1, 9, 27},
      {0, 1, 10, 11}, {0, 1, 10, 19}, {0, 1, 10, 20}, {0, 1, 11, 12}, {0, 1, 11, 13},
      {0, 1, 11, 18}, {0, 1, 12, 19}, {0, 1, 12, 24}, {0, 1, 15, 18}, {0, 1, 16, 19},
      {0, 1, 17, 18}, {0, 2, 4, 20}, {0, 2, 6, 20}, {0, 2, 12, 20}, {0, 2, 12, 24},
      {0, 3, 6, 21}, {0, 3, 9, 15}, {0, 3, 9, 18}, {0, 3, 9, 21}, {0, 3, 12, 21},
      {0, 3, 12, 24}, {0, 3, 15, 18}, {0, 4, 12, 24}, {0, 6, 12, 24}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

end OrbitCover
