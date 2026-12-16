module

public import MusicConjectures.Chords.TetradCounts

/-!
# Four-note chords on 27 to 30 degrees

On 27, 28 and 30 degrees, the nerve of the orbit cover determines a chord of four notes up to an
affine map, by the finite check `tetradNerveConverse_of_counts`. The lists are the chords with a
period and the chords with no period that the check leaves, one in each affine class. The result is
stated once for all numbers of degrees below 48 in `TetradBelow48`.
-/

@[expose] public section

open Finset

namespace OrbitCover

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

set_option maxHeartbeats 4000000 in
/-- **On 28 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentyEight : TetradNerveConverse 28 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 9) 2 (by norm_num)
    [1, 2, 4, 7] 14 (by decide +kernel)
    [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27]
    (by decide +kernel)
    [{0, 1, 14, 15}, {0, 2, 14, 16}, {0, 7, 14, 21}]
    [{0, 1, 2, 15}, {0, 1, 3, 14}, {0, 1, 4, 14}, {0, 1, 4, 15}, {0, 1, 4, 20}, {0, 1, 5, 14},
      {0, 1, 6, 15}, {0, 1, 7, 13}, {0, 1, 7, 14}, {0, 1, 7, 15}, {0, 1, 7, 21}, {0, 1, 8, 15},
      {0, 1, 8, 16}, {0, 1, 13, 14}, {0, 2, 4, 16}, {0, 2, 8, 12}, {0, 4, 8, 16}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- **On 30 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_thirty : TetradNerveConverse 30 :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ 13) 3 (by norm_num)
    [1, 2, 3, 5, 6, 10] 15 (by decide +kernel)
    [1, 7, 11, 13, 17, 19, 23, 29]
    (by decide +kernel)
    [{0, 1, 15, 16}, {0, 3, 15, 18}, {0, 5, 15, 20}]
    [{0, 1, 2, 11}, {0, 1, 2, 16}, {0, 1, 3, 11}, {0, 1, 3, 15}, {0, 1, 3, 16}, {0, 1, 4, 15},
      {0, 1, 4, 20}, {0, 1, 5, 16}, {0, 1, 5, 19}, {0, 1, 6, 11}, {0, 1, 6, 12}, {0, 1, 6, 13},
      {0, 1, 6, 15}, {0, 1, 6, 16}, {0, 1, 6, 18}, {0, 1, 6, 21}, {0, 1, 7, 13}, {0, 1, 7, 15},
      {0, 1, 7, 18}, {0, 1, 7, 20}, {0, 1, 7, 22}, {0, 1, 8, 23}, {0, 1, 9, 10}, {0, 1, 9, 11},
      {0, 1, 10, 15}, {0, 1, 10, 16}, {0, 1, 10, 19}, {0, 1, 10, 20}, {0, 1, 11, 12},
      {0, 1, 11, 15}, {0, 1, 12, 16}, {0, 2, 5, 8}, {0, 2, 5, 10}, {0, 2, 5, 20},
      {0, 2, 6, 14}, {0, 2, 6, 22}, {0, 2, 8, 10}, {0, 2, 8, 20}, {0, 2, 10, 20},
      {0, 3, 6, 18}, {0, 3, 9, 12}, {0, 5, 10, 20}, {0, 6, 12, 18}]
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

end OrbitCover
