module

public import MusicConjectures.Paths.SquareBundleGroup
public import MusicConjectures.Paths.SmallTurnGroups

/-!
# Six neighbours, two of them their own opposites: every finite commutative group

**`FibreSwitches.isHamiltonDecomposableInto_of_two_own_opposites`**: `±s`, `±r`, `a`, `b` are six
different elements, none 0, of a finite commutative group that they generate, with `2 a = 0` and
`2 b = 0`. Then the edges of the graph split into three Hamilton cycles.

Let `K` be `0`, `a`, `b`, `a + b`. The cases:

* the classes of `s` and `r` give four neighbours in the quotient by `K`: `SquareBundleGroup.lean`;
* these classes are equal or opposite, and the quotient has 3 elements or more:
  `TwoOwnOpposites.lean`;
* one of these classes is its own opposite. Then `r`, say, reaches 8 elements with `a` and `b`. When
  this part has index 3 or more, it is a layer of `SmallTurnGroups.lean`. When it has index 1 or 2,
  the group has 8 or 16 elements, and the kernel checks three Hamilton cycles in each of the 27
  cases (`scripts/alspach_square_bundle.py --small`).

The unconfirmed preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), not refereed, states
this as Theorem 7, p. 8. The case of the four neighbours follows its Lemma 6, pp. 6-8; the other
cases and all the formal proofs are our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks

universe v

/-! ### Groups of 8 and 16 elements -/

/-- Three Hamilton cycles for `n` layers of 8 places, `2 r` the place `w`, `n s` the place
`j r + v`: `((n, w, j, v), colours, walks)`. -/
def smallTours : List ((ℕ × ℕ × ℕ × ℕ) × List (List (List ℕ)) × List (List ℕ)) := [
  ((1, 1, 1, 2), [[[2, 2, 2, 2, 2, 0, 2, 0], [0, 0, 0, 0, 1, 2, 1, 2], [1, 0, 1, 1, 1, 1, 0,
   1]]], [[2, 5, 3, 7, 1, 3, 4, 2], [4, 3, 4, 4, 4, 2, 4], [0, 6, 0, 6, 0, 6, 2, 0, 6, 0, 6, 0,
   6]]),
  ((1, 1, 1, 3), [[[2, 2, 1, 2, 2, 0, 1, 0], [0, 2, 0, 1, 1, 2, 2, 2], [0, 1, 1, 0, 1, 0, 0,
   1]]], [[2, 5, 3, 5, 7, 1, 4, 0, 6], [5, 0, 6, 5, 2, 4, 2, 4], [0, 6, 2, 7, 1, 7, 1, 3, 7, 1,
   2]]),
  ((1, 2, 1, 1), [[[1, 1, 0, 2, 0, 1, 0, 1], [2, 0, 2, 0, 2, 2, 0, 2], [2, 1, 0, 1, 0, 2, 1,
   1]]], [[5, 0, 6, 3, 7, 1, 4, 3, 7, 1], [0, 6, 0, 6, 5, 5, 0, 6, 5, 5], [2, 2, 2, 7, 1, 3, 4,
   2]]),
  ((1, 2, 1, 3), [[[1, 1, 2, 0, 2, 2, 2, 0], [2, 0, 2, 2, 1, 1, 0, 2], [0, 1, 1, 0, 0, 1, 1,
   0]]], [[4, 2, 5, 7, 1, 4, 7, 1, 4], [0, 6, 5, 2, 5, 0, 6, 4, 2], [2, 0, 6, 3, 3, 7, 1, 3, 0,
   6]]),
  ((1, 3, 1, 1), [[[0, 1, 0, 1, 1, 1, 0, 0], [2, 2, 1, 2, 0, 2, 0, 1], [1, 2, 2, 0, 0, 1, 2,
   2]]], [[0, 6, 5, 2, 4, 0, 6, 0, 6, 3], [4, 0, 6, 0, 6, 2, 7, 1, 7, 1, 4], [2, 5, 5, 3, 5, 2,
   2]]),
  ((1, 3, 1, 2), [[[2, 2, 1, 1, 0, 0, 1, 1], [0, 1, 0, 0, 2, 0, 2, 1], [1, 0, 2, 2, 2, 2, 1,
   0]]], [[2, 0, 6, 4, 2, 4, 3, 3], [4, 2, 7, 1, 7, 1, 4, 7, 1, 7, 1], [0, 6, 2, 0, 6, 5, 5, 2,
   4]]),
  ((2, 1, 0, 1), [[[2, 1, 1, 1, 0, 2, 1, 0], [1, 2, 0, 2, 0, 0, 2, 2], [2, 0, 0, 1, 1, 1, 2, 1]],
   [[1, 1, 0, 2, 0, 2, 0, 0], [1, 0, 1, 1, 2, 0, 0, 2], [2, 0, 0, 2, 1, 1, 2, 2]]], [[5, 2, 7, 1,
   1, 7, 1, 2, 5, 2, 2, 5, 0, 6, 5, 3, 0, 0, 6], [2, 4, 4, 4, 0, 3, 1, 5, 0, 2, 5, 5, 3, 0, 6, 0],
   [0, 4, 3, 5, 5, 2, 5, 0, 6, 3, 3, 3, 4, 7, 1, 1, 3]]),
  ((2, 1, 0, 2), [[[2, 2, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 0, 0], [1, 2, 2, 2, 1, 2, 2, 1]],
   [[1, 1, 1, 0, 2, 2, 2, 2], [1, 1, 0, 1, 0, 0, 2, 2], [0, 2, 2, 1, 2, 0, 1, 1]]], [[2, 0, 2, 5,
   3, 4, 1, 2, 0, 2, 1, 2, 0, 0, 6, 2], [4, 3, 4, 0, 3, 0, 6, 2, 4, 3, 7, 1, 2, 5, 5, 3, 4], [0,
   5, 3, 0, 6, 4, 7, 1, 5, 0, 6, 4, 7, 1, 2, 5, 1, 4, 4]]),
  ((2, 1, 0, 3), [[[1, 2, 0, 0, 2, 1, 1, 0], [0, 0, 2, 1, 1, 1, 1, 1], [2, 0, 0, 2, 2, 2, 0, 2]],
   [[2, 1, 1, 2, 0, 0, 0, 1], [1, 2, 0, 0, 0, 0, 2, 2], [0, 1, 2, 1, 2, 1, 1, 2]]], [[2, 5, 7, 1,
   2, 4, 3, 0, 6, 0, 3, 1, 5, 2, 7, 1, 3, 1], [0, 2, 5, 1, 2, 2, 2, 7, 1, 4, 4, 0, 6, 3, 7, 1, 5,
   1], [4, 0, 2, 5, 1, 4, 4, 4, 3, 5, 7, 1, 5, 3, 4, 2]]),
  ((2, 1, 1, 0), [[[1, 2, 1, 2, 1, 1, 2, 0], [0, 2, 0, 2, 1, 2, 0, 2], [1, 0, 2, 1, 0, 0, 2, 1]],
   [[2, 1, 1, 1, 0, 0, 1, 0], [2, 2, 0, 1, 0, 0, 0, 2], [1, 0, 0, 2, 2, 1, 1, 2]]], [[2, 4, 4, 0,
   0, 6, 2, 2, 5, 7, 1, 2, 4, 3, 3, 4, 3], [0, 4, 0, 6, 0, 4, 3, 0, 6, 4, 7, 1, 1, 5, 7, 1, 4, 1,
   2], [5, 3, 3, 0, 4, 3, 4, 1, 4, 7, 1, 2, 4, 3, 1, 2]]),
  ((2, 1, 1, 1), [[[0, 1, 2, 2, 1, 2, 0, 0], [2, 2, 1, 1, 0, 0, 1, 2], [1, 2, 1, 0, 0, 1, 2, 2]],
   [[1, 1, 0, 0, 2, 0, 0, 0], [2, 2, 1, 1, 0, 1, 2, 2], [2, 0, 0, 1, 0, 1, 1, 2]]], [[0, 5, 0, 6,
   0, 0, 6, 4, 7, 1, 1, 7, 1, 5, 3, 4, 0, 6, 3, 4], [4, 0, 0, 6, 0, 5, 3, 5, 2, 5, 2, 0, 6, 4, 3,
   3, 3], [2, 5, 5, 2, 0, 3, 4, 2, 1, 5, 2, 0, 3, 5, 2]]),
  ((2, 1, 1, 2), [[[2, 1, 0, 0, 0, 2, 1, 2], [1, 0, 2, 2, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1, 2, 1]],
   [[0, 0, 2, 2, 2, 2, 2, 0], [1, 0, 2, 2, 2, 0, 0, 0], [2, 1, 1, 1, 1, 1, 0, 1]]], [[3, 3, 3, 0,
   5, 2, 1, 3, 7, 1, 3, 3, 0, 6, 2, 0, 3], [2, 4, 4, 4, 0, 5, 5, 5, 3, 5, 5, 5, 1, 4, 4], [0, 4,
   3, 0, 6, 2, 0, 3, 0, 6, 0, 0, 6, 2, 4, 7, 1, 2, 0, 6]]),
  ((2, 1, 1, 3), [[[0, 2, 0, 2, 0, 0, 1, 2], [2, 1, 2, 1, 2, 0, 2, 1], [1, 0, 1, 0, 1, 2, 0, 0]],
   [[0, 1, 2, 1, 2, 1, 2, 0], [1, 0, 0, 0, 1, 2, 1, 1], [2, 0, 1, 2, 2, 1, 0, 2]]], [[0, 0, 6, 4,
   4, 0, 5, 3, 1, 5, 5, 7, 1, 3, 5, 2, 1], [4, 2, 5, 7, 1, 3, 1, 7, 1, 3, 3, 5, 3, 5, 0, 6, 2, 2],
   [2, 2, 0, 5, 3, 5, 0, 6, 2, 2, 0, 4, 0, 6, 4, 0, 4]]),
  ((2, 2, 0, 1), [[[2, 2, 0, 2, 1, 1, 2, 2], [1, 0, 1, 0, 2, 2, 1, 1], [0, 1, 2, 1, 0, 2, 2, 0]],
   [[2, 0, 0, 0, 1, 0, 1, 0], [0, 1, 2, 1, 2, 0, 1, 1], [0, 2, 1, 1, 2, 2, 0, 0]]], [[4, 2, 5, 7,
   1, 2, 0, 6, 0, 0, 6, 2, 4, 7, 1, 4, 4, 3, 4], [2, 0, 0, 6, 0, 3, 3, 3, 4, 4, 3, 0, 6, 2, 4, 4,
   2], [0, 0, 6, 0, 4, 1, 3, 4, 0, 5, 5, 2, 2, 1, 4, 2]]),
  ((2, 2, 0, 2), [[[0, 0, 2, 2, 0, 2, 0, 1], [1, 0, 1, 2, 2, 1, 2, 1], [2, 1, 1, 0, 1, 2, 2, 0]],
   [[0, 0, 0, 2, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0, 1, 2], [2, 1, 2, 1, 2, 1, 2, 2]]], [[0, 0, 6, 5,
   7, 1, 1, 2, 7, 1, 3, 3, 0, 6, 4, 0, 0, 6, 0, 2], [2, 4, 2, 5, 3, 0, 5, 3, 4, 4, 2, 2, 2, 0, 6,
   3], [4, 7, 1, 1, 2, 5, 0, 5, 5, 5, 2, 5, 5, 1, 3, 5]]),
  ((2, 2, 0, 3), [[[2, 2, 0, 1, 0, 1, 1, 1], [1, 2, 2, 2, 1, 1, 1, 1], [0, 0, 2, 0, 0, 0, 2, 0]],
   [[2, 1, 1, 0, 2, 0, 2, 2], [1, 0, 2, 0, 1, 2, 1, 2], [0, 1, 0, 2, 2, 1, 0, 0]]], [[4, 4, 4, 0,
   4, 4, 2, 0, 6, 5, 5, 5, 0, 5, 5, 3], [2, 2, 7, 1, 4, 1, 3, 0, 4, 1, 2, 7, 1, 3, 3, 3, 1], [0,
   0, 6, 2, 7, 1, 4, 2, 4, 2, 0, 6, 3, 0, 3, 0, 6, 5, 3]]),
  ((2, 2, 1, 0), [[[2, 1, 2, 2, 2, 1, 2, 1], [0, 1, 0, 1, 1, 0, 1, 2], [2, 0, 0, 1, 0, 2, 1, 0]],
   [[2, 2, 2, 0, 2, 2, 1, 0], [1, 2, 0, 2, 1, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 2]]], [[2, 4, 2, 5,
   7, 1, 5, 5, 5, 3, 4, 4, 4, 0, 6, 4, 3], [3, 4, 2, 5, 2, 0, 2, 1, 2, 0, 2, 4, 3, 3, 3], [0, 0,
   6, 0, 0, 6, 0, 0, 6, 0, 5, 3, 1, 7, 1, 3, 0, 6, 4, 2]]),
  ((2, 2, 1, 1), [[[1, 2, 2, 0, 0, 1, 1, 1], [2, 1, 2, 1, 1, 2, 0, 2], [0, 1, 1, 0, 2, 0, 0, 2]],
   [[0, 1, 0, 1, 2, 0, 0, 2], [2, 1, 2, 1, 1, 2, 2, 0], [0, 2, 1, 0, 0, 2, 1, 0]]], [[4, 7, 1, 5,
   2, 5, 0, 6, 4, 7, 1, 5, 1, 4, 7, 1, 5, 1, 5], [0, 5, 3, 5, 1, 7, 1, 2, 1, 3, 5, 2, 0, 3, 0, 6,
   2], [2, 4, 2, 7, 1, 3, 3, 3, 1, 2, 5, 2, 0, 4, 3, 4]]),
  ((2, 2, 1, 2), [[[1, 0, 0, 2, 2, 1, 1, 0], [0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 2, 1, 1, 2, 2, 2]],
   [[0, 1, 0, 0, 2, 1, 2, 1], [1, 2, 2, 2, 1, 0, 0, 0], [2, 1, 2, 1, 0, 2, 0, 1]]], [[2, 7, 1, 1,
   2, 7, 1, 3, 4, 4, 2, 0, 6, 2, 2, 0, 2, 1], [0, 2, 2, 5, 5, 0, 6, 2, 7, 1, 1, 5, 2, 5, 7, 1, 4,
   1], [5, 7, 1, 3, 4, 4, 2, 4, 3, 1, 5, 2, 4, 4, 4, 0]]),
  ((2, 2, 1, 3), [[[1, 1, 0, 1, 1, 0, 2, 2], [0, 2, 1, 2, 2, 2, 1, 1], [2, 0, 0, 1, 0, 1, 2, 0]],
   [[0, 0, 1, 1, 0, 2, 0, 2], [2, 2, 1, 0, 0, 0, 0, 0], [1, 2, 2, 2, 1, 1, 2, 1]]], [[2, 4, 0, 2,
   2, 2, 0, 6, 5, 7, 1, 3, 0, 6, 5, 7, 1, 2, 1], [0, 4, 1, 3, 5, 7, 1, 2, 5, 5, 5, 1, 7, 1, 1, 4,
   2], [4, 2, 2, 2, 0, 0, 6, 3, 5, 0, 4, 3, 5, 5, 5, 2]]),
  ((2, 3, 0, 1), [[[1, 1, 0, 2, 0, 0, 0, 2], [0, 2, 2, 0, 2, 1, 0, 2], [1, 0, 2, 1, 1, 0, 2, 1]],
   [[2, 0, 1, 0, 2, 1, 1, 1], [0, 1, 2, 0, 1, 2, 0, 1], [2, 2, 0, 1, 2, 0, 1, 2]]], [[2, 0, 3, 5,
   1, 7, 1, 2, 5, 1, 4, 3, 5, 3, 0, 2], [0, 3, 0, 6, 5, 7, 1, 4, 2, 4, 0, 6, 4, 3, 5, 7, 1, 3, 1],
   [5, 2, 4, 2, 0, 5, 5, 0, 6, 2, 7, 1, 4, 2, 2, 5, 1]]),
  ((2, 3, 0, 2), [[[2, 2, 0, 2, 2, 0, 0, 0], [2, 2, 2, 0, 1, 2, 1, 1], [0, 0, 1, 1, 0, 1, 1, 2]],
   [[0, 2, 0, 1, 0, 2, 0, 1], [0, 0, 2, 0, 2, 1, 1, 1], [1, 0, 2, 1, 1, 2, 1, 2]]], [[4, 4, 2, 0,
   3, 5, 2, 1, 5, 7, 1, 1, 7, 1, 3, 0, 6, 0], [5, 5, 3, 5, 2, 7, 1, 4, 3, 5, 5, 2, 5, 3, 0, 6, 4],
   [0, 5, 2, 5, 5, 0, 6, 4, 3, 3, 3, 0, 0, 6, 0, 3, 1]]),
  ((2, 3, 0, 3), [[[2, 1, 1, 1, 0, 0, 2, 2], [2, 2, 2, 0, 0, 1, 0, 1], [0, 1, 0, 2, 2, 0, 1, 1]],
   [[2, 0, 2, 1, 2, 0, 1, 1], [1, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 2, 1, 2, 2, 0]]], [[4, 3, 7, 1,
   1, 4, 3, 3, 0, 2, 2, 4, 3, 4, 4, 0, 6], [3, 4, 4, 7, 1, 2, 2, 4, 2, 1, 3, 7, 1, 2, 1, 4, 0],
   [0, 0, 6, 4, 2, 0, 4, 0, 6, 0, 5, 3, 4, 4, 0, 6, 2, 5]]),
  ((2, 3, 1, 0), [[[1, 1, 0, 2, 2, 0, 2, 2], [0, 0, 0, 0, 1, 2, 1, 2], [2, 2, 1, 1, 1, 1, 0, 1]],
   [[2, 2, 2, 0, 0, 2, 0, 0], [0, 0, 0, 0, 1, 1, 2, 2], [0, 1, 1, 2, 2, 1, 1, 1]]], [[2, 5, 3, 0,
   2, 0, 6, 2, 0, 3, 5, 2, 0, 6, 2, 7, 1, 2], [0, 5, 3, 4, 4, 4, 2, 5, 1, 3, 5, 5, 5, 2, 4], [4,
   4, 0, 4, 0, 6, 0, 2, 0, 6, 2, 7, 1, 5, 1, 7, 1, 3, 1]]),
  ((2, 3, 1, 1), [[[2, 0, 1, 1, 1, 2, 0, 2], [2, 1, 1, 1, 0, 2, 2, 0], [1, 2, 0, 2, 1, 0, 2, 1]],
   [[0, 0, 2, 0, 0, 0, 1, 0], [1, 1, 1, 0, 2, 0, 2, 1], [2, 1, 0, 2, 2, 1, 0, 2]]], [[5, 7, 1, 5,
   1, 7, 1, 2, 0, 6, 0, 0, 6, 2, 7, 1, 2, 4, 0, 6, 4], [4, 2, 5, 0, 3, 3, 5, 3, 4, 1, 2, 4, 3, 0,
   2], [0, 4, 3, 5, 1, 7, 1, 5, 3, 4, 1, 2, 5, 5, 3, 4]]),
  ((2, 3, 1, 2), [[[0, 1, 0, 0, 2, 2, 2, 2], [0, 0, 2, 1, 0, 0, 1, 2], [2, 2, 1, 2, 1, 1, 1, 0]],
   [[0, 0, 2, 2, 0, 1, 1, 1], [2, 0, 0, 2, 0, 2, 2, 1], [2, 1, 1, 1, 1, 0, 1, 0]]], [[0, 0, 6, 5,
   7, 1, 2, 4, 4, 3, 1, 3, 3, 7, 1, 2, 1, 3], [5, 7, 1, 2, 5, 5, 5, 1, 3, 4, 4, 4, 3, 7, 1, 4, 4],
   [4, 4, 4, 2, 0, 2, 5, 2, 1, 7, 1, 3, 1, 7, 1, 2, 1]]),
  ((2, 3, 1, 3), [[[0, 0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 1, 2, 1, 2, 2], [1, 2, 0, 0, 2, 2, 1, 0]],
   [[0, 1, 0, 0, 2, 1, 2, 0], [1, 2, 0, 2, 2, 2, 2, 2], [1, 0, 2, 1, 0, 0, 1, 1]]], [[0, 0, 6, 4,
   0, 3, 0, 6, 3, 0, 4, 0, 6, 0, 4, 4, 0, 6, 4], [2, 5, 7, 1, 5, 2, 5, 5, 1, 3, 0, 4, 1, 3, 0, 0,
   6], [3, 5, 5, 2, 5, 3, 3, 7, 1, 2, 2, 2, 4, 3, 3, 3]])]

/-- The colours and the walks, as a start of `TurnCheck.lean`. -/
def smallTurn (n : ℕ) (T : List (List (List ℕ)) × List (List ℕ)) : Turn := ⟨n, 0, T.1, [], T.2, []⟩

/-- Two edges of each colour at each place. -/
def SmallTwo (n : ℕ) (w : Fin 4) (j : ℕ) (v : Fin 4) (T : List (List (List ℕ)) × List (List ℕ)) :
    Prop :=
  ∀ l < n, Two (layerSteps 1 w) (rising false)
    (below (layerSteps 1 w) (Turn.word 3 (rank 1) T.1) n (closing 1 w j v) l)
    (Turn.word 3 (rank 1) T.1 l)

instance (n : ℕ) (w : Fin 4) (j : ℕ) (v : Fin 4) (T : List (List (List ℕ)) × List (List ℕ)) :
    Decidable (SmallTwo n w j v T) := by unfold SmallTwo; infer_instance

/-- `s` is not its own opposite, and with one layer it is neither `r` nor `-r`. -/
def SmallCase (n : ℕ) (w : Fin 4) (j : ℕ) (v : Fin 4) : Prop :=
  w ≠ 0 ∧ ¬ (j = 0 ∧ v = 0) ∧ (n = 1 → j = 1 ∧ v ≠ 0 ∧ v ≠ w)

instance (n : ℕ) (w : Fin 4) (j : ℕ) (v : Fin 4) : Decidable (SmallCase n w j v) := by
  unfold SmallCase; infer_instance

theorem smallTours_good : ∀ (n : Fin 2) (w : Fin 4) (j : Fin 2) (v : Fin 4),
    SmallCase (n + 1) w j v → ∃ T ∈ smallTours, T.1 = (n.val + 1, w.val, j.val, v.val) ∧
      SmallTwo (n + 1) w j v T.2 ∧ (smallTurn (n + 1) T.2).Joined (layerSteps 1 w) (rising false)
        (closing 1 w j v) 0 (rank 1) := by
  decide +kernel

variable {A : Type v} [AddCommGroup A] {a b : A}

/-- **`r`, `a`, `b` reach 8 elements**, a part of any index. -/
theorem isHamiltonDecomposableInto_of_eight [Finite A] {s r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (hr : (r : A ⧸ fibreGroup ha hb) + r = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have hK := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  have ss : s ≠ -s := fun e => absurd (six.steps (a₁ := (0, true)) (a₂ := (0, false)) e) (by decide)
  have rr : r ≠ -r := fun e => absurd (six.steps (a₁ := (1, true)) (a₂ := (1, false)) e) (by decide)
  have sr : s ≠ r := fun e => absurd (six.steps (a₁ := (0, true)) (a₂ := (1, true)) e) (by decide)
  have sr' : s ≠ -r := fun e =>
    absurd (six.steps (a₁ := (0, true)) (a₂ := (1, false)) e) (by decide)
  obtain ⟨w, hw⟩ : ∃ w, r + r = spot a b w :=
    (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff (r + r)).1 hr)
  have w0 : w ≠ 0 := by
    rintro rfl
    exact rr (eq_neg_of_add_eq_zero_left hw)
  have hx : (1 + 1) • r = spot a b w := by rw [← hw]; exact two_nsmul r
  -- the part `H`
  let H := AddSubgroup.closure ({r, a, b} : Set A)
  have mem : ∀ y ∈ ({r, a, b} : Set A), y ∈ H := fun y hy => AddSubgroup.subset_closure hy
  let r' : H := ⟨r, mem r (by simp)⟩
  let a' : H := ⟨a, mem a (by simp)⟩
  let b' : H := ⟨b, mem b (by simp)⟩
  have gen' : AddSubgroup.closure {r', a', b'} = ⊤ := by
    have e : ({r', a', b'} : Set H) = ((↑) : H → A) ⁻¹' {r, a, b} := by
      ext y
      simp [r', a', b', Subtype.ext_iff]
    rw [e]
    exact AddSubgroup.closure_closure_coe_preimage
  have at' : ∀ v, ((spot a' b' v : H) : A) = spot a b v := by
    intro v
    fin_cases v <;> rfl
  obtain ⟨m, cH, ⟨c, hc⟩, bij⟩ := layers (s := r') (a := a') (b := b') (Subtype.ext ha)
    (Subtype.ext hb) (fun h => six.a0 (congrArg Subtype.val h))
    (fun h => six.b0 (congrArg Subtype.val h)) (fun h => six.ne (congrArg Subtype.val h)) gen'
  have hc' : m • r = spot a b c := by rw [← at', ← hc]; rfl
  obtain rfl : m = 2 := by
    rcases Nat.lt_or_ge m 2 with h1 | h1
    · have : 0 < Nat.card H := Nat.card_pos
      obtain rfl : m = 1 := by omega
      rw [one_nsmul] at hc'
      have : r + r = 0 := by rw [hc', ← spot_plus ha hb, plus_self]; rfl
      exact absurd (eq_neg_of_add_eq_zero_left this) rr
    · rcases h1.lt_or_eq with h2 | h2
      · have h3 := bij.1 (a₁ := (⟨2, h2⟩, 0)) (a₂ := (⟨0, by omega⟩, w)) (Subtype.ext (by
          change (2 • r' : H).1 + (spot a' b' 0 : H).1 = (0 • r' : H).1 + (spot a' b' w : H).1
          rw [at', at', ← hw, zero_nsmul]
          change 2 • r + 0 = 0 + (r + r)
          rw [two_nsmul, add_zero, zero_add]))
        simp at h3
      · exact h2.symm
  rcases Nat.lt_or_ge H.index 3 with h3 | h3
  swap
  · exact isHamiltonDecomposableInto_of_small_layers ha hb six (Or.inl rfl) rfl
      (Or.inl (by rw [cH])) h3 gen
  -- one or two layers
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  obtain ⟨⟨j, v⟩, h2⟩ := bij.2 ⟨_, H.nsmul_index_mem s⟩
  have hs : H.index • s = j.val • r + spot a b v := by
    rw [← at']
    exact (congrArg Subtype.val h2).symm
  have card : Nat.card A = H.index * ((1 + 1) * 4) := by rw [← H.index_mul_card, cH]
  have key : SmallCase H.index w j v := by
    refine ⟨w0, ?_, fun h1 => ?_⟩
    · rintro ⟨j0, rfl⟩
      have h4 : H.index • s = 0 := by rw [hs, j0, zero_nsmul, zero_add]; rfl
      rcases (by omega : H.index = 1 ∨ H.index = 2) with h1 | h1 <;> rw [h1] at h4
      · exact six.zero 0 (by simpa using h4)
      · exact ss (eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact h4))
    · rw [h1, one_nsmul] at hs
      have j1 : j.val = 1 := by
        by_contra h4
        rw [show j.val = 0 by omega, zero_nsmul, zero_add] at hs
        exact ss (eq_neg_of_add_eq_zero_left (by rw [hs, ← spot_plus ha hb, plus_self]; rfl))
      rw [j1, one_nsmul] at hs
      refine ⟨j1, ?_, ?_⟩
      · rintro rfl
        exact sr (hs.trans (add_zero r))
      · rintro rfl
        refine sr' (eq_neg_of_add_eq_zero_left ?_)
        rw [hs, add_right_comm, hw, ← spot_plus ha hb, plus_self]
        rfl
  obtain ⟨T, -, -, two, one⟩ := smallTours_good ⟨H.index - 1, by omega⟩ w j v (by
    simpa only [show H.index - 1 + 1 = H.index by omega] using key)
  simp only [show H.index - 1 + 1 = H.index by omega] at two one
  have close : ∀ p, spotAt s r a b (k := 1) H.index p = spotAt s r a b 0 (closing 1 w j v p) :=
    fun p => by
      rw [spotAt_closing ha hb hx, ← hs]
      simp only [spotAt, zero_nsmul]
      abel
  obtain ⟨bij', P, hP, hG, inj⟩ := exists_layer_moves ha hb six (both := false) (by simp) hx
    (by omega) close card gen
  exact isHamiltonDecomposableInto_of_good (o := 0) ⟨two, fun c => one_of_trace (one c)⟩ (by omega)
    (spotAt s r a b) bij' close hP hG inj

/-! ### Every group -/

/-- **Six neighbours, two of them their own opposites**: three Hamilton cycles in every finite
commutative group. -/
theorem isHamiltonDecomposableInto_of_two_own_opposites [Finite A] {s r : A} (ha : a + a = 0)
    (hb : b + b = 0) (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have hK := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  by_cases h1 : (r : A ⧸ fibreGroup ha hb) + r = 0
  · exact isHamiltonDecomposableInto_of_eight ha hb six gen h1
  by_cases h2 : (s : A ⧸ fibreGroup ha hb) + s = 0
  · have e : ({s, r, a, b} : Set A) = {r, s, a, b} := Set.insert_comm _ _ _
    rw [e] at gen ⊢
    refine isHamiltonDecomposableInto_of_eight ha hb ⟨?_, ?_, ?_, ?_, six.a0, six.b0, six.ne⟩ gen h2
    · have turn : ∀ m : Fin 2 × Bool, (bif m.2 then ![r, s] m.1 else -![r, s] m.1) =
          bif m.2 then ![s, r] m.1.rev else -![s, r] m.1.rev := by
        rintro ⟨i, d⟩
        fin_cases i <;> cases d <;> rfl
      intro m m' h
      have h4 := six.steps (a₁ := (m.1.rev, m.2)) (a₂ := (m'.1.rev, m'.2))
        ((turn m).symm.trans (h.trans (turn m')))
      rw [Prod.mk.injEq, Fin.rev_inj] at h4
      exact Prod.ext h4.1 h4.2
    all_goals exact Fin.forall_fin_two.2 ⟨by first | exact six.zero 1 | exact six.left 1 |
      exact six.right 1, by first | exact six.zero 0 | exact six.left 0 | exact six.right 0⟩
  by_cases h3 : (s : A ⧸ fibreGroup ha hb) = r ∨ (s : A ⧸ fibreGroup ha hb) + r = 0
  · refine isHamiltonDecomposableInto_of_class ha hb six gen ?_ h3
    by_contra small
    have hc : Nat.card A = Nat.card (A ⧸ fibreGroup ha hb) * 4 := by
      rw [← card_fibreGroup hK]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
    have pos : 0 < Nat.card (A ⧸ fibreGroup ha hb) := Nat.card_pos
    have two : Nat.card (A ⧸ fibreGroup ha hb) ∣ 2 := by
      rcases (by omega : Nat.card (A ⧸ fibreGroup ha hb) = 1 ∨
        Nat.card (A ⧸ fibreGroup ha hb) = 2) with h | h <;> rw [h]
      exact one_dvd 2
    exact h1 (by
      rw [← two_nsmul]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_natCard _).trans two))
  · rw [not_or] at h3
    exact isHamiltonDecomposableInto_of_classes ha hb six gen ⟨h2, h1, h3.1, h3.2⟩

/-- The same, with the six neighbours as a list. -/
theorem isHamiltonDecomposableInto_of_nodup [Finite A] {s r : A} (ha : a + a = 0) (hb : b + b = 0)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (six : [s, -s, r, -r, a, b].Nodup)
    (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 :=
  isHamiltonDecomposableInto_of_two_own_opposites ha hb (.of_nodup a0 b0 six) gen

end FibreSwitches
