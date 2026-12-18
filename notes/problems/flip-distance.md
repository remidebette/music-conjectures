# Flip distance between triads is twice the note distance on the folded Tonnetz

| | |
|---|---|
| Kind | our statement (a search of the literature for it is still to do); not a Left to Solve problem |
| Lean | [`MusicConjectures/Chords/FlipDistance.lean`](../../MusicConjectures/Chords/FlipDistance.lean) |
| Computed | `scripts/flip_distance.py` |
| Anchors | [`../music-anchors/README.md`](../music-anchors/README.md), section "Flips and the folded Tonnetz" |

## The statement, in our words

On a note clock of `n` notes, take a three-note chord shape without mirror symmetry, its `n`
transpositions and its `n` mirror images (the 24 major and minor triads on 12 notes). A *flip*
keeps two notes of a chord and mirrors the third about them (P, L, R). Join two notes when they
differ by an interval of the shape (for the major triad on 12 notes: a minor third, a major
third, a fifth, either way): this is the Tonnetz folded onto the note clock. Then the fewest
flips between two chords of the same kind is twice the fewest steps between their roots on that
graph, and between two chords of opposite kinds one more than the least such distance from the
second chord's three flips.

Example on 12 notes: C major to E major is two flips (L then P, through E minor), and E is one
step (a major third) from C; C major to D major is four flips, and D is two steps from C (a
fifth up, a fifth up).

## Proved in Lean

Only `propext`, `Classical.choice`, `Quot.sound`.

- `FlipDistance.flipGraph K`, `noteGraph K` for any set `K` of Wechsel (any note clock; for a
  shape `{x, y, z}`, `K = {x + y, x + z, y + z}` are its contextual inversions,
  `ChordDuality.contextual`).
- `exists_noteWalk`, `exists_flipWalk`: walks of flips between chords of one kind and walks of
  notes, lengths in ratio two.
- `flipGraph_dist_false_false`: `dist (a, false) (b, false) = 2 · dist a b` (Mathlib's
  `SimpleGraph.dist`; both `0` when unreachable).
- `flipGraph_dist_true_true`: the same between two mirrors, `dist (c, true) (d, true) = 2 · dist c d`,
  through the symmetry `negSwap` (`(x, b) ↦ (-x, !b)`) of the flip graph and `noteNeg` of the note graph.
- The opposite kinds: `flipGraph_dist_false_true_le` (for each `k ∈ K`, at most
  `2 · dist a (c - k) + 1`) and `exists_flipGraph_dist_false_true` (when reachable, some `k ∈ K`
  reaches that bound: the distance is one more than twice the least note distance to a root
  `c - k`).
- On 12 notes: `major_flipDist_le_four` (every note is the sum of two intervals of the
  triad, `sum_of_two_intervals`, by `decide`), `mixed_flipDist_le_five`, and
  `flipDist_le_five`: every triad is at most five flips from every other (Hearsight's
  `every_triad_within_5`).

## Computed

`scripts/flip_distance.py`: the equality, with reachability, for every note clock from 5 to 39
and every shape without mirror symmetry (16,164 shapes, no failure). Counts of chords by flip
distance from the major triad on 0: on 12 notes 1, 3, 6, 8, 5, 1 (Hearsight's `Change.lean`); on
24 notes, shape `{0, 8, 14}` reaches only 24 chords (its intervals are all even), shape
`{0, 9, 14}` reaches all 48, the farthest 9 flips away.

## Lean reuse

Mathlib: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.dist`, `Reachable.exists_walk_length_eq_dist`,
`dist_le`. Ours, in `KnownResults`: `ChordDuality` (coordinates `ZMod n × Bool`, `wechsel`,
`contextual`). Rebuilt: nothing; the pairing of two flips into one note step is the proof.

## Sources

- A. S. Crans, T. M. Fiore, R. Satyendra, *Musical actions of dihedral groups*, Amer. Math.
  Monthly 116 (2009), arXiv:0711.1873: contextual inversions, equations (3)–(5) p. 10; the
  P, L, R group dihedral of order 24, Thm 5.1 p. 11.
- J. Hook, *Uniform triadic transformations*, J. Music Theory 46 (2002) 57–126: Wechsel, p. 64.
- E. Gollin, *Some aspects of three-dimensional Tonnetze*, J. Music Theory 42(2) (1998)
  195–205; D. Tymoczko, *The generalized Tonnetz*, J. Music Theory 56(1) (2012) 1–52: the
  Tonnetz of a shape, and the triangles of the Tonnetz as its chords.
- D. Tymoczko, *A Geometry of Music* (2011), p. 412: flips against half steps between triads,
  as Hearsight's `Change.lean` draws them.

## For Hearsight

`MusicSpec/Change.lean` (`flipSteps`, about 2 minutes of `decide`) and the "within 5" of
`Triads.lean` are the case `n = 12` of this equality plus the 12-note note distances (at most
2). A hand port into core Lean could prove `flipSteps` from a note distance on `Fin 12`, which
`Torus.lean` already has the coordinates for.
