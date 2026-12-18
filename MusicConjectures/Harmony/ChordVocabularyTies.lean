module

public import MusicConjectures.Harmony.ChordVocabulary

/-!
# Cross-check: the pivot chords of `ChordVocabulary` against `Modulation` and `Pivots`

A cross-check, off the default build (`lake build CrossChecks`): the number of triads C major
shares with the major key on each note, computed by `pivotChords` (`ChordVocabulary.lean`; D.
Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §5.3,
pp. 50–54), is the one `Progression.pivots` (`Modulation.lean`) computes with roots and
qualities on 12 notes, and the one `Pivots.shared` computes on the chain of fifths on 12, 19 and
31 notes. The general count on every note clock is `Pivots.card_shared`.

Ours (no source): the statements and the checks.
-/

@[expose] public section

namespace OrbitCover

/-- The number of triads C major shares with the major key on each note of the 12-note clock. -/
theorem card_pivotChords_twelve :
    (List.range 12).map (fun t => (pivotChords major12 tertian 0 (t : ZMod 12)).card) =
      [7, 0, 2, 0, 0, 4, 0, 4, 0, 0, 2, 0] := by
  decide +kernel

/-- The same count as `Progression.pivots` of `Modulation.lean`. -/
theorem card_pivotChords_twelve_eq_pivots :
    (List.range 12).map (fun t => (pivotChords major12 tertian 0 (t : ZMod 12)).card) =
      (List.range 12).map
        (fun t => (Progression.pivots ⟨0, .major⟩ ⟨(t : ZMod 12), .major⟩).length) := by
  rw [card_pivotChords_twelve, Progression.sharedTriads_major]

/-- Keys counted by fifths (7 steps): the same count as `Pivots.shared` on the chain of fifths. -/
theorem card_pivotChords_twelve_eq_shared :
    (List.range 12).map (fun t => (pivotChords major12 tertian 0 ((t : ZMod 12) * 7)).card) =
      (List.range 12).map (Pivots.shared 12 7 Pivots.triads) := by
  rw [Pivots.shared_twelve]; decide +kernel

/-- On 19 notes, keys counted by fifths (11 steps). -/
theorem card_pivotChords_nineteen_eq_shared :
    (List.range 19).map (fun t => (pivotChords major19 tertian 0 ((t : ZMod 19) * 11)).card) =
      (List.range 19).map (Pivots.shared 19 7 Pivots.triads) := by
  rw [Pivots.shared_nineteen]; decide +kernel

/-- On 31 notes, keys counted by fifths (18 steps). -/
theorem card_pivotChords_thirtyOne_eq_shared :
    (List.range 31).map (fun t => (pivotChords major31 tertian 0 ((t : ZMod 31) * 18)).card) =
      (List.range 31).map (Pivots.shared 31 7 Pivots.triads) := by
  rw [Pivots.shared_thirtyOne]; decide +kernel

end OrbitCover
