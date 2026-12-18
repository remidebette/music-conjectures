module

public import MusicConjectures.Chords.OrbitCoverLibrary
public import MusicConjectures.Harmony.ChordVocabulary

/-!
# Chord types

A **chord type** of `k` notes on `n` degrees is a chord up to translation, that is an orbit cover
(D. Flieder, *A theory of scales and orbit covers*, arXiv:2604.02373). This file defines them
(`chordTypes`) and shows that two chords have the same cover exactly when one is a translate of
the other (`orbitCover_eq_iff`).

Their number, for every `k`, is `mul_card_chordTypes` in `ChordTypeNecklace.lean`, through the
binary necklaces and the count of
`KnownResults/Combinatorics/Enumerative/ChordNecklaces.lean`
(`ChordNecklaces.mul_transpositionClassCount`). When `k` is coprime to `n` (a **primitive**
cover: Flieder, Definition 3.2, p. 9) every cover has `n` chords (`card_orbitCover_of_coprime`)
and the sum has one term: `n` times the number of types is `n.choose k`.
-/

@[expose] public section

namespace OrbitCover

open Finset

variable {n : ℕ} [NeZero n]

/-- The chord types of `k` notes on `n` degrees: the orbit covers of the chords of `k` notes. -/
def chordTypes (n k : ℕ) [NeZero n] : Finset (Finset (Finset (ZMod n))) :=
  ((univ : Finset (ZMod n)).powersetCard k).image orbitCover

omit [NeZero n] in
theorem card_translate (i : ZMod n) (A : Finset (ZMod n)) : (translate i A).card = A.card :=
  card_image_of_injective _ (add_left_injective i)

/-- The chords with the same cover as `A` are the chords of the cover of `A`. -/
theorem orbitCover_eq_iff {A B : Finset (ZMod n)} :
    orbitCover B = orbitCover A ↔ B ∈ orbitCover A := by
  constructor
  · intro h
    rw [← h, mem_orbitCover]
    exact ⟨0, translate_zero B⟩
  · intro h
    obtain ⟨i, rfl⟩ := mem_orbitCover.mp h
    exact orbitCover_translate i A

end OrbitCover
