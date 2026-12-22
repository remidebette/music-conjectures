module

public import KnownResults.Probability.HiddenMarkovModel.Symmetry
public import KnownResults.Probability.HiddenMarkovModel.Posterior
public import MusicConjectures.Harmony.ProgressionClock

/-!
# Key finding commutes with transposition

Key finding with a hidden Markov model: the hidden state at each chord is a key, one of the 24
major and minor keys of the note clock of 12 notes (a tonic and whether the key is minor,
`MajorMinorKey`), and the observation is the chord heard (`ProgressionClock.Chord 12`). The model
gives the probability of each key at each chord given the whole song (the smoothing probabilities
of `KnownResults/Probability/HiddenMarkovModel/Backward.lean`, which are the posterior by
`.../Posterior.lean`), and the most probable sequences of keys (`.../Viterbi.lean`).

Suppose the model treats all keys alike up to transposition (`IsTranspositionInvariant`): moving
every key and every chord by the same number of half steps keeps the initial probabilities, the
probabilities of changing key, and the probabilities of each chord in each key. Then:

* `smoothing_transpose`: in the transposed song, the probability of the transposed key at each
  chord is the probability of the key in the original song;
* `mostProbablePaths_transpose`: the most probable key sequences of the transposed song are
  exactly the transposed most probable key sequences of the original song. When several key
  sequences tie, a single one chosen among them (the Viterbi path) need not be transposed along:
  the statement is about the set.

So the analysis of a transposed song is the transposed analysis. The condition on the initial
law says that it gives the same probability to the 12 major keys, and the same to the 12 minor
keys (for instance the uniform law on the 24 keys); a model that favours C major at the start does
not commute with transposition.

Both are the instance of `TauCeti.HMM.IsSymmetry` (`KnownResults`, `Symmetry.lean`) for the
transpositions; nothing else musical is used.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace KeyFinding

/-- The 24 major and minor keys: a tonic on the note clock of 12 notes, and whether the key is
minor. -/
abbrev MajorMinorKey := ZMod 12 × Bool

/-- Transposition of the keys by `i` half steps. -/
def transposeKey (i : ZMod 12) : MajorMinorKey ≃ MajorMinorKey :=
  Equiv.prodCongr (Equiv.addRight i) (Equiv.refl Bool)

@[simp]
theorem transposeKey_apply (i : ZMod 12) (k : MajorMinorKey) :
    transposeKey i k = (k.1 + i, k.2) :=
  rfl

/-- The chords heard: every set of chords is an event. -/
instance : MeasurableSpace (ProgressionClock.Chord 12) := ⊤

/-- A key-finding model treats all keys alike up to transposition: moving keys and chords by the
same number of half steps keeps its initial law, its key changes and its chord probabilities. -/
def IsTranspositionInvariant (M : HMM MajorMinorKey (ProgressionClock.Chord 12)) : Prop :=
  ∀ i, M.IsSymmetry (transposeKey i) (ProgressionClock.Chord.transpose i)

variable {M : HMM MajorMinorKey (ProgressionClock.Chord 12)}

/-- In the transposed song, the transposed key has, at each chord, the probability that the key
has in the original song. -/
theorem smoothing_transpose (hM : IsTranspositionInvariant M) (y : ℕ → ProgressionClock.Chord 12)
    (i : ZMod 12) (n t : ℕ) (k : MajorMinorKey) :
    M.smoothing (fun u ↦ (y u).transpose i) n t (transposeKey i k) = M.smoothing y n t k :=
  (hM i).smoothing_symm y n t k

/-- The most probable key sequences of the transposed song are the transposed most probable key
sequences of the original song. -/
theorem mostProbablePaths_transpose (hM : IsTranspositionInvariant M)
    (y : ℕ → ProgressionClock.Chord 12) (i : ZMod 12) (n : ℕ) :
    {x | M.IsMostProbablePath (fun u ↦ (y u).transpose i) n x} =
      (fun x j ↦ transposeKey i (x j)) '' {x | M.IsMostProbablePath y n x} := by
  ext x
  constructor
  · intro hx
    refine ⟨fun j ↦ (transposeKey i).symm (x j), ?_, by simp⟩
    rw [Set.mem_ofPred_eq, ← (hM i).isMostProbablePath_symm]
    simpa using hx
  · rintro ⟨x', hx', rfl⟩
    exact ((hM i).isMostProbablePath_symm y n x').2 hx'

end KeyFinding
