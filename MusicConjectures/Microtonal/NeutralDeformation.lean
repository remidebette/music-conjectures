module

public import MusicConjectures.Harmony.CadentialSets

/-!
# From major to minor through the neutral scale, on 24 notes

A **flat deformation** of a scale lowers some of its degrees, each by less than the step that
separates it from the degree below (D. Flieder, *Mathematical principles of a generalized tonal
practice*, arXiv:2609.22975, Definition 3.1, p. 15). On 12 notes the major scale and its parallel
minor are one flat deformation apart: the third, sixth and seventh degrees go down a semitone. On
24 notes (quarter tones) the same three degrees can go down a quarter tone first.

* `neutral_halfway`, `isFlatDeformation_major_neutral`, `isFlatDeformation_neutral_minor` : the
  **heptatonic neutral scale** (I. Wyschnegradsky, *Manual of Quarter-Tone Harmony*, trans.
  R. Kaplan, Underwolf 2017, §52, p. 22) lies halfway between the major scale and its parallel
  minor, degree by degree, and each half is a flat deformation.
* `isFlatDeformation_major_fundamental` : lowering only the third and the seventh gives the
  **fundamental scale of Arab theory**, steps 4 3 3 4 4 3 3 (S. L. Marcus, *Arab Music Theory in
  the Modern Period*, PhD diss., UCLA, 1989, p. 164).
* `neutral_triads` : in the neutral scale, the triads on five degrees are neutral triads
  `{x, x + 7, x + 14}` and the two others, on the second and seventh degrees, have a fifth one
  quarter tone short.
* `minimalCadential_neutral` : the neutral key has three minimal cadential sets of triads
  (`CadentialSets.lean`): each of the two triads with the short fifth alone, and the neutral triads
  on the fourth and fifth degrees together, as the subdominant and dominant do in a major key.
* `card_minimalCadential_minor`, `card_minimalCadential_fundamental` : the natural minor key has 5,
  as the major key; the fundamental scale has 5.

The deformations and the counts are computed here.
-/

@[expose] public section

namespace OrbitCover

open Finset

/-- The heptatonic neutral scale on 24 notes. -/
def neutral24 : ZMod 7 → ZMod 24 := ![0, 4, 7, 10, 14, 17, 21]

/-- The natural minor scale on 24 notes. -/
def minor24 : ZMod 7 → ZMod 24 := ![0, 4, 6, 10, 14, 16, 20]

/-- The fundamental scale of Arab theory on 24 notes. -/
def fundamental24 : ZMod 7 → ZMod 24 := ![0, 4, 7, 10, 14, 18, 21]

/-- `τ` is a flat deformation of `σ`: every degree is lowered by fewer steps than separate it from
the degree below. -/
def IsFlatDeformation {N : ℕ} (σ τ : ZMod 7 → ZMod N) : Prop :=
  ∀ i : ZMod 7, ∃ k : ℕ, k < (σ i - σ (i - 1)).val ∧ τ i = σ i - k

instance {N : ℕ} [NeZero N] (σ τ : ZMod 7 → ZMod N) : Decidable (IsFlatDeformation σ τ) := by
  unfold IsFlatDeformation
  exact Fintype.decidableForallFintype (p := fun i =>
    ∃ k : ℕ, k < (σ i - σ (i - 1)).val ∧ τ i = σ i - k)

theorem isFlatDeformation_major_neutral : IsFlatDeformation major24 neutral24 := by
  decide +kernel

theorem isFlatDeformation_neutral_minor : IsFlatDeformation neutral24 minor24 := by
  decide +kernel

theorem isFlatDeformation_major_minor : IsFlatDeformation major24 minor24 := by
  decide +kernel

theorem isFlatDeformation_major_fundamental : IsFlatDeformation major24 fundamental24 := by
  decide +kernel

/-- Degree by degree, the neutral scale is halfway between major and minor. -/
theorem neutral_halfway : ∀ i : ZMod 7, 2 * neutral24 i = major24 i + minor24 i := by
  decide +kernel

/-- The triads of the neutral scale: neutral triads on the first, third, fourth, fifth and sixth
degrees; on the second, a minor third under a fifth of 13 steps; on the seventh, a neutral third
under a fifth of 13 steps. -/
theorem neutral_triads :
    (∀ i ∈ ({0, 2, 3, 4, 5} : Finset (ZMod 7)), chordOn neutral24 tertian i =
        {neutral24 i, neutral24 i + 7, neutral24 i + 14}) ∧
      chordOn neutral24 tertian 1 = {neutral24 1, neutral24 1 + 6, neutral24 1 + 13} ∧
      chordOn neutral24 tertian 6 = {neutral24 6, neutral24 6 + 7, neutral24 6 + 13} := by
  decide +kernel

/-- The minimal cadential sets of the neutral key, by the degrees of the roots. -/
theorem minimalCadential_neutral :
    minimalCadential neutral24 tertian = {{1}, {6}, {3, 4}} := by
  rw [minimalCadential_eq]; decide +kernel

theorem card_minimalCadential_minor : (minimalCadential minor24 tertian).card = 5 := by
  rw [minimalCadential_eq]; decide +kernel

theorem card_minimalCadential_fundamental :
    (minimalCadential fundamental24 tertian).card = 5 := by
  rw [minimalCadential_eq]; decide +kernel

end OrbitCover
