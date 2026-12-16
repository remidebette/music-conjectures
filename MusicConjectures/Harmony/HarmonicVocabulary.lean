module

public import MusicConjectures.Chords.CoverCategory
public import MusicConjectures.Harmony.AlteredChords
public import MusicConjectures.Harmony.AlteredScales
public import MusicConjectures.Harmony.ChordVocabulary

/-!
# Scales, modes, chords, altered notes and harmonic functions in one category

The stack of D. Flieder, *Mathematical principles of a generalized tonal practice*,
arXiv:2609.22975, §5 (pp. 33–69, Figure 10, p. 37), with the repairs of `AlteredScales.lean` and
`AlteredChords.lean`: `HarmonicVocabulary d N`, for scales of `d` degrees on `N` notes. From the
bottom: the scale types, with the alterations that keep the degrees; the keys and modes of each; the
chord type, a set of degrees; the alterations allowed; the functions of the chords and of the
altered chords.

* `degreeFunctor` : the source carries the functions along a bijection between the chords of two
  covers (formula 25, p. 64). On 7 degrees the chord of all the degrees breaks it, since its cover
  has one chord only (`card_orbitCover_full_seven`). Naming a chord by its degree gives a bijection
  for every chord type, and for the others it is the one of the source
  (`Chord.Hom.translate_injective_seven`).
* `chordNotes` : the notes of the chord on a degree of a mode. `chordNotes_vadd` follows it through
  a change of key and of degree, and `image_chordNotes` ties it to the vocabulary `keyChords`.
* `secondary_dominant` : his Example 5.4 (p. 56): in C major with F raised, the chord on the second
  degree is D major, a chord of G major that C major does not have.
-/

@[expose] public section

open Finset CategoryTheory

namespace OrbitCover

/-- On 7 degrees, the triad lies in the chord of all 7 notes, whose cover has one chord only: the
seven triads all go to it. -/
theorem card_orbitCover_full_seven :
    ({0, 2, 4} : Finset (ZMod 7)) ⊆ univ ∧ (orbitCover ({0, 2, 4} : Finset (ZMod 7))).card = 7 ∧
      (orbitCover (univ : Finset (ZMod 7))).card = 1 := by decide

/-- **Repaired: on 7 degrees, every morphism into a chord that has fewer than 7 notes sends
different chords of the cover to different chords.** -/
theorem Chord.Hom.translate_injective_seven {A B : Chord 7} (f : A ⟶ B) (h₀ : A.notes.Nonempty)
    (hB : B.notes ≠ univ) {m m' : ZMod 7}
    (h : translate ((f.u : ZMod 7) * m) B.notes = translate ((f.u : ZMod 7) * m') B.notes) :
    translate m A.notes = translate m' A.notes := by
  have pos : 0 < B.notes.card := card_pos.mpr ((h₀.image _).mono f.sub)
  have lt : B.notes.card < 7 := by
    have := (card_lt_iff_ne_univ B.notes).mpr hB
    simpa using this
  refine Chord.Hom.translate_injective f ?_ h
  generalize B.notes.card = c at pos lt
  interval_cases c <;> decide

/-- The chords of a cover named by their degree: a morphism `x ↦ u x + b` takes the chord on the
degree `m` to the chord on the degree `u m`. -/
def degreeFunctor (n : ℕ) : Chord n ⥤ Core Type where
  obj _ := ⟨ZMod n⟩
  map f := ⟨Equiv.toIso (Units.mulLeft f.u)⟩
  map_id A := by apply Core.hom_ext; ext x; exact one_mul x
  map_comp f g := by apply Core.hom_ext; ext x; exact mul_assoc _ _ _

end OrbitCover

namespace AlteredScales

open OrbitCover OrbitTypes AlteredChords

variable {d N : ℕ}

/-- The changes of key and of degree. -/
abbrev Change (d N : ℕ) := Multiplicative (ZMod N × ZMod d)

/-- The modes with a chord type. -/
abbrev ModeWithChord (d N : ℕ) := Pointed (Change d N) (Mode d N) × Chord d

/-- The scale type of a mode with a chord type. -/
def scaleType (d N : ℕ) : ModeWithChord d N ⥤ OrbitType (Change d N) (Mode d N) :=
  CategoryTheory.Prod.fst _ _ ⋙ Grothendieck.forget _

/-- The chords of a mode with a chord type, one on each degree. -/
def chordLayer (d N : ℕ) : ModeWithChord d N ⥤ Core Type :=
  CategoryTheory.Prod.snd _ _ ⋙ degreeFunctor d

/-- **The whole stack**: a mode, a chord type, a family of alterations, and the functions of the
chords and of the altered chords. -/
abbrev HarmonicVocabulary (d N : ℕ) := Vocabulary (p := scaleType d N) (chordLayer d N)

/-- The notes of the chord of type `A` on the degree `m` of the mode `σ`. -/
def chordNotes (σ : Mode d N) (A : Finset (ZMod d)) (m : ZMod d) : Finset (ZMod N) :=
  (translate m A).image σ

/-- The chord on the degree `m` after a change of key by `p` and of degree by `q` is the chord on
the degree `m + q` moved up by `p`. -/
theorem chordNotes_vadd (p : ZMod N) (q : ZMod d) (σ : Mode d N) (A : Finset (ZMod d))
    (m : ZMod d) :
    chordNotes ((p, q) +ᵥ σ) A m = (chordNotes σ A (m + q)).image (· + p) := by
  change (A.image (· + m)).image (fun i => σ (i + q) + p) =
    ((A.image (· + (m + q))).image (fun i => σ i)).image (· + p)
  rw [image_image, image_image, image_image]
  refine image_congr fun x _ => ?_
  change σ (x + m + q) + p = σ (x + (m + q)) + p
  rw [add_assoc]

/-- The chords on all the degrees are the vocabulary of the key, `keyChords`. -/
theorem image_chordNotes [NeZero d] [NeZero N] (σ : Mode d N) (A : Finset (ZMod d)) :
    univ.image (chordNotes σ A) = keyChords σ A 0 := by
  ext x
  simp only [chordNotes, keyChords, mem_image, mem_univ, true_and, mem_orbitCover, add_zero,
    image_id', exists_exists_eq_and]

/-- F raised to F sharp in C major. -/
def raiseFourth : ZMod 7 → ZMod 12 := ![0, 0, 0, 1, 0, 0, 0]

/-- In C major the triad on the second degree is D minor; with F raised it is D major, a triad of G
major and not of C major. -/
theorem secondary_dominant :
    chordNotes cMajor tertian 1 = {2, 5, 9} ∧
      chordNotes (alter cMajor raiseFourth) tertian 1 = {2, 6, 9} ∧
      ({2, 6, 9} : Finset (ZMod 12)) ∈ keyChords major12 tertian 7 ∧
      ({2, 6, 9} : Finset (ZMod 12)) ∉ keyChords major12 tertian 0 := by
  decide +kernel

end AlteredScales
