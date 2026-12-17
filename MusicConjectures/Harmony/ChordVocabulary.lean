module

public import MusicConjectures.Chords.OrbitCover
public import MusicConjectures.Harmony.Pivots
public import MusicConjectures.Harmony.Modulation

/-!
# One vocabulary of chords for a key, on any note clock, and the modules it gathers

`OrbitCover.lean` lives on the scale degrees. Here the degrees are sent to notes: a scale of `d`
degrees on a note clock of `N` notes is a map `σ : ZMod d → ZMod N` (degree 0 the tonic of the
key on note 0), a chord type is a set of degrees `A`, and the **vocabulary** of the key on the
note `t` is the orbit cover of `A`, read as sets of notes and moved up by `t` (`keyChords`).
With `A` the tertian triad these are the seven triads of the key. This is the harmonic vocabulary
of D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975,
Definition 6.2 (p. 72), without altered degrees; the chords two keys share (`pivotChords`) are his
pivot chords (§5.3, pp. 50–54).

Several earlier modules compute special cases of this, each in its own way. They are kept, and
each is tied here to the one definition, so that a statement proved for `keyChords` can be read
back in any of them:

* `Modulation.lean` (`Progression.pivots`, triads as root and quality on 12 notes):
  `card_pivotChords_twelve_eq_pivots`.
* `Pivots.lean` (`Pivots.shared`, triads as shapes `{0,1,4}`, `{0,3,4}`, `{0,3,6}` on the chain of
  fifths): `card_pivotChords_twelve_eq_shared`, `card_pivotChords_nineteen_eq_shared`,
  `card_pivotChords_thirtyOne_eq_shared`. The two orders, by degree and by fifths, are related by
  `OrbitCover.tertian_eq_image_chain`.
* `Modes.lean` (the seven modes as rotations of one scale): a mode changes the tonic and not the
  set of chords, `orbitCover_translate` and `keyChords_relative`.
* `KnownResults/GroupTheory/SpecificGroups/ChordDuality.lean` (exactly one transposition between
  two chords of a kind): on the degrees this is `card_orbitCover_tertian`, the cover has as many
  chords as degrees, and `exists_unique_translate_tertian`.

The counts below are computed by `decide` on each note clock; the general statement on every
note clock is `Pivots.card_shared` on the chain.
-/

@[expose] public section

namespace OrbitCover

open Finset

variable {d N : ℕ} [NeZero d] [NeZero N]

/-- The chords of type `A` of the key on the note `t`, as sets of notes: the orbit cover of `A`
on the degrees, sent to notes by the scale `σ` and moved up by `t`. -/
def keyChords (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (t : ZMod N) :
    Finset (Finset (ZMod N)) :=
  (orbitCover A).image fun C => (C.image σ).image (· + t)

/-- The chords of type `A` that the keys on `t₁` and `t₂` share: the pivot chords. -/
def pivotChords (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (t₁ t₂ : ZMod N) :
    Finset (Finset (ZMod N)) :=
  keyChords σ A t₁ ∩ keyChords σ A t₂

/-- A translate of a chord has the same orbit cover: the cover does not depend on which degree is
called the tonic, so the modes of a scale share their chords. -/
theorem orbitCover_translate (i : ZMod d) (A : Finset (ZMod d)) :
    orbitCover (translate i A) = orbitCover A := by
  ext C
  simp only [mem_orbitCover]
  have h : ∀ j : ZMod d, translate j (translate i A) = translate (i + j) A := by
    intro j; ext x; simp only [mem_translate]; rw [sub_sub, add_comm j i]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨i + j, (h j).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j - i, by rw [h]; congr 1; ring⟩

/-! ### The major scale on 12, 19 and 31 notes -/

/-- The major scale on 12 notes: degrees to notes. -/
def major12 : ZMod 7 → ZMod 12 := ![0, 2, 4, 5, 7, 9, 11]

/-- The major scale on 19 notes (a fifth is 11 steps, a tone 3, a diatonic semitone 2). -/
def major19 : ZMod 7 → ZMod 19 := ![0, 3, 6, 8, 11, 14, 17]

/-- The major scale on 31 notes (a fifth is 18 steps, a tone 5, a diatonic semitone 3). -/
def major31 : ZMod 7 → ZMod 31 := ![0, 5, 10, 13, 18, 23, 28]

/-- The seven triads of C major on 12 notes, as sets of notes. -/
theorem keyChords_major12 :
    keyChords major12 tertian 0 =
      {{0, 4, 7}, {2, 5, 9}, {4, 7, 11}, {5, 9, 0}, {7, 11, 2}, {9, 0, 4}, {11, 2, 5}} := by
  decide +kernel

/-- A key and its relative minor (the key read from its sixth degree, note 9) have the same
triads: `ProgressionClock.formHolds` says the same with roots and qualities, on every note clock
whose generator goes round in at least 9 moves (`ProgressionClock.form_of_order`). -/
theorem keyChords_relative :
    keyChords (fun i => major12 (i + 5) - 9) tertian 9 = keyChords major12 tertian 0 := by
  decide +kernel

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

/-! ### One transposition between two chords of a kind -/

/-- The cover of the tertian triad has seven chords: one for each degree. -/
theorem card_orbitCover_tertian : (orbitCover tertian).card = 7 := by decide +kernel

/-- Between two diatonic triads there is exactly one transposition by degrees. -/
theorem exists_unique_translate_tertian :
    ∀ i j : ZMod 7, ∃ k : ZMod 7, translate k (translate i tertian) = translate j tertian ∧
      ∀ k' : ZMod 7, translate k' (translate i tertian) = translate j tertian → k' = k := by
  decide +kernel

end OrbitCover
