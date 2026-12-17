module

public import MusicConjectures.Harmony.ChordVocabulary

/-!
# Cadential sets: the chords that settle the key

A set of chords of a key is **cadential** when no other key of the same kind holds all of them:
hearing them settles the key. It is **minimal** when no chord can be left out. On 12 notes the
dominant and the subdominant triad together are cadential for a major key, and so is the
diminished triad alone.

The notion, for the triads of a major key on 12 notes, is from G. Mazzola, *The Topos of Music*,
Birkhäuser, 2002 (doi:10.1007/978-3-0348-8141-8), and is stated for the orbit cover of any chord
type by D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975,
Definition 5.3 (p. 51). Here it is stated for the vocabulary `OrbitCover.keyChords` of
`ChordVocabulary.lean`.

* `IsCadential.shift` : a cadential set moved to another key is cadential there (Flieder,
  Proposition 5.4, p. 52).
* `card_minimalCadential_tertian_twelve`, `card_minimalCadential_quartal_twelve` : a major key on
  12 notes has 5 minimal cadential sets of triads in thirds and 3 of chords in fourths (the two
  covers of Flieder's Example 5.3, pp. 52–53; the counts are computed here).
* `minimalCadential_tertian_twelve` : the five sets, in C major: the diminished triad alone, and
  one of F major or D minor with one of G major or E minor (given by the degrees of their roots).
* The same counts on 19, 24 and 31 notes (`…_nineteen`, `…_twentyFour`, `…_thirtyOne`): they do
  not depend on the note clock among these. `CadentialFifths.lean` proves it for every tuning, with
  the reason.
-/

@[expose] public section

namespace OrbitCover

open Finset

variable {d N : ℕ} [NeZero d] [NeZero N]

/-- A chord moved up by `p` notes. -/
def shiftChord (p : ZMod N) (C : Finset (ZMod N)) : Finset (ZMod N) := C.image (· + p)

omit [NeZero N] in
theorem shiftChord_injective (p : ZMod N) : Function.Injective (shiftChord p) :=
  Finset.image_injective (add_left_injective p)

omit [NeZero N] in
theorem keyChords_add (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (t p : ZMod N) :
    keyChords σ A (t + p) = (keyChords σ A t).image (shiftChord p) := by
  unfold keyChords shiftChord
  rw [image_image]
  refine image_congr fun C _ => ?_
  simp only [Function.comp_apply, image_image]
  refine image_congr fun x _ => ?_
  simp only [Function.comp_apply]; ring

/-- `G` is cadential for the key on `t`: its chords are chords of the key, and every key that
holds them all has the same chords as the key on `t`. -/
def IsCadential (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (t : ZMod N)
    (G : Finset (Finset (ZMod N))) : Prop :=
  G ⊆ keyChords σ A t ∧ ∀ s : ZMod N, G ⊆ keyChords σ A s → keyChords σ A s = keyChords σ A t

instance (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (t : ZMod N)
    (G : Finset (Finset (ZMod N))) : Decidable (IsCadential σ A t G) := by
  unfold IsCadential; infer_instance

omit [NeZero N] in
/-- A cadential set moved to another key is cadential for that key. -/
theorem IsCadential.shift {σ : ZMod d → ZMod N} {A : Finset (ZMod d)} {t : ZMod N}
    {G : Finset (Finset (ZMod N))} (h : IsCadential σ A t G) (p : ZMod N) :
    IsCadential σ A (t + p) (G.image (shiftChord p)) := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [keyChords_add]; exact image_subset_image h.1
  · have hs' : s = (s - p) + p := by ring
    rw [hs', keyChords_add] at hs
    have hG : G ⊆ keyChords σ A (s - p) := fun C hC => by
      obtain ⟨C', hC', hCC'⟩ := mem_image.mp (hs (mem_image_of_mem _ hC))
      rwa [← shiftChord_injective p hCC']
    rw [hs', keyChords_add, keyChords_add, h.2 _ hG]

/-- The chord of the key on 0 built on the degree `i`. -/
def chordOn (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (i : ZMod d) : Finset (ZMod N) :=
  (translate i A).image σ

/-- The same notion read on the degrees: every key that holds the chords on the degrees of `S`
holds every chord of the key on 0. -/
def CadentialDegrees (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (S : Finset (ZMod d)) : Prop :=
  ∀ s : ZMod N, (∀ i ∈ S, ∃ j, chordOn σ A i = shiftChord s (chordOn σ A j)) →
    ∀ i, ∃ j, chordOn σ A i = shiftChord s (chordOn σ A j)

instance (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (S : Finset (ZMod d)) :
    Decidable (CadentialDegrees σ A S) := by
  unfold CadentialDegrees; infer_instance

omit [NeZero N] in
theorem mem_keyChords {σ : ZMod d → ZMod N} {A : Finset (ZMod d)} {s : ZMod N}
    {C : Finset (ZMod N)} : C ∈ keyChords σ A s ↔ ∃ j, C = shiftChord s (chordOn σ A j) := by
  simp only [keyChords, orbitCover, mem_image, mem_univ, true_and, exists_exists_eq_and,
    shiftChord, chordOn]
  exact exists_congr fun j => eq_comm

omit [NeZero N] in
theorem keyChords_zero_eq_image (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) :
    keyChords σ A 0 = univ.image (chordOn σ A) := by
  ext C
  rw [mem_keyChords]
  simp [shiftChord]
  exact exists_congr fun j => eq_comm

omit [NeZero N] in
/-- The two readings agree. -/
theorem isCadential_image_iff (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (S : Finset (ZMod d)) :
    IsCadential σ A 0 (S.image (chordOn σ A)) ↔ CadentialDegrees σ A S := by
  have hsub : ∀ (T : Finset (ZMod d)) (s : ZMod N), T.image (chordOn σ A) ⊆ keyChords σ A s ↔
      ∀ i ∈ T, ∃ j, chordOn σ A i = shiftChord s (chordOn σ A j) := by
    intro T s
    simp only [image_subset_iff, mem_keyChords]
  have hcard : ∀ s : ZMod N, (keyChords σ A s).card = (keyChords σ A 0).card := by
    intro s
    have := keyChords_add σ A 0 s
    rw [zero_add] at this
    rw [this, card_image_of_injective _ (shiftChord_injective s)]
  have heq : ∀ s : ZMod N, keyChords σ A s = keyChords σ A 0 ↔
      ∀ i, ∃ j, chordOn σ A i = shiftChord s (chordOn σ A j) := by
    intro s
    constructor
    · intro h i
      have := (hsub univ s).mp (by rw [← keyChords_zero_eq_image, h]) i (mem_univ i)
      exact this
    · intro h
      refine (eq_of_subset_of_card_le ?_ (hcard s).le).symm
      rw [keyChords_zero_eq_image]
      exact (hsub univ s).mpr fun i _ => h i
  unfold IsCadential CadentialDegrees
  constructor
  · rintro ⟨_, h⟩ s hs
    exact (heq s).mp (h s ((hsub S s).mpr hs))
  · intro h
    refine ⟨?_, fun s hs => (heq s).mpr (h s ((hsub S s).mp hs))⟩
    rw [keyChords_zero_eq_image]
    exact image_subset_image (subset_univ S)

/-- The sets of degrees whose chords form a minimal cadential set of the key on 0: cadential, and
no degree can be left out. (A set that holds a cadential set is cadential, so no smaller set of
these chords is cadential.) -/
def minimalCadential (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) : Finset (Finset (ZMod d)) :=
  (univ : Finset (ZMod d)).powerset.filter fun S =>
    IsCadential σ A 0 (S.image (chordOn σ A)) ∧
      ∀ i ∈ S, ¬ IsCadential σ A 0 ((S.erase i).image (chordOn σ A))

theorem minimalCadential_eq (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) :
    minimalCadential σ A = (univ : Finset (ZMod d)).powerset.filter fun S =>
      CadentialDegrees σ A S ∧ ∀ i ∈ S, ¬ CadentialDegrees σ A (S.erase i) := by
  unfold minimalCadential
  refine filter_congr fun S _ => ?_
  simp only [isCadential_image_iff]

/-- The chord of three notes a fourth apart in the scale: degrees 0, 3, 6. -/
def quartal : Finset (ZMod 7) := {0, 3, 6}

/-- The major scale on 24 notes: the 12-note one, every step doubled. -/
def major24 : ZMod 7 → ZMod 24 := ![0, 4, 8, 10, 14, 18, 22]

theorem card_minimalCadential_tertian_twelve : (minimalCadential major12 tertian).card = 5 := by
  rw [minimalCadential_eq]; decide +kernel

theorem card_minimalCadential_quartal_twelve : (minimalCadential major12 quartal).card = 3 := by
  rw [minimalCadential_eq]; decide +kernel

/-- In C major, by the degrees of the roots (0 is C): the triad on the seventh degree alone, and
one of the triads on the fourth and second degrees with one of those on the fifth and third. -/
theorem minimalCadential_tertian_twelve :
    minimalCadential major12 tertian = {{6}, {3, 4}, {3, 2}, {1, 4}, {1, 2}} := by
  rw [minimalCadential_eq]; decide +kernel

/-! ### The same counts on 19, 24 and 31 notes -/

theorem card_minimalCadential_nineteen :
    (minimalCadential major19 tertian).card = 5 ∧ (minimalCadential major19 quartal).card = 3 := by
  rw [minimalCadential_eq, minimalCadential_eq]; decide +kernel

theorem card_minimalCadential_twentyFour :
    (minimalCadential major24 tertian).card = 5 ∧ (minimalCadential major24 quartal).card = 3 := by
  rw [minimalCadential_eq, minimalCadential_eq]; decide +kernel

theorem card_minimalCadential_thirtyOne :
    (minimalCadential major31 tertian).card = 5 ∧ (minimalCadential major31 quartal).card = 3 := by
  rw [minimalCadential_eq, minimalCadential_eq]; decide +kernel

end OrbitCover
