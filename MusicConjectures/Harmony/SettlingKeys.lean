module

public import MusicConjectures.Harmony.CadentialSets

/-!
# Chords that settle a key, among major and harmonic minor keys together

`CadentialSets.lean` asks which chords settle a key among the keys of the same kind (G. Mazzola,
*The Topos of Music*, Birkhäuser, 2002, doi:10.1007/978-3-0348-8141-8; D. Flieder, *Mathematical
principles of a generalized tonal practice*, arXiv:2609.22975, Definition 5.3, p. 51). Here the keys
may be of several kinds, each with its list of chords (`Settles`). The counts and the lists below
are computed here, on 12 notes, with the 12 major keys and the 12 harmonic minor keys.

* `shared_major_minor` : of the triads of A harmonic minor, C major lacks those on the third, fifth
  and seventh degrees: C augmented, E major and G sharp diminished. Each of them alone tells A minor
  from C major.
* `settles_minor_triads`, `settles_major_triads` : the triads that settle a harmonic minor key, and
  a major key, among the 24. The diminished triad no longer settles a major key alone, because the
  harmonic minor key on the same tonic has it too.
* `settles_major_only_sevenths` : among the major keys, the seventh chord on the fifth degree
  settles the key alone, and so does the one on the seventh degree.
* `settles_major_sevenths`, `settles_minor_sevenths` : the same question among the 24 keys. The
  seventh chord on the fifth degree needs a second chord, since the major and the harmonic minor key
  on one tonic share it.
* `not_settles_of_subset` : a key whose chords are all chords of another key is never settled. So if
  the minor key is given the chords of the natural minor scale as well, no set of chords settles the
  relative major.
* `settles_one_outside` : the triads of a major key that every other major key lacks at least two
  of: they settle the key even if one more chord, borrowed from anywhere, is heard. At least three
  are needed.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {κ : Type*} {N : ℕ}

/-- `G` settles the key `k` among the keys `κ`: its chords are chords of `k` and of no other key. -/
def Settles (chords : κ → Finset (Finset (ZMod N))) (k : κ) (G : Finset (Finset (ZMod N))) : Prop :=
  G ⊆ chords k ∧ ∀ k', G ⊆ chords k' → k' = k

/-- **A key whose chords are all chords of another key is never settled.** -/
theorem not_settles_of_subset {chords : κ → Finset (Finset (ZMod N))} {k k' : κ} (hk : k' ≠ k)
    (h : chords k ⊆ chords k') (G : Finset (Finset (ZMod N))) : ¬ Settles chords k G :=
  fun hG => hk (hG.2 k' (hG.1.trans h))

/-- The harmonic minor scale on 12 notes, from its tonic. -/
def harmonicMinor12 : ZMod 7 → ZMod 12 := ![0, 2, 3, 5, 7, 8, 11]

/-- The scale of a kind of key: major, or harmonic minor when `b` is true. -/
def scaleOf (b : Bool) : ZMod 7 → ZMod 12 := bif b then harmonicMinor12 else major12

/-- The chords of type `A` of the 24 keys: `(false, t)` is the major key on `t`, and `(true, t)` the
harmonic minor key on `t`. -/
def chords24 (A : Finset (ZMod 7)) (k : Bool × ZMod 12) : Finset (Finset (ZMod 12)) :=
  keyChords (scaleOf k.1) A k.2

/-- The seventh chord: degrees 0, 2, 4, 6. -/
def seventh : Finset (ZMod 7) := {0, 2, 4, 6}

/-- The degrees of the key of kind `b` on 0 whose chord is also a chord of the key `k`. -/
def shared (A : Finset (ZMod 7)) (b : Bool) (k : Bool × ZMod 12) : Finset (ZMod 7) :=
  univ.filter fun i => chordOn (scaleOf b) A i ∈ chords24 A k

theorem image_subset_iff_shared (A S : Finset (ZMod 7)) (b : Bool) (k : Bool × ZMod 12) :
    S.image (chordOn (scaleOf b) A) ⊆ chords24 A k ↔ S ⊆ shared A b k := by
  simp [shared, subset_iff]

/-- Settling, read on the degrees. -/
theorem settles_iff_shared (A S : Finset (ZMod 7)) (b : Bool) :
    Settles (chords24 A) (b, 0)
        (S.image (chordOn (scaleOf b) A)) ↔
      ∀ k, S ⊆ shared A b k → k = (b, 0) := by
  simp only [Settles, image_subset_iff_shared]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← image_subset_iff_shared, chords24, keyChords_zero_eq_image]
  exact image_subset_image (subset_univ S)

/-- The triads of A harmonic minor (tonic on 0) that C major (on 3) has: the first, second, fourth
and sixth degrees. -/
theorem shared_major_minor : shared tertian true (false, 3) = {0, 1, 3, 5} := by decide +kernel

/-- The degrees that each of the 24 keys shares with the key on 0, for the triads. -/
def sharedTriads (b : Bool) (k : Bool × ZMod 12) : Finset (ZMod 7) :=
  bif b then
    (bif k.1 then (
        ![{0, 1, 2, 3, 4, 5, 6}, {5}, ∅, {1}, {2}, {3}, ∅, {0}, {2}, {6}, ∅, {4}] :
        ZMod 12 → Finset (ZMod 7)) k.2
    else (
        ![{4, 6}, {3, 5}, {4}, {0, 1, 3, 5}, ∅, ∅, ∅, {4}, {0, 3, 5}, ∅, {0}, ∅] :
        ZMod 12 → Finset (ZMod 7)) k.2)
  else
    (bif k.1 then (
        ![{4, 6}, ∅, {1}, ∅, {0, 2, 5}, {0}, ∅, ∅, ∅, {1, 3, 5, 6}, {3}, {2, 4}] :
        ZMod 12 → Finset (ZMod 7)) k.2
    else (
        ![{0, 1, 2, 3, 4, 5, 6}, ∅, {2, 4}, ∅, ∅, {0, 1, 3, 5}, ∅, {0, 2, 4, 5}, ∅, ∅, {1, 3}, ∅] :
        ZMod 12 → Finset (ZMod 7)) k.2)

theorem shared_tertian : ∀ b k, shared tertian b k = sharedTriads b k := by decide +kernel

/-- The degrees that each of the 24 keys shares with the key on 0, for the seventh chords. -/
def sharedSevenths (b : Bool) (k : Bool × ZMod 12) : Finset (ZMod 7) :=
  bif b then
    (bif k.1 then (
        ![{0, 1, 2, 3, 4, 5, 6}, ∅, ∅, {6}, ∅, ∅, {6}, ∅, ∅, {6}, ∅, ∅] :
        ZMod 12 → Finset (ZMod 7)) k.2
    else (
        ![{4}, {3}, ∅, {1, 3, 5}, ∅, ∅, ∅, ∅, {3, 5}, ∅, ∅, ∅] :
        ZMod 12 → Finset (ZMod 7)) k.2)
  else
    (bif k.1 then (
        ![{4}, ∅, ∅, ∅, {0, 5}, ∅, ∅, ∅, ∅, {1, 3, 6}, ∅, {2}] :
        ZMod 12 → Finset (ZMod 7)) k.2
    else (
        ![{0, 1, 2, 3, 4, 5, 6}, ∅, {2}, ∅, ∅, {1, 3, 5}, ∅, {0, 2, 5}, ∅, ∅, {1}, ∅] :
        ZMod 12 → Finset (ZMod 7)) k.2)

theorem shared_seventh : ∀ b k, shared seventh b k = sharedSevenths b k := by decide +kernel

/-- **The triads that settle a major key among the 24**: those that hold one of these 7 sets of
degrees. In C major: C or E minor with B diminished; D minor or F with E minor or G; or G, A minor
and B diminished. -/
theorem settles_major_triads (S : Finset (ZMod 7)) :
    Settles (chords24 tertian) (false, 0)
        (S.image (chordOn (scaleOf false) tertian)) ↔
      ∃ M ∈ ([
        {0, 6}, {1, 2}, {1, 4}, {2, 3}, {2, 6}, {3, 4}, {4, 5, 6}] :
          List (Finset (ZMod 7))), M ⊆ S := by
  rw [settles_iff_shared]; simp only [shared_tertian]
  revert S; decide +kernel

/-- **The triads that settle a harmonic minor key among the 24**: those that hold one of these 14
sets of degrees. In A minor: for instance E major with A minor, D minor, F or B diminished. -/
theorem settles_minor_triads (S : Finset (ZMod 7)) :
    Settles (chords24 tertian) (true, 0)
        (S.image (chordOn (scaleOf true) tertian)) ↔
      ∃ M ∈ ([
        {0, 2}, {0, 4}, {0, 6}, {1, 2}, {1, 4}, {1, 6}, {2, 3}, {2, 4}, {2, 5}, {2, 6}, {3, 4},
        {3, 6}, {4, 5}, {5, 6}] :
          List (Finset (ZMod 7))), M ⊆ S := by
  rw [settles_iff_shared]; simp only [shared_tertian]
  revert S; decide +kernel

/-- **The seventh chords that settle a major key among the 24**: those that hold one of these 13
sets of degrees. In C major: for instance G7 with D minor 7, E minor 7, F major 7, C major 7 or B
half diminished. -/
theorem settles_major_sevenths (S : Finset (ZMod 7)) :
    Settles (chords24 seventh) (false, 0)
        (S.image (chordOn (scaleOf false) seventh)) ↔
      ∃ M ∈ ([
        {0, 1}, {0, 3}, {0, 4}, {0, 6}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {2, 6}, {3, 4}, {4, 5},
        {4, 6}, {5, 6}] :
          List (Finset (ZMod 7))), M ⊆ S := by
  rw [settles_iff_shared]; simp only [shared_seventh]
  revert S; decide +kernel

/-- **The seventh chords that settle a harmonic minor key among the 24**: those that hold one of
these 9 sets of degrees. In A minor: A minor with a major seventh; C augmented with a major seventh;
or, for instance, E7 with B half diminished, D minor 7 or F major 7. -/
theorem settles_minor_sevenths (S : Finset (ZMod 7)) :
    Settles (chords24 seventh) (true, 0)
        (S.image (chordOn (scaleOf true) seventh)) ↔
      ∃ M ∈ ([
        {0}, {2}, {1, 4}, {1, 6}, {3, 4}, {3, 6}, {4, 5}, {4, 6}, {5, 6}] :
          List (Finset (ZMod 7))), M ⊆ S := by
  rw [settles_iff_shared]; simp only [shared_seventh]
  revert S; decide +kernel

/-- **Among the major keys alone, the seventh chord on the fifth degree settles the key**, and so
does the one on the seventh degree: in C major, G7 and B half diminished. -/
theorem settles_major_only_sevenths (S : Finset (ZMod 7)) :
    Settles (fun t : ZMod 12 => chords24 seventh (false, t)) 0
        (S.image (chordOn (scaleOf false) seventh)) ↔
      ∃ M ∈ ([
        {4}, {6}, {0, 1}, {0, 3}, {1, 2}, {2, 3}] :
          List (Finset (ZMod 7))), M ⊆ S := by
  have h : Settles (fun t : ZMod 12 => chords24 seventh (false, t)) 0
        (S.image (chordOn (scaleOf false) seventh)) ↔
      ∀ t : ZMod 12, S ⊆ sharedSevenths false (false, t) → t = 0 := by
    simp only [Settles, image_subset_iff_shared, shared_seventh]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have : sharedSevenths false (false, 0) = univ := by decide +kernel
    rw [this]; exact subset_univ S
  rw [h]; clear h; revert S; decide +kernel

/-- **The triads of a major key that stand one borrowed chord**: every other major key lacks at
least two of them exactly when they hold one of these 5 sets. In C major: B diminished, with D minor
or F, and with E minor or G; or D minor, E minor, F and G. -/
theorem settles_one_outside (S : Finset (ZMod 7)) :
    (∀ t : ZMod 12, t ≠ 0 → 2 ≤ (S \ shared tertian false (false, t)).card) ↔
      ∃ M ∈ ([
        {1, 2, 6}, {1, 4, 6}, {2, 3, 6}, {3, 4, 6}, {1, 2, 3, 4}] :
          List (Finset (ZMod 7))), M ⊆ S := by
  simp only [shared_tertian]
  revert S; decide +kernel

end OrbitCover
