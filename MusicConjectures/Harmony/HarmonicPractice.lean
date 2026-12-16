module

public import MusicConjectures.Harmony.HarmonicVocabulary
public import MusicConjectures.Harmony.SettlingKeys

/-!
# Pivot chords, altered degrees and changes of system in a harmonic practice

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §6
(pp. 69–106), builds a grammar of harmony for any scale and any chord type. Four of its steps are
checked here.

* `sigma_pivot` : **with the vocabulary taken as a disjoint union over the keys (formula 29, p. 71),
  no chord belongs to two keys**, so the pivot chords of formula 36 (p. 81) are lost. Repaired by
  comparing the chords as sets of notes, as below.
* `existsUnique_key_iff` : the source says that a chord read as the tonic chord of a new key fixes
  that key (p. 87). **It does exactly when no transposition fixes the tonic chord.**
  `three_keys_augmented` : on the third degree of the harmonic minor scale the tonic chord is
  augmented, and three keys fit. `diatonic_triads_aperiodic` : for the triads of the major scale the
  statement holds.
* `fifth_chord_two_alterations` : raising the seventh degree of A minor, or the sixth and the
  seventh, gives the same chord on the fifth degree. The source gives functions to the pairs of an
  alteration and a degree (formula 32, p. 76) and then uses them on the chords (p. 86): they have to
  agree on such pairs.
* `modeMap_comp` : a morphism of systems acts on the modes by `x ↦ u x + q + δ` (Definition 6.7,
  p. 94), with `u` the map of the degrees, `q` the rotation and `δ` the shift of the alteration. The
  source does not say how the rotations compose; `not_modeMap_add` : adding them does not work, and
  `modeMap_comp` gives the rotation that does.
-/

@[expose] public section

open Finset OrbitCover

namespace HarmonicPractice

/-- In a disjoint union over the keys, equal chords have the same key. -/
theorem sigma_pivot {K C : Type*} {k k' : K} {c c' : C}
    (h : (⟨k, c⟩ : Σ _ : K, C) = ⟨k', c'⟩) : k = k' := congrArg Sigma.fst h

variable {N : ℕ}

/-- **A chord that is the tonic chord `T` of some key is that of one key only, exactly when no
transposition fixes `T`.** -/
theorem existsUnique_key_iff (T : Finset (ZMod N)) (t : ZMod N) :
    (∃! s : ZMod N, translate s T = translate t T) ↔ ∀ p : ZMod N, translate p T = T → p = 0 := by
  constructor
  · rintro ⟨s, -, hs⟩ p hp
    have h₁ := hs t rfl
    have h₂ := hs (p + t) (by change translate (p + t) T = _; rw [← translate_translate, hp])
    simpa using h₂.trans h₁.symm
  · intro h
    refine ⟨t, rfl, fun s hs => ?_⟩
    have h₁ : translate s T = translate t T := hs
    have := h (s + -t) (by rw [← translate_translate, h₁, translate_translate]; simp)
    exact add_neg_eq_zero.mp this

/-- The triad on the third degree of harmonic minor is augmented: three keys have it as the
chord on that degree. -/
theorem three_keys_augmented :
    (univ.filter fun s : ZMod 12 => translate s (chordOn harmonicMinor12 tertian 2) =
      chordOn harmonicMinor12 tertian 2) = {0, 4, 8} := by decide +kernel

/-- No transposition fixes a triad of the major scale. -/
theorem diatonic_triads_aperiodic (i : ZMod 7) (p : ZMod 12)
    (h : translate p (chordOn major12 tertian i) = chordOn major12 tertian i) : p = 0 := by
  revert i p; decide +kernel

/-- The ascending melodic minor scale on 12 notes, from its tonic. -/
def melodicMinor12 : ZMod 7 → ZMod 12 := ![0, 2, 3, 5, 7, 9, 11]

/-- The minor scale with the seventh degree raised, and with the sixth and the seventh raised, have
the same triad on the fifth degree, though the scales differ. -/
theorem fifth_chord_two_alterations :
    chordOn harmonicMinor12 tertian 4 = chordOn melodicMinor12 tertian 4 ∧
      harmonicMinor12 5 ≠ melodicMinor12 5 := by
  decide +kernel

/-- The action on the modes of a morphism of systems: the map `u` of the degrees, then the rotation
`q`, then the shift `δ` of the alteration. -/
def modeMap {d : ℕ} (u : (ZMod d)ˣ) (q δ x : ZMod d) : ZMod d := u * x + q + δ

/-- **Two morphisms compose with the rotation `q' + u' q + (u' - 1) δ`** when the shifts of the
alterations are added. -/
theorem modeMap_comp {d : ℕ} (u u' : (ZMod d)ˣ) (q q' δ δ' x : ZMod d) :
    modeMap u' q' δ' (modeMap u q δ x) =
      modeMap (u' * u) (q' + u' * q + (u' - 1) * δ) (δ' + δ) x := by
  simp only [modeMap, Units.val_mul]; ring

/-- The rotation of a composite is the only one that works. -/
theorem modeMap_rotation_unique {d : ℕ} {u : (ZMod d)ˣ} {q q' δ : ZMod d}
    (h : modeMap u q δ = modeMap u q' δ) : q = q' := by
  simpa [modeMap] using congrFun h 0

/-- Adding the rotations fails on 7 degrees: with the map `x ↦ 5 x` after the rotation by 1. -/
theorem not_modeMap_add :
    ∃ u : (ZMod 7)ˣ, modeMap u 0 0 (modeMap 1 1 0 0) ≠ modeMap (u * 1) (0 + 1) (0 + 0) 0 :=
  ⟨⟨5, 3, by decide, by decide⟩, by decide⟩

end HarmonicPractice
