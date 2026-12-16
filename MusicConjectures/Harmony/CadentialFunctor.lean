module

public import Mathlib.CategoryTheory.Action
public import MusicConjectures.Harmony.CadentialSets

/-!
# The chords that settle a key, as a functor on the keys

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §5.3.4
(pp. 50–55), after G. Mazzola and D. Muzzulini: a cadential set is a set of chords that only one key
holds, and it is minimal when no smaller part of it is cadential.

* `IsMinimalCadential.shift` : a minimal cadential set moved to another key is one for that key
  (Proposition 5.4, p. 52).
* `cadentialFunctor` : **the minimal cadential sets form a functor on the keys and the
  transpositions between them**.
* `quartal_not_cadential` : they are not carried by the maps between chord types (Example 5.3,
  p. 52). Multiplying the degrees by 5 turns triads into chords in fourths. The diminished triad
  settles C major alone, and the chord in fourths it goes to does not.
-/

@[expose] public section

open Finset CategoryTheory

namespace OrbitCover

variable {d N : ℕ} [NeZero d]

/-- A cadential set with no smaller cadential part. -/
def IsMinimalCadential (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) (t : ZMod N)
    (G : Finset (Finset (ZMod N))) : Prop :=
  IsCadential σ A t G ∧ ∀ H ⊂ G, ¬ IsCadential σ A t H

theorem shiftChord_shiftChord (p q : ZMod N) (C : Finset (ZMod N)) :
    shiftChord q (shiftChord p C) = shiftChord (p + q) C := by
  rw [shiftChord, shiftChord, shiftChord, image_image]
  exact image_congr fun x _ => add_assoc x p q

theorem shiftChord_zero (C : Finset (ZMod N)) : shiftChord 0 C = C := by
  simp [shiftChord]

theorem image_shiftChord (p q : ZMod N) (G : Finset (Finset (ZMod N))) :
    (G.image (shiftChord p)).image (shiftChord q) = G.image (shiftChord (p + q)) := by
  rw [image_image]; exact image_congr fun C _ => shiftChord_shiftChord p q C

theorem image_shiftChord_zero (G : Finset (Finset (ZMod N))) : G.image (shiftChord 0) = G := by
  rw [show shiftChord (0 : ZMod N) = id from funext shiftChord_zero, image_id]

/-- **A minimal cadential set moved to another key is one for that key.** -/
theorem IsMinimalCadential.shift {σ : ZMod d → ZMod N} {A : Finset (ZMod d)} {t : ZMod N}
    {G : Finset (Finset (ZMod N))} (h : IsMinimalCadential σ A t G) (p : ZMod N) :
    IsMinimalCadential σ A (t + p) (G.image (shiftChord p)) := by
  refine ⟨h.1.shift p, fun H hH hc => ?_⟩
  have back := hc.shift (-p)
  rw [add_neg_cancel_right] at back
  refine h.2 _ ?_ back
  have e : (G.image (shiftChord p)).image (shiftChord (-p)) = G := by
    rw [image_shiftChord, add_neg_cancel, image_shiftChord_zero]
  have := (image_ssubset_image (shiftChord_injective (-p))).mpr hH
  rwa [e] at this

/-- The keys, with the transpositions between them. -/
abbrev Keys (N : ℕ) := ActionCategory (Multiplicative (ZMod N)) (ZMod N)

/-- **The minimal cadential sets of each key, carried along the transpositions.** -/
def cadentialFunctor (σ : ZMod d → ZMod N) (A : Finset (ZMod d)) : Keys N ⥤ Type where
  obj k := {G : Finset (Finset (ZMod N)) // IsMinimalCadential σ A k.back G}
  map {k k'} f := ↾(fun G => ⟨G.1.image (shiftChord (Multiplicative.toAdd f.1)), by
    have h := G.2.shift (Multiplicative.toAdd f.1)
    have e : k'.back = k.back + Multiplicative.toAdd f.1 := by
      rw [add_comm]; exact f.2.symm
    rwa [e]⟩)
  map_id k := ConcreteCategory.hom_ext _ _ fun G => Subtype.ext (image_shiftChord_zero G.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun G => Subtype.ext (by
    have := (image_shiftChord (Multiplicative.toAdd f.1) (Multiplicative.toAdd g.1) G.1).symm
    rw [add_comm] at this
    exact this)

/-- **The maps between chord types do not carry cadential sets.** On C major, multiplying the
degrees by 5 turns the triads into chords in fourths, and the diminished triad, which settles the
key alone, into a chord that other keys have. -/
theorem quartal_not_cadential :
    tertian.image (fun x => 5 * x) = quartal ∧
      CadentialDegrees major12 tertian {6} ∧
      ¬ CadentialDegrees major12 quartal {5 * 6} := by
  decide +kernel

end OrbitCover
