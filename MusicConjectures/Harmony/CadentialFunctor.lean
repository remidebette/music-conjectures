module

public import Mathlib.CategoryTheory.Action
public import MusicConjectures.Harmony.CadentialFifths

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
  p. 52), in every tuning of the major scale: multiplying the degrees by 5 turns triads into chords
  in fourths. The diminished triad settles the key alone, and the chord in fourths it goes to does
  not.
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

/-- **The maps between chord types do not carry cadential sets.** In a major key of any tuning
with tones of `a` steps and semitones of `b` (`b ≠ a`, `2 * a`, `3 * a`), multiplying the degrees
by 5 turns the triads into chords in fourths, and the diminished triad, which settles the key
alone, into a chord that other keys have. The 12-note case is `a = 2`, `b = 1`
(`major12_eq_majorKey`). -/
theorem quartal_not_cadential {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a) (h2 : b ≠ 2 * a)
    (h3 : b ≠ 3 * a) [NeZero (5 * a + 2 * b)] :
    tertian.image (fun x => 5 * x) = quartal ∧
      CadentialDegrees (majorKey a b) tertian {6} ∧
      ¬ CadentialDegrees (majorKey a b) quartal {5 * 6} := by
  have ht := minimalCadential_tertian ha hb h1 h2
  have hq := minimalCadential_quartal ha hb h1 h3
  rw [minimalCadential_eq] at ht hq
  refine ⟨by decide, (mem_filter.mp (ht ▸ (by simp : ({6} : Finset (ZMod 7)) ∈
    ({{6}, {3, 4}, {3, 2}, {1, 4}, {1, 2}} : Finset (Finset (ZMod 7)))))).2.1, fun h => ?_⟩
  have hS : ((5 * 6 : ZMod 7) : ZMod 7) = 2 := by decide
  rw [hS] at h
  by_cases h0 : CadentialDegrees (majorKey a b) quartal ∅
  · have : (∅ : Finset (ZMod 7)) ∈ ({{0}, {3}, {4, 6}} : Finset (Finset (ZMod 7))) :=
      hq ▸ mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), h0, by simp⟩
    revert this; decide
  · have : ({2} : Finset (ZMod 7)) ∈ ({{0}, {3}, {4, 6}} : Finset (Finset (ZMod 7))) :=
      hq ▸ mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h, by simpa using h0⟩
    revert this; decide

end OrbitCover
