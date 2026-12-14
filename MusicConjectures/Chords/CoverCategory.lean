module

public import MusicConjectures.Chords.OrbitCoverLibrary
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The category of chords and affine maps, and the map it induces on chords of a cover

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975,
Definition 5.2 (p. 44): the objects are the chords on `n` degrees, and a morphism from `A` to `B`
is an affine map `x ↦ u x + b` with `u` invertible that sends `A` into `B`.

* `Chord`, `Chord.Hom`, the `Category` instance : the category.
* `nonempty_iso_iff_affineEquiv` : two chords are isomorphic in it exactly when they are affinely
  equivalent in the sense of `OrbitCover.lean`.
* `Hom.image_translate_subset` : the chord `A + m` is sent into the chord `B + (u m)`; with our
  convention for translates this is the rule of his Proposition 5.3 (p. 44).
* `not_wellDefined_four`, `not_injective_four` : **his Proposition 5.3 fails as printed.** It says
  the rule "`A + m` goes to `B + u m`" is a well-defined bijection between the chords of the two
  covers. On 4 degrees, with `A = {0, 2}` inside `B = {0, 1, 2}`, the chord `A + 2` is `A` itself
  while `B + 2` is not `B`: the rule is not well defined. With `A = {0}` inside `B = {0, 2}`, the
  chords `A` and `A + 2` differ while `B` and `B + 2` are equal: it is not one-to-one.
* `Hom.translate_eq_of_translate_eq`, `Hom.translate_injective` : **repaired.** When the size of
  `A` is coprime to `n` the rule is well defined, and when the size of `B` is coprime to `n` it is
  one-to-one; with both (primitive covers) it is a bijection between covers of `n` chords each. On
  the indices it is always the bijection `m ↦ u m`.

Not stated here: the functor to the group of affine maps, of which this category is a fibred
category (the chord `u A + b` is the least target of a map with given `u` and `b`).
-/

@[expose] public section

open CategoryTheory Finset

namespace OrbitCover

variable {n : ℕ}

/-- A chord on `n` degrees, as an object of the category of chords. -/
structure Chord (n : ℕ) where
  /-- The degrees of the chord. -/
  notes : Finset (ZMod n)

/-- An affine map `x ↦ u x + b`, `u` invertible, sending the chord `A` into the chord `B`. -/
@[ext]
structure Chord.Hom (A B : Chord n) where
  /-- The slope. -/
  u : (ZMod n)ˣ
  /-- The shift. -/
  b : ZMod n
  /-- The map sends `A` into `B`. -/
  sub : A.notes.image (fun x => (u : ZMod n) * x + b) ⊆ B.notes

instance : Category (Chord n) where
  Hom := Chord.Hom
  id A := ⟨1, 0, by intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; simpa using ha⟩
  comp {A B C} f g := ⟨g.u * f.u, g.u * f.b + g.b, by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have h1 := f.sub (mem_image_of_mem _ ha)
    have h2 := g.sub (mem_image_of_mem _ h1)
    have : ((g.u * f.u : (ZMod n)ˣ) : ZMod n) * a + ((g.u : ZMod n) * f.b + g.b) =
        (g.u : ZMod n) * ((f.u : ZMod n) * a + f.b) + g.b := by push_cast; ring
    rwa [this]⟩
  id_comp f := by apply Chord.Hom.ext <;> simp
  comp_id f := by apply Chord.Hom.ext <;> simp
  assoc f g h := by
    apply Chord.Hom.ext
    · simp [mul_assoc]
    · simp; ring

/-- Two chords are isomorphic in the category exactly when an affine map with invertible slope
sends one onto the other. -/
theorem nonempty_iso_iff_affineEquiv (A B : Chord n) :
    Nonempty (A ≅ B) ↔ AffineEquiv A.notes B.notes := by
  constructor
  · rintro ⟨i⟩
    have h1 := card_le_card i.hom.sub
    have h2 := card_le_card i.inv.sub
    have inj : ∀ (u : (ZMod n)ˣ) (b : ZMod n),
        Function.Injective fun x : ZMod n => (u : ZMod n) * x + b := by
      intro u b x y hxy
      exact u.isUnit.mul_left_cancel (add_right_cancel hxy)
    rw [card_image_of_injective _ (inj _ _)] at h1 h2
    exact ⟨i.hom.u, ((i.hom.u)⁻¹ : (ZMod n)ˣ), i.hom.b, by simp,
      eq_of_subset_of_card_le i.hom.sub (by rw [card_image_of_injective _ (inj _ _)]; exact h2)⟩
  · rintro ⟨u, v, b, huv, hAB⟩
    have hvu : v * u = 1 := by rw [mul_comm]; exact huv
    let U : (ZMod n)ˣ := ⟨u, v, huv, hvu⟩
    refine ⟨⟨⟨U, b, by rw [← hAB]⟩, ⟨U⁻¹, -(v * b), ?_⟩, ?_, ?_⟩⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [← hAB] at hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      have : ((U⁻¹ : (ZMod n)ˣ) : ZMod n) * (u * a + b) + -(v * b) = a := by
        change v * (u * a + b) + -(v * b) = a
        linear_combination a * hvu
      rwa [this]
    · apply Chord.Hom.ext
      · change U⁻¹ * U = 1; simp
      · change v * b + -(v * b) = 0; ring
    · apply Chord.Hom.ext
      · change U * U⁻¹ = 1; simp
      · change u * -(v * b) + b = 0; linear_combination -b * huv

/-- The chord `A + m` is sent into the chord `B + u m`. -/
theorem Chord.Hom.image_translate_subset {A B : Chord n} (f : A ⟶ B) (m : ZMod n) :
    (translate m A.notes).image (fun x => (f.u : ZMod n) * x + f.b) ⊆
      translate ((f.u : ZMod n) * m) B.notes := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  rw [mem_translate]
  have := f.sub (mem_image_of_mem _ ha)
  have e : (f.u : ZMod n) * (a + m) + f.b - (f.u : ZMod n) * m = (f.u : ZMod n) * a + f.b := by ring
  rwa [e]

/-- On 4 degrees, `{0, 2}` lies in `{0, 1, 2}`; the chord `{0, 2} + 2` is `{0, 2}` itself, yet
`{0, 1, 2} + 2` is not `{0, 1, 2}`: the rule "`A + m` goes to `B + m`" is not well defined. -/
theorem not_wellDefined_four :
    ({0, 2} : Finset (ZMod 4)) ⊆ {0, 1, 2} ∧
      translate 2 ({0, 2} : Finset (ZMod 4)) = translate 0 {0, 2} ∧
      translate 2 ({0, 1, 2} : Finset (ZMod 4)) ≠ translate 0 {0, 1, 2} := by
  decide

/-- On 4 degrees, `{0}` lies in `{0, 2}`; the chords `{0}` and `{0} + 2` differ, yet
`{0, 2} + 2` is `{0, 2}`: the rule is not one-to-one. -/
theorem not_injective_four :
    ({0} : Finset (ZMod 4)) ⊆ {0, 2} ∧
      translate 2 ({0} : Finset (ZMod 4)) ≠ translate 0 {0} ∧
      translate 2 ({0, 2} : Finset (ZMod 4)) = translate 0 {0, 2} := by
  decide

/-- When the size of `A` is coprime to `n`, the rule is well defined: the translates of `A` are
all different, so equal chords of its cover have equal indices. -/
theorem Chord.Hom.translate_eq_of_translate_eq {A B : Chord n} (f : A ⟶ B)
    (hA : A.notes.card.Coprime n) {m m' : ZMod n}
    (h : translate m A.notes = translate m' A.notes) :
    translate ((f.u : ZMod n) * m) B.notes = translate ((f.u : ZMod n) * m') B.notes := by
  rw [translate_injective_of_coprime hA h]

/-- When the size of `B` is coprime to `n`, the rule is one-to-one. -/
theorem Chord.Hom.translate_injective {A B : Chord n} (f : A ⟶ B)
    (hB : B.notes.card.Coprime n) {m m' : ZMod n}
    (h : translate ((f.u : ZMod n) * m) B.notes = translate ((f.u : ZMod n) * m') B.notes) :
    translate m A.notes = translate m' A.notes := by
  have := translate_injective_of_coprime hB h
  rw [f.u.isUnit.mul_left_cancel this]

end OrbitCover
