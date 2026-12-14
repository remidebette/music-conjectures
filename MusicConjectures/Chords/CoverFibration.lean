module

public import MusicConjectures.Chords.CoverCategory
public import MusicConjectures.Chords.TriadThird
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration

/-!
# The category of chords lies over the group of affine maps, both ways

`CoverCategory` has the category of chords on `n` degrees of D. Flieder (*Mathematical principles
of a generalized tonal practice*, arXiv:2609.22975, Definition 5.2, p. 44): a morphism from `A` to
`B` is an affine map `x ↦ u x + b`, `u` invertible, that sends `A` into `B`. Forgetting the chords
leaves the affine map. This file states what that forgetting is; the paper does not.

* `AffOne`, `toAff` : the group of affine maps of the degrees as a category with one object, and
  the functor from chords that keeps only the map.
* `isStronglyCocartesian_push` : the map `A ⟶ g(A)` onto the image is strongly cocartesian: every
  morphism out of `A` whose map factors through `g` factors through it, in one way.
* `isStronglyCartesian_pull` : the map `g⁻¹(B) ⟶ B` from the preimage is strongly cartesian.
* `toAff_isOpfibered`, `toAff_isFibered` : **the functor is a Grothendieck opfibration and a
  Grothendieck fibration** (Mathlib's `Functor.IsFibered`, PaperLib's `Functor.IsOpfibered`, which
  is the mirror of Mathlib's on `Functor.IsCocartesian`).
* `nonempty_hom_over_id_iff` : the fibre is the chords ordered by inclusion: a morphism over the
  identity from `A` to `B` exists exactly when `A ⊆ B`.
* `isCocartesian_iff_image_eq` : a morphism is cocartesian exactly when it is onto its target.
* `nerveIso_iff_nonempty_iso_triad` : **the triad theorem in this language**: two triads are
  isomorphic in the category of chords exactly when the nerves of their covers are isomorphic.

In music: transposing and multiplying act on chords, and "the same map applied to a bigger chord"
is a morphism in the fibre. Pushing a chord along a map and pulling one back are the two lifts.
-/

@[expose] public section

open CategoryTheory Finset

namespace OrbitCover

variable {n : ℕ}

/-- The one object of the category of affine maps of the degrees. -/
structure AffOne (n : ℕ) : Type where

/-- An affine map `x ↦ u x + b` of the degrees, `u` invertible. -/
@[ext]
structure AffOne.Hom (n : ℕ) where
  /-- The slope. -/
  u : (ZMod n)ˣ
  /-- The shift. -/
  b : ZMod n

instance : Category (AffOne n) where
  Hom _ _ := AffOne.Hom n
  id _ := ⟨1, 0⟩
  comp f g := ⟨g.u * f.u, g.u * f.b + g.b⟩
  id_comp f := by apply AffOne.Hom.ext <;> simp
  comp_id f := by apply AffOne.Hom.ext <;> simp
  assoc f g h := by
    apply AffOne.Hom.ext
    · simp [mul_assoc]
    · simp; ring

theorem AffOne.comp_u {R S T : AffOne n} (f : R ⟶ S) (g : S ⟶ T) : (f ≫ g).u = g.u * f.u := rfl

theorem AffOne.comp_b {R S T : AffOne n} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).b = g.u * f.b + g.b := rfl

theorem AffOne.id_u (R : AffOne n) : (𝟙 R : R ⟶ R).u = 1 := rfl

theorem AffOne.id_b (R : AffOne n) : (𝟙 R : R ⟶ R).b = 0 := rfl

theorem Chord.comp_u {A B C : Chord n} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).u = g.u * f.u := rfl

theorem Chord.comp_b {A B C : Chord n} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).b = g.u * f.b + g.b := rfl

/-- The functor from chords to affine maps: forget the chords, keep the map. -/
def toAff (n : ℕ) : Chord n ⥤ AffOne n where
  obj _ := ⟨⟩
  map f := ⟨f.u, f.b⟩

/-- A morphism of chords that lies over an affine map is that map. -/
theorem lift_eq {R S : AffOne n} {A B : Chord n} (f : R ⟶ S) (φ : A ⟶ B)
    [(toAff n).IsHomLift f φ] : φ.u = f.u ∧ φ.b = f.b := by
  subst_hom_lift (toAff n) f φ
  exact ⟨rfl, rfl⟩

/-- A morphism of chords lies over its own affine map, whatever the names of the one object. -/
theorem isHomLift_mk {R S : AffOne n} {A B : Chord n} (f : R ⟶ S) (φ : A ⟶ B) (hu : φ.u = f.u)
    (hb : φ.b = f.b) : (toAff n).IsHomLift f φ := by
  have : f = (toAff n).map φ := AffOne.Hom.ext hu.symm hb.symm
  subst this
  exact Functor.IsHomLift.map φ

/-- The image of a chord under an affine map. -/
def Chord.push (A : Chord n) (g : AffOne.Hom n) : Chord n :=
  ⟨A.notes.image fun x => (g.u : ZMod n) * x + g.b⟩

/-- The preimage of a chord under an affine map. -/
def Chord.pull (B : Chord n) (g : AffOne.Hom n) : Chord n :=
  ⟨B.notes.image fun y => ((g.u⁻¹ : (ZMod n)ˣ) : ZMod n) * (y - g.b)⟩

/-- The morphism from a chord onto its image. -/
def Chord.pushHom (A : Chord n) (g : AffOne.Hom n) : A ⟶ A.push g :=
  ⟨g.u, g.b, Subset.rfl⟩

/-- The morphism from the preimage of a chord to the chord. -/
def Chord.pullHom (B : Chord n) (g : AffOne.Hom n) : B.pull g ⟶ B :=
  ⟨g.u, g.b, by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have : (g.u : ZMod n) * (((g.u⁻¹ : (ZMod n)ˣ) : ZMod n) * (y - g.b)) + g.b = y := by
      rw [← mul_assoc, Units.mul_inv, one_mul]; ring
    rwa [this]⟩

/-- The map onto the image is strongly cocartesian. -/
theorem isStronglyCocartesian_push (A : Chord n) {S : AffOne n} (f : (toAff n).obj A ⟶ S) :
    (toAff n).IsStronglyCocartesian f (A.pushHom f) where
  toIsHomLift := isHomLift_mk f _ rfl rfl
  universal_property' {B'} g φ' _ := by
    obtain ⟨hu, hb⟩ := lift_eq (f ≫ g) φ'
    rw [AffOne.comp_u] at hu
    rw [AffOne.comp_b] at hb
    refine ⟨⟨g.u, g.b, ?_⟩, ⟨isHomLift_mk g _ rfl rfl, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      have h1 := φ'.sub (mem_image_of_mem _ ha)
      rw [hu, hb] at h1
      have : (g.u : ZMod n) * ((f.u : ZMod n) * a + f.b) + g.b =
          ((g.u * f.u : (ZMod n)ˣ) : ZMod n) * a + ((g.u : ZMod n) * f.b + g.b) := by
        push_cast; ring
      rwa [this]
    · exact Chord.Hom.ext hu.symm hb.symm
    · rintro χ ⟨hχ, -⟩
      obtain ⟨h1, h2⟩ := lift_eq g χ
      exact Chord.Hom.ext h1 h2

/-- The map from the preimage is strongly cartesian. -/
theorem isStronglyCartesian_pull (B : Chord n) {R : AffOne n} (f : R ⟶ (toAff n).obj B) :
    (toAff n).IsStronglyCartesian f (B.pullHom f) where
  toIsHomLift := isHomLift_mk f _ rfl rfl
  universal_property' {A'} g φ' _ := by
    obtain ⟨hu, hb⟩ := lift_eq (g ≫ f) φ'
    rw [AffOne.comp_u] at hu
    rw [AffOne.comp_b] at hb
    refine ⟨⟨g.u, g.b, ?_⟩, ⟨isHomLift_mk g _ rfl rfl, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      have h1 := φ'.sub (mem_image_of_mem _ ha)
      rw [hu, hb] at h1
      refine mem_image.mpr ⟨_, h1, ?_⟩
      have : ((f.u * g.u : (ZMod n)ˣ) : ZMod n) * a + ((f.u : ZMod n) * g.b + f.b) - f.b =
          (f.u : ZMod n) * ((g.u : ZMod n) * a + g.b) := by push_cast; ring
      rw [this, ← mul_assoc, Units.inv_mul, one_mul]
    · exact Chord.Hom.ext hu.symm hb.symm
    · rintro χ ⟨hχ, -⟩
      obtain ⟨h1, h2⟩ := lift_eq g χ
      exact Chord.Hom.ext h1 h2

/-- **The category of chords is opfibred over the group of affine maps**: every chord can be
pushed along every affine map, and pushing composes. -/
instance toAff_isOpfibered : (toAff n).IsOpfibered :=
  Functor.IsOpfibered.of_exists_isStronglyCocartesian fun A _ f =>
    ⟨A.push f, A.pushHom f, isStronglyCocartesian_push A f⟩

/-- **The category of chords is fibred over the group of affine maps**: every chord can be
pulled back along every affine map, and pulling back composes. -/
instance toAff_isFibered : (toAff n).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun B _ f =>
    ⟨B.pull f, B.pullHom f, isStronglyCartesian_pull B f⟩

/-- The fibre is the chords ordered by inclusion. -/
theorem nonempty_hom_over_id_iff (A B : Chord n) (R : AffOne n) :
    (∃ φ : A ⟶ B, (toAff n).IsHomLift (𝟙 R) φ) ↔ A.notes ⊆ B.notes := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨hu, hb⟩ := lift_eq (𝟙 R) φ
    rw [AffOne.id_u] at hu
    rw [AffOne.id_b] at hb
    intro x hx
    have := φ.sub (mem_image_of_mem _ hx)
    rwa [hu, hb, Units.val_one, one_mul, add_zero] at this
  · intro h
    refine ⟨⟨1, 0, ?_⟩, isHomLift_mk _ _ rfl rfl⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [Units.val_one, one_mul, add_zero]
    exact h ha

/-- A morphism of chords is cocartesian exactly when it is onto its target. -/
theorem isCocartesian_iff_image_eq {A B : Chord n} (φ : A ⟶ B) :
    (toAff n).IsCocartesian ((toAff n).map φ) φ ↔
      A.notes.image (fun x => (φ.u : ZMod n) * x + φ.b) = B.notes := by
  constructor
  · intro h
    -- the map onto the image factors through `φ` by a morphism over the identity
    have hlift : (toAff n).IsHomLift ((toAff n).map φ) (A.pushHom ((toAff n).map φ)) :=
      isHomLift_mk _ _ rfl rfl
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := h.universal_property (A.pushHom ((toAff n).map φ))
    obtain ⟨hu, hb⟩ := lift_eq (𝟙 ((toAff n).obj B)) χ
    rw [AffOne.id_u] at hu
    rw [AffOne.id_b] at hb
    refine Subset.antisymm φ.sub fun y hy => ?_
    have := χ.sub (mem_image_of_mem _ hy)
    rwa [hu, hb, Units.val_one, one_mul, add_zero] at this
  · intro h
    obtain ⟨u, b, sub⟩ := φ
    obtain ⟨notes⟩ := B
    change A.notes.image (fun x => (u : ZMod n) * x + b) = notes at h
    subst h
    let f : (toAff n).obj A ⟶ (toAff n).obj (A.push ⟨u, b⟩) := ⟨u, b⟩
    have := isStronglyCocartesian_push A f
    exact (inferInstance : (toAff n).IsCocartesian f (A.pushHom f))

/-- **The triad theorem in the category of chords**: two triads are isomorphic there exactly when
the nerves of their covers are isomorphic. -/
theorem nerveIso_iff_nonempty_iso_triad [NeZero n] (A B : Chord n) (hA : A.notes.card = 3)
    (hB : B.notes.card = 3) : NerveIso A.notes B.notes ↔ Nonempty (A ≅ B) := by
  rw [nonempty_iso_iff_affineEquiv]
  exact nerveIso_iff_affineEquiv_triad hA hB

end OrbitCover
