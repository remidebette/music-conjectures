module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import MusicConjectures.Chords.CoverCategory
public import MusicConjectures.Harmony.AlteredScales
public import MusicConjectures.Harmony.HarmonicPractice

/-!
# Chosen families of modes, and the category of modal systems

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, keeps only
some modes of a scale, such as the major and minor modes (§5.3.3.1, pp. 48–50), and calls a scale
type, a chord type and a choice of modes a modal orbit cover system (§6.1, p. 70, and §6.5.1,
pp. 93–97).

* `selectedFunctor` : the keys and modes of each scale type, restricted to the chosen ones, are a
  functor on the scale types with a choice of modes. An alteration has to send the chosen modes to
  chosen modes.
* `ModalSystem` : **the modal systems form a category.** The source gives the action of a morphism on
  the modes, `x ↦ u x + q + δ`, and not how two morphisms compose. Here `turn` is `q + δ`, the only
  part of the two that the modes see, and it composes by `u' r + r'`.
* `ModalSystem.Hom.onModes_comp` : the action on the modes of a composite is the composite of the
  actions.
-/

@[expose] public section

open CategoryTheory

namespace OrbitTypes

universe u

variable {G M : Type u} [Group G] [MulAction G M]

/-- An orbit with some chosen elements. -/
structure Selected (G M : Type u) [Group G] [MulAction G M] where
  /-- The orbit. -/
  type : OrbitType G M
  /-- The chosen elements. -/
  chosen : Set type.Elem

/-- A morphism of orbits that sends chosen elements to chosen elements. -/
@[ext] structure Selected.Hom (S S' : Selected G M) where
  /-- The morphism of orbits. -/
  onType : S.type ⟶ S'.type
  /-- Chosen elements go to chosen elements. -/
  chosen_mem : ∀ x ∈ S.chosen, OrbitType.Hom.equiv onType x ∈ S'.chosen

instance : Category (Selected G M) where
  Hom := Selected.Hom
  id S := ⟨𝟙 S.type, fun _ h => h⟩
  comp f g := ⟨f.onType ≫ g.onType, fun x h => g.chosen_mem _ (f.chosen_mem x h)⟩

/-- Being chosen, on the action category of the orbit. -/
def Selected.property (S : Selected G M) : ObjectProperty (ActionCategory G S.type.Elem) :=
  fun x => x.back ∈ S.chosen

/-- **The chosen elements of each orbit, with all the moves between them, are a functor.** -/
def selectedFunctor : Selected G M ⥤ Cat.{u, u} where
  obj S := Cat.of S.property.FullSubcategory
  map {S S'} f := (S'.property.lift
    (S.property.ι ⋙ (OrbitType.Hom.natTrans f.onType).mapElements)
    fun x => f.chosen_mem _ x.property).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the choice. -/
def Selected.forget : Selected G M ⥤ OrbitType G M where
  obj S := S.type
  map f := f.onType

end OrbitTypes

namespace HarmonicPractice

open OrbitTypes AlteredScales OrbitCover

/-- A scale type, a chord type, and the modes in use, by their degree. -/
structure ModalSystem (d N : ℕ) where
  /-- The scale type. -/
  scale : OrbitType (Multiplicative (ZMod N × ZMod d)) (Mode d N)
  /-- The chord type. -/
  chord : Chord d
  /-- The modes in use. -/
  modes : Set (ZMod d)

namespace ModalSystem

variable {d N : ℕ}

/-- A morphism of modal systems: an alteration of the scale, a transposition, a turn of the modes,
and a map of the chord types, such that the modes in use go to modes in use. -/
@[ext] structure Hom (S S' : ModalSystem d N) where
  /-- The alteration. -/
  onScale : S.scale ⟶ S'.scale
  /-- The transposition. -/
  shift : ZMod N
  /-- The turn of the modes. -/
  turn : ZMod d
  /-- The map of the chord types. -/
  onChord : S.chord ⟶ S'.chord
  /-- Modes in use go to modes in use. -/
  modes_mem : ∀ i ∈ S.modes, modeMap (Chord.Hom.u onChord) turn 0 i ∈ S'.modes

/-- The action on the modes. -/
def Hom.onModes {S S' : ModalSystem d N} (f : Hom S S') (i : ZMod d) : ZMod d :=
  modeMap (Chord.Hom.u f.onChord) f.turn 0 i

/-- Two morphisms in a row. -/
def Hom.comp {S S' S'' : ModalSystem d N} (f : Hom S S') (g : Hom S' S'') : Hom S S'' where
  onScale := f.onScale ≫ g.onScale
  shift := f.shift + g.shift
  turn := g.turn + Chord.Hom.u g.onChord * f.turn
  onChord := f.onChord ≫ g.onChord
  modes_mem i hi := by
    have h := g.modes_mem _ (f.modes_mem i hi)
    rw [modeMap_comp, mul_zero, add_zero, add_zero] at h
    exact h

/-- **Modal systems form a category.** -/
instance : Category (ModalSystem d N) where
  Hom := Hom
  id S := ⟨𝟙 _, 0, 0, 𝟙 _, fun i hi => by
    change modeMap 1 0 0 i ∈ _
    simpa [modeMap] using hi⟩
  comp := Hom.comp
  id_comp f := by
    refine Hom.ext (Category.id_comp _) (zero_add _) ?_ (Category.id_comp _)
    change f.turn + (Chord.Hom.u f.onChord : ZMod d) * 0 = f.turn
    rw [mul_zero, add_zero]
  comp_id f := by
    refine Hom.ext (Category.comp_id _) (add_zero _) ?_ (Category.comp_id _)
    change (0 : ZMod d) + ((1 : (ZMod d)ˣ) : ZMod d) * f.turn = f.turn
    simp
  assoc f g h := by
    refine Hom.ext (Category.assoc _ _ _) (add_assoc _ _ _) ?_ (Category.assoc _ _ _)
    change h.turn + (Chord.Hom.u h.onChord : ZMod d) *
        (g.turn + Chord.Hom.u g.onChord * f.turn) =
      h.turn + (Chord.Hom.u h.onChord : ZMod d) * g.turn +
        ((Chord.Hom.u h.onChord * Chord.Hom.u g.onChord : (ZMod d)ˣ) : ZMod d) * f.turn
    push_cast; ring

/-- **The action on the modes of a composite is the composite of the actions.** -/
theorem Hom.onModes_comp {S S' S'' : ModalSystem d N} (f : Hom S S') (g : Hom S' S'')
    (i : ZMod d) : (f.comp g).onModes i = g.onModes (f.onModes i) := by
  change modeMap (Chord.Hom.u g.onChord * Chord.Hom.u f.onChord)
    (g.turn + Chord.Hom.u g.onChord * f.turn) 0 i = _
  simp only [Hom.onModes, modeMap_comp, mul_zero, add_zero]

end ModalSystem
end HarmonicPractice
