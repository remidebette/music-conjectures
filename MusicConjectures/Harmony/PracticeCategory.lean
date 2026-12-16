module

public import Mathlib.CategoryTheory.Types.Basic
public import MusicConjectures.Harmony.PracticeModulation

/-!
# The category of harmonic practices

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §6.5.4
(pp. 99–101): harmonic practices and their morphisms form a category (`PracticeCat`). The morphisms
are those of `PracticeModulation.lean`, which also carry secondary chords and modulations.

* `playedFunctor` : the chords, each read in its key, are a functor.
* `progressions` : **so are the progressions that a practice allows from a key**: carrying a
  progression along two morphisms in a row is carrying it along their composite.
-/

@[expose] public section

open CategoryTheory

namespace HarmonicPractice

theorem Level.map_id {F : Type*} (l : Level F) : l.map id = l := by cases l <;> rfl

theorem Level.map_map {F F' F'' : Type*} (g : F → F') (g' : F' → F'') (l : Level F) :
    (l.map g).map g' = l.map (g' ∘ g) := by cases l <;> rfl

namespace Practice.Morphism

variable {F F' F'' C C' C'' : Type}

/-- The identity of a practice. -/
def id (P : Practice F C) : Morphism P P where
  onFunctions := _root_.id
  onChords := _root_.id
  functions_mem _ _ h := h
  start_mem _ h := h
  expand_mem e h := by simpa only [Level.map_id, _root_.id] using h

/-- Two morphisms in a row. -/
def comp {P : Practice F C} {P' : Practice F' C'} {P'' : Practice F'' C''} (m : Morphism P P')
    (m' : Morphism P' P'') : Morphism P P'' where
  onFunctions := m'.onFunctions ∘ m.onFunctions
  onChords := m'.onChords ∘ m.onChords
  functions_mem c α h := m'.functions_mem _ _ (m.functions_mem c α h)
  start_mem α h := m'.start_mem _ (m.start_mem α h)
  expand_mem e h := by
    have := m'.expand_mem _ (m.expand_mem e h)
    simpa only [Level.map_map, Function.comp_apply] using this

end Practice.Morphism

namespace KeyedPractice.Morphism

variable {K K' K'' F F' F'' C C' C'' : Type}

/-- The identity of a practice over several keys. -/
def id (P : KeyedPractice K F C) : Morphism P P where
  onKeys := _root_.id
  inside k := Practice.Morphism.id (P.practice k)
  vocabulary_mem _ _ h := h
  home_eq _ _ _ := rfl

/-- Two morphisms in a row. -/
def comp {P : KeyedPractice K F C} {P' : KeyedPractice K' F' C'} {P'' : KeyedPractice K'' F'' C''}
    (m : Morphism P P') (m' : Morphism P' P'') : Morphism P P'' where
  onKeys := m'.onKeys ∘ m.onKeys
  inside k := (m.inside k).comp (m'.inside (m.onKeys k))
  vocabulary_mem k c h := m'.vocabulary_mem _ _ (m.vocabulary_mem k c h)
  home_eq k k' h := by
    have h₁ := m.home_eq k k' h
    have h₂ := m'.home_eq (m.onKeys k) (m.onKeys k') (h₁ ▸ m.vocabulary_mem k _ h)
    exact h₂.trans (congrArg _ h₁)

end KeyedPractice.Morphism

/-- A harmonic practice over finitely many keys, functions and chords. -/
structure PracticeCat where
  /-- The keys. -/
  Key : Type
  /-- The functions. -/
  Fn : Type
  /-- The chords. -/
  Ch : Type
  [keys : Fintype Key]
  [fns : Fintype Fn]
  [chs : Fintype Ch]
  /-- The practice. -/
  practice : KeyedPractice Key Fn Ch

attribute [instance] PracticeCat.keys PracticeCat.fns PracticeCat.chs

/-- **Harmonic practices form a category.** -/
instance : Category PracticeCat where
  Hom P Q := KeyedPractice.Morphism P.practice Q.practice
  id P := KeyedPractice.Morphism.id P.practice
  comp m m' := m.comp m'

/-- The chords, each read in its key. -/
def playedFunctor : PracticeCat ⥤ Type where
  obj P := P.Key × P.Ch
  map m := ↾(KeyedPractice.Morphism.onPlayed m)

/-- A practice with a key to start in, and a progression it allows. -/
abbrev Progressions (P : PracticeCat) : Type :=
  Σ k : P.Key, {w : List (P.Key × P.Ch) // w ∈ (P.practice.grammar k).language}

/-- Carry a progression and the key it starts in along a morphism. -/
def carry {P Q : PracticeCat} (m : P ⟶ Q) (w : Progressions P) : Progressions Q :=
  ⟨KeyedPractice.Morphism.onKeys m w.1, w.2.1.map (KeyedPractice.Morphism.onPlayed m),
    KeyedPractice.Morphism.generates m w.1 w.2.2⟩

theorem carry_id (P : PracticeCat) (w : Progressions P) : carry (𝟙 P) w = w :=
  Sigma.subtype_ext rfl (List.map_id w.2.1)

theorem carry_comp {P Q R : PracticeCat} (m : P ⟶ Q) (m' : Q ⟶ R) (w : Progressions P) :
    carry (m ≫ m') w = carry m' (carry m w) :=
  Sigma.subtype_ext rfl (by simp only [carry, List.map_map]; rfl)

/-- **The progressions a practice allows, with the key they start in, are a functor.** -/
def progressions : PracticeCat ⥤ Type where
  obj P := Progressions P
  map m := ↾(carry m)
  map_id P := ConcreteCategory.hom_ext _ _ fun w => carry_id P w
  map_comp m m' := ConcreteCategory.hom_ext _ _ fun w => carry_comp m m' w

end HarmonicPractice
