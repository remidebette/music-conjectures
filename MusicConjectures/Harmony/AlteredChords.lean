module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Altered chords and their harmonic functions, in layers above the scales

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §5.4 and
§5.5 (pp. 54–68), puts two layers above the scales and their chords: the alterations allowed in a
key, and the harmonic functions of the chords, altered ones included. Here the scales are the
objects of any groupoid `C`, and an alteration of `X` is an arrow out of `X`.

* `id_mem_transport_iff` : his families have to contain the identity (Definition 5.4, p. 54), but
  the family he carries along `φ` (formula 21, p. 57) contains it only when `φ` was in the family.
  Repaired by dropping the condition: `familyFunctor`.
* `extendPrinted_comp_ne` : his rule for the functions of the altered chords that are new after `φ`
  (p. 68) does not compose, so it does not give the functor he states: two steps and one step can
  give a chord two different functions. Repaired by keeping the functions of the chords apart from
  those of the altered ones, which agree with them outside the family (`Functions.adapted`). They
  are then carried by composition alone (`Functions.push`), and the layer is a functor,
  `functionsFunctor`.
* `Vocabulary` : the stack, by Mathlib's Grothendieck construction.
-/

@[expose] public section

open CategoryTheory

namespace AlteredChords

universe v u w v' u'

variable {C : Type u} [Groupoid.{v} C]

/-- A family of alterations of the scale type `X`: a set of arrows out of `X`. The source also asks
that it contain the identity. -/
abbrev Family (X : C) := Set (Σ Y : C, X ⟶ Y)

/-- The arrow `φ` followed by `g`. -/
def after {X W : C} (φ : X ⟶ W) (g : Σ Y : C, W ⟶ Y) : Σ Y : C, X ⟶ Y := ⟨g.1, φ ≫ g.2⟩

/-- The family `D` carried along `φ`: the arrows `g ∘ φ⁻¹` for `g` in `D`. -/
def transport {X W : C} (φ : X ⟶ W) (D : Family X) : Family W := {g | after φ g ∈ D}

theorem mem_transport_iff {X W : C} (φ : X ⟶ W) (D : Family X) (g : Σ Y : C, W ⟶ Y) :
    g ∈ transport φ D ↔ ∃ d ∈ D, g = ⟨d.1, inv φ ≫ d.2⟩ := by
  constructor
  · exact fun h => ⟨_, h, by simp [after]⟩
  · rintro ⟨d, hd, rfl⟩
    simpa [transport, after] using hd

/-- **The family carried along `φ` contains the identity exactly when `φ` is in the family.** -/
theorem id_mem_transport_iff {X W : C} (φ : X ⟶ W) (D : Family X) :
    ⟨W, 𝟙 W⟩ ∈ transport φ D ↔ ⟨W, φ⟩ ∈ D := by
  simp [transport, after]

theorem transport_id {X : C} (D : Family X) : transport (𝟙 X) D = D := by
  ext g; simp [transport, after]

theorem transport_comp {X W Z : C} (φ : X ⟶ W) (ψ : W ⟶ Z) (D : Family X) :
    transport (φ ≫ ψ) D = transport ψ (transport φ D) := by
  ext g; simp [transport, after]

theorem transport_mono {X W : C} (φ : X ⟶ W) : Monotone (transport φ) := fun _ _ h _ hg => h hg

section Printed

variable {A B V : Type*}

open Classical in
/-- The rule of the source for the functions `Φ` of the altered chords, carried along `φ` and a
bijection `e` of the chords: an altered chord that comes from the family `D` keeps its function, and
a new one takes the function of the chord below it, read as the chord altered by the identity. -/
noncomputable def extendPrinted {X W : C} (φ : X ⟶ W) (e : A ≃ B) (D : Family X)
    (Φ : (Σ Y : C, X ⟶ Y) → A → V) : (Σ Y : C, W ⟶ Y) → B → V :=
  fun g b => if after φ g ∈ D then Φ (after φ g) (e.symm b) else Φ ⟨X, 𝟙 X⟩ (e.symm b)

/-- When `φ` is in the family, a chord has after `φ` the function that the chord altered by `φ` had,
and not its own. -/
theorem extendPrinted_id {X W : C} (φ : X ⟶ W) (e : A ≃ B) (D : Family X) (hφ : ⟨W, φ⟩ ∈ D)
    (Φ : (Σ Y : C, X ⟶ Y) → A → V) (b : B) :
    extendPrinted φ e D Φ ⟨W, 𝟙 W⟩ b = Φ ⟨W, φ⟩ (e.symm b) := by
  simp [extendPrinted, after, hφ]

/-- **So the rule of the source does not compose**: if `φ` is in the family `D` and gives another
function to the chord `a`, an altered chord `g` that is new at the second step has the function of
`a` altered by `φ` when carried in two steps, and the function of `a` when carried in one. -/
theorem extendPrinted_comp_ne {X W : C} (φ : X ⟶ W) (e : A ≃ B) (D : Family X) (D' : Family W)
    (h : transport φ D ⊆ D') (hφ : ⟨W, φ⟩ ∈ D) (Φ : (Σ Y : C, X ⟶ Y) → A → V) {a : A}
    (ha : Φ ⟨W, φ⟩ a ≠ Φ ⟨X, 𝟙 X⟩ a) {g : Σ Y : C, W ⟶ Y} (hg : g ∉ D') :
    extendPrinted (𝟙 W) (Equiv.refl B) D' (extendPrinted φ e D Φ) g (e a) ≠
      extendPrinted (φ ≫ 𝟙 W) (e.trans (Equiv.refl B)) D Φ g (e a) := by
  have h₁ : after φ g ∉ D := fun hD => hg (h hD)
  have h₂ : after (𝟙 W) g = g := by simp [after]
  have h₃ : after (φ ≫ 𝟙 W) g = after φ g := by simp [after]
  have l : extendPrinted (𝟙 W) (Equiv.refl B) D' (extendPrinted φ e D Φ) g (e a) =
      Φ ⟨W, φ⟩ a := by
    rw [extendPrinted, h₂, ite_eq_right hg, extendPrinted_id φ e D hφ]
    simp
  have r : extendPrinted (φ ≫ 𝟙 W) (e.trans (Equiv.refl B)) D Φ g (e a) = Φ ⟨X, 𝟙 X⟩ a := by
    rw [extendPrinted, h₃, ite_eq_right h₁]
    simp
  rw [l, r]; exact ha

end Printed

/-- The layer of families of alterations. -/
def familyFunctor : C ⥤ Cat.{max u v, max u v} where
  obj X := Cat.of (Family X)
  map φ := (transport_mono φ).functor.toCatHom
  map_id X := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (fun D => transport_id D)
      (fun _ _ _ => Subsingleton.elim (α := (_ : Family _) ⟶ _) _ _)
  map_comp φ ψ := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (fun D => transport_comp φ ψ D)
      (fun _ _ _ => Subsingleton.elim (α := (_ : Family _) ⟶ _) _ _)


/-- Functions of the chords `A` of a key and of their alterations: `base` for the chords, `alt` for
the altered ones; outside the family `D` an altered chord has the function of its chord. -/
structure Functions {X : C} (A : Type w) (D : Family X) where
  core : Type w
  base : A → Set core
  alt : (Σ Y : C, X ⟶ Y) → A → Set core
  adapted : ∀ g, g ∉ D → alt g = base

namespace Functions
variable {X : C} {A : Type w} {D : Family X}

@[ext] structure Hom (F G : Functions A D) where
  fn : F.core → G.core
  base_sub : ∀ a, fn '' F.base a ⊆ G.base a
  alt_sub : ∀ g a, fn '' F.alt g a ⊆ G.alt g a

instance : Category (Functions A D) where
  Hom := Hom
  id F := ⟨id, fun a => by simp, fun g a => by simp⟩
  comp f g := ⟨g.fn ∘ f.fn,
    fun a => by rw [Set.image_comp]; exact (Set.image_mono (f.base_sub a)).trans (g.base_sub a),
    fun h a => by rw [Set.image_comp]; exact (Set.image_mono (f.alt_sub h a)).trans (g.alt_sub h a)⟩

@[ext] theorem hom_ext {F G : Functions A D} {f g : F ⟶ G} (h : f.fn = g.fn) : f = g := Hom.ext h

theorem conj_fn {F F' G G' : Functions A D} (h : F' = F) (k : G = G') (f : F ⟶ G)
    (r : F'.core → G'.core) (hr : HEq r f.fn) : (eqToHom h ≫ f ≫ eqToHom k).fn = r := by
  subst h; subst k
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (eq_of_heq hr).symm

/-- The functions carried along `φ`, a bijection `e` of the chords and an inclusion of families. -/
def push {W : C} {B : Type w} {D' : Family W} (φ : X ⟶ W) (e : A ≃ B)
    (h : transport φ D ⊆ D') : Functions A D ⥤ Functions B D' where
  obj F :=
    { core := F.core
      base := fun b => F.base (e.symm b)
      alt := fun g b => F.alt (after φ g) (e.symm b)
      adapted := fun g hg => by
        funext b
        rw [F.adapted _ fun hD => hg (h hD)] }
  map f := ⟨f.fn, fun b => f.base_sub _, fun g b => f.alt_sub _ _⟩

theorem push_id {φ : X ⟶ X} {e : A ≃ A} (hφ : φ = 𝟙 X) (he : e = Equiv.refl A)
    (h : transport φ D ⊆ D) : push φ e h = 𝟭 (Functions A D) := by
  subst hφ he
  refine CategoryTheory.Functor.ext (fun F => ?_) (fun F G f => ?_)
  · cases F; simp [push, after]
  · apply hom_ext; symm
    refine conj_fn _ _ ((𝟭 (Functions A D)).map f) _ ?_
    exact HEq.refl f.fn

theorem push_comp {W Z : C} {B E : Type w} {D' : Family W} {D'' : Family Z} {φ : X ⟶ W}
    {ψ : W ⟶ Z} {χ : X ⟶ Z} {e : A ≃ B} {e' : B ≃ E} {e'' : A ≃ E} (hχ : χ = φ ≫ ψ)
    (he : e'' = e.trans e') (h : transport φ D ⊆ D') (h' : transport ψ D' ⊆ D'')
    (h'' : transport χ D ⊆ D'') : push χ e'' h'' = push φ e h ⋙ push ψ e' h' := by
  subst hχ he
  refine CategoryTheory.Functor.ext (fun F => ?_) (fun F G f => ?_)
  · cases F; simp [push, after]
  · apply hom_ext; symm
    refine conj_fn _ _ ((push φ e h ⋙ push ψ e' h').map f) _ ?_
    exact HEq.refl f.fn
end Functions

section Tower
variable {T : Type u'} [Category.{v'} T] (p : T ⥤ C) (cov : T ⥤ Core (Type w))

/-- A layer `T` over the scales, with a family of alterations added. -/
abbrev WithFamily := Grothendieck (p ⋙ familyFunctor)

variable {p}

/-- The family of alterations. -/
def WithFamily.family (x : WithFamily p) : Family (p.obj x.base) := x.fiber

/-- The chords of the key. -/
def chordsOf (x : WithFamily p) : Type w := (cov.obj x.base).of

/-- The bijection between the chords that a morphism gives. -/
def chordEquiv {x y : WithFamily p} (f : x ⟶ y) : chordsOf cov x ≃ chordsOf cov y :=
  (cov.map f.base).iso.toEquiv

theorem family_sub {x y : WithFamily p} (f : x ⟶ y) :
    transport (p.map f.base) x.family ⊆ y.family := leOfHom (X := Family (p.obj y.base)) f.fiber

/-- **The layer of harmonic functions is a functor**, with the repaired rule. -/
def functionsFunctor : WithFamily p ⥤ Cat.{w, max u v (w + 1)} where
  obj x := Cat.of (Functions (chordsOf cov x) x.family)
  map f := (Functions.push (p.map f.base) (chordEquiv cov f) (family_sub f)).toCatHom
  map_id x := by
    apply Cat.Hom.ext
    exact Functions.push_id (by simp) (by ext a; simp [chordEquiv]; rfl) (family_sub (𝟙 x))
  map_comp f g := by
    apply Cat.Hom.ext
    exact Functions.push_comp (by simp) (by ext a; simp [chordEquiv]; rfl) (family_sub f)
      (family_sub g) (family_sub (f ≫ g))

/-- The top of the stack. -/
abbrev Vocabulary := Grothendieck (functionsFunctor (p := p) cov)
end Tower
end AlteredChords
