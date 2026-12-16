module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Grothendieck

/-!
# The groupoid of the orbits of an action, and the category of elements above it

For a group `G` acting on a set `M`: the orbits, with the bijections between them that commute with
the action (`OrbitType`), and above each orbit its action category (`actionFunctor`). The
Grothendieck construction puts them together (`Pointed`).

With modes for `M`, and the changes of key and of degree for `G`, this is the bottom of the stack of
D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §5.2 (pp.
35–40): the functor of its §5.2.3 is `actionFunctor`. Two things differ from the source, for the
reason given in `AlteredScales.lean`: the orbits are those of keys and degrees together, and a
morphism keeps the degrees.

* `existsUnique_hom` : between the orbits of two elements that only the identity fixes, exactly one
  morphism takes the first element to the second.

The action category and the category of elements are Mathlib's.
-/

@[expose] public section

open CategoryTheory MulAction

universe u

namespace OrbitTypes

variable (G : Type u) [Group G] (M : Type u) [MulAction G M]

/-- The orbits of an action, as the objects of a groupoid. -/
structure OrbitType where
  orbit : orbitRel.Quotient G M

variable {G M}

/-- The elements of the orbit. -/
abbrev OrbitType.Elem (o : OrbitType G M) : Type u := o.orbit.orbit

/-- A bijection between two orbits that commutes with the action. -/
@[ext] structure OrbitType.Hom (o o' : OrbitType G M) where
  equiv : o.Elem ≃ o'.Elem
  map_smul : ∀ (g : G) (x : o.Elem), equiv (g • x) = g • equiv x

instance : Groupoid (OrbitType G M) where
  Hom := OrbitType.Hom
  id o := ⟨Equiv.refl _, fun _ _ => rfl⟩
  comp f g := ⟨f.equiv.trans g.equiv, fun a x => by simp [f.map_smul, g.map_smul]⟩
  inv f := ⟨f.equiv.symm, fun a x => by rw [Equiv.symm_apply_eq, f.map_smul]; simp⟩
  inv_comp f := OrbitType.Hom.ext (by simp)
  comp_inv f := OrbitType.Hom.ext (by simp)

/-- The map of action categories given by a map that commutes with the action. -/
def OrbitType.Hom.natTrans {o o' : OrbitType G M} (f : o ⟶ o') :
    actionAsFunctor G o.Elem ⟶ actionAsFunctor G o'.Elem where
  app _ := ↾(f.equiv)
  naturality _ _ g := by ext x; exact f.map_smul g x

/-- The layer of keys and modes: each orbit with its action category. -/
def actionFunctor : OrbitType G M ⥤ Cat.{u, u} where
  obj o := Cat.of (ActionCategory G o.Elem)
  map f := (OrbitType.Hom.natTrans f).mapElements.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- All the orbits with a chosen element. -/
abbrev Pointed (G M : Type u) [Group G] [MulAction G M] :=
  Grothendieck (actionFunctor (G := G) (M := M))

/-- The orbit of an element. -/
def OrbitType.of (G : Type u) [Group G] {M : Type u} [MulAction G M] (a : M) : OrbitType G M :=
  ⟨Quotient.mk'' a⟩

def OrbitType.pt (G : Type u) [Group G] {M : Type u} [MulAction G M] (a : M) :
    (OrbitType.of G a).Elem := ⟨a, mem_orbit_self a⟩

/-- An element that only the identity fixes names the elements of its orbit. -/
noncomputable def param {a : M} (ha : ∀ g : G, g • a = a → g = 1) :
    G ≃ (OrbitType.of G a).Elem :=
  Equiv.ofBijective (fun g => g • OrbitType.pt G a) ⟨fun g h e => by
      have e' : g • a = h • a := congrArg Subtype.val e
      have := ha (h⁻¹ * g) (by rw [mul_smul, e', inv_smul_smul])
      exact (inv_mul_eq_one.mp this).symm,
    fun x => by obtain ⟨g, hg⟩ := x.2; exact ⟨g, Subtype.ext hg⟩⟩

/-- **Between the orbits of two elements that only the identity fixes, exactly one morphism takes
the first element to the second.** -/
theorem existsUnique_hom {a b : M} (ha : ∀ g : G, g • a = a → g = 1)
    (hb : ∀ g : G, g • b = b → g = 1) :
    ∃! f : OrbitType.of G a ⟶ OrbitType.of G b,
      OrbitType.Hom.equiv f (OrbitType.pt G a) = OrbitType.pt G b := by
  have key : ∀ g : G, (param ha).symm (g • OrbitType.pt G a) = g := fun g =>
    (param ha).symm_apply_apply g
  have act : ∀ g h : G, param hb (g * h) = g • param hb h := fun g h =>
    mul_smul g h (OrbitType.pt G b)
  refine ⟨⟨(param ha).symm.trans (param hb), fun g x => ?_⟩, ?_, ?_⟩
  · obtain ⟨h, rfl⟩ := (param ha).surjective x
    have : g • param ha h = param ha (g * h) :=
      (mul_smul g h (OrbitType.pt G a)).symm
    rw [this]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact act g h
  · change param hb ((param ha).symm (OrbitType.pt G a)) = _
    have := key 1
    rw [one_smul] at this
    rw [this]; exact one_smul G (OrbitType.pt G b)
  · intro f hf
    apply OrbitType.Hom.ext; ext1 x
    obtain ⟨h, rfl⟩ := (param ha).surjective x
    change f.equiv (h • OrbitType.pt G a) = param hb ((param ha).symm (param ha h))
    rw [f.map_smul, hf, Equiv.symm_apply_apply]; rfl
end OrbitTypes
