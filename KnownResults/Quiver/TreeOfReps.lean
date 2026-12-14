module

public import Mathlib.Combinatorics.Quiver.Arborescence
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Combinatorics.Quiver.Schreier
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Trees of representatives, in Mathlib's language of quiver coverings

An experiment: Serre's lifting of trees, said for coverings of quivers
(`Prefunctor.IsCovering`, `Mathlib/Combinatorics/Quiver/Covering.lean`) and rooted trees
(`Quiver.Arborescence`, `Mathlib/Combinatorics/Quiver/Arborescence.lean`), so that it could later
sit beside them in Mathlib or Tau Ceti. Nothing from this repository is imported (the rule of
`KnownResults`: Mathlib and Tau Ceti only, `notes/known/README.md`); the proof of the problem
in `MusicConjectures.FoldedGraph` is not changed. `MusicConjectures.Regions.Swap` ties the two
together.

J.-P. Serre, *Trees* (Springer, 1980), ch. I, §3.1, Proposition 14, p. 25: when a group acts without
inversion on a connected graph, every subtree of the quotient lifts to a subtree of the graph; the
lift of a maximal tree is a *tree of representatives*, with one vertex in each orbit (by Proposition
11, §2.3).

Here the quotient map is replaced by any prefunctor `φ : U ⥤q V` that is bijective on the stars
(for instance a covering, `Prefunctor.IsCovering`), and the tree by any arborescence `T` mapped
to `V` by a prefunctor `f`. Then:

* `Prefunctor.liftArborescence`: `f` lifts through `φ`, from any vertex of `U` over the image of
  the root (`liftArborescence_comp`, `liftArborescence_obj_root`);
* `Prefunctor.eq_of_comp_eq`: two lifts that agree at the root are equal (only injectivity on
  the stars is used);
* `Prefunctor.existsUnique_lift`: both together;
* `Quiver.WideSubquiver.arborescenceFlatten`: an arborescence inside a wide subquiver is one of
  the ambient quiver (to use `Quiver.geodesicSubtree` of a part of the arrows);
* `Quiver.SchreierGraph.toCosets_isCovering`, `exists_lift_toCosets`: the Cayley graph of a
  group covers the Schreier graph of the cosets of a subgroup, so a spanning tree of the latter
  lifts from `1` (a Schreier transversal, with its tree);
* `Prefunctor.obj_eq_of_leaf`: two spanning trees that differ only by where one leaf hangs have
  lifts (from one vertex over the root) that differ only at that leaf.

For a spanning tree of `V` (an arborescence `T : WideSubquiver (Symmetrify V)`, the form used in
`Mathlib/GroupTheory/FreeGroup/NielsenSchreier.lean`) and a covering `φ`, the lift is a
**tree of representatives** (`Prefunctor.IsCovering.treeOfReps`): its vertex map is a section of
`φ.obj` (`obj_treeOfReps`). When a group acts on the vertices of `U`, keeping `φ.obj` and simply
transitively on its fibres (the case of a quotient by a free action), the translates of a section
cover each vertex once (`existsUnique_smul_section`): the translates of a tree of
representatives partition the vertices (`IsCovering.existsUnique_smul_treeOfReps`).

**Design note.** In this language the set-theoretic half of Serre's statement ("one vertex in each
orbit") is free: the tree is spanning in `V`, so its lift meets each fibre once by construction.
What carries the content is the path lifting of coverings (`Prefunctor.star` bijective), already
in Mathlib, and the fact that a quotient by a free action is a covering, which Mathlib does not
have (`MusicConjectures.Regions.Swap` proves it for a simple graph).
-/

@[expose] public section

open Function Quiver

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace Prefunctor

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V] (φ : U ⥤q V)

/-- Two prefunctors with the same vertex map and arrow maps equal up to `HEq` are equal. -/
theorem ext_heq {W : Type*} [Quiver W] {F G : W ⥤q V} (h_obj : ∀ X, F.obj X = G.obj X)
    (h_map : ∀ (X Y : W) (e : X ⟶ Y), F.map e ≍ G.map e) : F = G := by
  obtain ⟨Fo, Fm⟩ := F
  obtain ⟨Go, Gm⟩ := G
  obtain rfl : Fo = Go := funext h_obj
  simp only [Prefunctor.mk.injEq, heq_eq_eq, true_and]
  funext X Y e
  exact eq_of_heq (h_map X Y e)

theorem map_cast_heq {u v u' v' : U} (hu : u = u') (hv : v = v') (e : u ⟶ v) :
    φ.map (e.cast hu hv) ≍ φ.map e := by
  subst hu hv
  rfl

section StarLift

variable (hφ : ∀ u, Bijective (φ.star u))

/-- The lift of an arrow of `V` leaving `φ.obj x` to an arrow of `U` leaving `x`, when `φ` is
bijective on stars. -/
noncomputable def starLift (x : U) : Star (φ.obj x) → Star x :=
  (Equiv.ofBijective _ (hφ x)).symm

theorem star_starLift (x : U) (s : Star (φ.obj x)) : φ.star x (φ.starLift hφ x s) = s :=
  (Equiv.ofBijective _ (hφ x)).apply_symm_apply s

theorem obj_starLift_fst (x : U) {w : V} (g : φ.obj x ⟶ w) :
    φ.obj (φ.starLift hφ x ⟨w, g⟩).1 = w :=
  congrArg Sigma.fst (φ.star_starLift hφ x ⟨w, g⟩)

theorem map_starLift_snd (x : U) {w : V} (g : φ.obj x ⟶ w) :
    φ.map (φ.starLift hφ x ⟨w, g⟩).2 ≍ g :=
  (Sigma.mk.inj_iff.mp (φ.star_starLift hφ x ⟨w, g⟩)).2

end StarLift

section Lift

variable {T : Type u₃} [Quiver.{v₃} T] [Arborescence T]

variable (hφ : ∀ u, Bijective (φ.star u)) (f : T ⥤q V) (u : U) (hu : φ.obj u = f.obj (root T))

/-- The lift of the end of a path of `T` from its root: the path is mapped by `f` and lifted
arrow by arrow through `φ`, starting at `u`. -/
noncomputable def liftPathEnd : ∀ {b : T}, Path (root T) b → {x : U // φ.obj x = f.obj b}
  | _, .nil => ⟨u, hu⟩
  | _, .cons p e =>
    ⟨(φ.starLift hφ (liftPathEnd p).1 ⟨_, (f.map e).cast (liftPathEnd p).2.symm rfl⟩).1,
      φ.obj_starLift_fst hφ _ _⟩

theorem liftPathEnd_cons {a b : T} (p : Path (root T) a) (e : a ⟶ b) :
    (φ.liftPathEnd hφ f u hu (p.cons e)).1 =
      (φ.starLift hφ (φ.liftPathEnd hφ f u hu p).1
        ⟨_, (f.map e).cast (φ.liftPathEnd hφ f u hu p).2.symm rfl⟩).1 :=
  rfl

theorem liftPathEnd_default_cons {a b : T} (e : a ⟶ b) :
    (φ.starLift hφ (φ.liftPathEnd hφ f u hu (default : Path (root T) a)).1
        ⟨_, (f.map e).cast (φ.liftPathEnd hφ f u hu (default : Path (root T) a)).2.symm rfl⟩).1 =
      (φ.liftPathEnd hφ f u hu (default : Path (root T) b)).1 := by
  rw [← liftPathEnd_cons, Subsingleton.elim ((default : Path (root T) a).cons e) default]

/-- **Serre's lifting, for coverings of quivers.** A prefunctor `f` from an arborescence `T` to
`V` lifts through `φ` (bijective on stars, e.g. a covering), from any vertex `u` of `U` over the
image of the root: each vertex of `T` goes to the end of the lift of the image of its path from
the root. J.-P. Serre, *Trees*, ch. I, §3.1, Proposition 14, p. 25, there for a quotient by a
group; for any covering and any arborescence it is the standard unique lifting of trees
through coverings (the Lean proof is ours). -/
noncomputable def liftArborescence : T ⥤q U where
  obj b := (φ.liftPathEnd hφ f u hu (default : Path (root T) b)).1
  map {a _} e :=
    Hom.cast rfl (φ.liftPathEnd_default_cons hφ f u hu e)
      (φ.starLift hφ (φ.liftPathEnd hφ f u hu (default : Path (root T) a)).1
        ⟨_, (f.map e).cast (φ.liftPathEnd hφ f u hu (default : Path (root T) a)).2.symm rfl⟩).2

theorem liftArborescence_obj (b : T) :
    (φ.liftArborescence hφ f u hu).obj b =
      (φ.liftPathEnd hφ f u hu (default : Path (root T) b)).1 :=
  rfl

theorem liftArborescence_map {a b : T} (e : a ⟶ b) :
    (φ.liftArborescence hφ f u hu).map e =
      Hom.cast rfl (φ.liftPathEnd_default_cons hφ f u hu e)
        (φ.starLift hφ (φ.liftPathEnd hφ f u hu (default : Path (root T) a)).1
          ⟨_, (f.map e).cast (φ.liftPathEnd hφ f u hu (default : Path (root T) a)).2.symm rfl⟩).2 :=
  rfl

theorem liftArborescence_obj_root : (φ.liftArborescence hφ f u hu).obj (root T) = u := by
  have h : ∀ p : Path (root T) (root T), (φ.liftPathEnd hφ f u hu p).1 = u := fun p => by
    rw [Subsingleton.elim p Path.nil]
    rfl
  exact h _

theorem obj_liftArborescence (b : T) : φ.obj ((φ.liftArborescence hφ f u hu).obj b) = f.obj b :=
  (φ.liftPathEnd hφ f u hu (default : Path (root T) b)).2

/-- The lift lies over `f`. -/
theorem liftArborescence_comp : φ.liftArborescence hφ f u hu ⋙q φ = f := by
  refine ext_heq (φ.obj_liftArborescence hφ f u hu) fun a b e => ?_
  rw [Prefunctor.comp_map, liftArborescence_map]
  exact (φ.map_cast_heq _ _ _).trans ((φ.map_starLift_snd hφ _ _).trans (Hom.cast_heq _ _ _))

/-- **Uniqueness of the lift**: two prefunctors from an arborescence that agree at the root and
agree after `φ` (injective on stars) are equal. -/
theorem eq_of_comp_eq (hφ : ∀ u, Injective (φ.star u)) {F G : T ⥤q U}
    (h : F ⋙q φ = G ⋙q φ) (hr : F.obj (root T) = G.obj (root T)) : F = G := by
  -- one arrow at a time: if the sources agree, the arrows and their targets agree
  have step : ∀ {a b : T} (e : a ⟶ b), F.obj a = G.obj a →
      F.obj b = G.obj b ∧ F.map e ≍ G.map e := by
    intro a b e ha
    have hs : φ.star (G.obj a) ⟨F.obj b, (F.map e).cast ha rfl⟩ =
        φ.star (G.obj a) ⟨G.obj b, G.map e⟩ := by
      simp only [Prefunctor.star_apply, Sigma.mk.inj_iff]
      refine ⟨congrArg (·.obj b) h, ?_⟩
      refine (φ.map_cast_heq _ _ _).trans ?_
      have := Prefunctor.congr_hom h e
      simp only [Prefunctor.comp_map] at this
      rw [← this]
      exact (Quiver.homOfEq_heq _ _ _).symm
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (hφ _ hs)
    exact ⟨h1, (Hom.cast_heq _ _ _).symm.trans h2⟩
  have hobj : ∀ (b : T) (p : Path (root T) b), F.obj b = G.obj b := by
    intro b p
    induction p with
    | nil => exact hr
    | cons p e ih => exact (step e ih).1
  exact ext_heq (fun b => hobj b default) fun a b e => (step e (hobj a default)).2

include hφ hu in
/-- **Serre's lifting with uniqueness**: through a prefunctor bijective on stars, a prefunctor
from an arborescence has exactly one lift from a given vertex over the image of the root. -/
theorem existsUnique_lift :
    ∃! F : T ⥤q U, F ⋙q φ = f ∧ F.obj (root T) = u :=
  ⟨φ.liftArborescence hφ f u hu,
    ⟨φ.liftArborescence_comp hφ f u hu, φ.liftArborescence_obj_root hφ f u hu⟩,
    fun _ ⟨hG, hGr⟩ => φ.eq_of_comp_eq (fun x => (hφ x).1)
      (hG.trans (φ.liftArborescence_comp hφ f u hu).symm)
      (hGr.trans (φ.liftArborescence_obj_root hφ f u hu).symm)⟩

end Lift

end Prefunctor

namespace Quiver

/-- The inclusion of a wide subquiver. -/
@[simps]
def WideSubquiver.incl {V : Type*} [Quiver V] (H : WideSubquiver V) : H ⥤q V where
  obj x := x
  map e := e.1

end Quiver

namespace Prefunctor

/-- **Translates of a section partition the vertices.** If a group acts on `U`, keeping a map
`π : U → V` and simply transitively on its fibres, and `s` is a section of `π`, every vertex of
`U` is `γ • s v` for exactly one pair `(γ, v)`. Serre, *Trees*, ch. I, §3.1, p. 25 (a tree of
representatives meets each orbit once; Proposition 11, §2.3), in the form needed for a free
action. -/
theorem existsUnique_smul_section {U V Γ : Type*} [Group Γ] [MulAction Γ U] (π : U → V)
    (hπ : ∀ (γ : Γ) (x : U), π (γ • x) = π x)
    (htrans : ∀ x y : U, π x = π y → ∃ γ : Γ, γ • x = y)
    (hfree : ∀ (γ : Γ) (x : U), γ • x = x → γ = 1) (s : V → U) (hs : ∀ v, π (s v) = v) (x : U) :
    ∃! p : Γ × V, p.1 • s p.2 = x := by
  obtain ⟨γ, hγ⟩ := htrans (s (π x)) x (hs _)
  refine ⟨(γ, π x), hγ, ?_⟩
  rintro ⟨δ, v⟩ (hδ : δ • s v = x)
  have hv : v = π x := by
    have := congrArg π hδ
    rwa [hπ, hs] at this
  subst hv
  have : (γ⁻¹ * δ) • s (π x) = s (π x) := by
    rw [mul_smul, hδ, inv_smul_eq_iff]
    exact hγ.symm
  have := hfree _ _ this
  rw [inv_mul_eq_one] at this
  rw [this]

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V] {φ : U ⥤q V}

/-- **A tree of representatives**: a spanning tree `T` of `V` (an arborescence among the arrows
of `Symmetrify V`, as in `Mathlib/GroupTheory/FreeGroup/NielsenSchreier.lean`) lifted through a
covering `φ` from a vertex `u` over its root. Its vertex map is a section of `φ.obj`
(`obj_treeOfReps`) and its arrows are arrows of `U`, either way. Serre, *Trees*, ch. I, §3.1,
p. 25. -/
noncomputable def IsCovering.treeOfReps (hφ : φ.IsCovering) (T : WideSubquiver (Symmetrify V))
    [Arborescence T] (u : U) (hu : φ.obj u = root T) : T ⥤q Symmetrify U :=
  φ.symmetrify.liftArborescence hφ.symmetrify.star_bijective (WideSubquiver.incl T) u hu

theorem IsCovering.obj_treeOfReps (hφ : φ.IsCovering) (T : WideSubquiver (Symmetrify V))
    [Arborescence T] (u : U) (hu : φ.obj u = root T) (v : T) :
    φ.obj ((hφ.treeOfReps T u hu).obj v) = v :=
  φ.symmetrify.obj_liftArborescence hφ.symmetrify.star_bijective (WideSubquiver.incl T) u hu v

theorem IsCovering.treeOfReps_obj_root (hφ : φ.IsCovering) (T : WideSubquiver (Symmetrify V))
    [Arborescence T] (u : U) (hu : φ.obj u = root T) :
    (hφ.treeOfReps T u hu).obj (root T) = u :=
  φ.symmetrify.liftArborescence_obj_root hφ.symmetrify.star_bijective (WideSubquiver.incl T) u hu

theorem IsCovering.treeOfReps_comp (hφ : φ.IsCovering) (T : WideSubquiver (Symmetrify V))
    [Arborescence T] (u : U) (hu : φ.obj u = root T) :
    hφ.treeOfReps T u hu ⋙q φ.symmetrify = WideSubquiver.incl T :=
  φ.symmetrify.liftArborescence_comp hφ.symmetrify.star_bijective (WideSubquiver.incl T) u hu

/-- **The translates of a tree of representatives partition the vertices**, for a group acting
on the vertices of `U`, keeping `φ.obj` and simply transitively on its fibres (a regular
covering, e.g. the quotient by a free action). -/
theorem IsCovering.existsUnique_smul_treeOfReps {Γ : Type*} [Group Γ] [MulAction Γ U]
    (hφ : φ.IsCovering) (T : WideSubquiver (Symmetrify V)) [Arborescence T] (u : U)
    (hu : φ.obj u = root T) (hπ : ∀ (γ : Γ) (x : U), φ.obj (γ • x) = φ.obj x)
    (htrans : ∀ x y : U, φ.obj x = φ.obj y → ∃ γ : Γ, γ • x = y)
    (hfree : ∀ (γ : Γ) (x : U), γ • x = x → γ = 1) (x : U) :
    ∃! p : Γ × V, p.1 • (show U from (hφ.treeOfReps T u hu).obj p.2) = x :=
  Prefunctor.existsUnique_smul_section φ.obj hπ htrans hfree _ (hφ.obj_treeOfReps T u hu) x

end Prefunctor

namespace Prefunctor

section Leaf

/-! ### Re-attaching a leaf moves one representative only -/

variable {U : Type u₁} [Quiver.{v₁} U] {W : Type u₂} [Quiver.{v₂} W]

theorem mapPath_heq_of_eq {T : Type*} [Quiver T] {F G : T ⥤q W} (h : F = G) {a b : T}
    (p : Path a b) : F.mapPath p ≍ G.mapPath p := by
  subst h
  rfl

theorem mapPath_cast_heq (ψ : U ⥤q W) {x y x' y' : U} (hx : x = x') (hy : y = y')
    (p : Path x y) : ψ.mapPath (p.cast hx hy) ≍ ψ.mapPath p := by
  subst hx hy
  rw [Path.cast_rfl_rfl]

/-- Two paths from one vertex whose images are the same path end at the same vertex, when `ψ` is
injective on stars (`Prefunctor.pathStar_injective`). -/
theorem eq_of_mapPath_heq (ψ : U ⥤q W) (hψ : ∀ u, Injective (ψ.star u)) {x y y' : U}
    (p : Path x y) (p' : Path x y') (h : ψ.obj y = ψ.obj y') (hp : ψ.mapPath p ≍ ψ.mapPath p') :
    y = y' :=
  congrArg Sigma.fst (ψ.pathStar_injective hψ x
    (show ψ.pathStar x ⟨y, p⟩ = ψ.pathStar x ⟨y', p'⟩ from Sigma.ext h hp))

end Leaf

end Prefunctor

namespace Quiver

variable {W : Type u₂} [Quiver.{v₂} W]

theorem Path.nil_heq_nil {r r' : W} (h : r = r') :
    (Path.nil : Path r r) ≍ (Path.nil : Path r' r') := by
  subst h
  rfl

theorem Path.cons_heq_cons {r r' a c : W} (h : r = r') {p : Path r a} {p' : Path r' a}
    (hp : p ≍ p') (e : a ⟶ c) : p.cons e ≍ p'.cons e := by
  subst h
  cases hp
  rfl

/-- In two wide subquivers `T`, `T'` with the same root, where no arrow of `T` leaves `b` and
the arrows into any vertex other than `b` are the same, a path of `T` to a vertex other than `b`
is also a path of `T'`. -/
theorem WideSubquiver.exists_path_heq (T T' : WideSubquiver W) [Arborescence T] [Arborescence T']
    (hroot : @Eq W (root T) (root T')) (b : W)
    (hb : ∀ {a c : W} (g : a ⟶ c), g ∈ T a c → a ≠ b)
    (hagree : ∀ a c : W, c ≠ b → T a c = T' a c) {c : T} (p : Path (root T) c) (hc : c ≠ b) :
    ∃ p' : Path (root T') c,
      (WideSubquiver.incl T).mapPath p ≍ (WideSubquiver.incl T').mapPath p' := by
  induction p with
  | nil =>
    refine ⟨(Path.nil : Path (root T') (root T')).cast rfl hroot.symm, ?_⟩
    exact (Path.nil_heq_nil hroot).trans
      (Prefunctor.mapPath_cast_heq (WideSubquiver.incl T') (x := root T') rfl hroot.symm
        Path.nil).symm
  | @cons a c p e ih =>
    obtain ⟨p', hp'⟩ := ih (hb e.1 e.2)
    refine ⟨p'.cons ⟨e.1, hagree a c hc ▸ e.2⟩, ?_⟩
    exact Path.cons_heq_cons hroot hp' e.1

end Quiver

namespace Prefunctor

/-- **Re-attaching a leaf moves its representative only.** Let `T`, `T'` be two arborescences
among the arrows of `W` with the same root, where `b` is a leaf of `T` (no arrow of `T` leaves
it) and the arrows into every other vertex are the same in both. Lifts `F`, `F'` of them through
`ψ` (injective on stars), from one vertex over the root, agree at every vertex other than `b`.
With `MusicConjectures.Regions.Swap`, this is "a swap is a leaf exchange" in this language. -/
theorem obj_eq_of_leaf {U : Type u₁} [Quiver.{v₁} U] {W : Type u₂} [Quiver.{v₂} W]
    (ψ : U ⥤q W) (hψ : ∀ u, Injective (ψ.star u))
    (T T' : WideSubquiver W) [Arborescence T] [Arborescence T']
    (hroot : @Eq W (root T) (root T')) (b : W)
    (hb : ∀ {a c : W} (g : a ⟶ c), g ∈ T a c → a ≠ b)
    (hagree : ∀ a c : W, c ≠ b → T a c = T' a c)
    {F : T ⥤q U} {F' : T' ⥤q U} (hF : F ⋙q ψ = WideSubquiver.incl T)
    (hF' : F' ⋙q ψ = WideSubquiver.incl T') (hr : F.obj (root T) = F'.obj (root T'))
    (c : W) (hc : c ≠ b) : F.obj c = F'.obj c := by
  let p : Path (root T) c := @default _ (Arborescence.uniquePath (V := T) c).toInhabited
  obtain ⟨p', hp'⟩ := WideSubquiver.exists_path_heq T T' hroot b hb hagree p hc
  refine ψ.eq_of_mapPath_heq hψ (F.mapPath p)
    ((F'.mapPath p').cast hr.symm rfl)
    ((congrArg (·.obj c) hF).trans (congrArg (·.obj c) hF').symm) ?_
  refine HEq.trans ?_ (ψ.mapPath_cast_heq _ _ _).symm
  exact (heq_of_eq (Prefunctor.mapPath_comp_apply (F := F) (G := ψ) _).symm).trans
    ((mapPath_heq_of_eq hF _).trans (hp'.trans ((mapPath_heq_of_eq hF' _).symm.trans
      (heq_of_eq (Prefunctor.mapPath_comp_apply (F := F') (G := ψ) p')))))

end Prefunctor

namespace Quiver

/-! ### Wide subquivers of wide subquivers -/

variable {W : Type u₂} [Quiver.{v₂} W]

/-- A wide subquiver `K` of a wide subquiver `H` of `W`, seen as a wide subquiver of `W`. -/
def WideSubquiver.flatten (H : WideSubquiver W) (K : WideSubquiver H) : WideSubquiver W :=
  fun a b => {e | ∃ he : e ∈ H a b, (⟨e, he⟩ : { f // f ∈ H a b }) ∈ K a b}

/-- The arrows of `K` as arrows of `H.flatten K`. -/
def WideSubquiver.toFlatten (H : WideSubquiver W) (K : WideSubquiver H) :
    K ⥤q H.flatten K where
  obj x := x
  map e := ⟨e.1.1, e.1.2, e.2⟩

/-- The arrows of `H.flatten K` as arrows of `K`. -/
def WideSubquiver.ofFlatten (H : WideSubquiver W) (K : WideSubquiver H) :
    H.flatten K ⥤q K where
  obj x := x
  map e := ⟨⟨e.1, e.2.1⟩, e.2.2⟩

theorem WideSubquiver.toFlatten_mapPath_ofFlatten (H : WideSubquiver W) (K : WideSubquiver H)
    {a b : H.flatten K} (p : Path a b) :
    (H.toFlatten K).mapPath ((H.ofFlatten K).mapPath p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [Prefunctor.mapPath_cons, ih]
    rfl

/-- An arborescence `K` inside a wide subquiver `H` is an arborescence of `W`'s arrows.
(Mathlib has `geodesicArborescence` for a wide subquiver of a quiver; this moves it one level
down.) -/
@[instance_reducible]
noncomputable def WideSubquiver.arborescenceFlatten (H : WideSubquiver W) (K : WideSubquiver H)
    [Arborescence K] : Arborescence (H.flatten K) where
  root := (root K : W)
  uniquePath b :=
    { default := (H.toFlatten K).mapPath (Arborescence.uniquePath (V := K) b).default
      uniq := fun p => by
        rw [← H.toFlatten_mapPath_ofFlatten K p]
        exact congrArg _ ((Arborescence.uniquePath (V := K) b).uniq _) }

end Quiver

namespace Quiver.SchreierGraph

/-! ### Cayley graph over Schreier graph: Schreier transversals

`Quiver.SchreierGraph` and `labelling_isCovering` are in Mathlib (`Mathlib/Combinatorics/Quiver/
Schreier.lean`, from Mathlib PR #36320, the first part of #35467). The graph of a group `M`
acting on itself is its Cayley graph, and the graph of `M` acting on `M ⧸ H` the Schreier graph
of the cosets of `H`. -/

variable {M : Type*} [Group M] {S : Type*} (ι : S → M) (H : Subgroup M)

/-- The projection of the Cayley graph of `M` onto the Schreier graph of its cosets modulo
`H`: a vertex goes to its coset, an arrow keeps its label. -/
def toCosets : SchreierGraph M ι ⥤q SchreierGraph (M ⧸ H) ι where
  obj x := ⟨(x.toVertex : M ⧸ H)⟩
  map {x y} e := ⟨e.1, by
    obtain ⟨s, hs⟩ := e
    refine SchreierGraph.ext ?_
    change ι s • (x.toVertex : M ⧸ H) = (y.toVertex : M ⧸ H)
    rw [← hs]
    rfl⟩

theorem toCosets_comp_labelling : toCosets ι H ⋙q labelling (M ⧸ H) ι = labelling M ι :=
  rfl

/-- The projection of the Cayley graph onto a Schreier graph of cosets is a covering. -/
theorem toCosets_isCovering : (toCosets ι H).IsCovering :=
  Prefunctor.IsCovering.of_comp_right _ _ (labelling_isCovering ι)
    ((toCosets_comp_labelling ι H).symm ▸ labelling_isCovering ι)

/-- **Schreier transversals with their trees.** A spanning tree of the Schreier graph of the
cosets of `H` (an arborescence among the arrows of its symmetrification), rooted at the coset of
`1`, lifts to the Cayley graph of `M` from `1`: the lift picks one element in each coset
(`Prefunctor.IsCovering.obj_treeOfReps`) and joins them to `1` by the lifted arrows. -/
theorem exists_lift_toCosets (T : WideSubquiver (Symmetrify (SchreierGraph (M ⧸ H) ι)))
    [Arborescence T] (hT : (toCosets ι H).obj ⟨1⟩ = root T) :
    ∃ F : T ⥤q Symmetrify (SchreierGraph M ι),
      F ⋙q (toCosets ι H).symmetrify = WideSubquiver.incl T ∧ F.obj (root T) = ⟨1⟩ :=
  ⟨(toCosets_isCovering ι H).treeOfReps T ⟨1⟩ hT,
    (toCosets_isCovering ι H).treeOfReps_comp T ⟨1⟩ hT,
    (toCosets_isCovering ι H).treeOfReps_obj_root T ⟨1⟩ hT⟩

end Quiver.SchreierGraph
