module

public import KnownResults.Combinatorics.Graph.Serre.TreeOfReps
public import TauCeti.Combinatorics.Graph.Serre.Tree
import all TauCeti.Combinatorics.Graph.Serre.Basic
import all TauCeti.Combinatorics.Graph.Serre.Quotient

/-!
# Trees of representatives in Serre graphs: the proof

Proof of `TauCeti.SerreGraph.TreeOfRepresentatives`
(`KnownResults.Combinatorics.Graph.Serre.TreeOfReps`): for a group acting without inversions on a
connected Serre graph `Γ`, every spanning tree `T` of the quotient has a tree of representatives.

Source: J.-P. Serre, *Trees* (Springer, 1980), ch. I, §3.1, Proposition 14, p. 25. Serre's proof
takes a maximal lifted subtree (Zorn's
lemma) and extends it by one edge when it does not yet cover the tree. The proof here is a direct
construction instead, without Zorn's lemma: choose a vertex `x₀` of `Γ` and, at each vertex of
`Γ` and each dart of the quotient leaving its orbit, one dart over it from that vertex
(`exists_quotientMap_mapE_eq_of_src_eq`). Lifting the tree path of `T` from the orbit of `x₀` to
each vertex `v` gives a vertex `rep v` over `v`; the lifts of the darts of `T` that point away
from the root, with their reverses, are the darts of the tree of representatives. That each dart
of `T` points away from the root one way or the other, and only one way, is told by the lengths of
the tree paths (`SpanningTree.path_eq_cons_or_path_eq_cons_reverse`). The projection is then a
bijection of this subgraph onto `T` on vertices and on darts, hence an isomorphism (`Hom.toIso`),
and the subgraph is a tree because `T` is one (`Iso.isTree_iff`).

Tau Ceti statements relied on (all in `TauCeti/Combinatorics/Graph/Serre/`): the lifting of darts
with a given source (`Quotient.lean`), the tree paths of a spanning tree and how they end
(`SpanningTree.lean`), morphisms bijective on vertices and darts as isomorphisms (`Iso.lean`) and
the invariance of being a tree under isomorphism (`Tree.lean`). Mathlib and Tau Ceti only.

## Main results

* `TauCeti.SerreGraph.SpanningTree.exists_isTreeOfReps`: a spanning tree of the quotient of a
  connected graph has a tree of representatives.
* `TauCeti.SerreGraph.treeOfRepresentatives`: the statement `TreeOfRepresentatives` holds.
-/

@[expose] public section

universe u v w

namespace TauCeti
namespace SerreGraph

variable {G : Type w} [Group G] {Γ : SerreGraph.{u, v}} {φ : G →* Γ.Aut}
  {hφ : ∀ (g : G) (e : Γ.E), φ g • e ≠ Γ.rev e}

namespace TreeOfReps

/-- A chosen dart of `Γ` from `x` over a dart `y` of the quotient leaving the orbit of `x`. -/
noncomputable def liftDart (x : Γ.V) (y : (Γ.quotient φ hφ).E)
    (h : (Γ.quotient φ hφ).src y = (Γ.quotientMap φ hφ).mapV x) : Γ.E :=
  (exists_quotientMap_mapE_eq_of_src_eq h).choose

theorem src_liftDart (x : Γ.V) (y : (Γ.quotient φ hφ).E)
    (h : (Γ.quotient φ hφ).src y = (Γ.quotientMap φ hφ).mapV x) :
    Γ.src (liftDart x y h) = x :=
  (exists_quotientMap_mapE_eq_of_src_eq h).choose_spec.1

theorem mapE_liftDart (x : Γ.V) (y : (Γ.quotient φ hφ).E)
    (h : (Γ.quotient φ hφ).src y = (Γ.quotientMap φ hφ).mapV x) :
    (Γ.quotientMap φ hφ).mapE (liftDart x y h) = y :=
  (exists_quotientMap_mapE_eq_of_src_eq h).choose_spec.2

/-- The end of the lift from `x₀`, dart by dart with `liftDart`, of a path of the quotient
starting at the orbit of `x₀`; it lies over the end of the path. -/
noncomputable def liftEnd (x₀ : Γ.V) : ∀ {b : (Γ.quotient φ hφ).V},
    Quiver.Path ((Γ.quotientMap φ hφ).mapV x₀) b →
      {x : Γ.V // (Γ.quotientMap φ hφ).mapV x = b}
  | _, .nil => ⟨x₀, rfl⟩
  | _, .cons p f =>
    ⟨Γ.tgt (liftDart (liftEnd x₀ p).1 f.1 (f.2.1.trans (liftEnd x₀ p).2.symm)), by
      rw [← Hom.map_tgt, mapE_liftDart]
      exact f.2.2⟩

variable (x₀ : Γ.V) (T : (Γ.quotient φ hφ).SpanningTree)

/-- The representative of a vertex `v` of the quotient: the end of the lift of the tree path from
the orbit of `x₀` to `v`. -/
noncomputable def rep (v : (Γ.quotient φ hφ).V) : Γ.V :=
  (liftEnd x₀ (T.path ((Γ.quotientMap φ hφ).mapV x₀) v)).1

theorem mapV_rep (v : (Γ.quotient φ hφ).V) : (Γ.quotientMap φ hφ).mapV (rep x₀ T v) = v :=
  (liftEnd x₀ (T.path ((Γ.quotientMap φ hφ).mapV x₀) v)).2

/-- The chosen lift of a dart of the quotient from the representative of its source. -/
noncomputable def up (y : (Γ.quotient φ hφ).E) : Γ.E :=
  liftDart (rep x₀ T ((Γ.quotient φ hφ).src y)) y (mapV_rep x₀ T _).symm

theorem src_up (y : (Γ.quotient φ hφ).E) : Γ.src (up x₀ T y) = rep x₀ T ((Γ.quotient φ hφ).src y) :=
  src_liftDart _ _ _

theorem mapE_up (y : (Γ.quotient φ hφ).E) : (Γ.quotientMap φ hφ).mapE (up x₀ T y) = y :=
  mapE_liftDart _ _ _

/-- A dart of `T` pointing away from the root: the tree path to its target is one longer than the
tree path to its source. -/
def Away (y : (Γ.quotient φ hφ).E) : Prop :=
  y ∈ T.darts ∧ (T.path ((Γ.quotientMap φ hφ).mapV x₀) ((Γ.quotient φ hφ).tgt y)).length =
    (T.path ((Γ.quotientMap φ hφ).mapV x₀) ((Γ.quotient φ hφ).src y)).length + 1

variable {x₀ T}

theorem Away.path_eq {y : (Γ.quotient φ hφ).E} (hy : Away x₀ T y) :
    T.path ((Γ.quotientMap φ hφ).mapV x₀) ((Γ.quotient φ hφ).tgt y) =
      (T.path ((Γ.quotientMap φ hφ).mapV x₀) ((Γ.quotient φ hφ).src y)).cons
        ((Γ.quotient φ hφ).dart y) := by
  rcases T.path_eq_cons_or_path_eq_cons_reverse ((Γ.quotientMap φ hφ).mapV x₀)
    ((Γ.quotient φ hφ).dart y) hy.1 with h | h
  · exact h
  · have h' := congrArg Quiver.Path.length h
    rw [Quiver.Path.length_cons] at h'
    have := hy.2
    omega

theorem Away.tgt_up {y : (Γ.quotient φ hφ).E} (hy : Away x₀ T y) :
    Γ.tgt (up x₀ T y) = rep x₀ T ((Γ.quotient φ hφ).tgt y) := by
  unfold rep
  rw [hy.path_eq]
  rfl

theorem Away.not_rev {y : (Γ.quotient φ hφ).E} (hy : Away x₀ T y) :
    ¬ Away x₀ T ((Γ.quotient φ hφ).rev y) := by
  rintro ⟨-, h⟩
  rw [tgt_rev, src_rev] at h
  have := hy.2
  omega

end TreeOfReps

open TreeOfReps in
/-- **Serre's lifting of trees** (*Trees*, I §3.1, Proposition 14, for spanning trees): a spanning
tree of the quotient of a connected Serre graph by a group acting without inversions has a tree of
representatives. -/
theorem SpanningTree.exists_isTreeOfReps (hΓ : Γ.Connected)
    (T : (Γ.quotient φ hφ).SpanningTree) : ∃ A D, Γ.IsTreeOfReps φ hφ T A D := by
  obtain ⟨⟨x₀⟩, -⟩ := hΓ
  let A : Set Γ.V := Set.range (rep x₀ T)
  let D : Set Γ.E := {e | ∃ y, Away x₀ T y ∧ (e = up x₀ T y ∨ e = Γ.rev (up x₀ T y))}
  have hsrc : ∀ e ∈ D, Γ.src e ∈ A := by
    rintro e ⟨y, hy, rfl | rfl⟩
    · exact ⟨_, (src_up x₀ T y).symm⟩
    · exact ⟨_, by rw [src_rev, hy.tgt_up]⟩
  have hrev : ∀ e ∈ D, Γ.rev e ∈ D := by
    rintro e ⟨y, hy, rfl | rfl⟩
    · exact ⟨y, hy, Or.inr rfl⟩
    · exact ⟨y, hy, Or.inl (Γ.rev_rev _)⟩
  have hmaps : Set.MapsTo (Γ.quotientMap φ hφ).mapE D T.darts := by
    rintro e ⟨y, hy, rfl | rfl⟩
    · rw [mapE_up]; exact hy.1
    · rw [Hom.map_rev, mapE_up]; exact T.rev_mem y hy.1
  have hinjE : Set.InjOn (Γ.quotientMap φ hφ).mapE D := by
    rintro e ⟨y, hy, rfl | rfl⟩ e' ⟨y', hy', rfl | rfl⟩ h <;>
      simp only [Hom.map_rev, mapE_up] at h
    · subst h; rfl
    · subst h; exact absurd hy hy'.not_rev
    · subst h; exact absurd hy' hy.not_rev
    · obtain rfl := (Γ.quotient φ hφ).rev_injective h; rfl
  have hsurjE : Set.SurjOn (Γ.quotientMap φ hφ).mapE D T.darts := by
    intro y hy
    rcases T.path_eq_cons_or_path_eq_cons_reverse ((Γ.quotientMap φ hφ).mapV x₀)
      ((Γ.quotient φ hφ).dart y) hy with h | h
    · exact ⟨up x₀ T y, ⟨y, ⟨hy, by rw [h]; rfl⟩, Or.inl rfl⟩, mapE_up x₀ T y⟩
    · have hy' : Away x₀ T ((Γ.quotient φ hφ).rev y) :=
        ⟨T.rev_mem y hy, by rw [tgt_rev, src_rev, h]; rfl⟩
      exact ⟨Γ.rev (up x₀ T _), ⟨_, hy', Or.inr rfl⟩, by rw [Hom.map_rev, mapE_up, rev_rev]⟩
  have hinjV : Set.InjOn (Γ.quotientMap φ hφ).mapV A := by
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ h
    rw [mapV_rep, mapV_rep] at h
    rw [h]
  -- The projection, from the subgraph onto the tree `T`.
  let f : (Γ.subgraph A D hsrc hrev).Hom ((Γ.quotient φ hφ).restrict T.darts T.rev_mem) :=
    { mapV := fun a => (Γ.quotientMap φ hφ).mapV a.1
      mapE := fun e => ⟨(Γ.quotientMap φ hφ).mapE e.1, hmaps e.2⟩
      map_src := fun e => (Γ.quotientMap φ hφ).map_src e.1
      map_rev := fun e => Subtype.ext ((Γ.quotientMap φ hφ).map_rev e.1) }
  have hV : Function.Bijective f.mapV :=
    ⟨fun a a' h => Subtype.ext (hinjV a.2 a'.2 h),
      fun v => ⟨⟨rep x₀ T v, v, rfl⟩, mapV_rep x₀ T v⟩⟩
  have hE : Function.Bijective f.mapE := by
    refine ⟨fun e e' h => Subtype.ext (hinjE e.2 e'.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨e, he, hey⟩ := hsurjE y.2
    exact ⟨⟨e, he⟩, Subtype.ext hey⟩
  refine ⟨A, D, hsrc, hrev, (Iso.isTree_iff (f.toIso hV hE)).mpr T.isTree,
    ⟨fun _ _ => trivial, hinjV, fun v _ => ⟨rep x₀ T v, ⟨v, rfl⟩, mapV_rep x₀ T v⟩⟩,
    ⟨hmaps, hinjE, hsurjE⟩⟩

/-- **Serre's lifting of trees** (*Trees*, I §3.1, Proposition 14, for spanning trees), the
statement `TreeOfRepresentatives` proved. -/
theorem treeOfRepresentatives : TreeOfRepresentatives.{u, v, w} :=
  fun _ _ _ _ _ hΓ T => T.exists_isTreeOfReps hΓ

end SerreGraph
end TauCeti
