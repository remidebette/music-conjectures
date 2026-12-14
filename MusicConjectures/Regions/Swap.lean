module

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import KnownResults.Quiver.TreeOfReps
public import MusicConjectures.Regions.FoldedGraph

/-!
# Steps (i) and (ii) of the swap theorem, in the quiver language, tied to the problem's definitions

An experiment, beside `MusicConjectures.FoldedGraph`, which is not changed.

For a simple graph `G` on `V` and a group `Γ` acting on `V` by automorphisms of `G`:

* `AdjQuiver G`: the vertices of `G` with one arrow `x ⟶ y` for each adjacency (both ways);
* `OrbQuiver G Γ`: the orbits, with one arrow for each orbit of darts of `G` under `Γ`. This is
  Serre's quotient graph `Γ\G` (J.-P. Serre, *Trees*, ch. I, §3.1, p. 25), each edge seen in its
  two orientations. Unlike the folded graph of `MusicConjectures.FoldedGraph` it keeps the
  arrows inside one orbit, as loops, and divides the arrows by `Γ`; neither changes its spanning
  trees;
* `orbProj G Γ : AdjQuiver G ⥤q OrbQuiver G Γ`, a covering when the action is free
  (`orbProj_isCovering`): Mathlib has no quotient of a quiver by an action, so the minimum is
  defined here;
* **the bridge, step (i)** (`isConnectedDomain_treeOfRepsSet`): the vertices of a tree of
  representatives (`Prefunctor.IsCovering.treeOfReps`, lifted from any spanning tree of the
  quotient, an arborescence among the arrows of `Symmetrify (OrbQuiver G Γ)`) form a connected
  fundamental domain in the sense of `MusicConjectures.Periodic.IsConnectedDomain`;
* its converse (`exists_treeOfRepsSet_eq`): every connected fundamental domain is the vertex set
  of a tree of representatives;
* **step (ii)** (`pureSwap_treeOfRepsSet`): re-attaching a leaf of the spanning tree changes
  that vertex set by one swap (`PureSwap`).

Not done here, and needed to recover `allLinked_of_treeLike` or `periodic_main` from this file:
the tree lemma (step (iii)) for arborescences of `Symmetrify (OrbQuiver G Γ)`, or a translation
between them and the spanning trees of `MusicConjectures.LeafExchange` (finite sets of edges of
the folded graph); see
`notes/problems/mo-92966.md`, section "A quiver version (experiment)".
-/

@[expose] public section

namespace MusicConjectures.Periodic

open Quiver Function

universe uV uΓ

variable {V : Type uV} (G : SimpleGraph V) (Γ : Type uΓ) [Group Γ] [MulAction Γ V]

/-- The vertices of `G` as a quiver: one arrow `x ⟶ y` for each adjacency of `x` and `y`. -/
@[nolint unusedArguments]
def AdjQuiver (_ : SimpleGraph V) : Type uV := V

instance : Quiver (AdjQuiver G) := ⟨fun x y : V => PLift (G.Adj x y)⟩

/-- Two darts of `G` are related when one element of `Γ` moves the first onto the second. -/
def dartSetoid : Setoid G.Dart where
  r d d' := ∃ γ : Γ, γ • d.fst = d'.fst ∧ γ • d.snd = d'.snd
  iseqv := by
    refine ⟨fun d => ⟨1, one_smul _ _, one_smul _ _⟩, ?_, ?_⟩
    · rintro d d' ⟨γ, h1, h2⟩
      exact ⟨γ⁻¹, by rw [← h1, inv_smul_smul], by rw [← h2, inv_smul_smul]⟩
    · rintro d d' d'' ⟨γ, h1, h2⟩ ⟨δ, h3, h4⟩
      exact ⟨δ * γ, by rw [mul_smul, h1, h3], by rw [mul_smul, h2, h4]⟩

/-- The orbits of darts: the arrows of the quotient graph. -/
abbrev DartOrb : Type uV := Quotient (dartSetoid G Γ)

/-- The orbits of the two ends of an orbit of darts. -/
def dartOrbEnds : DartOrb G Γ → Orb V Γ × Orb V Γ :=
  Quotient.lift (fun d => (orb Γ d.fst, orb Γ d.snd)) fun d d' ⟨γ, h1, h2⟩ => by
    simp only [Prod.mk.injEq]
    exact ⟨orb_eq_iff'.mpr ⟨γ⁻¹, by rw [← h1, inv_smul_smul]⟩,
      orb_eq_iff'.mpr ⟨γ⁻¹, by rw [← h2, inv_smul_smul]⟩⟩

/-- The quotient graph `Γ\G` as a quiver: the orbits, with one arrow for each orbit of darts. -/
@[nolint unusedArguments]
def OrbQuiver (_ : SimpleGraph V) (Γ : Type uΓ) [Group Γ] [MulAction Γ V] : Type uV := Orb V Γ

instance : Quiver (OrbQuiver G Γ) :=
  ⟨fun o o' => {c : DartOrb G Γ // dartOrbEnds G Γ c = (o, o')}⟩

instance (x y : AdjQuiver G) : Subsingleton (x ⟶ y) := inferInstanceAs (Subsingleton (PLift _))

/-- The projection of `G` onto its quotient graph. -/
def orbProj : AdjQuiver G ⥤q OrbQuiver G Γ where
  obj x := orb Γ x
  map {x y} h := ⟨⟦⟨(x, y), h.down⟩⟧, rfl⟩

variable {G Γ}

/-- An arrow of the quotient leaving `o` is determined by its orbit of darts. -/
theorem OrbQuiver.star_ext {o : OrbQuiver G Γ} {s s' : Star o}
    (h : Subtype.val s.2 = Subtype.val s'.2) : s = s' := by
  obtain ⟨o1, c1, h1⟩ := s
  obtain ⟨o2, c2, h2⟩ := s'
  change c1 = c2 at h
  subst h
  obtain rfl : o1 = o2 := congrArg Prod.snd (h1.symm.trans h2)
  rfl

/-- An arrow of the quotient entering `o` is determined by its orbit of darts. -/
theorem OrbQuiver.costar_ext {o : OrbQuiver G Γ} {s s' : Costar o}
    (h : Subtype.val s.2 = Subtype.val s'.2) : s = s' := by
  obtain ⟨o1, c1, h1⟩ := s
  obtain ⟨o2, c2, h2⟩ := s'
  change c1 = c2 at h
  subst h
  obtain rfl : o1 = o2 := congrArg Prod.fst (h1.symm.trans h2)
  rfl

/-- **The quotient by a free action by automorphisms is a covering.** (Serre, *Trees*, ch. I,
§3.1, p. 25, uses this without a name; Mathlib has no quotient of a quiver by an action.) -/
theorem orbProj_isCovering (hG : ActsByAutomorphisms G Γ)
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1) : (orbProj G Γ).IsCovering := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, h⟩ ⟨y', h'⟩ hs
    have hc := congrArg (fun s : Star ((orbProj G Γ).obj x) => Subtype.val s.2) hs
    obtain ⟨γ, h1, h2⟩ := Quotient.exact hc
    have hy : y = y' := by
      have h1' := h2
      rw [hfree γ _ h1, one_smul] at h1'
      exact h1'
    subst hy
    rw [Subsingleton.elim h h']
  · rintro ⟨o', c, hc⟩
    induction c using Quotient.inductionOn with
    | h d =>
    obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp (congrArg Prod.fst hc).symm
    refine ⟨⟨γ • d.snd, ⟨by rw [← hγ]; exact hG γ _ _ d.adj⟩⟩, OrbQuiver.star_ext ?_⟩
    exact Quotient.sound (s := dartSetoid G Γ) ((dartSetoid G Γ).iseqv.symm ⟨γ, hγ, rfl⟩)
  · rintro ⟨y, h⟩ ⟨y', h'⟩ hs
    have hc := congrArg (fun s : Costar ((orbProj G Γ).obj x) => Subtype.val s.2) hs
    obtain ⟨γ, h1, h2⟩ := Quotient.exact hc
    have hy : y = y' := by
      have h1' := h1
      rw [hfree γ _ h2, one_smul] at h1'
      exact h1'
    subst hy
    rw [Subsingleton.elim h h']
  · rintro ⟨o', c, hc⟩
    induction c using Quotient.inductionOn with
    | h d =>
    obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp (congrArg Prod.snd hc).symm
    refine ⟨⟨γ • d.fst, ⟨by rw [← hγ]; exact hG γ _ _ d.adj⟩⟩, OrbQuiver.costar_ext ?_⟩
    exact Quotient.sound (s := dartSetoid G Γ) ((dartSetoid G Γ).iseqv.symm ⟨γ, rfl, hγ⟩)

/-- An arrow of the symmetrified graph quiver, either way, is an adjacency of `G`. -/
theorem adj_of_symmetrify {x y : Symmetrify (AdjQuiver G)} (e : x ⟶ y) : G.Adj x y := by
  rcases e with h | h
  · exact h.down
  · exact h.down.symm

section TreeOfReps

variable (hG : ActsByAutomorphisms G Γ) (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1)
  (T : WideSubquiver (Symmetrify (OrbQuiver G Γ))) [Arborescence T] (x : V)
  (hx : (orbProj G Γ).obj x = root T)

/-- The representative of each orbit in the tree of representatives lifted from the spanning tree
`T` of the quotient graph, from the vertex `x` over its root. -/
noncomputable def treeOfRepsMap : Orb V Γ → V :=
  ((orbProj_isCovering hG hfree).treeOfReps T x hx).obj

/-- The vertices of a tree of representatives, as a set of vertices of `G`. -/
noncomputable def treeOfRepsSet : Set V :=
  Set.range (treeOfRepsMap hG hfree T x hx)

theorem orb_treeOfRepsMap (o : Orb V Γ) : orb Γ (treeOfRepsMap hG hfree T x hx o) = o :=
  (orbProj_isCovering hG hfree).obj_treeOfReps T x hx o

/-- **The bridge.** The vertices of a tree of representatives, lifted from any spanning tree `T`
of the quotient graph `Γ\G` (an arborescence in its symmetrification) from any vertex `x` over
the root, form a connected fundamental domain of `G` (`IsConnectedDomain`). This is the
direction of step (i) of `MusicConjectures.FoldedGraph` given there by `TreeOfReps.connected`,
here from Serre's lifting (`Prefunctor.IsCovering.treeOfReps`). -/
theorem isConnectedDomain_treeOfRepsSet :
    IsConnectedDomain G Γ (treeOfRepsSet hG hfree T x hx) := by
  set F := (orbProj_isCovering hG hfree).treeOfReps T x hx
  have hs := orb_treeOfRepsMap hG hfree T x hx
  set s := treeOfRepsMap hG hfree T x hx
  refine ⟨fun z => ⟨s (orb Γ z), ⟨⟨_, rfl⟩, orb_eq_iff'.mp (hs _).symm⟩, ?_⟩, ?_⟩
  · rintro d ⟨⟨o, rfl⟩, γ, hγ⟩
    have : o = orb Γ z := by rw [← hγ, orb_smul, hs]
    rw [this]
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨s (root T), ⟨_, rfl⟩⟩, ?_⟩
    rintro ⟨_, ⟨o, rfl⟩⟩
    have key : ∀ (b : T) (p : Path (root T) b),
        (G.induce (treeOfRepsSet hG hfree T x hx)).Reachable ⟨s (root T), ⟨_, rfl⟩⟩
          ⟨s b, ⟨b, rfl⟩⟩ := by
      intro b p
      induction p with
      | nil => rfl
      | cons p e ih =>
        exact ih.trans (SimpleGraph.Adj.reachable
          (SimpleGraph.induce_adj.mpr (adj_of_symmetrify (F.map e))))
    exact key o (@default _ (Arborescence.uniquePath (V := T) o).toInhabited)

/-- **A swap is a leaf exchange, in the quiver language.** Let `T`, `T'` be two spanning trees
of the quotient graph (arborescences in its symmetrification) with the same root, where `b` is
a leaf of `T` and the arrows into every other vertex are the same in both: `T'` re-attaches the
leaf `b`. Then the vertex sets of their trees of representatives from the same base vertex
differ by a swap of one vertex (`PureSwap`): only the representative of `b` moves, to another
vertex of the same orbit. Our observation (step (ii) of `MusicConjectures.FoldedGraph`,
`TreeOfReps.leafEx`), from `Prefunctor.obj_eq_of_leaf`. -/
theorem pureSwap_treeOfRepsSet (T' : WideSubquiver (Symmetrify (OrbQuiver G Γ)))
    [Arborescence T'] (hroot : @Eq (Symmetrify (OrbQuiver G Γ)) (root T) (root T'))
    (b : Symmetrify (OrbQuiver G Γ)) (hb : ∀ {a c} (g : a ⟶ c), g ∈ T a c → a ≠ b)
    (hagree : ∀ a c, c ≠ b → T a c = T' a c) (hx' : (orbProj G Γ).obj x = root T') :
    PureSwap (treeOfRepsSet hG hfree T x hx) (treeOfRepsSet hG hfree T' x hx') := by
  have hcov := orbProj_isCovering hG hfree
  have hs := orb_treeOfRepsMap hG hfree T x hx
  have hs' := orb_treeOfRepsMap hG hfree T' x hx'
  set s := treeOfRepsMap hG hfree T x hx
  set s' := treeOfRepsMap hG hfree T' x hx'
  have heq : ∀ c : Orb V Γ, c ≠ b → s c = s' c :=
    Prefunctor.obj_eq_of_leaf _ (fun u => (hcov.symmetrify.star_bijective u).1) T T' hroot b hb
      hagree (hcov.treeOfReps_comp T x hx) (hcov.treeOfReps_comp T' x hx')
      ((hcov.treeOfReps_obj_root T x hx).trans (hcov.treeOfReps_obj_root T' x hx').symm)
  refine ⟨s b, ⟨b, rfl⟩, s' b, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    by_cases hc : c = b
    · subst hc
      exact Set.mem_insert _ _
    · refine Or.inr ⟨⟨c, heq c hc⟩, fun h => hc ?_⟩
      have := congrArg (orb Γ) (h : s' c = s b)
      rw [hs'] at this
      exact this.trans (hs b)
  · rintro (rfl | ⟨⟨c, rfl⟩, hne⟩)
    · exact ⟨b, rfl⟩
    · refine ⟨c, (heq c fun hc => hne ?_).symm⟩
      subst hc
      rfl

end TreeOfReps

section Converse

/-- The arrows of the quotient graph given by the edges of `G` between the chosen
representatives `rep` of two orbits, in their own orientation. -/
def repArrows (rep : Orb V Γ → V) : WideSubquiver (Symmetrify (OrbQuiver G Γ)) :=
  fun a b => {e | ∃ c : @Quiver.Hom (OrbQuiver G Γ) _ a b, e = Sum.inl c ∧
    ∃ h : G.Adj (rep a) (rep b), c.1 = ⟦⟨(rep a, rep b), h⟩⟧}

theorem inl_heq_inl {a a' b b' : OrbQuiver G Γ} (ha : a = a') (hb : b = b') (c : a ⟶ b)
    (c' : a' ⟶ b') (h : c.1 = c'.1) :
    (Sum.inl c : @Quiver.Hom (Symmetrify (OrbQuiver G Γ)) _ a b) ≍
      (Sum.inl c' : @Quiver.Hom (Symmetrify (OrbQuiver G Γ)) _ a' b') := by
  subst ha hb
  rw [Subtype.ext h]

/-- **The converse of the bridge.** Every connected fundamental domain is the vertex set of a
tree of representatives: of the spanning tree of the quotient graph given by a shortest-path
tree (`Quiver.geodesicSubtree`) of the arrows between its own vertices. This is step (i) of
`MusicConjectures.FoldedGraph` (`exists_treeOfReps`), in the quiver language. -/
theorem exists_treeOfRepsSet_eq (hG : ActsByAutomorphisms G Γ)
    (hfree : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1) {D : Set V} (hD : IsConnectedDomain G Γ D) :
    ∃ (T : WideSubquiver (Symmetrify (OrbQuiver G Γ))) (_ : Arborescence T) (x : V)
      (hx : (orbProj G Γ).obj x = root T), treeOfRepsSet hG hfree T x hx = D := by
  classical
  choose rep hrepD hrepo using hD.1.exists_rep
  have hrep_eq : ∀ d ∈ D, rep (orb Γ d) = d := fun d hd =>
    hD.1.eq_of_orb (hrepD _) hd (hrepo _)
  obtain ⟨⟨x0, hx0⟩⟩ := hD.2.nonempty
  let H := repArrows (G := G) rep
  let r0 : H := orb Γ x0
  -- the arrows between the vertices of `D` connect the quotient graph
  have hwalk : ∀ (u v : D) (w : (G.induce D).Walk u v) (p : Path r0 (show H from orb Γ u.1)),
      Nonempty (Path r0 (show H from orb Γ v.1)) := by
    intro u v w
    induction w with
    | nil => exact fun p => ⟨p⟩
    | @cons u v' v hadj w ih =>
      intro p
      have h' : G.Adj (rep (orb Γ u.1)) (rep (orb Γ v'.1)) := by
        rw [hrep_eq u.1 u.2, hrep_eq v'.1 v'.2]
        exact hadj
      let c : @Quiver.Hom (OrbQuiver G Γ) _ (orb Γ u.1) (orb Γ v'.1) :=
        ⟨⟦⟨(rep (orb Γ u.1), rep (orb Γ v'.1)), h'⟩⟧, by
          change (orb Γ (rep _), orb Γ (rep _)) = _
          rw [hrepo, hrepo]
          rfl⟩
      exact ih (p.cons ⟨Sum.inl c, c, rfl, h', rfl⟩)
  have : Quiver.RootedConnected r0 := ⟨fun b => by
    obtain ⟨w⟩ := hD.2.preconnected ⟨x0, hx0⟩ ⟨rep b, hrepD b⟩
    obtain ⟨p⟩ := hwalk _ _ w Path.nil
    exact ⟨(hrepo b) ▸ p⟩⟩
  let K := Quiver.geodesicSubtree r0
  let _ : Arborescence (H.flatten K) := H.arborescenceFlatten K
  have hroot : (orbProj G Γ).obj x0 = root (H.flatten K) := rfl
  refine ⟨H.flatten K, inferInstance, x0, hroot, ?_⟩
  have hcov := orbProj_isCovering hG hfree
  -- the representatives, with the edges between them, lift the tree
  let R : H.flatten K ⥤q Symmetrify (AdjQuiver G) :=
    { obj := rep
      map := fun {a b} e => Sum.inl ⟨Exists.elim e.2.1 fun _ hc => hc.2.elim fun h _ => h⟩ }
  have hR : R ⋙q (orbProj G Γ).symmetrify = WideSubquiver.incl (H.flatten K) := by
    refine Prefunctor.ext_heq (fun a => hrepo a) fun a b e => ?_
    obtain ⟨e, ⟨c, rfl, h, hc⟩, -⟩ := e
    exact inl_heq_inl (hrepo a) (hrepo b) _ c hc.symm
  have hRF : R = hcov.treeOfReps (H.flatten K) x0 hroot :=
    Prefunctor.eq_of_comp_eq _ (fun u => (hcov.symmetrify.star_bijective u).1)
      (hR.trans (hcov.treeOfReps_comp _ x0 hroot).symm)
      ((hrep_eq x0 hx0).trans (hcov.treeOfReps_obj_root _ x0 hroot).symm)
  have hmap : treeOfRepsMap hG hfree (H.flatten K) x0 hroot = rep :=
    funext fun o => (Prefunctor.congr_obj hRF o).symm
  rw [treeOfRepsSet, hmap]
  ext d
  exact ⟨fun ⟨o, ho⟩ => ho ▸ hrepD o, fun hd => ⟨orb Γ d, hrep_eq d hd⟩⟩

end Converse

end MusicConjectures.Periodic
