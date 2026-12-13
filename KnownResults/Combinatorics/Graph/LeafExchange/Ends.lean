module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card

/-!
# Spanning trees of a multigraph with no cut vertex, linked by leaf exchanges (Lovász)

Moved here from `MusicConjectures/LeafExchange.lean`, with Mathlib as its only dependency; its
namespace `MusicConjectures.LeafExchange` is kept for the repository's other files that use it.
The same theorem for Mathlib's `Graph` is proved from this one in
`KnownResults.Combinatorics.Graph.LeafExchange.Lovasz` (`Graph.lovaszLeafExchange`).

A finite multigraph is given by its vertices `W` (a finite type), its edges `E` (any type) and
the two ends of each edge, `ends : E → Sym2 W`; several edges may have the same ends, and no edge
is a loop (`Loopless`). The folded graph of a periodic graph is such a multigraph
(`MusicConjectures.FoldedGraph`).

Connectivity is said by closed sets, with no walks: `X` is closed after removing `S` when every
edge leaving `X` ends in `X ∪ S` (`Closed`), and removing `S` leaves the graph connected when
no closed set is a proper nonempty piece of what remains (`SepFree`). `TwoConn` asks it for
`S` empty and for every single vertex: the graph is connected and has no cut vertex. The same
notions on a part `A` of the vertices, with the edges inside `A` only: `SpansOn`, `IsSTreeOn`,
`SepFreeIn`, `TwoConnOn`.

A spanning tree (`IsSTree`) is a finite set of edges that crosses every proper nonempty set of
vertices (`Spans`) and has one edge less than there are vertices. A leaf exchange (`LeafEx`)
takes the only tree edge at a vertex `y` off and puts another edge at `y` on.

**Main result** (`leafEx_linked_rooted`): in a multigraph with no cut vertex and a chosen vertex
`a`, any two spanning trees are linked by leaf exchanges at leaves other than `a`. This is
Theorem 2 of L. Lovász, "A homology theory for spanning trees of a graph", Acta Math. Acad. Sci.
Hungar. 30 (1977), pp. 241-251 (statement p. 241, proof in §2, p. 243, for arborescences of a
directed graph). There two trees are *neighbouring* when they
share a subtree on all vertices but one that holds `a`, that is, when they differ by a leaf
exchange at a leaf other than `a`. His proof, formalised here on a part `A` of the vertices and
with parallel edges allowed (`linked_of_subtree`): let `B` be a subtree holding `a` that both
trees contain, and induct on the number of vertices outside it. Each tree has an edge from `B`
to a new vertex, `e` to `v` and `e'` to `v'`. If `v ≠ v'`, a third tree holds `B`, `e` and `e'`
(`exists_tree_two`) and shares a larger subtree with each. If `v = v'`, either `v` is the last
vertex left and the two trees differ by one leaf exchange at `v`, or, `v` not being a cut
vertex, an edge `f` joins `B` to another new vertex, and the trees through `B + e + f` and
`B + e' + f` make the chain.

Corollaries: `leafEx_linked` (no chosen vertex; for multigraphs, the case `k = n − 1` of Li
Xueliang, V. Neumann-Lara and E. Rivera-Campo, Ars Combin. 75 (2005), pp. 257-265, proved there
through greedoids), and `linked_of_twoConnOn`, the form on a part used by
`MusicConjectures.TreeLike`.

Facts of spanning trees, proved here on the multigraph itself (section `Trees`): edges that
connect all vertices hold a spanning tree (`exists_isSTree_subset`), so they are at least one
less than the vertices (`card_le_of_spans`; on a part, `card_le_of_spansOn`), and a leaf exchange
with no loop keeps a spanning tree (`IsSTree.of_leafEx`). `MusicConjectures.MultigraphBridge`
first took these from PaperLib; its names for them now point here.

Mathlib result relied on: `SimpleGraph.Walk.exists_boundary_dart`.
-/

@[expose] public section

namespace MusicConjectures.LeafExchange

universe u v


section Defs

variable {W : Type u} {E : Type v} (ends : E → Sym2 W)

/-- No edge is a loop. -/
def Loopless : Prop :=
  ∀ f, ¬ (ends f).IsDiag

/-- `X` is closed after removing `S`: every edge leaving a vertex of `X` ends in `X` or `S`. -/
def Closed (S X : Set W) : Prop :=
  ∀ f a b, ends f = s(a, b) → a ∈ X → b ∈ X ∨ b ∈ S

/-- Removing `S` leaves the multigraph connected: no closed set is a proper nonempty piece of
what remains. -/
def SepFree (S : Set W) : Prop :=
  ∀ X : Set W, Disjoint X S → X.Nonempty → (X ∪ S)ᶜ.Nonempty → ¬ Closed ends S X

/-- Connected, and no vertex is a cut vertex. -/
def TwoConn : Prop :=
  SepFree ends ∅ ∧ ∀ v, SepFree ends {v}

/-- The edge `f` leaves the set `X`. -/
def Crosses (X : Set W) (f : E) : Prop :=
  ∃ a b, ends f = s(a, b) ∧ a ∈ X ∧ b ∉ X

/-- The edges `T` cross every proper nonempty set of vertices: they connect all vertices. -/
def Spans (T : Set E) : Prop :=
  ∀ X : Set W, X.Nonempty → Xᶜ.Nonempty → ∃ f ∈ T, Crosses ends X f

/-- A spanning tree: connecting, with one edge less than there are vertices. -/
def IsSTree [Fintype W] (T : Finset E) : Prop :=
  Spans ends (T : Set E) ∧ T.card + 1 = Fintype.card W

/-- `g` is the only edge of `T` at `y`. -/
def IsLeaf (T : Finset E) (y : W) (g : E) : Prop :=
  g ∈ T ∧ y ∈ ends g ∧ ∀ h ∈ T, y ∈ ends h → h = g

/-- A leaf exchange: the only edge of `T` at `y` is replaced by another edge at `y`. -/
def LeafEx [DecidableEq E] (T T' : Finset E) : Prop :=
  ∃ y g f, IsLeaf ends T y g ∧ y ∈ ends f ∧ T' = insert f (T.erase g)

/-- A leaf exchange whose leaf lies in `Y`. With `Y = {c}ᶜ` the vertex `c` is never the leaf
moved: what a piece of a larger graph glued at `c` needs (`MusicConjectures.TreeLike`). -/
def LeafExIn [DecidableEq E] (Y : Set W) (T T' : Finset E) : Prop :=
  ∃ y ∈ Y, ∃ g f, IsLeaf ends T y g ∧ y ∈ ends f ∧ T' = insert f (T.erase g)

/-- The simple graph of the edges `T`. -/
def sg (T : Set E) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (ends '' T)


/-- Both ends of `f` lie in `A`. -/
def Inside (A : Set W) (f : E) : Prop :=
  ∀ v ∈ ends f, v ∈ A

/-- The edges `T` connect the vertices of `A`: they cross every proper nonempty part of `A`. -/
def SpansOn (A : Set W) (T : Set E) : Prop :=
  ∀ X ⊆ A, X.Nonempty → (A \ X).Nonempty → ∃ f ∈ T, Crosses ends X f

/-- A spanning tree of the vertices `A`, with edges inside `A` (for `A` holding the chosen
vertex, one of Lovász's subtrees). -/
def IsSTreeOn (A : Finset W) (T : Finset E) : Prop :=
  (∀ f ∈ T, Inside ends (A : Set W) f) ∧ SpansOn ends (A : Set W) (T : Set E) ∧
    T.card + 1 = A.card

/-- Removing `S` from `A` leaves the rest of `A` connected by the edges inside `A`. -/
def SepFreeIn (A S : Set W) : Prop :=
  ∀ X ⊆ A, Disjoint X S → X.Nonempty → (A \ (X ∪ S)).Nonempty → ¬ Closed ends (S ∪ Aᶜ) X

/-- The part `A` is connected and has no cut vertex. -/
def TwoConnOn (A : Set W) : Prop :=
  SepFreeIn ends A ∅ ∧ ∀ v ∈ A, SepFreeIn ends A {v}

/-- Any two spanning trees of `A` are linked by leaf exchanges with leaves in `Y`. -/
def Linked [DecidableEq E] (A : Finset W) (Y : Set W) : Prop :=
  ∀ T T', IsSTreeOn ends A T → IsSTreeOn ends A T' →
    Relation.ReflTransGen (LeafExIn ends Y) T T'


end Defs

section Basic

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

theorem crosses_compl {X : Set W} {f : E} : Crosses ends Xᶜ f ↔ Crosses ends X f := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    exact ⟨b, a, by rw [h, Sym2.eq_swap], by simpa using hb, ha⟩
  · rintro ⟨a, b, h, ha, hb⟩
    exact ⟨b, a, by rw [h, Sym2.eq_swap], hb, by simpa using ha⟩

/-- The two ends of a loopless edge, named. -/
theorem exists_ends (hl : Loopless ends) (f : E) : ∃ a b, a ≠ b ∧ ends f = s(a, b) := by
  obtain ⟨⟨a, b⟩, h⟩ := Quot.exists_rep (ends f)
  refine ⟨a, b, fun hab => hl f ?_, h.symm⟩
  rw [← h, hab]
  exact Sym2.mk_isDiag_iff.mpr rfl

/-- An edge at `y` has another end. -/
theorem exists_other (hl : Loopless ends) {f : E} {y : W} (h : y ∈ ends f) :
    ∃ b, b ≠ y ∧ ends f = s(y, b) := by
  obtain ⟨a, b, hab, he⟩ := exists_ends hl f
  rw [he, Sym2.mem_iff] at h
  rcases h with rfl | rfl
  · exact ⟨b, hab.symm, he⟩
  · exact ⟨a, hab, by rw [he, Sym2.eq_swap]⟩

theorem Spans.mono {S T : Set E} (h : Spans ends S) (hST : S ⊆ T) : Spans ends T := by
  intro X h1 h2
  obtain ⟨f, hf, hc⟩ := h X h1 h2
  exact ⟨f, hST hf, hc⟩

/-- Edges that connect all vertices leave no closed piece. -/
theorem Spans.sepFree {T : Set E} (h : Spans ends T) : SepFree ends ∅ := by
  intro X _ h1 h2 hc
  obtain ⟨f, -, a, b, hf, ha, hb⟩ := h X h1 (by simpa using h2)
  rcases hc f a b hf ha with h | h
  · exact hb h
  · exact h

theorem Closed.mono {S S' X : Set W} (h : Closed ends S X) (hS : S ⊆ S') : Closed ends S' X :=
  fun f a b hf ha => (h f a b hf ha).imp_right (fun hb => hS hb)

/-- The rest of a closed set is closed. -/
theorem Closed.compl {S X : Set W} (h : Closed ends S X) : Closed ends S (X ∪ S)ᶜ := by
  intro f a b hf ha
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at ha ⊢
  by_cases hbS : b ∈ S
  · exact Or.inr hbS
  by_cases hbX : b ∈ X
  · rcases h f b a (by rw [hf, Sym2.eq_swap]) hbX with h' | h'
    · exact absurd h' ha.1
    · exact absurd h' ha.2
  · exact Or.inl ⟨hbX, hbS⟩

/-- Edges that connect all vertices make a connected simple graph. -/
theorem connected_of_spans [Nonempty W] {T : Set E} (h : Spans ends T) :
    (sg ends T).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨a⟩ := ‹Nonempty W›
  refine ⟨a, fun b => ?_⟩
  by_contra hb
  obtain ⟨f, hf, x, y, hxy, hx, hy⟩ :=
    h {x | (sg ends T).Reachable a x} ⟨a, SimpleGraph.Reachable.refl _⟩ ⟨b, hb⟩
  apply hy
  refine SimpleGraph.Reachable.trans hx (SimpleGraph.Adj.reachable ?_)
  rw [sg, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨f, hf, hxy⟩, fun e => hy (e ▸ hx)⟩

/-- In a connected simple graph, an edge leaves every proper nonempty set. -/
theorem exists_adj_of_connected {H : SimpleGraph W} (hH : H.Connected) {X : Set W}
    (h1 : X.Nonempty) (h2 : Xᶜ.Nonempty) : ∃ a ∈ X, ∃ b ∉ X, H.Adj a b := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨p⟩ := hH.preconnected a b
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart X ha hb
  exact ⟨d.fst, hd1, d.snd, hd2, d.adj⟩

variable [Fintype W]

end Basic


section Exchange

variable {W : Type u} {E : Type v} {ends : E → Sym2 W} [DecidableEq E]

theorem LeafEx.leafExIn {T T' : Finset E} (h : LeafEx ends T T') :
    LeafExIn ends Set.univ T T' := by
  obtain ⟨y, h⟩ := h
  exact ⟨y, trivial, h⟩

theorem LeafExIn.leafEx {Y : Set W} {T T' : Finset E} (h : LeafExIn ends Y T T') :
    LeafEx ends T T' := by
  obtain ⟨y, -, g, f, h⟩ := h
  exact ⟨y, g, f, h⟩

theorem LeafExIn.mono {Y Y' : Set W} (hY : Y ⊆ Y') {T T' : Finset E} (h : LeafExIn ends Y T T') :
    LeafExIn ends Y' T T' := by
  obtain ⟨y, hy, h⟩ := h
  exact ⟨y, hY hy, h⟩

end Exchange

section Rooted

/-! ### Lovász's rooted lemma, on a part of the multigraph -/

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

theorem Linked.mono [DecidableEq E] {A : Finset W} {Y Y' : Set W} (h : Linked ends A Y)
    (hY : Y ⊆ Y') : Linked ends A Y' := fun T T' hT hT' =>
  Relation.ReflTransGen.lift id (fun _ _ h => LeafExIn.mono hY h) _ _ (h T T' hT hT')

/-- When removing `Z` leaves `A` connected, an edge inside `A` leaves any proper part `S` of
`A` away from `Z` towards a vertex not in `Z`. -/
theorem SepFreeIn.exists_edge {A S : Finset W} {Z : Set W} (h : SepFreeIn ends (A : Set W) Z)
    (hSA : S ⊆ A) (hd : ∀ z ∈ S, z ∉ Z) (hn : S.Nonempty) (hr : ∃ w ∈ A, w ∉ S ∧ w ∉ Z) :
    ∃ f x y, ends f = s(x, y) ∧ x ∈ S ∧ y ∈ A ∧ y ∉ S ∧ y ∉ Z := by
  by_contra hno
  obtain ⟨w, hwA, hwS, hwZ⟩ := hr
  refine h (S : Set W) (Finset.coe_subset.mpr hSA)
    (Set.disjoint_left.mpr fun z hz => hd z (Finset.mem_coe.mp hz)) (Finset.coe_nonempty.mpr hn)
    ⟨w, Finset.mem_coe.mpr hwA, fun h' => h'.elim (fun h'' => hwS (Finset.mem_coe.mp h'')) hwZ⟩
    fun f a b hf ha => ?_
  by_cases hbS : b ∈ S
  · exact Or.inl (Finset.mem_coe.mpr hbS)
  by_cases hbZ : b ∈ Z
  · exact Or.inr (Or.inl hbZ)
  by_cases hbA : b ∈ A
  · exact absurd ⟨f, a, b, hf, Finset.mem_coe.mp ha, hbA, hbS, hbZ⟩ hno
  · exact Or.inr (Or.inr fun h' => hbA (Finset.mem_coe.mp h'))

variable [DecidableEq W] [DecidableEq E]

/-- A subtree grows by an edge to a new vertex. -/
theorem IsSTreeOn.grow {S : Finset W} {B : Finset E} (h : IsSTreeOn ends S B) {f : E} {x y : W}
    (hf : ends f = s(x, y)) (hx : x ∈ S) (hy : y ∉ S) :
    IsSTreeOn ends (insert y S) (insert f B) := by
  have hyf : y ∈ ends f := by rw [hf]; exact Sym2.mem_mk_right _ _
  have hfB : f ∉ B := fun hm => hy (Finset.mem_coe.mp (h.1 f hm y hyf))
  have hm : ∀ t, t ∈ ((insert y S : Finset W) : Set W) ↔ t = y ∨ t ∈ S := fun t => by simp
  refine ⟨?_, ?_, ?_⟩
  · intro k hk t ht
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hf, Sym2.mem_iff] at ht
      rcases ht with rfl | rfl
      · exact (hm t).mpr (Or.inr hx)
      · exact (hm t).mpr (Or.inl rfl)
    · exact (hm t).mpr (Or.inr (Finset.mem_coe.mp (h.1 k hk t ht)))
  · intro X hX h1 h2
    have hin : ∀ k ∈ (B : Set E), k ∈ ((insert f B : Finset E) : Set E) := fun k hk =>
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hk))
    have hfin : f ∈ ((insert f B : Finset E) : Set E) :=
      Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    by_cases hyX : y ∈ X
    · by_cases hxX : x ∈ X
      · obtain ⟨z, hz, hzX⟩ := h2
        have hzS : z ∈ S := ((hm z).mp hz).resolve_left fun e => hzX (e ▸ hyX)
        obtain ⟨k, hk, a, b, hab, ha, hb⟩ := h.2.1 (X \ {y})
          (fun t ht => Finset.mem_coe.mpr (((hm t).mp (hX ht.1)).resolve_left ht.2))
          ⟨x, hxX, fun e => hy (e ▸ hx)⟩ ⟨z, Finset.mem_coe.mpr hzS, fun ht => hzX ht.1⟩
        have hbS : b ∈ S := Finset.mem_coe.mp (h.1 k (Finset.mem_coe.mp hk) b
          (by rw [hab]; exact Sym2.mem_mk_right _ _))
        exact ⟨k, hin k hk, a, b, hab, ha.1, fun hbX => hb ⟨hbX, fun e => hy (e ▸ hbS)⟩⟩
      · exact ⟨f, hfin, y, x, by rw [hf, Sym2.eq_swap], hyX, hxX⟩
    · have hXS : X ⊆ (S : Set W) := fun t ht =>
        Finset.mem_coe.mpr (((hm t).mp (hX ht)).resolve_left fun e => hyX (e ▸ ht))
      by_cases hSX : ((S : Set W) \ X).Nonempty
      · obtain ⟨k, hk, hc⟩ := h.2.1 X hXS h1 hSX
        exact ⟨k, hin k hk, hc⟩
      · have hxX : x ∈ X := by
          by_contra hxX
          exact hSX ⟨x, Finset.mem_coe.mpr hx, hxX⟩
        exact ⟨f, hfin, x, y, hf, hxX, hyX⟩
  · rw [Finset.card_insert_of_notMem hfB, Finset.card_insert_of_notMem hy, ← h.2.2]

omit [DecidableEq W] [DecidableEq E] in
/-- Two spanning trees of `A`, one inside the other, are equal. -/
theorem IsSTreeOn.eq_of_subset {A : Finset W} {B T : Finset E} (hB : IsSTreeOn ends A B)
    (hT : IsSTreeOn ends A T) (h : B ⊆ T) : B = T :=
  Finset.eq_of_subset_of_card_le h (by have := hB.2.2; have := hT.2.2; omega)

omit [DecidableEq E] in
/-- A spanning tree of `A` has an edge from any proper part `S` to the rest of `A`. -/
theorem IsSTreeOn.exists_out {A S : Finset W} {T : Finset E} (hT : IsSTreeOn ends A T)
    (hSA : S ⊆ A) (hSn : S.Nonempty) (hr : (A \ S).Nonempty) :
    ∃ e ∈ T, ∃ x y, ends e = s(x, y) ∧ x ∈ S ∧ y ∈ A ∧ y ∉ S := by
  obtain ⟨e, he, x, y, hxy, hx, hy⟩ := hT.2.1 (S : Set W) (Finset.coe_subset.mpr hSA)
    (Finset.coe_nonempty.mpr hSn) (by rw [← Finset.coe_sdiff]; exact Finset.coe_nonempty.mpr hr)
  exact ⟨e, Finset.mem_coe.mp he, x, y, hxy, hx,
    Finset.mem_coe.mp (hT.1 e (Finset.mem_coe.mp he) y (by rw [hxy]; exact Sym2.mem_mk_right _ _)),
    fun h => hy (Finset.mem_coe.mpr h)⟩

omit [DecidableEq E] in
theorem card_sdiff_insert {A S : Finset W} {v : W} (hv : v ∈ A) (hvS : v ∉ S) :
    (A \ insert v S).card + 1 = (A \ S).card := by
  rw [Finset.sdiff_insert, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)]

/-- A subtree of a connected part `A` lies in a spanning tree of `A`: grow it one edge at a
time. -/
theorem IsSTreeOn.exists_extend {A : Finset W} (hA : SepFreeIn ends (A : Set W) ∅) :
    ∀ (k : ℕ) (S : Finset W) (B : Finset E), (A \ S).card = k → S ⊆ A → S.Nonempty →
      IsSTreeOn ends S B → ∃ T, B ⊆ T ∧ IsSTreeOn ends A T := by
  intro k
  induction k with
  | zero =>
    intro S B hk hSA _ hB
    obtain rfl : S = A := Finset.Subset.antisymm hSA
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk))
    exact ⟨B, le_rfl, hB⟩
  | succ k ih =>
    intro S B hk hSA hSn hB
    obtain ⟨z, hz⟩ : (A \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f, x, y, hf, hx, hyA, hyS, -⟩ := hA.exists_edge hSA (fun _ _ h => h) hSn
      ⟨z, (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2, id⟩
    obtain ⟨T, hBT, hT⟩ := ih (insert y S) (insert f B)
      (by have := card_sdiff_insert hyA hyS; omega) (Finset.insert_subset hyA hSA)
      (Finset.insert_nonempty _ _) (hB.grow hf hx hyS)
    exact ⟨T, (Finset.subset_insert _ _).trans hBT, hT⟩

/-- A spanning tree of `A` holding a subtree `B` and two edges from it to two different new
vertices. -/
theorem exists_tree_two {A S : Finset W} {B : Finset E} (hA : SepFreeIn ends (A : Set W) ∅)
    (hB : IsSTreeOn ends S B) (hSA : S ⊆ A) {e f : E} {x v x' y : W}
    (he : ends e = s(x, v)) (hx : x ∈ S) (hv : v ∈ A) (hvS : v ∉ S) (hf : ends f = s(x', y))
    (hx' : x' ∈ S) (hy : y ∈ A) (hyS : y ∉ S) (hyv : y ≠ v) :
    ∃ T, insert e B ⊆ T ∧ insert f B ⊆ T ∧ IsSTreeOn ends A T := by
  have hy' : y ∉ insert v S := by simp [hyS, hyv]
  obtain ⟨T, hBT, hT⟩ := hB.grow he hx hvS |>.grow hf (Finset.mem_insert_of_mem hx') hy'
    |>.exists_extend hA _ _ _ rfl (Finset.insert_subset hy (Finset.insert_subset hv hSA))
      (Finset.insert_nonempty _ _)
  refine ⟨T, fun k hk => hBT ?_, fun k hk => hBT ?_, hT⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)

/-- **Lovász's rooted lemma, on a part** (Theorem 2 of Lovász 1977, his proof of §2, p. 243;
see the module docstring). In a part `A` with no cut vertex, two spanning trees of `A` that
share a subtree `B` on `S` are linked by leaf exchanges at leaves outside `S`. By induction on
the number of vertices of `A` outside `S`. -/
theorem linked_of_subtree {A : Finset W} (h2 : TwoConnOn ends (A : Set W)) :
    ∀ (k : ℕ) (S : Finset W) (B T T' : Finset E), (A \ S).card = k → S ⊆ A → S.Nonempty →
      IsSTreeOn ends S B → B ⊆ T → B ⊆ T' → IsSTreeOn ends A T → IsSTreeOn ends A T' →
        Relation.ReflTransGen (LeafExIn ends ((A : Set W) \ S)) T T' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S B T T' hk hSA hSn hB hBT hBT' hT hT'
  -- two trees sharing `B` and one more edge, to `v`, are linked: induction
  have step : ∀ (v : W) (e : E) (x : W), ends e = s(x, v) → x ∈ S → v ∈ A → v ∉ S →
      ∀ T₁ T₂, insert e B ⊆ T₁ → insert e B ⊆ T₂ → IsSTreeOn ends A T₁ →
        IsSTreeOn ends A T₂ → Relation.ReflTransGen (LeafExIn ends ((A : Set W) \ S)) T₁ T₂ := by
    intro v e x he hx hv hvS T₁ T₂ h1 h2 hT₁ hT₂
    have hc := card_sdiff_insert hv hvS
    refine Relation.ReflTransGen.lift id (fun _ _ h => h.mono ?_) _ _ (ih _ (by omega)
      (insert v S) (insert e B) T₁ T₂ rfl (Finset.insert_subset hv hSA)
      (Finset.insert_nonempty _ _) (hB.grow he hx hvS) h1 h2 hT₁ hT₂)
    exact Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  by_cases hk0 : (A \ S).card = 0
  · -- `B` spans `A`: both trees are `B`
    obtain rfl : S = A := Finset.Subset.antisymm hSA
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk0))
    rw [← hB.eq_of_subset hT hBT, ← hB.eq_of_subset hT' hBT']
  have hr : (A \ S).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he, x, v, hev, hx, hv, hvS⟩ := hT.exists_out hSA hSn hr
  obtain ⟨e', he', x', v', hev', hx', hv', hv'S⟩ := hT'.exists_out hSA hSn hr
  have heB : insert e B ⊆ T := Finset.insert_subset he hBT
  have he'B : insert e' B ⊆ T' := Finset.insert_subset he' hBT'
  by_cases hvv : v = v'
  · subst hvv
    by_cases hk1 : (A \ S).card = 1
    · -- `v` is the only vertex left: the two trees differ by a leaf exchange at `v`
      have hcard := Finset.card_sdiff_add_card_eq_card hSA
      have hgr := hB.grow hev hx hvS
      have hgr' := hB.grow hev' hx' hvS
      have c1 := hgr.2.2
      have c2 := hgr'.2.2
      rw [Finset.card_insert_of_notMem hvS] at c1 c2
      have c3 := hT.2.2
      have c4 := hT'.2.2
      have hT1 : insert e B = T := Finset.eq_of_subset_of_card_le heB (by omega)
      have hT2 : insert e' B = T' := Finset.eq_of_subset_of_card_le he'B (by omega)
      have heB' : e ∉ B := fun h => hvS (Finset.mem_coe.mp (hB.1 e h v
        (by rw [hev]; exact Sym2.mem_mk_right _ _)))
      refine Relation.ReflTransGen.single ⟨v, ⟨Finset.mem_coe.mpr hv,
        fun h => hvS (Finset.mem_coe.mp h)⟩, e, e', ⟨he, by rw [hev]; exact Sym2.mem_mk_right _ _,
        fun g hg hvg => ?_⟩, by rw [hev']; exact Sym2.mem_mk_right _ _, ?_⟩
      · rw [← hT1] at hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · rfl
        · exact absurd (Finset.mem_coe.mp (hB.1 g hg v hvg)) hvS
      · rw [← hT1, ← hT2, Finset.erase_insert heB']
    · -- another vertex `w` is left, and `v` is no cut vertex: an edge `f` from `S` avoids `v`
      obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (A \ S).card) v
      obtain ⟨f, x2, y, hf, hx2, hyA, hyS, hyv⟩ :=
        (h2.2 v (Finset.mem_coe.mpr hv)).exists_edge hSA
          (fun z hz h => hvS (Set.mem_singleton_iff.mp h ▸ hz)) hSn
          ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2, hwv⟩
      obtain ⟨T1, h1e, h1f, hT1⟩ := exists_tree_two h2.1 hB hSA hev hx hv hvS hf hx2 hyA hyS hyv
      obtain ⟨T2, h2e, h2f, hT2⟩ :=
        exists_tree_two h2.1 hB hSA hev' hx' hv hvS hf hx2 hyA hyS hyv
      exact (step v e x hev hx hv hvS T T1 heB h1e hT hT1).trans
        ((step y f x2 hf hx2 hyA hyS T1 T2 h1f h2f hT1 hT2).trans
          (step v e' x' hev' hx' hv hvS T2 T' h2e he'B hT2 hT'))
  · -- two different new vertices: a third tree holds both edges
    obtain ⟨T1, h1e, h1e', hT1⟩ := exists_tree_two h2.1 hB hSA hev hx hv hvS hev' hx' hv' hv'S (Ne.symm hvv)
    exact (step v e x hev hx hv hvS T T1 heB h1e hT hT1).trans
      (step v' e' x' hev' hx' hv' hv'S T1 T' h1e' he'B hT1 hT')

omit [DecidableEq W] [DecidableEq E] in
/-- One vertex and no edge: the smallest subtree. -/
theorem isSTreeOn_singleton (a : W) : IsSTreeOn ends {a} (∅ : Finset E) := by
  refine ⟨by simp, fun X hX ⟨x, hx⟩ ⟨z, hz, hzX⟩ => ?_, by simp⟩
  have h1 : x = a := by simpa using hX hx
  have h2 : z = a := by simpa using hz
  exact absurd (by rw [h2, ← h1]; exact hx) hzX

/-- **Lovász's rooted lemma for a part `A` with no cut vertex**: its spanning trees are linked by
leaf exchanges never at the chosen vertex `r`. -/
theorem linked_of_twoConnOn {A : Finset W} {r : W} (hr : r ∈ A)
    (h : TwoConnOn ends (A : Set W)) : Linked ends A ((A : Set W) \ {r}) := fun T T' hT hT' => by
  have := linked_of_subtree h _ {r} ∅ T T' rfl (Finset.singleton_subset_iff.mpr hr)
    (Finset.singleton_nonempty r) (isSTreeOn_singleton r) (Finset.empty_subset _)
    (Finset.empty_subset _) hT hT'
  rwa [Finset.coe_singleton] at this

omit [DecidableEq W] [DecidableEq E] in
/-- A spanning tree of the multigraph is a spanning tree of all its vertices. -/
theorem isSTreeOn_univ [Fintype W] {T : Finset E} (hT : IsSTree ends T) :
    IsSTreeOn ends Finset.univ T := by
  refine ⟨fun f _ v _ => Finset.mem_coe.mpr (Finset.mem_univ v), ?_, ?_⟩
  · intro X _ h1 h2
    exact hT.1 X h1 (by rw [Set.compl_eq_univ_sdiff]; simpa using h2)
  · rw [Finset.card_univ]
    exact hT.2

omit [DecidableEq W] [DecidableEq E] in
/-- No cut vertex in the whole multigraph is no cut vertex in the part of all vertices. -/
theorem TwoConn.twoConnOn [Fintype W] (h : TwoConn ends) :
    TwoConnOn ends ((Finset.univ : Finset W) : Set W) := by
  have key : ∀ S, SepFree ends S → SepFreeIn ends ((Finset.univ : Finset W) : Set W) S :=
    fun S hS X _ hd h1 h2 hc => hS X hd h1 (h2.mono fun _ => Set.notMem_of_mem_sdiff) (hc.mono
      fun t ht => ht.elim id fun h' => absurd (Finset.mem_coe.mpr (Finset.mem_univ t)) h')
  exact ⟨key ∅ h.1, fun v _ => key {v} (h.2 v)⟩

/-- **Lovász's rooted lemma** (Theorem 2 of Lovász 1977, p. 241, for multigraphs): in a
multigraph that is connected and has no cut vertex, with a chosen vertex `a`, any two spanning
trees are linked by leaf exchanges at leaves other than `a` (by chains of trees that are
*neighbouring* in his sense). -/
theorem leafEx_linked_rooted [Fintype W] (h2c : TwoConn ends) (a : W) {T T' : Finset E}
    (hT : IsSTree ends T) (hT' : IsSTree ends T') :
    Relation.ReflTransGen (LeafExIn ends {a}ᶜ) T T' :=
  (linked_of_twoConnOn (Finset.mem_univ a) h2c.twoConnOn).mono (fun _ hx => hx.2) T T'
    (isSTreeOn_univ hT) (isSTreeOn_univ hT')

/-- **The tree lemma.** In a multigraph that is connected and has no cut vertex, any two
spanning trees are linked by leaf exchanges. For multigraphs, the case `k = n − 1` of the main
result of Li Xueliang, V. Neumann-Lara and E. Rivera-Campo, "Two approaches for the
generalization of leaf edge exchange graphs on spanning trees to connected spanning k-edge
subgraphs of a graph", Ars Combin. 75 (2005), pp. 257-265 (multigraphs without loops, p. 258;
their leaf edges of type 1, Definitions 2.1-2.2, p. 258, give for `k = n − 1` our leaf
exchanges), proved there through greedoids. Here a corollary of Lovász's `leafEx_linked_rooted`. -/
theorem leafEx_linked [Fintype W] (h2c : TwoConn ends) {T T' : Finset E} (hT : IsSTree ends T)
    (hT' : IsSTree ends T') : Relation.ReflTransGen (LeafEx ends) T T' := by
  obtain ⟨a⟩ : Nonempty W := Fintype.card_pos_iff.mp (by have := hT.2; omega)
  exact Relation.ReflTransGen.lift id (fun _ _ h => LeafExIn.leafEx h) _ _
    (leafEx_linked_rooted h2c a hT hT')

end Rooted


section Trees

/-! ### Two facts of spanning trees, proved on the multigraph itself -/

variable {W : Type u} {E : Type v} {ends : E → Sym2 W} [Fintype W]

/-- **Edges that connect all vertices hold a spanning tree**: grow one from a vertex with the
edges of `S` only (`IsSTreeOn.exists_extend` on the multigraph of those edges). -/
theorem exists_isSTree_subset [Nonempty W] {S : Set E} (h : Spans ends S) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ IsSTree ends T := by
  classical
  obtain ⟨a⟩ := ‹Nonempty W›
  have hA : SepFreeIn (fun f : S => ends f) ((Finset.univ : Finset W) : Set W) ∅ := by
    intro X _ _ h1 h2 hc
    obtain ⟨y, -, hy⟩ := h2
    obtain ⟨f, hf, x, z, hxz, hx, hz⟩ := h X h1 ⟨y, fun hyX => hy (Or.inl hyX)⟩
    rcases hc ⟨f, hf⟩ x z hxz hx with h' | h'
    · exact hz h'
    · simp at h'
  obtain ⟨T, -, hT⟩ := IsSTreeOn.exists_extend hA _ {a} ∅ rfl (Finset.subset_univ _)
    (Finset.singleton_nonempty a) (isSTreeOn_singleton a)
  refine ⟨T.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hf)
    exact g.2
  · intro X h1 h2
    obtain ⟨g, hg, hc⟩ := hT.2.1 X (by simp) h1
      (by rw [Finset.coe_univ, ← Set.compl_eq_univ_sdiff]; exact h2)
    exact ⟨g, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hg)), hc⟩
  · rw [Finset.card_map, hT.2.2, Finset.card_univ]

/-- Edges that connect all vertices are at least one less than the vertices. -/
theorem card_le_of_spans {T : Finset E} (h : Spans ends (T : Set E)) :
    Fintype.card W ≤ T.card + 1 := by
  rcases isEmpty_or_nonempty W with hW | hW
  · simp [Fintype.card_eq_zero]
  · obtain ⟨T₁, hsub, h1⟩ := exists_isSTree_subset h
    have := Finset.card_le_card (Finset.coe_subset.mp hsub)
    have := h1.2
    omega

omit [Fintype W] in
/-- **Edges inside a part `A` that connect it are at least `|A| − 1`**: grow a spanning tree of
`A` from one vertex with those edges only. -/
theorem card_le_of_spansOn {A : Finset W} {T : Finset E}
    (hT : ∀ f ∈ T, Inside ends (A : Set W) f) (h : SpansOn ends (A : Set W) (T : Set E)) :
    A.card ≤ T.card + 1 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hA : SepFreeIn (fun f : (T : Set E) => ends f) (A : Set W) ∅ := by
    intro X hXA _ h1 h2 hc
    obtain ⟨y, hyA, hy⟩ := h2
    obtain ⟨f, hf, x, z, hxz, hx, hz⟩ := h X hXA h1 ⟨y, hyA, fun hyX => hy (Or.inl hyX)⟩
    rcases hc ⟨f, hf⟩ x z hxz hx with h' | h'
    · exact hz h'
    · rcases h' with h' | h'
      · exact h'
      · exact h' (hT f hf z (by rw [hxz]; exact Sym2.mem_mk_right _ _))
  obtain ⟨T₁, -, hT₁⟩ := IsSTreeOn.exists_extend hA _ {a} ∅ rfl
    (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a) (isSTreeOn_singleton a)
  have hle : T₁.card ≤ T.card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun f hf => ?_
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp hf
    exact Finset.mem_coe.mp g.2
  have := hT₁.2.2
  omega

/-- **A leaf exchange keeps a spanning tree** when no edge is a loop. A set `X` holding the leaf
`y` and crossed only by the leaf's edge `g` is either `{y}`, left by the new edge, or holds
another vertex, and then a tree edge other than `g` leaves `X \ {y}`; it leaves `X` too, since
the only tree edge at `y` is `g`. -/
theorem IsSTree.of_leafEx [DecidableEq E] (hl : Loopless ends) {T T' : Finset E}
    (hT : IsSTree ends T) (h : LeafEx ends T T') : IsSTree ends T' := by
  obtain ⟨y, g, f, ⟨hg, hyg, hleaf⟩, hyf, rfl⟩ := h
  by_cases hfT : f ∈ T
  · rw [hleaf f hfT hyf, Finset.insert_erase hg]
    exact hT
  have hin : ∀ k ∈ T, k ≠ g → k ∈ ((insert f (T.erase g) : Finset E) : Set E) := fun k hk hkg =>
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkg, hk⟩))
  have key : ∀ X : Set W, y ∈ X → Xᶜ.Nonempty →
      ∃ k ∈ ((insert f (T.erase g) : Finset E) : Set E), Crosses ends X k := by
    intro X hyX hXc
    obtain ⟨k, hk, a, b, hab, ha, hb⟩ := hT.1 X ⟨y, hyX⟩ hXc
    by_cases hkg : k = g
    · subst hkg
      by_cases hX : (X \ {y}).Nonempty
      · obtain ⟨k', hk', p, q, hpq, hp, hq⟩ := hT.1 (X \ {y}) hX ⟨y, fun h => h.2 rfl⟩
        have hk'k : k' ≠ k := by
          rintro rfl
          have hpk : p ∈ ends k' := by rw [hpq]; exact Sym2.mem_mk_left _ _
          have hya : y = a := by
            rw [hab, Sym2.mem_iff] at hyg
            exact hyg.resolve_right fun h => hb (h ▸ hyX)
          rw [hab, Sym2.mem_iff] at hpk
          rcases hpk with rfl | rfl
          · exact hp.2 hya.symm
          · exact hb hp.1
        refine ⟨k', hin k' hk' hk'k, p, q, hpq, hp.1, fun hqX => ?_⟩
        have hqy : q = y := by
          by_contra hqy
          exact hq ⟨hqX, hqy⟩
        subst hqy
        exact hk'k (hleaf k' hk' (by rw [hpq]; exact Sym2.mem_mk_right _ _))
      · obtain ⟨d, hdy, hd⟩ := exists_other hl hyf
        refine ⟨f, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), y, d, hd, hyX, fun hdX => ?_⟩
        exact hX ⟨d, hdX, hdy⟩
    · exact ⟨k, hin k hk hkg, a, b, hab, ha, hb⟩
  refine ⟨fun X h1 h2 => ?_, ?_⟩
  · by_cases hyX : y ∈ X
    · exact key X hyX h2
    · obtain ⟨k, hk, hc⟩ := key Xᶜ hyX (by rwa [compl_compl])
      exact ⟨k, hk, crosses_compl.mp hc⟩
  · rw [Finset.card_insert_of_notMem fun h => hfT (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hg]
    exact hT.2

end Trees


end MusicConjectures.LeafExchange
