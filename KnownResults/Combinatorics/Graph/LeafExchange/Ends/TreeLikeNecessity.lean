module

public import KnownResults.Combinatorics.Graph.LeafExchange.Ends
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Path
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLike

/-!
# Tree-like is necessary: spanning trees that leaf exchanges cannot link

Moved here from `MusicConjectures/TreeLikeNecessity.lean` (namespace kept for the files that use
it).

`MusicConjectures.TreeLike` proves that in a loopless tree-like multigraph any two spanning
trees are linked by leaf exchanges (`leafEx_linked_treeLike`). Here is the converse, which makes
the condition exact (`treeLike_iff_linked`): in a connected loopless multigraph that is not
tree-like, two spanning trees are not linked (`not_linked_of_not_treeLike`).

This is the necessity in Theorem 1 of H. Broersma and Li Xueliang, "The connectivity of the
leaf-exchange spanning tree graph of a graph", Ars Combin. 43 (1996), pp. 225-231, p. 226 (their
graphs are simple, ours may have parallel edges). The proof below is our own.

**The invariant** (`OnPath`). For two vertices `c` and `d`, say that the edge `e` of a tree `T`
lies on the way from `c` to `d` when some set of vertices holding `d` and not `c` is crossed by
no edge of `T` other than `e`: removing `e` from `T` separates `c` from `d`. This is said with
sets only, no paths.

1. A leaf of a spanning tree is never a cut vertex (`IsLeaf.sepFree`): the tree without the
   leaf still connects the other vertices.
2. A leaf exchange at a vertex `y` other than `c` and `d` keeps every edge on the way from `c`
   to `d` there (`OnPath.leafEx`): put `y` on the side of its new neighbour (`moveTo`). So when
   `c` and `d` are cut vertices, every chain of leaf exchanges keeps these edges
   (`OnPath.of_reflTransGen`).
3. If `c` is a cut vertex, `K` a connected piece of the graph without `c`, two different edges
   `e₁`, `e₂` join `c` to `K`, and `K` holds a cut vertex `d` (`not_linked_of_piece`): keep
   `e₁` and drop the other edges between `c` and `K`; what is left connects all vertices, and
   a spanning tree inside it has `e₁` on the way from `c` to `d` (the set `K` witnesses it).
   Done with `e₂` instead, a spanning tree without `e₁` at all. No chain of leaf exchanges
   joins the first to the second.
4. A graph that is not tree-like gives such `c`, `K` and `d` (`exists_cut_of_not_twoConnOn`):
   when `K` with `c` has a cut vertex, it lies in `K` and is a cut vertex of the whole graph.
-/

@[expose] public section

namespace MusicConjectures.LeafExchange

universe u v

section Path

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

/-- The edge `e` of `T` lies on the way from `c` to `d`: some set holding `d` and not `c` is
crossed by no other edge of `T` (removing `e` from `T` separates `c` from `d`). -/
def OnPath (ends : E → Sym2 W) (c d : W) (T : Finset E) (e : E) : Prop :=
  e ∈ T ∧ ∃ X : Set W, d ∈ X ∧ c ∉ X ∧ ∀ k ∈ T, k ≠ e → ¬ Crosses ends X k

/-- The set `X` with the vertex `y` put on the side of `w`. -/
def moveTo (X : Set W) (y w : W) : Set W :=
  {v | (v = y ∧ w ∈ X) ∨ (v ≠ y ∧ v ∈ X)}

theorem mem_moveTo_of_ne {X : Set W} {y w v : W} (h : v ≠ y) : v ∈ moveTo X y w ↔ v ∈ X := by
  simp [moveTo, h]

theorem mem_moveTo_self {X : Set W} {y w : W} : y ∈ moveTo X y w ↔ w ∈ X := by
  simp [moveTo]

/-- An edge away from `y` crosses `moveTo X y w` exactly when it crosses `X`. -/
theorem crosses_moveTo {X : Set W} {y w : W} {k : E} (hk : y ∉ ends k) :
    Crosses ends (moveTo X y w) k ↔ Crosses ends X k := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    have hay : a ≠ y := fun e => hk (by rw [h, e]; exact Sym2.mem_mk_left _ _)
    have hby : b ≠ y := fun e => hk (by rw [h, e]; exact Sym2.mem_mk_right _ _)
    exact ⟨a, b, h, (mem_moveTo_of_ne hay).mp ha, fun hb' => hb ((mem_moveTo_of_ne hby).mpr hb')⟩
  · rintro ⟨a, b, h, ha, hb⟩
    have hay : a ≠ y := fun e => hk (by rw [h, e]; exact Sym2.mem_mk_left _ _)
    have hby : b ≠ y := fun e => hk (by rw [h, e]; exact Sym2.mem_mk_right _ _)
    exact ⟨a, b, h, (mem_moveTo_of_ne hay).mpr ha, fun hb' => hb ((mem_moveTo_of_ne hby).mp hb')⟩

/-- An edge from `y` to `w` does not cross `moveTo X y w`. -/
theorem not_crosses_moveTo {X : Set W} {y w : W} (hwy : w ≠ y) {k : E} (hk : ends k = s(y, w)) :
    ¬ Crosses ends (moveTo X y w) k := by
  rintro ⟨a, b, h, ha, hb⟩
  rw [hk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1] at ha
    rw [← h2] at hb
    exact hb ((mem_moveTo_of_ne hwy).mpr (mem_moveTo_self.mp ha))
  · rw [← h2] at ha
    rw [← h1] at hb
    exact hb (mem_moveTo_self.mpr ((mem_moveTo_of_ne hwy).mp ha))

/-- The two ends of a crossing edge, one in, one out. -/
theorem Crosses.ends_mk {X : Set W} {k : E} {a b : W} (hk : ends k = s(a, b))
    (h : Crosses ends X k) : (a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X) := by
  obtain ⟨a', b', h', ha', hb'⟩ := h
  rw [hk, Sym2.eq_iff] at h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ha', hb'⟩
  · exact Or.inr ⟨ha', hb'⟩

/-- **A leaf is never a cut vertex**: the tree without its leaf still connects the other
vertices. -/
theorem IsLeaf.sepFree [Fintype W] {T : Finset E} (hT : IsSTree ends T) {y : W} {g : E}
    (h : IsLeaf ends T y g) : SepFree ends {y} := by
  intro X hd h1 h2 hc
  have hyX : y ∉ X := fun hy => Set.disjoint_left.mp hd hy rfl
  -- an edge of `T` leaves `X ∪ {y}`; it can only start at `y`, so it is `g`
  obtain ⟨k, hk, a, b, hab, ha, hb⟩ := hT.1 (X ∪ {y}) ⟨y, Or.inr rfl⟩ h2
  have hb' : b ∉ X ∧ b ≠ y := ⟨fun h' => hb (Or.inl h'), fun h' => hb (Or.inr h')⟩
  rcases ha with ha | ha
  · rcases hc k a b hab ha with h' | h'
    · exact hb'.1 h'
    · exact hb'.2 h'
  rw [Set.mem_singleton_iff] at ha
  rw [ha] at hab
  have hkg : k = g := h.2.2 k hk (by rw [hab]; exact Sym2.mem_mk_left _ _)
  -- an edge of `T` leaves `X`; it ends at `y`, so it is `g` too, whose other end is outside `X`
  obtain ⟨k', hk', a', b', hab', ha', hb''⟩ := hT.1 X h1 ⟨b, hb'.1⟩
  rcases hc k' a' b' hab' ha' with h' | h'
  · exact hb'' h'
  rw [Set.mem_singleton_iff] at h'
  rw [h'] at hab'
  have hk'g : k' = g := h.2.2 k' hk' (by rw [hab']; exact Sym2.mem_mk_right _ _)
  rw [hk'g, ← hkg, hab, Sym2.eq_iff] at hab'
  rcases hab' with ⟨h3, -⟩ | ⟨-, h4⟩
  · exact hyX (h3 ▸ ha')
  · exact hb'.1 (h4 ▸ ha')

/-- **A leaf exchange away from `c` and `d` keeps the edges on the way from `c` to `d`.** -/
theorem OnPath.leafEx [Fintype W] [DecidableEq E] (hl : Loopless ends) {c d : W}
    {T : Finset E} (hT : IsSTree ends T) {y : W} {g f e : E} (hleaf : IsLeaf ends T y g)
    (hyf : y ∈ ends f) (hyc : y ≠ c) (hyd : y ≠ d) (h : OnPath ends c d T e) :
    OnPath ends c d (insert f (T.erase g)) e := by
  obtain ⟨heT, X, hdX, hcX, hX⟩ := h
  have hoff : ∀ k ∈ T, k ≠ g → y ∉ ends k := fun k hk hkg hy => hkg (hleaf.2.2 k hk hy)
  have hd' : ∀ w, d ∈ moveTo X y w := fun w => (mem_moveTo_of_ne (Ne.symm hyd)).mpr hdX
  have hc' : ∀ w, c ∉ moveTo X y w := fun w hc => hcX ((mem_moveTo_of_ne (Ne.symm hyc)).mp hc)
  -- the leaf edge is not on the way: otherwise `y` moved to its neighbour leaves no edge of `T`
  -- crossing a set between `d` and `c`
  have heg : e ≠ g := by
    intro heg
    obtain ⟨w, hwy, hw⟩ := exists_other hl hleaf.2.1
    obtain ⟨k, hk, hcr⟩ := hT.1 (moveTo X y w) ⟨d, hd' w⟩ ⟨c, hc' w⟩
    by_cases hke : k = e
    · rw [hke, heg] at hcr
      exact not_crosses_moveTo hwy hw hcr
    · by_cases hkg : k = g
      · exact hke (hkg.trans heg.symm)
      · exact hX k hk hke ((crosses_moveTo (hoff k hk hkg)).mp hcr)
  obtain ⟨w, hwy, hw⟩ := exists_other hl hyf
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heg, heT⟩), moveTo X y w, hd' w,
    hc' w, ?_⟩
  intro k hk hke hcr
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact not_crosses_moveTo hwy hw hcr
  · obtain ⟨hkg, hkT⟩ := Finset.mem_erase.mp hk
    exact hX k hkT hke ((crosses_moveTo (hoff k hkT hkg)).mp hcr)

/-- **The invariant.** When `c` and `d` are cut vertices, a chain of leaf exchanges keeps every
edge on the way from `c` to `d`. -/
theorem OnPath.of_reflTransGen [Fintype W] [DecidableEq E] (hl : Loopless ends) {c d : W}
    (hc : ¬ SepFree ends {c}) (hd : ¬ SepFree ends {d}) {T T' : Finset E}
    (hT : IsSTree ends T) (h : Relation.ReflTransGen (LeafEx ends) T T') {e : E}
    (he : OnPath ends c d T e) : OnPath ends c d T' e := by
  have key : IsSTree ends T' ∧ OnPath ends c d T' e := by
    induction h with
    | refl => exact ⟨hT, he⟩
    | @tail T₁ T₂ _ h12 ih =>
      obtain ⟨hT1, he1⟩ := ih
      have hT2 := hT1.of_leafEx hl h12
      obtain ⟨y, g, f, hleaf, hyf, rfl⟩ := h12
      have hy := hleaf.sepFree hT1
      refine ⟨hT2, he1.leafEx hl hT1 hleaf hyf ?_ ?_⟩
      · rintro rfl
        exact hc hy
      · rintro rfl
        exact hd hy
  exact key.2

end Path

section Piece

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

/-- Keep the edge `e` from `c` into the piece `K` and drop the other edges between `c` and
`K`: what is left still connects all vertices, since `K` is connected without `c` and so is
the rest with `c`. -/
theorem spans_piece (hconn : SepFree ends ∅) {c k : W} {K : Set W}
    (hKc : Closed ends {c} K)
    (hKconn : ∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty → ¬ Closed ends {c} X)
    {e : E} (he : ends e = s(c, k)) (hk : k ∈ K) :
    Spans ends {f | ¬ Crosses ends K f ∨ f = e} := by
  -- an edge with both ends in `K` stays
  have inside : ∀ f a b, ends f = s(a, b) → a ∈ K → b ∈ K → ¬ Crosses ends K f :=
    fun f a b hf ha hb hcr => by
      rcases hcr.ends_mk hf with h | h
      · exact h.2 hb
      · exact h.2 ha
  -- a set holding all of `K`
  have big : ∀ X : Set W, K ⊆ X → Xᶜ.Nonempty →
      ∃ f ∈ {f | ¬ Crosses ends K f ∨ f = e}, Crosses ends X f := by
    intro X hKX h2
    by_cases hcX : c ∈ X
    · have := hconn X (Set.disjoint_empty X) ⟨k, hKX hk⟩ (by simpa using h2)
      simp only [Closed, not_forall, Set.mem_empty_iff_false, or_false] at this
      obtain ⟨f, a, b, hf, ha, hb⟩ := this
      refine ⟨f, Or.inl fun hcr => ?_, a, b, hf, ha, hb⟩
      rcases hcr.ends_mk hf with ⟨haK, -⟩ | ⟨hbK, -⟩
      · rcases hKc f a b hf haK with h | h
        · exact hb (hKX h)
        · exact hb ((Set.mem_singleton_iff.mp h) ▸ hcX)
      · exact hb (hKX hbK)
    · exact ⟨e, Or.inr rfl, k, c, by rw [he, Sym2.eq_swap], hKX hk, hcX⟩
  intro X h1 h2
  by_cases hin : (X ∩ K).Nonempty ∧ (K \ X).Nonempty
  · have hsub : K \ (X ∩ K) = K \ X := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
      exact ⟨fun h => ⟨h.1, fun hx => h.2 hx h.1⟩, fun h => ⟨h.1, fun hx => absurd hx h.2⟩⟩
    have := hKconn (X ∩ K) Set.inter_subset_right hin.1 (hsub ▸ hin.2)
    simp only [Closed, not_forall, not_or] at this
    obtain ⟨f, a, b, hf, ha, hb, hbc⟩ := this
    have hbK : b ∈ K := (hKc f a b hf ha.2).resolve_right hbc
    exact ⟨f, Or.inl (inside f a b hf ha.2 hbK), a, b, hf, ha.1, fun hbX => hb ⟨hbX, hbK⟩⟩
  · rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hin
    rcases hin with h | h
    · -- `K` lies outside `X`
      obtain ⟨f, hf, hcr⟩ := big Xᶜ (fun x hx hxX => (Set.eq_empty_iff_forall_notMem.mp h) x
        ⟨hxX, hx⟩) (by simpa using h1)
      exact ⟨f, hf, crosses_compl.mp hcr⟩
    · exact big X (Set.sdiff_eq_empty.mp h) h2

variable [Fintype W]

/-- **Two edges from a cut vertex into a piece holding another cut vertex.** If `K` is a
connected piece of the graph without `c`, something lies outside `K` and `c`, two different
edges join `c` to `K` and `K` holds a cut vertex `d`, then two spanning trees are not linked by
leaf exchanges: in the first, `e₁` lies on the way from `c` to `d`; the second has no `e₁`. -/
theorem not_linked_of_piece [DecidableEq E] (hl : Loopless ends) (hconn : SepFree ends ∅)
    {c d : W} {K : Set W} (hcK : c ∉ K) (hdK : d ∈ K) (hout : (insert c K)ᶜ.Nonempty)
    (hKc : Closed ends {c} K)
    (hKconn : ∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty → ¬ Closed ends {c} X)
    (hd : ¬ SepFree ends {d}) {e₁ e₂ : E} {k₁ k₂ : W} (h₁ : ends e₁ = s(c, k₁))
    (h₂ : ends e₂ = s(c, k₂)) (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (hne : e₁ ≠ e₂) :
    ∃ T T', IsSTree ends T ∧ IsSTree ends T' ∧ ¬ Relation.ReflTransGen (LeafEx ends) T T' := by
  have : Nonempty W := ⟨c⟩
  have hc : ¬ SepFree ends {c} := by
    intro h
    refine h K (Set.disjoint_singleton_right.mpr hcK) ⟨d, hdK⟩ ?_ hKc
    obtain ⟨x, hx⟩ := hout
    exact ⟨x, fun h' => hx (by rcases h' with h' | h' <;> simp_all)⟩
  have hcr₁ : Crosses ends K e₁ := ⟨k₁, c, by rw [h₁, Sym2.eq_swap], hk₁, hcK⟩
  obtain ⟨T₁, hT₁S, hT₁⟩ := exists_isSTree_subset (spans_piece hconn hKc hKconn h₁ hk₁)
  obtain ⟨T₂, hT₂S, hT₂⟩ := exists_isSTree_subset (spans_piece hconn hKc hKconn h₂ hk₂)
  -- the only edge of `T₁` crossing `K` is `e₁`
  have hon : OnPath ends c d T₁ e₁ := by
    refine ⟨?_, K, hdK, hcK, fun k hk hke hcr => (hT₁S hk).elim (fun h => h hcr) hke⟩
    obtain ⟨k, hk, hcr⟩ := hT₁.1 K ⟨d, hdK⟩ ⟨c, hcK⟩
    rcases hT₁S hk with h | rfl
    · exact absurd hcr h
    · exact hk
  have hnot : e₁ ∉ T₂ := fun h => (hT₂S h).elim (fun h' => h' hcr₁) hne
  exact ⟨T₁, T₂, hT₁, hT₂, fun h => hnot (OnPath.of_reflTransGen hl hc hd hT₁ h hon).1⟩

omit [Fintype W] in
/-- **A cut vertex of the piece with `c` is a cut vertex of the whole, inside `K`.** If `K` is
a connected piece of the graph without `c` and `K` with `c` is not connected without a cut
vertex, then `K` holds a cut vertex of the whole graph. -/
theorem exists_cut_of_not_twoConnOn (hconn : SepFree ends ∅) {c : W} {K : Set W} (hcK : c ∉ K)
    (hKc : Closed ends {c} K)
    (hKconn : ∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty → ¬ Closed ends {c} X)
    (h : ¬ TwoConnOn ends (insert c K)) : ∃ d ∈ K, ¬ SepFree ends {d} := by
  set A : Set W := insert c K with hA
  -- a set inside `K`, closed in `A` once `S` is removed, is closed in the whole graph
  have toS : ∀ (S Z : Set W), Z ⊆ K → Closed ends (S ∪ Aᶜ) Z → Closed ends S Z := by
    intro S Z hZK hZ f a b hf ha
    rcases hZ f a b hf ha with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exfalso
      apply h'
      rcases hKc f a b hf (hZK ha) with h'' | h''
      · exact Set.mem_insert_of_mem _ h''
      · rw [Set.mem_singleton_iff.mp h'']
        exact Set.mem_insert _ _
  -- a part of `A` cut off by `S`, not holding `c`, makes `S` cut the whole graph
  have pick : ∀ (S Z : Set W), Z ⊆ A → c ∉ Z → c ∉ S → Z.Nonempty → Disjoint Z S →
      Closed ends (S ∪ Aᶜ) Z → ¬ SepFree ends S := by
    intro S Z hZA hcZ hcS hZn hZS hZ hsf
    have hZK : Z ⊆ K := fun z hz => ((hZA hz).resolve_left fun e => hcZ (e ▸ hz))
    exact hsf Z hZS hZn ⟨c, by simp [hcZ, hcS]⟩ (toS S Z hZK hZ)
  -- `S` (not holding `c`) disconnecting `A` disconnects the whole graph
  have split : ∀ S : Set W, c ∉ S → ¬ SepFreeIn ends A S → ¬ SepFree ends S := by
    intro S hcS hS
    simp only [SepFreeIn, not_forall, not_not, exists_prop] at hS
    obtain ⟨X, hXA, hXS, hXn, hY, hXc⟩ := hS
    have hYc : Closed ends (S ∪ Aᶜ) (A \ (X ∪ S)) := by
      have := hXc.compl
      convert this using 1
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_or, not_not]
      tauto
    by_cases hcX : c ∈ X
    · refine pick S (A \ (X ∪ S)) Set.sdiff_subset (fun h' => h'.2 (Or.inl hcX)) hcS hY ?_ hYc
      rw [Set.disjoint_left]
      exact fun x hx hxS => hx.2 (Or.inr hxS)
    · exact pick S X hXA hcX hcS hXn hXS hXc
  rw [TwoConnOn, not_and_or] at h
  rcases h with h | h
  · exact absurd hconn (split ∅ (Set.notMem_empty c) h)
  simp only [not_forall, exists_prop] at h
  obtain ⟨v, hvA, hv⟩ := h
  by_cases hvc : v = c
  · -- `c` disconnecting `A` would disconnect `K`
    exfalso
    subst hvc
    simp only [SepFreeIn, not_forall, not_not, exists_prop] at hv
    obtain ⟨X, hXA, hXS, hXn, hY, hXc⟩ := hv
    have hXK : X ⊆ K := fun x hx =>
      (hXA hx).resolve_left fun e => Set.disjoint_left.mp hXS hx e
    refine hKconn X hXK hXn ?_ (toS _ X hXK (by simpa using hXc))
    obtain ⟨y, hyA, hy⟩ := hY
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hy
    exact ⟨y, (hyA.resolve_left hy.2), hy.1⟩
  · exact ⟨v, hvA.resolve_left hvc, split {v} (Ne.symm hvc) hv⟩

/-- **Not tree-like, not linked** (the necessity in Theorem 1 of Broersma and Li, with
parallel edges allowed; our proof): in a connected loopless multigraph that is not tree-like,
some two spanning trees are not linked by leaf exchanges. -/
theorem not_linked_of_not_treeLike [DecidableEq E] (hl : Loopless ends)
    (hconn : SepFree ends ∅) (h : ¬ TreeLike ends) :
    ∃ T T', IsSTree ends T ∧ IsSTree ends T' ∧ ¬ Relation.ReflTransGen (LeafEx ends) T T' := by
  simp only [TreeLike, not_forall, not_or, exists_prop] at h
  obtain ⟨c, K, hcK, hKn, hout, hKc, hKconn, hnu, hntc⟩ := h
  -- one edge joins `c` to `K`, since the graph is connected
  obtain ⟨e₁, k₁, h₁, hk₁⟩ : ∃ e k, ends e = s(c, k) ∧ k ∈ K := by
    have := hconn K (Set.disjoint_empty K) hKn (by
      obtain ⟨x, hx⟩ := hout
      exact ⟨x, fun h' => hx (by simp_all)⟩)
    simp only [Closed, not_forall, Set.mem_empty_iff_false, or_false] at this
    obtain ⟨f, a, b, hf, ha, hb⟩ := this
    have hbc : b = c := Set.mem_singleton_iff.mp ((hKc f a b hf ha).resolve_left hb)
    exact ⟨f, a, by rw [hf, hbc, Sym2.eq_swap], ha⟩
  -- and another one
  obtain ⟨g, hg⟩ := not_forall.mp fun h' => hnu ⟨e₁, h'⟩
  have hP₁ : c ∈ ends e₁ ∧ ∃ k ∈ K, k ∈ ends e₁ :=
    ⟨by rw [h₁]; exact Sym2.mem_mk_left _ _, k₁, hk₁, by rw [h₁]; exact Sym2.mem_mk_right _ _⟩
  have hge : g ≠ e₁ := fun e => hg (by subst e; exact ⟨fun _ => rfl, fun _ => hP₁⟩)
  have hPg : c ∈ ends g ∧ ∃ k ∈ K, k ∈ ends g := by
    by_contra hP
    exact hg ⟨fun h' => absurd h' hP, fun h' => absurd h' hge⟩
  obtain ⟨⟨k₂, hk₂c, h₂⟩, k, hkK, hkg⟩ := And.intro (exists_other hl hPg.1) hPg.2
  have hkk : k = k₂ := by
    rw [h₂, Sym2.mem_iff] at hkg
    exact hkg.resolve_left fun e => hcK (e ▸ hkK)
  subst hkk
  obtain ⟨d, hdK, hd⟩ := exists_cut_of_not_twoConnOn hconn hcK hKc hKconn hntc
  exact not_linked_of_piece hl hconn hcK hdK hout hKc hKconn hd h₁ h₂ hk₁ hkK (Ne.symm hge)

/-- **The exact condition** (Theorem 1 of Broersma and Li, with parallel edges allowed): a
connected loopless multigraph has all its spanning trees linked by leaf exchanges exactly when
it is tree-like. -/
theorem treeLike_iff_linked [DecidableEq W] [DecidableEq E] (hl : Loopless ends)
    (hconn : SepFree ends ∅) :
    TreeLike ends ↔ ∀ T T' : Finset E, IsSTree ends T → IsSTree ends T' →
      Relation.ReflTransGen (LeafEx ends) T T' := by
  refine ⟨fun htl T T' hT hT' => leafEx_linked_treeLike hl htl hT hT', fun h => ?_⟩
  by_contra htl
  obtain ⟨T, T', hT, hT', hn⟩ := not_linked_of_not_treeLike hl hconn htl
  exact hn (h T T' hT hT')

end Piece

end MusicConjectures.LeafExchange
