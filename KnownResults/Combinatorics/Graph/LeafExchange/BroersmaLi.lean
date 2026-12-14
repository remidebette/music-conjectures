module

public import KnownResults.Combinatorics.Graph.LeafExchange.Lovasz
public import KnownResults.Combinatorics.Graph.LeafExchange.TreeLike
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLikeNecessity
import all TauCeti.Combinatorics.Graph.Connectivity.CutVertex

/-!
# Broersma and Li's theorem for Mathlib's multigraphs

A proof of `Graph.BroersmaLiTreeLike` (stated in `KnownResults.Combinatorics.Graph.LeafExchange.TreeLike`):
a finite connected multigraph `G : Graph α β` has all its spanning trees linked by leaf exchanges
exactly when it is tree-like.

The proof is carried over from multigraphs given by the ends of their edges, where the theorem is
proved (`MusicConjectures.LeafExchange.treeLike_iff_linked`, in
`KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLikeNecessity`), through the same
multigraph of the edges that are not loops as for Lovász's theorem (`Graph.endsOf`, in
`KnownResults.Combinatorics.Graph.LeafExchange.Lovasz`):

* the connected components of `G` without a vertex `c` are the connected pieces left at `c`
  (`Graph.exists_component_of_piece`, `Graph.closed_component`, `Graph.not_closed_of_component`),
  and "no cut vertex" on a part is reachability once a vertex is deleted
  (`Graph.sepFreeIn_endsOf`, `Graph.SepFreeIn.reachable_endsOf`); so `Graph.IsTreeLike` is the
  condition `TreeLike` there (`Graph.isTreeLike_iff_treeLike`);
* the leaf exchanges between spanning trees are the same on both sides
  (`Graph.isLeafExchange_of_leafEx`, `Graph.leafEx_of_isLeafExchange`,
  `Graph.spanningTreesLinked_iff`), and a leaf exchange keeps a spanning tree there
  (`MusicConjectures.LeafExchange.IsSTree.of_leafEx`).

## Main results

* `Graph.Connected.isTreeLike_iff_spanningTreesLinked`: the theorem for one graph.
* `Graph.broersmaLiTreeLike`: `Graph.BroersmaLiTreeLike` holds.

Source: H. Broersma, X. Li, *The connectivity of the leaf-exchange spanning tree graph of a
graph*, Ars Combin. 43 (1996), 225-231, Theorem 1, p. 226, for simple graphs; the proofs for
multigraphs used here are ours.

Libraries used, statements read: Mathlib's `Graph` (`Graph.induce`, `Graph.deleteVerts`,
`Graph.edgeCut`, `Graph.IsClosedSubgraph.mem_iff_of_isLink`); Tau Ceti's connectivity
(`Graph.IsConnectedComponentOf`, `Graph.connectedComponentOf`,
`Graph.mem_vertexSet_connectedComponentOf_iff`, `Graph.Reachable.edgeCut_nonempty`,
`Graph.IsCutVertex`).
-/

@[expose] public section

open scoped Graph
open MusicConjectures.LeafExchange

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### No cut vertex on a part -/

/-- When deleting `S` from the multigraph induced on `A` leaves the rest of `A` reachable, no
closed set separates it. -/
theorem sepFreeIn_endsOf {A S : Set V(G)}
    (h : ∀ x y : V(G), x ∈ A → y ∈ A → x ∉ S → y ∉ S →
      ((G.induce (Subtype.val '' A)).deleteVerts (Subtype.val '' S)).Reachable x y) :
    SepFreeIn G.endsOf A S := by
  intro X hXA hXS ⟨x, hx⟩ ⟨z, hzA, hz⟩ hc
  simp only [Set.mem_union, not_or] at hz
  obtain ⟨e, he⟩ := (h x z (hXA hx) hzA (Set.disjoint_left.mp hXS hx) hz.2).edgeCut_nonempty
    (S := Subtype.val '' X) ⟨x, hx, rfl⟩ (fun ⟨z', hz', hzz⟩ => hz.1 (Subtype.ext hzz ▸ hz'))
  obtain ⟨p, q, hpq, ⟨p', hp', rfl⟩, hq⟩ := mem_edgeCut_iff.mp he
  rw [deleteVerts_isLink, induce_isLink] at hpq
  obtain ⟨⟨hl, -, ⟨q', hq'A, rfl⟩⟩, -, hqS⟩ := hpq
  have hne : (p' : α) ≠ q' := fun h => hq ⟨p', hp', h⟩
  rcases hc ⟨e, p', q', hne, hl⟩ p' q' (endsOf_eq_iff.mpr hl) hp' with h' | h' | h'
  · exact hq ⟨_, h', rfl⟩
  · exact hqS ⟨_, h', rfl⟩
  · exact h' hq'A

/-- No closed set separating the rest of `A` once `S` is removed: it is reachable in the
multigraph induced on `A` with `S` deleted. -/
theorem SepFreeIn.reachable_endsOf {A S : Set V(G)} (h : SepFreeIn G.endsOf A S) (x y : V(G))
    (hx : x ∈ A) (hy : y ∈ A) (hxS : x ∉ S) (hyS : y ∉ S) :
    ((G.induce (Subtype.val '' A)).deleteVerts (Subtype.val '' S)).Reachable x y := by
  set I := (G.induce (Subtype.val '' A)).deleteVerts (Subtype.val '' S) with hI
  have hV : ∀ z : V(G), (z : α) ∈ V(I) ↔ z ∈ A ∧ z ∉ S := by
    intro z
    rw [hI, vertexSet_deleteVerts, vertexSet_induce, Set.mem_sdiff,
      Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image]
  by_contra hr
  refine h {z | z ∈ A ∧ I.Reachable x z} (fun z hz => hz.1)
    (Set.disjoint_left.mpr fun z hz hzS => ((hV z).mp hz.2.right_mem).2 hzS)
    ⟨x, hx, Reachable.refl ((hV x).mpr ⟨hx, hxS⟩)⟩ ⟨y, hy, fun h' => ?_⟩ fun f a b hab ha => ?_
  · rcases h' with h'' | h''
    · exact hr h''.2
    · exact hyS h''
  by_cases hbS : b ∈ S
  · exact Or.inr (Or.inl hbS)
  by_cases hbA : b ∈ A
  · refine Or.inl ⟨hbA, ha.2.trans (IsLink.reachable (e := (f : β)) ?_)⟩
    rw [hI, deleteVerts_isLink, induce_isLink]
    refine ⟨⟨endsOf_eq_iff.mp hab, ⟨a, ha.1, rfl⟩, ⟨b, hbA, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨a', ha', haa⟩
      exact ((hV a).mp ha.2.right_mem).2 (Subtype.ext haa ▸ ha')
    · rintro ⟨b', hb', hbb⟩
      exact hbS (Subtype.ext hbb ▸ hb')
  · exact Or.inr (Or.inr hbA)

/-! ### Components without a vertex, and pieces -/

theorem vertexSet_subset_of_component {c : α} {H : Graph α β}
    (hH : H.IsConnectedComponentOf (G.deleteVerts {c})) : V(H) ⊆ V(G) \ {c} := fun x hx => by
  simpa using hH.le.vertexSet_mono hx

/-- A component of `G` without `c` is closed: an edge from it ends in it or at `c`. -/
theorem closed_component {c : V(G)} {H : Graph α β}
    (hH : H.IsConnectedComponentOf (G.deleteVerts {(c : α)})) :
    Closed G.endsOf {c} {k | (k : α) ∈ V(H)} := by
  intro f a b hab ha
  by_cases hbc : b = c
  · exact Or.inr hbc
  · left
    have hl := endsOf_eq_iff.mp hab
    have hl' : (G.deleteVerts {(c : α)}).IsLink f a b := by
      rw [deleteVerts_isLink]
      exact ⟨hl, (vertexSet_subset_of_component hH ha).2, fun h => hbc (Subtype.ext h)⟩
    exact (hH.isClosedSubgraph.mem_iff_of_isLink hl').mp ha

/-- A component of `G` without `c` is connected: no proper part of it is closed. -/
theorem not_closed_of_component {c : V(G)} {H : Graph α β}
    (hH : H.IsConnectedComponentOf (G.deleteVerts {(c : α)})) {X : Set V(G)}
    (hX : X ⊆ {k | (k : α) ∈ V(H)}) (h1 : X.Nonempty)
    (h2 : ({k : V(G) | (k : α) ∈ V(H)} \ X).Nonempty) : ¬ Closed G.endsOf {c} X := by
  intro hc
  obtain ⟨x, hx⟩ := h1
  obtain ⟨z, hz, hzX⟩ := h2
  obtain ⟨e, he⟩ := (hH.connected.reachable (hX hx) hz).edgeCut_nonempty
    (S := Subtype.val '' X) ⟨x, hx, rfl⟩ (fun ⟨z', hz', hzz⟩ => hzX (Subtype.ext hzz ▸ hz'))
  obtain ⟨p, q, hpq, ⟨p', hp', rfl⟩, hq⟩ := mem_edgeCut_iff.mp he
  have hqc := vertexSet_subset_of_component hH hpq.right_mem
  have hl : G.IsLink e p' q := (hpq.mono hH.le).mono deleteVerts_le
  have hne : (p' : α) ≠ q := fun h => hq ⟨p', hp', h⟩
  rcases hc ⟨e, p', q, hne, hl⟩ p' ⟨q, hqc.1⟩ (endsOf_eq_iff.mpr hl) hp' with h' | h'
  · exact hq ⟨_, h', rfl⟩
  · exact hqc.2 (congrArg Subtype.val h')

/-- What is reached from a closed piece `K` once `c` is deleted stays in `K`. -/
theorem mem_of_reachable_piece {c : V(G)} {K : Set V(G)} (hKc : Closed G.endsOf {c} K)
    {k x : V(G)} (hk : k ∈ K) (hr : (G.deleteVerts {(c : α)}).Reachable k x) : x ∈ K := by
  by_contra hxK
  obtain ⟨e, he⟩ := hr.edgeCut_nonempty (S := Subtype.val '' K) ⟨k, hk, rfl⟩
    (fun ⟨x', hx', hxx⟩ => hxK (Subtype.ext hxx ▸ hx'))
  obtain ⟨p, q, hpq, ⟨p', hp', rfl⟩, hq⟩ := mem_edgeCut_iff.mp he
  rw [deleteVerts_isLink] at hpq
  obtain ⟨hl, -, hqc⟩ := hpq
  rcases hKc ⟨e, p', q, fun h => hq ⟨p', hp', h⟩, hl⟩ p' ⟨q, hl.right_mem⟩
    (endsOf_eq_iff.mpr hl) hp' with h' | h'
  · exact hq ⟨_, h', rfl⟩
  · exact hqc (congrArg Subtype.val h')

/-- A closed connected piece `K` left at `c` is the vertex set of a component of `G` without
`c`. -/
theorem exists_component_of_piece {c : V(G)} {K : Set V(G)} (hcK : c ∉ K)
    (hKc : Closed G.endsOf {c} K)
    (hconn : ∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty → ¬ Closed G.endsOf {c} X) {k : V(G)}
    (hk : k ∈ K) :
    ∃ H : Graph α β, H.IsConnectedComponentOf (G.deleteVerts {(c : α)}) ∧
      ∀ x : V(G), (x : α) ∈ V(H) ↔ x ∈ K := by
  have hkV : (k : α) ∈ V(G.deleteVerts {(c : α)}) := by
    rw [vertexSet_deleteVerts]
    exact ⟨k.2, fun h => hcK (Subtype.ext h ▸ hk)⟩
  refine ⟨_, ((G.deleteVerts {(c : α)}).connectedComponentOf k hkV).2, fun x => ?_⟩
  rw [mem_vertexSet_connectedComponentOf_iff]
  refine ⟨mem_of_reachable_piece hKc hk, fun hxK => ?_⟩
  by_contra hr
  refine hconn {y | y ∈ K ∧ (G.deleteVerts {(c : α)}).Reachable k y} (fun y hy => hy.1)
    ⟨k, hk, Reachable.refl hkV⟩ ⟨x, hxK, fun h => hr h.2⟩ fun f a b hab ha => ?_
  by_cases hbc : b = c
  · exact Or.inr hbc
  · refine Or.inl ⟨(hKc f a b hab ha.1).resolve_right hbc,
      ha.2.trans (IsLink.reachable (e := (f : β)) ?_)⟩
    rw [deleteVerts_isLink]
    exact ⟨endsOf_eq_iff.mp hab, fun h => hcK (Subtype.ext h ▸ ha.1),
      fun h => hbc (Subtype.ext h)⟩

/-! ### Tree-like on both sides -/

/-- Connected: no closed set separates the multigraph of the edges. -/
theorem sepFree_endsOf_of_connected (hG : G.Connected) : SepFree G.endsOf ∅ :=
  sepFree_endsOf fun x y _ _ => by simpa using hG.reachable x.2 y.2

/-- **Tree-like is the same on both sides.** -/
theorem isTreeLike_iff_treeLike (hG : G.Connected) : G.IsTreeLike ↔ TreeLike G.endsOf := by
  constructor
  · intro h c K hcK ⟨k, hk⟩ ⟨z, hz⟩ hKc hconn
    obtain ⟨H, hH, hHK⟩ := exists_component_of_piece hcK hKc hconn hk
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hz
    have hcut : G.IsCutVertex c := ⟨k, z, fun h => hcK (Subtype.ext h ▸ hk),
      fun h => hz.1 (Subtype.ext h), hG.reachable k.2 z.2,
      fun hr => hz.2 (mem_of_reachable_piece hKc hk hr)⟩
    have hvsub := vertexSet_subset_of_component hH
    rcases h c hcut H hH with ⟨e, ⟨x, hx, hl⟩, huniq⟩ | hnc
    · left
      refine ⟨⟨e, c, x, fun h => (hvsub hx).2 h.symm, hl⟩, fun g => ⟨?_, ?_⟩⟩
      · rintro ⟨hcg, k', hk', hk'g⟩
        apply Subtype.ext
        refine huniq _ ⟨k', (hHK k').mpr hk', endsOf_eq_iff.mp ?_⟩
        exact (Sym2.mem_and_mem_iff fun h : c = k' => hcK (h ▸ hk')).mp ⟨hcg, hk'g⟩
      · rintro rfl
        exact ⟨mem_endsOf_iff.mpr hl.inc_left, ⟨x, hl.right_mem⟩, (hHK _).mp hx,
          mem_endsOf_iff.mpr hl.inc_right⟩
    · right
      have hVK : Subtype.val '' K = V(H) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hHK x).mpr hx
        · intro hy
          exact ⟨⟨y, (hvsub hy).1⟩, (hHK _).mp hy, rfl⟩
      have hA : Subtype.val '' (insert c K) = insert (c : α) V(H) := by
        rw [Set.image_insert_eq, hVK]
      set I := G.induce (insert (c : α) V(H)) with hI
      have hHI : H ≤ I := ⟨fun y hy => Or.inr hy, fun f a b hl =>
        ⟨(hl.mono hH.le).mono deleteVerts_le, Or.inr hl.left_mem, Or.inr hl.right_mem⟩⟩
      -- an edge from `K` to `c`
      obtain ⟨f, a, b, hab, haK, hb⟩ : ∃ f a b, G.endsOf f = s(a, b) ∧ a ∈ K ∧ b = c := by
        have := sepFree_endsOf_of_connected hG K (Set.disjoint_empty K) ⟨k, hk⟩
          ⟨c, by simpa using hcK⟩
        simp only [Closed, not_forall, Set.mem_empty_iff_false, or_false] at this
        obtain ⟨f, a, b, hf, ha, hb⟩ := this
        exact ⟨f, a, b, hf, ha, (hKc f a b hf ha).resolve_left hb⟩
      rw [hb] at hab
      have hcI : (c : α) ∈ V(I) := Or.inl rfl
      have hfromc : ∀ x ∈ insert c K, I.Reachable c x := by
        intro x hx
        rcases hx with rfl | hx
        · exact Reachable.refl hcI
        · have hl : I.IsLink f c a :=
            ⟨(endsOf_eq_iff.mp hab).symm, hcI, Or.inr ((hHK a).mpr haK)⟩
          exact hl.reachable.trans
            ((hH.connected.reachable ((hHK a).mpr haK) ((hHK x).mpr hx)).mono hHI)
      have hreach : ∀ x y : V(G), x ∈ insert c K → y ∈ insert c K → I.Reachable x y :=
        fun x y hx hy => (hfromc x hx).symm.trans (hfromc y hy)
      refine ⟨sepFreeIn_endsOf fun x y hx hy _ _ => ?_, fun v _ => sepFreeIn_endsOf
        fun x y hx hy hxv hyv => ?_⟩
      · rw [hA, Set.image_empty, deleteVerts_empty]
        exact hreach x y hx hy
      · rw [hA, Set.image_singleton]
        by_contra hr
        exact hnc v ⟨x, y, fun h => hxv (Subtype.ext h), fun h => hyv (Subtype.ext h),
          hreach x y hx hy, hr⟩
  · intro h c0 hcut H hH
    have hvsub := vertexSet_subset_of_component hH
    let c : V(G) := ⟨c0, hcut.mem_vertexSet⟩
    let K : Set V(G) := {k | (k : α) ∈ V(H)}
    have hHK : ∀ x : V(G), (x : α) ∈ V(H) ↔ x ∈ K := fun _ => Iff.rfl
    have hcK : c ∉ K := fun h => (hvsub h).2 rfl
    obtain ⟨k0, hk0⟩ := hH.nonempty
    have hout : (insert c K)ᶜ.Nonempty := by
      obtain ⟨u, w, huc, hwc, hr, hnr⟩ := hcut
      by_contra hno
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hno
      have mem : ∀ y, y ∈ V(G) → y ≠ c0 → y ∈ V(H) := fun y hy hyc => by
        have : (⟨y, hy⟩ : V(G)) ∈ insert c K := hno ▸ Set.mem_univ _
        rcases this with h' | h'
        · exact absurd (congrArg Subtype.val h') hyc
        · exact h'
      exact hnr ((hH.connected.reachable (mem u hr.left_mem huc)
        (mem w hr.right_mem hwc)).mono hH.le)
    rcases h c K hcK ⟨⟨k0, (hvsub hk0).1⟩, hk0⟩ hout (closed_component hH)
      (fun X hX h1 h2 => not_closed_of_component hH hX h1 h2) with ⟨f, hf⟩ | h2c
    · left
      obtain ⟨hcf, k, hk, hkf⟩ := (hf f).mpr rfl
      have hends : G.endsOf f = s(c, k) :=
        (Sym2.mem_and_mem_iff fun h : c = k => hcK (h ▸ hk)).mp ⟨hcf, hkf⟩
      refine ⟨f, ⟨k, hk, endsOf_eq_iff.mp hends⟩, fun e ⟨x, hx, hl⟩ => ?_⟩
      have hxc := hvsub hx
      have := (hf ⟨e, c0, x, fun h => hxc.2 h.symm, hl⟩).mp
        ⟨mem_endsOf_iff.mpr hl.inc_left, ⟨x, hxc.1⟩, hx, mem_endsOf_iff.mpr hl.inc_right⟩
      exact congrArg Subtype.val this
    · right
      have hVK : Subtype.val '' K = V(H) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hy
          exact ⟨⟨y, (hvsub hy).1⟩, hy, rfl⟩
      have hA : Subtype.val '' (insert c K) = insert c0 V(H) := by
        rw [Set.image_insert_eq, hVK]
      rintro v ⟨u, w, huv, hwv, hr, hnr⟩
      have huA : u ∈ insert c0 V(H) := hr.left_mem
      have hwA : w ∈ insert c0 V(H) := hr.right_mem
      have hAV : ∀ y ∈ insert c0 V(H), y ∈ V(G) := by
        rintro y (rfl | hy)
        · exact hcut.mem_vertexSet
        · exact (hvsub hy).1
      have hmem : ∀ y (hy : y ∈ insert c0 V(H)), (⟨y, hAV y hy⟩ : V(G)) ∈ insert c K := by
        rintro y (rfl | hy)
        · exact Or.inl rfl
        · exact Or.inr hy
      by_cases hv : v ∈ insert c0 V(H)
      · have := SepFreeIn.reachable_endsOf (h2c.2 ⟨v, hAV v hv⟩ (hmem v hv)) ⟨u, hAV u huA⟩
          ⟨w, hAV w hwA⟩ (hmem u huA) (hmem w hwA) (fun h => huv (congrArg Subtype.val h))
          (fun h => hwv (congrArg Subtype.val h))
        rw [hA, Set.image_singleton] at this
        exact hnr this
      · have := SepFreeIn.reachable_endsOf h2c.1 ⟨u, hAV u huA⟩ ⟨w, hAV w hwA⟩ (hmem u huA) (hmem w hwA)
          (Set.notMem_empty _) (Set.notMem_empty _)
        rw [hA, Set.image_empty, deleteVerts_empty] at this
        refine hnr (this.mono ⟨fun y hy => ?_, fun e x y hl => ?_⟩)
        · rw [vertexSet_deleteVerts]
          exact ⟨hy, fun h => hv (h ▸ hy)⟩
        · rw [deleteVerts_isLink]
          exact ⟨hl, fun h => hv (h ▸ hl.left_mem), fun h => hv (h ▸ hl.right_mem)⟩

/-! ### Leaf exchanges on both sides -/

/-- A leaf exchange of the multigraph of the edges is a leaf exchange of `G`. -/
theorem isLeafExchange_of_leafEx [DecidableEq G.nonloopEdges] {T₀ T₀' : Finset G.nonloopEdges}
    (h : LeafEx G.endsOf T₀ T₀') :
    G.IsLeafExchange (Subtype.val '' (T₀ : Set G.nonloopEdges))
      (Subtype.val '' (T₀' : Set G.nonloopEdges)) := by
  obtain ⟨y, g, f, ⟨hg, hyg, hleaf⟩, hyf, rfl⟩ := h
  refine ⟨y, g, f, ⟨⟨g, hg, rfl⟩, mem_endsOf_iff.mp hyg, ?_⟩, mem_endsOf_iff.mp hyf, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ hinc
    rw [hleaf k hk (mem_endsOf_iff.mpr hinc)]
  · rw [Finset.coe_insert, Finset.coe_erase, Set.image_insert_eq,
      Set.image_sdiff Subtype.val_injective, Set.image_singleton]

/-- A leaf exchange of `G` between edge sets of the multigraph of the edges is one there. -/
theorem leafEx_of_isLeafExchange [DecidableEq G.nonloopEdges] {S₀ S₀' : Finset G.nonloopEdges}
    (h : G.IsLeafExchange (Subtype.val '' (S₀ : Set G.nonloopEdges))
      (Subtype.val '' (S₀' : Set G.nonloopEdges))) : LeafEx G.endsOf S₀ S₀' := by
  obtain ⟨v, e, f, ⟨⟨g, hg, rfl⟩, hinc, hleaf⟩, hfv, heq⟩ := h
  have hfmem : f ∈ Subtype.val '' (S₀' : Set G.nonloopEdges) := by
    rw [heq]
    exact Set.mem_insert _ _
  obtain ⟨f₀, -, rfl⟩ := hfmem
  refine ⟨⟨v, hinc.vertex_mem⟩, g, f₀, ⟨hg, mem_endsOf_iff.mpr hinc, fun k hk hvk =>
    Subtype.ext (hleaf k ⟨k, hk, rfl⟩ (mem_endsOf_iff.mp hvk))⟩, mem_endsOf_iff.mpr hfv, ?_⟩
  apply Finset.coe_injective
  apply Subtype.val_injective.image_injective
  rw [heq, Finset.coe_insert, Finset.coe_erase, Set.image_insert_eq,
    Set.image_sdiff Subtype.val_injective, Set.image_singleton]

/-- Linked on one side, linked on the other. -/
theorem spanningTreesLinked_iff [Fintype V(G)] [DecidableEq G.nonloopEdges] :
    G.SpanningTreesLinked ↔ ∀ T T' : Finset G.nonloopEdges, IsSTree G.endsOf T →
      IsSTree G.endsOf T' → Relation.ReflTransGen (LeafEx G.endsOf) T T' := by
  constructor
  · intro h T₀ T₀' h0 h0'
    have key : ∀ S, Relation.ReflTransGen
        (fun S S' => G.IsSpanningTreeSet S ∧ G.IsSpanningTreeSet S' ∧ G.IsLeafExchange S S')
        (Subtype.val '' (T₀ : Set G.nonloopEdges)) S →
        ∀ S₀ : Finset G.nonloopEdges, Subtype.val '' (S₀ : Set G.nonloopEdges) = S →
          Relation.ReflTransGen (LeafEx G.endsOf) T₀ S₀ := by
      intro S hS
      induction hS with
      | refl =>
        intro S₀ hS₀
        rw [Finset.coe_injective (Subtype.val_injective.image_injective hS₀)]
      | tail _ hstep ih =>
        intro S₀' hS₀'
        obtain ⟨S₀, hS₀, -⟩ := hstep.1.exists_isSTree
        refine (ih S₀ hS₀).tail (leafEx_of_isLeafExchange ?_)
        rw [hS₀, hS₀']
        exact hstep.2.2
    exact key _ (h _ _ (isSpanningTreeSet_of_isSTree h0) (isSpanningTreeSet_of_isSTree h0'))
      T₀' rfl
  · intro h T T' hT hT'
    obtain ⟨T₀, rfl, h0⟩ := hT.exists_isSTree
    obtain ⟨T₁, rfl, h1⟩ := hT'.exists_isSTree
    have key : ∀ S, Relation.ReflTransGen (LeafEx G.endsOf) T₀ S →
        IsSTree G.endsOf S ∧ Relation.ReflTransGen
          (fun S S' => G.IsSpanningTreeSet S ∧ G.IsSpanningTreeSet S' ∧ G.IsLeafExchange S S')
          (Subtype.val '' (T₀ : Set G.nonloopEdges))
          (Subtype.val '' (S : Set G.nonloopEdges)) := by
      intro S hS
      induction hS with
      | refl => exact ⟨h0, .refl⟩
      | tail _ hstep ih =>
        have h' := ih.1.of_leafEx (loopless_endsOf G) hstep
        exact ⟨h', ih.2.tail ⟨isSpanningTreeSet_of_isSTree ih.1, isSpanningTreeSet_of_isSTree h',
          isLeafExchange_of_leafEx hstep⟩⟩
    exact (key T₁ (h T₀ T₁ h0 h1)).2

/-! ### The theorem -/

/-- **Broersma and Li's theorem for one graph** (1996, Theorem 1): a connected multigraph with
finitely many vertices has all its spanning trees linked by leaf exchanges exactly when it is
tree-like. -/
theorem Connected.isTreeLike_iff_spanningTreesLinked (hG : G.Connected) (hV : V(G).Finite) :
    G.IsTreeLike ↔ G.SpanningTreesLinked := by
  classical
  have : Fintype V(G) := hV.fintype
  rw [isTreeLike_iff_treeLike hG, spanningTreesLinked_iff]
  exact treeLike_iff_linked (loopless_endsOf G) (sepFree_endsOf_of_connected hG)

/-- **Broersma and Li's theorem** (1996, Theorem 1), for every multigraph of Mathlib with finitely
many vertices. -/
theorem broersmaLiTreeLike : BroersmaLiTreeLike.{u, v} :=
  fun _ _ _ hV hG => hG.isTreeLike_iff_spanningTreesLinked hV

end Graph
