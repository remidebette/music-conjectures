/-
Copyright the contributors to lefttosolve2/open-math-agents.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: yxchen-leo (the proof), cenyejinxi (the statement)

Modified for this repository: ported to Lean 4.37, restated with Tau Ceti's
`SimpleGraph.IsVertexTransitive` and `SimpleGraph.numSpanningTrees`, renamed, the hypotheses
weakened and the consequences `card_dvd_two_mul_numSpanningTrees` and
`card_dvd_numSpanningTrees_of_even_degree` stated.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# The number of vertices divides the number of spanning trees

A graph is *vertex-transitive* when its symmetries carry any vertex to any other. Such a graph on
`n` vertices has a number `τ` of spanning trees with `n ∣ 2 τ`, and `n ∣ τ` as soon as `4 ∣ n`.

* `SimpleGraph.numSpanningTrees_eq_ncard`: Tau Ceti's count, on edge sets, is the count of the
  trees `T ≤ G`.
* `SimpleGraph.even_sum_degree_sub_degree`: in any finite graph, at any vertex `v`, the numbers of
  edges at `v` that a spanning tree leaves out add up, over all spanning trees, to an even number.
* `SimpleGraph.IsVertexTransitive.card_dvd_two_mul_numSpanningTrees`: `n ∣ 2 τ`.
* `SimpleGraph.IsVertexTransitive.card_dvd_numSpanningTrees_of_even_mul_degree`: `n ∣ τ` when `τ`
  or the degree is even; `…_of_even_degree` is the second case.
* `SimpleGraph.IsVertexTransitive.card_dvd_numSpanningTrees`: `n ∣ τ` when `4 ∣ n`.

The triangular prism (`n = 6`, `τ = 75`) shows that some hypothesis is needed.

**Sources.** The last statement is the Tree Divisibility Conjecture of L. Gillibert, *The Tree
Divisibility Conjecture* (note written with an AI model, 2026, unrefereed, 3 pp.), Conjecture 1,
p. 1,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/build/tree_divisibility_conjecture.pdf.
`n ∣ 2 τ`, for every `n`, is Proposition 1 of that note, p. 1, proved there with Sylow subgroups;
its Theorem 1, p. 2, proves the conjecture for the Cayley graphs of abelian groups. The proof below
of the conjecture and of Proposition 1 is that of yxchen-leo for Left to Solve
(`gillibert-tree-divisibility`), https://github.com/lefttosolve2/open-math-agents/pull/347547, file
`proofs/gillibert-tree-divisibility.lean`; the statement is by cenyejinxi,
https://github.com/lefttosolve2/open-math-agents/pull/346155; both Apache-2.0. The original asks
for a connected graph; a graph that is not connected has `τ = 0`, so only a vertex is asked for
here.

**The proof.** Fix a vertex `v`. Take a spanning tree `T` and an edge `vx` of the graph that `T`
leaves out. The path of `T` from `v` to `x` starts with an edge `vy`; exchange `vy` for `vx`. This
gives another spanning tree, which leaves `vy` out, and the same exchange leads back: the pairs
(tree, missing edge at `v`) go two by two. By symmetry the degrees of the trees at `v` add up to
the same number `D` at every vertex, so `n D = 2 (n - 1) τ`. As `n` and `n - 1` are coprime,
`n ∣ 2 τ`, and `n ∣ τ` if `D` is even. By the pairing `D` has the parity of `τ` times the degree of
the graph; if `4 ∣ n`, then `4 ∣ 2 τ`, so `τ` is even and so is `D`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} {T G : SimpleGraph V} {v x y z : V}

/-! ### Exchanging an edge at `v` -/

/-- The edges of `T` away from `v`, on the same vertices. -/
private def away (T : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := T.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := by constructor; rintro a b ⟨h, ha, hb⟩; exact ⟨h.symm, hb, ha⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

private theorem away_le (T : SimpleGraph V) (v y : V) : away T v ≤ T \ edge v y := by
  rintro a b ⟨h, ha, hb⟩
  exact ⟨h, by simp [edge_adj, ha, hb]⟩

private theorem exists_branch (ht : T.IsTree) (hne : x ≠ v) :
    ∃ y, T.Adj v y ∧ (away T v).Reachable y x := by
  have h := (reachable_iff_reflTransGen v x).mp (ht.connected v x)
  induction h with
  | refl => exact (hne rfl).elim
  | @tail a b _ e ih =>
    by_cases ha : a = v
    · subst a
      exact ⟨b, e, Reachable.rfl⟩
    obtain ⟨y, hy, h⟩ := ih ha
    exact ⟨y, hy, h.trans (Adj.reachable (G := away T v) ⟨e, ha, hne⟩)⟩

private theorem edge_le_of_adj (h : T.Adj v y) : edge v y ≤ T := by
  intro a b he
  rcases (edge_adj _ _ _ _).mp he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact h
  · exact h.symm

private theorem not_reachable_sdiff_edge (ht : T.IsTree) (hy : T.Adj v y) :
    ¬ (T \ edge v y).Reachable v y := by
  have hh : ((T \ edge v y) ⊔ edge v y).IsAcyclic := by
    rw [sdiff_sup_cancel (edge_le_of_adj hy)]
    exact ht.isAcyclic
  intro h
  have := (isAcyclic_sup_fromEdgeSet_iff.mp hh).2 h
  simp [sdiff_adj, edge_adj, hy.ne] at this

private theorem branch_unique (ht : T.IsTree) (hy : T.Adj v y) (hz : T.Adj v z)
    (h : (away T v).Reachable y z) : y = z := by
  by_contra hn
  have h1 : (T \ edge v y).Adj v z := ⟨hz, by simp [edge_adj, Ne.symm hn, hy.ne]⟩
  exact not_reachable_sdiff_edge ht hy (h1.reachable.trans (h.symm.mono (away_le T v y)))

private theorem connected_of_adj_reachable {T' : SimpleGraph V} (ht : T.Connected)
    (h : ∀ ⦃a b⦄, T.Adj a b → T'.Reachable a b) : T'.Connected := by
  refine @Connected.mk _ _ ?_ ht.nonempty
  intro a b
  have w := (reachable_iff_reflTransGen a b).mp (ht a b)
  induction w with
  | refl => exact .rfl
  | tail _ e ih => exact ih.trans (h e)

/-- `T` with the edge `vy` exchanged for `vx`. -/
private def exchange (T : SimpleGraph V) (v x y : V) : SimpleGraph V := (T \ edge v y) ⊔ edge v x

private theorem exchange_adj (h : v ≠ x) : (exchange T v x y).Adj v x :=
  Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩)

private theorem away_exchange (T : SimpleGraph V) (v x y : V) :
    away (exchange T v x y) v = away T v := by
  ext a b
  change ((exchange T v x y).Adj a b ∧ a ≠ v ∧ b ≠ v) ↔ T.Adj a b ∧ a ≠ v ∧ b ≠ v
  by_cases ha : a = v <;> by_cases hb : b = v <;>
    simp [exchange, sup_adj, sdiff_adj, edge_adj, ha, hb]

private theorem isTree_exchange (ht : T.IsTree) (hy : T.Adj v y) (hx : v ≠ x)
    (h : (away T v).Reachable y x) : (exchange T v x y).IsTree := by
  have u := h.mono (away_le T v y)
  refine ⟨connected_of_adj_reachable ht.connected ?_, ?_⟩
  · have hxy : (exchange T v x y).Reachable v y :=
      (exchange_adj hx).reachable.trans (u.symm.mono le_sup_left)
    intro a b hab
    by_cases he : (edge v y).Adj a b
    · rcases (edge_adj _ _ _ _).mp he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact hxy
      · exact hxy.symm
    exact Adj.reachable (Or.inl ⟨hab, he⟩)
  · exact (ht.isAcyclic.anti sdiff_le).sup_edge_of_not_reachable
      (fun hh => not_reachable_sdiff_edge ht hy (hh.trans u.symm))

private theorem exchange_exchange (hy : T.Adj v y) (hx : ¬ T.Adj v x) :
    exchange (exchange T v x y) v y x = T := by
  have hd : Disjoint T (edge v x) := by
    refine disjoint_iff_inf_le.mpr ?_
    rintro a b ⟨hab, hh⟩
    rcases (edge_adj _ _ _ _).mp hh with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact (hx hab).elim
    · exact (hx hab.symm).elim
  unfold exchange
  rw [sup_sdiff_distrib, sdiff_self, sup_bot_eq,
    (hd.mono_left (sdiff_le (a := T) (b := edge v y))).sdiff_eq_left,
    sdiff_sup_cancel (edge_le_of_adj hy)]

open Classical in
/-- The neighbour of `v` through which the tree `T` reaches `x`. -/
private noncomputable def firstNeighbor (T : SimpleGraph V) (v x : V) : V :=
  if h : ∃ y, T.Adj v y ∧ (away T v).Reachable y x then h.choose else v

private theorem firstNeighbor_spec (ht : T.IsTree) (hx : v ≠ x) :
    T.Adj v (firstNeighbor T v x) ∧ (away T v).Reachable (firstNeighbor T v x) x := by
  rw [firstNeighbor, dite_eq_left (exists_branch ht hx.symm)]
  exact (exists_branch ht hx.symm).choose_spec

private theorem exchange_spec (ht : T.IsTree) (hsub : T ≤ G) (hx : G.Adj v x)
    (hmiss : ¬ T.Adj v x) (hy : T.Adj v y) (h : (away T v).Reachable y x) :
    exchange T v x y ≤ G ∧ (exchange T v x y).IsTree ∧ ¬ (exchange T v x y).Adj v y ∧
      firstNeighbor (exchange T v x y) v y = x ∧ y ≠ x := by
  have ne : y ≠ x := fun e => hmiss (e ▸ hy)
  have hS := isTree_exchange ht hy hx.ne h
  refine ⟨sup_le (sdiff_le.trans hsub) (edge_le_of_adj hx), hS, ?_, ?_, ne⟩
  · simp [exchange, sup_adj, sdiff_adj, edge_adj, hy.ne, hx.ne, ne]
  · obtain ⟨ha, hb⟩ := firstNeighbor_spec hS hy.ne
    refine branch_unique hS ha (exchange_adj hx.ne) (hb.trans ?_)
    rw [away_exchange]
    exact h

/-! ### Spanning trees as graphs, and the pairing -/

section Count

variable [Fintype V]

open Classical in
/-- The spanning trees of `G` as graphs; Tau Ceti's `spanningTrees` holds their edge sets. -/
private noncomputable def treeGraphs (G : SimpleGraph V) : Finset (SimpleGraph V) :=
  {T | T ≤ G ∧ T.IsTree}

private theorem mem_treeGraphs : T ∈ treeGraphs G ↔ T ≤ G ∧ T.IsTree := by
  simp [treeGraphs]

private theorem card_treeGraphs (G : SimpleGraph V) [Fintype G.edgeSet] :
    #(treeGraphs G) = G.numSpanningTrees := by
  classical
  rw [numSpanningTrees_def]
  refine card_bij' (fun T _ => T.edgeFinset) (fun F _ => fromEdgeSet (F : Set (Sym2 V)))
    (fun T hT => ?_) (fun F hF => ?_) (fun T _ => ?_) (fun F hF => ?_)
  · exact (mem_treeGraphs.1 hT).2.edgeFinset_mem_spanningTrees (mem_treeGraphs.1 hT).1
  · rw [mem_spanningTrees] at hF
    exact mem_treeGraphs.2 ⟨(fromEdgeSet_le _).2
      (Set.sdiff_subset.trans fun e he => mem_edgeFinset.1 (hF.1 he)), hF.2⟩
  · simp
  · rw [mem_spanningTrees] at hF
    apply coe_injective
    rw [coe_edgeFinset, edgeSet_fromEdgeSet_of_subset fun e he => mem_edgeFinset.1 (hF.1 he)]

/-- The number of spanning trees counts the graphs `T ≤ G` on the same vertices that are trees
(the count used in the original statement). -/
theorem numSpanningTrees_eq_ncard (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.numSpanningTrees = {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard := by
  rw [← card_treeGraphs, ← Set.ncard_coe_finset]
  congr 1
  ext T
  simp [mem_treeGraphs]

open Classical in
/-- The pairs of a spanning tree and the far end of an edge at `v` that it leaves out. -/
private noncomputable def missing (G : SimpleGraph V) (v : V) : Finset (Σ _ : SimpleGraph V, V) :=
  (treeGraphs G).sigma fun T => G.neighborFinset v \ T.neighborFinset v

private theorem mem_missing : (⟨T, x⟩ : Σ _ : SimpleGraph V, V) ∈ missing G v ↔
    (T ≤ G ∧ T.IsTree) ∧ G.Adj v x ∧ ¬ T.Adj v x := by
  simp only [missing, mem_sigma, mem_treeGraphs, mem_sdiff, mem_neighborFinset]

/-- The pairing: exchange the missing edge for the first edge of the path it closes. -/
private noncomputable def flip (v : V) (a : Σ _ : SimpleGraph V, V) : Σ _ : SimpleGraph V, V :=
  ⟨exchange a.1 v a.2 (firstNeighbor a.1 v a.2), firstNeighbor a.1 v a.2⟩

private theorem flip_spec {a : Σ _ : SimpleGraph V, V} (ha : a ∈ missing G v) :
    flip v a ∈ missing G v ∧ flip v (flip v a) = a ∧ flip v a ≠ a := by
  obtain ⟨T, x⟩ := a
  obtain ⟨⟨hsub, ht⟩, hx, hm⟩ := mem_missing.mp ha
  obtain ⟨hy, h⟩ := firstNeighbor_spec ht hx.ne
  obtain ⟨hs, hs', hn, hf, ne⟩ := exchange_spec ht hsub hx hm hy h
  refine ⟨mem_missing.mpr ⟨⟨hs, hs'⟩, hsub hy, hn⟩, ?_, fun h => ne ?_⟩
  · simp only [flip]
    rw [hf, exchange_exchange hy hm]
  · exact congrArg (fun a : Σ _ : SimpleGraph V, V => a.2) h

private theorem even_card_missing (G : SimpleGraph V) (v : V) : Even #(missing G v) := by
  have e : (∑ _a ∈ missing G v, (1 : ZMod 2)) = 0 :=
    sum_involution (fun a _ => flip v a) (fun _ _ => by decide) (fun _ h _ => (flip_spec h).2.2)
      (fun _ h => (flip_spec h).1) (fun _ h => (flip_spec h).2.1)
  rw [even_iff_two_dvd]
  simpa only [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] using e

open Classical in
private theorem even_sum_sub (G : SimpleGraph V) (v : V) :
    Even (∑ T ∈ treeGraphs G, (G.degree v - T.degree v)) := by
  have h := even_card_missing G v
  rw [missing, card_sigma] at h
  convert h using 1
  refine sum_congr rfl fun T hT => ?_
  have hle : T.neighborFinset v ⊆ G.neighborFinset v := fun x hx => by
    rw [mem_neighborFinset] at hx ⊢
    exact (mem_treeGraphs.mp hT).1 hx
  rw [card_sdiff_of_subset hle, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

open Classical in
private theorem sum_sub_add_sum (G : SimpleGraph V) (v : V) :
    (∑ T ∈ treeGraphs G, (G.degree v - T.degree v)) + ∑ T ∈ treeGraphs G, T.degree v =
      #(treeGraphs G) * G.degree v := by
  rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun T hT => Nat.sub_add_cancel (degree_le_of_le (mem_treeGraphs.mp hT).1)

open Classical in
/-- **The missing edges go two by two.** At any vertex `v` of a finite graph, the numbers of edges
at `v` that a spanning tree leaves out add up, over the spanning trees, to an even number. -/
theorem even_sum_degree_sub_degree (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) :
    Even (∑ F ∈ G.spanningTrees,
      (G.degree v - (fromEdgeSet (F : Set (Sym2 V))).degree v)) := by
  convert even_sum_sub G v using 1
  refine sum_bij' (fun F _ => fromEdgeSet (F : Set (Sym2 V))) (fun T _ => T.edgeFinset)
    (fun F hF => ?_) (fun T hT => ?_) (fun F hF => ?_) (fun T _ => ?_) (fun F _ => by congr!)
  · rw [mem_spanningTrees] at hF
    exact mem_treeGraphs.2 ⟨(fromEdgeSet_le _).2
      (Set.sdiff_subset.trans fun e he => mem_edgeFinset.1 (hF.1 he)), hF.2⟩
  · exact (mem_treeGraphs.1 hT).2.edgeFinset_mem_spanningTrees (mem_treeGraphs.1 hT).1
  · rw [mem_spanningTrees] at hF
    apply coe_injective
    rw [coe_edgeFinset, edgeSet_fromEdgeSet_of_subset fun e he => mem_edgeFinset.1 (hF.1 he)]
  · simp

/-! ### Vertex-transitive graphs -/

private theorem comap_mem_treeGraphs (f : G ≃g G) (h : T ∈ treeGraphs G) :
    T.comap f ∈ treeGraphs G := by
  obtain ⟨hs, ht⟩ := mem_treeGraphs.mp h
  exact mem_treeGraphs.mpr
    ⟨fun _ _ ha => f.map_adj_iff.mp (hs ha), (Iso.comap f.toEquiv T).isTree_iff.mpr ht⟩

open Classical in
private theorem sum_degree_eq (h : G.IsVertexTransitive) (u v : V) :
    ∑ T ∈ treeGraphs G, T.degree u = ∑ T ∈ treeGraphs G, T.degree v := by
  obtain ⟨f, rfl⟩ := isVertexTransitive_iff.1 h v u
  exact sum_bij' (fun T _ => T.comap f) (fun T _ => T.comap f.symm)
    (fun _ h => comap_mem_treeGraphs f h) (fun _ h => comap_mem_treeGraphs f.symm h)
    (fun T _ => by ext a b; simp) (fun T _ => by ext a b; simp)
    (fun T _ => (Iso.comap f.toEquiv T).degree_eq v)

open Classical in
private theorem card_mul_sum_degree (h : G.IsVertexTransitive) (v : V) :
    Fintype.card V * ∑ T ∈ treeGraphs G, T.degree v =
      2 * (Fintype.card V - 1) * #(treeGraphs G) := by
  calc
    _ = ∑ _u : V, ∑ T ∈ treeGraphs G, T.degree v := by simp
    _ = ∑ u : V, ∑ T ∈ treeGraphs G, T.degree u :=
      sum_congr rfl fun u _ => sum_degree_eq h v u
    _ = ∑ T ∈ treeGraphs G, ∑ u, T.degree u := sum_comm
    _ = ∑ _T ∈ treeGraphs G, 2 * (Fintype.card V - 1) := by
      refine sum_congr rfl fun T ht => ?_
      rw [T.sum_degrees_eq_twice_card_edges, ← (mem_treeGraphs.mp ht).2.card_edgeFinset,
        Nat.add_sub_cancel]
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

namespace IsVertexTransitive

variable [Fintype G.edgeSet]

/-- **Up to a factor two.** The number of vertices of a vertex-transitive graph divides twice its
number of spanning trees. -/
theorem card_dvd_two_mul_numSpanningTrees [Nonempty V] (h : G.IsVertexTransitive) :
    Fintype.card V ∣ 2 * G.numSpanningTrees := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hc : (Fintype.card V).Coprime (Fintype.card V - 1) :=
    (Nat.coprime_self_sub_right (Fintype.card_pos_iff.2 ⟨v⟩)).mpr (Nat.coprime_one_right _)
  apply hc.dvd_of_dvd_mul_left
  rw [← card_treeGraphs, show ∀ a b : ℕ, a * (2 * b) = 2 * a * b by intros; ring,
    ← card_mul_sum_degree h v]
  exact dvd_mul_right _ _

/-- The number of vertices of a vertex-transitive graph divides its number of spanning trees
when that number, or the degree of the graph, is even. -/
theorem card_dvd_numSpanningTrees_of_even_mul_degree (h : G.IsVertexTransitive) (v : V)
    [Fintype (G.neighborSet v)] (he : Even (G.numSpanningTrees * G.degree v)) :
    Fintype.card V ∣ G.numSpanningTrees := by
  classical
  have hc : (Fintype.card V).Coprime (Fintype.card V - 1) :=
    (Nat.coprime_self_sub_right (Fintype.card_pos_iff.2 ⟨v⟩)).mpr (Nat.coprime_one_right _)
  have hsum := sum_sub_add_sum G v
  have heven := even_sum_sub G v
  have hD := card_mul_sum_degree h v
  rw [card_treeGraphs] at hsum hD
  have hD' : Even (∑ T ∈ treeGraphs G, T.degree v) := by
    refine (Nat.even_add.1 ?_).1 heven
    rw [hsum]
    convert he
  obtain ⟨k, hk⟩ := hD'
  apply hc.dvd_of_dvd_mul_left
  refine ⟨k, ?_⟩
  rw [hk] at hD
  linarith only [hD]

/-- The number of vertices of a vertex-transitive graph of even degree divides its number of
spanning trees. -/
theorem card_dvd_numSpanningTrees_of_even_degree (h : G.IsVertexTransitive) (v : V)
    [Fintype (G.neighborSet v)] (he : Even (G.degree v)) :
    Fintype.card V ∣ G.numSpanningTrees :=
  h.card_dvd_numSpanningTrees_of_even_mul_degree v (he.mul_left _)

/-- **Tree divisibility** (conjectured by L. Gillibert, proved by yxchen-leo). When the number of
vertices of a vertex-transitive graph is a multiple of four, it divides the number of spanning
trees. -/
theorem card_dvd_numSpanningTrees [Nonempty V] (h : G.IsVertexTransitive)
    (h4 : 4 ∣ Fintype.card V) : Fintype.card V ∣ G.numSpanningTrees := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨v⟩
  have h2 := h4.trans h.card_dvd_two_mul_numSpanningTrees
  have he : Even G.numSpanningTrees := Nat.even_iff.mpr (by omega)
  exact h.card_dvd_numSpanningTrees_of_even_mul_degree v (he.mul_right _)

end IsVertexTransitive

end Count

end SimpleGraph
