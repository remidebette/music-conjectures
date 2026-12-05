import Mathlib
import MusicConjectures.LeafExchange

/-!
# Tree-like multigraphs: spanning trees linked by leaf exchanges

`MusicConjectures.LeafExchange` links the spanning trees of a loopless multigraph with no cut
vertex by leaf exchanges (`leafEx_linked`). Here the hypothesis is weakened to the exact
condition of H. Broersma and Li Xueliang, "The connectivity of the leaf-exchange spanning tree
graph of a graph", Ars Combin. 43 (1996), pp. 225-231, Theorem 1 p. 226 (scan read 2026-12-03 and
rechecked by the bibliography 2026-12-04): the graph is *tree-like*, that is, every block that is
not a single edge holds at most one cut vertex. Their proofs are for simple graphs; the
introduction (p. 225) calls the analogues for multigraphs obvious and does not prove them. The
statement for multigraphs and both proofs here are ours: the sufficiency in this file, the
necessity in `MusicConjectures.TreeLikeNecessity` (`treeLike_iff_linked`).

**The condition, without blocks** (`TreeLike`). For every cut vertex `c` and every piece `K`
left when `c` is removed (a connected component of the rest): either one edge exactly joins `c`
to `K` (the block of `c` towards `K` is a bridge), or `K` with `c` has no cut vertex (it is one
block, and `c` is its only cut vertex). That this says the same as the block condition is argued
in the note and checked by `scripts/leaf_exchange.py --treelike`; Lean only uses this form.

**Main result** (`leafEx_linked_treeLike`): in a loopless tree-like multigraph, any two spanning
trees are linked by leaf exchanges. Proof, our own, by cutting at cut vertices:

- a piece `K` hung at `c` (`linked_branch`, by induction on its size): if `K` falls into several
  pieces at `c`, glue them at `c`; if one edge `f` joins `c` to `K`, glue `f` to the pieces hung
  at its other end; otherwise `K` with `c` has no cut vertex and Lovász's rooted lemma
  (`leafEx_linked_rooted`, his Theorem 2 of 1977) links its trees by leaf exchanges that never
  move `c`;
- two parts glued at one vertex `r` (`linked_glue`): a tree of the whole is a tree of each part
  (`decompose`), and a leaf exchange of one part at a leaf other than `r` is a leaf exchange of
  the whole (`leafExIn_union_right`).

Trees of a part are said inside the whole graph (`IsSTreeOn`, in
`MusicConjectures.LeafExchange`); the multigraph induced on a part (`subEnds`) is built only to
count the edges of a tree of a part (`card_le_on`).
-/

namespace MusicConjectures.LeafExchange

universe u v

section Defs

variable {W : Type u} {E : Type v} (ends : E → Sym2 W)

/-- **Tree-like** (the condition of Broersma and Li, said without blocks): for every cut vertex
`c` and every connected piece `K` left by removing it, either exactly one edge joins `c` to `K`,
or `K` with `c` has no cut vertex. -/
def TreeLike : Prop :=
  ∀ (c : W) (K : Set W), c ∉ K → K.Nonempty → (insert c K)ᶜ.Nonempty → Closed ends {c} K →
    (∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty → ¬ Closed ends {c} X) →
    (∃ f, ∀ g, (c ∈ ends g ∧ ∃ k ∈ K, k ∈ ends g) ↔ g = f) ∨ TwoConnOn ends (insert c K)

end Defs

section Sub

/-! ### The multigraph induced on a part -/

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

/-- The ends of an edge inside `A`, as vertices of `A`. -/
def subEnds (ends : E → Sym2 W) (A : Finset W) (f : {f : E // Inside ends (A : Set W) f}) :
    Sym2 {x // x ∈ A} :=
  (ends f.1).attachWith f.2

theorem map_subEnds {A : Finset W} (f : {f : E // Inside ends (A : Set W) f}) :
    (subEnds ends A f).map Subtype.val = ends f.1 :=
  Sym2.attachWith_map_subtypeVal _

theorem subEnds_eq {A : Finset W} {f : {f : E // Inside ends (A : Set W) f}} {a b : {x // x ∈ A}}
    (h : ends f.1 = s(a.1, b.1)) : subEnds ends A f = s(a, b) := by
  apply Sym2.map.injective Subtype.val_injective
  rw [map_subEnds, h, Sym2.map_mk]

/-- The edges of `T` inside `A`, as edges of the induced multigraph. -/
noncomputable def restrict (ends : E → Sym2 W) (A : Finset W) (T : Finset E) :
    Finset {f : E // Inside ends (A : Set W) f} :=
  haveI := Classical.decPred (Inside ends (A : Set W))
  T.subtype (Inside ends (A : Set W))

/-- Edges of the induced multigraph, back in the whole. -/
def liftE (ends : E → Sym2 W) (A : Finset W) (T : Finset {f : E // Inside ends (A : Set W) f}) :
    Finset E :=
  T.map (Function.Embedding.subtype _)

theorem mem_restrict {A : Finset W} {T : Finset E} {k : {f : E // Inside ends (A : Set W) f}} :
    k ∈ restrict ends A T ↔ k.1 ∈ T := by
  simp [restrict]

theorem mem_liftE {A : Finset W} {T : Finset {f : E // Inside ends (A : Set W) f}} {k : E} :
    k ∈ liftE ends A T ↔ ∃ hk : Inside ends (A : Set W) k, ⟨k, hk⟩ ∈ T := by
  simp [liftE, Finset.mem_map]

theorem liftE_restrict {A : Finset W} {T : Finset E} (hT : ∀ f ∈ T, Inside ends (A : Set W) f) :
    liftE ends A (restrict ends A T) = T := by
  ext k
  rw [mem_liftE]
  constructor
  · rintro ⟨hk, h⟩
    exact mem_restrict.mp h
  · intro h
    exact ⟨hT k h, mem_restrict.mpr h⟩

theorem card_restrict {A : Finset W} {T : Finset E} (hT : ∀ f ∈ T, Inside ends (A : Set W) f) :
    (restrict ends A T).card = T.card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  exact congrArg Finset.card (liftE_restrict hT)

/-- The edges of `T` inside `B`. -/
noncomputable def part (ends : E → Sym2 W) (B : Finset W) (T : Finset E) : Finset E :=
  liftE ends B (restrict ends B T)

theorem mem_part {B : Finset W} {T : Finset E} {k : E} :
    k ∈ part ends B T ↔ k ∈ T ∧ Inside ends (B : Set W) k := by
  rw [part, mem_liftE]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨mem_restrict.mp h, hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨hk, mem_restrict.mpr h⟩

theorem spans_restrict {A : Finset W} {T : Finset E} (hT : ∀ f ∈ T, Inside ends (A : Set W) f)
    (h : SpansOn ends (A : Set W) (T : Set E)) :
    Spans (subEnds ends A) (restrict ends A T : Set _) := by
  intro X' h1 h2
  obtain ⟨x, hx⟩ := h1
  obtain ⟨z, hz⟩ := h2
  obtain ⟨f, hf, a, b, hab, ha, hb⟩ := h (Subtype.val '' X')
    (by rintro _ ⟨y, -, rfl⟩; exact Finset.mem_coe.mpr y.2) ⟨x.1, x, hx, rfl⟩
    ⟨z.1, Finset.mem_coe.mpr z.2, fun ⟨y, hy, hyz⟩ => hz (by rwa [← Subtype.ext hyz])⟩
  obtain ⟨a', ha', rfl⟩ := ha
  have hin := hT f hf
  have hbA : b ∈ A := hin b (by rw [hab]; exact Sym2.mem_mk_right _ _)
  exact ⟨⟨f, hin⟩, mem_restrict.mpr hf, a', ⟨b, hbA⟩, subEnds_eq hab, ha',
    fun hb' => hb ⟨_, hb', rfl⟩⟩

/-- Edges connecting a part are at least its size minus one. -/
theorem card_le_on [DecidableEq W] {A : Finset W} {T : Finset E}
    (hT : ∀ f ∈ T, Inside ends (A : Set W) f) (h : SpansOn ends (A : Set W) (T : Set E)) :
    A.card ≤ T.card + 1 := by
  have := card_le_of_spans (spans_restrict hT h)
  rwa [Fintype.card_coe, card_restrict hT] at this

end Sub

section Glue

variable {W : Type u} {E : Type v} {ends : E → Sym2 W} [DecidableEq E]

/-- A part with one spanning tree only. -/
theorem linked_of_unique {A : Finset W} {f : E} (h : ∀ T, IsSTreeOn ends A T → T = {f})
    (Y : Set W) : Linked ends A Y := fun T T' hT hT' => by
  rw [h T hT, h T' hT']

/-- A leaf exchange of one part, at a leaf not touched by the edges `T₂` of the other part, is a
leaf exchange of the whole. -/
theorem leafExIn_union_right {Y : Set W} {S S' T₂ : Finset E} (h : LeafExIn ends Y S S')
    (h₂ : ∀ k ∈ T₂, ∀ y ∈ Y, y ∉ ends k) : LeafExIn ends Y (S ∪ T₂) (S' ∪ T₂) := by
  obtain ⟨y, hy, g, f, ⟨hg, hyg, hleaf⟩, hyf, rfl⟩ := h
  have hgT : g ∉ T₂ := fun hg2 => h₂ g hg2 y hy hyg
  refine ⟨y, hy, g, f, ⟨Finset.mem_union_left _ hg, hyg, ?_⟩, hyf, ?_⟩
  · intro k hk hyk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact hleaf k hk hyk
    · exact absurd hyk (h₂ k hk y hy)
  · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hgT, Finset.insert_union]

theorem leafExIn_union_left {Y : Set W} {S S' T₁ : Finset E} (h : LeafExIn ends Y S S')
    (h₁ : ∀ k ∈ T₁, ∀ y ∈ Y, y ∉ ends k) : LeafExIn ends Y (T₁ ∪ S) (T₁ ∪ S') := by
  rw [Finset.union_comm T₁ S, Finset.union_comm T₁ S']
  exact leafExIn_union_right h h₁

variable [Fintype W] [DecidableEq W]

omit [DecidableEq E] [Fintype W] in
/-- The edges of a spanning tree of `A = B ∪ C` that lie inside `B` connect `B`, when `B` and
`C` meet in `r` only and no edge joins `B` to `C` away from `r`. -/
theorem spansOn_part {A B C : Finset W} {r : W} (hA : A = B ∪ C) (hI : B ∩ C = {r})
    (hsep : ∀ f a b, ends f = s(a, b) → a ∈ B → a ≠ r → b ∈ C → b ≠ r → False)
    {T : Finset E} (hT : IsSTreeOn ends A T) :
    SpansOn ends (B : Set W) (part ends B T : Set E) := by
  have hmemA : ∀ x, x ∈ A ↔ x ∈ B ∨ x ∈ C := fun x => by rw [hA, Finset.mem_union]
  have hBC : ∀ x, x ∈ B → x ∈ C → x = r := fun x h1 h2 => by
    have : x ∈ B ∩ C := Finset.mem_inter.mpr ⟨h1, h2⟩
    rwa [hI, Finset.mem_singleton] at this
  have hrB : r ∈ B := (Finset.mem_inter.mp (hI ▸ Finset.mem_singleton_self r)).1
  -- an edge of `T` from a vertex of `B` to a vertex of `B` lies in the part
  have inB : ∀ f ∈ T, ∀ a b, ends f = s(a, b) → a ∈ B → b ∈ B → f ∈ part ends B T := by
    intro f hf a b hab ha hb
    refine mem_part.mpr ⟨hf, fun v hv => ?_⟩
    rw [hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_coe.mpr ha
    · exact Finset.mem_coe.mpr hb
  intro X hXB h1 h2
  obtain ⟨z, hzB, hzX⟩ := h2
  have hzB' : z ∈ B := Finset.mem_coe.mp hzB
  have hXA : ∀ x ∈ X, x ∈ A := fun x hx => (hmemA x).mpr (Or.inl (Finset.mem_coe.mp (hXB hx)))
  by_cases hrX : r ∈ X
  · have hzC : z ∉ C := fun h => hzX (hBC z hzB' h ▸ hrX)
    obtain ⟨f, hf, a, b, hab, ha, hb⟩ := hT.2.1 (X ∪ (C : Set W))
      (by
        rintro x (hx | hx)
        · exact Finset.mem_coe.mpr (hXA x hx)
        · exact Finset.mem_coe.mpr ((hmemA x).mpr (Or.inr (Finset.mem_coe.mp hx))))
      (h1.mono Set.subset_union_left)
      ⟨z, Finset.mem_coe.mpr ((hmemA z).mpr (Or.inl hzB')), by
        rintro (h | h)
        · exact hzX h
        · exact hzC (Finset.mem_coe.mp h)⟩
    have hbA : b ∈ A := Finset.mem_coe.mp (hT.1 f hf b (by rw [hab]; exact Sym2.mem_mk_right _ _))
    simp only [Set.mem_union, not_or, Finset.mem_coe] at hb
    have hbB : b ∈ B := ((hmemA b).mp hbA).resolve_right hb.2
    have hbr : b ≠ r := fun h => hb.1 (h ▸ hrX)
    have haX : a ∈ X := by
      rcases ha with ha | ha
      · exact ha
      · by_contra haX
        have har : a ≠ r := fun h => haX (h ▸ hrX)
        exact hsep f b a (by rw [hab, Sym2.eq_swap]) hbB hbr (Finset.mem_coe.mp ha) har
    exact ⟨f, inB f hf a b hab (Finset.mem_coe.mp (hXB haX)) hbB, a, b, hab, haX, hb.1⟩
  · obtain ⟨f, hf, a, b, hab, ha, hb⟩ := hT.2.1 X
      (fun x hx => Finset.mem_coe.mpr (hXA x hx)) h1
      ⟨z, Finset.mem_coe.mpr ((hmemA z).mpr (Or.inl hzB')), hzX⟩
    have haB : a ∈ B := Finset.mem_coe.mp (hXB ha)
    have hbA : b ∈ A := Finset.mem_coe.mp (hT.1 f hf b (by rw [hab]; exact Sym2.mem_mk_right _ _))
    have hbB : b ∈ B := by
      rcases (hmemA b).mp hbA with h | h
      · exact h
      · by_contra hbB
        exact hsep f a b hab haB (fun h' => hrX (h' ▸ ha)) h (fun h' => hbB (h' ▸ hrB))
    exact ⟨f, inB f hf a b hab haB hbB, a, b, hab, ha, hb⟩

omit [Fintype W] in
/-- **A spanning tree of two parts glued at a vertex** is a spanning tree of each part. -/
theorem decompose (hl : Loopless ends) {A B C : Finset W} {r : W} (hA : A = B ∪ C)
    (hI : B ∩ C = {r})
    (hsep : ∀ f a b, ends f = s(a, b) → a ∈ B → a ≠ r → b ∈ C → b ≠ r → False)
    {T : Finset E} (hT : IsSTreeOn ends A T) :
    IsSTreeOn ends B (part ends B T) ∧ IsSTreeOn ends C (part ends C T) ∧
      part ends B T ∪ part ends C T = T := by
  have hsep' : ∀ f a b, ends f = s(a, b) → a ∈ C → a ≠ r → b ∈ B → b ≠ r → False :=
    fun f a b hab ha har hb hbr => hsep f b a (by rw [hab, Sym2.eq_swap]) hb hbr ha har
  have sB := spansOn_part hA hI hsep hT
  have sC := spansOn_part (hA.trans (Finset.union_comm B C)) ((Finset.inter_comm C B).trans hI)
    hsep' hT
  have iB : ∀ f ∈ part ends B T, Inside ends (B : Set W) f := fun f hf => (mem_part.mp hf).2
  have iC : ∀ f ∈ part ends C T, Inside ends (C : Set W) f := fun f hf => (mem_part.mp hf).2
  have c1 := card_le_on iB sB
  have c2 := card_le_on iC sC
  have hdisj : Disjoint (part ends B T) (part ends C T) := by
    rw [Finset.disjoint_left]
    intro k hkB hkC
    obtain ⟨a, b, hab, hk⟩ := exists_ends hl k
    have hr : ∀ x ∈ ends k, x = r := by
      intro x hx
      have : x ∈ B ∩ C := Finset.mem_inter.mpr
        ⟨Finset.mem_coe.mp ((mem_part.mp hkB).2 x hx), Finset.mem_coe.mp ((mem_part.mp hkC).2 x hx)⟩
      rwa [hI, Finset.mem_singleton] at this
    exact hab ((hr a (by rw [hk]; exact Sym2.mem_mk_left _ _)).trans
      (hr b (by rw [hk]; exact Sym2.mem_mk_right _ _)).symm)
  have hsub : part ends B T ∪ part ends C T ⊆ T := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact (mem_part.mp h).1
    · exact (mem_part.mp h).1
  have hcU := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  have hBC : B.card + C.card = A.card + 1 := by
    have := Finset.card_union_add_card_inter B C
    rw [← hA, hI, Finset.card_singleton] at this
    omega
  have hTc := hT.2.2
  refine ⟨⟨iB, sB, by omega⟩, ⟨iC, sC, by omega⟩, ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

omit [Fintype W] in
/-- **Gluing two parts at a vertex `r`**: if the trees of each part are linked by leaf
exchanges with leaves away from `r`, so are the trees of the whole. -/
theorem linked_glue (hl : Loopless ends) {A B C : Finset W} {r : W} (hA : A = B ∪ C)
    (hI : B ∩ C = {r})
    (hsep : ∀ f a b, ends f = s(a, b) → a ∈ B → a ≠ r → b ∈ C → b ≠ r → False)
    {Y₁ Y₂ : Set W} (hY₁ : Y₁ ⊆ (B : Set W) \ {r}) (hY₂ : Y₂ ⊆ (C : Set W) \ {r})
    (h₁ : Linked ends B Y₁) (h₂ : Linked ends C Y₂) : Linked ends A (Y₁ ∪ Y₂) := by
  intro T T' hT hT'
  obtain ⟨hB, hC, hU⟩ := decompose hl hA hI hsep hT
  obtain ⟨hB', hC', hU'⟩ := decompose hl hA hI hsep hT'
  have hBC : ∀ x, x ∈ B → x ∈ C → x = r := fun x h1 h2 => by
    have : x ∈ B ∩ C := Finset.mem_inter.mpr ⟨h1, h2⟩
    rwa [hI, Finset.mem_singleton] at this
  have avoidC : ∀ S : Finset E, (∀ k ∈ S, Inside ends (C : Set W) k) →
      ∀ k ∈ S, ∀ y ∈ Y₁, y ∉ ends k := by
    intro S hS k hk y hy hyk
    obtain ⟨hyB, hyr⟩ := hY₁ hy
    exact hyr (hBC y (Finset.mem_coe.mp hyB) (Finset.mem_coe.mp (hS k hk y hyk)))
  have avoidB : ∀ S : Finset E, (∀ k ∈ S, Inside ends (B : Set W) k) →
      ∀ k ∈ S, ∀ y ∈ Y₂, y ∉ ends k := by
    intro S hS k hk y hy hyk
    obtain ⟨hyC, hyr⟩ := hY₂ hy
    exact hyr (hBC y (Finset.mem_coe.mp (hS k hk y hyk)) (Finset.mem_coe.mp hyC))
  have c1 : Relation.ReflTransGen (LeafExIn ends (Y₁ ∪ Y₂))
      (part ends B T ∪ part ends C T) (part ends B T' ∪ part ends C T) :=
    Relation.ReflTransGen.lift (· ∪ part ends C T)
      (fun _ _ h => (leafExIn_union_right h (avoidC _ hC.1)).mono Set.subset_union_left) _ _
      (h₁ _ _ hB hB')
  have c2 : Relation.ReflTransGen (LeafExIn ends (Y₁ ∪ Y₂))
      (part ends B T' ∪ part ends C T) (part ends B T' ∪ part ends C T') :=
    Relation.ReflTransGen.lift (part ends B T' ∪ ·)
      (fun _ _ h => (leafExIn_union_left h (avoidB _ hB'.1)).mono Set.subset_union_right) _ _
      (h₂ _ _ hC hC')
  have := c1.trans c2
  rwa [hU, hU'] at this

end Glue

section Main

variable {W : Type u} {E : Type v} {ends : E → Sym2 W} [Fintype W] [DecidableEq W]
  [DecidableEq E]

/-- **A piece hung at a cut vertex.** If `A` holds `r`, the rest of `A` is closed once `r` is
removed, and either something lies outside `A` or the rest of `A` falls apart at `r` (so `r` is
a cut vertex in both cases), then in a tree-like multigraph the spanning trees of `A` are linked
by leaf exchanges never at `r`. By induction on the size of `A`. -/
theorem linked_branch (hl : Loopless ends) (htl : TreeLike ends) :
    ∀ (n : ℕ) (A : Finset W) (r : W), A.card = n → r ∈ A → ((A : Set W)ᶜ.Nonempty ∨
      ∃ X ⊆ (A : Set W) \ {r}, X.Nonempty ∧ (((A : Set W) \ {r}) \ X).Nonempty ∧
        Closed ends {r} X) →
      ((A : Set W) \ {r}).Nonempty → Closed ends {r} ((A : Set W) \ {r}) →
      Linked ends A ((A : Set W) \ {r}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A r hn hr hAc hK hKc
  classical
  set K : Set W := (A : Set W) \ {r} with hKdef
  by_cases hsplit : ∃ X ⊆ K, X.Nonempty ∧ (K \ X).Nonempty ∧ Closed ends {r} X
  · -- the rest falls into two pieces at `r`: glue them
    obtain ⟨X, hXK, hXn, hXr, hXc⟩ := hsplit
    have hrX : r ∉ X := fun h => (hXK h).2 rfl
    let Xf : Finset W := A.filter (· ∈ X)
    have hmXf : ∀ x, x ∈ Xf ↔ x ∈ X := fun x => by
      simp only [Xf, Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx => Finset.mem_coe.mp (hXK hx).1
    let B : Finset W := insert r Xf
    let C : Finset W := A \ Xf
    have hmB : ∀ x, x ∈ B ↔ x = r ∨ x ∈ X := fun x => by
      simp only [B, Finset.mem_insert, hmXf]
    have hmC : ∀ x, x ∈ C ↔ x ∈ A ∧ x ∉ X := fun x => by
      simp only [C, Finset.mem_sdiff, hmXf]
    have hA : A = B ∪ C := by
      ext x
      rw [Finset.mem_union, hmB, hmC]
      constructor
      · intro hx
        by_cases h : x ∈ X
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨hx, h⟩
      · rintro ((rfl | h) | ⟨h, -⟩)
        · exact hr
        · exact Finset.mem_coe.mp (hXK h).1
        · exact h
    have hI : B ∩ C = {r} := by
      ext x
      rw [Finset.mem_inter, hmB, hmC, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | h, -, h'⟩
        · rfl
        · exact absurd h h'
      · rintro rfl
        exact ⟨Or.inl rfl, hr, hrX⟩
    have hsep : ∀ f a b, ends f = s(a, b) → a ∈ B → a ≠ r → b ∈ C → b ≠ r → False := by
      intro f a b hab ha har hb hbr
      have haX := ((hmB a).mp ha).resolve_left har
      rcases hXc f a b hab haX with h | h
      · exact ((hmC b).mp hb).2 h
      · exact hbr h
    have hBr : (B : Set W) \ {r} = X := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, hmB, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · intro h
        exact ⟨Or.inr h, fun h' => hrX (h' ▸ h)⟩
    have hCr : (C : Set W) \ {r} = K \ X := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, hmC, hKdef, Set.mem_singleton_iff]
      tauto
    obtain ⟨z, hzK, hzX⟩ := hXr
    obtain ⟨y, hy⟩ := hXn
    have hlt1 : B.card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
      · rcases (hmB x).mp hx with rfl | h
        · exact hr
        · exact Finset.mem_coe.mp (hXK h).1
      · rcases (hmB z).mp (h (Finset.mem_coe.mp hzK.1)) with h' | h'
        · exact hzK.2 h'
        · exact hzX h'
    have hlt2 : C.card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact ((hmC y).mp (h (Finset.mem_coe.mp (hXK hy).1))).2 hy
    have hBA : B ⊆ A := by
      rw [hA]
      exact Finset.subset_union_left
    have hCA : C ⊆ A := Finset.sdiff_subset
    have h1 := ih _ hlt1 B r rfl (Finset.mem_insert_self _ _)
      (Or.inl ⟨z, fun h => ((hmB z).mp (Finset.mem_coe.mp h)).elim hzK.2 hzX⟩)
      (by rw [hBr]; exact ⟨y, hy⟩) (by rw [hBr]; exact hXc)
    have hCrK : Closed ends {r} (K \ X) := by
      intro f a b hab ha
      rcases hKc f a b hab ha.1 with h | h
      · by_cases hbX : b ∈ X
        · rcases hXc f b a (by rw [hab, Sym2.eq_swap]) hbX with h' | h'
          · exact absurd h' ha.2
          · exact absurd h' ha.1.2
        · exact Or.inl ⟨h, hbX⟩
      · exact Or.inr h
    have h2 := ih _ hlt2 C r rfl ((hmC r).mpr ⟨hr, hrX⟩)
      (Or.inl ⟨y, fun h => ((hmC y).mp (Finset.mem_coe.mp h)).2 hy⟩)
      (by rw [hCr]; exact ⟨z, hzK, hzX⟩) (by rw [hCr]; exact hCrK)
    refine (linked_glue hl hA hI hsep le_rfl le_rfl h1 h2).mono ?_
    rintro x (⟨hx, hxr⟩ | ⟨hx, hxr⟩)
    · exact ⟨Finset.mem_coe.mpr (hBA (Finset.mem_coe.mp hx)), hxr⟩
    · exact ⟨Finset.mem_coe.mpr (hCA (Finset.mem_coe.mp hx)), hxr⟩
  · -- the rest is one piece `K`
    have hconnK : ∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty → ¬ Closed ends {r} X :=
      fun X h1 h2 h3 h4 => hsplit ⟨X, h1, h2, h3, h4⟩
    have hins : insert r K = (A : Set W) := by
      ext x
      simp only [hKdef, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨h, -⟩)
        · exact hr
        · exact h
      · intro h
        by_cases hxr : x = r
        · exact Or.inl hxr
        · exact Or.inr ⟨h, hxr⟩
    have hrK : r ∉ K := fun h => h.2 rfl
    rcases htl r K hrK hK (by rw [hins]; exact hAc.resolve_right hsplit) hKc hconnK with ⟨f, hf⟩ | h2
    · -- one edge `f` joins `r` to `K`
      obtain ⟨hrf, k0, hk0K, hk0f⟩ := (hf f).mpr rfl
      have hk0r : k0 ≠ r := fun h => hk0K.2 h
      have hk0A : k0 ∈ A := Finset.mem_coe.mp hk0K.1
      have only : ∀ g, r ∈ ends g → ∀ b ∈ K, b ∈ ends g → g = f :=
        fun g h1 b hb h2 => (hf g).mp ⟨h1, b, hb, h2⟩
      have hfe : ends f = s(r, k0) := by
        obtain ⟨x, -, hx⟩ := exists_other hl hrf
        rw [hx] at hk0f ⊢
        rcases Sym2.mem_iff.mp hk0f with h | h
        · exact absurd h hk0r
        · rw [h]
      have honf : ∀ b, b ∈ ends f → b = r ∨ b = k0 := by
        intro b hb
        rw [hfe, Sym2.mem_iff] at hb
        exact hb
      -- the two ends of `f` carry one tree only
      have uniq : ∀ T, IsSTreeOn ends {r, k0} T → T = {f} := by
        intro T hT
        have hc : T.card = 1 := by
          have := hT.2.2
          rw [Finset.card_pair hk0r.symm] at this
          omega
        obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hc
        have hin := hT.1 g (Finset.mem_singleton_self g)
        obtain ⟨a, b, hab, hg⟩ := exists_ends hl g
        have ha := Finset.mem_coe.mp (hin a (by rw [hg]; exact Sym2.mem_mk_left _ _))
        have hb := Finset.mem_coe.mp (hin b (by rw [hg]; exact Sym2.mem_mk_right _ _))
        rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hga : a ∈ ends g := by rw [hg]; exact Sym2.mem_mk_left _ _
        have hgb : b ∈ ends g := by rw [hg]; exact Sym2.mem_mk_right _ _
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rw [only g hga _ hk0K hgb]
        · rw [only g hgb _ hk0K hga]
        · exact absurd rfl hab
      by_cases hKk : K = {k0}
      · have hAeq : A = {r, k0} := by
          apply Finset.coe_injective
          rw [← hins, hKk, Finset.coe_pair]
        rw [hAeq]
        exact linked_of_unique uniq _
      · obtain ⟨k1, hk1K, hk1⟩ : ∃ k1 ∈ K, k1 ≠ k0 := by
          by_contra hno
          push Not at hno
          exact hKk (Set.Subset.antisymm (fun x hx => hno x hx) (Set.singleton_subset_iff.mpr hk0K))
        -- glue `f` to the pieces hung at `k0`
        have hA : A = {r, k0} ∪ A.erase r := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · intro hx
            by_cases hxr : x = r
            · exact Or.inl (Or.inl hxr)
            · exact Or.inr ⟨hxr, hx⟩
          · rintro ((rfl | rfl) | ⟨-, h⟩)
            · exact hr
            · exact hk0A
            · exact h
        have hI : ({r, k0} : Finset W) ∩ A.erase r = {k0} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | rfl, h, -⟩
            · exact absurd rfl h
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hk0r, hk0A⟩
        have hsep : ∀ g a b, ends g = s(a, b) → a ∈ ({r, k0} : Finset W) → a ≠ k0 →
            b ∈ A.erase r → b ≠ k0 → False := by
          intro g a b hab ha hak hb hbk
          rw [Finset.mem_insert, Finset.mem_singleton] at ha
          obtain rfl := ha.resolve_right hak
          obtain ⟨hbr, hbA⟩ := Finset.mem_erase.mp hb
          have := only g (by rw [hab]; exact Sym2.mem_mk_left _ _) b
            ⟨Finset.mem_coe.mpr hbA, hbr⟩ (by rw [hab]; exact Sym2.mem_mk_right _ _)
          subst this
          rcases honf b (by rw [hab]; exact Sym2.mem_mk_right _ _) with h | h
          · exact hbr h
          · exact hbk h
        have hlt : (A.erase r).card < n := hn ▸ Finset.card_erase_lt_of_mem hr
        have hcl : Closed ends {k0} ((A.erase r : Finset W) \ {k0} : Set W) := by
          intro g a b hab ha
          simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff] at ha
          have haK : a ∈ K := ⟨Finset.mem_coe.mpr ha.1.2, ha.1.1⟩
          rcases hKc g a b hab haK with h | h
          · by_cases hbk : b = k0
            · exact Or.inr hbk
            · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h.2, Finset.mem_coe.mp h.1⟩),
                hbk⟩
          · exfalso
            have hgf := only g (by rw [hab, Set.mem_singleton_iff.mp h]; exact Sym2.mem_mk_right _ _)
              a haK (by rw [hab]; exact Sym2.mem_mk_left _ _)
            subst hgf
            rcases honf a (by rw [hab]; exact Sym2.mem_mk_left _ _) with h' | h'
            · exact ha.1.1 h'
            · exact ha.2 h'
        have h2 := ih _ hlt (A.erase r) k0 rfl (Finset.mem_erase.mpr ⟨hk0r, hk0A⟩)
          (Or.inl ⟨r, fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp h)).1 rfl⟩)
          ⟨k1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hk1K.2, Finset.mem_coe.mp hk1K.1⟩), hk1⟩
          hcl
        refine (linked_glue hl hA hI hsep (Set.empty_subset _) le_rfl
          (linked_of_unique uniq ∅) h2).mono ?_
        rintro x (hx | ⟨hx, -⟩)
        · exact absurd hx (Set.notMem_empty x)
        · obtain ⟨hxr, hxA⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
          exact ⟨Finset.mem_coe.mpr hxA, hxr⟩
    · -- `K` with `r` has no cut vertex
      rw [hins] at h2
      exact linked_of_twoConnOn hr h2

/-- **Leaf exchanges in a tree-like multigraph** (the sufficiency in Theorem 1 of Broersma and
Li, with parallel edges allowed): in a loopless tree-like multigraph, any two spanning trees are
linked by leaf exchanges. -/
theorem leafEx_linked_treeLike (hl : Loopless ends) (htl : TreeLike ends) {T T' : Finset E}
    (hT : IsSTree ends T) (hT' : IsSTree ends T') : Relation.ReflTransGen (LeafEx ends) T T' := by
  by_cases h2c : TwoConn ends
  · exact leafEx_linked h2c hT hT'
  -- a cut vertex `c`: all vertices form a piece hung at `c`
  obtain ⟨c, hcut⟩ : ∃ c, ¬ SepFree ends {c} := by
    by_contra h
    push Not at h
    exact h2c ⟨hT.1.sepFree, h⟩
  simp only [SepFree, not_forall, not_not, exists_prop] at hcut
  obtain ⟨X, hXd, hXn, ⟨z, hz⟩, hXc⟩ := hcut
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
  have hXc' : ∀ x ∈ X, x ≠ c := fun x hx e => Set.disjoint_left.mp hXd hx e
  have hmK : ∀ x, x ∈ ((Finset.univ : Finset W) : Set W) \ {c} ↔ x ≠ c := by simp
  have := linked_branch hl htl _ Finset.univ c rfl (Finset.mem_univ c)
    (Or.inr ⟨X, fun x hx => (hmK x).mpr (hXc' x hx), hXn, ⟨z, (hmK z).mpr hz.2, hz.1⟩, hXc⟩)
    (hXn.mono fun x hx => (hmK x).mpr (hXc' x hx))
    (fun _ _ b _ _ => (em (b = c)).elim Or.inr fun hb => Or.inl ((hmK b).mpr hb))
    T T' (isSTreeOn_univ hT) (isSTreeOn_univ hT')
  exact Relation.ReflTransGen.lift id (fun _ _ h => LeafExIn.leafEx h) _ _ this

end Main

section Symmetric

/-! ### No cut vertex from symmetry -/

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

/-- A bijection of the vertices that carries every edge onto an edge (or onto one vertex)
carries a vertex that is not a cut vertex to one that is not. -/
theorem SepFree.equiv (σ : W ≃ W)
    (hσ : ∀ f a b, ends f = s(a, b) → σ a = σ b ∨ ∃ f', ends f' = s(σ a, σ b)) {o : W}
    (h : SepFree ends {o}) : SepFree ends {σ o} := by
  intro X hd h1 h2 hc
  apply h (σ ⁻¹' X)
  · rw [Set.disjoint_left]
    intro x hx hxo
    rw [Set.mem_singleton_iff.mp hxo] at hx
    exact Set.disjoint_left.mp hd hx rfl
  · obtain ⟨x, hx⟩ := h1
    exact ⟨σ.symm x, by simpa using hx⟩
  · obtain ⟨z, hz⟩ := h2
    refine ⟨σ.symm z, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff,
      Equiv.apply_symm_apply, not_or] at hz ⊢
    exact ⟨hz.1, fun h => hz.2 (by rw [← h, Equiv.apply_symm_apply])⟩
  · intro f a b hab ha
    rcases hσ f a b hab with h' | ⟨f', hf'⟩
    · exact Or.inl (show σ b ∈ X from h' ▸ ha)
    · rcases hc f' (σ a) (σ b) hf' ha with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (σ.injective (Set.mem_singleton_iff.mp h''))

/-- A finite connected multigraph has a vertex that is not a cut vertex (Mathlib: a connected
finite graph has a vertex whose removal leaves it connected). -/
theorem exists_sepFree_singleton [Fintype W] [Nonempty W] (h : SepFree ends ∅) :
    ∃ o, SepFree ends {o} := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · obtain ⟨o⟩ := ‹Nonempty W›
    refine ⟨o, fun X hd h1 _ _ => ?_⟩
    obtain ⟨x, hx⟩ := h1
    exact Set.disjoint_left.mp hd hx (Subsingleton.elim x o)
  · have hspan : Spans ends (Set.univ : Set E) := by
      intro X h1 h2
      have := h X (Set.disjoint_empty X) h1 (by simpa using h2)
      simp only [Closed, not_forall, Set.mem_empty_iff_false, or_false] at this
      obtain ⟨f, a, b, hf, ha, hb⟩ := this
      exact ⟨f, trivial, a, b, hf, ha, hb⟩
    obtain ⟨v, hv⟩ :=
      (connected_of_spans hspan).exists_connected_induce_compl_singleton_of_finite_nontrivial
    refine ⟨v, fun X hd h1 h2 hc => ?_⟩
    obtain ⟨x, hx⟩ := h1
    obtain ⟨z, hz⟩ := h2
    have hxv : x ≠ v := fun e => Set.disjoint_left.mp hd hx e
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_of_connected hv
      (X := {y : ({v}ᶜ : Set W) | y.1 ∈ X}) ⟨⟨x, hxv⟩, hx⟩ ⟨⟨z, hz.2⟩, hz.1⟩
    have hadj := SimpleGraph.induce_adj.mp hab
    rw [sg, SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨f, -, hf⟩, -⟩ := hadj
    rcases hc f a.1 b.1 hf ha with h' | h'
    · exact hb h'
    · exact b.2 h'

/-- **A connected multigraph whose symmetries move any vertex to any other has no cut
vertex.** -/
theorem twoConn_of_transitive [Fintype W] (h : SepFree ends ∅)
    (htr : ∀ o o' : W, ∃ σ : W ≃ W,
      (∀ f a b, ends f = s(a, b) → σ a = σ b ∨ ∃ f', ends f' = s(σ a, σ b)) ∧ σ o = o') :
    TwoConn ends := by
  refine ⟨h, fun o' => ?_⟩
  have : Nonempty W := ⟨o'⟩
  obtain ⟨o, ho⟩ := exists_sepFree_singleton h
  obtain ⟨σ, hσ, rfl⟩ := htr o o'
  exact ho.equiv σ hσ

end Symmetric

end MusicConjectures.LeafExchange
