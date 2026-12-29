module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseUpper

/-!
# Independent sets of sparse hypergraphs: around one vertex

The second half of the proof of Verstraëte and Wilson (see `LocallySparseUpper.lean`) fixes a
vertex `v` and sorts the independent sets `I` by what they are away from `v`: by the set
`J = I ∖ (N ∪ {v})`, where `N = nbhd E v` is the set of vertices that share an edge with `v`.
This file holds the combinatorics of that step, for a linear hypergraph with no 3-cycle
(`SparseHypergraph.IsCycleFree`, edges of any sizes); the last statement is for edges of 4
vertices (`SparseHypergraph.IsLocallySparse`).

* `IsCycleFree.eq_of_mem_nbhd`: an edge not through `v` has at most one vertex in `N`.
* `IsCycleFree.filter_notMem_eq_image`, `IsCycleFree.filter_mem_eq_image`: the
  independent sets with a given `J` are the sets `J ∪ T`, `T` any set of *free* vertices
  (vertices `x` of `N` with `J ∪ {x}` independent), and those sets with `v` added when `T`
  contains no edge through `v` minus `v`.
* `IsCycleFree.card_shadow_union`: the pairs and triples inside an edge that `T` adds to a
  set `X` away from `N` are those added by the parts of `T` on each edge through `v`, each
  counted once.
* `IsCycleFree.shadow_insert`: adding `v` to a set away from `N` adds no pair and no triple.
* `IsCycleFree.card_shadow_insert_le`: adding `v` to `J ∪ S` adds at most
  `C(|S|, k - 1)` sets of `k` vertices inside an edge.
* `IsLocallySparse.sum_partGain_le_gain`: what `v` counts for, when it is not in `J ∪ T`, is at
  least the sum over the edges through `v` of `δ²`, `δ`, `1` for a part of 1, 2, 3 vertices.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: section 3.3,
  pp. 5–6 (the sets `I_v`, `ω_e` and the weights of Claim 3).
* `notes/problems/green31-hypergraph-theorem.md`, points 6 to 9 (the proof followed here).
-/

@[expose] public section

open Finset

namespace SparseHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A linear hypergraph with no 3-cycle, with edges of any sizes: two edges have at most one
common vertex, and no three edges `e, f, g` have distinct vertices `a ∈ e ∩ f`, `b ∈ f ∩ g`,
`c ∈ g ∩ e`. -/
structure IsCycleFree (E : Finset (Finset V)) : Prop where
  inter_le : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1
  no_cycle : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, e ≠ f → f ≠ g → g ≠ e →
    ∀ a ∈ e ∩ f, ∀ b ∈ f ∩ g, ∀ c ∈ g ∩ e, a ≠ b → b ≠ c → c ≠ a → False

/-- A linear hypergraph with edges of 4 vertices and no 3-cycle. -/
structure IsLocallySparse (E : Finset (Finset V)) : Prop extends IsCycleFree E where
  card_eq : ∀ e ∈ E, #e = 4

/-- The edges through `v`. -/
def edgesAt (E : Finset (Finset V)) (v : V) : Finset (Finset V) := E.filter (v ∈ ·)

/-- The vertices other than `v` that share an edge with `v`. -/
def nbhd (E : Finset (Finset V)) (v : V) : Finset V := (edgesAt E v).biUnion (·.erase v)

/-- The free vertices of the edge `e` through `v`: those `x ≠ v` with `J ∪ {x}` independent. -/
def freePart (E : Finset (Finset V)) (J : Finset V) (v : V) (e : Finset V) : Finset V :=
  (e.erase v).filter fun x => insert x J ∈ indepSets E

/-- The free vertices around `v`. -/
def freeSet (E : Finset (Finset V)) (J : Finset V) (v : V) : Finset V :=
  (edgesAt E v).biUnion (freePart E J v)

/-- What a part of `s` vertices on an edge through `v` counts for: `δ²`, `δ`, `1` for
`s = 1, 2, 3`. -/
noncomputable def partGain (δ : ℝ) (s : ℕ) : ℝ :=
  δ ^ 2 * (if s = 1 then 1 else 0) + δ * (if s = 2 then 1 else 0) + (if s = 3 then 1 else 0)

variable {E : Finset (Finset V)} {v : V}

omit [Fintype V] in
lemma mem_edgesAt {e : Finset V} : e ∈ edgesAt E v ↔ e ∈ E ∧ v ∈ e := Finset.mem_filter

omit [Fintype V] in
lemma notMem_nbhd : v ∉ nbhd E v := by
  intro h
  obtain ⟨e, -, hve⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_erase.mp hve).1 rfl

omit [Fintype V] in
lemma mem_nbhd_of_mem {e : Finset V} (he : e ∈ edgesAt E v) {x : V} (hx : x ∈ e.erase v) :
    x ∈ nbhd E v := Finset.mem_biUnion.mpr ⟨e, he, hx⟩

lemma freePart_subset (J : Finset V) (e : Finset V) : freePart E J v e ⊆ e.erase v :=
  Finset.filter_subset _ _

lemma freeSet_subset_nbhd (J : Finset V) : freeSet E J v ⊆ nbhd E v :=
  Finset.biUnion_mono fun _ _ => freePart_subset J _

lemma indepSets_of_subset {I K : Finset V} (hI : I ∈ indepSets E) (hK : K ⊆ I) :
    K ∈ indepSets E :=
  mem_indepSets.mpr fun e he hsub => mem_indepSets.mp hI e he (hsub.trans hK)

omit [Fintype V] in
lemma shadow_mono (k : ℕ) {I I' : Finset V} (h : I ⊆ I') : shadow E k I ⊆ shadow E k I' :=
  Finset.filter_subset_filter _ (Finset.powersetCard_mono h)

omit [Fintype V] in
/-- A set of `k` vertices inside an edge that `I` has and `X` has not: it is inside `I` and has a
vertex outside `X`. -/
lemma exists_notMem_of_mem_shadow_sdiff {k : ℕ} {I X f : Finset V}
    (h : f ∈ shadow E k I \ shadow E k X) :
    (f ⊆ I ∧ #f = k) ∧ (∃ g ∈ E, f ⊆ g) ∧ ∃ x ∈ f, x ∉ X := by
  rw [Finset.mem_sdiff] at h
  obtain ⟨hf, hfX⟩ := h
  unfold shadow at hf hfX
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hf
  refine ⟨hf.1, hf.2, Finset.not_subset.mp fun hsub => hfX ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hf.1.2⟩, hf.2⟩

namespace IsCycleFree

omit [Fintype V] in
/-- Two edges with two common vertices are equal. -/
lemma eq_of_mem (hE : IsCycleFree E) {e f : Finset V} (he : e ∈ E) (hf : f ∈ E) {x y : V}
    (hxy : x ≠ y) (hxe : x ∈ e) (hye : y ∈ e) (hxf : x ∈ f) (hyf : y ∈ f) : e = f := by
  by_contra hne
  have h1 := hE.inter_le e he f hf hne
  have h2 : #({x, y} : Finset V) ≤ #(e ∩ f) := Finset.card_le_card fun z hz => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxe, hxf⟩
    · exact Finset.mem_inter.mpr ⟨hye, hyf⟩
  rw [Finset.card_pair hxy] at h2
  omega

omit [Fintype V] in
/-- Two edges through `v` with another common vertex are equal. -/
lemma eq_of_mem_erase (hE : IsCycleFree E) {e f : Finset V} (he : e ∈ edgesAt E v)
    (hf : f ∈ edgesAt E v) {x : V} (hxe : x ∈ e.erase v) (hxf : x ∈ f.erase v) : e = f := by
  rw [mem_edgesAt] at he hf
  rw [Finset.mem_erase] at hxe hxf
  exact hE.eq_of_mem he.1 hf.1 hxe.1 hxe.2 he.2 hxf.2 hf.2

omit [Fintype V] in
/-- **An edge not through `v` has at most one vertex next to `v`.** -/
lemma eq_of_mem_nbhd (hE : IsCycleFree E) {g : Finset V} (hg : g ∈ E) (hvg : v ∉ g)
    {x y : V} (hxg : x ∈ g) (hyg : y ∈ g) (hx : x ∈ nbhd E v) (hy : y ∈ nbhd E v) : x = y := by
  by_contra hxy
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨e', he', hye'⟩ := Finset.mem_biUnion.mp hy
  rw [mem_edgesAt] at he he'
  rw [Finset.mem_erase] at hxe hye'
  by_cases hee : e = e'
  · rw [← hee] at hye'
    have h := hE.eq_of_mem hg he.1 hxy hxg hyg hxe.2 hye'.2
    exact hvg (h ▸ he.2)
  · exact hE.no_cycle e he.1 e' he'.1 g hg hee (fun h => hvg (h ▸ he'.2))
      (fun h => hvg (h ▸ he.2)) v (Finset.mem_inter.mpr ⟨he.2, he'.2⟩)
      y (Finset.mem_inter.mpr ⟨hye'.2, hyg⟩) x (Finset.mem_inter.mpr ⟨hxg, hxe.2⟩)
      (Ne.symm hye'.1) (Ne.symm hxy) hxe.1

/-- `J ∪ T` is independent when `T` is a set of free vertices. -/
lemma union_mem_indepSets (hE : IsCycleFree E) {J T : Finset V} (hJ : J ∈ indepSets E)
    (hvJ : v ∉ J) (hT : T ⊆ freeSet E J v) : J ∪ T ∈ indepSets E := by
  rw [mem_indepSets]
  intro g hg hsub
  have hTN : T ⊆ nbhd E v := hT.trans (freeSet_subset_nbhd J)
  have hvg : v ∉ g := fun h => by
    rcases Finset.mem_union.mp (hsub h) with h1 | h1
    · exact hvJ h1
    · exact notMem_nbhd (hTN h1)
  by_cases hex : ∃ x ∈ g, x ∈ T
  · obtain ⟨x, hxg, hxT⟩ := hex
    obtain ⟨e, -, hxe⟩ := Finset.mem_biUnion.mp (hT hxT)
    have hfree : insert x J ∈ indepSets E := (Finset.mem_filter.mp hxe).2
    refine mem_indepSets.mp hfree g hg fun y hy => ?_
    rcases Finset.mem_union.mp (hsub hy) with h | h
    · exact Finset.mem_insert_of_mem h
    · have hyx : y = x := hE.eq_of_mem_nbhd hg hvg hy hxg (hTN h) (hTN hxT)
      rw [hyx]
      exact Finset.mem_insert_self x J
  · refine mem_indepSets.mp hJ g hg fun y hy => ?_
    rcases Finset.mem_union.mp (hsub hy) with h | h
    · exact h
    · exact absurd ⟨y, hy, h⟩ hex

/-- `J ∪ T ∪ {v}` is independent when `T` is a set of free vertices that contains no edge
through `v` minus `v`. -/
lemma insert_union_mem_indepSets (hE : IsCycleFree E) {J T : Finset V}
    (hJ : J ∈ indepSets E) (hvJ : v ∉ J) (hJN : Disjoint J (nbhd E v))
    (hT : T ⊆ freeSet E J v) (hfull : ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T) :
    insert v (J ∪ T) ∈ indepSets E := by
  rw [mem_indepSets]
  intro g hg hsub
  by_cases hvg : v ∈ g
  · have hgD : g ∈ edgesAt E v := mem_edgesAt.mpr ⟨hg, hvg⟩
    refine hfull g hgD fun x hx => ?_
    have hxN := mem_nbhd_of_mem hgD hx
    rw [Finset.mem_erase] at hx
    rcases Finset.mem_insert.mp (hsub hx.2) with h | h
    · exact absurd h hx.1
    · rcases Finset.mem_union.mp h with h1 | h1
      · exact absurd hxN (Finset.disjoint_left.mp hJN h1)
      · exact h1
  · refine mem_indepSets.mp (hE.union_mem_indepSets hJ hvJ hT) g hg fun y hy => ?_
    exact (Finset.mem_insert.mp (hsub hy)).resolve_left fun h => hvg (h ▸ hy)

/-- **The independent sets with a given part away from `v`, without `v`.** -/
theorem filter_notMem_eq_image (hE : IsCycleFree E) {J : Finset V} (hJ : J ∈ indepSets E)
    (hJB : Disjoint J (insert v (nbhd E v))) :
    ((indepSets E).filter fun I => I \ insert v (nbhd E v) = J).filter (v ∉ ·) =
      (freeSet E J v).powerset.image (J ∪ ·) := by
  have hvJ : v ∉ J := fun h => Finset.disjoint_left.mp hJB h (Finset.mem_insert_self _ _)
  ext I
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨hI, hIJ⟩, hvI⟩
    refine ⟨I ∩ nbhd E v, Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩
    · rw [Finset.mem_inter] at hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx.2
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hxe, ?_⟩⟩
      refine indepSets_of_subset hI fun y hy => ?_
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact hx.1
      · rw [← hIJ] at h
        exact (Finset.mem_sdiff.mp h).1
    · ext x
      rw [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (h | h)
        · rw [← hIJ] at h
          exact (Finset.mem_sdiff.mp h).1
        · exact h.1
      · intro h
        by_cases hxB : x ∈ insert v (nbhd E v)
        · rcases Finset.mem_insert.mp hxB with h1 | h1
          · rw [h1] at h
            exact absurd h hvI
          · exact Or.inr ⟨h, h1⟩
        · left
          rw [← hIJ]
          exact Finset.mem_sdiff.mpr ⟨h, hxB⟩
  · rintro ⟨T, hT, rfl⟩
    rw [Finset.mem_powerset] at hT
    have hTN : T ⊆ nbhd E v := hT.trans (freeSet_subset_nbhd J)
    refine ⟨⟨hE.union_mem_indepSets hJ hvJ hT, ?_⟩, fun h => ?_⟩
    · ext x
      rw [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hxB⟩
        · exact h
        · exact absurd (Finset.mem_insert_of_mem (hTN h)) hxB
      · intro h
        exact ⟨Or.inl h, Finset.disjoint_left.mp hJB h⟩
    · rcases Finset.mem_union.mp h with h1 | h1
      · exact hvJ h1
      · exact notMem_nbhd (hTN h1)

/-- **The independent sets with a given part away from `v`, with `v`.** -/
theorem filter_mem_eq_image (hE : IsCycleFree E) {J : Finset V} (hJ : J ∈ indepSets E)
    (hJB : Disjoint J (insert v (nbhd E v))) :
    ((indepSets E).filter fun I => I \ insert v (nbhd E v) = J).filter (v ∈ ·) =
      ((freeSet E J v).powerset.filter fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T).image
        fun T => insert v (J ∪ T) := by
  have hvJ : v ∉ J := fun h => Finset.disjoint_left.mp hJB h (Finset.mem_insert_self _ _)
  have hJN : Disjoint J (nbhd E v) :=
    Finset.disjoint_left.mpr fun x hx hxN =>
      Finset.disjoint_left.mp hJB hx (Finset.mem_insert_of_mem hxN)
  ext I
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨hI, hIJ⟩, hvI⟩
    refine ⟨I ∩ nbhd E v, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_,
      fun e he hsub => ?_⟩, ?_⟩
    · rw [Finset.mem_inter] at hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx.2
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hxe, ?_⟩⟩
      refine indepSets_of_subset hI fun y hy => ?_
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact hx.1
      · rw [← hIJ] at h
        exact (Finset.mem_sdiff.mp h).1
    · rw [mem_edgesAt] at he
      refine mem_indepSets.mp hI e he.1 fun y hy => ?_
      by_cases hyv : y = v
      · rw [hyv]
        exact hvI
      · exact (Finset.mem_inter.mp (hsub (Finset.mem_erase.mpr ⟨hyv, hy⟩))).1
    · ext x
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (h | h | h)
        · rw [h]
          exact hvI
        · rw [← hIJ] at h
          exact (Finset.mem_sdiff.mp h).1
        · exact h.1
      · intro h
        by_cases hxB : x ∈ insert v (nbhd E v)
        · rcases Finset.mem_insert.mp hxB with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h, h1⟩)
        · right
          left
          rw [← hIJ]
          exact Finset.mem_sdiff.mpr ⟨h, hxB⟩
  · rintro ⟨T, hT, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have hTN : T ⊆ nbhd E v := hT.1.trans (freeSet_subset_nbhd J)
    refine ⟨⟨hE.insert_union_mem_indepSets hJ hvJ hJN hT.1 hT.2, ?_⟩,
      Finset.mem_insert_self _ _⟩
    ext x
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨h | h | h, hxB⟩
      · rw [h] at hxB
        exact absurd (Finset.mem_insert_self _ _) hxB
      · exact h
      · exact absurd (Finset.mem_insert_of_mem (hTN h)) hxB
    · intro h
      exact ⟨Or.inr (Or.inl h), Finset.disjoint_left.mp hJB h⟩

omit [Fintype V] in
/-- **The sets that `T` adds, edge by edge.** Let `X` be away from the vertices next to `v`,
and `T` a set of such vertices, inside the union of parts `ω e` of the edges through `v`. The
`k`-subsets inside an edge of `X ∪ T` are those of `X`, and for each edge `e` through `v` those
that `T ∩ ω e` adds to `X`. -/
theorem card_shadow_union (hE : IsCycleFree E) {X : Finset V} (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) {T : Finset V}
    (hT : T ⊆ (edgesAt E v).biUnion ω) (k : ℕ) :
    (#(shadow E k (X ∪ T)) : ℝ) = #(shadow E k X) +
      ∑ e ∈ edgesAt E v, ((#(shadow E k (X ∪ (T ∩ ω e))) : ℝ) - #(shadow E k X)) := by
  have hset : shadow E k (X ∪ T) \ shadow E k X =
      (edgesAt E v).biUnion fun e => shadow E k (X ∪ (T ∩ ω e)) \ shadow E k X := by
    ext f
    rw [Finset.mem_biUnion]
    constructor
    · intro hf
      obtain ⟨⟨hfsub, hfk⟩, ⟨g, hg, hfg⟩, x, hxf, hxX⟩ := exists_notMem_of_mem_shadow_sdiff hf
      have hxT : x ∈ T := (Finset.mem_union.mp (hfsub hxf)).resolve_left hxX
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp (hT hxT)
      have hxev := hω e he hxe
      refine ⟨e, he, Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hf).2⟩⟩
      unfold shadow
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun y hy => ?_, hfk⟩,
        g, hg, hfg⟩
      rcases Finset.mem_union.mp (hfsub hy) with h | h
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, ?_⟩)
        obtain ⟨e', he', hye'⟩ := Finset.mem_biUnion.mp (hT h)
        have hye'v := hω e' he' hye'
        have hee : e' = e := by
          by_cases hvg : v ∈ g
          · have hgD : g ∈ edgesAt E v := mem_edgesAt.mpr ⟨hg, hvg⟩
            have h1 : g = e := hE.eq_of_mem_erase hgD he
              (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxev).1, hfg hxf⟩) hxev
            have h2 : g = e' := hE.eq_of_mem_erase hgD he'
              (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hye'v).1, hfg hy⟩) hye'v
            exact h2.symm.trans h1
          · have hyx : y = x := hE.eq_of_mem_nbhd hg hvg (hfg hy) (hfg hxf)
              (mem_nbhd_of_mem he' hye'v) (mem_nbhd_of_mem he hxev)
            rw [hyx] at hye'v
            exact hE.eq_of_mem_erase he' he hye'v hxev
        rw [← hee]
        exact hye'
    · rintro ⟨e, -, hfe⟩
      rw [Finset.mem_sdiff] at hfe ⊢
      exact ⟨shadow_mono k (Finset.union_subset_union_right Finset.inter_subset_left) hfe.1,
        hfe.2⟩
  have hdisj : ∀ e ∈ edgesAt E v, ∀ e' ∈ edgesAt E v, e ≠ e' →
      Disjoint (shadow E k (X ∪ (T ∩ ω e)) \ shadow E k X)
        (shadow E k (X ∪ (T ∩ ω e')) \ shadow E k X) := by
    intro e he e' he' hne
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨⟨hfsub, -⟩, -, x, hxf, hxX⟩ := exists_notMem_of_mem_shadow_sdiff hf
    obtain ⟨⟨hfsub', -⟩, -, -⟩ := exists_notMem_of_mem_shadow_sdiff hf'
    have h1 : x ∈ T ∩ ω e := (Finset.mem_union.mp (hfsub hxf)).resolve_left hxX
    have h2 : x ∈ T ∩ ω e' := (Finset.mem_union.mp (hfsub' hxf)).resolve_left hxX
    exact hne (hE.eq_of_mem_erase he he' (hω e he (Finset.mem_inter.mp h1).2)
      (hω e' he' (Finset.mem_inter.mp h2).2))
  have h1 := Finset.card_sdiff_add_card_eq_card
    (shadow_mono (E := E) k (Finset.subset_union_left (s₁ := X) (s₂ := T)))
  rw [hset, Finset.card_biUnion hdisj] at h1
  have h2 : ∀ e ∈ edgesAt E v, (#(shadow E k (X ∪ (T ∩ ω e)) \ shadow E k X) : ℝ) =
      (#(shadow E k (X ∪ (T ∩ ω e))) : ℝ) - #(shadow E k X) := by
    intro e _
    have h3 := Finset.card_sdiff_add_card_eq_card
      (shadow_mono (E := E) k (Finset.subset_union_left (s₁ := X) (s₂ := T ∩ ω e)))
    have h4 : ((#(shadow E k (X ∪ (T ∩ ω e)) \ shadow E k X) + #(shadow E k X) : ℕ) : ℝ) =
        (#(shadow E k (X ∪ (T ∩ ω e))) : ℝ) := by rw [h3]
    rw [Nat.cast_add] at h4
    linarith
  have h5 : ((∑ e ∈ edgesAt E v, #(shadow E k (X ∪ (T ∩ ω e)) \ shadow E k X) +
      #(shadow E k X) : ℕ) : ℝ) = (#(shadow E k (X ∪ T)) : ℝ) := by rw [h1]
  rw [Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl h2] at h5
  linarith

omit [Fintype V] in
/-- **Adding `v` to a set away from its neighbours adds nothing.** -/
theorem shadow_insert {J : Finset V} (hJN : Disjoint J (nbhd E v)) {k : ℕ} (hk : 2 ≤ k) :
    shadow E k (insert v J) = shadow E k J := by
  refine Finset.Subset.antisymm (fun f hf => ?_) (shadow_mono k (Finset.subset_insert v J))
  unfold shadow at hf ⊢
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hf ⊢
  obtain ⟨⟨hfsub, hfk⟩, g, hg, hfg⟩ := hf
  refine ⟨⟨fun y hy => ?_, hfk⟩, g, hg, hfg⟩
  have hvf : v ∉ f := fun hvf => by
    obtain ⟨z, hzf, hzv⟩ := Finset.exists_mem_ne (by omega : 1 < #f) v
    have hzJ : z ∈ J := (Finset.mem_insert.mp (hfsub hzf)).resolve_left hzv
    have hgD : g ∈ edgesAt E v := mem_edgesAt.mpr ⟨hg, hfg hvf⟩
    exact Finset.disjoint_left.mp hJN hzJ
      (mem_nbhd_of_mem hgD (Finset.mem_erase.mpr ⟨hzv, hfg hzf⟩))
  exact (Finset.mem_insert.mp (hfsub hy)).resolve_left fun h => hvf (h ▸ hy)

omit [Fintype V] in
/-- **What adding `v` costs.** For `J` away from the neighbours of `v`, adding `v` to `J ∪ S`
adds at most `C(|S|, k - 1)` sets of `k` vertices inside an edge. -/
theorem card_shadow_insert_le {J : Finset V} (hJN : Disjoint J (nbhd E v)) (S : Finset V) (k : ℕ) :
    #(shadow E k (insert v (J ∪ S))) ≤ #(shadow E k (J ∪ S)) + (#S).choose (k - 1) := by
  have hsub : shadow E k (insert v (J ∪ S)) ⊆
      shadow E k (J ∪ S) ∪ (S.powersetCard (k - 1)).image (insert v) := by
    intro f hf
    unfold shadow at hf ⊢
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hf
    obtain ⟨⟨hfsub, hfk⟩, g, hg, hfg⟩ := hf
    by_cases hvf : v ∈ f
    · refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f.erase v, ?_, Finset.insert_erase hvf⟩)
      have hgD : g ∈ edgesAt E v := mem_edgesAt.mpr ⟨hg, hfg hvf⟩
      refine Finset.mem_powersetCard.mpr ⟨fun y hy => ?_, ?_⟩
      · rw [Finset.mem_erase] at hy
        have hyN : y ∈ nbhd E v :=
          mem_nbhd_of_mem hgD (Finset.mem_erase.mpr ⟨hy.1, hfg hy.2⟩)
        rcases Finset.mem_insert.mp (hfsub hy.2) with h | h
        · exact absurd h hy.1
        · rcases Finset.mem_union.mp h with h1 | h1
          · exact absurd hyN (Finset.disjoint_left.mp hJN h1)
          · exact h1
      · rw [Finset.card_erase_of_mem hvf, hfk]
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨fun y hy => ?_, hfk⟩, g, hg, hfg⟩)
      exact (Finset.mem_insert.mp (hfsub hy)).resolve_left fun h => hvf (h ▸ hy)
  calc #(shadow E k (insert v (J ∪ S)))
      ≤ #(shadow E k (J ∪ S) ∪ (S.powersetCard (k - 1)).image (insert v)) :=
        Finset.card_le_card hsub
    _ ≤ #(shadow E k (J ∪ S)) + #((S.powersetCard (k - 1)).image (insert v)) :=
        Finset.card_union_le _ _
    _ ≤ #(shadow E k (J ∪ S)) + (#S).choose (k - 1) := by
        have h := Finset.card_image_le (s := S.powersetCard (k - 1)) (f := insert v)
        rw [Finset.card_powersetCard] at h
        omega

omit [Fintype V] in
/-- The parts of `T` on two different edges through `v` are different, when not empty. -/
lemma inter_injOn (hE : IsCycleFree E) (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) (T : Finset V) {k : ℕ} (hk : 0 < k) :
    Set.InjOn (fun e => T ∩ ω e) ((edgesAt E v).filter fun e => #(T ∩ ω e) = k : Finset _) := by
  intro e he e' he' hee
  rw [Finset.mem_coe, Finset.mem_filter] at he he'
  have hne : (T ∩ ω e).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ T ∩ ω e' := by
    have h : T ∩ ω e = T ∩ ω e' := hee
    rw [← h]
    exact hx
  exact hE.eq_of_mem_erase he.1 he'.1 (hω e he.1 (Finset.mem_inter.mp hx).2)
    (hω e' he'.1 (Finset.mem_inter.mp hx').2)

end IsCycleFree

namespace IsLocallySparse

omit [Fintype V] in
/-- **What `v` counts for.** For `J` away from `v` and its neighbours and `T` a set of
neighbours of `v`, with parts `ω e ⊆ e ∖ {v}` on the edges through `v`:
`∑ e, partGain δ |T ∩ ω e| ≤ gain v (J ∪ T)`. -/
theorem sum_partGain_le_gain (hE : IsLocallySparse E) {J : Finset V} (hvJ : v ∉ J)
    (ω : Finset V → Finset V) (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) {T : Finset V}
    (hTN : T ⊆ nbhd E v) {δ : ℝ} (hδ : 0 ≤ δ) (A : ℝ) :
    ∑ e ∈ edgesAt E v, partGain δ #(T ∩ ω e) ≤ gain E δ A v (J ∪ T) := by
  have hv : v ∉ J ∪ T := fun h => by
    rcases Finset.mem_union.mp h with h1 | h1
    · exact hvJ h1
    · exact notMem_nbhd (hTN h1)
  have hmem : ∀ e ∈ edgesAt E v, ∀ x ∈ T ∩ ω e, x ∈ nbrs E v (J ∪ T) := by
    intro e he x hx
    rw [Finset.mem_inter] at hx
    have hxe := Finset.mem_erase.mp (hω e he hx.2)
    rw [mem_edgesAt] at he
    unfold nbrs
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx.1, e, he.1, he.2, hxe.2⟩
  have hlink : ∀ k : ℕ, ∀ e ∈ (edgesAt E v).filter fun e => #(T ∩ ω e) = k,
      T ∩ ω e ∈ link E v k (J ∪ T) := by
    intro k e he
    rw [Finset.mem_filter] at he
    have heD := mem_edgesAt.mp he.1
    unfold link
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun x hx => Finset.mem_union_right _ (Finset.mem_inter.mp hx).1, he.2⟩,
      e, heD.1, heD.2, fun x hx => ?_⟩
    exact (Finset.mem_erase.mp (hω e he.1 (Finset.mem_inter.mp hx).2)).2
  have c1 : #((edgesAt E v).filter fun e => #(T ∩ ω e) = 1) ≤ #(nbrs E v (J ∪ T)) := by
    have h := Finset.card_le_card_of_injOn (fun e => T ∩ ω e)
      (t := (nbrs E v (J ∪ T)).powersetCard 1) (fun e he => by
        have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        exact Finset.mem_coe.mpr
          (Finset.mem_powersetCard.mpr ⟨fun x hx => hmem e he'.1 x hx, he'.2⟩))
      (hE.toIsCycleFree.inter_injOn ω hω T one_pos)
    rw [Finset.card_powersetCard, Nat.choose_one_right] at h
    exact h
  have c2 : #((edgesAt E v).filter fun e => #(T ∩ ω e) = 2) ≤ #(link E v 2 (J ∪ T)) :=
    Finset.card_le_card_of_injOn (fun e => T ∩ ω e) (hlink 2)
      (hE.toIsCycleFree.inter_injOn ω hω T two_pos)
  have c3 : #((edgesAt E v).filter fun e => #(T ∩ ω e) = 3) ≤ #(link E v 3 (J ∪ T)) :=
    Finset.card_le_card_of_injOn (fun e => T ∩ ω e) (hlink 3)
      (hE.toIsCycleFree.inter_injOn ω hω T three_pos)
  have hsum : ∑ e ∈ edgesAt E v, partGain δ #(T ∩ ω e) =
      δ ^ 2 * (#((edgesAt E v).filter fun e => #(T ∩ ω e) = 1) : ℝ) +
        δ * (#((edgesAt E v).filter fun e => #(T ∩ ω e) = 2) : ℝ) +
        (#((edgesAt E v).filter fun e => #(T ∩ ω e) = 3) : ℝ) := by
    unfold partGain
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
  have hgain : gain E δ A v (J ∪ T) = δ ^ 2 * #(nbrs E v (J ∪ T)) +
      δ * #(link E v 2 (J ∪ T)) + #(link E v 3 (J ∪ T)) := by
    simp only [gain, hv, ↓reduceIte]
  rw [hsum, hgain]
  have r1 : (#((edgesAt E v).filter fun e => #(T ∩ ω e) = 1) : ℝ) ≤ #(nbrs E v (J ∪ T)) := by
    exact_mod_cast c1
  have r2 : (#((edgesAt E v).filter fun e => #(T ∩ ω e) = 2) : ℝ) ≤ #(link E v 2 (J ∪ T)) := by
    exact_mod_cast c2
  have r3 : (#((edgesAt E v).filter fun e => #(T ∩ ω e) = 3) : ℝ) ≤ #(link E v 3 (J ∪ T)) := by
    exact_mod_cast c3
  have p1 := mul_le_mul_of_nonneg_left r1 (sq_nonneg δ)
  have p2 := mul_le_mul_of_nonneg_left r2 hδ
  linarith

end IsLocallySparse

end SparseHypergraph
