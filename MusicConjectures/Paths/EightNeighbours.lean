module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighboursAll
public import KnownResultsPaperLib.Combinatorics.Graph.HamiltonUnion
public import MusicConjectures.Paths.EvenManyTours
public import MusicConjectures.Paths.SixNeighboursAll

/-!
# Eight neighbours: two families of steps

The first: the steps split into two parts that each generate the group. The second: one step goes
all round, and the others generate a subgroup that is not too small.

**`EightSteps.isHamiltonDecomposableInto_of_parts`**: a set of eight elements of a finite
commutative group, without 0, holds the opposite of each of its elements. It splits into two parts
of even size, each with the same property, and each part generates the group by itself. Then the
graph that joins `x` with `x + s` for each `s` of the set splits into four Hamilton cycles.

The parts have two and six elements, or four and four. Each gives its own Hamilton cycles: two steps
that generate are one (`HamiltonUnion.lean`), four are two (`FourNeighboursAll.lean`), six are three
(`SixNeighboursAll.lean`). The parts have no common edge, so these are four cycles together.
On a note clock, the split into four and four is a criterion of B. Alspach, D. Dyer and D. L.
Kreher, *On isomorphic factorizations of circulant graphs*, J. Combin. Des. 14 (2006) 406–414,
Corollary 4.4.

**`EightSteps.isHamiltonDecomposableInto_of_generator`**: the multiples of `y` are the whole group,
and the six other steps generate a subgroup `H` that is the whole group, or has 19 elements or
more, or has 13 or more and index 2. The six split `H` into three cycles; `ManyTours.lean` copies
them in the classes of `H` and joins the copies along the step `y`, and `EvenManyTours.lean` does
it when the number of classes is even. On 63 notes, the steps 1, 3, 6 and 9 are such a set (`H` has
21 notes), and on 26 notes the steps 1, 2, 4 and 6 (`H` is the 13 even notes); neither splits into
two parts that each generate the group. The numbers 13 and 19 come from the proof.

These are parts of the case of eight neighbours of a question of B. Alspach (Research problem
59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4). Many sets of steps are
in neither family: on 14 notes, the steps 1, 2, 4 and 6, since only 1 leaves the even notes, and
these are 7. Two preprints of December 2026 claim more, and we know of no confirmation of either;
neither is refereed. Q. Peng and P. Wu, *Hamilton decompositions of eight-regular abelian Cayley
graphs* (zenodo.25152780), Theorem A p. 1, claims every case with eight neighbours. P. Wu and Q.
Peng, *Hamilton decompositions of abelian Cayley graphs in all even valencies*, Theorem A p. 1,
takes that case from it; the second family is a part of its Theorem 5.1 p. 13, where the layers are
joined in the same way.
The proofs here do not rest on either.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph SymmetricSteps PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- Two, four or six steps that generate: one, two or three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_le_three {k : ℕ} (k0 : k ≠ 0) (k3 : k ≤ 3) {T : Finset A}
    (card : T.card = 2 * k) (zero : 0 ∉ T) (neg : ∀ x ∈ T, -x ∈ T)
    (gen : AddSubgroup.closure (T : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (T : Set A)) k := by
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact isHamiltonDecomposableInto_one card zero neg gen
  · exact FourSteps.isHamiltonDecomposableInto card zero neg gen
  · exact AlspachSix.isHamiltonDecomposableInto card zero neg gen

/-- **Eight neighbours in two parts that each generate the group**: `T` and the rest of `S`. The
graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_parts [DecidableEq A] {S T : Finset A} (eight : S.card = 8)
    (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) (sub : T ⊆ S) (even : Even T.card)
    (neg' : ∀ x ∈ T, -x ∈ T) (gen : AddSubgroup.closure (T : Set A) = ⊤)
    (gen' : AddSubgroup.closure ((S \ T : Finset A) : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  -- a part is not empty, since the group has other elements than 0
  have ne : ∀ {U : Finset A}, AddSubgroup.closure (U : Set A) = ⊤ → U.card ≠ 0 := by
    intro U hU h
    rw [Finset.card_eq_zero.1 h, Finset.coe_empty, AddSubgroup.closure_empty] at hU
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have : x ∈ (⊥ : AddSubgroup A) := hU ▸ AddSubgroup.mem_top x
    exact zero (AddSubgroup.mem_bot.1 this ▸ hx)
  have sum := Finset.card_sdiff_add_card_eq_card sub
  have n1 := ne gen
  have n2 := ne gen'
  obtain ⟨k, hk⟩ := even
  have h1 := isHamiltonDecomposableInto_of_le_three (k := k) (by omega) (by omega) (by omega)
    (fun h => zero (sub h)) neg' gen
  have h2 := isHamiltonDecomposableInto_of_le_three (k := 4 - k) (T := S \ T) (by omega) (by omega)
    (by omega) (fun h => zero (Finset.mem_sdiff.1 h).1)
    (fun x hx => Finset.mem_sdiff.2 ⟨neg x (Finset.mem_sdiff.1 hx).1, fun h =>
      (Finset.mem_sdiff.1 hx).2 (by simpa using neg' _ h)⟩) gen'
  have := isHamiltonDecomposableInto_union neg'
    (Finset.disjoint_coe.2 Finset.disjoint_sdiff) h1 h2
  rwa [← Finset.coe_union, Finset.union_sdiff_of_subset sub,
    show k + (4 - k) = 4 by omega] at this

/-- Of a step and its opposite, one is enough to give the edges. -/
theorem circulantGraph_sdiff_pair {A : Type*} [AddCommGroup A] [DecidableEq A] {S : Finset A}
    (zero : 0 ∉ S) {y : A} (hy : y ∈ S) (hy' : -y ∈ S) :
    circulantGraph (S : Set A) =
      circulantGraph (insert y ((S \ {y, -y} : Finset A) : Set A)) := by
  have zero' : (0 : A) ∉ insert y ((S \ {y, -y} : Finset A) : Set A) := by
    rintro (h | h)
    exacts [zero (h ▸ hy), zero (Finset.mem_sdiff.1 h).1]
  have mem : ∀ x, x ∈ S ↔ x = y ∨ x = -y ∨ x ∈ S \ {y, -y} := fun x => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl | h)
      exacts [hy, hy', h.1]
  ext v w
  rw [ColourSwitch.circulantGraph_adj' (by simpa using zero),
    ColourSwitch.circulantGraph_adj' zero']
  simp only [Set.mem_insert_iff, Finset.mem_coe]
  rw [mem (v - w), mem (w - v)]
  have h1 : v - w = -y ↔ w - v = y := by rw [← neg_sub w v, neg_inj]
  have h2 : w - v = -y ↔ v - w = y := by rw [← neg_sub v w, neg_inj]
  tauto

/-- **Eight neighbours, one step goes all round.** The multiples of `y` are the whole group. The six
other steps generate the whole group, or a subgroup with 19 elements or more, or one of index 2 with
13 or more. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_generator [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y : A} (hy : y ∈ S)
    (gen : AddSubgroup.zmultiples y = ⊤)
    (size : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) = ⊤ ∨
      19 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ∨
        (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index = 2 ∧
          13 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  -- the group has nine elements or more, so that `y` is not its own opposite
  have big : 9 ≤ addOrderOf y := by
    have := Fintype.ofFinite A
    rw [addOrderOf_eq_card_of_zmultiples_eq_top gen, Nat.card_eq_fintype_card]
    have := Finset.card_lt_univ_of_notMem zero
    omega
  have ne : y ≠ -y := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel y)
    omega
  have sub : ({y, -y} : Finset A) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hy, neg y hy⟩
  have neg₂ : ∀ x ∈ ({y, -y} : Finset A), -x ∈ ({y, -y} : Finset A) := by simp
  set L := S \ {y, -y} with hL
  have zeroL : 0 ∉ L := fun h => zero (Finset.mem_sdiff.1 h).1
  have negL : ∀ x ∈ L, -x ∈ L := fun x hx => Finset.mem_sdiff.2
    ⟨neg x (Finset.mem_sdiff.1 hx).1, fun h =>
      (Finset.mem_sdiff.1 hx).2 (by simpa using neg₂ _ h)⟩
  by_cases top : AddSubgroup.closure (L : Set A) = ⊤
  · refine isHamiltonDecomposableInto_of_parts eight zero neg sub
      (by rw [Finset.card_pair ne]; exact even_two) neg₂ ?_ top
    rw [eq_top_iff, ← gen, AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.closure_mono (by simp)
  · classical
    set H := AddSubgroup.closure (L : Set A) with hH
    have memH : ∀ x ∈ L, x ∈ H := fun x hx => AddSubgroup.subset_closure hx
    have index := mt AddSubgroup.index_eq_one.1 top
    have size := size.resolve_left top
    have cardL : L.card = 6 := by
      rw [hL, Finset.card_sdiff_of_subset sub, Finset.card_pair ne, eight]
    -- the six other steps split their subgroup into three cycles
    have six : (L.subtype (· ∈ H)).card = 6 := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem memH, cardL]
    have coe : {t : H | (t : A) ∈ (L : Set A)} = ((L.subtype (· ∈ H) : Finset H) : Set H) := by
      ext t; simp
    have three := AlspachSix.isHamiltonDecomposableInto (S := L.subtype (· ∈ H)) six
      (by simpa using zeroL) (fun x hx => by simpa using negL _ (Finset.mem_subtype.1 hx))
      (by rw [← coe]; exact LayerStages.closure_preimage hH.symm)
    rw [← coe] at three
    have : IsHamiltonDecomposableInto (circulantGraph (insert y (L : Set A))) 4 := by
      rcases Nat.even_or_odd H.index with even | odd
      · exact LayerStages.isHamiltonDecomposableInto_of_layers_three_even cardL zeroL negL hH.symm
          gen even (by omega) (by omega) three
      · have : 3 ≤ H.index := by
          obtain ⟨k, hk⟩ := odd
          omega
        refine LayerStages.isHamiltonDecomposableInto_of_layers_three (a := y)
          (by simpa using zeroL) hH.symm gen odd this (size.resolve_right fun k => ?_) three
        omega
    rwa [circulantGraph_sdiff_pair zero hy (neg y hy)]

end EightSteps
