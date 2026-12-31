module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighboursAll
public import KnownResultsPaperLib.Combinatorics.Graph.HamiltonUnion
public import MusicConjectures.Paths.EvenManyTours
public import MusicConjectures.Paths.SixNeighboursAll
public import MusicConjectures.Paths.TwoTours
public import MusicConjectures.Paths.OneJoins
public import MusicConjectures.Paths.EvenOrderAnyIndex
public import MusicConjectures.Paths.ManyClasses
public import MusicConjectures.Paths.OddOrderStep
public import MusicConjectures.Paths.OrderFourStep
public import MusicConjectures.Paths.OrderThreeStep
public import MusicConjectures.Paths.ThreeLayersSmall

/-!
# Eight neighbours: ten families of steps

The first: the steps split into two parts that each generate the group. The second: one step goes
all round. The third: the multiples of one step have index 2, 3 or 4, and the others generate a
subgroup of even index that is not too small. The fourth: the same with index 3 and any subgroup
other than the whole group. The fifth: the index of the multiples of one step is not larger than the
odd index of the subgroup. The sixth: the others generate a subgroup with few elements. The seventh:
one step has odd order, the others are in different classes modulo it, and there are enough classes.
The eighth: the same for a step of order 4. The ninth: the same for an even order. The tenth: the
same for any order from 3 on, when there are 88 classes or more.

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

**`EightSteps.isHamiltonDecomposableInto_of_generator`**: the multiples of `y` are the whole group.
Nothing is asked of the six other steps. If they generate the whole group too, the first theorem
does it. If not, they split the subgroup `H` that they generate into three cycles. When `H` has 19
elements or more, `ManyTours.lean` copies them in the classes of `H` and joins the copies along the
step `y`, and `EvenManyTours.lean` does it when the number of classes is even. When `H` has 18 or
fewer, it is the sixth family. On 63 notes, the steps 1, 3, 6 and 9 are such a set (`H` has 21
notes), and on 14 notes the steps 1, 2, 4 and 6 (`H` is the 7 even notes); neither splits into two
parts that each generate the group.

**`EightSteps.isHamiltonDecomposableInto_of_index_le_four`**: the multiples of `y` have index 2, 3
or 4, and the six other steps generate a subgroup of even index with 19 elements or more; if its
index is 2, then 14, 15 or 20 are enough. The step `y` then makes two, three or four tours of the
layers, which the edges of one gap have to join (`TwoTours.lean`, `ThreeTours.lean`,
`FourTours.lean`). On 42 notes, the steps 3, 2, 4 and 6 are such a set: the multiples of 3 have
index 3, and the others give the 21 even notes. Index 2 and 4 do not happen on a note clock, where
the index of the multiples of `y` and that of the subgroup have no common divisor.

**`EightSteps.isHamiltonDecomposableInto_of_index_three`**: the multiples of `y` have index 3, and
the six other steps generate a subgroup with 19 elements or more, of any index but 1. When this
index is odd, two gaps are filled together to join the three tours (`OddThreeTours.lean`). The
smallest examples that the other three theorems leave have 63 elements: pairs `(i, j)` with `i`
modulo 21 and `j` modulo 3, and the steps (0, 1), (1, 0), (3, 0) and (3, 1), with (1, 0) as `y`.

**`EightSteps.isHamiltonDecomposableInto_of_index_le`**: the six other steps generate a subgroup of
odd index `m`, with 24 elements or more, and the multiples of `y` have index `n`, not larger than
`m`. If `n` is odd, nothing more is asked; if `n` is even, one of the six must be a multiple of `y`.
One of the three cycles then joins the `n` tours by itself (`OneJoins.lean`). For `n = 2`, 19
elements are enough. On 60 notes, the steps 2, 3, 6 and 9 are such a set, with 2 as `y`: its
multiples are the even notes, and the others generate the 20 multiples of 3.

**`EightSteps.isHamiltonDecomposableInto_of_small`**: the six other steps generate a subgroup `H`
with 18 elements or fewer, of index `m ≥ 2`, and none of the six is its own opposite. The multiples
of `y` have an index of at most `3 m - 2`. The exchanges come from a search, for each group with 18
elements or fewer, and the kernel checks them; a pattern of two gaps can be repeated, so that a
finite list serves any number of layers (`LayerBasesMany.lean`, `ThreeLayers.lean`,
`ThreeLayersGroup.lean`, `ThreeLayersSmall.lean`). One case is left out: `m` is odd, and a subgroup
of index 2 holds `y` and none of the six. On 24 notes, the steps 2, 3, 6 and 9 are such a set, with
2 as `y`: `H` is the 8 multiples of 3. With pairs `(i, j)`, `i` modulo 3 and `j` modulo 6, so are
the steps (0, 1), (0, 2), (1, 0) and (1, 2), with (0, 1) as `y`: `H` has 9 elements, and none of
them generates it. `isHamiltonDecomposableInto_of_small_cyclic` is the case of a cyclic `H`, where
six steps never have one that is its own opposite.

**`EightSteps.isHamiltonDecomposableInto_of_order_three`**: `y` has order 3, and the six other steps
are in six different classes modulo its multiples, none of them the class of 0. Nothing is asked of
the subgroup that they generate: it may be the whole group. The three Hamilton cycles of the classes
are lifted, and the tours of `y`, of three places each, are joined along a tree
(`OrderThreeStep.lean`). On 24 notes, the steps 3, 6, 8 and 9 are such a set, with 8 as `y`. With
pairs `(i, j)`, `i` modulo 9 and `j` modulo 3, so are the steps (0, 1), (1, 0), (1, 1) and (3, 0),
with (3, 0) as `y`: any three of them generate the group.

**`EightSteps.isHamiltonDecomposableInto_of_odd_step`**: the same for `y` of any odd order `k`, when
its multiples have index `3 k - 2` or more. For the order 3 this always holds. For a larger order
the heights of the exchanges are chosen one after the other along a tree (`BundleHeights.lean`,
`BundleTree.lean`, `OddOrderStep.lean`). On 70 notes, the steps 2, 4, 5 and 14 are such a set, with
14 as `y`, of order 5.

**`EightSteps.isHamiltonDecomposableInto_of_order_four`**: the same for `y` of order 4, when its
multiples have index 13 or more (`OrderFourStep.lean`). With pairs `(i, j)`, `i` modulo 13 and `j`
modulo 4, the steps (0, 1), (1, 0), (2, 0) and (3, 0) are such a set, with (0, 1) as `y`.

**`EightSteps.isHamiltonDecomposableInto_of_even_step`**: the same for `y` of any even order
`k ≥ 8`, when its multiples have index `3 k - 2` or more (`EvenOrderStep.lean`,
`EvenOrderAnyIndex.lean`). On 192 notes, the steps 3, 8, 9 and 24 are such a set, with 24 as `y`, of
order 8 and index 24. On 200 notes, so are the steps 4, 8, 10 and 25, with 25 as `y`, of index 25.

**`EightSteps.isHamiltonDecomposableInto_of_many_classes`**: the same for any `y` that is not
its own opposite, when its multiples have index 88 or more, whatever its order (`ManyClasses.lean`
for the orders 6 and 8 or more, the theorems above for the others). On 2848 notes, the steps 4, 8,
12 and 89 are such a set, with 89 as `y`, of order 32 and index 89. On 534 notes, so are the steps
2, 6, 12 and 89, with 89 as `y`, of order 6.

With fewer classes, the orders 4, 5 and 6 are in `EightNeighboursFew.lean`. A step with two tours,
when the others generate the whole group, is in `EightNeighboursTwoTours.lean`. A step with few,
long tours, where the others may share classes, is in `EightNeighboursLongTours.lean`, and with any
number of tours for the others in `EightNeighboursStacks.lean`. Two steps
that generate the group, with enough room for the two others, are in `EightNeighboursHost.lean`.
Two pairs of steps, none in the subgroup of the other pair, in a large group, are in
`EightNeighboursCrossed.lean`. Every choice of steps on a note clock that is large for their numbers
of tours is in `EightNeighboursLargeClocks.lean`, and so are steps that make more and more tours, if
each is long enough for the numbers of classes.
Two pairs of steps that each generate a subgroup with two classes are in `PairedSteps.lean`. Two
steps that generate the group and make two tours each, with two others that generate a subgroup with
two classes, are in `PairedGenerators.lean`. The same with four tours or more, as many for each of
the two steps, is in `EqualTours.lean`. Two even numbers of tours, which may differ, are in
`EvenTours.lean`. Two steps with the same multiples, or one with half the multiples of the other,
are in `TwinSteps.lean` and `HalfSteps.lean`. Every note clock of at most 100 notes is settled in
`EightNeighboursClocks.lean`, by a finite check. Every note clock of more than 36 785 340 notes is
settled in `LargeNoteClocks.lean`.

These are parts of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4). Many sets of steps are in no
theorem that holds for every size: the steps 2, 4, 5 and 6 on 20 notes are only in that check, since
only 5 leaves the even notes, there are two layers, and the multiples of 5 make five tours. Two
preprints of December 2026 claim more, and we know of no confirmation of either; neither is
refereed. Q. Peng and P. Wu, *Hamilton decompositions of eight-regular abelian Cayley graphs*
(zenodo.25152780), Theorem A p. 1, claims every case with eight neighbours. P. Wu and Q. Peng,
*Hamilton decompositions of abelian Cayley graphs in all even valencies*, Theorem A p. 1, takes that
case from it; the second family, for 19 elements or more, is a part of its Theorem 5.1 p. 13, where
the layers are joined in the same way.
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

/-- Two, four or six steps split the subgroup that they generate into one, two or three cycles. -/
theorem isHamiltonDecomposableInto_closure {k : ℕ} (k0 : k ≠ 0) (k3 : k ≤ 3) {L : Finset A}
    (card : L.card = 2 * k) (zero : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L) :
    IsHamiltonDecomposableInto (circulantGraph
      {t : AddSubgroup.closure (L : Set A) | (t : A) ∈ (L : Set A)}) k := by
  classical
  set H := AddSubgroup.closure (L : Set A) with hH
  have memH : ∀ x ∈ L, x ∈ H := fun x hx => AddSubgroup.subset_closure hx
  have coe : {t : H | (t : A) ∈ (L : Set A)} = ((L.subtype (· ∈ H) : Finset H) : Set H) := by
    ext t; simp
  rw [coe]
  exact isHamiltonDecomposableInto_of_le_three (T := L.subtype (· ∈ H)) k0 k3
    (by rw [Finset.card_subtype, Finset.filter_true_of_mem memH, card])
    (by simpa using zero) (fun x hx => by simpa using neg _ (Finset.mem_subtype.1 hx))
    (by rw [← coe]; exact LayerStages.closure_preimage hH.symm)

/-- The steps other than `y` and `-y`: there are six, without 0, with the opposite of each, and they
split the subgroup that they generate into three cycles. -/
theorem rest [DecidableEq A] {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) {y : A} (hy : y ∈ S) (ne : y ≠ -y) :
    (S \ {y, -y}).card = 6 ∧ 0 ∉ S \ {y, -y} ∧ (∀ x ∈ S \ {y, -y}, -x ∈ S \ {y, -y}) ∧
      IsHamiltonDecomposableInto (circulantGraph
        {t : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) |
          (t : A) ∈ ((S \ {y, -y} : Finset A) : Set A)}) 3 := by
  have sub : ({y, -y} : Finset A) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hy, neg y hy⟩
  have neg₂ : ∀ x ∈ ({y, -y} : Finset A), -x ∈ ({y, -y} : Finset A) := by simp
  set L := S \ {y, -y} with hL
  have zeroL : 0 ∉ L := fun h => zero (Finset.mem_sdiff.1 h).1
  have negL : ∀ x ∈ L, -x ∈ L := fun x hx => Finset.mem_sdiff.2
    ⟨neg x (Finset.mem_sdiff.1 hx).1, fun h =>
      (Finset.mem_sdiff.1 hx).2 (by simpa using neg₂ _ h)⟩
  have cardL : L.card = 6 := by
    rw [hL, Finset.card_sdiff_of_subset sub, Finset.card_pair ne, eight]
  exact ⟨cardL, zeroL, negL,
    isHamiltonDecomposableInto_closure three_ne_zero le_rfl cardL zeroL negL⟩

omit [Finite A] in
/-- Without `-y`, the steps still generate. -/
theorem closure_insert_rest [DecidableEq A] {S : Finset A}
    (gen : AddSubgroup.closure (S : Set A) = ⊤) (y : A) :
    AddSubgroup.closure (insert y ((S \ {y, -y} : Finset A) : Set A)) = ⊤ := by
  rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
  intro x hx
  have hy' := AddSubgroup.subset_closure
    (Set.mem_insert y ((S \ {y, -y} : Finset A) : Set A))
  by_cases h : x ∈ ({y, -y} : Finset A)
  · obtain rfl | rfl : x = y ∨ x = -y := by simpa using h
    · exact hy'
    · exact neg_mem hy'
  · exact AddSubgroup.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hx, h⟩)))

/-- **Eight neighbours, the six other steps generate a small subgroup.** It has 18 elements or
fewer, and index `m ≥ 2`; none of the six is its own opposite. The multiples of `y` have an index of
at most `3 m - 2`. If `m` is odd, a subgroup of index 2 that holds `y` holds one of the six too. The
graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_small [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (own : ∀ x ∈ S \ {y, -y}, x + x ≠ 0)
    (size : Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 18)
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (few : (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2)
    (par : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index →
      ∀ K : AddSubgroup A, K.index = 2 → y ∈ K → ∃ t ∈ S \ {y, -y}, t ∈ K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_small_layers_three six own negL rfl
    (closure_insert_rest gen y) size (mt AddSubgroup.index_eq_one.1 top) few par

/-- **Eight neighbours, the six other steps generate a small cyclic subgroup.** None of the six can
be its own opposite then. -/
theorem isHamiltonDecomposableInto_of_small_cyclic [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (cyclic : IsAddCyclic (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))
    (size : Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 18)
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (few : (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2)
    (par : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index →
      ∀ K : AddSubgroup A, K.index = 2 → y ∈ K → ∃ t ∈ S \ {y, -y}, t ∈ K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨six, zeroL, negL, -⟩ := rest eight zero neg hy ne
  exact isHamiltonDecomposableInto_of_small eight zero neg gen hy ne
    (LayerStages.add_self_ne_zero_of_cyclic six zeroL negL fun _ hx =>
      AddSubgroup.subset_closure hx) size top few par

/-- **Eight neighbours, one step goes all round.** The multiples of `y` are the whole group. The
graph splits into four Hamilton cycles, whatever the other steps. -/
theorem isHamiltonDecomposableInto_of_generator [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y : A} (hy : y ∈ S)
    (gen : AddSubgroup.zmultiples y = ⊤) :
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
  by_cases top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) = ⊤
  · refine isHamiltonDecomposableInto_of_parts eight zero neg sub
      (by rw [Finset.card_pair ne]; exact even_two) (by simp) ?_ top
    rw [eq_top_iff, ← gen, AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.closure_mono (by simp)
  have index := mt AddSubgroup.index_eq_one.1 top
  have one : (AddSubgroup.zmultiples y).index = 1 := by rw [gen, AddSubgroup.index_top]
  have index0 : (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ≠ 0 :=
    AddSubgroup.index_ne_zero_of_finite
  rcases Nat.lt_or_ge 18
    (Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) with large | small
  · obtain ⟨cardL, zeroL, negL, three⟩ := rest eight zero neg hy ne
    rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
    rcases Nat.even_or_odd
      (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index with even | odd
    · exact LayerStages.isHamiltonDecomposableInto_of_layers_three_even cardL zeroL negL rfl
        gen even (by omega) (by omega) three
    · refine LayerStages.isHamiltonDecomposableInto_of_layers_three (a := y)
        (fun h => zeroL (Finset.mem_coe.1 h)) rfl gen odd ?_ large three
      obtain ⟨k, hk⟩ := odd
      omega
  · have : IsAddCyclic A := ⟨y, fun x => by
      have := AddSubgroup.mem_top x
      rwa [← gen] at this⟩
    refine isHamiltonDecomposableInto_of_small_cyclic eight zero neg ?_ hy ne inferInstance small
      top (by omega) fun _ K k2 yK => ?_
    · rw [eq_top_iff, ← gen, AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure hy
    · have : K = ⊤ := by
        rw [eq_top_iff, ← gen, AddSubgroup.zmultiples_le]
        exact yK
      rw [this, AddSubgroup.index_top] at k2
      omega

/-- A step whose multiples have a small index is not its own opposite. -/
theorem ne_neg_of_index {y : A} (H : AddSubgroup A)
    (h : 2 * (AddSubgroup.zmultiples y).index < Nat.card H) : y ≠ -y := fun k => by
  have h2 := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
    (by rw [two_nsmul]; nth_rw 2 [k]; exact add_neg_cancel y)
  have h3 := (AddSubgroup.zmultiples y).index_mul_card
  have h4 := Nat.card_le_card_of_injective _ H.subtype_injective
  rw [Nat.card_zmultiples] at h3
  have := Nat.mul_le_mul_left (AddSubgroup.zmultiples y).index h2
  omega

/-- **Eight neighbours, the multiples of one step have index 2, 3 or 4.** The six other steps
generate a subgroup of even index with 19 elements or more, or one of index 2 with 14 or more, 15 or
more if the first index is 3, and 20 or more if it is 4. The graph splits into four Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_index_le_four [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S)
    (one : (AddSubgroup.zmultiples y).index ≠ 1) (four : (AddSubgroup.zmultiples y).index ≤ 4)
    (even : Even (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (size : 19 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ∨
      (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index = 2 ∧
        14 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ∧
        5 * (AddSubgroup.zmultiples y).index ≤
          Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have ne : y ≠ -y := ne_neg_of_index
    (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) (by omega)
  obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy ne
  have zeroL' : 0 ∉ ((S \ {y, -y} : Finset A) : Set A) := fun h => zeroL (Finset.mem_coe.1 h)
  have gen' := closure_insert_rest gen y
  have : IsHamiltonDecomposableInto
      (circulantGraph (insert y ((S \ {y, -y} : Finset A) : Set A))) 4 := by
    have h0 : (AddSubgroup.zmultiples y).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    obtain n | n | n : (AddSubgroup.zmultiples y).index = 2 ∨
        (AddSubgroup.zmultiples y).index = 3 ∨ (AddSubgroup.zmultiples y).index = 4 := by omega
    · exact LayerStages.isHamiltonDecomposableInto_of_layers_two_tours zeroL' rfl gen' n even
        (by omega) (by omega) cycles
    · exact LayerStages.isHamiltonDecomposableInto_of_layers_three_tours zeroL' rfl gen' n even
        (by omega) (by omega) cycles
    · exact LayerStages.isHamiltonDecomposableInto_of_layers_four_tours zeroL' rfl gen' n even
        (by omega) (by omega) cycles
  rwa [circulantGraph_sdiff_pair zero hy (neg y hy)]

/-- **Eight neighbours, the multiples of one step have index 3.** The six other steps generate a
subgroup with 19 elements or more, other than the whole group. The graph splits into four Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_index_three [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S)
    (three : (AddSubgroup.zmultiples y).index = 3)
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (size : 19 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rcases Nat.even_or_odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index with
    even | odd
  · exact isHamiltonDecomposableInto_of_index_le_four eight zero neg gen hy (by omega) (by omega)
      even (Or.inl size)
  · obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy (ne_neg_of_index
      (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) (by omega))
    rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
    exact LayerStages.isHamiltonDecomposableInto_of_layers_three_tours_odd
      (fun h => zeroL (Finset.mem_coe.1 h)) rfl (closure_insert_rest gen y) three odd
      (mt AddSubgroup.index_eq_one.1 top) size cycles

/-- **Eight neighbours, one cycle of the layers joins all the tours.** The six other steps generate
a subgroup of odd index, and the index of the multiples of `y` is not larger. It is odd, or one of
the six is a multiple of `y`. The subgroup has 24 elements or more, or 19 or more if the index of
the multiples of `y` is 2. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_index_le [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S)
    (one : (AddSubgroup.zmultiples y).index ≠ 1)
    (odd : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (le : (AddSubgroup.zmultiples y).index ≤
      (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (inner : Odd (AddSubgroup.zmultiples y).index ∨
      ∃ x ∈ S \ {y, -y}, x ∈ AddSubgroup.zmultiples y)
    (size : 24 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ∨
      (AddSubgroup.zmultiples y).index = 2 ∧
        19 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have gen' := closure_insert_rest gen y
  have n0 : (AddSubgroup.zmultiples y).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have ne : y ≠ -y := fun k => by
    have y2 : 2 • y = 0 := by
      rw [two_nsmul]
      exact add_eq_zero_iff_eq_neg.2 k
    -- the index of the subgroup is 1 or 2
    have top := LayerStages.zmultiples_mk_eq_top (a := y)
      (H := AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) (by
        rw [eq_top_iff, ← gen', AddSubgroup.closure_le, Set.insert_subset_iff]
        exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y), fun t ht =>
          AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ht)⟩)
    have h1 := addOrderOf_eq_card_of_zmultiples_eq_top top
    have h2 := addOrderOf_le_of_nsmul_eq_zero (x := QuotientAddGroup.mk
      (s := AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) y) two_pos (by
      rw [← QuotientAddGroup.mk_nsmul, y2, QuotientAddGroup.mk_zero])
    rw [h1] at h2
    change AddSubgroup.index _ ≤ 2 at h2
    obtain ⟨j, hj⟩ := odd
    omega
  obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_layers_one_joins
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl gen' one odd le (by simpa using inner) size cycles

/-- **Eight neighbours, one step has order 3** and the six others are in six different classes
modulo its multiples, none of them the class of 0. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_order_three [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (three : addOrderOf y = 3)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have ne : y ≠ -y := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel y)
    omega
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LiftedTours.isHamiltonDecomposableInto_of_order_three six negL three out sep
    (closure_insert_rest gen y)

/-- **Eight neighbours, one step has odd order** `k ≥ 3`, its multiples have index `3 k - 2` or
more, and the six others are in six different classes modulo them, none of them the class of 0. The
graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_odd_step [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (odd : Odd (addOrderOf y))
    (index : 3 * addOrderOf y ≤ (AddSubgroup.zmultiples y).index + 2)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have h1 : addOrderOf y ≠ 1 := fun h => zero (AddMonoid.addOrderOf_eq_one_iff.1 h ▸ hy)
  obtain ⟨j, hj⟩ := odd
  by_cases three : addOrderOf y = 3
  · exact isHamiltonDecomposableInto_of_order_three eight zero neg gen hy three out sep
  have ne : y ≠ -y := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel y)
    omega
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LiftedTours.isHamiltonDecomposableInto_of_odd_step six negL ⟨j, hj⟩ (by omega) index out
    sep (closure_insert_rest gen y)

/-- **Eight neighbours, one step has even order** `k ≥ 8`, its multiples have index `3 k - 2` or
more, and the six others are in six different classes modulo them, none of them the class of 0. The
graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_even_step [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (even : Even (addOrderOf y))
    (long : 8 ≤ addOrderOf y)
    (index : 3 * addOrderOf y ≤ (AddSubgroup.zmultiples y).index + 2)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have ne : y ≠ -y := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel y)
    omega
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LiftedTours.isHamiltonDecomposableInto_of_even_step six negL even long index out
    sep (closure_insert_rest gen y)

/-- **Eight neighbours, one step has order 4**, its multiples have index 13 or more, and the six
others are in six different classes modulo them, none of them the class of 0. The graph splits into
four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_order_four [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (four : addOrderOf y = 4)
    (index : 13 ≤ (AddSubgroup.zmultiples y).index)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have ne : y ≠ -y := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel y)
    omega
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LiftedTours.isHamiltonDecomposableInto_of_step_of_order_four six negL four index out sep
    (closure_insert_rest gen y)

/-- **Eight neighbours, one step has 88 classes or more**, and is not its own opposite. The six
others are in six different classes modulo its multiples, none of them the class of 0. The graph
splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_many_classes [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (index : 88 ≤ (AddSubgroup.zmultiples y).index)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have h0 : 0 < addOrderOf y := addOrderOf_pos y
  have h1 : addOrderOf y ≠ 1 := fun h => zero (AddMonoid.addOrderOf_eq_one_iff.1 h ▸ hy)
  have h2 : addOrderOf y ≠ 2 := fun h => ne (eq_neg_of_add_eq_zero_left (by
    rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero]))
  rcases (by omega : addOrderOf y = 3 ∨ addOrderOf y = 5 ∨ addOrderOf y = 7 ∨ addOrderOf y = 4 ∨
    addOrderOf y = 6 ∨ 8 ≤ addOrderOf y) with h | h | h | h | h
  · exact isHamiltonDecomposableInto_of_order_three eight zero neg gen hy h out sep
  · exact isHamiltonDecomposableInto_of_odd_step eight zero neg gen hy ⟨2, h⟩ (by omega) out sep
  · exact isHamiltonDecomposableInto_of_odd_step eight zero neg gen hy ⟨3, h⟩ (by omega) out sep
  · exact isHamiltonDecomposableInto_of_order_four eight zero neg gen hy h (by omega) out sep
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LiftedTours.isHamiltonDecomposableInto_of_many_classes six negL h index out sep
    (closure_insert_rest gen y)

end EightSteps
