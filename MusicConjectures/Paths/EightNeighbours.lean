module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighboursAll
public import KnownResultsPaperLib.Combinatorics.Graph.HamiltonUnion
public import MusicConjectures.Paths.SixNeighboursAll

/-!
# Eight neighbours, when the steps split into two parts that each generate the group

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

This is an easy part of the case of eight neighbours of a question of B. Alspach (Research problem
59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4). Many sets of steps have no
such parts: on 14 notes, the steps 1, 2, 4 and 6, since only 1 leaves the even notes. Two preprints
of December 2026 claim more, and we know of no confirmation of either; neither is refereed. Q. Peng
and P. Wu, *Hamilton decompositions of eight-regular abelian Cayley graphs* (zenodo.25152780),
Theorem A p. 1, claims every case with eight neighbours. P. Wu and Q. Peng, *Hamilton decompositions
of abelian Cayley graphs in all even valencies*, Theorem A p. 1, takes that case from it. Nothing
here uses them.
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

end EightSteps
