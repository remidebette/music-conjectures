module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.LayersAnyShift19
public import MusicConjectures.Paths.LayersAnyShift20
public import MusicConjectures.Paths.LayersAnyShift21
public import MusicConjectures.Paths.LayersAnyShift22
public import MusicConjectures.Paths.LayersAnyShift23
public import MusicConjectures.Paths.LayersAnyShift24
public import MusicConjectures.Paths.LayersAnyShift25
public import MusicConjectures.Paths.LayersAnyShift26
public import MusicConjectures.Paths.LayersAnyShift27
public import MusicConjectures.Paths.LayersAnyShift28
public import MusicConjectures.Paths.OddStepLayers12To24
public import MusicConjectures.Paths.OddStepLayers26To28

/-!
# Eight neighbours: the six other steps generate a cyclic subgroup of 28 elements or fewer

A step `y`, and six others, none of which reaches outside a cyclic subgroup `H` with 28 elements or
fewer: `y` goes up from one class of `H` to the next, through `m` classes. The multiples of `y` have
an index of at most `3 m - 2`, which is what three exchanges in each gap between two layers can
join.

**`EightSteps.isHamiltonDecomposableInto_of_few_notes`**: the graph then splits into four Hamilton
cycles.

With 18 elements or fewer this is `EightSteps.isHamiltonDecomposableInto_of_small_cyclic`, but for
one case: `m` is odd, and a subgroup of index 2 holds `y` and none of the six. Then the three steps
are odd numbers in `H`, and parity forbids one exchange for each tour in each gap; one exchange more
settles it (`OddStepLayers.lean`). For 19 to 28 elements the exchanges come from a search too
(`LayersAnyShift.lean`).

Examples: the steps 21, 40, 80 and 120 on 840 notes. The multiples of 40 are 21 notes, in 40 layers,
and 21 makes 21 tours; the bound is 118. And the steps 2, 89, 267 and
445 on 1246 notes: the multiples of 89 are 14 notes, in 89 layers, the steps 89, 267 and 445 are odd
multiples of 89, and 2 makes 2 tours.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- The certificates together. -/
theorem settlesMany_le {N : ℕ} (h : 19 ≤ N) (h' : N ≤ 28) : SettlesMany N := by
  interval_cases N
  exacts [settlesMany_19, settlesMany_20, settlesMany_21, settlesMany_22, settlesMany_23,
    settlesMany_24, settlesMany_25, settlesMany_26, settlesMany_27, settlesMany_28]

/-- The certificates with one exchange more, together. -/
theorem settlesOdd_le {N : ℕ} (h : 12 ≤ N) (h' : N ≤ 28) (even : Even N) : SettlesOdd N := by
  obtain ⟨j, rfl⟩ := even
  have h1 : 6 ≤ j := by omega
  have h2 : j ≤ 14 := by omega
  interval_cases j
  exacts [settlesOdd_12, settlesOdd_14, settlesOdd_16, settlesOdd_18, settlesOdd_20,
    settlesOdd_22, settlesOdd_24, settlesOdd_26, settlesOdd_28]

/-- Three steps on a layer of 28 notes or fewer, for a shift `s` that makes two tours or more. -/
theorem isHamiltonDecomposableInto_of_three_steps {N : ℕ} (seven : 7 ≤ N) (size : N ≤ 28)
    {a b c s x : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : 2 * c < N)
    (cop : Nat.gcd (Nat.gcd (Nat.gcd a b) c) N = 1) (hx : 2 ≤ x) (hs : 2 ≤ Nat.gcd s N)
    (few : Nat.gcd s N ≤ 3 * x - 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 4 := by
  by_cases par : Even N ∧ Odd a ∧ Odd b ∧ Odd c ∧ Even s ∧ Odd x
  · obtain ⟨eN, oa, ob, oc, es, ox⟩ := par
    refine settlesOdd_le ?_ size eN a b c s x ?_ ox ha hab hbc hc cop oa ob oc es few
    · rw [Nat.odd_iff] at oa ob oc
      rw [Nat.even_iff] at eN
      omega
    · rw [Nat.odd_iff] at ox
      omega
  · rcases Nat.lt_or_ge 18 N with large | small
    · exact settlesMany_le large size a b c s x hx ha hab hbc hc cop hs few par
    · exact settlesThree_le seven small a b c s x hx ha hab hbc hc cop few par

/-- **A cyclic layer of 28 places or fewer**, in two layers or more, for a shift that makes two
tours or more. -/
theorem isHamiltonDecomposableInto_of_cyclic {T : Type*} [AddCommGroup T] [Finite T]
    [cyclic : IsAddCyclic T] (size : Nat.card T ≤ 28) {s : T} {L : Finset T} (six : L.card = 6)
    (neg : ∀ t ∈ L, -t ∈ L) (own : ∀ t ∈ L, t + t ≠ 0)
    (gen : AddSubgroup.closure (L : Set T) = ⊤) {x : ℕ} (hx : 2 ≤ x)
    (hs : 2 ≤ (AddSubgroup.zmultiples s).index)
    (few : (AddSubgroup.zmultiples s).index ≤ 3 * x - 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph (L : Set T)) x ⊔ steep (Equiv.addRight s) x) 4 := by
  have hN : 0 < Nat.card T := Nat.card_pos
  have : NeZero (Nat.card T) := ⟨hN.ne'⟩
  let e : T ≃+ ZMod (Nat.card T) := (zmodAddCyclicAddEquiv cyclic).symm
  obtain ⟨index, L', six', neg', own', gen', -, done⟩ :=
    exists_steps_of_addEquiv e s six neg own gen
  refine done x ?_
  obtain ⟨seven, a, b, c, ha, hab, hbc, hc, cop, graph, -⟩ :=
    exists_three_steps_of_closure six' neg' own' gen'
  rw [← index] at hs few
  rw [graph, ← ZMod.natCast_zmod_val (e s)]
  rw [← ZMod.natCast_zmod_val (e s), index_zmultiples_natCast hN] at hs few
  exact isHamiltonDecomposableInto_of_three_steps seven size ha hab hbc hc cop hx hs few

end LayerStages

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, the six other steps generate a cyclic subgroup of 28 elements or fewer**, of
index `m ≥ 2`. If the multiples of `y` have an index of at most `3 m - 2`, the graph splits into
four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_few_notes [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (cyclic : IsAddCyclic (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))
    (size : Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 28)
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (few : (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  by_cases one : (AddSubgroup.zmultiples y).index = 1
  · exact isHamiltonDecomposableInto_of_generator eight zero neg hy
      (AddSubgroup.index_eq_one.1 one)
  have n0 : (AddSubgroup.zmultiples y).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have m0 : (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ≠ 0 :=
    AddSubgroup.index_ne_zero_of_finite
  have m1 := mt AddSubgroup.index_eq_one.1 top
  obtain ⟨six, zeroL, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_six_in_layers six
    (LayerStages.add_self_ne_zero_of_cyclic six zeroL negL fun _ hx =>
      AddSubgroup.subset_closure hx) negL rfl (closure_insert_rest gen y) m1
    fun s L' _ _ index six' neg' own' gen' => LayerStages.isHamiltonDecomposableInto_of_cyclic size
      six' neg' own' gen' (by omega) (by omega) (by omega)

end EightSteps
