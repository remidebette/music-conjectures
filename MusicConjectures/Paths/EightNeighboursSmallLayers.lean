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

/-!
# Eight neighbours: the six other steps generate a cyclic subgroup of 28 elements or fewer

A step `y`, and six others, none of which reaches outside a cyclic subgroup `H` with 28 elements or
fewer: `y` goes up from one class of `H` to the next, through `m` classes. The multiples of `y` have
an index of at most `3 m - 2`, which is what three exchanges in each gap between two layers can
join.

**`EightSteps.isHamiltonDecomposableInto_of_few_notes`**: the graph then splits into four Hamilton
cycles. One case is left out: `m` is odd, and a subgroup of index 2 holds `y` and none of the six.

With 18 elements or fewer this is `EightSteps.isHamiltonDecomposableInto_of_small_cyclic`. For 19 to
28 the exchanges come from a search too (`LayersAnyShift.lean`). Example: the steps 21, 40, 80 and
120 on 840 notes. The multiples of 40 are 21 notes, in 40 layers, and 21 makes 21 tours; the bound
is 118.
-/

@[expose] public section

namespace LayerStages

/-- The certificates together. -/
theorem settlesMany_le {N : ℕ} (h : 19 ≤ N) (h' : N ≤ 28) : SettlesMany N := by
  interval_cases N
  exacts [settlesMany_19, settlesMany_20, settlesMany_21, settlesMany_22, settlesMany_23,
    settlesMany_24, settlesMany_25, settlesMany_26, settlesMany_27, settlesMany_28]

/-- A cyclic layer of 19 to 28 places, for a shift that makes two tours or more. -/
theorem settlesShift_of_cyclic {T : Type*} [AddCommGroup T] [Finite T] [cyclic : IsAddCyclic T]
    (h : 19 ≤ Nat.card T) (h' : Nat.card T ≤ 28) {s : T}
    (hs : 2 ≤ (AddSubgroup.zmultiples s).index) : SettlesShift s := by
  have hN : 0 < Nat.card T := by omega
  have : NeZero (Nat.card T) := ⟨hN.ne'⟩
  let e : T ≃+ ZMod (Nat.card T) := (zmodAddCyclicAddEquiv cyclic).symm
  refine SettlesShift.of_addEquiv e (settlesShift_zmod hN
    fun _ a b c x hx ha hab hbc hc hg hsx hb =>
      settlesMany_le h h' a b c _ x hx ha hab hbc hc hg ?_ hsx hb)
  rw [← index_zmultiples_natCast hN, ZMod.natCast_zmod_val]
  have := AddSubgroup.index_map_equiv (AddSubgroup.zmultiples s) e
  rw [AddMonoidHom.map_zmultiples] at this
  exact hs.trans_eq this.symm

end LayerStages

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, the six other steps generate a cyclic subgroup of 28 elements or fewer**, of
index `m ≥ 2`. The multiples of `y` have an index of at most `3 m - 2`. If `m` is odd, a subgroup of
index 2 that holds `y` holds one of the six too. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_few_notes [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (cyclic : IsAddCyclic (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))
    (size : Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 28)
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (few : (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2)
    (par : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index →
      ∀ K : AddSubgroup A, K.index = 2 → y ∈ K → ∃ t ∈ S \ {y, -y}, t ∈ K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rcases Nat.lt_or_ge 18
    (Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) with large | small
  swap
  · exact isHamiltonDecomposableInto_of_small_cyclic eight zero neg gen hy ne cyclic small top few
      par
  by_cases one : (AddSubgroup.zmultiples y).index = 1
  · exact isHamiltonDecomposableInto_of_generator eight zero neg hy
      (AddSubgroup.index_eq_one.1 one)
  have n0 : (AddSubgroup.zmultiples y).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  obtain ⟨six, zeroL, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_settlesShift six
    (LayerStages.add_self_ne_zero_of_cyclic six zeroL negL fun _ hx =>
      AddSubgroup.subset_closure hx) negL rfl (closure_insert_rest gen y)
    (fun s hs => LayerStages.settlesShift_of_cyclic large size (by omega))
    (mt AddSubgroup.index_eq_one.1 top) few par

end EightSteps
