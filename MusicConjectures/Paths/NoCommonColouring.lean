module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.EvenToursThreeLayers
public import MusicConjectures.Paths.FewerTours

/-!
# An even number of tours: when no colouring of the tours is in the way

A step `a` makes `n` tours over the classes of the subgroup `H` that the six other steps `L`
generate, and `s` is the first multiple of `a` in `H`. When `n` is even, `FewerTours.lean` and
`EvenToursThreeLayers.lean` need one thing more: there is no colouring of `H` with two colours
that `s` keeps and that every step of `L` changes. They get it from a step of `L` that is twice an
element. Here it comes from a weaker condition, which is also necessary:

> some step of `L` is a sum of sums `x + y` of two steps of `L`, of their opposites, and of
> multiples of `a`.

For example `x + y + z` is a multiple of `a` for three steps of `L` that hold the opposite of
one of them.

* `not_forall_flip_of_mem_closure`: under this condition there is no such colouring.
* **`isHamiltonDecomposableInto_of_fewer_tours_of_sum`**: `n ≥ 4` even, fewer tours than
  classes of `H`, an odd number of classes, and 29 elements or more in `H`.
* **`isHamiltonDecomposableInto_of_even_group_of_sum`**: `n ≥ 4` even, an odd number of classes
  of `H`, 3 or more, and `6 n + 17` elements or more in `H`.

In both, the graph of all eight steps splits into four Hamilton cycles, if the six split `H` into
three.

* **`EightSteps.isHamiltonDecomposableInto_of_evenTours_sum`**: the two together, for a set of
  eight steps of a finite commutative group and one of them, `y`, that is not its own opposite.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

universe u

variable {A : Type u} [AddCommGroup A] [Finite A] {a : A} {L : Set A} {H : AddSubgroup A}

/-- **No common colouring**: if each step of `L` leads from one colour to the other, and a step of
`L` is a sum of sums of two steps of `L` and of multiples of `a`, then the steps `s` do not all
keep the colours. Here `s` is the first multiple of `a` in the subgroup `H`. -/
theorem not_forall_flip_of_mem_closure (hH : AddSubgroup.closure L = H)
    (gen : AddSubgroup.zmultiples a ⊔ H = ⊤) (s : H) (hs : (s : A) = H.index • a)
    (mix : ∃ d ∈ L, d ∈ AddSubgroup.closure ({t | ∃ x ∈ L, ∃ y ∈ L, t = x + y} ∪ {a}))
    {ε : H → Bool} (hε : ∀ t, ε (t + s) = ε t)
    (flip : ∀ d : H, (d : A) ∈ L → ∀ t, ε (t + d) = !ε t) : False := by
  have mem : ∀ {t}, t ∈ L → t ∈ H := fun ht => hH ▸ AddSubgroup.subset_closure ht
  have keep : ∀ u ∈ AddSubgroup.zmultiples s, ∀ t, ε (t + u) = ε t := by
    intro u hu
    rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at hu
    obtain ⟨k, rfl⟩ := hu
    induction k with
    | zero => simp
    | succ k ih => intro t; rw [succ_nsmul, ← add_assoc, hε, ih]
  -- an element of the closure is an element of `H` that keeps the colours, and a multiple of `a`
  have key : ∀ g ∈ AddSubgroup.closure ({t | ∃ x ∈ L, ∃ y ∈ L, t = x + y} ∪ {a}),
      ∃ (k : ℤ) (h : H), g = h + k • a ∧ ∀ t, ε (t + h) = ε t := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨x, hx, y, hy, rfl⟩ | rfl
      · exact ⟨0, ⟨x, mem hx⟩ + ⟨y, mem hy⟩, by simp, fun t => by
          rw [← add_assoc, flip _ hy, flip _ hx, Bool.not_not]⟩
      · exact ⟨1, 0, by simp, fun t => by rw [add_zero]⟩
    | zero => exact ⟨0, 0, by simp, fun t => by rw [add_zero]⟩
    | add u v _ _ hu hv =>
      obtain ⟨k, h, rfl, e⟩ := hu
      obtain ⟨k', h', rfl, e'⟩ := hv
      exact ⟨k + k', h + h', by rw [add_zsmul, AddSubgroup.coe_add]; abel,
        fun t => by rw [← add_assoc, e', e]⟩
    | neg u _ hu =>
      obtain ⟨k, h, rfl, e⟩ := hu
      exact ⟨-k, -h, by rw [neg_zsmul, AddSubgroup.coe_neg]; abel,
        fun t => by rw [← e (t + -h), neg_add_cancel_right]⟩
  obtain ⟨d, dL, hd⟩ := mix
  obtain ⟨k, h, e, same⟩ := key d hd
  have back : (⟨d, mem dL⟩ - h : H) ∈ AddSubgroup.zmultiples s :=
    mem_zmultiples_index_nsmul gen s hs (by
      change d - (h : A) ∈ _
      rw [e, add_sub_cancel_left]
      exact zsmul_mem (AddSubgroup.mem_zmultiples a) k)
  have h1 := flip ⟨d, mem dL⟩ dL 0
  rw [show (⟨d, mem dL⟩ : H) = h + (⟨d, mem dL⟩ - h) by abel, ← add_assoc, keep _ back, same] at h1
  simp at h1

omit [Finite A] in
/-- `a` and `H` generate everything. -/
theorem zmultiples_sup_eq_top (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
  rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
  exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
    AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩

/-- **Fewer tours than layers, an even number of tours**: a step `a` with `n ≥ 4` tours, `n`
even, and six steps `L` that generate a subgroup of 29 elements or more with an odd number of
classes, more than `n`. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_fewer_tours_of_sum (h0 : 0 ∉ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (size : 29 ≤ Nat.card H) (even : Even (AddSubgroup.zmultiples a).index)
    (n4 : 4 ≤ (AddSubgroup.zmultiples a).index) (odd : Odd H.index)
    (lt : (AddSubgroup.zmultiples a).index < H.index)
    (mix : ∃ d ∈ L, d ∈ AddSubgroup.closure ({t | ∃ x ∈ L, ∃ y ∈ L, t = x + y} ∪ {a}))
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  obtain ⟨x, hx⟩ := id odd
  obtain ⟨y, hy⟩ := id even
  refine isHamiltonDecomposableInto_of_layers_tours_gaps (k := (AddSubgroup.zmultiples a).index)
    h0 hH hg (Or.inr (by omega)) (by omega) (by omega) ⟨x - y, by omega⟩ (Or.inr (by omega))
    (fun s hs index C deg conn _ edge m hm =>
      exists_state_of_fewer_tours index size deg conn (fun ε hε => ?_) (Or.inr ⟨even, n4, rfl⟩) hm)
    three
  by_contra no
  push Not at no
  refine not_forall_flip_of_mem_closure hH (zmultiples_sup_eq_top hH hg) s hs mix hε
    fun d hd t => ?_
  obtain ⟨r, h⟩ := edge d hd t
  exact Bool.eq_not.2 (no r _ _ h).symm

/-- **Three layers or more, an odd number, and an even number of tours**, for a step `a` with
`n ≥ 4` tours and steps `L` that generate a subgroup of `6 n + 17` elements or more and split it
into three Hamilton cycles. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_even_group_of_sum (h0 : 0 ∉ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (even : Even (AddSubgroup.zmultiples a).index) (n4 : 4 ≤ (AddSubgroup.zmultiples a).index)
    (odd : Odd H.index) (m3 : 3 ≤ H.index)
    (mix : ∃ d ∈ L, d ∈ AddSubgroup.closure ({t | ∃ x ∈ L, ∃ y ∈ L, t = x + y} ∪ {a}))
    (size : 6 * (AddSubgroup.zmultiples a).index + 17 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  have gen := zmultiples_sup_eq_top hH hg
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index :=
    index_zmultiples_index_nsmul gen s rfl
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have key := isHamiltonDecomposableInto_of_even (m := m) (s := s) h1 (fun r r' h => h2 h) index
    even n4 (by rwa [hm, odd_even_succ.1] at odd) (by omega)
    (by rwa [← Nat.card_eq_fintype_card]) fun ε hε => by
      by_contra no
      push Not at no
      refine not_forall_flip_of_mem_closure hH gen s rfl mix hε fun d hd t => ?_
      have : (⨆ r, C r).Adj t (t + d) := by
        rw [h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
        exact Or.inr (by simpa using hd)
      obtain ⟨r, h⟩ := iSup_adj.1 this
      exact Bool.eq_not.2 (no r _ _ h).symm
  rwa [h3, ← hm] at key

end LayerStages

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A]

/-- **Eight neighbours, an even number of tours and an odd number of layers**, 3 or more, in any
finite commutative group. The step `y` has `n ≥ 4` classes, `n` even. The six steps other than `y`
and `-y` generate a subgroup with an odd number of classes, and one of the six is a sum of sums of
two of them and of multiples of `y`. The subgroup has 29 elements or more and more than `n`
classes, or `6 n + 17` elements or more. -/
theorem isHamiltonDecomposableInto_of_evenTours_sum [Finite A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (own : y + y ≠ 0)
    (even : Even (AddSubgroup.zmultiples y).index) (n4 : 4 ≤ (AddSubgroup.zmultiples y).index)
    (odd : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (m3 : 3 ≤ (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (mix : ∃ d ∈ ((S \ {y, -y} : Finset A) : Set A), d ∈ AddSubgroup.closure
      ({t | ∃ x ∈ ((S \ {y, -y} : Finset A) : Set A),
        ∃ z ∈ ((S \ {y, -y} : Finset A) : Set A), t = x + z} ∪ {y}))
    (size : 29 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ∧
        (AddSubgroup.zmultiples y).index <
          (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      6 * (AddSubgroup.zmultiples y).index + 17 ≤
        Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨six, zeroL, negL, cycles⟩ := rest eight zero neg hy fun h =>
    own (eq_neg_iff_add_eq_zero.1 h)
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  rcases size with ⟨size, lt⟩ | size
  · exact LayerStages.isHamiltonDecomposableInto_of_fewer_tours_of_sum
      (fun h => zeroL (Finset.mem_coe.1 h)) rfl (closure_insert_rest gen y) size even n4 odd lt
      mix cycles
  · exact LayerStages.isHamiltonDecomposableInto_of_even_group_of_sum
      (fun h => zeroL (Finset.mem_coe.1 h)) rfl (closure_insert_rest gen y) even n4 odd m3 mix
      size cycles

end EightSteps
