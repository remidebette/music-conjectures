module

public import MusicConjectures.Paths.MixedLayers
public import MusicConjectures.Paths.EachGenerates
public import MusicConjectures.Paths.EdgeColours

/-!
# Eight neighbours: two steps, each with half of the subgroup of both

`s` and `c` are two steps of a finite commutative group. Twice each one is a multiple of the other,
but neither is a multiple of the other: the multiples of `s` are one half of the subgroup `K` of
both, and so are those of `c`. Two other steps make two closed walks modulo `K`
(`ClassWalks.lean`). One walk takes the step `s` and the other one `c`.

A layer is in one piece or in two halves, by the element of `K` where its walk ends. Both in one
piece is two theorems on four neighbours; one of each is `MixedLayers.lean`; both in halves is
`HalvesPaired.lean`, if both walks end in a common multiple of `s` and `c`. Otherwise the two walks
trade their steps, and one of the first two cases is left.

* **`ClassWalks.isHamiltonDecomposableInto_of_walks`**: the four Hamilton cycles.
* **`EightSteps.isHamiltonDecomposableInto_of_crossed_halves`**: eight neighbours. In the product of
  a note clock of 9 notes and the group of the pairs of residues modulo 8 and modulo 2, the steps
  `(0, (1, 0))` and `(0, (1, 1))` are such a pair.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {s c t t' : A} {d : ℕ} {q q' : ℤ → A}

/-- The lift of a walk has no edge along a step of `K`. -/
theorem Walk.disjoint_step (W : Walk K d q t) (hd : 3 ≤ d) (hs : s ∈ K) (s0 : s ≠ 0) :
    Disjoint (lift K q) (circulantGraph {s}) := by
  rw [disjoint_left]
  intro x x' h h'
  obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
  rw [step_adj s0] at h'
  have hx : ∃ l ∈ K, x' = q i + l := by
    rcases h' with rfl | rfl
    exacts [⟨k + s, K.add_mem hk hs, by rw [add_assoc]⟩,
      ⟨k - s, K.sub_mem hk hs, by rw [add_sub_assoc]⟩]
  obtain ⟨l, hl, rfl⟩ := hx
  rcases (W.lift_adj hd hk).1 h with h | h
  · exact W.ne hd hk hl one_ne_zero (by omega) (by omega) h.symm
  · exact W.ne hd (a := -1) hk hl (by omega) (by omega) (by omega) h.symm

/-- Each walk with its own step, unless both layers fall into halves. -/
theorem isHamiltonDecomposableInto_of_layers [Finite A] (W : Walk K d q t) (W' : Walk K d q' t')
    (hd : 5 ≤ d) (H : Halves K s c) (H' : Halves K c s) (m3 : 3 ≤ addOrderOf s)
    (m3' : 3 ≤ addOrderOf c)
    (ht : ¬ (t ∈ AddSubgroup.zmultiples s ∧ t' ∈ AddSubgroup.zmultiples c))
    (dis : Disjoint (lift K q ⊔ circulantGraph {s}) (lift K q' ⊔ circulantGraph {c})) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (lift K q ⊔ circulantGraph {s} ⊔ (lift K q' ⊔ circulantGraph {c})) 4 := by
  by_cases h1 : t ∈ AddSubgroup.zmultiples s
  · have h2 : t' ∉ AddSubgroup.zmultiples c := fun h => ht ⟨h1, h⟩
    rw [sup_comm]
    exact isHamiltonDecomposableInto_of_mixed W' W hd H' H m3' m3 h2 h1 dis.symm
  by_cases h2 : t' ∈ AddSubgroup.zmultiples c
  · exact isHamiltonDecomposableInto_of_mixed W W' hd H H' m3 m3' h1 h2 dis
  -- both layers in one piece
  have one : ∀ {s c t : A} {q : ℤ → A}, Walk K d q t → Halves K s c → 3 ≤ addOrderOf s →
      t ∉ AddSubgroup.zmultiples s →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (lift K q ⊔ circulantGraph {s}) 2 := by
    intro s c t q W H m3 h1
    have tc : t - c ∈ AddSubgroup.zmultiples s := (H.cover t W.mem).resolve_left h1
    obtain ⟨γ, T, hG⟩ := W.exists_tour (s := s) (m := addOrderOf s)
      (fun k hk => (H.cover k hk).imp_right fun h => by
        have := AddSubgroup.sub_mem _ h tc
        rwa [sub_sub_sub_cancel_right] at this) H.left h1
      (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) (by omega)
    rw [← hG]
    exact exists_two T (by omega) (by omega)
  exact (one W H m3 h1).sup (one W' H' m3' h2) dis

/-- **Two walks modulo the subgroup of two steps.** The multiples of `s` are one half of `K`, and
those of `c` too. Two walks modulo `K` go through 9 classes or more, and their lifts share no edge.
The lifts and the two steps split into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_walks [Finite A] (W : Walk K d q t) (W' : Walk K d q' t')
    (hd : 9 ≤ d) (H : Halves K s c) (H' : Halves K c s) (m3 : 3 ≤ addOrderOf s)
    (m3' : 3 ≤ addOrderOf c) (dis : Disjoint (lift K q) (lift K q')) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (lift K q ⊔ lift K q' ⊔ (circulantGraph {s} ⊔ circulantGraph {c})) 4 := by
  have s0 : s ≠ 0 := fun h => by rw [h] at m3; simp at m3
  have c0 : c ≠ 0 := fun h => by rw [h] at m3'; simp at m3'
  have d1 := W.disjoint_step (by omega) H.left s0
  have d2 := W.disjoint_step (by omega) H.right c0
  have d3 := W'.disjoint_step (by omega) H.left s0
  have d4 := W'.disjoint_step (by omega) H.right c0
  have d5 : Disjoint (circulantGraph {s}) (circulantGraph {c}) :=
    disjoint_steps (fun h => H.out (h ▸ AddSubgroup.mem_zmultiples s)) fun h =>
      H'.out (h ▸ neg_mem (AddSubgroup.mem_zmultiples c))
  have D : Disjoint (lift K q ⊔ circulantGraph {s}) (lift K q' ⊔ circulantGraph {c}) :=
    disjoint_sup_left.2 ⟨disjoint_sup_right.2 ⟨dis, d2⟩, disjoint_sup_right.2 ⟨d3.symm, d5⟩⟩
  have D' : Disjoint (lift K q ⊔ circulantGraph {c}) (lift K q' ⊔ circulantGraph {s}) :=
    disjoint_sup_left.2 ⟨disjoint_sup_right.2 ⟨dis, d1⟩, disjoint_sup_right.2 ⟨d4.symm, d5.symm⟩⟩
  by_cases h1 : t ∈ AddSubgroup.zmultiples s ∧ t' ∈ AddSubgroup.zmultiples c
  · by_cases h2 : t ∈ AddSubgroup.zmultiples c ∧ t' ∈ AddSubgroup.zmultiples s
    · rw [sup_sup_sup_comm]
      exact isHamiltonDecomposableInto_of_halves W W' hd H H' m3 m3' h1.1 h2.1 h2.2
        h1.2 D
    · rw [sup_comm (circulantGraph {s}), sup_sup_sup_comm]
      exact isHamiltonDecomposableInto_of_layers W W' (by omega) H' H m3' m3 h2 D'
  · rw [sup_sup_sup_comm]
    exact isHamiltonDecomposableInto_of_layers W W' (by omega) H H' m3 m3' h1 D

/-- Twice each of two steps is a multiple of the other: each one has half of the subgroup of
both, if it does not have the other one. -/
theorem halves_closure (two : c + c ∈ AddSubgroup.zmultiples s)
    (out : c ∉ AddSubgroup.zmultiples s) : Halves (AddSubgroup.closure {s, c}) s c where
  left := AddSubgroup.subset_closure (by simp)
  right := AddSubgroup.subset_closure (by simp)
  out := out
  cover k hk := by
    obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.1 hk
    have hi : i • s ∈ AddSubgroup.zmultiples s := AddSubgroup.zsmul_mem_zmultiples _ _
    rcases Int.even_or_odd' j with ⟨l, rfl | rfl⟩
    · refine Or.inl (add_mem hi ?_)
      rw [mul_comm, mul_smul, two_smul]; exact AddSubgroup.zsmul_mem _ two l
    · refine Or.inr ?_
      rw [add_smul, one_smul, ← add_assoc, add_sub_cancel_right, mul_comm, mul_smul, two_smul]
      exact add_mem hi (AddSubgroup.zsmul_mem _ two l)

end ClassWalks

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two steps with half of the subgroup of both.** Twice each of the steps `s`
and `c` is a multiple of the other one and is not 0, and neither is a multiple of the other. Their
subgroup has 9 classes or more, and twice none of the two other steps is in it. The graph splits
into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_crossed_halves [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    {s c a b : A} (hs : s ∈ S) (hc : c ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (cs : c + c ∈ AddSubgroup.zmultiples s) (sc : s + s ∈ AddSubgroup.zmultiples c)
    (out : c ∉ AddSubgroup.zmultiples s) (out' : s ∉ AddSubgroup.zmultiples c)
    (s2 : s + s ≠ 0) (c2 : c + c ≠ 0)
    (index : 9 ≤ (AddSubgroup.closure {s, c}).index) (a2 : a + a ∉ AddSubgroup.closure {s, c})
    (b2 : b + b ∉ AddSubgroup.closure {s, c}) (h1 : a ≠ b) (h2 : a + b ≠ 0) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have H := ClassWalks.halves_closure cs out
  have H' := ClassWalks.halves_closure sc out'
  rw [Set.pair_comm] at H'
  set K := AddSubgroup.closure {s, c} with hK
  have three : ∀ {x : A}, x + x ≠ 0 → 3 ≤ addOrderOf x := fun {x} h => by
    have h0 := addOrderOf_pos x
    have h1 : addOrderOf x ≠ 1 := fun h' => h (by simp [AddMonoid.addOrderOf_eq_one_iff.1 h'])
    have h2 : addOrderOf x ≠ 2 := fun h' => h (by
      rw [← two_nsmul, ← h', addOrderOf_nsmul_eq_zero])
    omega
  have twoK : ∀ {x : A}, x + x ∉ K → x + x ≠ 0 := fun h h' => h (h' ▸ K.zero_mem)
  have st : ∀ {x y : A}, x ∈ K → x + x ≠ 0 → y + y ∉ K → Steps x y := fun {x y} hx h h' =>
    ⟨h, twoK h', fun e => h' (e ▸ K.add_mem hx hx), fun e => h' (by
      rw [eq_neg_of_add_eq_zero_right e]; exact K.add_mem (K.neg_mem hx) (K.neg_mem hx))⟩
  have S1 : Steps s c := ⟨s2, c2, fun h => out (h ▸ AddSubgroup.mem_zmultiples s),
    fun h => out (by
      rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem (AddSubgroup.mem_zmultiples s))⟩
  have S2 : Steps a b := ⟨twoK a2, twoK b2, h1, h2⟩
  have e := EdgeColours.circulantGraph_eq eight neg hs hc ha hb S1 S2 (st H.left s2 a2)
    (st H.left s2 b2) (st H.right c2 a2) (st H.right c2 b2)
  have m := EdgeColours.mem_iff_of_eight eight neg hs hc ha hb S1 S2 (st H.left s2 a2)
    (st H.left s2 b2) (st H.right c2 a2) (st H.right c2 b2)
  have gen' : AddSubgroup.closure {(a : A ⧸ K), (b : A ⧸ K)} = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' K)) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _)] at h3
    rw [eq_top_iff, ← h3, AddSubgroup.closure_le]
    have z : ∀ x ∈ K, QuotientAddGroup.mk' K x = 0 := fun x hx =>
      (QuotientAddGroup.eq_zero_iff x).2 hx
    have mem : ∀ y ∈ ({s, c, a, b} : Set A), QuotientAddGroup.mk' K y ∈
        AddSubgroup.closure {(a : A ⧸ K), (b : A ⧸ K)} := by
      rintro y (rfl | rfl | rfl | rfl)
      · rw [z _ H.left]; exact zero_mem _
      · rw [z _ H.right]; exact zero_mem _
      · exact AddSubgroup.subset_closure (Or.inl rfl)
      · exact AddSubgroup.subset_closure (Or.inr rfl)
    rintro _ ⟨x, hx, rfl⟩
    rcases (m x).1 hx with h | h
    · exact mem x (by simpa using h)
    · have := mem (-x) (by simpa using h)
      rw [map_neg] at this
      exact neg_mem_iff.1 this
  obtain ⟨q, t, q', t', W, W', D, hG⟩ := ClassWalks.exists_walks gen' (by omega) a2 b2 h1 h2
  have := ClassWalks.isHamiltonDecomposableInto_of_walks W W' index H H' (three s2) (three c2) D
  rw [hG] at this
  rw [e]
  convert this using 1
  ext x y
  simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end EightSteps
