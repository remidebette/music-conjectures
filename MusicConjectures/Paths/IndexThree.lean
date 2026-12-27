module

public import MusicConjectures.Paths.IndexTwoBeside
public import MusicConjectures.Paths.LiftedIndexFive
public import MusicConjectures.Paths.ThreeOfIndexThree

/-!
# A step of index three

`±s`, `±r`, `±t` are six different elements that generate a finite commutative group.

* **`IndexThree.isHamiltonDecomposableInto_of_cyclic_layer`**: `r` is a multiple of `t`, and `s` has
  odd index, 3 or more and at most the index of `t`. The graph splits into three Hamilton cycles.
  The classes modulo `t` are the layers, and `s` alone makes an odd number of tours, so parity never
  stands in the way: `AnyLayers.lean`, or the certificates of `SmallLayersGroup.lean` when `t` has
  order 16 or less.
* **`IndexThree.isHamiltonDecomposableInto_of_index_three`**: `s` has index 3, and neither `r` nor
  `t` is a multiple of it. The graph splits into three Hamilton cycles, with no other condition.
* **`IndexThree.isHamiltonDecomposableInto_of_odd_card`**: in a group of odd order, the graph always
  splits into three Hamilton cycles. This is the Main Theorem of Westlund, Liu and Kreher (below).

For the third, either one step has neither of the others among its multiples, and the second or
`LiftedIndexFive.lean` applies; or one step has the two others among its multiples, and generates.

For the second, if one of `r`, `t` is a multiple of the other, the first applies, or
`IndexTwoBeside.lean` when an index is 2. If not, and one of them has index 4 or more, then
`LiftedIndexFive.lean` applies to one of them: it could fail only if `2 r` and `2 t` were multiples
of `t` and of `r`, and modulo the common multiples of `r` and `t` the multiples of `s` would then
have two elements of order 2 (`mem_of_double`). What is left is an index 2 (`IndexTwoGroups.lean`)
and three indices 3 (`ThreeOfIndexThree.lean`).

In a group of odd order the result is that of E. E. Westlund, J. Liu and D. L. Kreher, Discrete
Math. 309 (2009) 5106–5110, Main Theorem p. 5107; its proof for an index of 3 (p. 5109) makes two
pairs of exchanges on the three classes, which is not the way taken here. For any order, Proposition
13, p. 13, of the preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), not refereed and
of which we know no confirmation, claims it. The proof here is ours.
-/

@[expose] public section

namespace IndexThree

open SimpleGraph ColourSwitch WindowTours LayerStages LiftedTours

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A}

/-- The three steps in another order. -/
theorem _root_.WindowTours.SixSteps.swap (h : SixSteps s r t) : SixSteps s t r :=
  ⟨h.a2, h.c2, h.b2, h.ac, h.ab, h.bc.symm, h.ac', h.ab', by rw [add_comm]; exact h.bc'⟩

/-- The three steps turned round. -/
theorem _root_.WindowTours.SixSteps.turn (h : SixSteps s r t) : SixSteps r t s :=
  ⟨h.b2, h.c2, h.a2, h.bc, h.ab.symm, h.ac.symm, h.bc', by rw [add_comm]; exact h.ab',
    by rw [add_comm]; exact h.ac'⟩

omit [AddCommGroup A] in
/-- The same three steps, turned round. -/
theorem insert_turn (s r t : A) : ({s, r, t} : Set A) = {r, t, s} := by
  ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- A subgroup of index 3 and one element more. -/
theorem closure_pair (hs : (AddSubgroup.zmultiples s).index = 3)
    (hr : r ∉ AddSubgroup.zmultiples s) : AddSubgroup.closure {s, r} = ⊤ := by
  have le : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, r} :=
    AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp))
  have h := AddSubgroup.relIndex_mul_index le
  rw [hs] at h
  rcases (Nat.dvd_prime Nat.prime_three).1 (Dvd.intro_left _ h) with h1 | h1
  · exact AddSubgroup.index_eq_one.1 h1
  · rw [h1] at h
    exact absurd (AddSubgroup.relIndex_eq_one.1 (by omega)
      (AddSubgroup.subset_closure (by simp : r ∈ ({s, r} : Set A)))) hr

/-- An element that generates with `r`, and whose double is a multiple of `r`. -/
theorem index_le_two (h : AddSubgroup.closure {r, t} = ⊤)
    (ht : t + t ∈ AddSubgroup.zmultiples r) : (AddSubgroup.zmultiples r).index ≤ 2 := by
  set K := AddSubgroup.zmultiples r
  have top : AddSubgroup.zmultiples (QuotientAddGroup.mk' K t) = ⊤ := by
    rw [← AddMonoidHom.map_zmultiples, eq_top_iff,
      ← AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K), ← h,
      AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · rw [show QuotientAddGroup.mk' K x = 0 from
        (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.mem_zmultiples x)]
      exact zero_mem _
    · exact ⟨x, AddSubgroup.mem_zmultiples x, rfl⟩
  have ord : addOrderOf (QuotientAddGroup.mk' K t) = K.index := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]; rfl
  rw [← ord]
  refine addOrderOf_le_of_nsmul_eq_zero two_pos ?_
  rw [two_nsmul, ← map_add]
  exact (QuotientAddGroup.eq_zero_iff _).2 ht

/-- **Two elements of order 2 among the multiples of `s`**: if `3 r` and `3 t` are multiples of `s`,
`2 r` of `t` and `2 t` of `r`, then `t` is a multiple of `r`, or `r` of `t`. -/
theorem mem_of_double (hs : (AddSubgroup.zmultiples s).index = 3)
    (hr : r + r ∈ AddSubgroup.zmultiples t) (ht : t + t ∈ AddSubgroup.zmultiples r) :
    t ∈ AddSubgroup.zmultiples r ∨ r ∈ AddSubgroup.zmultiples t := by
  by_contra! hn
  obtain ⟨n1, n2⟩ := hn
  set I := AddSubgroup.zmultiples r ⊓ AddSubgroup.zmultiples t
  have three : ∀ x : A, ∃ α : ℤ, α • s = 3 • x := fun x => by
    have := AddSubgroup.nsmul_index_mem (AddSubgroup.zmultiples s) x
    rw [hs] at this
    exact this
  obtain ⟨α, hα⟩ := three r
  obtain ⟨β, hβ⟩ := three t
  let q := QuotientAddGroup.mk' I
  have q0 : ∀ {x : A}, q x = 0 ↔ x ∈ I := fun {x} => QuotientAddGroup.eq_zero_iff x
  have r2 : q (r + r) = 0 := q0.2 ⟨add_mem (AddSubgroup.mem_zmultiples r)
    (AddSubgroup.mem_zmultiples r), hr⟩
  have t2 : q (t + t) = 0 := q0.2 ⟨ht, add_mem (AddSubgroup.mem_zmultiples t)
    (AddSubgroup.mem_zmultiples t)⟩
  have er : α • q s = q r := by
    rw [← map_zsmul, hα, show 3 • r = r + r + r by abel, map_add, r2, zero_add]
  have et : β • q s = q t := by
    rw [← map_zsmul, hβ, show 3 • t = t + t + t by abel, map_add, t2, zero_add]
  set N := addOrderOf (q s)
  have ord : ∀ γ : ℤ, γ • q s = 0 ↔ (N : ℤ) ∣ γ := fun γ => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have odd : ∀ {γ : ℤ} {x : A}, γ • q s = q x → q (x + x) = 0 → x ∉ I →
      ∃ a, 2 * γ = N * (2 * a + 1) := by
    intro γ x h1 h2 h3
    obtain ⟨a, ha⟩ := (ord (2 * γ)).1 (by rw [two_mul, add_smul, h1, ← map_add, h2])
    rcases Int.even_or_odd' a with ⟨a', rfl | rfl⟩
    · refine absurd (q0.1 ?_) h3
      rw [← h1, ord]
      exact ⟨a', by linarith⟩
    · exact ⟨a', ha⟩
  obtain ⟨a, ha⟩ := odd er r2 fun h => n2 h.2
  obtain ⟨b, hb⟩ := odd et t2 fun h => n1 h.1
  have : q (t - r) = 0 := by
    rw [map_sub, ← er, ← et, ← sub_smul, ord]
    exact ⟨b - a, by linarith⟩
  have h := (q0.1 this).1
  exact n1 (by simpa using add_mem h (AddSubgroup.mem_zmultiples r))

variable [Finite A]

/-- When `H` is the multiples of `t`, `x s` is one of them, `c t`, `x` being the index of `H`, and
`gcd c N` is the number of classes of `x s` in `H`, `N` being the order of `t`. -/
theorem exists_shift {H : AddSubgroup A} (hH : AddSubgroup.zmultiples t = H) :
    ∃ c, c • t = H.index • s ∧
      Nat.gcd c (addOrderOf t) = (AddSubgroup.zmultiples (H.index • s)).relIndex H := by
  classical
  have mem : H.index • s ∈ H := H.nsmul_index_mem s
  obtain ⟨c', hc'⟩ := AddSubgroup.mem_zmultiples_iff.1
    (hH.symm ▸ mem : H.index • s ∈ AddSubgroup.zmultiples t)
  have N0 : 0 < addOrderOf t := addOrderOf_pos t
  set N := addOrderOf t with hN
  have hc : (c' % N).toNat • t = H.index • s := by
    have : ((c' % N).toNat : ℤ) = c' % N := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [← hc', ← natCast_zsmul, this, hN, mod_addOrderOf_zsmul]
  generalize (c' % N).toNat = c at hc
  refine ⟨c, hc, ?_⟩
  have cardH : Nat.card H = N := by rw [← hH]; exact Nat.card_zmultiples t
  have h1 := AddSubgroup.relIndex_mul_card (AddSubgroup.zmultiples (H.index • s)) H
  rw [inf_eq_left.2 (AddSubgroup.zmultiples_le.2 mem), Nat.card_zmultiples, cardH, ← hc,
    addOrderOf_nsmul, ← hN, Nat.gcd_comm] at h1
  rw [← hc]
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right c N)
  have h3 : 0 < N / Nat.gcd c N := Nat.div_pos (Nat.le_of_dvd N0 (Nat.gcd_dvd_right c N))
    (Nat.gcd_pos_of_pos_right c N0)
  exact (Nat.eq_of_mul_eq_mul_right h3 (by rw [h1, mul_comm, h2])).symm

/-- **Layers that are the multiples of one step**: `r` is a multiple of `t`, and `s` has odd index,
3 or more and at most the index of `t`. The graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_cyclic_layer (six : SixSteps s r t)
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hr : r ∈ AddSubgroup.zmultiples t)
    (s3 : 3 ≤ (AddSubgroup.zmultiples s).index) (odd : Odd (AddSubgroup.zmultiples s).index)
    (le : (AddSubgroup.zmultiples s).index ≤ (AddSubgroup.zmultiples t).index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  set H := AddSubgroup.zmultiples t with H'
  have hH : AddSubgroup.closure {r, t} = H := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
      (AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)))
    rintro y (rfl | rfl)
    exacts [hr, AddSubgroup.mem_zmultiples y]
  have st : Steps r t := ⟨six.b2, six.c2, six.bc, six.bc'⟩
  have inf := IndexTwo.inf_eq gen hH
  have sup : AddSubgroup.zmultiples s ⊔ H = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    rintro y (rfl | rfl | rfl)
    exacts [AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y), AddSubgroup.mem_sup_right hr,
      AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y)]
  have rel : (AddSubgroup.zmultiples (H.index • s)).relIndex H =
      (AddSubgroup.zmultiples s).index := by
    rw [← inf, AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_right, sup_comm, sup,
      AddSubgroup.relIndex_top_right]
  have x3 : 3 ≤ H.index := s3.trans le
  rcases Nat.lt_or_ge (Nat.card H) 17 with small | large
  swap
  · exact isHamiltonDecomposableInto_of_layers st hH gen x3 large
      (Or.inl ⟨by rwa [rel], by rwa [rel]⟩)
  set N := addOrderOf t with hN
  have cardH : Nat.card H = N := Nat.card_zmultiples t
  have N0 : 0 < N := addOrderOf_pos t
  obtain ⟨c, hc, gcd⟩ := exists_shift (s := s) H'.symm
  rw [rel, ← hN] at gcd
  have gen' : AddSubgroup.closure {s, t} = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    have mt : H ≤ AddSubgroup.closure {s, t} :=
      AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp))
    rintro y (rfl | rfl | rfl)
    exacts [AddSubgroup.subset_closure (by simp), mt hr, mt (AddSubgroup.mem_zmultiples y)]
  have cardA : Nat.card A = H.index * N := by rw [← cardH, H.index_mul_card]
  -- `r` or its opposite is `q t`
  have main : ∀ {r : A} {q : ℕ}, 2 * q ≤ N → r = q • t → r + r ≠ 0 → r ≠ t →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
    rintro r q hq rfl h2 h1
    have q0 : q ≠ 0 := by rintro rfl; exact h2 (by simp)
    have q1 : q ≠ 1 := by rintro rfl; exact h1 (one_nsmul t)
    have qN : 2 * q ≠ N := fun h => h2 (by
      rw [← add_smul, ← two_mul, h, hN, addOrderOf_nsmul_eq_zero])
    have := isHamiltonDecomposableInto_of_small_layers (a := s) (e := t) (N := N) (p := 1) (q := q)
      (x := H.index) (r := c) rfl cardA gen' hc.symm x3 (by omega) one_pos (by omega) (by omega)
      (by simp) (by omega) (by omega) fun h => by
        have h3 : 2 ∣ Nat.gcd c N := Nat.dvd_gcd h.2.2.2.1.two_dvd h.1.two_dvd
        rw [gcd] at h3
        exact Nat.not_even_iff_odd.2 odd (even_iff_two_dvd.2 h3)
    rwa [one_nsmul, Set.pair_comm] at this
  obtain ⟨q, hq, h | h⟩ := IndexTwo.exists_half hr
  · exact main hq h six.b2 six.bc
  · have e3 : circulantGraph {s, r, t} = circulantGraph {s, -r, t} := by
      rw [Set.pair_comm r t, circulantGraph_neg_right, Set.pair_comm t (-r)]
    rw [e3]
    exact main hq h (fun h => six.b2 (by rwa [← neg_add, neg_eq_zero] at h))
      fun h => six.bc' (by rw [← h, add_neg_cancel])

/-- `r` is a multiple of `t`. -/
theorem isHamiltonDecomposableInto_of_beside (six : SixSteps s r t)
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hs : (AddSubgroup.zmultiples s).index = 3)
    (hr : r ∈ AddSubgroup.zmultiples t) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have h0 : (AddSubgroup.zmultiples t).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  rcases Nat.lt_or_ge (AddSubgroup.zmultiples t).index 3 with lt | ge
  · obtain h | h : (AddSubgroup.zmultiples t).index = 1 ∨ (AddSubgroup.zmultiples t).index = 2 := by
      omega
    · have : IsAddCyclic A := ⟨t, fun x => by
        change x ∈ AddSubgroup.zmultiples t
        rw [AddSubgroup.index_eq_one.1 h]; exact AddSubgroup.mem_top x⟩
      exact isHamiltonDecomposableInto_of_isAddCyclic six gen
    · have e : ({s, r, t} : Set A) = {t, s, r} := (insert_turn t s r).symm
      rw [e] at gen ⊢
      exact IndexTwo.isHamiltonDecomposableInto_of_mem six.turn.turn gen h hr
  · exact isHamiltonDecomposableInto_of_cyclic_layer six gen hr (by omega) (by rw [hs]; decide)
      (by omega)

/-- `r` has index 4 or more, and neither of `r`, `t` is a multiple of the other. -/
theorem isHamiltonDecomposableInto_of_apart (six : SixSteps s r t)
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hs : (AddSubgroup.zmultiples s).index = 3)
    (hr : r ∉ AddSubgroup.zmultiples s) (ht : t ∉ AddSubgroup.zmultiples s)
    (rt : r ∉ AddSubgroup.zmultiples t) (tr : t ∉ AddSubgroup.zmultiples r)
    (r4 : 4 ≤ (AddSubgroup.zmultiples r).index) (t2 : (AddSubgroup.zmultiples t).index ≠ 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have pair : ∀ {y : A}, y ∉ AddSubgroup.zmultiples s → 4 ≤ (AddSubgroup.zmultiples y).index →
      s + s ∉ AddSubgroup.zmultiples y := fun h1 h2 h => by
    have := index_le_two (by rw [Set.pair_comm]; exact closure_pair hs h1) h
    omega
  by_cases h1 : t + t ∈ AddSubgroup.zmultiples r
  · have h0 : (AddSubgroup.zmultiples t).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have h2 : (AddSubgroup.zmultiples t).index ≠ 1 := fun h => rt (by
      rw [AddSubgroup.index_eq_one.1 h]; exact AddSubgroup.mem_top r)
    have h3 : (AddSubgroup.zmultiples t).index ≠ 3 := fun h => by
      have := index_le_two (by rw [Set.pair_comm]; exact closure_pair h rt) h1
      omega
    have t4 : 4 ≤ (AddSubgroup.zmultiples t).index := by omega
    by_cases h4 : r + r ∈ AddSubgroup.zmultiples t
    · rcases mem_of_double hs h4 h1 with h | h
      exacts [absurd h tr, absurd h rt]
    · rw [← insert_turn t s r] at gen ⊢
      exact isHamiltonDecomposableInto_of_index_four_le gen t4 six.c2 (pair ht t4) h4 six.ab six.ab'
  · rw [insert_turn s r t] at gen ⊢
    exact isHamiltonDecomposableInto_of_index_four_le gen r4 six.b2 h1 (pair hr r4) six.ac.symm
      (by rw [add_comm]; exact six.ac')

/-- **A step of index 3, in any finite commutative group**: `±s`, `±r`, `±t` are six different
elements that generate the group, `s` has index 3, and neither `r` nor `t` is a multiple of `s`. The
graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_index_three (six : SixSteps s r t)
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hs : (AddSubgroup.zmultiples s).index = 3)
    (hr : r ∉ AddSubgroup.zmultiples s) (ht : t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have gen' : AddSubgroup.closure {s, t, r} = ⊤ := by rwa [Set.pair_comm]
  by_cases rt : r ∈ AddSubgroup.zmultiples t
  · exact isHamiltonDecomposableInto_of_beside six gen hs rt
  by_cases tr : t ∈ AddSubgroup.zmultiples r
  · rw [Set.pair_comm]
    exact isHamiltonDecomposableInto_of_beside six.swap gen' hs tr
  by_cases r2 : (AddSubgroup.zmultiples r).index = 2
  · rw [insert_turn s r t, Set.pair_comm t s]
    exact IndexTwo.isHamiltonDecomposableInto_of_index_two six.turn.swap (closure_pair hs ht) r2
      (by omega)
  by_cases t2 : (AddSubgroup.zmultiples t).index = 2
  · rw [← insert_turn t s r]
    exact IndexTwo.isHamiltonDecomposableInto_of_index_two six.turn.turn (closure_pair hs hr) t2
      (by omega)
  have big : ∀ {x y : A}, x ∉ AddSubgroup.zmultiples y → (AddSubgroup.zmultiples y).index ≠ 2 →
      (AddSubgroup.zmultiples y).index = 3 ∨ 4 ≤ (AddSubgroup.zmultiples y).index := by
    intro x y h1 h2
    have h0 : (AddSubgroup.zmultiples y).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have h3 : (AddSubgroup.zmultiples y).index ≠ 1 := fun h => h1 (by
      rw [AddSubgroup.index_eq_one.1 h]; exact AddSubgroup.mem_top x)
    omega
  rcases big tr r2 with r3 | r4
  · rcases big rt t2 with t3 | t4
    · exact SquareSwitches.isHamiltonDecomposableInto_of_three_index_three hs r3 t3 hr ht tr
    · rw [Set.pair_comm]
      exact isHamiltonDecomposableInto_of_apart six.swap gen' hs ht hr tr rt t4 r2
  · exact isHamiltonDecomposableInto_of_apart six gen hs hr ht rt tr r4 t2

/-- **Every finite commutative group of odd order** (Westlund, Liu and Kreher 2009, Main Theorem):
`±s`, `±r`, `±t` are six different elements that generate the group. The graph splits into three
Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_odd_card (odd : Odd (Nat.card A)) (six : SixSteps s r t)
    (gen : AddSubgroup.closure {s, r, t} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  -- a step with neither of the others among its multiples serves
  have one : ∀ {s r t : A}, SixSteps s r t → AddSubgroup.closure {s, r, t} = ⊤ →
      r ∉ AddSubgroup.zmultiples s → t ∉ AddSubgroup.zmultiples s →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
    intro s r t six gen hr ht
    have o : Odd (AddSubgroup.zmultiples s).index :=
      odd.of_dvd_nat (AddSubgroup.index_dvd_card _)
    have h1 : (AddSubgroup.zmultiples s).index ≠ 1 := fun h => hr (by
      rw [AddSubgroup.index_eq_one.1 h]; exact AddSubgroup.mem_top r)
    by_cases h3 : (AddSubgroup.zmultiples s).index = 3
    · exact isHamiltonDecomposableInto_of_index_three six gen h3 hr ht
    · have o2 := Nat.odd_iff.1 o
      exact isHamiltonDecomposableInto_of_odd_index_five_le gen o2 (by omega) six.a2 hr ht
        six.bc six.bc'
  -- a step with the two others among its multiples generates
  have all : ∀ {x : A}, s ∈ AddSubgroup.zmultiples x → r ∈ AddSubgroup.zmultiples x →
      t ∈ AddSubgroup.zmultiples x →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
    intro x h1 h2 h3
    have top : AddSubgroup.zmultiples x = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      exacts [h1, h2, h3]
    have : IsAddCyclic A := ⟨x, fun y => by
      change y ∈ AddSubgroup.zmultiples x
      rw [top]; exact AddSubgroup.mem_top y⟩
    exact isHamiltonDecomposableInto_of_isAddCyclic six gen
  have tr : ∀ {x y z : A}, x ∈ AddSubgroup.zmultiples y → y ∈ AddSubgroup.zmultiples z →
      x ∈ AddSubgroup.zmultiples z := fun h1 h2 => AddSubgroup.zmultiples_le.2 h2 h1
  have self : ∀ x : A, x ∈ AddSubgroup.zmultiples x := AddSubgroup.mem_zmultiples
  by_cases hs : r ∉ AddSubgroup.zmultiples s ∧ t ∉ AddSubgroup.zmultiples s
  · exact one six gen hs.1 hs.2
  by_cases hr : t ∉ AddSubgroup.zmultiples r ∧ s ∉ AddSubgroup.zmultiples r
  · rw [insert_turn s r t] at gen ⊢
    exact one six.turn gen hr.1 hr.2
  by_cases ht : s ∉ AddSubgroup.zmultiples t ∧ r ∉ AddSubgroup.zmultiples t
  · rw [← insert_turn t s r] at gen ⊢
    exact one six.turn.turn gen ht.1 ht.2
  have hs' : r ∈ AddSubgroup.zmultiples s ∨ t ∈ AddSubgroup.zmultiples s := by tauto
  have hr' : t ∈ AddSubgroup.zmultiples r ∨ s ∈ AddSubgroup.zmultiples r := by tauto
  have ht' : s ∈ AddSubgroup.zmultiples t ∨ r ∈ AddSubgroup.zmultiples t := by tauto
  rcases hs' with a | a <;> rcases hr' with b | b <;> rcases ht' with c | c
  · exact all (self s) a (tr b a)
  · exact all (self s) a (tr b a)
  · exact all c (tr a c) (self t)
  · exact all (tr b c) c (self t)
  · exact all (tr c b) (self r) b
  · exact all (self s) (tr c a) a
  · exact all b (self r) (tr a b)
  · exact all (self s) (tr c a) a

end IndexThree
