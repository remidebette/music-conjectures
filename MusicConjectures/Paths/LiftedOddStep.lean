module

public import MusicConjectures.Paths.LiftedEvenIndex

/-!
# A step of even order and even index, beside a step of odd index

**`LiftedTours.isHamiltonDecomposableInto_of_even_order`**, in any finite commutative group: the
step `s` has even order and its multiples have even index 8 or more, the multiples of `r` have odd
index, and `r`, `-r`, `t`, `-t` are four different elements modulo `s`. Then the graph of the
three steps splits into three Hamilton cycles.

The edges of `r` and `t` are two bundles of tours modulo `s` (`LiftedTours.lean`), and one of the
two shifts must be odd (`LiftedLong.lean`, `LiftedTwoOdd.lean`). The bundle of the colour of `r`
always has an odd shift, whatever squares are switched (`exists_tours_of_odd`):

* Take a labelling modulo 2 that goes up by one with `s`. If the shift were even, it could be
  constant on the bundle.
* Its changes along the steps `r` would then come in equal pairs, two for each switch, and add up
  to 0 (`sum_eq_zero_of_switched`).
* But they add up to 1 round each coset of the multiples of `r` (`odd_of_index`), and the number of
  cosets is odd (`sum_eq_index`).

`OddSplit.lean` has the same count for one switch in each gap, when the classes are the multiples of
one element.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119; the proof
is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

section sums

variable {Q : Type v} [AddCommGroup Q] [Fintype Q] {a b : Q} {S : Set Q} {F : Q → ZMod 2}

/-- What is 0 but at the switches, and the same on the two sides of each, adds up to 0. -/
theorem sum_eq_zero_of_switched (hV : Valid a b S) (h0 : ∀ x, x ∉ S → x - b ∉ S → F x = 0)
    (h1 : ∀ x ∈ S, F (x + b) = F x) : ∑ x, F x = 0 := by
  classical
  have e : ∀ x, F x = (if x ∈ S then F x else 0) + if x - b ∈ S then F (x - b) else 0 := by
    intro x
    by_cases p : x ∈ S
    · have q : x - b ∉ S := fun h => (hV _ h).2 (by rwa [sub_add_cancel])
      rw [ite_eq_left p, ite_eq_right q, add_zero]
    · by_cases q : x - b ∈ S
      · rw [ite_eq_right p, ite_eq_left q, zero_add, ← h1 _ q, sub_add_cancel]
      · rw [ite_eq_right p, ite_eq_right q, h0 x p q, add_zero]
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib,
    Fintype.sum_equiv (Equiv.subRight b) (fun x => if x - b ∈ S then F (x - b) else 0)
      (fun x => if x ∈ S then F x else 0) fun _ => rfl]
  exact two _

/-- What adds up to 1 round each coset of the multiples of `a` adds up to their number. -/
theorem sum_eq_index (h : ∀ x, ∑ j ∈ Finset.range (addOrderOf a), F (x + (j : ℤ) • a) = 1) :
    ∑ x, F x = (AddSubgroup.zmultiples a).index := by
  classical
  rw [← Finset.sum_fiberwise (g := fun x : Q => (x : Q ⧸ AddSubgroup.zmultiples a))]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun y _ => ?_]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, AddSubgroup.index,
      Nat.card_eq_fintype_card]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← h x]
  symm
  refine Finset.sum_bij (fun j _ => x + (j : ℤ) • a) (fun j _ => ?_) (fun i hi j hj hij => ?_)
    (fun y hy => ?_) fun _ _ => rfl
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
      ⟨j, by abel⟩)).symm⟩
  · have := add_left_cancel hij
    rw [natCast_zsmul, natCast_zsmul] at this
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj) this
  · rw [Finset.mem_filter] at hy
    obtain ⟨z, hz⟩ := QuotientAddGroup.eq.1 hy.2.symm
    have hL : (0 : ℤ) < addOrderOf a := by exact_mod_cast addOrderOf_pos a
    have r0 := Int.emod_nonneg z hL.ne'
    have r1 := Int.emod_lt_of_pos z hL
    refine ⟨(z % addOrderOf a).toNat, by rw [Finset.mem_range]; omega, ?_⟩
    rw [Int.toNat_of_nonneg r0, mod_addOrderOf_zsmul]
    simp only at hz
    rw [hz]; abel

end sums

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ}

/-- A step `r` of odd index: its number of cosets on the classes is odd, and going round one of them
makes an odd number of steps `s`. -/
theorem odd_of_index [Finite A] {r : A} (hm : addOrderOf s % 2 = 0)
    (hr : (AddSubgroup.zmultiples r).index % 2 = 1) :
    (AddSubgroup.zmultiples (cls s r)).index % 2 = 1 ∧
      ∃ z : ℤ, (addOrderOf (cls s r) : ℤ) • r = z • s ∧ z % 2 = 1 := by
  have h0 : (addOrderOf (cls s r) : ℤ) • cls s r = 0 := by simp [addOrderOf_nsmul_eq_zero]
  rw [← QuotientAddGroup.mk_zsmul] at h0
  obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  constructor
  · have h1 : (AddSubgroup.zmultiples (cls s r)).index ∣ (AddSubgroup.zmultiples r).index := by
      have h2 := AddSubgroup.index_map_dvd (AddSubgroup.zmultiples r)
        (f := QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) (QuotientAddGroup.mk'_surjective _)
      rwa [AddMonoidHom.map_zmultiples] at h2
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 hr).of_dvd_nat h1)
  · refine ⟨z, hz.symm, ?_⟩
    by_contra hz2
    obtain ⟨w, rfl⟩ : (2 : ℤ) ∣ z := by omega
    obtain ⟨m', hm'⟩ : 2 ∣ addOrderOf s := by omega
    have c1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples r)
    have c2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples s)
    have c3 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (cls s r))
    rw [Nat.card_zmultiples] at c1 c2 c3
    change _ = (AddSubgroup.zmultiples s).index at c3
    have h3 : addOrderOf r ∣ m' * addOrderOf (cls s r) := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul, ← natCast_zsmul r, ← hz, ← natCast_zsmul,
        smul_smul, show (m' : ℤ) * (2 * w) = w * (addOrderOf s : ℕ) by rw [hm']; push_cast; ring,
        mul_smul, natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    obtain ⟨k, hk⟩ := h3
    have h4 : addOrderOf r * (AddSubgroup.zmultiples r).index =
        addOrderOf r * (2 * (k * (AddSubgroup.zmultiples (cls s r)).index)) := by
      rw [c1, ← c2, ← c3, hm']
      linear_combination 2 * (AddSubgroup.zmultiples (cls s r)).index * hk
    have h5 := Nat.eq_of_mul_eq_mul_left (addOrderOf_pos r) h4
    omega

/-- **The colour of `r` has an odd shift**, for any switches that make both colours one cycle. -/
theorem exists_tours_of_odd [Finite A] {r t : A}
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (st : Steps (cls s r) (cls s t))
    (hm : m % 2 = 0) (oH : (AddSubgroup.zmultiples (cls s r)).index % 2 = 1) {z : ℤ}
    (hz : (addOrderOf (cls s r) : ℤ) • r = z • s) (oz : z % 2 = 1)
    {S : Set (A ⧸ AddSubgroup.zmultiples s)} (V : Valid (cls s r) (cls s t) S)
    (C₁ : (switched (cls s r) (cls s t) S).Connected)
    (C₂ : (switched (cls s t) (cls s r) S).Connected) :
    ∃ p c q c', Tour s m d p c ∧ Tour s m d q c' ∧ Disjoint (graph s p) (graph s q) ∧
      graph s p ⊔ graph s q = circulantGraph {r, t} ∧ c % 2 = 1 := by
  have e' := sup_switched (S := S) st
  have key : ∀ {K}, K ≤ circulantGraph {cls s r, cls s t} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected →
        PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  obtain ⟨p, c, q, c', T, T', G₁, -, D, hG⟩ := exists_tours_of_cycles order hd hN st
    (key (e' ▸ le_sup_left) (encard_neighborSet st V) C₁)
    (key (e' ▸ le_sup_right) (encard_neighborSet st.symm V.symm) C₂) (disjoint_switched st) e'
  refine ⟨p, c, q, c', T, T', D, hG, ?_⟩
  by_contra hc
  obtain ⟨f, hf, hp⟩ := exists_const_label T hd hm (by omega)
  -- the change of the label along `r`, on the classes
  let F : A ⧸ AddSubgroup.zmultiples s → ZMod 2 := fun x => f (x.out + r) - f x.out
  have Fv : ∀ x, F (cls s x) = f (x + r) - f x := by
    intro x
    obtain ⟨z, hz⟩ := cls_eq.1 (show cls s x = cls s (cls s x).out from
      (QuotientAddGroup.out_eq' _).symm)
    simp only [F]
    rw [hz, add_right_comm, label_zsmul hf, label_zsmul hf, add_sub_add_right_eq_sub]
  have r0 : r ≠ 0 := fun h => st.left_ne (by rw [h]; rfl)
  have t0 : t ≠ 0 := fun h => st.symm.left_ne (by rw [h]; rfl)
  have along : ∀ x, (switched (cls s r) (cls s t) S).Adj (cls s x) (cls s x + cls s r) →
      f (x + r) = f x := fun x h => hp _ _ ((G₁ _ _).2 ⟨by simp [circulantGraph_adj, r0], h⟩)
  have across : ∀ x, (switched (cls s r) (cls s t) S).Adj (cls s x) (cls s x + cls s t) →
      f (x + t) = f x := fun x h => hp _ _ ((G₁ _ _).2 ⟨by simp [circulantGraph_adj, t0], h⟩)
  have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples s)
  have s0 : ∑ x, F x = 0 := by
    refine sum_eq_zero_of_switched V (fun x h1 h2 => ?_) fun x h1 => ?_
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [Fv, along x (adj_left st h1 h2), sub_self]
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      change F (cls s (x + t)) = F (cls s x)
      rw [Fv, Fv, across x (adj_right st (Or.inl h1)), add_right_comm, across (x + r)]
      exact adj_right st (Or.inr (by
        change cls s x + cls s r - cls s r ∈ S; rwa [add_sub_cancel_right]))
  have s1 := sum_eq_index (a := cls s r) (F := F) fun x => ?_
  · rw [s0] at s1
    have h2 := (ZMod.natCast_eq_zero_iff _ 2).1 s1.symm
    omega
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    have tele : ∀ k : ℕ, ∑ j ∈ Finset.range k, F (cls s x + (j : ℤ) • cls s r) =
        f (x + (k : ℤ) • r) - f x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change _ + F (cls s (x + (k : ℤ) • r)) = _
        rw [Fv, add_assoc, ← add_one_zsmul]; push_cast; ring
    refine (tele _).trans ?_
    rw [hz, label_zsmul hf, add_sub_cancel_left, ← Int.cast_one,
      ZMod.intCast_eq_intCast_iff']
    exact oz

/-- **A step of even order and even index.** `r` has odd index. -/
theorem isHamiltonDecomposableInto_of_even_order [Finite A] {r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hm : addOrderOf s % 2 = 0)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h8 : 8 ≤ (AddSubgroup.zmultiples s).index)
    (or : (AddSubgroup.zmultiples r).index % 2 = 1) (s2 : s + s ≠ 0)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have c0 : ∀ {x : A}, cls s x = 0 → x ∈ AddSubgroup.zmultiples s := fun {x} =>
    (QuotientAddGroup.eq_zero_iff x).1
  have st : Steps (cls s r) (cls s t) := ⟨fun h => hr (c0 h), fun h => ht (c0 h),
    fun h => h1 (c0 (sub_eq_zero.2 h)), fun h => h2 (c0 h)⟩
  have gen' : AddSubgroup.closure {cls s r, cls s t} = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h3
    exact h3
  have m4 : 4 ≤ addOrderOf s := by
    have p := addOrderOf_pos s
    have : addOrderOf s ≠ 2 := fun h => s2 (by
      have := addOrderOf_nsmul_eq_zero s; rwa [h, two_nsmul] at this)
    omega
  obtain ⟨oH, z, hz, oz⟩ := odd_of_index hm or
  obtain ⟨S, V, C₁, C₂⟩ := st.good gen'
  obtain ⟨p, c, q, c', T, T', D, hG, hc⟩ := exists_tours_of_odd (m := addOrderOf s)
    (d := (AddSubgroup.zmultiples s).index) (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm)
    (by omega) rfl st hm oH hz oz V C₁ C₂
  have hA := apart_of_steps D hG hr ht h1 h2
  rw [circulantGraph_split]
  rcases Int.emod_two_eq_zero_or_one c' with h | h
  · exact isHamiltonDecomposableInto_of_odd_even' T T' hd (by omega) hm m4 hc h D hA (by rw [hG])
  · exact isHamiltonDecomposableInto_of_two_odd T T' hd h8 (by omega) (gcd_odd (Or.inr hc))
      (gcd_odd (Or.inr h)) D hA (by rw [hG])

end LiftedTours
