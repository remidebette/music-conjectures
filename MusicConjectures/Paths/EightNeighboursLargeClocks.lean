module

public import MusicConjectures.Paths.EightNeighboursCrossed
public import MusicConjectures.Paths.EightNeighboursHost
public import MusicConjectures.Paths.OddInside
public import MusicConjectures.Paths.SmallLifts
public import MusicConjectures.Paths.StepShapes
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Eight neighbours on a large note clock

**`EightSteps.isHamiltonDecomposableInto_of_large_cyclic`**: `S` is a set of eight elements that
generates a finite cyclic group, with the opposite of each element. If each step of `S` makes at
most `t` tours, and the group has more than `54 t² (t + 3)` elements, the graph splits into four
Hamilton cycles. Nothing else is asked. `isHamiltonDecomposableInto_of_large_note_clock` says it for
a note clock.

So for a given number `t`, only finitely many note clocks are left.

Short steps make more tours as the note clock grows. For them the numbers of classes count more:

* `isHamiltonDecomposableInto_of_cyclic`: each step makes at most `t` tours, and any two of the
  steps reach at least one element in `m`. The group has more than `2 m (6 m t + 17 t + 16 m² + 68
  m)`
  elements.
* **`isHamiltonDecomposableInto_of_orders`**: any two of the steps reach at least one element
  in `m`, each step comes back after at least `92 m²` times, and the group has more than `336 m³`
  elements.
  The numbers of tours are free. What this does not reach: steps that are short for `m`.

Three theorems share the work. If two steps generate the group, `EightNeighboursHost.lean` does it.
If not, `StepShapes.lean` finds two pairs. Either no step is in the subgroup of the other pair
(`EightNeighboursCrossed.lean`), or one subgroup has an odd number of classes and holds none of the
two other steps (**`EightSteps.isHamiltonDecomposableInto_of_odd_large`**, in any finite commutative
group). The steps 6, 10, 15 and 30 are of the second kind, on every multiple of 30 from
20 550 notes on (`isHamiltonDecomposableInto_of_odd`).

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch HostLayers

variable {A : Type*} [AddCommGroup A]

/-- **Eight neighbours, two pairs, an odd number of classes, and room.** -/
theorem isHamiltonDecomposableInto_of_odd [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d)
    (bc : Steps b c) (bd : Steps b d) {H K : AddSubgroup A} (hH : H = AddSubgroup.closure {a, b})
    (hK : K = AddSubgroup.closure {c, d}) (aK : a ∉ K) (bK : b ∉ K)
    (top : H ⊔ AddSubgroup.zmultiples d = ⊤) (odd : Odd K.index) {p r : ℕ}
    (hp : max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index ≤ p * H.index)
    (hr : max (AddSubgroup.zmultiples c).index (AddSubgroup.zmultiples d).index ≤ r * K.index)
    (room : 4 * p + 4 * r + 16 * (H.index + K.index) < Nat.card (H ⊓ K : AddSubgroup A))
    (rH : 16 * p + 18 * r * K.index + 68 * (H.index + K.index) < Nat.card H)
    (rK : 18 * p * H.index + 16 * r + 68 * (H.index + K.index) < Nat.card K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  exact HostLayers.isHamiltonDecomposableInto_of_odd ab cd ac ad bc bd hH hK aK bK top odd hp
    hr room rH rK

/-- **Large groups for the numbers of tours and of classes**, with an odd number of classes.
Each of the four steps makes at most `t` tours, and each pair reaches at least one element in `m`.
The
group has more than `2 m (17 t + 16 m² + 68 m)` elements. -/
theorem isHamiltonDecomposableInto_of_odd_large [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d)
    (bc : Steps b c) (bd : Steps b d) (aK : a ∉ AddSubgroup.closure {c, d})
    (bK : b ∉ AddSubgroup.closure {c, d})
    (top : AddSubgroup.closure {a, b} ⊔ AddSubgroup.zmultiples d = ⊤)
    (odd : Odd (AddSubgroup.closure {c, d}).index) {t m : ℕ}
    (tours : ∀ u ∈ ({a, b, c, d} : Finset A), (AddSubgroup.zmultiples u).index ≤ t)
    (hm : (AddSubgroup.closure {a, b}).index ≤ m) (km : (AddSubgroup.closure {c, d}).index ≤ m)
    (large : 2 * m * (17 * t + 16 * m ^ 2 + 68 * m) < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨p, hp⟩ := index_le_mul (a := a) (b := b)
  obtain ⟨r, hr⟩ := index_le_mul (a := c) (b := d)
  have pt : p * (AddSubgroup.closure {a, b}).index ≤ t :=
    hp ▸ max_le (tours a (by simp)) (tours b (by simp))
  have rt : r * (AddSubgroup.closure {c, d}).index ≤ t :=
    hr ▸ max_le (tours c (by simp)) (tours d (by simp))
  refine isHamiltonDecomposableInto_of_odd eight neg ha hb hc hd ab cd ac ad bc bd rfl rfl aK bK
    top odd hp.le hr.le ?_ ?_ ?_
  all_goals
    set H := AddSubgroup.closure {a, b} with hH
    set K := AddSubgroup.closure {c, d} with hK
    have k0 : 0 < K.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    have e : 2 * m * (17 * t + 16 * m ^ 2 + 68 * m) =
      34 * (m * t) + 32 * (m * m * m) + 136 * (m * m) := by ring
    have mt : t ≤ m * t := Nat.le_mul_of_pos_left _ (k0.trans_le km)
    by_contra h
  · have h1 := (H ⊓ K).card_mul_index
    have h2 : (H ⊓ K).index ≤ H.index * K.index := AddSubgroup.index_inf_le
    have h3 := Nat.mul_le_mul (not_lt.1 h) h2
    rw [h1] at h3
    have e1 : (4 * p + 4 * r + 16 * (H.index + K.index)) * (H.index * K.index) =
      4 * (K.index * (p * H.index)) + 4 * (H.index * (r * K.index)) +
        16 * (H.index * K.index * K.index) + 16 * (H.index * K.index * H.index) := by ring
    have i1 := Nat.mul_le_mul km pt
    have i2 := Nat.mul_le_mul hm rt
    have i3 := Nat.mul_le_mul (Nat.mul_le_mul hm km) km
    have i4 := Nat.mul_le_mul (Nat.mul_le_mul hm km) hm
    omega
  · have h1 := H.card_mul_index
    have h3 := Nat.mul_le_mul_right H.index (not_lt.1 h)
    rw [h1] at h3
    have e1 : (16 * p + 18 * r * K.index + 68 * (H.index + K.index)) * H.index =
      16 * (p * H.index) + 18 * (H.index * (r * K.index)) + 68 * (H.index * H.index) +
        68 * (H.index * K.index) := by ring
    have i1 := Nat.mul_le_mul hm rt
    have i2 := Nat.mul_le_mul hm km
    have i3 := Nat.mul_le_mul hm hm
    omega
  · have h1 := K.card_mul_index
    have h3 := Nat.mul_le_mul_right K.index (not_lt.1 h)
    rw [h1] at h3
    have e1 : (18 * p * H.index + 16 * r + 68 * (H.index + K.index)) * K.index =
      18 * (K.index * (p * H.index)) + 16 * (r * K.index) + 68 * (H.index * K.index) +
        68 * (K.index * K.index) := by ring
    have i1 := Nat.mul_le_mul km pt
    have i2 := Nat.mul_le_mul hm km
    have i3 := Nat.mul_le_mul km km
    omega

/-- Eight steps, none its own opposite, are four steps and their opposites. -/
theorem exists_four_of_eight {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S)
    (own : ∀ x ∈ S, x + x ≠ 0) : ∃ v : Fin 4 → A, (∀ i, v i ∈ S) ∧
      ∀ i j, i ≠ j → Steps (v i) (v j) := by
  classical
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hs' : -s ∈ S.erase s := Finset.mem_erase.2
    ⟨fun h => own s hs (by nth_rw 1 [← h]; exact neg_add_cancel s), neg s hs⟩
  let L := (S.erase s).erase (-s)
  have mL : ∀ x, x ∈ L ↔ x ≠ -s ∧ x ≠ s ∧ x ∈ S := fun x => by
    simp only [L, Finset.mem_erase]
  have six : L.card = 6 := by
    rw [Finset.card_erase_of_mem hs', Finset.card_erase_of_mem hs, eight]
  obtain ⟨a, ha, b, hb, c, hc, ba, ca, cb, -⟩ :=
      FourWalks.Sheet.exists_three_of_six six (fun x hx => by
    rw [mL] at hx ⊢
    exact ⟨fun h => hx.2.1 (neg_injective h), fun h => hx.1 (by rw [← h, neg_neg]),
      neg x hx.2.2⟩) fun x hx => own x ((mL x).1 hx).2.2
  rw [mL] at ha hb hc
  have st : ∀ {x y : A}, x ∈ S → y ∈ S → y ≠ x ∧ y ≠ -x → Steps x y := fun hx hy h =>
    ⟨own _ hx, own _ hy, h.1.symm, fun h' => h.2 (eq_neg_of_add_eq_zero_right h')⟩
  have sa := st hs ha.2.2 ⟨ha.2.1, ha.1⟩
  have sb := st hs hb.2.2 ⟨hb.2.1, hb.1⟩
  have sc := st hs hc.2.2 ⟨hc.2.1, hc.1⟩
  have ab := st ha.2.2 hb.2.2 ba
  have ac := st ha.2.2 hc.2.2 ca
  have bc := st hb.2.2 hc.2.2 cb
  refine ⟨![s, a, b, c], fun i => ?_, fun i j h => ?_⟩
  · fin_cases i
    exacts [hs, ha.2.2, hb.2.2, hc.2.2]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | exact sa | exact sa.symm | exact sb | exact sb.symm | exact sc | exact sc.symm | exact ab
      | exact ab.symm | exact ac | exact ac.symm | exact bc | exact bc.symm

/-- In a finite cyclic group, the number of classes of the sum of two subgroups. -/
theorem index_sup_eq_gcd [IsAddCyclic A] (H K : AddSubgroup A) :
    (H ⊔ K).index = H.index.gcd K.index := by
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.1 ‹IsAddCyclic A›
  obtain ⟨i, rfl⟩ := H.exists_zmultiples_eq_of_zmultiples_eq_top hg
  obtain ⟨j, rfl⟩ := K.exists_zmultiples_eq_of_zmultiples_eq_top hg
  rw [AddSubgroup.zmultiples_zsmul_sup, AddSubgroup.index_zmultiples_zsmul hg,
    AddSubgroup.index_zmultiples_zsmul hg, AddSubgroup.index_zmultiples_zsmul hg]
  simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_right _ _))) (Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_)
  exacts [(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
    (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _),
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)]

/-- **Eight neighbours in a cyclic group, by the numbers of tours and of classes.** Each step makes
at most `t` tours, and any two of them, neither equal nor opposite, reach at least one element
in `m`. -/
theorem isHamiltonDecomposableInto_of_cyclic [Finite A] [IsAddCyclic A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (own : ∀ x ∈ S, x + x ≠ 0) {t m : ℕ} (tours : ∀ u ∈ S, (AddSubgroup.zmultiples u).index ≤ t)
    (classes : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u + v ≠ 0 → (AddSubgroup.closure {u, v}).index ≤ m)
    (large : 2 * m * (6 * m * t + 17 * t + 16 * m ^ 2 + 68 * m) < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  obtain ⟨v, vS, st⟩ := exists_four_of_eight eight neg own
  have few : ∀ i j, i ≠ j → (AddSubgroup.closure {v i, v j}).index ≤ m := fun i j h =>
    classes _ (vS i) _ (vS j) (st i j h).ne (st i j h).ne_neg
  have e : 2 * m * (6 * m * t + 17 * t + 16 * m ^ 2 + 68 * m) =
    12 * (m * m * t) + 34 * (m * t) + 32 * (m * m * m) + 136 * (m * m) := by ring
  have pair : ∀ a b : A, AddSubgroup.closure {a, b} =
      AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b := fun a b => by
    rw [← Set.singleton_union, AddSubgroup.closure_union, AddSubgroup.zmultiples_eq_closure,
      AddSubgroup.zmultiples_eq_closure]
  let f : Fin 4 → ℕ := fun i => (AddSubgroup.zmultiples (v i)).index
  have ix : ∀ i j, (AddSubgroup.closure {v i, v j}).index = (f i).gcd (f j) := fun i j => by
    rw [pair, index_sup_eq_gcd]
  have memb : ∀ i j k, v k ∈ AddSubgroup.closure {v i, v j} ↔ (f i).gcd (f j) ∣ f k :=
    fun i j k => by
      rw [← AddSubgroup.zmultiples_le, IsAddCyclic.addSubgroup_le_iff_index_dvd, ix]
  have small : ∀ i j k l, ∀ u ∈ ({v i, v j, v k, v l} : Finset A),
      (AddSubgroup.zmultiples u).index ≤ t := by
    intro i j k l u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact tours _ (vS _)
  by_cases two : ∀ i j, i ≠ j → (f i).gcd (f j) ≠ 1
  · obtain ⟨σ, inj, h⟩ := exists_shape f (fun p hp => by
      have top := sup_eq_top eight neg gen (vS 0) (vS 1) (vS 2) (vS 3) (st 0 1 (by decide))
        (st 2 3 (by decide)) (st 0 2 (by decide)) (st 0 3 (by decide)) (st 1 2 (by decide))
        (st 1 3 (by decide))
      have h := congrArg AddSubgroup.index top
      rw [index_sup_eq_gcd, ix, ix, AddSubgroup.index_top] at h
      exact Nat.dvd_one.1 (h ▸ Nat.dvd_gcd (Nat.dvd_gcd (hp 0) (hp 1))
        (Nat.dvd_gcd (hp 2) (hp 3)))) two
    have st' : ∀ i j, i ≠ j → Steps (v (σ i)) (v (σ j)) := fun i j h => st _ _ (inj.ne h)
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine isHamiltonDecomposableInto_of_crossed_large eight neg gen (vS (σ 0)) (vS (σ 1))
        (vS (σ 2)) (vS (σ 3)) (st' 0 1 (by decide)) (st' 2 3 (by decide)) (st' 0 2 (by decide))
        (st' 0 3 (by decide)) (st' 1 2 (by decide)) (st' 1 3 (by decide)) (by rwa [memb])
        (by rwa [memb]) (by rwa [memb]) (by rwa [memb]) (small _ _ _ _)
        (few _ _ (inj.ne (by decide))) (few _ _ (inj.ne (by decide))) (lt_of_le_of_lt ?_ large)
      have e1 : 4 * m * (3 * m * t + 4 * t + 6 * m ^ 2 + 8 * m) =
        12 * (m * m * t) + 16 * (m * t) + 24 * (m * m * m) + 32 * (m * m) := by ring
      rw [e, e1]
      omega
    · refine isHamiltonDecomposableInto_of_odd_large eight neg (vS (σ 0)) (vS (σ 1))
        (vS (σ 2)) (vS (σ 3)) (st' 0 1 (by decide)) (st' 2 3 (by decide)) (st' 0 2 (by decide))
        (st' 0 3 (by decide)) (st' 1 2 (by decide)) (st' 1 3 (by decide)) (by rwa [memb])
        (by rwa [memb]) ?_ (by rwa [ix]) (small _ _ _ _)
        (few _ _ (inj.ne (by decide))) (few _ _ (inj.ne (by decide)))
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) large)
      rw [← AddSubgroup.index_eq_one, index_sup_eq_gcd, ix]
      exact h4
  · push Not at two
    obtain ⟨i, j, hij, one⟩ := two
    obtain ⟨k, l, h⟩ : ∃ k l : Fin 4, [i, j, k, l].Nodup := by
      clear one; revert hij; revert i j; decide
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at h
    refine isHamiltonDecomposableInto_of_size eight neg (vS i) (vS j) (vS k) (vS l) (st _ _ hij)
      (st _ _ h.2.2) (st _ _ h.1.2.1) (st _ _ h.1.2.2) (st _ _ h.2.1.1) (st _ _ h.2.1.2) ?_
      (small _ _ _ _) ?_
    · rw [← AddSubgroup.index_eq_one, ix, one]
    · by_contra hs
      have h1 := (AddSubgroup.closure {v k, v l}).card_mul_index
      have h2 := Nat.mul_le_mul (not_lt.1 hs) (few k l h.2.2)
      rw [h1] at h2
      have m0 : 0 < m := (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite).trans_le
        (few k l h.2.2)
      have m1 : m ≤ m * m := Nat.le_mul_of_pos_left _ m0
      have e1 : (12 * t + 52) * m = 12 * (m * t) + 52 * m := by ring
      omega

/-- **Eight neighbours in a cyclic group that is large for the numbers of tours.** -/
theorem isHamiltonDecomposableInto_of_large_cyclic [Finite A] [IsAddCyclic A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    {t : ℕ} (tours : ∀ u ∈ S, (AddSubgroup.zmultiples u).index ≤ t)
    (large : 54 * t ^ 2 * (t + 3) < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have t0 : 1 ≤ t := by
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    exact (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite).trans_le (tours s hs)
  refine isHamiltonDecomposableInto_of_cyclic eight neg gen (fun x hx h => ?_) tours (m := t)
    (fun u hu v _ _ _ => ?_) (lt_of_le_of_lt ?_ large)
  · have h1 := (AddSubgroup.zmultiples x).card_mul_index
    have h2 : addOrderOf x ≤ 2 := addOrderOf_le_of_nsmul_eq_zero (by omega) (by rwa [two_nsmul])
    rw [Nat.card_zmultiples] at h1
    have h3 := Nat.mul_le_mul h2 (tours x hx)
    rw [h1] at h3
    nlinarith
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
      (AddSubgroup.index_dvd_of_le (AddSubgroup.zmultiples_le.2
        (AddSubgroup.subset_closure (by simp))))).trans (tours u hu)
  · nlinarith [Nat.mul_le_mul_left (t ^ 2) t0]

/-- **Eight neighbours in a cyclic group, by the lengths of the steps.** Any two of the steps,
neither equal nor opposite, reach at least one element in `m`, and each step comes back after at
least `92 m²` times. The steps may make as many tours as they like. -/
theorem isHamiltonDecomposableInto_of_orders [Finite A] [IsAddCyclic A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    {m : ℕ} (orders : ∀ u ∈ S, 92 * m ^ 2 ≤ addOrderOf u)
    (classes : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u + v ≠ 0 → (AddSubgroup.closure {u, v}).index ≤ m)
    (large : 336 * m ^ 3 < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · -- there are two different steps, so this does not happen
    classical
    obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv, h⟩ : ∃ v ∈ S, v ∉ ({u, -u} : Finset A) := by
      by_contra h
      push Not at h
      have := (Finset.card_le_card fun x hx => h x hx).trans
        (Finset.card_le_two (a := u) (b := -u))
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact absurd (classes u hu v hv (Ne.symm h.1) fun e => h.2 (neg_eq_of_add_eq_zero_right e).symm)
      (not_le.2 (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite))
  have sq : m ≤ m ^ 2 := by nlinarith
  refine isHamiltonDecomposableInto_of_cyclic eight neg gen (fun x hx h => ?_)
    (t := Nat.card A / (92 * m ^ 2)) (fun u hu => ?_) classes ?_
  · have := orders x hx
    have : addOrderOf x ≤ 2 := addOrderOf_le_of_nsmul_eq_zero (by omega) (by rwa [two_nsmul])
    omega
  · rw [Nat.le_div_iff_mul_le (by positivity), ← (AddSubgroup.zmultiples u).index_mul_card,
      Nat.card_zmultiples]
    exact Nat.mul_le_mul_left _ (orders u hu)
  · have h := Nat.div_mul_le_self (Nat.card A) (92 * m ^ 2)
    generalize Nat.card A / (92 * m ^ 2) = t at h ⊢
    have h1 := Nat.mul_le_mul_right t sq
    have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right m0 (by omega)
    have e : 2 * m * (6 * m * t + 17 * t + 16 * m ^ 2 + 68 * m) =
      12 * (m ^ 2 * t) + 34 * (m * t) + 32 * m ^ 3 + 136 * m ^ 2 := by ring
    have e' : t * (92 * m ^ 2) = 92 * (m ^ 2 * t) := by ring
    omega

/-- **Eight neighbours on a large note clock.** -/
theorem isHamiltonDecomposableInto_of_large_note_clock {n : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set (ZMod n)) = ⊤) {t : ℕ}
    (tours : ∀ u ∈ S, (AddSubgroup.zmultiples u).index ≤ t) (large : 54 * t ^ 2 * (t + 3) < n) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4 :=
  isHamiltonDecomposableInto_of_large_cyclic eight neg gen tours (by rwa [Nat.card_zmod])

end EightSteps
