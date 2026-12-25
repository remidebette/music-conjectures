module

public import MusicConjectures.Paths.LiftedEvenIndex

/-!
# Two steps in the same class modulo the third

Three steps `s`, `r`, `t`, with `s` of even index `d ≥ 6`, and `t` equal to `r` or `-r` modulo `s`.
Then each of `r` and `t` meets every class by itself: the two tours are `0, r, 2 r, …` and
`0, t, 2 t, …`, through the classes in the same order. Three places in a row of the second are in
the columns 2, 3 and 4 of the first, the gap after the column 4 is left unused, and no height has to
avoid another.

* **`LiftedTours.isHamiltonDecomposableInto_of_same_class`** (group).
* **`LayerStages.isHamiltonDecomposableInto_of_same_class_clock`** (note clock).
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d k j : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- The gaps `5` to `d - 1`, the lone exchange last. -/
theorem fits_next (hd : d % 2 = 0) (h6 : 6 ≤ d) (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : (2 * k + 1) ∣ m)
    (hk' : 2 * k < m) (hj : 2 * j < m) (hg : Int.gcd c m = 2 * k + 1) (a b : ℤ) :
    Fits s m d k j c 3 4 a b := by
  have hc : ((2 * k + 1 : ℕ) : ℤ) ∣ c := by rw [← hg]; exact Int.gcd_dvd_left _ _
  have same : ∀ r : ℕ → ℤ, chosen m d k 4 4 5 r = chosen m d k 3 (4 - 1) (4 + 1) r := by
    intro r; funext g y
    have : Used d 4 4 5 g ↔ Used d 3 (4 - 1) (4 + 1) g := by unfold Used; omega
    simp only [chosen, this]
  have P : Layout m d k c (b - a) (b - a) 3 4 4 4 5 (rL 0 k 0 1 4 (d - 1)) := {
    lo3 := by omega
    loY := le_rfl
    Yhi := le_rfl
    hiu := by omega
    ud := by omega
    hid := by omega
    x3 := le_rfl
    xd := by omega
    xY := by omega
    cover := fun g hg => by omega
    free := by unfold Used; omega
    side := fun g h1 h2 h' => by
      unfold Used at h1 h2
      have h3 := cnt_succ (x := 4) le_rfl (show 3 ≤ g by omega)
      rw [ite_eq_right (by omega)] at h3
      unfold rL at h'
      rw [ite_eq_right (show g ≠ d - 1 by omega), h3] at h'
      have := small h' (by split_ifs <;> omega) (by split_ifs <;> omega)
      split_ifs at this <;> omega
    wrap := fun hU i hi h' => by
      have h1 : ((2 * k + 1 : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hkm
      have h2 := Int.dvd_sub (h1.trans h') hc
      rw [rL, ite_eq_left rfl] at h2
      have := small h2 (by omega) (by omega)
      omega
    below := fun h => by omega
    above := fun h => by omega }
  refine ⟨-a, _, _, _, _, _, _, P, fun p T => ?_, Or.inl ⟨fun y => ?_, fun y => ?_⟩⟩
  · rw [same]
    refine connectedL T hd le_rfl (by omega) h6 hm hk hg (by omega) (Or.inl rfl) (by simp)
      (by rw [ite_eq_right (by omega)]) ?_
    rw [← same]; exact P.heights hk' hm
  · rintro ⟨i', hi', h1⟩ ⟨i, hi, h2⟩
    have := small (Int.dvd_sub h2 h1) (by omega) (by omega)
    omega
  · rintro ⟨i, hi, h1⟩
    refine and_self_iff.2 fun h2 => ?_
    have := small (Int.dvd_sub h2 h1) (by omega) (by omega)
    omega

/-- **Two tours through the classes in the same order.** -/
theorem isHamiltonDecomposableInto_of_same_order [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (h6 : 6 ≤ d) (hm : 3 ≤ m)
    (o₁ : Int.gcd c m % 2 = 1) (o₂ : Int.gcd c' m % 2 = 1)
    (D : Disjoint (graph s p) (graph s q)) {η : ℤ → ℤ} (hη : ∀ i, q i = pt s p i (η i))
    {G : SimpleGraph A} (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  by_cases g₁ : Int.gcd c m = 1
  · exact of_whole T T' (by omega) hm g₁ D hG
  by_cases g₂ : Int.gcd c' m = 1
  · exact of_whole T' T (by omega) hm g₂ D.symm (by rw [sup_comm (graph s q)]; exact hG)
  have odd : ∀ {c : ℤ}, Int.gcd c m % 2 = 1 → Int.gcd c m ≠ 1 → ∃ k, 1 ≤ k ∧ 2 * k < m ∧
      Int.gcd c m = 2 * k + 1 ∧ (2 * k + 1) ∣ m := by
    intro c h4 h1
    have h2 : Int.gcd c m ∣ m := by exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
    have h3 := Nat.le_of_dvd (by omega) h2
    have h5 : 2 * (Int.gcd c m / 2) + 1 = Int.gcd c m := by omega
    exact ⟨Int.gcd c m / 2, by omega, by omega, by omega, by rwa [h5]⟩
  obtain ⟨k, k1, k2, k3, k4⟩ := odd o₁ g₁
  obtain ⟨j, j1, j2, j3, -⟩ := odd o₂ g₂
  exact of_places T T' (by omega) hm k1 j1 k2 j2 j3 D hG (τ := id) hη (i := 0) (ε := 1) (ε' := 1)
    (x := 1) (y₀ := 2) (Or.inl rfl) (Or.inl rfl) (by simp) (by simp) fun a b =>
      fits_next hd h6 hm k1 k4 k2 j2 (by rw [one_mul, k3]) a b

/-- A step that generates the classes makes a tour. -/
theorem exists_step_tour [Finite A] {u : A} (top : AddSubgroup.zmultiples (cls s u) = ⊤) :
    ∃ c, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • u) c := by
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have ord : addOrderOf (cls s u) = (AddSubgroup.zmultiples s).index := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]; rfl
  have zero : ∀ i : ℤ, i • u ∈ AddSubgroup.zmultiples s ↔
      ((AddSubgroup.zmultiples s).index : ℤ) ∣ i := by
    intro i
    rw [← ord, addOrderOf_dvd_iff_zsmul_eq_zero, ← c0]; rfl
  obtain ⟨c, hc⟩ := (zero _).2 (dvd_refl _)
  refine ⟨c, tour_step (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) hc.symm (fun x => ?_)
    fun i => (zero i).1⟩
  obtain ⟨i, hi⟩ : cls s x ∈ AddSubgroup.zmultiples (cls s u) := by rw [top]; trivial
  refine ⟨i, c0.1 ?_⟩
  change cls s x - i • cls s u = 0
  simp only at hi; rw [hi, sub_self]

/-- **Two steps in the same class.** If `s` has even order, `r` and `t` are odd multiples of an
element `e` that goes through the classes, and whose tour has an odd shift. -/
theorem isHamiltonDecomposableInto_of_same_class [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hm : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r - t ∈ AddSubgroup.zmultiples s)
    (par : addOrderOf s % 2 = 0 → ∃ (e : A) (c₀ a b : ℤ),
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • e) c₀ ∧ c₀ % 2 = 1 ∧
        r = a • e ∧ t = b • e ∧ a % 2 = 1 ∧ b % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨z, hz⟩ := same
  simp only at hz
  have ct : cls s r = cls s t := (cls_eq.2 ⟨z, by rw [hz]; abel⟩).symm
  have top : AddSubgroup.zmultiples (cls s r) = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h3
    change AddSubgroup.closure {cls s r, cls s t} = ⊤ at h3
    rwa [← ct, Set.pair_eq_singleton, ← AddSubgroup.zmultiples_eq_closure] at h3
  obtain ⟨c, T⟩ := exists_step_tour top
  obtain ⟨c', T'⟩ := exists_step_tour (ct ▸ top)
  -- the parity of the shifts
  have odd : ∀ {u : A} {c : ℤ}, (addOrderOf s % 2 = 0 → ∃ (e : A) (c₀ a : ℤ),
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • e) c₀ ∧ c₀ % 2 = 1 ∧
        u = a • e ∧ a % 2 = 1) →
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • u) c →
        Int.gcd c (addOrderOf s) % 2 = 1 := by
    intro u c h T
    rcases Nat.mod_two_eq_zero_or_one (addOrderOf s) with m2 | m2
    swap
    · exact gcd_odd (Or.inl m2)
    obtain ⟨e, c₀, a, E, hc₀, hu, ha⟩ := h m2
    refine gcd_odd (Or.inr ?_)
    have h3 := T.shift 0
    have h4 := E.shift 0
    simp only [zero_add, zero_smul] at h3 h4
    have h5 := (E.order (c - a * c₀)).1 (by
      rw [sub_smul, ← h3, mul_smul, ← h4, hu, smul_comm, sub_self])
    have h6 := (show (2 : ℤ) ∣ addOrderOf s by exact_mod_cast Nat.dvd_of_mod_eq_zero m2).trans h5
    have h7 : (a * c₀) % 2 = 1 := by rw [Int.mul_emod, ha, hc₀]; rfl
    omega
  have adj : ∀ {u : A} {c : ℤ}, u ≠ 0 →
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • u) c →
        graph s (fun i => i • u) = circulantGraph {u} := by
    intro u c hu T
    ext x x'
    rw [step_adj hu]
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [graph_adj T (by omega)]
    simp only [pt, add_smul, sub_smul, one_smul]
    rw [add_right_comm (i • u), sub_add_eq_add_sub]
  have r0 : r ≠ 0 := fun h => r2 (by rw [h, add_zero])
  have t0 : t ≠ 0 := fun h => t2 (by rw [h, add_zero])
  have G₁ := adj r0 T
  have G₂ := adj t0 T'
  refine isHamiltonDecomposableInto_of_same_order T T' hd d6 hm (odd (fun h => ?_) T)
    (odd (fun h => ?_) T') ?_ (η := fun i => i * -z) (fun i => ?_) ?_
  · obtain ⟨e, c₀, a, b, E, h0, ha, hb, oa, ob⟩ := par h
    exact ⟨e, c₀, a, E, h0, ha, oa⟩
  · obtain ⟨e, c₀, a, b, E, h0, ha, hb, oa, ob⟩ := par h
    exact ⟨e, c₀, b, E, h0, hb, ob⟩
  · rw [G₁, G₂, disjoint_left]
    intro x x' h h'
    rw [step_adj r0] at h
    rw [step_adj t0] at h'
    rcases h with rfl | rfl <;> rcases h' with h' | h'
    · exact h1 (add_left_cancel h')
    · rw [sub_eq_add_neg] at h'
      exact h2 (eq_neg_iff_add_eq_zero.1 (add_left_cancel h'))
    · rw [sub_eq_add_neg] at h'
      exact h2 (neg_eq_iff_add_eq_zero.1 (add_left_cancel h'))
    · exact h1 (sub_right_injective h')
  · simp only [pt]
    rw [mul_smul, neg_smul, hz, ← smul_add]; congr 1; abel
  · rw [G₁, G₂, circulantGraph_split]
    congr 1
    ext x y
    simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The opposite of a step makes the same edges. -/
theorem circulantGraph_neg_three {s r t : A} :
    circulantGraph {s, r, -t} = circulantGraph ({s, r, t} : Set A) := by
  rw [circulantGraph_split, circulantGraph_split, circulantGraph_neg]

/-- The same with `t` equal to `-r` modulo `s`. -/
theorem isHamiltonDecomposableInto_of_opposite_class [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hm : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r + t ∈ AddSubgroup.zmultiples s)
    (par : addOrderOf s % 2 = 0 → ∃ (e : A) (c₀ a b : ℤ),
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • e) c₀ ∧ c₀ % 2 = 1 ∧
        r = a • e ∧ t = b • e ∧ a % 2 = 1 ∧ b % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  rw [← circulantGraph_neg_three]
  refine isHamiltonDecomposableInto_of_same_class ?_ hd d6 hm r2
    (fun h => t2 (by rw [← neg_eq_zero]; simpa [neg_add] using h))
    (fun h => h2 (by rw [h, neg_add_cancel]))
    (fun h => h1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)) (by rwa [sub_neg_eq_add])
    fun h => ?_
  · refine top_unique (gen ▸ (AddSubgroup.closure_le _).2 ?_)
    rintro x (rfl | rfl | rfl)
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
    · rw [← neg_neg x]
      exact neg_mem (AddSubgroup.subset_closure (by simp))
  · obtain ⟨e, c₀, a, b, E, h0, ha, hb, oa, ob⟩ := par h
    exact ⟨e, c₀, a, -b, E, h0, ha, by rw [hb, neg_smul], oa, by omega⟩

end LiftedTours

namespace LayerStages

open SimpleGraph LiftedTours

/-- **Two steps in the same class**, on a note clock: `s` makes an even number `d ≥ 6` of tours, and
`d` divides `r - t` or `r + t`. -/
theorem isHamiltonDecomposableInto_of_same_class_clock {n s r t : ℕ} (hs : 0 < s) (hr : 0 < r)
    (ht : 0 < t) (hs' : 2 * s < n) (hr' : 2 * r < n) (ht' : 2 * t < n) (hrt : r ≠ t)
    (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1) (hd : Nat.gcd s n % 2 = 0)
    (d6 : 6 ≤ Nat.gcd s n) (same : (Nat.gcd s n : ℤ) ∣ r - t ∨ (Nat.gcd s n : ℤ) ∣ r + t) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have nz : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := fun k h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff k n).1 h)) (by omega)
  have hidx := index_zmultiples_natCast (a := s) (N := n) (by omega)
  have card : addOrderOf (s : ZMod n) * Nat.gcd s n = n := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (s : ZMod n))
    rwa [Nat.card_zmultiples, hidx, Nat.card_zmod] at this
  obtain ⟨c₀, E, hc₀⟩ := exists_unit_tour (n := n) hs (by omega)
  have hm : 3 ≤ addOrderOf (s : ZMod n) := by
    have h3 : Nat.gcd s n ≤ s := Nat.gcd_le_left _ hs
    by_contra h4
    have : addOrderOf (s : ZMod n) * Nat.gcd s n ≤ 2 * Nat.gcd s n :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have e1 : 2 ∣ Nat.gcd s n := by omega
  have e2 : (2 : ℤ) ∣ Nat.gcd s n := by exact_mod_cast e1
  have par : r % 2 = 1 ∧ t % 2 = 1 := by
    have h3 : (r + t) % 2 = 0 := by
      rcases same with h | h <;> have := e2.trans h <;> omega
    by_contra h
    have : 2 ∣ Nat.gcd (Nat.gcd s r) (Nat.gcd t n) :=
      Nat.dvd_gcd (Nat.dvd_gcd (e1.trans (Nat.gcd_dvd_left _ _)) (by omega))
        (Nat.dvd_gcd (by omega) (e1.trans (Nat.gcd_dvd_right _ _)))
    omega
  -- a number that `gcd(s, n)` divides is a multiple of `s`
  have mem : ∀ {x : ℤ}, (Nat.gcd s n : ℤ) ∣ x → (x : ZMod n) ∈ AddSubgroup.zmultiples (s : ZMod n)
      :=
      by
    rintro x ⟨w, rfl⟩
    refine ⟨Nat.gcdA s n * w, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab s n)
    push_cast at this ⊢
    simp only [ZMod.natCast_self, zero_mul, add_zero] at this
    simp only [zsmul_eq_mul]
    push_cast
    rw [this]; ring
  have r2 : (r : ZMod n) + r ≠ 0 := by rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
  have t2 : (t : ZMod n) + t ≠ 0 := by rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
  have h1 : (r : ZMod n) ≠ t := fun h => hrt (by
    have := (ZMod.natCast_eq_natCast_iff' r t n).1 h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this)
  have h2 : (r : ZMod n) + t ≠ 0 := by rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
  have gen := closure_natCast_three (n := n) hg
  have d6' : 6 ≤ (AddSubgroup.zmultiples (s : ZMod n)).index := by rwa [hidx]
  have hd' : (AddSubgroup.zmultiples (s : ZMod n)).index % 2 = 0 := by rwa [hidx]
  have E' : addOrderOf (s : ZMod n) % 2 = 0 → ∃ (e : ZMod n) (c₀ a b : ℤ),
      Tour (s : ZMod n) (addOrderOf (s : ZMod n)) (AddSubgroup.zmultiples (s : ZMod n)).index
        (fun i => i • e) c₀ ∧ c₀ % 2 = 1 ∧ (r : ZMod n) = a • e ∧ (t : ZMod n) = b • e ∧
          a % 2 = 1 ∧ b % 2 = 1 := fun h =>
    ⟨1, c₀, r, t, E, hc₀ h, by simp, by simp, by omega, by omega⟩
  rcases same with h | h
  · refine isHamiltonDecomposableInto_of_same_class gen hd' d6' hm r2 t2 h1 h2 ?_ E'
    have := mem h
    push_cast at this; exact this
  · refine isHamiltonDecomposableInto_of_opposite_class gen hd' d6' hm r2 t2 h1 h2 ?_ E'
    have := mem h
    push_cast at this; exact this

end LayerStages
