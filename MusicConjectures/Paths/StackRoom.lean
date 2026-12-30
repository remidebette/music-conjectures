module

public import MusicConjectures.Paths.FewTours
public import MusicConjectures.Paths.StackSquares

/-!
# Room for stacks and for a tree

* `Placed.exists_insert_label`: one more square of a bundle, at a tour chosen first. Then only the
  places of this tour count, and few of them are taken by a stack.
* **`exists_tree_of_counts`**: squares along a tree on the classes, `n r` of the bundle `r`, and one
  more if the number of classes is odd.
* `exists_spots`: the places that a stack takes from one tour in one class.
* `exists_shift`: a stack can be moved up so that it does not meet another one, if the step has a
  large order.

This is our own.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {g : Fin 3 → ℕ}

section tree

variable [DecidableEq A] {ν : Fin 3 → Equiv.Perm A}
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} [∀ r, NeZero (g r)]
  {L : ∀ r, A → ZMod (g r)} {U : ∀ r, Finset (ZMod (g r))} {D : Finset A} {C : Fin 3 → Finset A}

/-- **One more square, at a tour chosen first.** -/
theorem Placed.exists_insert_label (P : Placed s ν L U D C)
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (r : Fin 3) (q : A ⧸ AddSubgroup.zmultiples s)
    (h1 : ∀ x ∈ C r, cls s x ≠ q)
    (h2 : ∀ r', ∀ b ∈ C r', ¬ (cls s b = q ∧ cls s (ν r' b) = μ r q) ∧
      ¬ (cls s b = μ r q ∧ cls s (ν r' b) = q))
    {w : ℕ} (spot : ∀ t, ∃ W : Finset A, W.card ≤ w ∧
      ∀ x, cls s x = q → L r x = t → x ∈ D ∨ ν r x ∈ D → x ∈ W)
    (fit : (C r).card + (U r).card < g r)
    (room : w + ∑ r' ∈ Finset.univ.erase r, (C r').card < addOrderOf s / g r) :
    ∃ x, cls s x = q ∧ x ∉ C r ∧ Placed s ν L U D (add C r x) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, t ∉ (C r).image (L r) ∪ U r := by
    by_contra h
    push Not at h
    have h3 := Finset.card_union_le ((C r).image (L r)) (U r)
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ, ZMod.card] at h3
    have := Finset.card_image_le (s := C r) (f := L r)
    omega
  simp only [Finset.mem_union, not_or] at ht
  -- all other tours are closed
  let U' : ∀ r, Finset (ZMod (g r)) := Function.update U r (insert t ((C r).image (L r)))ᶜ
  have e' : U' r = (insert t ((C r).image (L r)))ᶜ := by simp [U']
  have sub : ∀ r', U r' ⊆ U' r' := fun r' u hu => by
    by_cases e : r' = r
    · subst e
      rw [e', Finset.mem_compl, Finset.mem_insert, not_or]
      refine ⟨fun h => ht.2 (h ▸ hu), fun h => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact P.lab _ x hx hu
    · simpa [U', e] using hu
  have P' : Placed s ν L U' D C := { P with
    lab := fun r' x hx => by
      by_cases e : r' = r
      · subst e
        rw [e', Finset.mem_compl, not_not]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
      · simpa [U', e] using P.lab r' x hx }
  have c1 : (U' r).card = g r - ((C r).card + 1) := by
    rw [e', Finset.card_compl, ZMod.card, Finset.card_insert_of_notMem ht.1,
      Finset.card_image_of_injOn (P.inj r)]
  obtain ⟨W, hW, near⟩ := spot t
  obtain ⟨x, hx, hxC, Q⟩ := P'.exists_insert H hμ nofix r q h1 h2 hW (fun x hx hC hl h => by
    by_cases e : L r x = t
    · exact near x hx e h
    · rw [e', Finset.mem_compl, not_not, Finset.mem_insert] at hl
      obtain ⟨y, hy, e2⟩ := Finset.mem_image.1 (hl.resolve_left e)
      exact (hC y hy e2).elim) (by
    rwa [c1, show g r - ((C r).card + (g r - ((C r).card + 1))) = 1 by omega, mul_one])
  exact ⟨x, hx, hxC, { Q with lab := fun r' y hy h => Q.lab r' y hy (sub r' h) }⟩

/-- **Squares along a tree**, `n r` of the bundle `r` at the end. In each class a stack takes at
most `w r` places from a tour of the bundle `r`. -/
theorem Grown.exists_all_label [Fintype (A ⧸ AddSubgroup.zmultiples s)] [Finite A]
    {X₀ : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (round : ∀ r, Round (μ r)) {n w : Fin 3 → ℕ}
    (spot : ∀ r q t, ∃ W : Finset A, W.card ≤ w r ∧
      ∀ x, cls s x = q → L r x = t → x ∈ D ∨ ν r x ∈ D → x ∈ W)
    (fit : ∀ r, n r + (U r).card < g r)
    (room : ∀ r, 0 < n r → w r + ∑ r' ∈ Finset.univ.erase r, n r' < addOrderOf s / g r)
    (l : List (Fin 3)) :
    ∀ {C : Fin 3 → Finset A} {X : Finset (A ⧸ AddSubgroup.zmultiples s)},
      Grown s ν L U D X₀ C X → l.length + X.card = Fintype.card (A ⧸ AddSubgroup.zmultiples s) →
      (∀ r, (C r).card + l.count r ≤ n r) →
      ∃ C', Grown s ν L U D X₀ C' Finset.univ ∧ ∀ r, (C' r).card = (C r).card + l.count r := by
  induction l with
  | nil =>
    intro C X G card _
    obtain rfl := (Finset.card_eq_iff_eq_univ X).1 (by simpa using card)
    exact ⟨C, G, by simp⟩
  | cons r l ih =>
    intro C X G card le
    rw [List.length_cons] at card
    have hX : ∃ q, q ∉ X := by
      by_contra h
      push Not at h
      rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at card
      omega
    obtain ⟨q, hq, hq'⟩ := G.exists_out round hX r
    have lr := le r
    rw [List.count_cons_self] at lr
    have := fit r
    obtain ⟨x, hx, hxC, P⟩ := G.toPlaced.exists_insert_label H hμ nofix r q
      (fun y hy e => hq' (by rw [← e, ← hμ]; exact (G.ends r y hy).2))
      (fun r' b hb => ⟨fun h => hq' (h.2 ▸ (G.ends r' b hb).2),
        fun h => hq' (h.1 ▸ (G.ends r' b hb).1)⟩) (spot r q) (by omega)
      ((Nat.add_le_add_left (Finset.sum_le_sum fun r' _ => by have := le r'; omega) _).trans_lt
        (room r (by omega)))
    subst hx
    obtain ⟨C', G', h2⟩ := ih (G.attach hμ hq hq' P)
      (by rw [Finset.card_insert_of_notMem hq']; omega) (fun r' => by
        have := le r'
        rw [List.count_cons] at this
        rw [congrFun (card_add hxC) r']
        by_cases e : r' = r
        · subst e; simp at this ⊢; omega
        · simp [e]; omega)
    refine ⟨C', G', fun r' => ?_⟩
    rw [h2, congrFun (card_add hxC) r', List.count_cons]
    by_cases e : r' = r
    · subst e; simp; omega
    · simp [e, Ne.symm e]

/-- **Squares along a tree, with given numbers** in the three bundles; one more if the number of
classes is odd. -/
theorem exists_tree_of_counts [Fintype (A ⧸ AddSubgroup.zmultiples s)] [Finite A]
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (round : ∀ r, Round (μ r)) {n w : Fin 3 → ℕ}
    (spot : ∀ r q t, ∃ W : Finset A, W.card ≤ w r ∧
      ∀ x, cls s x = q → L r x = t → x ∈ D ∨ ν r x ∈ D → x ∈ W)
    (fit : ∀ r, n r + (U r).card < g r)
    (room : ∀ r, 0 < n r → w r + ∑ r' ∈ Finset.univ.erase r, n r' < addOrderOf s / g r)
    (sum : ∑ r, n r + 1 = Fintype.card (A ⧸ AddSubgroup.zmultiples s) ∨
      Odd (Fintype.card (A ⧸ AddSubgroup.zmultiples s)) ∧
        ∑ r, n r = Fintype.card (A ⧸ AddSubgroup.zmultiples s)) :
    ∃ C, Placed s ν L U D C ∧ StepOne s ν C ∧ ∀ r, (C r).card = n r := by
  have start := grown_empty (ν := ν) (L := L) (U := U) (D := D) (cls s 0)
  rcases sum with h | ⟨odd, h⟩
  · obtain ⟨l, h1, h2⟩ := exists_list n
    obtain ⟨C, G, h3⟩ := start.exists_all_label H hμ nofix round spot fit room l
      (by rw [h1, Finset.card_singleton, h]) (fun r => by simp [h2])
    exact ⟨C, G.toPlaced, OneOn.stepOne (by simpa using G.one), fun r => by rw [h3, h2]; simp⟩
  · obtain ⟨r, hr⟩ : ∃ r, 0 < n r := by
      by_contra no
      push Not at no
      rw [Finset.sum_eq_zero fun r _ => Nat.le_zero.1 (no r)] at h
      exact odd.pos.ne h
    obtain ⟨l, h1, h2⟩ := exists_list (Function.update n r (n r - 1))
    have h4 : l.length + 1 = ∑ r, n r := by
      rw [h1, Finset.sum_update_of_mem (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase,
        ← Finset.add_sum_erase _ n (Finset.mem_univ r)]
      omega
    have h5 : ∀ r', l.count r' ≤ n r' := fun r' => by
      rw [h2]
      by_cases e : r' = r
      · subst e; simp
      · simp [e]
    obtain ⟨C, G, h3⟩ := start.exists_all_label H hμ nofix round spot fit room l
      (by rw [Finset.card_singleton, h4, h]) (fun r => by simp [h5])
    simp only [Finset.card_empty, zero_add] at h3
    -- one more square between two classes of the same colour
    obtain ⟨κ, two⟩ := G.two
    obtain ⟨q, hq⟩ := exists_same (round r) odd κ
    have cr : (C r).card + 1 = n r := by rw [h3, h2, Function.update_self]; omega
    have := fit r
    obtain ⟨x, hx, hxC, P⟩ := G.toPlaced.exists_insert_label H hμ nofix r q
      (fun y hy e => two r y hy (by rw [hμ, e, hq]))
      (fun r' b hb => ⟨fun h => two r' b hb (by rw [h.1, h.2, hq]),
        fun h => two r' b hb (by rw [h.1, h.2, hq])⟩) (spot r q) (by omega)
      ((Nat.add_le_add_left (Finset.sum_le_sum fun r' _ => by rw [h3]; exact h5 r') _).trans_lt
        (room r hr))
    refine ⟨add C r x, P, StepOne.insert (r₀ := r) (a₀ := x) (κ := κ)
      (fun r' y hy => mem_add.2 (Or.inl hy)) (fun r' y hy => mem_add.1 hy)
      (mem_add.2 (Or.inr ⟨rfl, rfl⟩)) hxC two (by rw [hμ, hx, hq]) P.ns
      (OneOn.stepOne (by simpa using G.one)), fun r' => ?_⟩
    rw [congrFun (card_add hxC) r']
    by_cases e : r' = r
    · subst e; rw [Function.update_self, cr]
    · rw [Function.update_of_ne e, h3, h2, Function.update_of_ne e]

end tree

section places

variable [DecidableEq A]

/-- **The places of a stack on one tour**, in one class: one in `g`. -/
theorem exists_spots {ν : Equiv.Perm A} {g : ℕ} [NeZero g] {L : A → ZMod g} (H : Bundle s ν g L)
    {y : Fin 3 → A} (inj : ∀ j j', cls s (y j) = cls s (y j') → j = j') (k : ℕ)
    (q : A ⧸ AddSubgroup.zmultiples s) (t : ZMod g) :
    ∃ W : Finset A, W.card ≤ (k + g - 1) / g ∧
      ∀ x, cls s x = q → L x = t → (∃ j, ∃ i < k, x = y j + i • s) → x ∈ W := by
  classical
  have pos := Nat.pos_of_neZero g
  by_cases h : ∃ j, cls s (y j) = q
  · obtain ⟨j, rfl⟩ := h
    refine ⟨((Finset.range k).filter fun i => L (y j + i • s) = t).image fun i => y j + i • s,
      Finset.card_image_le.trans ?_, ?_⟩
    · rw [← Finset.card_range ((k + g - 1) / g)]
      refine Finset.card_le_card_of_injOn (fun i => i / g) (fun i hi => ?_) fun i hi i' hi' e => ?_
      · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]
        refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le pos).2 ?_)
        have := Nat.div_mul_le_self i g
        rw [Nat.succ_mul]; omega
      · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, H.add_nsmul] at hi hi'
        have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel (hi.2.trans hi'.2.symm))
        have h2 := Nat.div_add_mod i g
        have h3 := Nat.div_add_mod i' g
        simp only at e
        rw [e, h1] at h2
        exact h2.symm.trans h3
    · rintro x hx ht ⟨j', i, hi, rfl⟩
      obtain rfl := inj j' j (by simpa using hx)
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ht⟩, rfl⟩
  · refine ⟨∅, by simp, ?_⟩
    rintro x hx - ⟨j, i, -, rfl⟩
    exact (h ⟨j, by simpa using hx⟩).elim

/-- The number of shifts that two stacks of `k` and `k'` squares forbid. -/
def cross (k k' : ℕ) : ℕ := if k = 0 ∨ k' = 0 then 0 else 3 * (k + k')

/-- The shifts of a stack that meet another one. -/
theorem exists_bad {y : Fin 3 → A} (inj : ∀ j j', cls s (y j) = cls s (y j') → j = j')
    (e : Fin 3 → A) (k k' : ℕ) : ∃ Z : Finset A, Z.card ≤ cross k k' ∧
      ∀ z, cls s z = 0 → (∃ j j', ∃ i < k, ∃ i' < k', y j + z + i • s = e j' + i' • s) →
        z ∈ Z := by
  classical
  unfold cross
  split_ifs with h
  · refine ⟨∅, by simp, ?_⟩
    rintro z - ⟨j, j', i, hi, i', hi', -⟩
    omega
  · choose f hf using fun j' : Fin 3 => show ∃ j, ∀ j₁, cls s (y j₁) = cls s (e j') → j₁ = j by
      by_cases h : ∃ j, cls s (y j) = cls s (e j')
      · obtain ⟨j, hj⟩ := h
        exact ⟨j, fun j₁ h₁ => inj _ _ (h₁.trans hj.symm)⟩
      · exact ⟨0, fun j₁ h₁ => (h ⟨j₁, h₁⟩).elim⟩
    refine ⟨(Finset.univ ×ˢ Finset.range (k + k')).image fun u : Fin 3 × ℕ =>
      e u.1 - y (f u.1) - k • s + u.2 • s, Finset.card_image_le.trans (by simp), ?_⟩
    rintro z hz ⟨j, j', i, hi, i', hi', eq⟩
    obtain rfl := hf j' j (by
      have := congrArg (cls s) eq
      simp only [cls_height] at this
      rw [← this]
      have h0 : cls s (y j + z) = cls s (y j) + cls s z := QuotientAddGroup.mk_add _ _ _
      rw [h0, hz, add_zero])
    refine Finset.mem_image.2 ⟨(j', i' + (k - i)), by simp; omega, ?_⟩
    have h1 : k • s = (k - i) • s + i • s := by rw [← add_nsmul, Nat.sub_add_cancel hi.le]
    have h2 : z = e j' + i' • s - i • s - y (f j') := by rw [← eq]; abel
    simp only [h1, h2, add_nsmul]
    abel

/-- **A stack can be moved** so that it does not meet two others. -/
theorem exists_shift {y : Fin 3 → A} (inj : ∀ j j', cls s (y j) = cls s (y j') → j = j')
    (e₁ e₂ : Fin 3 → A) {k k₁ k₂ : ℕ} (room : cross k k₁ + cross k k₂ < addOrderOf s) :
    ∃ n : ℕ, ∀ j j', ∀ i < k, (∀ i' < k₁, y j + n • s + i • s ≠ e₁ j' + i' • s) ∧
      ∀ i' < k₂, y j + n • s + i • s ≠ e₂ j' + i' • s := by
  classical
  obtain ⟨Z₁, c1, h1⟩ := exists_bad inj e₁ k k₁
  obtain ⟨Z₂, c2, h2⟩ := exists_bad inj e₂ k k₂
  have c0 : ((Finset.range (addOrderOf s)).image fun i => i • s).card = addOrderOf s := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj) h
  obtain ⟨z, hz, hZ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Z₁ ∪ Z₂).card < ((Finset.range (addOrderOf s)).image fun i => i • s).card by
      rw [c0]; exact ((Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)).trans_lt room)
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.mem_union, not_or] at hZ
  have z0 : cls s (n • s) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.nsmul_mem_zmultiples _ _)
  exact ⟨n, fun j j' i hi => ⟨fun i' hi' h => hZ.1 (h1 _ z0 ⟨j, j', i, hi, i', hi', h⟩),
    fun i' hi' h => hZ.2 (h2 _ z0 ⟨j, j', i, hi, i', hi', h⟩)⟩⟩

end places

end LiftedTours
