module

public import MusicConjectures.Paths.DoubledClass

/-!
# A step of order 3, and two steps in one class modulo it

* **`LiftedTours.isHamiltonDecomposableInto_of_shared_bundles`**: `s`, `a`, `b` and `c` are elements
  of a finite commutative group, `s` has order 3 or more and enough classes (`EnoughClasses`: 7 for
  the order 3), `b - c` is a multiple of `s`, and `2 a`, `2 b`, `a - b` and `a + b` are not. If the
  edges of `a`, `b` and `c` are split into three bundles, each one a Hamilton cycle on the classes,
  the graph of the four steps splits into four Hamilton cycles.

For an order of 4 or more this is in `ManyClasses.lean`. For the order 3 there may be no tour to
spare, and `OrderThreeStep.lean` needs two classes in a row on one bundle, such that the neighbours
of the first one in a second bundle are not those of the other one in the third bundle. Two steps in
one class can make them the same. But they are not along an edge of `a`, for one of the two orders
of the second and the third bundle (`exists_place_of_steps`): one of these two bundles does not
leave the class `w` by `-a`, so it goes to `w + b` and `w - b`, and these are both next to `w + a`
only if `a` is `2 b` or `-2 b` up to a multiple of `s`. In that case `b` reaches every class, which
is in `DoubledClass.lean`. On 1 593 notes, the steps 531, 59, 9 and 522 are such steps, with 531 as
`s`.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s : A} {d : ℕ}

/-- The two neighbours of a class in a bundle are different. -/
theorem Tour.exists_near {q : ℤ → A} {c : ℤ} (T : Tour s 3 d q c) (hd : 3 ≤ d)
    (w : A ⧸ AddSubgroup.zmultiples s) : ∃ x y, x ≠ y ∧ near s q w = {x, y} := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨j, -, -, hj⟩ := T.exists_cls hd v
  refine ⟨cls s (q (j + 1)), cls s (q (j - 1)), fun h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := cls_eq.1 h.symm
    have := T.pt_ne hd (j - 1) 0 y (k := 2) (by omega) (by omega) (by omega)
    rw [show j - 1 + 2 = j + 1 by ring] at this
    exact this (by simp [pt, hy])
  · rw [← T.near_eq]; exact congrArg _ hj

/-- **A place on an edge of `a`.** The classes `α` of `a` and `β` of `b` and `c` are such
that `2 α`, `2 β`, `α - 2 β` and `α + 2 β` are not 0. Three bundles go from each class by `α`, `β`
or their opposites, and an edge of `α` is in one bundle only. -/
theorem exists_place_of_steps {p : Fin 3 → ℤ → A} {k : Fin 3 → ℤ} (T : ∀ r, Tour s 3 d (p r) (k r))
    (hd : 3 ≤ d) {α β : A ⧸ AddSubgroup.zmultiples s} (a1 : α ≠ 0) (b2 : β + β ≠ 0)
    (ab : α ≠ β + β) (ab' : α ≠ -(β + β))
    (step : ∀ r w w', w' ∈ near s (p r) w →
      w' = w + α ∨ w' = w - α ∨ w' = w + β ∨ w' = w - β)
    (own : ∀ r r', r ≠ r' → ∀ w, w + α ∈ near s (p r) w → w + α ∉ near s (p r') w)
    (edge : ∃ r w, w + α ∈ near s (p r) w) :
    ∃ (i : ℤ) (σ : Equiv.Perm (Fin 3)),
      (∀ r, r ≠ σ 0 → cls s (p (σ 0) (i + 1)) ∉ near s (p r) (cls s (p (σ 0) i))) ∧
        near s (p (σ 1)) (cls s (p (σ 0) i)) ≠ near s (p (σ 2)) (cls s (p (σ 0) (i + 1))) := by
  obtain ⟨r, w, hw⟩ := edge
  -- a bundle without the edges of `α` at `w`
  have key : ∀ u v, r ≠ u → r ≠ v → w - α ∉ near s (p u) w →
      near s (p u) w ≠ near s (p v) (w + α) := by
    intro u v hu hv out e
    obtain ⟨x, y, xy, hxy⟩ := (T u).exists_near hd w
    have side : ∀ z, z ∈ near s (p u) w → z = w + β ∨ z = w - β := fun z hz => by
      rcases step u w z hz with h | h | h | h
      · exact absurd (h ▸ hz) (own r u hu w hw)
      · exact absurd (h ▸ hz) out
      · exact Or.inl h
      · exact Or.inr h
    have hx : x ∈ near s (p u) w := by rw [hxy]; exact Or.inl rfl
    have hy : y ∈ near s (p u) w := by rw [hxy]; exact Or.inr rfl
    have both : w + β ∈ near s (p u) w ∧ w - β ∈ near s (p u) w := by
      rcases side x hx with rfl | rfl <;> rcases side y hy with rfl | rfl
      · exact absurd rfl xy
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
      · exact absurd rfl xy
    rw [e] at both
    have h1 : β = α + α := by
      rcases step v _ _ both.1 with h | h | h | h
      · rw [add_assoc] at h; exact add_left_cancel h
      · refine absurd (near_symm (by rw [h, add_sub_cancel_right] at both; exact both.1))
          (own r v hv w hw)
      · exact absurd (by simpa [add_assoc] using h) a1
      · exact absurd (by rw [eq_sub_iff_add_eq, add_assoc] at h; exact (add_left_cancel h).symm) ab
    have h2 : -β = α + α := by
      rcases step v _ _ both.2 with h | h | h | h
      · rw [add_assoc, sub_eq_add_neg] at h; exact add_left_cancel h
      · refine absurd (near_symm (by rw [h, add_sub_cancel_right] at both; exact both.2))
          (own r v hv w hw)
      · refine absurd ?_ ab'
        rw [sub_eq_iff_eq_add, add_assoc, add_assoc] at h
        exact eq_neg_of_add_eq_zero_left (by simpa using h)
      · exact absurd (by simpa using h) a1
    exact b2 (by nth_rw 1 [h1]; rw [← h2, neg_add_cancel])
  -- one of the two others has none
  have one : ∀ u v, r ≠ u → r ≠ v → u ≠ v → near s (p u) w ≠ near s (p v) (w + α) ∨
      near s (p v) w ≠ near s (p u) (w + α) := by
    intro u v hu hv uv
    by_cases h : w - α ∈ near s (p u) w
    · refine Or.inr (key v u hv hu fun h' => ?_)
      have e : w - α + α = w := sub_add_cancel _ _
      exact own u v uv (w - α) (by rw [e]; exact near_symm h) (by rw [e]; exact near_symm h')
    · exact Or.inl (key u v hu hv h)
  have not : ∀ r', r' ≠ r → w ∉ near s (p r') (w + α) := fun r' h h' =>
    own r r' h.symm w hw (near_symm h')
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 r
  have σ0 : σ 0 = r := Equiv.swap_apply_left _ _
  let τ : Equiv.Perm (Fin 3) := σ * Equiv.swap 1 2
  have τ0 : τ 0 = r := by
    rw [← σ0]; exact congrArg σ (Equiv.swap_apply_of_ne_of_ne (a := 1) (b := 2) (x := 0) (by decide)
      (by decide))
  have τ1 : τ 1 = σ 2 := congrArg σ (Equiv.swap_apply_left 1 2)
  have τ2 : τ 2 = σ 1 := congrArg σ (Equiv.swap_apply_right 1 2)
  have o := one (σ 1) (σ 2) (σ0 ▸ σ.injective.ne (by decide)) (σ0 ▸ σ.injective.ne (by decide))
    (σ.injective.ne (by decide))
  obtain ⟨j, h1, h2 | h2⟩ := hw
  · rcases o with o | o
    · refine ⟨j, σ, fun r' hr => ?_, ?_⟩ <;> (try rw [σ0] at hr) <;> rw [σ0]
      · rw [h1, ← h2]; exact own r r' hr.symm w ⟨j, h1, Or.inl h2⟩
      · rw [h1, ← h2]; exact o
    · refine ⟨j, τ, fun r' hr => ?_, ?_⟩ <;> (try rw [τ0] at hr) <;> rw [τ0]
      · rw [h1, ← h2]; exact own r r' hr.symm w ⟨j, h1, Or.inl h2⟩
      · rw [h1, ← h2, τ1, τ2]; exact o
  · have h3 : cls s (p r (j - 1 + 1)) = w := by rw [sub_add_cancel]; exact h1
    rcases o with o | o
    · refine ⟨j - 1, τ, fun r' hr => ?_, ?_⟩ <;> (try rw [τ0] at hr) <;> rw [τ0]
      · rw [h3, ← h2]; exact not r' hr
      · rw [h3, ← h2, τ1, τ2]; exact o.symm
    · refine ⟨j - 1, σ, fun r' hr => ?_, ?_⟩ <;> (try rw [σ0] at hr) <;> rw [σ0]
      · rw [h3, ← h2]; exact not r' hr
      · rw [h3, ← h2]; exact o.symm

theorem cls_pt (q : ℤ → A) (i y : ℤ) : cls s (pt s q i y) = cls s (q i) :=
  (cls_eq.2 ⟨y, rfl⟩).symm

/-- An edge above two neighbours, from any element of the first class. -/
theorem Tour.exists_adj {q : ℤ → A} {c : ℤ} (T : Tour s 3 d q c) (hd : 3 ≤ d) {v : A}
    {w : A ⧸ AddSubgroup.zmultiples s} (h : w ∈ near s q (cls s v)) :
    ∃ v', cls s v' = w ∧ (graph s q).Adj v v' := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨y, rfl⟩ := cls_eq.1 h1
  rcases h2 with rfl | rfl
  · exact ⟨pt s q (j + 1) y, cls_pt q _ _, (graph_adj T hd).2 (Or.inl rfl)⟩
  · exact ⟨pt s q (j - 1) y, cls_pt q _ _, (graph_adj T hd).2 (Or.inr rfl)⟩

/-- The classes of the two ends of an edge are neighbours. -/
theorem Tour.near_of_adj {q : ℤ → A} {c : ℤ} (T : Tour s 3 d q c) (hd : 3 ≤ d) {v v' : A}
    (h : (graph s q).Adj v v') : cls s v' ∈ near s q (cls s v) := by
  obtain ⟨j, y, rfl⟩ := T.surj v
  rcases (graph_adj T hd).1 h with rfl | rfl
  · exact ⟨j, (cls_pt q _ _).symm, Or.inl (cls_pt q _ _)⟩
  · exact ⟨j, (cls_pt q _ _).symm, Or.inr (cls_pt q _ _)⟩

/-- A subgroup that has the steps of a bundle is everything. -/
theorem Tour.eq_top_of_steps {q : ℤ → A} {c : ℤ} (T : Tour s 3 d q c) (hd : 3 ≤ d)
    (H : AddSubgroup (A ⧸ AddSubgroup.zmultiples s))
    (step : ∀ w w', w' ∈ near s q w → w' - w ∈ H) : H = ⊤ := by
  have all : ∀ i : ℤ, cls s (q i) - cls s (q 0) ∈ H := fun i => by
    induction i with
    | zero => rw [sub_self]; exact zero_mem H
    | succ n ih =>
      have := add_mem (step _ _ ⟨n, rfl, Or.inl rfl⟩) ih
      rwa [sub_add_sub_cancel] at this
    | pred n ih =>
      have := add_mem (step _ _ ⟨-n, rfl, Or.inr rfl⟩) ih
      rwa [sub_add_sub_cancel] at this
  have all' : ∀ v : A, cls s v - cls s (q 0) ∈ H := fun v => by
    obtain ⟨j, -, -, hj⟩ := T.exists_cls hd v
    rw [hj]; exact all j
  rw [eq_top_iff]
  rintro x -
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  have := sub_mem (all' v) (all' 0)
  rwa [sub_sub_sub_cancel_right, show cls s (0 : A) = 0 from rfl, sub_zero] at this

/-- **Three bundles without a common edge, with two steps in one class**, for a step `s` of order 3
or more with enough classes: together with `s` they give four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_shared_bundles [Finite A] {a b c : A}
    (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) {p : Fin 3 → ℤ → A} {k : Fin 3 → ℤ}
    (T : ∀ r, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (p r) (k r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, (circulantGraph {s, a, b, c}).Adj v w ↔
      (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  rcases three.eq_or_lt with h3 | four
  swap
  · exact isHamiltonDecomposableInto_of_bundles_enough four rfl index T dis hG
  have hd := index.le
  have T' := T
  rw [← h3] at T'
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have hbc : cls s c = cls s b := (sub_eq_zero.1 (c0.2 bc)).symm
  have na : cls s a ≠ 0 := fun h => a2 (add_mem (c0.1 h) (c0.1 h))
  have na2 : cls s a + cls s a ≠ 0 := fun h => a2 (c0.1 h)
  have nb2 : cls s b + cls s b ≠ 0 := fun h => b2 (c0.1 h)
  have nab : cls s a ≠ cls s b := fun h => ab (c0.1 (sub_eq_zero.2 h))
  have nab' : cls s a ≠ -cls s b := fun h => ab' (c0.1 (eq_neg_iff_add_eq_zero.1 h))
  have hs : cls s s = 0 := c0.2 (AddSubgroup.mem_zmultiples s)
  -- the step of an edge
  have edge : ∀ r v v', (graph s (p r)).Adj v v' →
      v' = v + a ∨ v' = v - a ∨ v' = v + b ∨ v' = v - b ∨ v' = v + c ∨ v' = v - c := by
    intro r v v' h
    have off : cls s v' ≠ cls s v := fun e => by
      obtain ⟨j, y, rfl⟩ := (T' r).surj v
      rcases (graph_adj (T' r) (by omega)).1 h with rfl | rfl <;> rw [cls_pt, cls_pt] at e <;>
        obtain ⟨y', hy⟩ := cls_eq.1 e.symm
      · exact (T' r).pt_ne (by omega) j 0 y' (k := 1) (by omega) (by omega) (by omega)
          (by simp [pt, hy])
      · exact (T' r).pt_ne (by omega) j 0 y' (k := -1) (by omega) (by omega) (by omega)
          (by simp [pt, ← sub_eq_add_neg, hy])
    have := ((hG v v').2 (Or.inl ⟨r, h⟩))
    rw [circulantGraph_adj] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this.2 with (e | e | e | e) | (e | e | e | e)
    · exact absurd (cls_eq.2 ⟨1, by rw [one_smul, ← e]; abel⟩) off
    · exact Or.inr (Or.inl (by rw [← e]; abel))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← e]; abel))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← e]; abel)))))
    · exact absurd (cls_eq.2 ⟨-1, by rw [neg_smul, one_smul, ← e]; abel⟩) off
    · exact Or.inl (by rw [← e]; abel)
    · exact Or.inr (Or.inr (Or.inl (by rw [← e]; abel)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← e]; abel)))))
  have add : ∀ v x : A, cls s (v + x) = cls s v + cls s x := fun _ _ => rfl
  have sub : ∀ v x : A, cls s (v - x) = cls s v - cls s x := fun _ _ => rfl
  have step : ∀ r w w', w' ∈ near s (p r) w → w' = w + cls s a ∨ w' = w - cls s a ∨
      w' = w + cls s b ∨ w' = w - cls s b := by
    intro r w w' h
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
    obtain ⟨v', rfl, h1⟩ := (T' r).exists_adj (by omega) h
    rcases edge r v v' h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [add, hbc])))
    · exact Or.inr (Or.inr (Or.inr (by rw [sub, hbc])))
  by_cases gb : cls s a = cls s b + cls s b ∨ cls s a = -(cls s b + cls s b)
  · -- `b` reaches every class
    have ha : cls s a ∈ AddSubgroup.zmultiples (cls s b) := by
      have h1 := AddSubgroup.mem_zmultiples (cls s b)
      rcases gb with h | h <;> rw [h]
      exacts [add_mem h1 h1, neg_mem (add_mem h1 h1)]
    have top := (T' 0).eq_top_of_steps (by omega) (AddSubgroup.zmultiples (cls s b))
      fun w w' h => by
        have hb := AddSubgroup.mem_zmultiples (cls s b)
        rcases step 0 w w' h with rfl | rfl | rfl | rfl
        · rwa [add_sub_cancel_left]
        · rw [sub_sub_cancel_left]; exact neg_mem ha
        · rwa [add_sub_cancel_left]
        · rw [sub_sub_cancel_left]; exact neg_mem hb
    obtain ⟨q, l, U, dis', hG', place⟩ := exists_doubled_bundles top hd a2 ab ab' bc ne
    rw [← h3] at U
    exact isHamiltonDecomposableInto_of_three_bundles U dis' place hG' hd
  rw [not_or] at gb
  -- an edge of `a` is above one pair of classes only
  have only : ∀ r v v', (graph s (p r)).Adj v v' → cls s v' = cls s v + cls s a → v' = v + a := by
    intro r v v' h e
    rcases edge r v v' h with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [sub, sub_eq_add_neg, add_right_inj] at e
      exact absurd (by nth_rw 1 [← e]; exact neg_add_cancel _) na2
    · rw [add, add_right_inj] at e; exact absurd e.symm nab
    · rw [sub, sub_eq_add_neg, add_right_inj] at e; exact absurd e.symm nab'
    · rw [add, add_right_inj, hbc] at e; exact absurd e.symm nab
    · rw [sub, sub_eq_add_neg, add_right_inj, hbc] at e; exact absurd e.symm nab'
  refine isHamiltonDecomposableInto_of_three_bundles T' dis (exists_place_of_steps T' (by omega) na
    nb2 gb.1 gb.2 step (fun r r' hr w h h' => ?_) ?_) hG hd
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
    obtain ⟨v1, e1, h1⟩ := (T' r).exists_adj (by omega) h
    obtain ⟨v2, e2, h2⟩ := (T' r').exists_adj (by omega) h'
    rw [only r v v1 h1 e1] at h1
    rw [only r' v v2 h2 e2] at h2
    exact disjoint_left.1 (dis r r' hr) _ _ h1 h2
  · have h0 : (circulantGraph {s, a, b, c}).Adj 0 a := by
      rw [circulantGraph_adj]
      exact ⟨fun h => na (by rw [← h]; rfl), Or.inr (by simp)⟩
    rcases (hG 0 a).1 h0 with ⟨r, h⟩ | h
    · exact ⟨r, 0, by rw [zero_add]; exact (T' r).near_of_adj (by omega) h⟩
    · rw [circulantGraph_adj] at h
      simp only [Set.mem_singleton_iff, zero_sub, sub_zero] at h
      rcases h.2 with h | h
      · exact absurd (by
          rw [← neg_neg a, h]; exact c0.2 (neg_mem (AddSubgroup.mem_zmultiples s))) na
      · exact absurd (by rw [h]; exact hs) na

end LiftedTours
