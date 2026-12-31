module

public import MusicConjectures.Paths.EdgeColours
public import MusicConjectures.Paths.ManyClasses
public import MusicConjectures.Paths.OrderFourStep
public import MusicConjectures.Paths.OrderThreeStep

/-!
# Two steps in one class modulo a third

Four steps `s`, `a`, `b`, `c` of a finite commutative group, where `b - c` is a multiple of `s`, so
that `b` and `c` are in one class modulo `s`. Suppose that this class generates the quotient.

* `LiftedTours.exists_doubled_bundles`: the classes of `a` and `b` split the graph of the quotient
  into two Hamilton cycles, and the class of `c` is a third one, which has edges in common with
  these. The three lift to three bundles of tours, without a common edge.
* **`LiftedTours.isHamiltonDecomposableInto_of_doubled_class`**, and
  `EightSteps.isHamiltonDecomposableInto_of_doubled_class` for a set of eight steps: four Hamilton
  cycles, if `s` has order 3 or more and 70 classes or more, and `2 a`, `a - b` and `a + b` are no
  multiples of `s`.
  On 400 notes, the steps 100, 3, 1 and 101 are such a set, with 100 as `s` and 3 as `a`.

The bundles are joined as for six steps in six different classes: `OrderThreeStep.lean`,
`OrderFourStep.lean`, `OddOrderStep.lean` and `ManyClasses.lean`. For the orders 3 and 4 the squares
are chosen so that the common edges do no harm.

The lifting of Hamilton cycles of a quotient is that of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers ColourSwitch

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- If `s` and `b` generate the group, the class of `b` generates the quotient. -/
theorem zmultiples_cls_eq_top (gb : AddSubgroup.closure {s, b} = ⊤) :
    AddSubgroup.zmultiples (cls s b) = ⊤ := by
  have h := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gb
  rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
    (QuotientAddGroup.mk'_surjective _), Set.image_pair] at h
  have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
    (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
  rw [h4, AddSubgroup.closure_insert_zero, ← AddSubgroup.zmultiples_eq_closure] at h
  exact h

theorem addOrderOf_cls (gb : AddSubgroup.zmultiples (cls s b) = ⊤) :
    addOrderOf (cls s b) = (AddSubgroup.zmultiples s).index := by
  rw [← Nat.card_zmultiples, gb, AddSubgroup.card_top]; rfl

/-- Around two classes joined by a step `α`, the steps `±α` and `±β` do not lead from the first one
to both neighbours by `β` of the second one. -/
theorem no_common_pair {Q : Type*} [AddCommGroup Q] {α β δ : Q} (a2 : α + α ≠ 0) (b1 : β ≠ 0)
    (b2 : β + β ≠ 0) (b4 : 4 • β ≠ 0) (b5 : 5 • β ≠ 0) (hi : δ = α ∨ δ = -α)
    (m1 : δ + β = α ∨ δ + β = -α ∨ δ + β = β ∨ δ + β = -β)
    (m2 : δ - β = α ∨ δ - β = -α ∨ δ - β = β ∨ δ - β = -β) : False := by
  have d0 : δ ≠ 0 := by rintro rfl; rcases hi with h | h <;> exact a2 (by simp_all)
  have k1 : β = -(δ + δ) ∨ δ = -(β + β) := by
    have m1 : δ + β = δ ∨ δ + β = -δ ∨ δ + β = β ∨ δ + β = -β := by
      rcases hi with rfl | rfl
      · exact m1
      · rw [neg_neg]; tauto
    rcases m1 with h | h | h | h
    · exact absurd (by simpa using h) b1
    · left; rw [← eq_neg_add_iff_add_eq] at h; rw [h]; abel
    · exact absurd (by simpa using h) d0
    · right; rw [← eq_sub_iff_add_eq] at h; rw [h]; abel
  have k2 : β = δ + δ ∨ δ = β + β := by
    have m2 : δ - β = δ ∨ δ - β = -δ ∨ δ - β = β ∨ δ - β = -β := by
      rcases hi with rfl | rfl
      · exact m2
      · rw [neg_neg]; tauto
    rcases m2 with h | h | h | h
    · exact absurd (by simpa using h) b1
    · left; rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at h; rw [← h]; abel
    · right; rw [sub_eq_iff_eq_add] at h; exact h
    · exact absurd (by simpa using h) d0
  rcases k1 with h | h <;> rcases k2 with h' | h'
  · exact b2 (by nth_rw 1 [h]; rw [h', neg_add_cancel])
  · refine b5 ?_
    rw [h'] at h
    calc 5 • β = β + (β + β + (β + β)) := by abel
      _ = 0 := by nth_rw 1 [h]; abel
  · refine b5 ?_
    rw [h] at h'
    calc 5 • β = β + (β + β + (β + β)) := by abel
      _ = 0 := by nth_rw 1 [h']; abel
  · refine b4 ?_
    calc 4 • β = β + β + (β + β) := by abel
      _ = 0 := by nth_rw 1 [← h']; rw [h, neg_add_cancel]

/-- A step that is neither `±a` nor `±b` has no edge in common with these. -/
theorem disjoint_pair_step (h1 : c ≠ a) (h2 : -c ≠ a) (h3 : c ≠ b) (h4 : -c ≠ b) :
    Disjoint (circulantGraph {a, b}) (circulantGraph {c}) := by
  rw [disjoint_left]
  intro v w h h'
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h h'
  have e : w - v = -(v - w) := (neg_sub v w).symm
  rw [e] at h h'
  rcases h'.2 with h' | h'
  · rw [h'] at h
    exact h.2.elim (Or.elim · h1 h3) (Or.elim · h2 h4)
  · rw [h', neg_eq_iff_eq_neg.1 h'] at h
    exact h.2.elim (Or.elim · h2 h4) (Or.elim · h1 h3)

theorem near_multiples_sub (hbc : cls s c = cls s b) {w w' : A ⧸ AddSubgroup.zmultiples s}
    (h : w' ∈ near s (fun i => i • c) w) : w' - w = cls s b ∨ w' - w = -cls s b := by
  obtain ⟨j, rfl, rfl | rfl⟩ := h
  · left; rw [← hbc]; change cls s ((j + 1) • c - j • c) = _
    congr 1; module
  · right; rw [← hbc]; change cls s ((j - 1) • c - j • c) = cls s (-c)
    congr 1; module

theorem mem_near_multiples (hbc : cls s c = cls s b) (gb : AddSubgroup.zmultiples (cls s b) = ⊤)
    (w : A ⧸ AddSubgroup.zmultiples s) :
    w + cls s b ∈ near s (fun i => i • c) w ∧ w - cls s b ∈ near s (fun i => i • c) w := by
  obtain ⟨j, hj⟩ : w ∈ AddSubgroup.zmultiples (cls s b) := by rw [gb]; trivial
  simp only at hj
  subst hj
  rw [← hbc]
  refine ⟨⟨j, rfl, Or.inl ?_⟩, ⟨j, rfl, Or.inr ?_⟩⟩
  · change cls s (j • c + c) = _; congr 1; module
  · change cls s (j • c - c) = _; congr 1; module

set_option maxHeartbeats 600000 in
/-- Three bundles from three steps, two of them in one class modulo `s`, and a place `i` on the
first one that suits `exists_doubled_bundles`. -/
theorem exists_doubled_tours [Finite A] (gb : AddSubgroup.zmultiples (cls s b) = ⊤)
    (hd : 7 ≤ (AddSubgroup.zmultiples s).index) (ha : a + a ∉ AddSubgroup.zmultiples s)
    (n1 : a - b ∉ AddSubgroup.zmultiples s) (n2 : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) :
    ∃ (p q t : ℤ → A) (k k' k'' : ℤ) (i : ℤ),
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p k ∧
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index q k' ∧
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index t k'' ∧
      Disjoint (graph s p) (graph s q) ∧ Disjoint (graph s p) (graph s t) ∧
      Disjoint (graph s q) (graph s t) ∧
      (∀ v w, (circulantGraph {s, a, b, c}).Adj v w ↔ ((graph s p).Adj v w ∨ (graph s q).Adj v w ∨
        (graph s t).Adj v w) ∨ (circulantGraph {s}).Adj v w) ∧
      cls s (p (i + 1)) ∉ near s q (cls s (p i)) ∧ cls s (p (i + 1)) ∉ near s t (cls s (p i)) ∧
      near s q (cls s (p i)) ≠ near s t (cls s (p (i + 1))) := by
  have order : ∀ y : ℤ, y • s = 0 ↔ ((addOrderOf s : ℕ) : ℤ) ∣ y := fun y =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have hbc : cls s c = cls s b := (sub_eq_zero.1 (c0.2 bc)).symm
  -- few multiples of `b` are not in the class of 0
  have ord := addOrderOf_cls gb
  have no : ∀ i : ℕ, 0 < i → i < 7 → i • cls s b ≠ 0 := fun i h1 h2 h => by
    have := Nat.le_of_dvd h1 (addOrderOf_dvd_of_nsmul_eq_zero h); omega
  have b1 : cls s b ≠ 0 := fun h => no 1 (by omega) (by omega) (by rw [one_smul, h])
  have b2 : cls s b + cls s b ≠ 0 := fun h => no 2 (by omega) (by omega) (by rw [two_nsmul, h])
  have a2 : cls s a + cls s a ≠ 0 := fun h => ha (c0.1 h)
  have ab : cls s a ≠ cls s b := fun h => n1 (c0.1 (sub_eq_zero.2 h))
  have ab' : cls s a + cls s b ≠ 0 := fun h => n2 (c0.1 h)
  have st : Steps (cls s a) (cls s b) := ⟨a2, b2, ab, ab'⟩
  have gen : AddSubgroup.closure {cls s a, cls s b} = ⊤ := by
    rw [eq_top_iff, ← gb, AddSubgroup.zmultiples_eq_closure (cls s b)]
    exact AddSubgroup.closure_mono (by simp)
  -- the three bundles
  obtain ⟨C, hC, hD, hS⟩ := LayerStages.exists_two_cycles st gen
  choose p k T G using fun x =>
    exists_tour (d := (AddSubgroup.zmultiples s).index) order (by omega) rfl st (hC x)
  have top : AddSubgroup.zmultiples (cls s c) = ⊤ := by rw [hbc, gb]
  obtain ⟨k', T'⟩ := exists_tour_multiples top
  have hc : c ≠ 0 := fun h => b1 (by rw [← hbc, h]; rfl)
  have G' := graph_multiples hc (by omega) T'
  have DC : ∀ x, ∀ {v w}, (C x).Adj v w → ¬ (C (!x)).Adj v w := by
    rw [disjoint_left] at hD
    rintro (_ | _) v w h h'
    exacts [hD v w h h', hD v w h' h]
  have S : ∀ v w, (∃ x, (C x).Adj v w) ↔ (circulantGraph {cls s a, cls s b}).Adj v w := by
    intro v w
    rw [← hS, sup_adj, Bool.exists_bool]
  have proj : ∀ {v w : A}, (circulantGraph {a, b}).Adj v w →
      (circulantGraph {cls s a, cls s b}).Adj (cls s v) (cls s w) := by
    intro v w h
    rw [circulantGraph_adj] at h ⊢
    have h3 : ∀ {x x' : A}, x - x' ∈ ({a, b} : Set A) →
        cls s x - cls s x' ∈ ({cls s a, cls s b} : Set _) := by
      rintro x x' (h | h)
      exacts [Or.inl (congrArg (cls s) h), Or.inr (congrArg (cls s) h)]
    have h4 := h.2.imp h3 h3
    refine ⟨fun h5 => ?_, h4⟩
    have a1 : cls s a ≠ 0 := fun h => a2 (by rw [h, add_zero])
    rw [h5, sub_self] at h4
    rcases h4 with (h | h) | (h | h)
    exacts [a1 h.symm, b1 h.symm, a1 h.symm, b1 h.symm]
  -- `c` has no edge of `a` or `b`
  have dis' : ∀ x, Disjoint (graph s (p x)) (graph s fun i => i • c) := by
    intro x
    have dc := disjoint_pair_step (a := a) (b := b) (c := c) (fun h => ab (by rw [← h, hbc]))
      (fun h => ab' (by rw [← h, ← hbc]; exact neg_add_cancel (cls s c))) ne.symm
      fun h => b2 (by nth_rw 1 [← h]; rw [← hbc]; exact neg_add_cancel (cls s c))
    rw [G']
    exact dc.mono_left fun v w h => ((G x v w).1 h).1
  -- neighbours of a class
  have nr : ∀ x {w w'}, w' ∈ near s (p x) w → (C x).Adj w w' := by
    rintro x _ _ ⟨j, rfl, h⟩
    have e : ∀ i, pt s (p x) i 0 = p x i := fun i => by simp [pt]
    have a : ∀ i, (C x).Adj (cls s (p x i)) (cls s (p x (i + 1))) := fun i => by
      have := ((G x _ _).1 ((graph_adj (T x) (by omega) (i := i) (y := 0)).2 (Or.inl rfl))).2
      rwa [e, e] at this
    rcases h with rfl | rfl
    · exact a j
    · have := a (j - 1)
      rw [sub_add_cancel] at this
      exact this.symm
  -- an edge of `a`
  obtain ⟨x, hx⟩ := (S 0 (cls s a)).2 (by
    rw [circulantGraph_adj]
    refine ⟨fun h => a2 (by rw [← h, add_zero]), Or.inr (Or.inl (sub_zero _))⟩)
  obtain ⟨i, hi⟩ : ∃ i, cls s (p x (i + 1)) - cls s (p x i) = cls s a ∨
      cls s (p x (i + 1)) - cls s (p x i) = -cls s a := by
    have h : (graph s (p x)).Adj 0 a := (G x 0 a).2 ⟨by
      rw [circulantGraph_adj]
      exact ⟨fun h => a2 (by rw [← h]; exact add_zero (cls s 0)),
        Or.inr (Or.inl (sub_zero _))⟩, hx⟩
    obtain ⟨i, y, h0⟩ := (T x).surj 0
    have cp : ∀ j, cls s (pt s (p x) j y) = cls s (p x j) := fun j =>
      (cls_eq.2 ⟨y, rfl⟩).symm
    rw [h0, graph_adj (T x) (by omega)] at h
    have h0' : cls s (p x i) = 0 := by rw [← cp, ← h0]; rfl
    rcases h with h | h
    · exact ⟨i, Or.inl (by rw [h0', sub_zero, ← cp, ← h])⟩
    · refine ⟨i - 1, Or.inr ?_⟩
      rw [sub_add_cancel, h0', zero_sub, ← cp, ← h]
  have e1 : cls s (p x (i + 1)) ∉ near s (p !x) (cls s (p x i)) := fun h =>
    DC x (nr x ⟨i, rfl, Or.inl rfl⟩) (nr _ h)
  have e2 : cls s (p x (i + 1)) ∉ near s (fun i => i • c) (cls s (p x i)) := fun h => by
    rcases hi with hi | hi <;> rcases near_multiples_sub hbc h with h | h <;> rw [hi] at h
    · exact ab h
    · exact ab' (by rw [h, neg_add_cancel])
    · exact ab' (by rw [← neg_eq_zero, neg_add, h, add_neg_cancel])
    · exact ab (neg_injective h)
  have e3 : near s (p !x) (cls s (p x i)) ≠ near s (fun i => i • c) (cls s (p x (i + 1))) := by
    intro h
    obtain ⟨m1, m2⟩ := mem_near_multiples hbc gb (cls s (p x (i + 1)))
    rw [← h] at m1 m2
    have go : ∀ {w w'}, w' ∈ near s (p !x) w → w' - w = cls s a ∨ w' - w = -cls s a ∨
        w' - w = cls s b ∨ w' - w = -cls s b := by
      intro w w' h
      have := (S _ _).1 ⟨_, nr _ h⟩
      rw [circulantGraph_adj] at this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      have n : ∀ z, w - w' = z ↔ w' - w = -z := fun z => by rw [← neg_sub w' w, neg_eq_iff_eq_neg]
      rw [n, n] at this
      tauto
    have m1 := go m1
    have m2 := go m2
    rw [add_sub_right_comm] at m1
    rw [sub_right_comm] at m2
    exact no_common_pair a2 b1 b2 (no 4 (by omega) (by omega)) (no 5 (by omega) (by omega)) hi m1 m2
  have two : ∀ v w, (graph s (p x)).Adj v w ∨ (graph s (p !x)).Adj v w ↔
      (circulantGraph {a, b}).Adj v w := by
    intro v w
    rw [G, G, ← and_or_left]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    obtain ⟨y, hy⟩ := (S _ _).2 (proj h)
    rcases Bool.eq_or_eq_not y x with rfl | rfl
    exacts [Or.inl hy, Or.inr hy]
  have dx : Disjoint (graph s (p x)) (graph s (p !x)) := by
    rw [disjoint_left]
    exact fun v w h h' => DC x ((G _ v w).1 h).2 ((G _ v w).1 h').2
  refine ⟨p x, p !x, fun i => i • c, k x, k !x, k', i, T x, T _, T', dx, dis' x, dis' _,
    fun v w => ?_, e1, e2, e3⟩
  rw [← or_assoc, two, G']
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Three bundles from three steps, two of them in one class modulo `s`.** They have no common
edge, and there is a place as in `exists_place_of_apart`. -/
theorem exists_doubled_bundles [Finite A] (gb : AddSubgroup.zmultiples (cls s b) = ⊤)
    (hd : 7 ≤ (AddSubgroup.zmultiples s).index) (ha : a + a ∉ AddSubgroup.zmultiples s)
    (n1 : a - b ∉ AddSubgroup.zmultiples s) (n2 : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) :
    ∃ (p : Fin 3 → ℤ → A) (k : Fin 3 → ℤ),
      (∀ r, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (p r) (k r)) ∧
      (∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r'))) ∧
      (∀ v w, (circulantGraph {s, a, b, c}).Adj v w ↔
        (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) ∧
      ∃ (i : ℤ) (σ : Equiv.Perm (Fin 3)),
        (∀ r, r ≠ σ 0 → cls s (p (σ 0) (i + 1)) ∉ near s (p r) (cls s (p (σ 0) i))) ∧
          near s (p (σ 1)) (cls s (p (σ 0) i)) ≠ near s (p (σ 2)) (cls s (p (σ 0) (i + 1))) := by
  obtain ⟨p, q, t, k, k', k'', i, T, T', T'', d1, d2, d3, hG, e1, e2, e3⟩ :=
    exists_doubled_tours gb hd ha n1 n2 bc ne
  refine ⟨![p, q, t], ![k, k', k''], forall_fin_three.2 ⟨T, T', T''⟩, ?_, fun v w => ?_, i, 1,
    forall_fin_three.2 ⟨fun h => absurd rfl h, fun _ => e1, fun _ => e2⟩, e3⟩
  · exact forall_fin_three.2 ⟨forall_fin_three.2 ⟨fun h => absurd rfl h, fun _ => d1, fun _ => d2⟩,
      forall_fin_three.2 ⟨fun _ => d1.symm, fun h => absurd rfl h, fun _ => d3⟩,
      forall_fin_three.2 ⟨fun _ => d2.symm, fun _ => d3.symm, fun h => absurd rfl h⟩⟩
  · rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    exact hG v w

/-- **Two steps in one class modulo a third.** Four steps `s`, `a`, `b`, `c`: `s` has order 3 or
more and 70 classes or more, `b - c` is a multiple of `s`, the class of `b` generates the quotient,
and `2 a`, `a - b` and `a + b` are no multiples of `s`. The graph splits into four Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_class [Finite A] (three : 3 ≤ addOrderOf s)
    (index : 70 ≤ (AddSubgroup.zmultiples s).index) (gb : AddSubgroup.closure {s, b} = ⊤)
    (ha : a + a ∉ AddSubgroup.zmultiples s) (n1 : a - b ∉ AddSubgroup.zmultiples s)
    (n2 : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  obtain ⟨p, k, T, dis, hG, place⟩ := exists_doubled_bundles (zmultiples_cls_eq_top gb)
    (by omega) ha n1 n2 bc ne
  have hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = (AddSubgroup.zmultiples s).index := rfl
  generalize (AddSubgroup.zmultiples s).index = d at *
  generalize addOrderOf s = m at *
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 7 ∨ (m = 6 ∨ 8 ≤ m)) with
    rfl | rfl | rfl | rfl | h
  · exact isHamiltonDecomposableInto_of_three_bundles T dis place hG (by omega)
  · exact isHamiltonDecomposableInto_of_four_bundles hN (by omega) T dis (Or.inl (by omega)) hG
  · exact isHamiltonDecomposableInto_of_odd_bundles (by decide) (by omega) hN (by omega) T dis hG
  · exact isHamiltonDecomposableInto_of_odd_bundles (by decide) (by omega) hN (by omega) T dis hG
  · exact isHamiltonDecomposableInto_of_bundles_many_classes h hN index T dis hG

end LiftedTours

namespace EightSteps
open SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- Eight steps are `s`, `a`, `b`, `c` and their opposites, if `b - c` is a multiple of `s` and
`2 a`, `2 b`, `a - b` and `a + b` are not. -/
theorem circulantGraph_eq_of_doubled_class [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (s2 : s + s ≠ 0) (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (n1 : a - b ∉ AddSubgroup.zmultiples s)
    (n2 : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) :
    circulantGraph (S : Set A) = circulantGraph {s, a, b, c} := by
  have s1 := AddSubgroup.mem_zmultiples s
  have c2 : c + c ∉ AddSubgroup.zmultiples s := fun h => b2 (by
    have := add_mem (add_mem bc bc) h
    rwa [show b - c + (b - c) + (c + c) = b + b by abel] at this)
  have z : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → x ≠ 0 := fun h h' => h (h' ▸ zero_mem _)
  have st : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples s → Steps s x := fun {x} h =>
    ⟨s2, z h, fun e => h (e ▸ add_mem s1 s1), fun e => h (by
      rw [← neg_eq_iff_add_eq_zero.2 e]; exact add_mem (neg_mem s1) (neg_mem s1))⟩
  have ac : Steps a c := ⟨z a2, z c2, fun e => n1 (by rw [e, ← neg_sub]; exact neg_mem bc),
    fun e => n2 (by
      rw [eq_neg_iff_add_eq_zero.2 e, neg_add_eq_sub]; exact bc)⟩
  have bc' : Steps b c := ⟨z b2, z c2, ne, fun e => b2 (by
    rwa [← neg_eq_iff_add_eq_zero.2 e, sub_neg_eq_add] at bc)⟩
  have ab : Steps a b := ⟨z a2, z b2, fun e => n1 (by rw [e, sub_self]; exact zero_mem _),
    fun e => n2 (e ▸ zero_mem _)⟩
  exact EdgeColours.circulantGraph_eq eight neg hs ha hb hc (st a2) bc' (st b2) (st c2) ab ac

/-- **Eight neighbours, two steps in one class modulo a third.** `s` has 70 classes or more, `b - c`
is a multiple of `s`, `s` and `b` generate the group, and `2 a`, `a - b` and `a + b` are no
multiples of `s`. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_class [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (s2 : s + s ≠ 0) (index : 70 ≤ (AddSubgroup.zmultiples s).index)
    (gb : AddSubgroup.closure {s, b} = ⊤) (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (n1 : a - b ∉ AddSubgroup.zmultiples s) (n2 : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  -- twice `b` is no multiple of `s`
  have b2 : b + b ∉ AddSubgroup.zmultiples s := by
    intro h
    have ord := LiftedTours.addOrderOf_cls (LiftedTours.zmultiples_cls_eq_top gb)
    have := addOrderOf_le_of_nsmul_eq_zero (x := LiftedTours.cls s b) two_pos (by
      rw [two_nsmul]; exact (QuotientAddGroup.eq_zero_iff (b + b)).2 h)
    omega
  rw [circulantGraph_eq_of_doubled_class eight neg hs ha hb hc s2 a2 b2 n1 n2 bc ne]
  refine LiftedTours.isHamiltonDecomposableInto_of_doubled_class ?_ index gb a2 n1 n2 bc ne
  have := addOrderOf_pos s
  by_contra h
  rcases (by omega : addOrderOf s = 1 ∨ addOrderOf s = 2) with h | h
  · exact s2 (by rw [AddMonoid.addOrderOf_eq_one_iff.1 h, add_zero])
  · exact s2 (by rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero])

end EightSteps
