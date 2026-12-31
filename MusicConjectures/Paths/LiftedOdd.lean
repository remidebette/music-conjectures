module

public import MusicConjectures.Paths.LiftedPlans
public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.ClassWalks

/-!
# Three steps, one of odd order and with an odd number of classes

**`isHamiltonDecomposableInto_of_odd_index`**: in a finite commutative group, the step `s` has odd
order, its multiples have odd index `d ≥ 7`, and neither `r` nor `t` is a multiple of `s`. If the
three generate the group and `r ≠ ±t`, the graph joining `x` to `x ± s`, `x ± r` and `x ± t` splits
into three Hamilton cycles.

Modulo `s`, the steps `r` and `t` give a graph with four neighbours, two Hamilton cycles by the
theorem of J.-C. Bermond, O. Favaron and M. Maheo, J. Combin. Theory Ser. B 46 (1989) 142–153, Main
Theorem p. 143 (`FourNeighbours.lean`), or one closed tour walked with `r` or with `t`. Each of the
two is a bundle of closed tours of the group (`exists_tour`). If both bundles have more than one
tour, `LiftedPlans.lean` joins them. If one bundle is a single tour (`connected_graph`), the other
and the step `s` form a graph with four neighbours, and the same theorem splits it (`exists_two`).

For `d ≥ 9` this is a case of a theorem of C. Fan, D. R. Lick and J. Liu, Discrete Math. 158 (1996)
49–62, Theorem 3.15 p. 60, and the method, to lift two Hamilton cycles modulo a step and then to
exchange edges, is theirs. For a group of odd order, whatever `d`, it is E. E. Westlund, J. Liu and
D. L. Kreher, Discrete Math. 309 (2009) 5106–5110. The choice of the exchanges here is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-! ### A bundle of one tour -/

/-- If the shift is prime to the order of `s`, the bundle is one tour. -/
theorem connected_graph (T : Tour s m d p c) (hd : 3 ≤ d) (g : Int.gcd c m = 1) :
    (graph s p).Connected := by
  have step : ∀ (n : ℕ) (i y : ℤ), (graph s p).Reachable (pt s p i y) (pt s p (i + n) y) := by
    intro n i y
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (Adj.reachable ((graph_adj T hd).2 (Or.inl ?_)))
      congr 1; push_cast; ring
  have step' : ∀ (n i y : ℤ), (graph s p).Reachable (pt s p i y) (pt s p (i + n) y) := by
    intro n i y
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact step k i y
    · have := step k (i + -k) y
      rw [neg_add_cancel_right] at this
      exact this.symm
  refine (connected_iff _).2 ⟨fun x x' => ?_, ⟨0⟩⟩
  obtain ⟨i, y, rfl⟩ := T.surj x
  obtain ⟨i', y', rfl⟩ := T.surj x'
  have bez := Int.gcd_eq_gcd_ab c m
  rw [g] at bez
  set u := Int.gcdA c m
  set v := Int.gcdB c m
  have e : pt s p (i' + ((y - y') * u) * d) y' = pt s p i' y := by
    rw [T.pt_shift, T.pt_eq]
    refine ⟨-(y - y') * v, ?_⟩
    push_cast at bez
    linear_combination -(y - y') * bez
  refine (step' (i' - i) i y).trans ?_
  rw [add_sub_cancel, ← e]
  have := step' (-((y - y') * u * d)) (i' + ((y - y') * u) * d) y'
  rwa [add_neg_cancel_right] at this

/-- The places `(i, y)` that are the place `(0, 0)`. -/
def period (T : Tour s m d p c) : AddSubgroup (ℤ × ℤ) where
  carrier := {x | pt s p x.1 x.2 = pt s p 0 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hx hy ⊢
    have h1 := T.pt_move hx y.1
    rw [zero_add] at h1
    rw [← hy]
    have h2 := congrArg (· + y.2 • s) h1
    simp only [pt] at h2 ⊢
    rw [add_smul, zero_smul, add_zero] at *
    rw [← add_assoc]
    exact h2
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at hx ⊢
    have h1 := T.pt_move hx (-x.1)
    rw [zero_add, add_neg_cancel] at h1
    have h2 := congrArg (· - x.2 • s) h1
    simp only [pt] at h2 ⊢
    rw [zero_smul, add_zero, add_sub_cancel_right] at *
    rw [neg_smul, ← sub_eq_add_neg, ← h2]

theorem pt_eq_iff (T : Tour s m d p c) (x x' : ℤ × ℤ) :
    pt s p x.1 x.2 = pt s p x'.1 x'.2 ↔ -x + x' ∈ period T := by
  change _ ↔ pt s p (-x + x').1 (-x + x').2 = pt s p 0 0
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  constructor <;> intro h
  · have h1 := T.pt_move h.symm (-x.1)
    rw [add_neg_cancel, add_comm] at h1
    simp only [pt] at h1 ⊢
    rw [add_smul, neg_smul, zero_smul, add_zero, add_comm (-(x.2 • s)), ← add_assoc, h1]; abel
  · have h1 := T.pt_move h x.1
    rw [zero_add, neg_add_cancel_comm] at h1
    simp only [pt] at h1 ⊢
    rw [zero_smul, add_zero, add_smul, neg_smul] at h1
    rw [← h1]; abel

/-- The bundle and the step `s` together split into two Hamilton cycles. -/
theorem exists_two [Finite A] (T : Tour s m d p c) (hd : 3 ≤ d) (hm : 3 ≤ m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (graph s p ⊔ circulantGraph {s}) 2 := by
  let f : (ℤ × ℤ) ⧸ period T → A := Quotient.lift (fun x : ℤ × ℤ => pt s p x.1 x.2) fun x x' h =>
    (pt_eq_iff T x x').2 (QuotientAddGroup.leftRel_apply.1 h)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x⟩ ⟨x'⟩ h
      exact Quotient.sound (QuotientAddGroup.leftRel_apply.2 ((pt_eq_iff T x x').1 h))
    · intro x
      obtain ⟨i, y, rfl⟩ := T.surj x
      exact ⟨QuotientAddGroup.mk (i, y), rfl⟩
  have : Finite ((ℤ × ℤ) ⧸ period T) := Finite.of_injective f hf.1
  let u : (ℤ × ℤ) ⧸ period T := QuotientAddGroup.mk (1, 0)
  let v : (ℤ × ℤ) ⧸ period T := QuotientAddGroup.mk (0, 1)
  have f0 : f 0 = pt s p 0 0 := rfl
  have ne : ∀ {i y : ℤ}, pt s p i y ≠ pt s p 0 0 →
      (QuotientAddGroup.mk (i, y) : (ℤ × ℤ) ⧸ period T) ≠ 0 := fun h h' => h (congrArg f h')
  have c1 : ∀ {i y : ℤ}, i ≠ 0 → -2 ≤ i → i ≤ 2 → pt s p i y ≠ pt s p 0 0 := fun h1 h2 h3 => by
    simpa using T.pt_ne hd 0 _ 0 h1 h2 h3
  have uv : (QuotientAddGroup.mk (1, -1) : (ℤ × ℤ) ⧸ period T) = u - v := rfl
  have st : Steps u v := by
    refine ⟨ne (i := 2) (y := 0) (c1 (by omega) (by omega) (by omega)),
      ne (i := 0) (y := 2) (by simpa using pt_up_ne T hm 0 0 (k := 2) (by omega) (by omega) (by
          omega)),
      fun h => ne (i := 1) (y := -1) (c1 (by omega) (by omega) (by omega))
        (uv.trans (sub_eq_zero.2 h)),
      ne (i := 1) (y := 1) (c1 (by omega) (by omega) (by omega))⟩
  have gen : AddSubgroup.closure {u, v} = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 ?_
    rintro ⟨i, y⟩
    have e : (QuotientAddGroup.mk (i, y) : (ℤ × ℤ) ⧸ period T) = i • u + y • v := by
      change _ = QuotientAddGroup.mk (i • ((1, 0) : ℤ × ℤ) + y • ((0, 1) : ℤ × ℤ))
      congr 1; simp
    change (QuotientAddGroup.mk (i, y) : (ℤ × ℤ) ⧸ period T) ∈ _
    rw [e]
    exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  let φ : circulantGraph {u, v} ≃g graph s p ⊔ circulantGraph {s} := {
    toEquiv := Equiv.ofBijective f hf
    map_rel_iff' := by
      rintro ⟨i, y⟩ b
      obtain ⟨x, rfl⟩ : ∃ x, x + (QuotientAddGroup.mk (i, y)) = b := ⟨b - _, sub_add_cancel _ _⟩
      change (graph s p ⊔ circulantGraph {s}).Adj (pt s p i y) (f _) ↔
        (circulantGraph {u, v}).Adj (QuotientAddGroup.mk (i, y)) _
      have k1 : pt s p (i + 1) y = f (u + QuotientAddGroup.mk (i, y)) := by
        change _ = pt s p (1 + i) (0 + y); rw [zero_add, add_comm]
      have k2 : pt s p (i - 1) y = f (-u + QuotientAddGroup.mk (i, y)) := by
        change _ = pt s p (-1 + i) (-0 + y); rw [neg_zero, zero_add, sub_eq_neg_add]
      have k3 : pt s p i (y + 1) = f (v + QuotientAddGroup.mk (i, y)) := by
        change _ = pt s p (0 + i) (1 + y); rw [zero_add, add_comm]
      have k4 : pt s p i (y - 1) = f (-v + QuotientAddGroup.mk (i, y)) := by
        change _ = pt s p (-0 + i) (-1 + y); rw [neg_zero, zero_add, sub_eq_neg_add]
      rw [sup_adj, graph_adj T hd, step_adj (T.step_ne hm), pt_add, pt_sub, k1, k2, k3, k4,
        hf.1.eq_iff, hf.1.eq_iff, hf.1.eq_iff, hf.1.eq_iff, add_left_inj, add_left_inj,
            add_left_inj,
        add_left_inj, circulantGraph_adj]
      have u0 : u ≠ 0 := st.left_ne
      have v0 : v ≠ 0 := st.symm.left_ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, add_sub_cancel_right,
          sub_add_cancel_right]
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg]
      constructor
      · intro h
        refine ⟨?_, by tauto⟩
        intro h'
        obtain rfl : x = 0 := by simpa using h'
        rcases h with (h | h) | h | h
        exacts [u0 h.symm, u0 (neg_eq_zero.1 h.symm), v0 h.symm, v0 (neg_eq_zero.1 h.symm)]
      · tauto }
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff φ).1
    (isHamiltonDecomposableInto_two st gen)

/-- One bundle is a single tour. -/
theorem of_whole [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : 3 ≤ m)
    (g : Int.gcd c m = 1) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨H, hH⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 (exists_two T' hd hm)
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hH
  have fac := fun i =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (h1 i)
  have D' : Disjoint (graph s p) (graph s q ⊔ circulantGraph {s}) :=
    disjoint_sup_right.2 ⟨D, disjoint_step T hd hm⟩
  refine isHamiltonDecomposableInto_three (encard_graph T hd) (fac 0).2.2.1.2 (fac 1).2.2.1.2
    (D'.mono_right (fac 0).2.2.1.1) (D'.mono_right (fac 1).2.2.1.1) (h2 (by decide)) (fun v w => ?_)
    (connected_graph T hd g) (fac 0).2.2.2 (fac 1).2.2.2
  rw [← hG, sup_assoc, sup_adj, ← h3]
  simp [Fin.exists_fin_two]

/-- **Two bundles**, each with an odd number of tours. -/
theorem isHamiltonDecomposableInto_of_odd_tours [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 1) (h7 : 7 ≤ d) (hm3 : 3 ≤ m) (o₁ : Int.gcd c m % 2 = 1)
    (o₂ : Int.gcd c' m % 2 = 1)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  by_cases g₁ : Int.gcd c m = 1
  · exact of_whole T T' (by omega) hm3 g₁ D hG
  by_cases g₂ : Int.gcd c' m = 1
  · exact of_whole T' T (by omega) hm3 g₂ D.symm (by rw [sup_comm (graph s q)]; exact hG)
  exact isHamiltonDecomposableInto_of_bundles T T' hd h7 (by omega) o₁ o₂ g₁ g₂ D hG

/-- **Two bundles**, `s` of odd order. -/
theorem isHamiltonDecomposableInto_of_tours [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : d % 2 = 1) (h7 : 7 ≤ d) (hm : m % 2 = 1) (hm3 : 3 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have odd : ∀ c : ℤ, Int.gcd c m % 2 = 1 := fun c => by
    have h2 : Int.gcd c m ∣ m := by exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 hm).of_dvd_nat h2)
  exact isHamiltonDecomposableInto_of_odd_tours T T' hd h7 hm3 (odd c) (odd c') D hG

/-! ### Tours from the quotient -/

/-- A walk that closes modulo `s` and meets every class once. -/
theorem tour_of_classes (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (shift : ∀ i, p (i + d) = p i + c
    • s)
    (surj : ∀ x, ∃ i, x - p i ∈ AddSubgroup.zmultiples s)
    (inj : ∀ i i', p i - p i' ∈ AddSubgroup.zmultiples s → (d : ℤ) ∣ i - i') : Tour s m d p c where
  order := order
  shift := shift
  surj x := by
    obtain ⟨i, y, hy⟩ := surj x
    exact ⟨i, y, by simp only [pt]; simp only at hy; rw [hy]; abel⟩
  inj {i y i' y'} h := inj _ _ ⟨y' - y, by
    simp only [pt] at h ⊢
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, ← h, add_comm]⟩

/-- **One step around.** `r` alone meets every class modulo `s`. -/
theorem tour_step {r₀ : A} (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hc : (d : ℤ) • r₀ = c • s)
    (surj : ∀ x, ∃ i : ℤ, x - i • r₀ ∈ AddSubgroup.zmultiples s)
    (inj : ∀ i : ℤ, i • r₀ ∈ AddSubgroup.zmultiples s → (d : ℤ) ∣ i) :
    Tour s m d (fun i => i • r₀) c :=
  tour_of_classes order (fun i => by rw [add_smul, hc]) surj
    fun i i' h => inj _ (by rwa [sub_smul])

section quotient

variable {r t : A}

/-- The class modulo `s`. -/
abbrev cls (s : A) (x : A) : A ⧸ AddSubgroup.zmultiples s := QuotientAddGroup.mk x

theorem cls_eq {x y : A} : cls s x = cls s y ↔ ∃ z : ℤ, y = x + z • s := by
  rw [cls, cls, QuotientAddGroup.eq]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simp only at hz; rw [hz]; abel⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp⟩

/-- A bundle of tours is the lift of a walk modulo the multiples of `s` (`ClassWalks.lean`). -/
theorem Tour.walk (T : Tour s m d p c) :
    ClassWalks.Walk (AddSubgroup.zmultiples s) d p (c • s) where
  mem := AddSubgroup.zsmul_mem_zmultiples _ _
  shift := T.shift
  surj x := by
    obtain ⟨i, y, rfl⟩ := T.surj x
    exact ⟨i, y, by simp [pt]⟩
  inj {i j} h := by
    obtain ⟨y, hy⟩ := h
    exact T.inj (y := 0) (y' := y) (by simp only at hy; simp [pt, hy])

theorem Tour.lift_eq (T : Tour s m d p c) (hd : 3 ≤ d) :
    ClassWalks.lift (AddSubgroup.zmultiples s) p = graph s p := by
  ext x x'
  obtain ⟨i, y, rfl⟩ := T.surj x
  rw [graph_adj T hd]
  exact T.walk.lift_adj hd (AddSubgroup.zsmul_mem_zmultiples s y)

theorem exists_of_walk (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d) {t : A}
    (W : ClassWalks.Walk (AddSubgroup.zmultiples s) d p t) :
    ∃ c, Tour s m d p c ∧ graph s p = ClassWalks.lift (AddSubgroup.zmultiples s) p := by
  obtain ⟨c, hc⟩ := W.mem
  have T : Tour s m d p c := tour_of_classes order (fun i => by rw [W.shift, ← hc]) W.surj
    fun i j h => W.inj h
  exact ⟨c, T, (T.lift_eq hd).symm⟩

/-- **A Hamilton cycle modulo `s` lifts to a tour**, for any set `U` of steps with the opposite of
each, in different classes modulo `s`, none of them the class of 0. Its edges are those of `U` whose
classes are joined by the cycle. -/
theorem exists_tour_of_sep (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) {U : Set A} (neg : ∀ x ∈ U, -x ∈ U)
    (sep : ∀ {x y : A}, x ∈ U → y ∈ U → cls s x = cls s y → x = y) (zero : ∀ x ∈ U, cls s x ≠ 0)
    {C : SimpleGraph (A ⧸ AddSubgroup.zmultiples s)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph (cls s '' U)) C) :
    ∃ p c, Tour s m d p c ∧ ∀ x x', (graph s p).Adj x x' ↔
      (circulantGraph U).Adj x x' ∧ C.Adj (cls s x) (cls s x') := by
  obtain ⟨q, t, W, G⟩ := ClassWalks.exists_walk_of_sep hd hN neg sep zero hC
  obtain ⟨c, T, e⟩ := exists_of_walk order hd W
  exact ⟨q, c, T, fun x x' => by rw [e]; exact G x x'⟩

/-- The same for two steps `r` and `t`. -/
theorem exists_tour (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (st : Steps (cls s r) (cls s t))
    {C : SimpleGraph (A ⧸ AddSubgroup.zmultiples s)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) C) :
    ∃ p c, Tour s m d p c ∧ ∀ x x', (graph s p).Adj x x' ↔
      (circulantGraph {r, t}).Adj x x' ∧ C.Adj (cls s x) (cls s x') := by
  obtain ⟨q, t', W, G⟩ := ClassWalks.exists_walk hd hN st hC
  obtain ⟨c, T, e⟩ := exists_of_walk order hd W
  exact ⟨q, c, T, fun x x' => by rw [e]; exact G x x'⟩

/-- **Two Hamilton cycles modulo `s` lift to two tours.** -/
theorem exists_tours_of_cycles (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (st : Steps (cls s r) (cls s t))
    {C C' : SimpleGraph (A ⧸ AddSubgroup.zmultiples s)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) C)
    (hC' : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) C')
    (hD : Disjoint C C') (hS : C ⊔ C' = circulantGraph {cls s r, cls s t}) :
    ∃ p c q c', Tour s m d p c ∧ Tour s m d q c' ∧
      (∀ x x', (graph s p).Adj x x' ↔
        (circulantGraph {r, t}).Adj x x' ∧ C.Adj (cls s x) (cls s x')) ∧
      (∀ x x', (graph s q).Adj x x' ↔
        (circulantGraph {r, t}).Adj x x' ∧ C'.Adj (cls s x) (cls s x')) ∧
      Disjoint (graph s p) (graph s q) ∧ graph s p ⊔ graph s q = circulantGraph {r, t} := by
  obtain ⟨p, u, q, u', W, W', G₁, G₂, h⟩ :=
    ClassWalks.exists_walks_of_cycles hd hN st hC hC' hD hS
  obtain ⟨c, T, e⟩ := exists_of_walk order hd W
  obtain ⟨c', T', e'⟩ := exists_of_walk order hd W'
  rw [← e, ← e'] at h
  exact ⟨p, c, q, c', T, T', fun x x' => by rw [e]; exact G₁ x x',
    fun x x' => by rw [e']; exact G₂ x x', h⟩

end quotient

/-- **One step gives one bundle**, if its class generates the quotient. -/
theorem exists_tour_multiples [Finite A] {s u : A} (top : AddSubgroup.zmultiples (cls s u) = ⊤) :
    ∃ c, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • u) c := by
  obtain ⟨c, hc⟩ := (ClassWalks.walk_multiples top).mem
  have W := ClassWalks.walk_multiples top
  exact ⟨c, tour_step (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) hc.symm W.surj
    fun i h => by simpa using W.inj (i := i) (j := 0) (by simpa using h)⟩

/-- The edges of a bundle along one step. -/
theorem graph_multiples {s u : A} {m d : ℕ} {c : ℤ} (hu : u ≠ 0) (hd : 3 ≤ d)
    (T : Tour s m d (fun i => i • u) c) : graph s (fun i => i • u) = circulantGraph {u} := by
  ext x x'
  rw [step_adj hu]
  obtain ⟨i, y, rfl⟩ := T.surj x
  rw [graph_adj T hd]
  simp only [pt, add_smul, sub_smul, one_smul]
  rw [add_right_comm (i • u), sub_add_eq_add_sub]

/-- **Two steps give two bundles.** Three steps `s`, `r`, `t` that generate the group, neither `2 r`
nor `2 t` among the multiples of `s`: the edges of `r` and `t` are two bundles of tours modulo
`s`. -/
theorem exists_tours [Finite A] {s r t : A} (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (h3 : 3 ≤ (AddSubgroup.zmultiples s).index) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    ∃ p c q c', Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p c ∧
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index q c' ∧
      Disjoint (graph s p) (graph s q) ∧ graph s p ⊔ graph s q = circulantGraph {r, t} := by
  have gen' : AddSubgroup.closure {cls s r, cls s t} = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h3
    exact h3
  have order : ∀ y : ℤ, y • s = 0 ↔ ((addOrderOf s : ℕ) : ℤ) ∣ y := fun y =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  obtain ⟨p, u, q, u', W, W', h⟩ := ClassWalks.exists_walks gen' h3 hr ht h1 h2
  obtain ⟨c, T, e⟩ := exists_of_walk order h3 W
  obtain ⟨c', T', e'⟩ := exists_of_walk order h3 W'
  rw [← e, ← e'] at h
  exact ⟨p, c, q, c', T, T', h⟩

theorem circulantGraph_split {s r t : A} :
    circulantGraph {s, r, t} = circulantGraph {r, t} ⊔ circulantGraph {s} := by
  ext x y
  simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- With an odd index, twice an element is a multiple of `s` only when the element is. -/
theorem add_self_mem [Finite A] {s x : A} (hd : (AddSubgroup.zmultiples s).index % 2 = 1)
    (h : x + x ∈ AddSubgroup.zmultiples s) : x ∈ AddSubgroup.zmultiples s := by
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have h3 : addOrderOf (cls s x) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact c0.2 h)
  have h4 : addOrderOf (cls s x) ∣ (AddSubgroup.zmultiples s).index := addOrderOf_dvd_natCard _
  have h5 : addOrderOf (cls s x) ∣ 1 := by
    have := Nat.dvd_gcd h3 h4
    rwa [Nat.coprime_two_left.2 (Nat.odd_iff.2 hd)] at this
  exact c0.1 (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 h5))

/-- **Odd order, odd index.** -/
theorem isHamiltonDecomposableInto_of_odd_index [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hs : addOrderOf s % 2 = 1)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 1) (h7 : 7 ≤ (AddSubgroup.zmultiples s).index)
    (s0 : s ≠ 0) (hr : r ∉ AddSubgroup.zmultiples s) (ht : t ∉ AddSubgroup.zmultiples s)
    (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have hm : 3 ≤ addOrderOf s := by
    have : addOrderOf s ≠ 1 := fun h => s0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
    omega
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega)
    (fun h => hr (add_self_mem hd h)) (fun h => ht (add_self_mem hd h)) h1 h2
  exact isHamiltonDecomposableInto_of_tours T T' hd h7 hs hm D (by rw [hG, circulantGraph_split])

end LiftedTours
