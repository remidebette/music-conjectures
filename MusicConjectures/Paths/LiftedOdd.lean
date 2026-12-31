module

public import MusicConjectures.Paths.LiftedPlans
public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.TourDirection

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
  obtain ⟨f, N, R⟩ := TourDirection.exists_isRun hC
  have hle : C ≤ circulantGraph (cls s '' U) :=
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 hC).2.2.1.1
  -- the length of the cycle
  obtain rfl : N = d := by
    rw [← hN]
    have b : Function.Bijective fun i : Fin N => f (i + 1) := by
      constructor
      · intro i i' h
        have := R.inj (by omega) (by omega) (by omega) (by omega) h
        exact Fin.ext (by omega)
      · intro x
        obtain ⟨i, h1, h2, h3⟩ := R.surj x
        exact ⟨⟨i - 1, by omega⟩, by simpa [show i - 1 + 1 = i by omega] using h3⟩
    simpa using Nat.card_congr (Equiv.ofBijective _ b)
  have finj : ∀ {i j}, i < N → j < N → f i = f j → i = j := by
    intro i j h1 h2 h
    rcases Nat.eq_zero_or_pos i with rfl | h3 <;> rcases Nat.eq_zero_or_pos j with rfl | h4
    · rfl
    · rw [← R.closed] at h
      have := R.inj (by omega) le_rfl h4 h2.le h; omega
    · rw [← R.closed] at h
      have := R.inj h3 h1.le (by omega) le_rfl h; omega
    · exact R.inj h3 h1.le h4 h2.le h
  -- the steps
  have hδ : ∀ i, ∃ δ, i < N → δ ∈ U ∧ cls s δ = f (i + 1) - f i := by
    intro i
    by_cases h : i < N
    · have h1 := hle (R.adj.2 ⟨i, h, rfl⟩)
      rw [circulantGraph_adj] at h1
      rcases h1.2 with ⟨u, hu, h2⟩ | ⟨u, hu, h2⟩
      · exact ⟨-u, fun _ => ⟨neg u hu, by rw [← neg_sub, ← h2]; rfl⟩⟩
      · exact ⟨u, fun _ => ⟨hu, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose δ hδ using hδ
  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (f 0)
  let P : ℕ → A := fun n => a₀ + ∑ i ∈ Finset.range n, δ i
  have Ps : ∀ n, P (n + 1) = P n + δ n := fun n => by
    simp only [P, Finset.sum_range_succ, add_assoc]
  have Pf : ∀ n ≤ N, cls s (P n) = f n := by
    intro n
    induction n with
    | zero => intro _; simpa [P] using ha₀
    | succ n ih =>
      intro hn
      rw [Ps]
      change cls s (P n) + cls s (δ n) = _
      rw [ih (by omega), (hδ n (by omega)).2]; abel
  obtain ⟨c, hc⟩ : ∃ c : ℤ, P N = P 0 + c • s :=
    cls_eq.1 ((Pf 0 (by omega)).trans (R.closed.symm.trans (Pf N le_rfl).symm))
  let p : ℤ → A := fun i => P (i % N).toNat + (i / N * c) • s
  have rem : ∀ i : ℤ, (i % N).toNat < N ∧ ((i % N).toNat : ℤ) = i % N := fun i => by
    have h1 := Int.emod_nonneg i (show (N : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
    omega
  have pf : ∀ i y, cls s (pt s p i y) = f (i % N).toNat := fun i y => by
    rw [← Pf _ (rem i).1.le, eq_comm, cls_eq]
    exact ⟨i / N * c + y, by simp only [pt, p]; rw [add_smul, add_assoc]⟩
  have next : ∀ i, p (i + 1) = p i + δ (i % N).toNat := by
    intro i
    obtain ⟨h1, h2⟩ := rem i
    have h4 := Int.emod_add_mul_ediv i N
    rcases lt_or_ge ((i % N).toNat + 1) N with h5 | h5
    · have e : i + 1 = ((i % N).toNat + 1 : ℕ) + N * (i / N) := by push_cast; linarith
      have e1 : (i + 1) % N = ((i % N).toNat + 1 : ℕ) := by
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have e2 : (i + 1) / N = i / N := by
        conv_lhs => rw [e]
        rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
          zero_add]
      simp only [p]
      rw [e1, e2, Int.toNat_natCast, Ps]; abel
    · have h6 : (i % N).toNat + 1 = N := by omega
      have e : i + 1 = 0 + N * (i / N + 1) := by
        have : i % N = N - 1 := by omega
        linarith
      have e1 : (i + 1) % N = 0 := by rw [e, Int.add_mul_emod_self_left, Int.zero_emod]
      have e2 : (i + 1) / N = i / N + 1 := by
        rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.zero_ediv, zero_add]
      have h7 := Ps (i % N).toNat
      rw [h6, hc] at h7
      simp only [p]
      rw [e1, e2, Int.toNat_zero, add_mul, one_mul, add_smul]
      calc P 0 + ((i / N * c) • s + c • s) = (P 0 + c • s) + (i / N * c) • s := by abel
        _ = _ := by rw [h7]; abel
  have T : Tour s m N p c := by
    refine tour_of_classes order (fun i => ?_) (fun x => ?_) fun i i' h => ?_
    · simp only [p]
      rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega),
        add_mul, one_mul, add_smul, ← add_assoc]
    · obtain ⟨i, h1, h2, h3⟩ := R.surj (cls s x)
      rcases eq_or_lt_of_le h2 with rfl | h2
      · refine ⟨0, ?_⟩
        rw [R.closed] at h3
        have h4 := pf 0 0
        simp only [Int.zero_emod, Int.toNat_zero] at h4
        obtain ⟨z, hz⟩ := cls_eq.1 (h4.trans h3)
        exact ⟨z, by rw [hz]; simp [pt]⟩
      · refine ⟨i, ?_⟩
        have h4 := pf i 0
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast] at h4
        obtain ⟨z, hz⟩ := cls_eq.1 (h4.trans h3)
        exact ⟨z, by rw [hz]; simp [pt]⟩
    · obtain ⟨z, hz⟩ := h
      have h1 : cls s (pt s p i' 0) = cls s (pt s p i 0) :=
        cls_eq.2 ⟨z, by simp only at hz; rw [hz]; simp [pt]⟩
      rw [pf, pf] at h1
      have h2 := finj (rem i').1 (rem i).1 h1
      have h3 := rem i
      have h4 := rem i'
      exact Int.ModEq.dvd (show i' % N = i % N by omega)
  refine ⟨p, c, T, ?_⟩
  have inU : ∀ {x x' : A}, (circulantGraph U).Adj x x' → x' - x ∈ U := by
    intro x x' h
    rw [circulantGraph_adj] at h
    exact h.2.elim (fun h => by simpa using neg _ h) id
  have ofU : ∀ {x u : A}, u ∈ U → (circulantGraph U).Adj x (x + u) := by
    intro x u hu
    rw [circulantGraph_adj]
    exact ⟨fun h => zero u hu (by rw [left_eq_add.1 h]; rfl), Or.inr (by simpa using hu)⟩
  have fwd : ∀ i y, (circulantGraph U).Adj (pt s p i y) (pt s p (i + 1) y) ∧
      C.Adj (cls s (pt s p i y)) (cls s (pt s p (i + 1) y)) := by
    intro i y
    obtain ⟨h1, h2⟩ := hδ _ (rem i).1
    have e : pt s p (i + 1) y = pt s p i y + δ (i % N).toNat := by
      simp only [pt]; rw [next]; abel
    refine ⟨by rw [e]; exact ofU h1, ?_⟩
    rw [e]
    change C.Adj _ (cls s (pt s p i y) + cls s (δ _))
    rw [pf, h2, add_sub_cancel]
    exact R.adj.2 ⟨_, (rem i).1, rfl⟩
  have bwd : ∀ {x x' : A} {j : ℕ}, j < N → (circulantGraph U).Adj x x' → cls s x = f j →
      cls s x' = f (j + 1) → (graph s p).Adj x x' := by
    intro x x' j hj h h1 h2
    have h3 := pf j 0
    have ej : ((j : ℤ) % N).toNat = j := by
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rw [ej] at h3
    obtain ⟨z, rfl⟩ := cls_eq.1 (h3.trans h1.symm)
    have e : pt s p j 0 + z • s = pt s p j z := by simp [pt]
    rw [e] at h h1 ⊢
    refine (graph_adj T hd).2 (Or.inl ?_)
    have h4 : x' - pt s p j z = δ j := by
      refine sep (inU h) (hδ j hj).1 ?_
      rw [(hδ j hj).2, ← h1, ← h2]; rfl
    rw [sub_eq_iff_eq_add] at h4
    rw [h4]
    simp only [pt]
    rw [next, ej]; abel
  intro x x'
  constructor
  · intro h
    obtain ⟨i, y, rfl⟩ := T.surj x
    rcases (graph_adj T hd).1 h with rfl | rfl
    · exact fwd i y
    · have := fwd (i - 1) y
      rw [sub_add_cancel] at this
      exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, h3⟩ := R.adj.1 h2
    rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact bwd hj h1 h4 h5
    · exact (bwd hj h1.symm h5 h4).symm

/-- The same for two steps `r` and `t`. -/
theorem exists_tour (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (st : Steps (cls s r) (cls s t))
    {C : SimpleGraph (A ⧸ AddSubgroup.zmultiples s)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) C) :
    ∃ p c, Tour s m d p c ∧ ∀ x x', (graph s p).Adj x x' ↔
      (circulantGraph {r, t}).Adj x x' ∧ C.Adj (cls s x) (cls s x') := by
  let U : Set A := {r, -r, t, -t}
  have sep : ∀ {x y : A}, x ∈ U → y ∈ U → cls s x = cls s y → x = y := by
    have a1 : cls s r ≠ cls s (-r) := fun h => st.left (eq_neg_iff_add_eq_zero.1 h)
    have a2 : cls s t ≠ cls s (-t) := fun h => st.right (eq_neg_iff_add_eq_zero.1 h)
    have a3 : cls s r ≠ cls s t := st.ne
    have a4 : cls s r ≠ cls s (-t) := fun h => st.ne_neg (eq_neg_iff_add_eq_zero.1 h)
    have a5 : cls s (-r) ≠ cls s t := fun h => st.ne_neg (neg_eq_iff_add_eq_zero.1 h)
    have a6 : cls s (-r) ≠ cls s (-t) := fun h => st.ne (neg_injective h)
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) h
    all_goals first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have e1 : circulantGraph U = circulantGraph {r, t} := by
    ext x x'
    have h1 : ∀ u : A, x - x' = -u ↔ x' - x = u := fun u => by rw [← neg_sub x' x, neg_inj]
    have h2 : ∀ u : A, x' - x = -u ↔ x - x' = u := fun u => by rw [← neg_sub x x', neg_inj]
    simp only [circulantGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
    tauto
  have e2 : circulantGraph (cls s '' U) = circulantGraph {cls s r, cls s t} := by
    ext x x'
    have h1 : ∀ u, x - x' = -u ↔ x' - x = u := fun u => by rw [← neg_sub x' x, neg_inj]
    have h2 : ∀ u, x' - x = -u ↔ x - x' = u := fun u => by rw [← neg_sub x x', neg_inj]
    have e : cls s '' U = {cls s r, -cls s r, cls s t, -cls s t} := by
      simp only [U, Set.image_insert_eq, Set.image_singleton]; rfl
    rw [e]
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
    tauto
  rw [← e2] at hC
  rw [← e1]
  refine exists_tour_of_sep order hd hN ?_ sep ?_ hC
  · rintro x (rfl | rfl | rfl | rfl) <;> simp [U]
  · have z1 : cls s r ≠ 0 := st.left_ne
    have z2 : cls s t ≠ 0 := st.symm.left_ne
    rintro x (rfl | rfl | rfl | rfl)
    exacts [z1, fun h => z1 (neg_eq_zero.1 h), z2, fun h => z2 (neg_eq_zero.1 h)]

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
  obtain ⟨p, c, T, G₁⟩ := exists_tour order hd hN st hC
  obtain ⟨q, c', T', G₂⟩ := exists_tour order hd hN st hC'
  refine ⟨p, c, q, c', T, T', G₁, G₂, ?_, ?_⟩
  · rw [disjoint_left] at hD ⊢
    intro x x' h h'
    exact hD _ _ ((G₁ x x').1 h).2 ((G₂ x x').1 h').2
  · ext x x'
    rw [sup_adj, G₁, G₂, ← and_or_left, ← sup_adj, hS]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [circulantGraph_adj] at h ⊢
    have h3 : ∀ {x x' : A}, x - x' ∈ ({r, t} : Set A) →
        cls s x - cls s x' ∈ ({cls s r, cls s t} : Set _) := by
      rintro x x' (h | h)
      · exact Or.inl (congrArg (cls s) h)
      · exact Or.inr (congrArg (cls s) h)
    have h4 := h.2.imp h3 h3
    refine ⟨fun h5 => ?_, h4⟩
    have z1 : cls s r ≠ 0 := st.left_ne
    have z2 : cls s t ≠ 0 := st.symm.left_ne
    rw [h5, sub_self] at h4
    rcases h4 with (h | h) | (h | h)
    exacts [z1 h.symm, z2 h.symm, z1 h.symm, z2 h.symm]

end quotient

/-- **One step gives one bundle**, if its class generates the quotient. -/
theorem exists_tour_multiples [Finite A] {s u : A} (top : AddSubgroup.zmultiples (cls s u) = ⊤) :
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
  set d := (AddSubgroup.zmultiples s).index with hd'
  have hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d := rfl
  have order : ∀ y : ℤ, y • s = 0 ↔ ((addOrderOf s : ℕ) : ℤ) ∣ y := fun y =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have twice : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples s → cls s x + cls s x ≠ 0 :=
    fun h h' => h (c0.1 h')
  have hr0 : r ∉ AddSubgroup.zmultiples s := fun h => hr (add_mem h h)
  have ht0 : t ∉ AddSubgroup.zmultiples s := fun h => ht (add_mem h h)
  have r0 : r ≠ 0 := fun h => hr0 (h ▸ zero_mem _)
  have t0 : t ≠ 0 := fun h => ht0 (h ▸ zero_mem _)
  have gen' : AddSubgroup.closure {cls s r, cls s t} = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      c0.2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h3
    exact h3
  by_cases e : cls s r = cls s t ∨ cls s r = -cls s t
  · -- `r` and `t` go round the same tour of classes
    have key : ∀ {u : A}, cls s u = cls s r ∨ cls s u = -cls s r → ∃ c, Tour s (addOrderOf s) d
        (fun i => i • u) c := by
      intro u hu
      have top : AddSubgroup.zmultiples (cls s u) = ⊤ := by
        rw [← gen', AddSubgroup.zmultiples_eq_closure (cls s u)]
        refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
        · rintro x rfl
          rcases hu with h | h <;> rw [h]
          · exact AddSubgroup.subset_closure (by simp)
          · exact neg_mem (AddSubgroup.subset_closure (by simp))
        · rw [← AddSubgroup.zmultiples_eq_closure (cls s u)]
          have hr' : cls s r ∈ AddSubgroup.zmultiples (cls s u) := by
            rcases hu with h | h
            · rw [← h]; exact AddSubgroup.mem_zmultiples _
            · rw [← neg_neg (cls s r), ← h]; exact neg_mem (AddSubgroup.mem_zmultiples _)
          rintro x (rfl | rfl)
          · exact hr'
          · rcases e with h | h
            · rw [← h]; exact hr'
            · rw [← neg_neg (cls s t), ← h]; exact neg_mem hr'
      exact exists_tour_multiples top
    obtain ⟨c, T⟩ := key (u := r) (Or.inl rfl)
    obtain ⟨c', T'⟩ := key (u := t) (e.imp Eq.symm fun h => by rw [h, neg_neg])
    have G₁ := graph_multiples r0 (by omega) T
    have G₂ := graph_multiples t0 (by omega) T'
    refine ⟨_, c, _, c', T, T', ?_, ?_⟩
    · rw [G₁, G₂, disjoint_left]
      intro x x' h h'
      rw [step_adj r0] at h
      rw [step_adj t0] at h'
      have t2 := fun h => twice ht (show cls s t + cls s t = 0 from congrArg (cls s) h)
      rcases h with rfl | rfl <;> rcases h' with h' | h'
      · exact h1 (add_left_cancel h')
      · rw [sub_eq_add_neg] at h'
        exact h2 (eq_neg_iff_add_eq_zero.1 (add_left_cancel h'))
      · rw [sub_eq_add_neg] at h'
        exact h2 (neg_eq_iff_add_eq_zero.1 (add_left_cancel h'))
      · exact h1 (sub_right_injective h')
    · rw [G₁, G₂]
      ext x y
      simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · push Not at e
    have st : Steps (cls s r) (cls s t) := ⟨twice hr, twice ht, e.1, fun h =>
      e.2 (eq_neg_iff_add_eq_zero.2 h)⟩
    obtain ⟨C, hC, hD, hS⟩ := LayerStages.exists_two_cycles st gen'
    obtain ⟨p, c, q, c', T, T', -, -, h⟩ := exists_tours_of_cycles order (by omega) hN st
      (hC false) (hC true) hD hS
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
