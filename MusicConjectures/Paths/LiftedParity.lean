module

public import MusicConjectures.Paths.LiftedBlock
public import MusicConjectures.Paths.LiftedEven

/-!
# Steps of two parities, on an odd number of classes

A map `φ` to the integers modulo 2 takes `s` to 1. Two bundles share the edges of `r` and `t` modulo
the step `s`, on an odd number `d` of classes (`LiftedOdd.lean`).

* `shift_add`: if `φ r = 1` and `φ t = 0`, the two shifts have an odd sum, since each of the `d`
  classes has one edge of `r` upwards.
* `isHamiltonDecomposableInto_of_odd_even`: one bundle with an odd number of tours, the other with
  an even shift, `d ≥ 5`. The colouring `place + height` modulo 2 of the first bundle is well
  defined, and the second tour, whose `d` steps have an even total, has a step that keeps the
  colour: it is cut there.
* **`isHamiltonDecomposableInto_of_one_even`** (group) and
  **`isHamiltonDecomposableInto_of_one_even_clock`** (note clock): two odd steps and an even one,
  one odd step of index `d ≥ 5` whose multiples hold neither of the two others.

* **`isHamiltonDecomposableInto_of_three_odd`** and its note-clock form: three odd steps, one of
  index `d ≥ 7` whose multiples hold neither of the two others. Both bundles have an odd number of
  tours, and the joins are those of an odd number of notes (`LiftedPlans.lean`).

These are cases of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119; the proofs
are ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- A sum over the classes modulo `s` does not depend on the tour that lists them. -/
theorem sum_classes {M : Type*} [AddCommMonoid M] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : 0 < d) (F : A → M) (hF : ∀ x (z : ℤ), F (x + z • s) = F x) :
    ∑ i ∈ Finset.range d, F (p i) = ∑ i ∈ Finset.range d, F (q i) := by
  have key : ∀ {p q : ℤ → A} {c c' : ℤ}, Tour s m d p c → Tour s m d q c' →
      ∀ i : ℕ, ∃ j < d, ∃ z : ℤ, p i = q (j : ℕ) + z • s := by
    intro p q c c' T T' i
    obtain ⟨j, y, h⟩ := T'.surj (p i)
    have h1 := Int.emod_nonneg j (show (d : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos j (show (0 : ℤ) < d by omega)
    refine ⟨(j % d).toNat, by omega, y + j / d * c', ?_⟩
    rw [h, T'.pt_mod hd j y]; rfl
  choose e he z hz using key T T'
  refine Finset.sum_bij (fun i _ => e i) (fun i _ => Finset.mem_range.2 (he i)) ?_ ?_ ?_
  · intro i hi i' hi' h
    rw [Finset.mem_range] at hi hi'
    have h1 : pt s p i 0 = pt s p i' (z i - z i') := by
      simp only [pt, zero_smul, add_zero]
      rw [hz i, hz i', h, sub_smul]; abel
    have := small (T.inj h1) (by omega) (by omega)
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨i, hi, w, hw⟩ := key T' T j
    refine ⟨i, Finset.mem_range.2 hi, ?_⟩
    have h1 : pt s q j 0 = pt s q (e i) (z i + w) := by
      simp only [pt, zero_smul, add_zero]
      rw [hw, hz i, add_smul, add_assoc]
    have h2 := he i
    have := small (T'.inj h1) (by omega) (by omega)
    omega
  · intro i _
    rw [hz i, hF]

/-- The change of `φ` round a tour. -/
theorem sum_steps (T : Tour s m d p c) (φ : A →+ ZMod 2) (hs : φ s = 1) :
    ∑ i ∈ Finset.range d, φ (p ((i : ℤ) + 1) - p i) = c := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, φ (p ((i : ℤ) + 1) - p i) = φ (p n) - φ (p 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, map_sub]; push_cast; ring
  have h1 := T.shift 0
  rw [zero_add] at h1
  rw [h, h1, map_add, map_zsmul, hs, zsmul_eq_mul, mul_one]; ring

open Classical in
/-- The parity of the shift counts the classes with an edge of `r` upwards. -/
theorem sum_up (T : Tour s m d p c) (hd : 3 ≤ d) {r t : A} (φ : A →+ ZMod 2) (hs : φ s = 1)
    (hr : φ r = 1) (ht : φ t = 0) (r2 : r + r ≠ 0) (le : graph s p ≤ circulantGraph {r, t}) :
    ∑ i ∈ Finset.range d, (if (graph s p).Adj (p i) (p i + r) then (1 : ZMod 2) else 0) = c := by
  have p0 : ∀ i : ℤ, pt s p i 0 = p i := fun i => by simp [pt]
  let u : ℤ → ZMod 2 := fun i => if p (i + 1) - p i = r then 1 else 0
  let v : ℤ → ZMod 2 := fun i => if p (i + 1) - p i = -r then 1 else 0
  have step : ∀ i : ℤ, φ (p (i + 1) - p i) = u i + v i := by
    intro i
    have h := le ((graph_adj T hd (i := i) (y := 0)).2 (Or.inl rfl))
    rw [p0, p0] at h
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have e1 : r ≠ -r := fun h => r2 (by nth_rw 1 [h]; simp)
    have e2 : t ≠ r := fun h => by rw [h, hr] at ht; exact one_ne_zero ht
    have e3 : t ≠ -r := fun h => by
      rw [h, map_neg, hr] at ht; exact absurd ht (by decide)
    simp only [u, v]
    rcases h.2 with (h | h) | (h | h)
    · rw [← neg_sub, h, ite_eq_right e1.symm, ite_eq_left rfl, map_neg, hr]; decide
    · rw [← neg_sub, h, ite_eq_right (fun h' => e3 (by rw [← h', neg_neg])),
        ite_eq_right (fun h' => e2 (neg_injective h')), map_neg, ht]; decide
    · rw [h, ite_eq_left rfl, ite_eq_right e1, hr]; decide
    · rw [h, ite_eq_right e2, ite_eq_right e3, ht]; decide
  have adj : ∀ i : ℤ, (if (graph s p).Adj (p i) (p i + r) then (1 : ZMod 2) else 0) =
      u i + v (i - 1) := by
    intro i
    have h : (graph s p).Adj (p i) (p i + r) ↔ p (i + 1) - p i = r ∨ p (i - 1 + 1) - p (i - 1) = -r
        := by
      have := graph_adj T hd (i := i) (y := 0) (w := p i + r)
      rw [p0, p0, p0] at this
      rw [this, sub_add_cancel, sub_eq_iff_eq_add', eq_comm, sub_eq_iff_eq_add', eq_comm (a := p i)]
      refine or_congr Iff.rfl ?_
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]
    have no : ¬ (p (i + 1) - p i = r ∧ p (i - 1 + 1) - p (i - 1) = -r) := by
      rintro ⟨h1, h2⟩
      rw [sub_add_cancel] at h2
      refine T.pt_ne hd (i - 1) 0 0 (k := 2) (by omega) (by omega) (by omega) ?_
      rw [show i - 1 + 2 = i + 1 by ring, p0, p0, sub_eq_iff_eq_add.1 h1]
      rw [← neg_sub, neg_inj] at h2
      rw [← h2]; abel
    simp only [u, v, h]
    clear h
    generalize p (i - 1 + 1) - p (i - 1) = w at no ⊢
    by_cases h1 : p (i + 1) - p i = r <;> by_cases h2 : w = -r
    · exact absurd ⟨h1, h2⟩ no
    all_goals simp [h1, h2]
  have turn : ∑ i ∈ Finset.range d, v ((i : ℤ) - 1) = ∑ i ∈ Finset.range d, v i := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by push_cast; rw [add_sub_cancel_right]
    · have h1 := T.shift (-1)
      have h2 := T.shift 0
      push_cast at h1 h2 ⊢
      rw [show (-1 : ℤ) + (n + 1) = n by ring] at h1
      simp only [v]
      rw [show (n : ℤ) + 1 = 0 + (n + 1) by ring, h2, h1]
      simp
  rw [← sum_steps T φ hs, Finset.sum_congr rfl fun i _ => adj (i : ℕ), Finset.sum_add_distrib, turn,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (step i).symm

/-- **The two shifts have an odd sum.** -/
theorem shift_add (T : Tour s m d p c) (T' : Tour s m d q c') (hd : d % 2 = 1) (hd3 : 3 ≤ d)
    {r t : A} (φ : A →+ ZMod 2) (hs : φ s = 1) (hr : φ r = 1) (ht : φ t = 0) (r2 : r + r ≠ 0)
    (D : Disjoint (graph s p) (graph s q)) (hG : graph s p ⊔ graph s q = circulantGraph {r, t}) :
    (c + c') % 2 = 1 := by
  classical
  have h1 := sum_up T hd3 φ hs hr ht r2 (hG ▸ le_sup_left)
  have h2 := sum_up T' hd3 φ hs hr ht r2 (hG ▸ le_sup_right)
  have inv : ∀ x (z : ℤ), (graph s q).Adj (x + z • s) (x + z • s + r) ↔
      (graph s q).Adj x (x + r) := by
    intro x z
    obtain ⟨i, y, rfl⟩ := T'.surj x
    have e : pt s q i y + z • s = pt s q i (y + z) := by simp only [pt, add_smul]; abel
    rw [e, graph_adj T' hd3, graph_adj T' hd3]
    simp only [pt, add_smul]
    constructor <;> rintro (h | h)
    · exact Or.inl (add_right_cancel (b := z • s) (by
        rw [add_right_comm, add_assoc _ (y • s), h]; abel))
    · exact Or.inr (add_right_cancel (b := z • s) (by
        rw [add_right_comm, add_assoc _ (y • s), h]; abel))
    · exact Or.inl (by rw [← add_assoc, add_right_comm, h]; abel)
    · exact Or.inr (by rw [← add_assoc, add_right_comm, h]; abel)
  rw [← sum_classes T T' (by omega) (fun x => if (graph s q).Adj x (x + r) then (1 : ZMod 2) else 0)
    (fun x z => by simp only [inv x z])] at h2
  have h3 : ((c + c' : ℤ) : ZMod 2) = (d : ℤ) := by
    rw [Int.cast_add, ← h1, ← h2, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun i _ => ?_]
    · simp
    have h4 : (graph s p ⊔ graph s q).Adj (p i) (p i + r) := by
      rw [hG, circulantGraph_adj]
      refine ⟨fun h => r2 ?_, Or.inr (by simp)⟩
      rw [left_eq_add] at h
      rw [h, add_zero]
    by_cases h5 : (graph s p).Adj (p i) (p i + r)
    · rw [ite_eq_left h5, ite_eq_right (disjoint_left.1 D _ _ h5), add_zero]
    · rw [ite_eq_right h5, ite_eq_left (h4.resolve_left h5), zero_add]
  have := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 h3
  push_cast at this
  omega

/-- **An odd number of tours and an even shift.** -/
theorem isHamiltonDecomposableInto_of_odd_even [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 1) (hd5 : 5 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (hc : c % 2 = 1) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  by_cases g1 : Int.gcd c m = 1
  · exact of_whole T T' (by omega) (by omega) g1 D hG
  obtain ⟨k, hk, hg⟩ : ∃ k, 1 ≤ k ∧ Int.gcd c m = 2 * k + 1 := by
    have h1 : Int.gcd c m % 2 = 1 := by
      by_contra h
      have : (2 : ℤ) ∣ c := (Int.natCast_dvd_natCast.2 (show 2 ∣ Int.gcd c m by omega)).trans
        (Int.gcd_dvd_left c m)
      omega
    exact ⟨Int.gcd c m / 2, by omega, by omega⟩
  choose τ η hτ using fun i => T.surj (q i)
  -- the colour does not depend on the name of a place
  have col : ∀ {i y i' y' : ℤ}, pt s p i y = pt s p i' y' → (i + y) % 2 = (i' + y') % 2 := by
    intro i y i' y' h
    obtain ⟨n, hn⟩ := T.inj h
    rw [show i = i' + n * d by linarith, T.pt_shift] at h
    have h1 := h2m.trans (T.pt_eq.1 h)
    have h2 : (n * c) % 2 = n % 2 := by rw [Int.mul_emod, hc]; simp
    have h3 : (n * d) % 2 = n % 2 := by
      rw [Int.mul_emod, show (d : ℤ) % 2 = 1 by omega]; simp
    have h5 : i = i' + n * d := by linarith
    omega
  -- a step that keeps the colour
  obtain ⟨i, hi⟩ : ∃ i : ℤ, (τ (i + 1) + η (i + 1)) % 2 = (τ i + η i) % 2 := by
    by_contra h
    push Not at h
    have h1 : ∀ n : ℕ, (τ n + η n) % 2 = (τ 0 + η 0 + n) % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := h n; push_cast; omega
    have h2 := T'.shift 0
    rw [zero_add, hτ d, hτ 0] at h2
    have h3 : pt s p (τ d) (η d) = pt s p (τ 0) (η 0 + c') := by
      rw [h2]; simp only [pt, add_smul]; abel
    have := col h3
    have := h1 d
    omega
  -- the second tour starts after it
  have go : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ (Y : ℕ) (n : ℤ), 3 ≤ Y → Y < d →
      ε * (τ i - τ (i + 1)) = Y + n * d →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
    intro ε hε Y n Y3 Yd hY
    obtain ⟨T₁, G₁⟩ := T.read hε (τ (i + 1)) (η (i + 1))
    have G₂ := graph_move (s := s) (p := q) (i + 1)
    have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have ec : (ε * c) % 2 = 1 := by rcases hε with rfl | rfl <;> omega
    have enc : (n * (ε * c)) % 2 = n % 2 := by rw [Int.mul_emod, ec]; simp
    have end' : (n * d) % 2 = n % 2 := by
      rw [Int.mul_emod, show (d : ℤ) % 2 = 1 by omega]; simp
    have eY : (ε * (τ i - τ (i + 1))) % 2 = (τ i - τ (i + 1)) % 2 := by
      rcases hε with rfl | rfl <;> omega
    refine isHamiltonDecomposableInto_of_block T₁ (T'.move (i + 1)) hd hd5 hm (by omega) hk
      (by rw [gcd_sign hε]; exact hg) hc' (by rw [G₁, G₂]; exact D) (by rw [G₁, G₂]; exact hG)
      (Y := Y) (b := η i - η (i + 1) + n * (ε * c) + c') Y3 Yd (fun y => ?_) (fun y => ?_)
      (by omega)
    · have h1 := hτ (i + 1)
      simp only [pt, Nat.cast_zero, mul_zero, zero_add] at h1 ⊢
      rw [h1]
    · have e : τ i = ε * Y + τ (i + 1) + (ε * n) * d := by
        linear_combination ε * hY - (τ i - τ (i + 1)) * ε2
      have h1 := T'.shift i
      have h2 := hτ i
      rw [e, T.pt_shift] at h2
      rw [pt, show ((d - 1 : ℕ) : ℤ) + (i + 1) = i + d by omega, h1, h2]
      simp only [pt]; module
  have ne : ¬ (d : ℤ) ∣ τ i - τ (i + 1) := by
    rintro ⟨n, hn⟩
    have h1 := hτ i
    rw [show τ i = τ (i + 1) + n * d by linarith, T.pt_shift] at h1
    have h3 : pt s q (i + 1) (η i + n * c - η (i + 1)) = pt s q i 0 := by
      rw [show pt s q i 0 = q i by simp [pt], h1, pt, hτ (i + 1)]; simp only [pt]; module
    have := small (T'.inj h3) (by omega) (by omega)
    omega
  have r0 := Int.emod_nonneg (τ i - τ (i + 1)) (show (d : ℤ) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (τ i - τ (i + 1)) (show (0 : ℤ) < d by omega)
  have r2 : (τ i - τ (i + 1)) % d ≠ 0 := fun h => ne (Int.dvd_of_emod_eq_zero h)
  have r3 := Int.emod_add_mul_ediv (τ i - τ (i + 1)) d
  set x := (τ i - τ (i + 1)) % (d : ℤ)
  set n := (τ i - τ (i + 1)) / (d : ℤ)
  by_cases h : 3 ≤ x
  · exact go 1 (Or.inl rfl) x.toNat n (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg r0]; linarith)
  · exact go (-1) (Or.inr rfl) (d - x).toNat (-n - 1) (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg (by omega)]; linarith)

/-- **Two odd steps and an even one.** -/
theorem isHamiltonDecomposableInto_of_one_even [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (hs : φ s = 1) (hr : φ r = 1)
    (ht : φ t = 0) (hd : (AddSubgroup.zmultiples s).index % 2 = 1)
    (h5 : 5 ≤ (AddSubgroup.zmultiples s).index) (s2 : s + s ≠ 0)
    (hr' : r ∉ AddSubgroup.zmultiples s) (ht' : t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3
    := by
  have hm : addOrderOf s % 2 = 0 := by
    have h := congrArg φ (addOrderOf_nsmul_eq_zero s)
    rw [map_nsmul, hs, map_zero, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
    exact Nat.mod_eq_zero_of_dvd h
  have h4 : 4 ≤ addOrderOf s := by
    have h5 : addOrderOf s ≠ 2 := fun h => s2 (by
      rw [← two_nsmul, ← h]; exact addOrderOf_nsmul_eq_zero s)
    have := addOrderOf_pos s
    omega
  have hrr : r + r ∉ AddSubgroup.zmultiples s := fun h => hr' (add_self_mem hd h)
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hrr
    (fun h => ht' (add_self_mem hd h)) h1 h2
  have h3 := shift_add T T' hd (by omega) φ hs hr ht (fun h => hrr (h ▸ zero_mem _)) D hG
  rcases Int.emod_two_eq_zero_or_one c with h | h
  · exact isHamiltonDecomposableInto_of_odd_even T' T hd h5 hm h4 (by omega) h D.symm
      (by rw [sup_comm (graph s q), hG, circulantGraph_split])
  · exact isHamiltonDecomposableInto_of_odd_even T T' hd h5 hm h4 h (by omega) D
      (by rw [hG, circulantGraph_split])

/-- The shift of a tour whose steps `r` and `t` are odd, on an odd number of classes. -/
theorem shift_odd (T : Tour s m d p c) (hd : d % 2 = 1) (hd3 : 3 ≤ d) {r t : A} (φ : A →+ ZMod 2)
    (hs : φ s = 1) (hr : φ r = 1) (ht : φ t = 1) (le : graph s p ≤ circulantGraph {r, t}) :
    c % 2 = 1 := by
  have h1 := sum_steps T φ hs
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun i _ => ?_] at h1
  · have h2 : ((d : ℤ) : ZMod 2) = (c : ℤ) := by rw [← h1]; simp
    have := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 h2
    push_cast at this
    omega
  have h := le ((graph_adj T hd3 (i := i) (y := 0)).2 (Or.inl rfl))
  simp only [pt, zero_smul, add_zero, circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  rcases h.2 with (h | h) | (h | h)
  · rw [← neg_sub, h, map_neg, hr]; decide
  · rw [← neg_sub, h, map_neg, ht]; decide
  · rw [h, hr]
  · rw [h, ht]

/-- **Three odd steps.** -/
theorem isHamiltonDecomposableInto_of_three_odd [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (hs : φ s = 1) (hr : φ r = 1)
    (ht : φ t = 1) (hd : (AddSubgroup.zmultiples s).index % 2 = 1)
    (h7 : 7 ≤ (AddSubgroup.zmultiples s).index) (s2 : s + s ≠ 0)
    (hr' : r ∉ AddSubgroup.zmultiples s) (ht' : t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3
    := by
  have hm : addOrderOf s % 2 = 0 := by
    have h := congrArg φ (addOrderOf_nsmul_eq_zero s)
    rw [map_nsmul, hs, map_zero, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
    exact Nat.mod_eq_zero_of_dvd h
  have h4 : 4 ≤ addOrderOf s := by
    have h5 : addOrderOf s ≠ 2 := fun h => s2 (by
      rw [← two_nsmul, ← h]; exact addOrderOf_nsmul_eq_zero s)
    have := addOrderOf_pos s
    omega
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega)
    (fun h => hr' (add_self_mem hd h)) (fun h => ht' (add_self_mem hd h)) h1 h2
  have odd : ∀ c : ℤ, c % 2 = 1 → Int.gcd c (addOrderOf s) % 2 = 1 := by
    intro c hc
    by_contra h
    have : (2 : ℤ) ∣ c := (Int.natCast_dvd_natCast.2
      (show 2 ∣ Int.gcd c (addOrderOf s) by omega)).trans (Int.gcd_dvd_left c _)
    omega
  exact isHamiltonDecomposableInto_of_odd_tours T T' hd h7 (by omega)
    (odd c (shift_odd T hd (by omega) φ hs hr ht (hG ▸ le_sup_left)))
    (odd c' (shift_odd T' hd (by omega) φ hs hr ht (hG ▸ le_sup_right))) D
    (by rw [hG, circulantGraph_split])

end LiftedTours

namespace LayerStages

open SimpleGraph

/-- **Two odd steps and an even one**, on a note clock with an even number of notes. The odd step
`s` makes five tours or more, and neither of the two others stays in one of them. -/
theorem isHamiltonDecomposableInto_of_one_even_clock {n s r t : ℕ} (hn : n % 2 = 0)
    (os : s % 2 = 1) (or : r % 2 = 1) (et : t % 2 = 0) (ht : 0 < t) (hs' : 2 * s < n)
    (hr' : 2 * r < n) (ht' : 2 * t < n) (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1)
    (h5 : 5 ≤ Nat.gcd s n) (dr : ¬ Nat.gcd s n ∣ r) (dt : ¬ Nat.gcd s n ∣ t) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have nz : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := fun k h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff k n).1 h)) (by omega)
  have hidx := index_zmultiples_natCast (a := s) (N := n) (by omega)
  let φ : ZMod n →+ ZMod 2 := (ZMod.castHom (Nat.dvd_of_mod_eq_zero hn) (ZMod 2)).toAddMonoidHom
  have φv : ∀ x : ℕ, φ (x : ZMod n) = (x : ZMod 2) := fun x =>
    map_natCast (ZMod.castHom (Nat.dvd_of_mod_eq_zero hn) (ZMod 2)) x
  have φ1 : ∀ x : ℕ, x % 2 = 1 → φ (x : ZMod n) = 1 := fun x hx => by
    rw [φv, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']; exact hx
  refine LiftedTours.isHamiltonDecomposableInto_of_one_even (closure_natCast_three hg) φ (φ1 s os)
    (φ1 r or) ?_ ?_ (by rw [hidx]; exact h5) ?_ (natCast_notMem_zmultiples dr)
    (natCast_notMem_zmultiples dt) (fun h => ?_) ?_
  · rw [φv, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero et
  · rw [hidx]
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 os).of_dvd_nat (Nat.gcd_dvd_left s n))
  · have := nz (s + s) (by omega) (by omega)
    rwa [Nat.cast_add] at this
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have := nz (r + t) (by omega) (by omega)
    rwa [Nat.cast_add] at this

/-- **Three odd steps**, on a note clock with an even number of notes. The step `s` makes seven
tours or more, and neither of the two others stays in one of them. -/
theorem isHamiltonDecomposableInto_of_three_odd_clock {n s r t : ℕ} (hn : n % 2 = 0)
    (os : s % 2 = 1) (or : r % 2 = 1) (ot : t % 2 = 1) (hs' : 2 * s < n) (hr' : 2 * r < n)
    (ht' : 2 * t < n) (hrt : r ≠ t) (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1)
    (h7 : 7 ≤ Nat.gcd s n) (dr : ¬ Nat.gcd s n ∣ r) (dt : ¬ Nat.gcd s n ∣ t) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have nz : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := fun k h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff k n).1 h)) (by omega)
  have hidx := index_zmultiples_natCast (a := s) (N := n) (by omega)
  let φ : ZMod n →+ ZMod 2 := (ZMod.castHom (Nat.dvd_of_mod_eq_zero hn) (ZMod 2)).toAddMonoidHom
  have φ1 : ∀ x : ℕ, x % 2 = 1 → φ (x : ZMod n) = 1 := fun x hx => by
    rw [show φ (x : ZMod n) = (x : ZMod 2) from
      map_natCast (ZMod.castHom (Nat.dvd_of_mod_eq_zero hn) (ZMod 2)) x, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff']
    exact hx
  refine LiftedTours.isHamiltonDecomposableInto_of_three_odd (closure_natCast_three hg) φ (φ1 s os)
    (φ1 r or) (φ1 t ot) ?_ (by rw [hidx]; exact h7) ?_ (natCast_notMem_zmultiples dr)
    (natCast_notMem_zmultiples dt) (fun h => hrt ?_) ?_
  · rw [hidx]
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 os).of_dvd_nat (Nat.gcd_dvd_left s n))
  · have := nz (s + s) (by omega) (by omega)
    rwa [Nat.cast_add] at this
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · have := nz (r + t) (by omega) (by omega)
    rwa [Nat.cast_add] at this

end LayerStages
