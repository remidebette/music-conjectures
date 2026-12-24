module

public import MusicConjectures.Paths.LiftedSameClassAll

/-!
# Small index: one bundle that is a single tour

Three steps `s`, `r`, `t` that generate a finite commutative group. If the edges of `r` and `t` are
two bundles of tours modulo `s`, and the shift of one of them generates the multiples of `s`, that
bundle is one Hamilton cycle, and the other splits with `s` into two (`LiftedTours.of_whole`). This
asks nothing of the index but that it is 3 or more, so it reaches the small indices, where
there is no room for exchanges.

* `exists_tour_of_steps`: a tour given by the step taken from each class.
* **`isHamiltonDecomposableInto_of_whole_same_class`**: `r - t` is a multiple of `s`, of index `d`.
  The first tour takes `t` from `j` classes and `r` from the others, so its shift is
  `(d - j) r + j t`. `..._of_whole_opposite_class`: the same if `r + t` is a multiple of `s`.
* **`isHamiltonDecomposableInto_of_whole_square`**: `2 r` and `2 t` are multiples of `s`, but `r`,
  `t` and `r + t` are not, so the index is 4. The two tours go round the four classes the same way,
  and the second takes the opposite of each step of the first. The shift is `2 r + 2 t`,
  `2 r - 2 t`, `2 r` or `2 t`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A} {d : ℕ} {c : ℤ}

/-- **A tour given by the step taken from each class.** `P` lists its first places. -/
theorem exists_tour_of_steps {σ : A ⧸ AddSubgroup.zmultiples s → A} {P : ℕ → A} (hd : 3 ≤ d)
    (P0 : P 0 = 0) (Ps : ∀ n < d, P (n + 1) = P n + σ (cls s (P n))) (Pd : P d = c • s)
    (surj : ∀ x, ∃ n < d, cls s x = cls s (P n))
    (inj : ∀ n < d, ∀ n' < d, cls s (P n) = cls s (P n') → n = n') :
    ∃ p, Tour s (addOrderOf s) d p c ∧
      ∀ x w, (graph s p).Adj x w ↔ w = x + σ (cls s x) ∨ x = w + σ (cls s w) := by
  have d0 : (d : ℤ) ≠ 0 := by omega
  have more : ∀ (x : A) (y : ℤ), cls s (x + y • s) = cls s x := fun x y => (cls_eq.2 ⟨y, rfl⟩).symm
  let p : ℤ → A := fun i => P (i % d).toNat + (i / d * c) • s
  have low : ∀ i : ℤ, (i % d).toNat < d ∧ ((i % d).toNat : ℤ) = i % d := fun i => by
    have := Int.emod_nonneg i d0
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
    omega
  have pc : ∀ i, cls s (p i) = cls s (P (i % d).toNat) := fun i => more _ _
  have T : Tour s (addOrderOf s) d p c := by
    refine tour_of_classes (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) (fun i => ?_)
      (fun x => ?_) fun i i' h => ?_
    · simp only [p, Int.add_emod_right]
      rw [show i + (d : ℤ) = i + 1 * d by ring, Int.add_mul_ediv_right _ _ d0]
      module
    · obtain ⟨n, hn, h⟩ := surj x
      refine ⟨n, ?_⟩
      have h1 : cls s x = cls s (p n) := by
        rw [h, pc, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      obtain ⟨z, hz⟩ := cls_eq.1 h1.symm
      exact ⟨z, by simp only; rw [hz]; abel⟩
    · obtain ⟨z, hz⟩ := h
      have h1 : cls s (p i') = cls s (p i) := cls_eq.2 ⟨z, by simp only at hz; rw [hz]; abel⟩
      rw [pc, pc] at h1
      have h2 := inj _ (low i').1 _ (low i).1 h1
      have h3 := (low i).2; have h4 := (low i').2
      exact Int.ModEq.dvd (show i' % d = i % d by omega)
  refine ⟨p, T, graph_adj_iff T hd (f := fun x => x + σ (cls s x)) (fun x y => ?_) fun i => ?_⟩
  · rw [more]; abel
  · rw [pc]
    have h1 := low i
    have h2 := Int.emod_add_mul_ediv i d
    have h3 := Ps _ h1.1
    by_cases h : (i % d).toNat + 1 = d
    · have e1 : i + 1 = 0 + (i / d + 1) * d := by
        have : i % d + 1 = d := by omega
        linarith
      have e2 : (i + 1) % d = 0 := by rw [e1, Int.add_mul_emod_self_right]; simp
      have e3 : (i + 1) / d = i / d + 1 := by rw [e1, Int.add_mul_ediv_right _ _ d0]; simp
      rw [h, Pd] at h3
      simp only [p]
      rw [e2, e3, Int.toNat_zero, P0, add_right_comm, ← h3]
      module
    · have e1 : i + 1 = (i % d + 1) + i / d * d := by linarith
      have e2 : (i + 1) % d = i % d + 1 := by
        rw [e1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have e3 : (i + 1) / d = i / d := by
        rw [e1, Int.add_mul_ediv_right _ _ d0, Int.ediv_eq_zero_of_lt (by omega) (by omega),
          zero_add]
      simp only [p]
      rw [e2, e3, show (i % d + 1).toNat = (i % d).toNat + 1 by omega, h3]
      abel

/-- **Two steps in the same class, any index from 3 on.** The first tour takes `t` from `j` classes;
its shift is prime to the order of `s`. -/
theorem isHamiltonDecomposableInto_of_whole_same_class [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (d3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r - t ∈ AddSubgroup.zmultiples s) {j : ℕ} (hj : j ≤ (AddSubgroup.zmultiples s).index)
    (hc : ((AddSubgroup.zmultiples s).index - j) • r + j • t = c • s)
    (g : Int.gcd c (addOrderOf s) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  classical
  obtain ⟨c₁, c₂, T, -, -, -⟩ := exists_same_class_tours gen d3 r2 t2 h1 h2 same
  obtain ⟨z, hz⟩ := same
  simp only at hz
  set d := (AddSubgroup.zmultiples s).index
  have ct : cls s t = cls s r := cls_eq.2 ⟨z, by rw [hz]; abel⟩
  have sm : ∀ n : ℕ, cls s (n • r) = n • cls s r := fun n => rfl
  have inj : ∀ n < d, ∀ n' < d, n • cls s r = n' • cls s r → n = n' := by
    intro n hn n' hn' h
    rw [← sm, ← sm] at h
    obtain ⟨y, hy⟩ := cls_eq.1 h
    have h3 := T.inj (i := n') (y := 0) (i' := n) (y' := y) (by
      simp only [pt, natCast_zsmul, hy]; module)
    have := small h3 (by omega) (by omega)
    omega
  have surj : ∀ x, ∃ n < d, cls s x = n • cls s r := by
    intro x
    obtain ⟨i, y, rfl⟩ := T.surj x
    have h3 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
    have h4 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
    refine ⟨(i % d).toNat, by omega, ?_⟩
    rw [T.pt_mod (by omega), ← sm]
    exact (cls_eq.2 ⟨_, by simp only [pt, natCast_zsmul]; rfl⟩).symm
  -- the step of each tour from each class
  let J : A ⧸ AddSubgroup.zmultiples s → Prop := fun X => ∃ n < j, X = n • cls s r
  let σ : A ⧸ AddSubgroup.zmultiples s → A := fun X => if J X then t else r
  let τ : A ⧸ AddSubgroup.zmultiples s → A := fun X => if J X then r else t
  have hJ : ∀ n < d, J (n • cls s r) ↔ n < j := fun n hn =>
    ⟨fun ⟨n', h3, h4⟩ => by rwa [inj n hn n' (by omega) h4], fun h => ⟨n, h, rfl⟩⟩
  let P : ℕ → A := fun n => (n - j) • r + min n j • t
  let Q : ℕ → A := fun n => min n j • r + (n - j) • t
  have cP : ∀ n, cls s (P n) = n • cls s r := fun n => by
    change (n - j) • cls s r + min n j • cls s t = _
    rw [ct, ← add_smul]; congr 1; omega
  have cQ : ∀ n, cls s (Q n) = n • cls s r := fun n => by
    change min n j • cls s r + (n - j) • cls s t = _
    rw [ct, ← add_smul]; congr 1; omega
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ, Q d = c' • s := by
    have e : cls s (Q d) = cls s 0 := by
      have h3 := T.shift 0
      simp only [zero_add, zero_smul, natCast_zsmul] at h3
      rw [cQ, ← sm]
      exact (cls_eq.2 ⟨c₁, by rw [h3, zero_add]⟩).symm
    obtain ⟨y, hy⟩ := cls_eq.1 e.symm
    exact ⟨y, by rw [hy, zero_add]⟩
  obtain ⟨p, T₁, G₁⟩ := exists_tour_of_steps (σ := σ) (P := P) d3 (by simp [P]) (fun n hn => by
      rw [cP]
      by_cases h : n < j
      · simp only [σ, ite_eq_left ((hJ n hn).2 h), P]
        rw [show n + 1 - j = 0 by omega, show n - j = 0 by omega,
          show min (n + 1) j = n + 1 by omega, show min n j = n by omega, succ_nsmul,
          zero_smul, zero_add, zero_add]
      · simp only [σ, ite_eq_right (mt (hJ n hn).1 h), P]
        rw [show n + 1 - j = n - j + 1 by omega, show min (n + 1) j = j by omega,
          show min n j = j by omega, succ_nsmul]
        abel) (by simp only [P]; rw [min_eq_right hj]; exact hc)
    (fun x => by simpa only [cP] using surj x) (by simpa only [cP] using inj)
  obtain ⟨q, T₂, G₂⟩ := exists_tour_of_steps (σ := τ) (P := Q) d3 (by simp [Q]) (fun n hn => by
      rw [cQ]
      by_cases h : n < j
      · simp only [τ, ite_eq_left ((hJ n hn).2 h), Q]
        rw [show n + 1 - j = 0 by omega, show n - j = 0 by omega,
          show min (n + 1) j = n + 1 by omega, show min n j = n by omega, succ_nsmul,
          zero_smul, add_zero, add_zero]
      · simp only [τ, ite_eq_right (mt (hJ n hn).1 h), Q]
        rw [show n + 1 - j = n - j + 1 by omega, show min (n + 1) j = j by omega,
          show min n j = j by omega, succ_nsmul]
        abel) hc' (fun x => by simpa only [cQ] using surj x) (by simpa only [cQ] using inj)
  obtain ⟨D, hG⟩ := shared_steps (s := s) r2 t2 h1 h2 (f := fun x => x + σ (cls s x))
    (g := fun x => x + τ (cls s x)) (fun x => by
      by_cases h : J (cls s x)
      · exact Or.inr ⟨by simp only [σ, ite_eq_left h], by simp only [τ, ite_eq_left h]⟩
      · exact Or.inl ⟨by simp only [σ, ite_eq_right h], by simp only [τ, ite_eq_right h]⟩) G₁ G₂
  exact of_whole T₁ T₂ d3 m3 g D hG

/-- The same when `r + t` is a multiple of `s`: the first tour takes `-t` from `j` classes. -/
theorem isHamiltonDecomposableInto_of_whole_opposite_class [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (d3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r + t ∈ AddSubgroup.zmultiples s) {j : ℕ} (hj : j ≤ (AddSubgroup.zmultiples s).index)
    (hc : ((AddSubgroup.zmultiples s).index - j) • r - j • t = c • s)
    (g : Int.gcd c (addOrderOf s) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  rw [circulantGraph_neg_right]
  exact isHamiltonDecomposableInto_of_whole_same_class ((closure_neg_right s r t).trans gen) d3 m3
    r2 (fun h => t2 (by rw [← neg_eq_zero, neg_add, h])) (fun h => h2 (by rw [h]; abel))
    (fun h => h1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)) (by rwa [sub_neg_eq_add]) hj
    (by rw [smul_neg, ← sub_eq_add_neg, hc]) g

/-- **Two tours with opposite steps**: from each place one takes the step `σ` and the other
`-σ`. The steps `σ` never repeat, and every edge of `r` or of `t` is used. -/
theorem opposite_steps {σ : A ⧸ AddSubgroup.zmultiples s → A} (r0 : r ≠ 0) (t0 : t ≠ 0)
    (val : ∀ x, σ (cls s x) = r ∨ σ (cls s x) = -r ∨ σ (cls s x) = t ∨ σ (cls s x) = -t)
    (two : ∀ x, σ (cls s x) + σ (cls s x) ≠ 0)
    (turn : ∀ x, σ (cls s (x + σ (cls s x))) ≠ σ (cls s x))
    (cover : ∀ x, ∀ u, u = r ∨ u = t → σ (cls s x) = u ∨ σ (cls s x) = -u ∨
      σ (cls s (x + u)) = u ∨ σ (cls s (x + u)) = -u) {G₁ G₂ : SimpleGraph A}
    (a₁ : ∀ x w, G₁.Adj x w ↔ w = x + σ (cls s x) ∨ x = w + σ (cls s w))
    (a₂ : ∀ x w, G₂.Adj x w ↔ w = x - σ (cls s x) ∨ x = w - σ (cls s w)) :
    Disjoint G₁ G₂ ∧ G₁ ⊔ G₂ ⊔ circulantGraph {s} = circulantGraph {s, r, t} := by
  constructor
  · rw [disjoint_left]
    intro x w h h'
    rw [a₁] at h
    rw [a₂] at h'
    have same : ∀ x w, w = x + σ (cls s x) → x ≠ w - σ (cls s w) := fun x w h h' =>
      turn x (by
        rw [← h]
        rw [eq_sub_iff_add_eq] at h'
        exact add_left_cancel (h'.trans h))
    have once : ∀ x, x + σ (cls s x) ≠ x - σ (cls s x) := fun x h => two x (by
      rw [eq_sub_iff_add_eq, add_assoc] at h
      exact add_eq_left.1 h)
    rcases h with h | h <;> rcases h' with h' | h'
    exacts [once x (h.symm.trans h'), same x w h h', same w x h h', once w (h.symm.trans h')]
  · rw [circulantGraph_split]
    congr 1
    ext x w
    have e' : (circulantGraph {r, t}).Adj x w ↔
        (circulantGraph {r}).Adj x w ∨ (circulantGraph {t}).Adj x w := by
      simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e', step_adj r0, step_adj t0, sup_adj, a₁, a₂]
    constructor
    · have key : ∀ x w, w = x + σ (cls s x) ∨ w = x - σ (cls s x) →
          (w = x + r ∨ w = x - r) ∨ (w = x + t ∨ w = x - t) := by
        intro x w h
        rcases val x with e | e | e | e <;> rw [e] at h
        · exact Or.inl h
        · rw [sub_neg_eq_add, ← sub_eq_add_neg] at h; exact Or.inl h.symm
        · exact Or.inr h
        · rw [sub_neg_eq_add, ← sub_eq_add_neg] at h; exact Or.inr h.symm
      have back : ∀ u : A, (x = w + u ∨ x = w - u) → (w = x + u ∨ w = x - u) := fun u h => by
        rcases h with rfl | rfl <;> simp
      rintro ((h | h) | (h | h))
      · exact key x w (Or.inl h)
      · exact (key w x (Or.inl h)).imp (back r) (back t)
      · exact key x w (Or.inr h)
      · exact (key w x (Or.inr h)).imp (back r) (back t)
    · have key : ∀ x u, u = r ∨ u = t →
          (x + u = x + σ (cls s x) ∨ x = x + u + σ (cls s (x + u))) ∨
            (x + u = x - σ (cls s x) ∨ x = x + u - σ (cls s (x + u))) := by
        intro x u hu
        rcases cover x u hu with e | e | e | e <;> rw [e] <;> simp
      have swap : ∀ x u, u = r ∨ u = t → w = x + u ∨ w = x - u →
          (w = x + σ (cls s x) ∨ x = w + σ (cls s w)) ∨
            (w = x - σ (cls s x) ∨ x = w - σ (cls s w)) := by
        rintro x u hu (rfl | rfl)
        · exact key x u hu
        · have := key (x - u) u hu
          rw [sub_add_cancel] at this
          tauto
      rintro (h | h)
      exacts [swap x r (Or.inl rfl) h, swap x t (Or.inr rfl) h]

/-- **Two steps of order 2 modulo the third.** The first tour goes through the classes by `r`, `t`,
`r' = ±r` and `t' = ±t`; its shift is prime to the order of `s`. -/
theorem isHamiltonDecomposableInto_of_whole_square [Finite A] {r' t' : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0)
    (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) (hr : r + r ∈ AddSubgroup.zmultiples s)
    (ht : t + t ∈ AddSubgroup.zmultiples s) (nr : r ∉ AddSubgroup.zmultiples s)
    (nt : t ∉ AddSubgroup.zmultiples s) (nrt : r + t ∉ AddSubgroup.zmultiples s)
    (er : r' = r ∨ r' = -r) (et : t' = t ∨ t' = -t) (hc : r + t + r' + t' = c • s)
    (g : Int.gcd c (addOrderOf s) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  classical
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have cadd : ∀ x y : A, cls s (x + y) = cls s x + cls s y := fun _ _ => rfl
  have cneg : ∀ x : A, cls s (-x) = -cls s x := fun _ => rfl
  have csub : ∀ x y : A, cls s (x - y) = cls s x - cls s y := fun _ _ => rfl
  rw [← c0] at hr ht nr nt nrt
  rw [cadd] at hr ht nrt
  have cr' : cls s r' = cls s r := by
    rcases er with rfl | rfl
    exacts [rfl, by rw [cneg]; exact neg_eq_of_add_eq_zero_left hr]
  have ct' : cls s t' = cls s t := by
    rcases et with rfl | rfl
    exacts [rfl, by rw [cneg]; exact neg_eq_of_add_eq_zero_left ht]
  obtain ⟨R, hR⟩ : ∃ R, cls s r = R := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, cls s t = U := ⟨_, rfl⟩
  rw [hR] at hr nr nrt cr'
  rw [hU] at ht nt nrt ct'
  have nRU : R ≠ U := fun h => nrt (by rw [← h, hr])
  have nR : R + U ≠ R := fun h => nt (add_eq_left.1 h)
  have nU : R + U ≠ U := fun h => nr (add_eq_right.1 h)
  -- the four classes
  have four : ∀ x, cls s x = 0 ∨ cls s x = R ∨ cls s x = R + U ∨ cls s x = U := by
    intro x
    have hx : x ∈ AddSubgroup.closure {s, r, t} := by rw [gen]; trivial
    have nR' : -R = R := neg_eq_of_add_eq_zero_left hr
    have nU' : -U = U := neg_eq_of_add_eq_zero_left ht
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      exacts [Or.inl (c0.2 (AddSubgroup.mem_zmultiples _)), Or.inr (Or.inl hR),
        Or.inr (Or.inr (Or.inr hU))]
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      have a1 : R + (R + U) = U := by rw [← add_assoc, hr, zero_add]
      have a2 : R + U + R = U := by rw [add_right_comm, hr, zero_add]
      have a3 : R + U + U = R := by rw [add_assoc, ht, add_zero]
      have a4 : U + (R + U) = R := by rw [add_left_comm, ht, add_zero]
      have a5 : R + U + (R + U) = 0 := by rw [add_add_add_comm, hr, ht, add_zero]
      have a6 : U + R = R + U := add_comm _ _
      rw [cadd]
      rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;> rw [h, h'] <;>
        simp only [zero_add, add_zero, hr, ht, a1, a2, a3, a4, a5, a6, true_or, or_true]
    | neg x _ hx =>
      rw [cneg]
      rcases hx with h | h | h | h <;> rw [h]
      exacts [Or.inl neg_zero, Or.inr (Or.inl nR'),
        Or.inr (Or.inr (Or.inl (by rw [neg_add, nR', nU']))), Or.inr (Or.inr (Or.inr nU'))]
  -- the step of the first tour from each class
  obtain ⟨σ, s0, s1, s2, s3⟩ : ∃ σ : A ⧸ AddSubgroup.zmultiples s → A,
      σ 0 = r ∧ σ R = t ∧ σ (R + U) = r' ∧ σ U = t' :=
    ⟨fun X => if X = 0 then r else if X = R then t else if X = R + U then r' else t',
      by simp, by simp [nr], by simp [nrt, nR], by simp [nt, nRU.symm, nU.symm]⟩
  let P : ℕ → A := fun n => if n = 0 then 0 else if n = 1 then r else if n = 2 then r + t else
    if n = 3 then r + t + r' else r + t + r' + t'
  have p2 : cls s (r + t) = R + U := by rw [cadd, hR, hU]
  have p3 : cls s (r + t + r') = U := by
    rw [cadd, p2, cr', add_right_comm, hr, zero_add]
  have lt4 : ∀ {n : ℕ}, n < 4 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := fun h => by omega
  have z : cls s 0 = 0 := rfl
  have nR' : -R = R := neg_eq_of_add_eq_zero_left hr
  have nU' : -U = U := neg_eq_of_add_eq_zero_left ht
  have nRU' : -(R + U) = R + U := by rw [neg_add, nR', nU']
  have cP : ∀ n, cls s (-P n) = cls s (P n) := by
    intro n
    have : cls s (r + t + r' + t') = 0 := by rw [cadd, p3, ct', ht]
    simp only [P]
    split_ifs <;> rw [cneg]
    exacts [neg_zero, by rw [hR, nR'], by rw [p2, nRU'], by rw [p3, nU'], by rw [this, neg_zero]]
  have surj : ∀ x, ∃ n < 4, cls s x = cls s (P n) := by
    intro x
    rcases four x with h | h | h | h
    exacts [⟨0, by omega, h⟩, ⟨1, by omega, h.trans hR.symm⟩, ⟨2, by omega, h.trans p2.symm⟩,
      ⟨3, by omega, h.trans p3.symm⟩]
  have inj : ∀ n < 4, ∀ n' < 4, cls s (P n) = cls s (P n') → n = n' := by
    have q0 : cls s (P 0) = 0 := rfl
    have q1 : cls s (P 1) = R := hR
    have q2 : cls s (P 2) = R + U := p2
    have q3 : cls s (P 3) = U := p3
    have key : ∀ n' < 4, ∀ n < n', cls s (P n) ≠ cls s (P n') := by
      intro n' hn' n hn h
      rcases lt4 hn' with rfl | rfl | rfl | rfl <;> rcases lt4 (hn.trans hn') with
        rfl | rfl | rfl | rfl <;> simp only [q0, q1, q2, q3] at h <;> try omega
      exacts [nr h.symm, nrt h.symm, nR h.symm, nt h.symm, nRU h, nU h]
    intro n hn n' hn' h
    rcases lt_trichotomy n n' with h3 | h3 | h3
    exacts [absurd h (key _ hn' _ h3), h3, absurd h.symm (key _ hn _ h3)]
  have next : ∀ n < 4, P (n + 1) = P n + σ (cls s (P n)) := by
    intro n hn
    rcases lt4 hn with rfl | rfl | rfl | rfl <;> simp [P, z, hR, p2, p3, s0, s1, s2, s3]
  obtain ⟨p, T₁, G₁⟩ := exists_tour_of_steps (σ := σ) (P := P) (d := 4) (by omega) rfl next hc surj
    inj
  obtain ⟨q, T₂, G₂⟩ := exists_tour_of_steps (σ := fun X => -σ X) (P := fun n => -P n) (d := 4)
    (c := -c) (by omega) (by simp [P]) (fun n hn => by rw [cP, next n hn, neg_add])
    (by rw [neg_smul, ← hc]; rfl) (by simpa only [cP] using surj) (by simpa only [cP] using inj)
  simp only [← sub_eq_add_neg] at G₂
  -- the edges
  have a1 : R + U + U = R := by rw [add_assoc, ht, add_zero]
  have a2 : R + U + R = U := by rw [add_right_comm, hr, zero_add]
  have a3 : U + R = R + U := add_comm _ _
  have two : ∀ x, σ (cls s x) + σ (cls s x) ≠ 0 := by
    have r2' : r' + r' ≠ 0 := by
      rcases er with rfl | rfl
      exacts [r2, fun h => r2 (by rw [← neg_eq_zero, neg_add, h])]
    have t2' : t' + t' ≠ 0 := by
      rcases et with rfl | rfl
      exacts [t2, fun h => t2 (by rw [← neg_eq_zero, neg_add, h])]
    intro x
    rcases four x with h | h | h | h <;> rw [h]
    exacts [by rwa [s0], by rwa [s1], by rwa [s2], by rwa [s3]]
  -- the tour does not take the same step twice in a row
  have turn : ∀ x, σ (cls s (x + σ (cls s x))) ≠ σ (cls s x) := by
    have e1 : t ≠ -r := fun h => h2 (by rw [h, add_neg_cancel])
    have e2 : r ≠ -t := fun h => h2 (by rw [h, neg_add_cancel])
    have e3 : -r ≠ -t := fun h => h1 (neg_injective h)
    intro x
    rw [cadd]
    rcases four x with h | h | h | h <;> rw [h]
    · rw [s0, hR, zero_add, s1]; exact h1.symm
    · rw [s1, hU, s2]; rcases er with rfl | rfl; exacts [h1, e1.symm]
    · rw [s2, cr', a2, s3]
      rcases er with rfl | rfl <;> rcases et with rfl | rfl
      exacts [h1.symm, e2.symm, e1, e3.symm]
    · rw [s3, ct', ht, s0]; rcases et with rfl | rfl; exacts [h1, e2]
  -- each edge of `r` or of `t` is in one of the tours
  have cover : ∀ x, ∀ u, u = r ∨ u = t → σ (cls s x) = u ∨ σ (cls s x) = -u ∨
      σ (cls s (x + u)) = u ∨ σ (cls s (x + u)) = -u := by
    intro x u hu
    rw [cadd]
    rcases hu with rfl | rfl <;> rcases four x with h | h | h | h <;> rw [h]
    · exact Or.inl s0
    · rw [hR, hr, s0]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [s2]; exact er.elim Or.inl fun h => Or.inr (Or.inl h)
    · rw [hR, a3, s2]; exact Or.inr (Or.inr er)
    · rw [hU, zero_add, s3]; exact Or.inr (Or.inr et)
    · exact Or.inl s1
    · rw [hU, a1, s1]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [s3]; exact et.elim Or.inl fun h => Or.inr (Or.inl h)
  have val : ∀ x, σ (cls s x) = r ∨ σ (cls s x) = -r ∨ σ (cls s x) = t ∨ σ (cls s x) = -t := by
    intro x
    rcases four x with h | h | h | h <;> rw [h]
    · exact Or.inl s0
    · exact Or.inr (Or.inr (Or.inl s1))
    · rw [s2]; exact er.elim Or.inl fun h => Or.inr (Or.inl h)
    · rw [s3]; exact Or.inr (Or.inr et)
  obtain ⟨D, hG⟩ := opposite_steps (fun h => r2 (by rw [h, add_zero]))
    (fun h => t2 (by rw [h, add_zero])) val two turn cover G₁ G₂
  exact of_whole T₁ T₂ (by omega) m3 g D hG

end LiftedTours
