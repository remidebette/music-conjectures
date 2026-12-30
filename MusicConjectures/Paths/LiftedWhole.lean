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
* **`isHamiltonDecomposableInto_of_whole_zigzag`**: `2 t` is a multiple of `s`, but not `t`, and `s`
  and `t` generate a subgroup of index `e ≥ 2`. The classes make `e` lines of two, and the first
  tour takes `t` and `r` in turn, with `-t` for `t` on `j` of the lines. Its shift is
  `e r + (e - 2 j) t`. The second takes `r` where the first takes `t`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A} {d : ℕ} {c : ℤ}

/-- **A tour given by the step taken from each class**, with its first places `P`. -/
theorem exists_tour_through {σ : A ⧸ AddSubgroup.zmultiples s → A} {P : ℕ → A} (hd : 3 ≤ d)
    (P0 : P 0 = 0) (Ps : ∀ n < d, P (n + 1) = P n + σ (cls s (P n))) (Pd : P d = c • s)
    (surj : ∀ x, ∃ n < d, cls s x = cls s (P n))
    (inj : ∀ n < d, ∀ n' < d, cls s (P n) = cls s (P n') → n = n') :
    ∃ p : ℤ → A, Tour s (addOrderOf s) d p c ∧ (∀ n : ℕ, n < d → p n = P n) ∧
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
  refine ⟨p, T, fun n hn => ?_, graph_adj_iff T hd (f := fun x => x + σ (cls s x)) (fun x y => ?_) fun i => ?_⟩
  · simp only [p]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.toNat_natCast, zero_mul, zero_smul, add_zero]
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

/-- **A tour given by the step taken from each class.** `P` lists its first places. -/
theorem exists_tour_of_steps {σ : A ⧸ AddSubgroup.zmultiples s → A} {P : ℕ → A} (hd : 3 ≤ d)
    (P0 : P 0 = 0) (Ps : ∀ n < d, P (n + 1) = P n + σ (cls s (P n))) (Pd : P d = c • s)
    (surj : ∀ x, ∃ n < d, cls s x = cls s (P n))
    (inj : ∀ n < d, ∀ n' < d, cls s (P n) = cls s (P n') → n = n') :
    ∃ p, Tour s (addOrderOf s) d p c ∧
      ∀ x w, (graph s p).Adj x w ↔ w = x + σ (cls s x) ∨ x = w + σ (cls s w) := by
  obtain ⟨p, T, -, h⟩ := exists_tour_through hd P0 Ps Pd surj inj
  exact ⟨p, T, h⟩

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

/-- **Two tours given by their steps** `σ` and `τ` from each class: they share no edge, and use
every edge of `r` and of `t`. -/
theorem apart_and_cover {σ τ : A ⧸ AddSubgroup.zmultiples s → A} (r0 : r ≠ 0) (t0 : t ≠ 0)
    (hσ : ∀ x, σ (cls s x) = r ∨ σ (cls s x) = t ∨ σ (cls s x) = -t)
    (hτ : ∀ x, τ (cls s x) = r ∨ τ (cls s x) = t ∨ τ (cls s x) = -t)
    (ne : ∀ x, σ (cls s x) ≠ τ (cls s x))
    (στ : ∀ x, σ (cls s x) + τ (cls s (x + σ (cls s x))) ≠ 0)
    (τσ : ∀ x, τ (cls s x) + σ (cls s (x + τ (cls s x))) ≠ 0)
    (cover : ∀ x, ∀ u, u = r ∨ u = t → σ (cls s x) = u ∨ σ (cls s (x + u)) = -u ∨
      τ (cls s x) = u ∨ τ (cls s (x + u)) = -u) {G₁ G₂ : SimpleGraph A}
    (a₁ : ∀ x w, G₁.Adj x w ↔ w = x + σ (cls s x) ∨ x = w + σ (cls s w))
    (a₂ : ∀ x w, G₂.Adj x w ↔ w = x + τ (cls s x) ∨ x = w + τ (cls s w)) :
    Disjoint G₁ G₂ ∧ G₁ ⊔ G₂ ⊔ circulantGraph {s} = circulantGraph {s, r, t} := by
  constructor
  · rw [disjoint_left]
    intro x w h h'
    rw [a₁] at h
    rw [a₂] at h'
    have back : ∀ {x u w : A}, x = x + u + w → u + w = 0 := fun h => by
      rwa [add_assoc, left_eq_add] at h
    rcases h with h | h <;> rcases h' with h' | h'
    · exact ne x (add_left_cancel (h.symm.trans h'))
    · exact στ x (back (by rw [← h]; exact h'))
    · exact τσ x (back (by rw [← h']; exact h))
    · exact ne w (add_left_cancel (h.symm.trans h'))
  · rw [circulantGraph_split]
    congr 1
    ext x w
    have e' : (circulantGraph {r, t}).Adj x w ↔
        (circulantGraph {r}).Adj x w ∨ (circulantGraph {t}).Adj x w := by
      simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e', step_adj r0, step_adj t0, sup_adj, a₁, a₂]
    constructor
    · have key : ∀ {x w u : A}, u = r ∨ u = t ∨ u = -t → w = x + u →
          (w = x + r ∨ w = x - r) ∨ (w = x + t ∨ w = x - t) := by
        rintro x w u (rfl | rfl | rfl) h
        exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inr (Or.inr (by rw [h, sub_eq_add_neg]))]
      have back : ∀ u : A, (x = w + u ∨ x = w - u) → (w = x + u ∨ w = x - u) := fun u h => by
        rcases h with rfl | rfl <;> simp
      rintro ((h | h) | (h | h))
      · exact key (hσ x) h
      · exact (key (hσ w) h).imp (back r) (back t)
      · exact key (hτ x) h
      · exact (key (hτ w) h).imp (back r) (back t)
    · have key : ∀ x u, u = r ∨ u = t →
          (x + u = x + σ (cls s x) ∨ x = x + u + σ (cls s (x + u))) ∨
            (x + u = x + τ (cls s x) ∨ x = x + u + τ (cls s (x + u))) := by
        intro x u hu
        rcases cover x u hu with e | e | e | e <;> rw [e] <;> simp
      have swap : ∀ x u, u = r ∨ u = t → w = x + u ∨ w = x - u →
          (w = x + σ (cls s x) ∨ x = w + σ (cls s w)) ∨
            (w = x + τ (cls s x) ∨ x = w + τ (cls s w)) := by
        rintro x u hu (rfl | rfl)
        · exact key x u hu
        · have := key (x - u) u hu
          rw [sub_add_cancel] at this
          tauto
      rintro (h | h)
      exacts [swap x r (Or.inl rfl) h, swap x t (Or.inr rfl) h]

/-- The classes modulo `s`, when `2 t` is a multiple of `s`: in lines of two, `i (r + t)` and
`i (r + t) + t`, for `i < e`. -/
theorem lines_of_two [Finite A] {e : ℕ} (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (he : (AddSubgroup.closure {s, t}).index = e) (tt : t + t ∈ AddSubgroup.zmultiples s)
    (nt : t ∉ AddSubgroup.zmultiples s) (h0 : e • (cls s r + cls s t) = 0) :
    (∀ a b x y : ℕ, x < 2 → y < 2 → a • (cls s r + cls s t) + x • cls s t =
      b • (cls s r + cls s t) + y • cls s t → a ≡ b [MOD e] ∧ x = y) ∧
    ∀ X : A ⧸ AddSubgroup.zmultiples s, ∃ i < e, ∃ y < 2,
      X = i • (cls s r + cls s t) + y • cls s t := by
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have e0 : 0 < e := he ▸ Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  set K := AddSubgroup.closure {s, t} with hK
  have sK : s ∈ K := AddSubgroup.subset_closure (by simp)
  have tK : t ∈ K := AddSubgroup.subset_closure (by simp)
  have reach : ∀ x, ∃ j : ℤ, x - j • r ∈ K := by
    intro x
    have hx : x ∈ AddSubgroup.closure {s, r, t} := by rw [gen]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, by simpa using sK⟩, ⟨1, by simp⟩, ⟨0, by simpa using tK⟩]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i + j, by convert add_mem hi hj using 1; module⟩
    | neg x _ hx =>
      obtain ⟨i, hi⟩ := hx
      exact ⟨-i, by convert neg_mem hi using 1; module⟩
  have U0 : cls s t ≠ 0 := mt c0.1 nt
  have U2 : (2 : ℤ) • cls s t = 0 := by rw [two_zsmul]; exact c0.2 tt
  constructor
  · intro a b x y hx hy h
    obtain ⟨z, hz⟩ : ∃ z : ℤ, b • (r + t) + y • t = a • (r + t) + x • t + z • s := cls_eq.1 h
    have h1 : ((a : ℤ) - b) • r ∈ K := by
      have : ((a : ℤ) - b) • r = ((b : ℤ) + y - a - x) • t - z • s := by
        have h2 : z • s = b • (r + t) + y • t - (a • (r + t) + x • t) := by rw [hz]; abel
        rw [h2]; module
      rw [this]
      exact sub_mem (zsmul_mem tK _) (zsmul_mem sK _)
    rw [zsmul_mem_iff reach, he] at h1
    have h2 : a ≡ b [MOD e] := ((Nat.modEq_iff_dvd).2 h1).symm
    refine ⟨h2, ?_⟩
    have h3 : a • (cls s r + cls s t) = b • (cls s r + cls s t) :=
      nsmul_eq_nsmul_iff_modEq.2 (h2.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero h0))
    rw [h3] at h
    have h4 := add_left_cancel h
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · rfl
      · exact absurd (by simpa using h4.symm) U0
    · obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · exact absurd (by simpa using h4) U0
      · rfl
  · intro X
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective X
    obtain ⟨j, hj⟩ := reach x
    obtain ⟨a, b, hab⟩ := AddSubgroup.mem_closure_pair.1 hj
    have h1 : cls s x = j • (cls s r + cls s t) + (b - j) • cls s t := by
      refine (cls_eq.2 ⟨a, ?_⟩ : cls s (j • (r + t) + (b - j) • t) = cls s x).symm
      rw [eq_sub_iff_add_eq] at hab
      rw [← hab]; module
    have h2 := Int.emod_nonneg j (show (e : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos j (show (0 : ℤ) < e by omega)
    refine ⟨(j % e).toNat, by omega, ((b - j) % 2).toNat, by omega, ?_⟩
    change cls s x = _
    rw [h1, ← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg h2,
      Int.toNat_of_nonneg (by omega)]
    congr 1
    · conv_lhs => rw [← Int.emod_add_mul_ediv j e]
      rw [add_smul, mul_comm, mul_smul, natCast_zsmul, h0, smul_zero, add_zero]
    · conv_lhs => rw [← Int.emod_add_mul_ediv (b - j) 2]
      rw [add_smul, mul_comm, mul_smul, U2, smul_zero, add_zero]

/-- **A step of order 2 modulo the third.** `2 t` is a multiple of `s` but `t` is not, and `s` and
`t` generate a subgroup of index `e ≥ 2`. The first tour takes `t` and `r` in turn, `-t` for `t` on
`j` of the `e` lines; its shift is prime to the order of `s`. -/
theorem isHamiltonDecomposableInto_of_whole_zigzag [Finite A] {e j : ℕ}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0)
    (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) (tt : t + t ∈ AddSubgroup.zmultiples s)
    (nt : t ∉ AddSubgroup.zmultiples s) (he : (AddSubgroup.closure {s, t}).index = e)
    (e2 : 2 ≤ e) (hj : j ≤ e) (hc : (e : ℤ) • r + ((e : ℤ) - 2 * j) • t = c • s)
    (g : Int.gcd c (addOrderOf s) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  classical
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have cadd : ∀ x y : A, cls s (x + y) = cls s x + cls s y := fun _ _ => rfl
  have cneg : ∀ x : A, cls s (-x) = -cls s x := fun _ => rfl
  obtain ⟨U, hU⟩ : ∃ U, cls s t = U := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, cls s r + U = W := ⟨_, rfl⟩
  have UU : U + U = 0 := by rw [← hU]; exact c0.2 tt
  have nU : -U = U := neg_eq_of_add_eq_zero_left UU
  have hR : cls s r = W + U := by rw [← hW, add_assoc, UU, add_zero]
  have W0 : e • W = 0 := by
    have h3 : cls s ((e : ℤ) • (r + t)) = 0 := c0.2 (by
      have : (e : ℤ) • (r + t) = c • s + (j : ℤ) • (t + t) := by rw [← hc]; module
      rw [this]
      exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples s) _) (zsmul_mem tt _))
    rw [natCast_zsmul] at h3
    rw [← hW, ← hU]; exact h3
  obtain ⟨inj, surj⟩ := lines_of_two gen he tt nt (by rw [hU, hW]; exact W0)
  rw [hU, hW] at inj surj
  -- the steps
  let F : A ⧸ AddSubgroup.zmultiples s → Prop := fun X => ∃ i < e, X = i • W
  let J : A ⧸ AddSubgroup.zmultiples s → Prop := fun X => ∃ i < j, X = i • W ∨ X = i • W + U
  let η : A ⧸ AddSubgroup.zmultiples s → A := fun X => if J X then -t else t
  let σ : A ⧸ AddSubgroup.zmultiples s → A := fun X => if F X then η X else r
  let τ : A ⧸ AddSubgroup.zmultiples s → A := fun X => if F X then r else η X
  have F0 : ∀ i : ℕ, F (i • W) := fun i => ⟨i % e, Nat.mod_lt _ (by omega), by
    conv_lhs => rw [← Nat.mod_add_div i e]
    rw [add_smul, mul_comm, mul_smul, W0, smul_zero, add_zero]⟩
  have F1 : ∀ i : ℕ, ¬ F (i • W + U) := by
    rintro i ⟨i', -, h⟩
    have := (inj i i' 1 0 (by omega) (by omega) (by simpa using h)).2
    omega
  have cU : ∀ X : A ⧸ AddSubgroup.zmultiples s, X + U + U = X := fun X => by
    rw [add_assoc, UU, add_zero]
  have FU : ∀ X, F (X + U) ↔ ¬ F X := by
    intro X
    obtain ⟨i, -, y, hy, rfl⟩ := surj X
    obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    · rw [zero_smul, add_zero]; exact iff_of_false (F1 i) (not_not.2 (F0 i))
    · rw [one_smul, cU]; exact iff_of_true (F0 i) (F1 i)
  have FR : ∀ X, F (X + cls s r) ↔ ¬ F X := by
    intro X
    rw [hR, ← add_assoc, FU, not_iff_not]
    obtain ⟨i, -, y, hy, rfl⟩ := surj X
    obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    · rw [zero_smul, add_zero, ← succ_nsmul]; exact iff_of_true (F0 _) (F0 i)
    · rw [one_smul, add_right_comm, ← succ_nsmul]; exact iff_of_false (F1 _) (F1 i)
  have JU : ∀ X, J (X + U) ↔ J X := fun X => by
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [add_left_inj, or_comm]
    refine or_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [h, cU]⟩
    rw [← cU X, h]
  have hJ : ∀ i < e, J (i • W) ↔ i < j := by
    intro i hi
    refine ⟨?_, fun h => ⟨i, h, Or.inl rfl⟩⟩
    rintro ⟨i', h3, h4⟩
    have h5 : i ≡ i' [MOD e] := by
      rcases h4 with h4 | h4
      · exact (inj i i' 0 0 (by omega) (by omega) (by simpa using h4)).1
      · exact (inj i i' 0 1 (by omega) (by omega) (by simpa using h4)).1
    rwa [h5.eq_of_lt_of_lt hi (by omega)]
  have ηU : ∀ X, η (X + U) = η X := fun X => by simp only [η, JU]
  have ηv : ∀ X, η X = t ∨ η X = -t := fun X => by
    by_cases h : J X
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  have ηc : ∀ X, cls s (η X) = U := fun X => by
    rcases ηv X with h | h <;> rw [h]
    exacts [hU, by rw [cneg, hU, nU]]
  have σF : ∀ {X}, F X → σ X = η X := fun h => ite_eq_left h
  have σN : ∀ {X}, ¬ F X → σ X = r := fun h => ite_eq_right h
  have τF : ∀ {X}, F X → τ X = r := fun h => ite_eq_left h
  have τN : ∀ {X}, ¬ F X → τ X = η X := fun h => ite_eq_right h
  clear_value σ τ
  -- the places of the two tours
  let P : ℕ → A := fun n => (fun x => x + σ (cls s x))^[n] 0
  let Q : ℕ → A := fun n => (fun x => x + τ (cls s x))^[n] 0
  have Ps : ∀ n, P (n + 1) = P n + σ (cls s (P n)) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have Qs : ∀ n, Q (n + 1) = Q n + τ (cls s (Q n)) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have P0 : P 0 = 0 := rfl
  have Q0 : Q 0 = 0 := rfl
  clear_value P Q
  have z0 : cls s 0 = 0 := rfl
  have cP : ∀ i, cls s (P (2 * i)) = i • W ∧ cls s (P (2 * i + 1)) = i • W + U := by
    have odd : ∀ i, cls s (P (2 * i)) = i • W → cls s (P (2 * i + 1)) = i • W + U := fun i h => by
      rw [Ps, cadd, h, σF (F0 i), ηc]
    intro i
    induction i with
    | zero =>
      have h : cls s (P (2 * 0)) = 0 • W := by rw [mul_zero, P0, z0, zero_smul]
      exact ⟨h, odd 0 h⟩
    | succ i ih =>
      have h : cls s (P (2 * (i + 1))) = (i + 1) • W := by
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Ps, cadd, ih.2, σN (F1 i), hR,
          add_add_add_comm, UU, add_zero, succ_nsmul]
      exact ⟨h, odd _ h⟩
  have cQ : ∀ i, cls s (Q (2 * i)) = i • W ∧ cls s (Q (2 * i + 1)) = (i + 1) • W + U := by
    have odd : ∀ i, cls s (Q (2 * i)) = i • W → cls s (Q (2 * i + 1)) = (i + 1) • W + U :=
      fun i h => by rw [Qs, cadd, h, τF (F0 i), hR, ← add_assoc, succ_nsmul]
    intro i
    induction i with
    | zero =>
      have h : cls s (Q (2 * 0)) = 0 • W := by rw [mul_zero, Q0, z0, zero_smul]
      exact ⟨h, odd 0 h⟩
    | succ i ih =>
      have h : cls s (Q (2 * (i + 1))) = (i + 1) • W := by
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Qs, cadd, ih.2, τN (F1 _), ηc, cU]
      exact ⟨h, odd _ h⟩
  have vP : ∀ i ≤ e, P (2 * i) = (i : ℤ) • r + ((i : ℤ) - 2 * min (i : ℤ) j) • t := by
    intro i
    induction i with
    | zero => intro _; rw [mul_zero, P0]; simp
    | succ i ih =>
      intro hi
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Ps, (cP i).2, σN (F1 i), Ps, (cP i).1,
        σF (F0 i), ih (by omega)]
      by_cases h : i < j
      · rw [show η (i • W) = -t from ite_eq_left ((hJ i (by omega)).2 h),
          min_eq_left (by omega), min_eq_left (by omega)]
        push_cast; module
      · rw [show η (i • W) = t from ite_eq_right (mt (hJ i (by omega)).1 h),
          min_eq_right (by omega), min_eq_right (by omega)]
        push_cast; module
  have parity : ∀ n < 2 * e, ∃ i < e, n = 2 * i ∨ n = 2 * i + 1 := fun n hn =>
    ⟨n / 2, by omega, by omega⟩
  obtain ⟨p, T₁, G₁⟩ := exists_tour_of_steps (σ := σ) (P := P) (d := 2 * e) (c := c) (by omega) P0
    (fun n _ => Ps n) (by rw [vP e le_rfl, min_eq_right (by omega), hc])
    (fun x => by
      obtain ⟨i, hi, y, hy, h⟩ := surj (cls s x)
      obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · exact ⟨2 * i, by omega, by rw [h, (cP i).1, zero_smul, add_zero]⟩
      · exact ⟨2 * i + 1, by omega, by rw [h, (cP i).2, one_smul]⟩)
    (fun n hn n' hn' h => by
      obtain ⟨i, hi, rfl | rfl⟩ := parity n hn <;> obtain ⟨i', hi', rfl | rfl⟩ := parity n' hn' <;>
        simp only [cP] at h
      · have := (inj i i' 0 0 (by omega) (by omega) (by simpa using h)).1.eq_of_lt_of_lt hi hi'
        omega
      · have := (inj i i' 0 1 (by omega) (by omega) (by simpa using h)).2
        omega
      · have := (inj i i' 1 0 (by omega) (by omega) (by simpa using h)).2
        omega
      · have := (inj i i' 1 1 (by omega) (by omega) (by simpa using h)).1.eq_of_lt_of_lt hi hi'
        omega)
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ, Q (2 * e) = c' • s := by
    obtain ⟨y, hy⟩ := c0.1 ((cQ e).1.trans W0)
    exact ⟨y, hy.symm⟩
  obtain ⟨q, T₂, G₂⟩ := exists_tour_of_steps (σ := τ) (P := Q) (d := 2 * e) (by omega) Q0
    (fun n _ => Qs n) hc'
    (fun x => by
      obtain ⟨i, hi, y, hy, h⟩ := surj (cls s x)
      obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · exact ⟨2 * i, by omega, by rw [h, (cQ i).1, zero_smul, add_zero]⟩
      · rcases i with _ | k
        · refine ⟨2 * (e - 1) + 1, by omega, ?_⟩
          rw [h, (cQ _).2, one_smul, Nat.sub_add_cancel (by omega), W0, zero_smul]
        · exact ⟨2 * k + 1, by omega, by rw [h, (cQ k).2, one_smul]⟩)
    (fun n hn n' hn' h => by
      obtain ⟨i, hi, rfl | rfl⟩ := parity n hn <;> obtain ⟨i', hi', rfl | rfl⟩ := parity n' hn' <;>
        simp only [cQ] at h
      · have := (inj i i' 0 0 (by omega) (by omega) (by simpa using h)).1.eq_of_lt_of_lt hi hi'
        omega
      · have := (inj i (i' + 1) 0 1 (by omega) (by omega) (by simpa using h)).2
        omega
      · have := (inj (i + 1) i' 1 0 (by omega) (by omega) (by simpa using h)).2
        omega
      · have := ((inj (i + 1) (i' + 1) 1 1 (by omega) (by omega)
          (by simpa using h)).1.add_right_cancel' 1).eq_of_lt_of_lt hi hi'
        omega)
  have rt : r ≠ -t := fun h => h2 (by rw [h, neg_add_cancel])
  have ηr : ∀ X, η X ≠ r := fun X h => by
    rcases ηv X with h' | h' <;> rw [h'] at h
    exacts [h1 h.symm, rt h.symm]
  have η2 : ∀ X, η X + η X ≠ 0 := fun X h => by
    rcases ηv X with h' | h' <;> rw [h'] at h
    exacts [t2 h, t2 (by rw [← neg_eq_zero, neg_add, h])]
  clear_value η
  obtain ⟨D, hG⟩ := apart_and_cover (s := s) (σ := σ) (τ := τ) (r := r) (t := t)
    (fun h => r2 (by rw [h, add_zero])) (fun h => t2 (by rw [h, add_zero]))
    (fun x => by
      by_cases h : F (cls s x)
      exacts [Or.inr (by rw [σF h]; exact ηv _), Or.inl (σN h)])
    (fun x => by
      by_cases h : F (cls s x)
      exacts [Or.inl (τF h), Or.inr (by rw [τN h]; exact ηv _)])
    (fun x => by
      by_cases h : F (cls s x)
      · rw [σF h, τF h]; exact ηr _
      · rw [σN h, τN h]; exact (ηr _).symm)
    (fun x => by
      rw [cadd]
      by_cases h : F (cls s x)
      · rw [σF h, ηc, τN (mt (FU _).1 (not_not.2 h)), ηU]; exact η2 _
      · rw [σN h, τF ((FR _).2 h)]; exact r2)
    (fun x => by
      rw [cadd]
      by_cases h : F (cls s x)
      · rw [τF h, σN (mt (FR _).1 (not_not.2 h))]; exact r2
      · rw [τN h, ηc, σF ((FU _).2 h), ηU]; exact η2 _)
    (fun x u hu => by
      rw [cadd]
      rcases hu with rfl | rfl <;> by_cases h : F (cls s x)
      · exact Or.inr (Or.inr (Or.inl (τF h)))
      · exact Or.inl (σN h)
      · rw [σF h, hU, τN (mt (FU _).1 (not_not.2 h)), ηU]
        exact (ηv _).elim Or.inl fun h' => Or.inr (Or.inr (Or.inr h'))
      · rw [τN h, hU, σF ((FU _).2 h), ηU]
        exact (ηv _).elim (fun h' => Or.inr (Or.inr (Or.inl h'))) fun h' => Or.inr (Or.inl h'))
    G₁ G₂
  exact of_whole T₁ T₂ (by omega) m3 g D hG

end LiftedTours
