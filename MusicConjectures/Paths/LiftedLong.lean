module

public import MusicConjectures.Paths.LiftedParity

/-!
# An even number of classes: a long step, and one bundle with an even shift

Two tours modulo the step `s` (`LiftedTours.lean`) on an even number `d ≥ 6` of classes.

* `Apart`: no class has two edges of the four to the same class, one from each tour. It holds when
  `r`, `-r`, `t`, `-t` are different modulo `s` (`apart_of_steps`).
* `exists_long`: read in the places of the first tour, some step of the second is at least 3 long
  both ways round. Steps 1 long would double an edge; steps all 2 long would never leave the places
  of one parity.
* `isHamiltonDecomposableInto_of_odd_even'`: one bundle with an odd shift, the other with an even
  one. The two ways round a long step have different parities, so one of them suits
  `LiftedBlock.lean`.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- The two tours never join the same two classes. -/
def Apart (s : A) (p q : ℤ → A) : Prop :=
  ∀ x y, (graph s p).Adj x y → ∀ z : ℤ, ¬ (graph s q).Adj x (y + z • s)

theorem Apart.symm (h : Apart s p q) : Apart s q p := by
  intro x y h1 z h2
  refine h x (y + z • s) h2 (-z) ?_
  rwa [neg_smul, add_neg_cancel_right]

/-- Four steps that are different modulo `s`. -/
theorem apart_of_steps {r t : A} (D : Disjoint (graph s p) (graph s q))
    (hG : graph s p ⊔ graph s q = circulantGraph {r, t}) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r - t ∉ AddSubgroup.zmultiples s)
    (h2 : r + t ∉ AddSubgroup.zmultiples s) : Apart s p q := by
  intro x y hp z hq
  have e1 : (circulantGraph {r, t}).Adj x y := hG ▸ Or.inl hp
  have e2 : (circulantGraph {r, t}).Adj x (y + z • s) := hG ▸ Or.inr hq
  have hz : ∀ {w : A}, w = z • s → w ∈ AddSubgroup.zmultiples s := fun h => ⟨z, h.symm⟩
  have hz' : ∀ {w : A}, w = -(z • s) → w ∈ AddSubgroup.zmultiples s :=
    fun h => ⟨-z, by simp [h]⟩
  have same : z • s = 0 → False := fun h => by
    rw [h, add_zero] at hq
    exact disjoint_left.1 D _ _ hp hq
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at e1 e2
  obtain ⟨u, rfl⟩ : ∃ u, y = x + u := ⟨y - x, by abel⟩
  have a1 : x - (x + u) = -u := by abel
  have a2 : x + u - x = u := by abel
  have a3 : x - (x + u + z • s) = -(u + z • s) := by abel
  have a4 : x + u + z • s - x = u + z • s := by abel
  rw [a1, a2] at e1
  rw [a3, a4] at e2
  generalize z • s = w at *
  have b : ∀ {g : A}, -u = g → u = -g := fun h => by rw [← h, neg_neg]
  have b' : ∀ {g : A}, -(u + w) = g → u + w = -g := fun h => by rw [← h, neg_neg]
  have e1' : u = r ∨ u = -r ∨ u = t ∨ u = -t := by
    rcases e1.2 with (h | h) | (h | h)
    exacts [Or.inr (Or.inl (b h)), Or.inr (Or.inr (Or.inr (b h))), Or.inl h,
      Or.inr (Or.inr (Or.inl h))]
  have e2' : u + w = r ∨ u + w = -r ∨ u + w = t ∨ u + w = -t := by
    rcases e2.2 with (h | h) | (h | h)
    exacts [Or.inr (Or.inl (b' h)), Or.inr (Or.inr (Or.inr (b' h))), Or.inl h,
      Or.inr (Or.inr (Or.inl h))]
  rcases e1' with rfl | rfl | rfl | rfl <;> rcases e2' with h | h | h | h
  · exact same (by simpa using h)
  · exact hr (hz' (by rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.1 h]; abel))
  · exact h1 (hz' (by rw [← h]; abel))
  · exact h2 (hz' (by rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.1 h]; abel))
  · exact hr (hz (by nth_rewrite 2 [← h]; abel))
  · exact same (by simpa using h)
  · exact h2 (hz (by rw [← h]; abel))
  · exact h1 (hz (by rw [sub_eq_add_neg, ← h]; abel))
  · exact h1 (hz (by rw [← h]; abel))
  · exact h2 (hz' (by rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.1 h]; abel))
  · exact same (by simpa using h)
  · exact ht (hz' (by rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.1 h]; abel))
  · exact h2 (hz (by rw [← h]; abel))
  · exact h1 (hz' (by rw [← sub_eq_zero, ← sub_eq_zero.2 h]; abel))
  · exact ht (hz (by nth_rewrite 2 [← h]; abel))
  · exact same (by simpa using h)

/-- A step of the second tour is not 0 or 1 long in the places of the first. -/
theorem not_short (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hA : Apart s p q)
    {τ η : ℤ → ℤ} (hτ : ∀ i, q i = pt s p (τ i) (η i)) (i : ℤ) :
    ∀ e : ℤ, (e = 0 ∨ e = 1 ∨ e = -1) → ¬ (d : ℤ) ∣ τ (i + 1) - τ i - e := by
  have qp : ∀ i, pt s q i 0 = pt s p (τ i) (η i) := fun i => by rw [← hτ i]; simp [pt]
  rintro e he ⟨n, hn⟩
  rcases he with rfl | he
  · have h1 := hτ (i + 1)
    rw [show τ (i + 1) = τ i + n * d by linarith, T.pt_shift] at h1
    have h2 : pt s q (i + 1) 0 = pt s q i (η (i + 1) + n * c - η i) := by
      have := hτ i
      simp only [pt] at h1 this ⊢
      rw [h1, this]; module
    have := small (T'.inj h2) (by omega) (by omega)
    omega
  · have h1 : (graph s p).Adj (pt s p (τ i) (η i)) (pt s p (τ i + e) (η i)) := by
      rw [graph_adj T (by omega)]
      rcases he with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    have h2 : (graph s q).Adj (pt s q i 0) (pt s q (i + 1) 0) :=
      (graph_adj T' (by omega)).2 (Or.inl rfl)
    rw [qp, qp, show τ (i + 1) = τ i + e + n * d by linarith, T.pt_shift] at h2
    refine hA _ _ h1 (η (i + 1) + n * c - η i) ?_
    convert h2 using 1
    simp only [pt]; module

/-- **A long step.** -/
theorem exists_long (T : Tour s m d p c) (T' : Tour s m d q c') (hd : d % 2 = 0) (hd6 : 6 ≤ d)
    (hA : Apart s p q) {τ η : ℤ → ℤ} (hτ : ∀ i, q i = pt s p (τ i) (η i)) :
    ∃ i, 3 ≤ (τ (i + 1) - τ i) % d ∧ (τ (i + 1) - τ i) % d ≤ d - 3 := by
  by_contra! h
  have h2d : (2 : ℤ) ∣ d := by exact_mod_cast Nat.dvd_of_mod_eq_zero hd
  have no := fun i e he => not_short T T' (by omega) hA hτ i e (Or.inr he)
  have two : ∀ i, (τ (i + 1) - τ i) % 2 = 0 := by
    intro i
    have h1 := h i
    have r0 := Int.emod_nonneg (τ (i + 1) - τ i) (show (d : ℤ) ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos (τ (i + 1) - τ i) (show (0 : ℤ) < d by omega)
    have r2 : (d : ℤ) ∣ τ (i + 1) - τ i - (τ (i + 1) - τ i) % d := Int.dvd_self_sub_emod
    generalize (τ (i + 1) - τ i) % d = x at *
    have x1 : x ≠ 1 := fun h => no i 1 (Or.inl rfl) (h ▸ r2)
    have x2 : x ≠ d - 1 := fun h => no i (-1) (Or.inr rfl) (by
      rw [h] at r2; convert Int.dvd_add r2 (dvd_refl (d : ℤ)) using 1; ring)
    have := h2d.trans r2
    omega
  have up : ∀ n : ℕ, (τ n - τ 0) % 2 = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := two n; push_cast; omega
  have down : ∀ n : ℕ, (τ (-n) - τ 0) % 2 = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := two (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at this
      omega
  obtain ⟨j, y, hj⟩ := T'.surj (pt s p (τ 0 + 1) 0)
  have h3 : pt s p (τ 0 + 1) 0 = pt s p (τ j) (η j + y) := by
    rw [hj, pt, hτ j]; simp only [pt, add_smul]; abel
  have h4 := h2d.trans (T.inj h3)
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · have := up n; omega
  · have := down n; omega

/-- **An odd number of tours and an even shift**, on an even number of classes. -/
theorem isHamiltonDecomposableInto_of_odd_even' [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hd6 : 6 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (hc : c % 2 = 1) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) (hA : Apart s p q)
    {G : SimpleGraph A} (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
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
  obtain ⟨i, x1, x2⟩ := exists_long T T' hd hd6 hA hτ
  have go : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ (Y : ℕ) (n : ℤ), 3 ≤ Y → Y < d →
      ε * (τ i - τ (i + 1)) = Y + n * d → (Y + (η i - η (i + 1) + n)) % 2 = 0 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
    intro ε hε Y n Y3 Yd hY par
    obtain ⟨T₁, G₁⟩ := T.read hε (τ (i + 1)) (η (i + 1))
    have G₂ := graph_move (s := s) (p := q) (i + 1)
    have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have ec : (ε * c) % 2 = 1 := by rcases hε with rfl | rfl <;> omega
    have enc : (n * (ε * c)) % 2 = n % 2 := by rw [Int.mul_emod, ec]; simp
    refine isHamiltonDecomposableInto_of_block T₁ (T'.move (i + 1)) (by omega) hm (by omega) hk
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
  have r3 := Int.emod_add_mul_ediv (τ (i + 1) - τ i) d
  have h2d : (d : ℤ) % 2 = 0 := by omega
  generalize (τ (i + 1) - τ i) % (d : ℤ) = x at *
  generalize (τ (i + 1) - τ i) / (d : ℤ) = n at *
  by_cases h : (x + (η i - η (i + 1) + n)) % 2 = 0
  · exact go (-1) (Or.inr rfl) x.toNat n (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg (by omega)]; linarith) (by omega)
  · exact go 1 (Or.inl rfl) (d - x).toNat (-n - 1) (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg (by omega)]; linarith) (by omega)

end LiftedTours
