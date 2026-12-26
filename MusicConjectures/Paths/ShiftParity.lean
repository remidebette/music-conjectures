module

public import MusicConjectures.Paths.LiftedParity

/-!
# The parity of the two shifts

Two tours modulo the step `s` (`LiftedTours.lean`) that share the edges of `r` and `t`, with `s` of
even order. Let `e` be an element with `d • e = c₀ • s`, `c₀` odd, whose multiples `0, e, …` meet
the `d` classes once, and let `r = a • e` and `t = b • e`. On a note clock `e` is the note 1.

* `exists_label`: a labelling modulo 2 that goes up by one with `s`.
* `sum_label`: its change round a tour is the shift, counted by the edges of `r` and of `t`.
* **`shift_add_eq`**: the two shifts have the sum `a + b` modulo 2, since each class has one edge of
  `r` and one of `t` upwards, whatever the two tours are.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

theorem label_zsmul {f : A → ZMod 2} (hf : ∀ x, f (x + s) = f x + 1) (x : A) (z : ℤ) :
    f (x + z • s) = f x + z := by
  induction z with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, hf, ih]; push_cast; ring
  | pred n ih =>
    have := hf (x + (-(n : ℤ) - 1) • s)
    rw [add_assoc, ← add_one_zsmul, sub_add_cancel, ih] at this
    rw [← sub_eq_iff_eq_add.2 this]; push_cast; ring

/-- A labelling that goes up by one with `s`. -/
theorem exists_label (T : Tour s m d p c) (hd : 0 < d) (hm : m % 2 = 0) :
    ∃ f : A → ZMod 2, ∀ x, f (x + s) = f x + 1 := by
  choose i y h using T.surj
  refine ⟨fun x => ((y x + i x / d * c : ℤ) : ZMod 2), fun x => ?_⟩
  have h1 : pt s p (i (x + s)) (y (x + s)) = pt s p (i x) (y x + 1) := by
    rw [← h (x + s), ← pt_add, ← h x]
  obtain ⟨n, hn⟩ := T.inj h1
  have e : i (x + s) = i x + n * d := by linarith
  rw [e, T.pt_shift, T.pt_eq] at h1
  have h2 : (2 : ℤ) ∣ y (x + s) + n * c - (y x + 1) :=
    (show (2 : ℤ) ∣ m by exact_mod_cast Nat.dvd_of_mod_eq_zero hm).trans h1
  simp only
  rw [e, Int.add_mul_ediv_right _ _ (by omega : (d : ℤ) ≠ 0), ← sub_eq_zero]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2
  push_cast at h3 ⊢
  linear_combination h3

/-- The change of a labelling round a tour. -/
theorem sum_around (T : Tour s m d p c) {f : A → ZMod 2} (hf : ∀ x, f (x + s) = f x + 1) :
    ∑ i ∈ Finset.range d, (f (p ((i : ℤ) + 1)) - f (p i)) = c := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (f (p ((i : ℤ) + 1)) - f (p i)) = f (p n) - f (p 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h1 := T.shift 0
  rw [zero_add] at h1
  rw [h, h1, label_zsmul hf]; ring

open Classical in
/-- The change of `f` along the edge of `u` upwards at `x`, if `K` has it. -/
noncomputable def up (K : SimpleGraph A) (f : A → ZMod 2) (u x : A) : ZMod 2 :=
  if K.Adj x (x + u) then f (x + u) - f x else 0

/-- The shift, counted by the edges of `r` and of `t` upwards. -/
theorem sum_label (T : Tour s m d p c) (hd : 3 ≤ d) {f : A → ZMod 2}
    (hf : ∀ x, f (x + s) = f x + 1) {r t : A} (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) (le : graph s p ≤ circulantGraph {r, t}) :
    ∑ i ∈ Finset.range d, (up (graph s p) f r (p i) + up (graph s p) f t (p i)) = c := by
  classical
  have p0 : ∀ i : ℤ, pt s p i 0 = p i := fun i => by simp [pt]
  let U : A → ℤ → ZMod 2 := fun u i => if p (i + 1) = p i + u then f (p i + u) - f (p i) else 0
  let V : A → ℤ → ZMod 2 := fun u i =>
    if p i = p (i + 1) + u then f (p (i + 1) + u) - f (p (i + 1)) else 0
  have two : ∀ a b : ZMod 2, a - b = b - a := by decide
  have step : ∀ i : ℤ, f (p (i + 1)) - f (p i) = U r i + V r i + (U t i + V t i) := by
    intro i
    have h := le ((graph_adj T hd (i := i) (y := 0)).2 (Or.inl rfl))
    rw [p0, p0] at h
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    obtain ⟨w, hw⟩ : ∃ w, p (i + 1) = p i + w := ⟨p (i + 1) - p i, by abel⟩
    simp only [U, V]
    rw [hw] at h ⊢
    simp only [add_right_inj, add_assoc, left_eq_add]
    have h := h.2
    rw [show p i - (p i + w) = -w by abel, show p i + w - p i = w by abel] at h
    have e1 : r + r ≠ 0 := r2
    rcases h with (h | h) | (h | h)
    · obtain rfl : w = -r := by rw [← h, neg_neg]
      rw [ite_eq_right (fun h => r2 (neg_eq_iff_add_eq_zero.1 h)), ite_eq_left (by simp),
        ite_eq_right (fun h => h2 (neg_eq_iff_add_eq_zero.1 h)),
        ite_eq_right (fun h => h1 (by rw [neg_add_eq_zero] at h; exact h))]
      simp [two]
    · obtain rfl : w = -t := by rw [← h, neg_neg]
      rw [ite_eq_right (fun h => h2 (by rw [add_comm]; exact neg_eq_iff_add_eq_zero.1 h)),
        ite_eq_right (fun h => h1 (by rw [neg_add_eq_zero] at h; exact h.symm)),
        ite_eq_right (fun h => t2 (neg_eq_iff_add_eq_zero.1 h)), ite_eq_left (by simp)]
      simp [two]
    · subst h
      rw [ite_eq_left rfl, ite_eq_right r2, ite_eq_right h1, ite_eq_right h2]; simp
    · subst h
      rw [ite_eq_right h1.symm, ite_eq_right (fun h => h2 (by rwa [add_comm] at h)),
        ite_eq_left rfl, ite_eq_right t2]; simp
  have adj : ∀ u : A, u + u ≠ 0 → ∀ i : ℤ, up (graph s p) f u (p i) = U u i + V u (i - 1) := by
    intro u hu i
    have h : (graph s p).Adj (p i) (p i + u) ↔ p (i + 1) = p i + u ∨ p (i - 1) = p i + u := by
      have := graph_adj T hd (i := i) (y := 0) (w := p i + u)
      rw [p0, p0, p0] at this
      rw [this, eq_comm, eq_comm (a := p i + u) (b := p (i - 1))]
    have no : ¬ (p (i + 1) = p i + u ∧ p (i - 1) = p i + u) := by
      rintro ⟨h1, h2⟩
      refine T.pt_ne hd (i - 1) 0 0 (k := 2) (by omega) (by omega) (by omega) ?_
      rw [show i - 1 + 2 = i + 1 by ring, p0, p0, h1, h2]
    simp only [U, V, up, h, sub_add_cancel]
    by_cases h1 : p (i + 1) = p i + u <;> by_cases h2 : p (i - 1) = p i + u
    · exact absurd ⟨h1, h2⟩ no
    all_goals simp [h1, h2]
  have turn : ∀ u, ∑ i ∈ Finset.range d, V u ((i : ℤ) - 1) = ∑ i ∈ Finset.range d, V u i := by
    intro u
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by push_cast; rw [add_sub_cancel_right]
    · have h1 := T.shift (-1)
      have h2 := T.shift 0
      push_cast at h1 h2 ⊢
      rw [show (-1 : ℤ) + (n + 1) = n by ring] at h1
      simp only [V]
      rw [show (n : ℤ) + 1 = 0 + (n + 1) by ring, h2, h1, show (-1 : ℤ) + 1 = 0 by ring,
        add_right_comm _ (c • s) u, label_zsmul hf, label_zsmul hf]
      simp only [add_left_inj, add_sub_add_right_eq_sub]
  rw [← sum_around T hf, Finset.sum_congr rfl fun i _ => step (i : ℕ)]
  simp only [adj r r2, adj t t2, Finset.sum_add_distrib, turn]

/-- An edge of a tour, moved by `s`. -/
theorem graph_zsmul (T : Tour s m d p c) (hd : 3 ≤ d) (x u : A) (z : ℤ) :
    (graph s p).Adj (x + z • s) (x + z • s + u) ↔ (graph s p).Adj x (x + u) := by
  obtain ⟨i, y, rfl⟩ := T.surj x
  have e : pt s p i y + z • s = pt s p i (y + z) := by simp only [pt, add_smul]; abel
  rw [e, graph_adj T hd, graph_adj T hd]
  simp only [pt, add_smul]
  constructor <;> rintro (h | h)
  · exact Or.inl (add_right_cancel (b := z • s) (by
      rw [add_right_comm, add_assoc _ (y • s), h]; abel))
  · exact Or.inr (add_right_cancel (b := z • s) (by
      rw [add_right_comm, add_assoc _ (y • s), h]; abel))
  · exact Or.inl (by rw [← add_assoc, add_right_comm, h]; abel)
  · exact Or.inr (by rw [← add_assoc, add_right_comm, h]; abel)

theorem up_zsmul (T : Tour s m d p c) (hd : 3 ≤ d) {f : A → ZMod 2}
    (hf : ∀ x, f (x + s) = f x + 1) (u x : A) (z : ℤ) :
    up (graph s p) f u (x + z • s) = up (graph s p) f u x := by
  have e : f (x + z • s + u) - f (x + z • s) = f (x + u) - f x := by
    rw [add_right_comm, label_zsmul hf, label_zsmul hf, add_sub_add_right_eq_sub]
  have h := graph_zsmul T hd x u z
  unfold up
  by_cases h1 : (graph s p).Adj x (x + u)
  · rw [ite_eq_left h1, ite_eq_left (h.2 h1), e]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.1 h2)]

/-- **The sum of the two shifts**, modulo 2. -/
theorem shift_add_eq (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : m % 2 = 0)
    {e r t : A} {c₀ : ℤ} (E : Tour s m d (fun i => i • e) c₀) (hc₀ : c₀ % 2 = 1) {a b : ℕ}
    (ha : r = a • e) (hb : t = b • e) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) (D : Disjoint (graph s p) (graph s q))
    (hG : graph s p ⊔ graph s q = circulantGraph {r, t}) : (c + c' - a - b) % 2 = 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_label T (by omega) hm
  have s1 := sum_label T hd hf r2 t2 h1 h2 (hG ▸ le_sup_left)
  have s2 := sum_label T' hd hf r2 t2 h1 h2 (hG ▸ le_sup_right)
  rw [sum_classes T E (by omega) (fun x => up (graph s p) f r x + up (graph s p) f t x)
    fun x z => by simp only [up_zsmul T hd hf]] at s1
  rw [sum_classes T' E (by omega) (fun x => up (graph s q) f r x + up (graph s q) f t x)
    fun x z => by simp only [up_zsmul T' hd hf]] at s2
  have both : ∀ u : A, u ≠ 0 → (u = r ∨ u = t) → ∀ x,
      up (graph s p) f u x + up (graph s q) f u x = f (x + u) - f x := by
    intro u hu hu' x
    have h4 : (graph s p ⊔ graph s q).Adj x (x + u) := by
      rw [hG, circulantGraph_adj]
      exact ⟨fun h => hu (left_eq_add.1 h), Or.inr (by rcases hu' with rfl | rfl <;> simp)⟩
    simp only [up]
    by_cases h5 : (graph s p).Adj x (x + u)
    · rw [ite_eq_left h5, ite_eq_right (disjoint_left.1 D _ _ h5), add_zero]
    · rw [ite_eq_right h5, ite_eq_left (h4.resolve_left h5), zero_add]
  -- the change of `f` under `n • e`, over all classes
  have go : ∀ n : ℕ, ∑ i ∈ Finset.range d, (f ((i : ℤ) • e + n • e) - f ((i : ℤ) • e)) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 : ∑ i ∈ Finset.range d, (f ((i : ℤ) • e + (n + 1) • e) - f ((i : ℤ) • e + n • e)) =
          1 := by
        have h4 : ∀ k : ℕ, ∑ i ∈ Finset.range k,
            (f ((i : ℤ) • e + (n + 1) • e) - f ((i : ℤ) • e + n • e)) =
              f ((k : ℤ) • e + n • e) - f (n • e) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, show ((k + 1 : ℕ) : ℤ) • e + n • e =
              (k : ℤ) • e + (n + 1) • e by push_cast; module]
            ring
        have h5 := E.shift 0
        simp only [zero_add, zero_smul] at h5
        rw [h4, h5, add_comm, label_zsmul hf, add_sub_cancel_left, ← Int.cast_one,
          ZMod.intCast_eq_intCast_iff']
        exact hc₀
      rw [Nat.cast_succ, ← ih, ← h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  have r0 : r ≠ 0 := fun h => r2 (by rw [h, add_zero])
  have t0 : t ≠ 0 := fun h => t2 (by rw [h, add_zero])
  have h3 : ((c + c' : ℤ) : ZMod 2) = ((a + b : ℤ)) := by
    rw [Int.cast_add, ← s1, ← s2, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun i : ℕ => (f ((i : ℤ) • e + a • e) - f ((i : ℤ) • e)) +
      (f ((i : ℤ) • e + b • e) - f ((i : ℤ) • e))) fun i _ => ?_]
    · rw [Finset.sum_add_distrib, go, go]; push_cast; ring
    rw [← ha, ← hb, ← both r r0 (Or.inl rfl), ← both t t0 (Or.inr rfl)]; ring
  have := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 h3
  push_cast at this
  omega

end LiftedTours
