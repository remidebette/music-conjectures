module

public import MusicConjectures.Paths.FibreTours

/-!
# The fibres in one piece

The third colour starts as one cycle of four places in each fibre. The run of switches along the
first tour joins the fibres `0, …, m`. From each other fibre, one switch along the second tour
leads to the next fibre of that tour. The fibres then form a tree, and the third colour is in
one piece (`fibres`).
-/

@[expose] public section

namespace FibreSwitches

open TurnBlocks

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4}

/-- A cycle of four places without one of its edges is in one piece. -/
theorem ring_table : ∀ (u : Fin 4 → Bool) (T x : Bool),
    (∀ t k, ¬ (t = T ∧ label t k = x) → u (plus (turnBy t) k) = u k) → ∀ k, u k = u 0 := by
  decide +kernel

/-- The fibres of the run. -/
def Near (f : ℕ → Fin 4 → A) (m : ℕ) (z : A) : Prop := ∃ i ≤ m, ∃ k, z = f i k

theorem Near.move (W : Wheel a b n P f h) {m : ℕ} {z : A} (hz : Near f m z) (v : Fin 4) :
    Near f m (z + spot a b v) := by
  obtain ⟨i, hi, k, rfl⟩ := hz
  exact ⟨i, hi, plus v k, (W.add i k v).symm⟩

theorem near_iff (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') {m : ℕ} (j : ℕ) (k l : Fin 4) :
    Near f m (g j k) ↔ Near f m (g j l) := by
  have key : ∀ k l, Near f m (g j k) → Near f m (g j l) := fun k l h1 => by
    have : g j l = g j k + spot a b (plus k l) := by
      rw [← W'.add, plus_diff]
    rw [this]
    exact h1.move W _
  exact ⟨key k l, key l k⟩

/-- **The third colour is in one piece.** `e` tells the switches along the second tour: none leaves
a fibre of the run, and one leaves each other fibre. -/
theorem fibres (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') {m : ℕ} (hm : m < n)
    {τ : ℕ → Bool} {e : Bool → A → Bool} (none_ : ∀ t z, Near f m z → e t z = false)
    (some_ : ∀ j, ¬ Near f m (g j 0) → ∃ T x, ∀ t k, e t (g j k) = true ↔ t = T ∧ label t k = x)
    {F : A → Bool} (go : ∀ t z, W.mark (run m τ) t z = true → F (P z) = F z)
    (go' : ∀ t z, e t z = true → F (P' z) = F z)
    (stay : ∀ t z, W.mark (run m τ) t z = false → W.mark (run m τ) t (P.symm z) = false →
      e t z = false → e t (P'.symm z) = false → F (z + along a b t) = F z) (z z' : A) :
    F z = F z' := by
  -- the switches of the run stay among its fibres
  have far : ∀ t z, ¬ Near f m z → W.mark (run m τ) t z = false ∧
      W.mark (run m τ) t (P.symm z) = false := by
    intro t z hz
    obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    have hi' : m < i := by
      by_contra h1
      exact hz ⟨i, by omega, k, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [W.back, W.mark_at _ hi, W.mark_at _ (by omega)]
    simp only [run, decide_eq_false_iff_not, not_and]
    exact ⟨fun h1 => absurd h1 (by omega), fun h1 => absurd h1 (by omega)⟩
  -- the start of the second tour from a fibre of the run
  obtain ⟨j₀, hj₀, k₀, start⟩ := W'.exists_at (f 0 0)
  have near₀ : Near f m (g j₀ 0) :=
    (near_iff W W' j₀ k₀ 0).1 (start ▸ ⟨0, Nat.zero_le _, 0, rfl⟩)
  -- a fibre outside the run is in one piece
  have outside : ∀ d, ¬ Near f m (g (j₀ + d) 0) → ∀ k, F (g (j₀ + d) k) = F (g (j₀ + d) 0) := by
    intro d
    induction d with
    | zero => exact fun h1 => absurd near₀ h1
    | succ d ih =>
      intro h1
      rw [← Nat.add_assoc] at h1 ⊢
      obtain ⟨T, x, hT⟩ := some_ _ h1
      refine ring_table (fun k => F (g (j₀ + d + 1) k)) T x fun t k h2 => ?_
      have h3 : ¬ Near f m (g (j₀ + d + 1) k) := fun h3 => h1 ((near_iff W W' _ k 0).1 h3)
      cases h4 : e t (g (j₀ + d) k)
      · change F (g (j₀ + d + 1) (plus (turnBy t) k)) = F (g (j₀ + d + 1) k)
        rw [← W'.along_eq]
        exact stay t _ (far t _ h3).1 (far t _ h3).2
          (Bool.eq_false_iff.2 fun h5 => h2 ((hT t k).1 h5)) (by rw [W'.back]; exact h4)
      · have h5 : ¬ Near f m (g (j₀ + d) 0) := fun h5 => by
          rw [none_ t _ ((near_iff W W' _ 0 k).1 h5)] at h4
          exact Bool.false_ne_true h4
        obtain ⟨T', x', hT'⟩ := some_ _ h5
        have h6 := (hT' t k).1 h4
        have h7 : e t (g (j₀ + d) (plus (turnBy t) k)) = true :=
          (hT' t _).2 ⟨h6.1, by rw [label_plus, label_turnBy, Bool.false_xor, h6.2]⟩
        change F (g (j₀ + d + 1) (plus (turnBy t) k)) = F (g (j₀ + d + 1) k)
        rw [← W'.step, ← W'.step, go' t _ h4, go' t _ h7, ih h5, ih h5 k]
  have outside' : ∀ z, ¬ Near f m z → ∀ v, F (z + spot a b v) = F z := by
    intro z hz v
    obtain ⟨j, hj, k, rfl⟩ := W'.exists_at z
    obtain ⟨d, k', hd⟩ : ∃ d k', g j k = g (j₀ + d) k' := by
      refine ⟨j + n - j₀, plus h' k, ?_⟩
      rw [show j₀ + (j + n - j₀) = j + n by omega, W'.turn, plus_twice]
    rw [hd] at hz ⊢
    have h1 : ¬ Near f m (g (j₀ + d) 0) := fun h1 => hz ((near_iff W W' _ 0 k').1 h1)
    rw [← W'.add, outside d h1, outside d h1 k']
  -- a fibre of the run is in one piece, from the last to the first
  have inside : ∀ d ≤ m, ∀ k, F (f (m - d) k) = F (f (m - d) 0) := by
    have piece : ∀ d ≤ m, ∀ (T x : Bool), (∀ t k, W.mark (run m τ) t (P.symm (f (m - d) k)) = true →
          t = T ∧ label t k = x) → (∀ t k, W.mark (run m τ) t (f (m - d) k) = true →
          F (f (m - d) (plus (turnBy t) k)) = F (f (m - d) k)) →
        ∀ k, F (f (m - d) k) = F (f (m - d) 0) := by
      intro d hd T x h1 h2
      refine ring_table (fun k => F (f (m - d) k)) T x fun t k h3 => ?_
      have n1 : Near f m (f (m - d) k) := ⟨m - d, by omega, k, rfl⟩
      cases h4 : W.mark (run m τ) t (f (m - d) k)
      · cases h5 : e t (P'.symm (f (m - d) k))
        · rw [← W.along_eq]
          exact stay t _ h4 (Bool.eq_false_iff.2 fun h6 => h3 (h1 t k h6)) (none_ t _ n1) h5
        · have h6 : ¬ Near f m (P'.symm (f (m - d) k)) := fun h6 => by
            rw [none_ t _ h6] at h5
            exact Bool.false_ne_true h5
          obtain ⟨j, hj, l, hl⟩ := W'.exists_at (P'.symm (f (m - d) k))
          rw [hl] at h5 h6
          have h7 : f (m - d) k = P' (g j l) := by rw [← hl, Equiv.apply_symm_apply]
          obtain ⟨T', x', hT'⟩ := some_ j fun h8 => h6 ((near_iff W W' _ 0 l).1 h8)
          have h8 := (hT' t l).1 h5
          have h9 : e t (g j (plus (turnBy t) l)) = true :=
            (hT' t _).2 ⟨h8.1, by rw [label_plus, label_turnBy, Bool.false_xor, h8.2]⟩
          rw [← W.along_eq, h7, W'.step, W'.along_eq, ← W'.step, ← W'.step, go' t _ h5,
            go' t _ h9, W'.add, outside' _ h6]
      · exact h2 t k h4
    intro d hd
    induction d with
    | zero =>
      have piece := piece 0 hd
      rw [Nat.sub_zero] at piece ⊢
      refine piece (decide ((m - 1) % 2 = 1)) (τ (m - 1)) (fun t k h1 => ?_) fun t k h1 => ?_
      · rcases Nat.eq_zero_or_pos m with rfl | h2
        · obtain ⟨i, hi, l, hl⟩ := W.exists_at (P.symm (f 0 k))
          rw [hl, W.mark_at _ hi] at h1
          simp [run] at h1
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [W.back, W.mark_at _ (by omega)] at h1
          simp only [run, decide_eq_true_eq] at h1
          exact h1.2
      · rw [W.mark_at _ hm] at h1
        simp [run] at h1
    | succ d ih =>
      have ih := ih (by omega)
      have next : m - d = m - (d + 1) + 1 := by omega
      refine piece _ hd (decide ((m - (d + 1) - 1) % 2 = 1)) (τ (m - (d + 1) - 1))
        (fun t k h1 => ?_) fun t k h1 => ?_
      · rcases Nat.eq_zero_or_pos (m - (d + 1)) with h2 | h2
        · -- the gap before the fibre 0 is the last one, outside the run
          rw [h2] at h1
          have h3 : f 0 k = f (n - 1 + 1) (plus h k) := by
            rw [show n - 1 + 1 = 0 + n by omega, W.turn, plus_twice]
          rw [h3, W.back, W.mark_at _ (by omega)] at h1
          simp only [run, decide_eq_true_eq] at h1
          omega
        · obtain ⟨i, hi⟩ : ∃ i, m - (d + 1) = i + 1 := ⟨m - (d + 1) - 1, by omega⟩
          rw [hi] at h1 ⊢
          rw [W.back, W.mark_at _ (by omega)] at h1
          simp only [run, decide_eq_true_eq] at h1
          exact h1.2
      · have h2 : W.mark (run m τ) t (f (m - (d + 1)) (plus (turnBy t) k)) = true := by
          rw [← W.along_eq, W.mark_symm]
          exact h1
        rw [← go t _ h1, ← go t _ h2, W.step, W.step, ← next, ih, ih k]
  have inside' : ∀ i ≤ m, ∀ k, F (f i k) = F (f i 0) := fun i hi => by
    have := inside (m - i) (by omega)
    rwa [show m - (m - i) = i by omega] at this
  -- the fibres of the run together
  have main : ∀ i ≤ m, ∀ k, F (f i k) = F (f 0 0) := by
    intro i
    induction i with
    | zero => exact inside' 0
    | succ i ih =>
      intro hi k
      have h1 : W.mark (run m τ) (decide (i % 2 = 1))
          (f i (spin (decide (i % 2 = 1)) false (τ i))) = true := by
        rw [W.mark_at _ (by omega)]
        simp only [run, label_spin, decide_eq_true_eq, and_true]
        omega
      have h2 := go _ _ h1
      rw [W.step, inside' _ hi, ih (by omega)] at h2
      rw [inside' _ hi, h2]
  -- from each other fibre to the next one of the second tour
  have rest : ∀ d j, Near f m (g (j + d) 0) → ∀ k, F (g j k) = F (f 0 0) := by
    intro d
    induction d with
    | zero =>
      intro j h1 k
      obtain ⟨i, hi, l, hl⟩ := (near_iff W W' _ 0 k).1 h1
      rw [Nat.add_zero] at hl
      rw [hl, main i hi]
    | succ d ih =>
      intro j h1 k
      by_cases h2 : Near f m (g j k)
      · obtain ⟨i, hi, l, hl⟩ := h2
        rw [hl, main i hi]
      · obtain ⟨T, x, hT⟩ := some_ j fun h3 => h2 ((near_iff W W' _ 0 k).1 h3)
        have h3 := (hT T (spin T false x)).2 ⟨rfl, label_spin _ _ _⟩
        have h4 := go' _ _ h3
        rw [W'.step, ih (j + 1) (by rwa [show j + 1 + d = j + (d + 1) by omega])] at h4
        rw [h4]
        have h5 := outside' _ h2 (plus k (spin T false x))
        rw [← W'.add, plus_diff] at h5
        exact h5.symm
  have all : ∀ z, F z = F (f 0 0) := by
    intro z
    obtain ⟨j, hj, k, rfl⟩ := W'.exists_at z
    refine rest (j₀ + n - j) j ?_ k
    rw [show j + (j₀ + n - j) = j₀ + n by omega, W'.turn]
    exact (near_iff W W' _ 0 _).1 near₀
  rw [all z, all z']

end FibreSwitches
