module

public import MusicConjectures.Paths.ExtraRow
public import MusicConjectures.Paths.LiftedIndexSix

/-!
# A step of index 4, the two others in the same class

Three steps `s`, `r`, `t` generate a finite commutative group, the multiples of `s` have index 4,
and `r - t` is one of them. So `4 r = a s` and `t = r + b s`, and both `r` and `t` go through the
classes in the order 0, 1, 2, 3.

* **The tours** (`isHamiltonDecomposableInto_of_shared`). The first takes `t` in every second gap,
  or in one gap of four, and the second takes the others. The shifts are `a + 2 b` twice, or `a + b`
  and `a + 3 b`. If the order `m` of `s` is odd, or `a` and `b` are not both even, one of the two
  ways gives shifts that are not multiples of `m` and have an odd greatest common divisor with it.
* **The exchanges** (`fourB`, `isHamiltonDecomposableInto_of_turn`). The bundles have `2 k + 1` and
  `2 j + 1` tours, `1 ≤ j ≤ k`. The first makes a block in the gaps 0 and 1 and one exchange more in
  the gap 3. The second makes a block in the gaps 2 and 3. In the column 0 the single exchange is
  just below the block of the second tour. It joins both sides of a cut, and all pieces of the
  columns follow from it (`four_columns`).
* `a`, `b` and `m` even: `LiftedSameClassEven.lean`.

Main result.

* **`isHamiltonDecomposableInto_of_same_class_four`**: three Hamilton cycles, for every such group.
  **`..._of_opposite_class_four`**: the same if `r + t` is a multiple of `s`.
* **`isHamiltonDecomposableInto_of_even_index_four_le`**: with the earlier files, for every even
  index 4 or more and every order of `s`, when neither `2 r` nor `2 t` is a multiple of `s`. For an
  index of 4 this makes `r` and `t` equal or opposite modulo `s`.

The blocks are those of C. Fan, D. R. Lick and J. Liu, Discrete Math. 158 (1996) 49–62, Section 3
pp. 55–61. The choice of the tours and of the single exchange is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

/-! ### The columns -/

/-- **Four columns become one.** `σ` is the column 3, read so that the block of the second tour
starts at the height 0. -/
theorem four_columns {α : Type*} {m k j : ℕ} {c e : ℤ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (c1 : 2 * k + 1 ≤ c) (c2 : c + (2 * k + 1) ≤ m) (e1 : 2 * j + 1 ≤ e) (e2 : e ≤ m)
    {f₀ f₁ f₂ σ : ℤ → α} (p₁ : f₁ m = f₁ 0) (p₂ : f₂ m = f₂ 0) (pσ : σ m = σ 0)
    (a₀ : ∀ i : ℕ, i < k → f₀ (2 * i) = f₁ (2 * i) ∧ f₀ (2 * i + 1) = f₁ (2 * i + 1))
    (a₁ : ∀ i : ℕ, i < k → f₁ (2 * i + 1) = f₂ (2 * i + 1) ∧ f₁ (2 * i + 2) = f₂ (2 * i + 2))
    (b₀ : ∀ i : ℕ, i < j → f₂ (2 * i) = σ (2 * i) ∧ f₂ (2 * i + 1) = σ (2 * i + 1))
    (b₁ : ∀ i : ℕ, i < j → σ (2 * i + 1) = f₀ (c + (2 * i + 1)) ∧
      σ (2 * i + 2) = f₀ (c + (2 * i + 2)))
    (l : σ (e - 1) = f₀ (c - 1) ∧ σ e = f₀ c)
    (v₀ : ∀ y : ℤ, 0 ≤ y → y < m → (y < 2 * k → y % 2 = 1) → y ≠ c - 1 →
      (c < y → y < c + 2 * j → (y - c) % 2 = 0) → f₀ y = f₀ (y + 1))
    (v₁ : ∀ y : ℤ, 2 * k ≤ y → y < m → f₁ y = f₁ (y + 1))
    (v₂ : ∀ y : ℤ, 0 ≤ y → y < m → (y < 2 * k → y % 2 = 0) → (y < 2 * j → y % 2 = 1) →
      f₂ y = f₂ (y + 1))
    (vσ : ∀ y : ℤ, 2 * j ≤ y → y < m → y ≠ e - 1 → σ y = σ (y + 1)) :
    ∀ y : ℤ, 0 ≤ y → y ≤ m → f₀ y = f₀ 0 ∧ f₁ y = f₀ 0 ∧ f₂ y = f₀ 0 ∧ σ y = f₀ 0 := by
  -- a stretch without cuts
  have run : ∀ {f : ℤ → α} {u w : ℤ}, (∀ y, u ≤ y → y < w → f y = f (y + 1)) →
      ∀ y, u ≤ y → y ≤ w → f y = f u := by
    intro f u w h y h1 h2
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = u + n := ⟨(y - u).toNat, by omega⟩
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at h2 ⊢
      rw [← ih (by omega) (by omega), h (u + n) (by omega) (by omega), add_assoc]
  have half : ∀ y : ℤ, 0 ≤ y → ∃ i : ℕ, y = 2 * i ∨ y = 2 * i + 1 := fun y h =>
    ⟨(y / 2).toNat, by omega⟩
  have half' : ∀ y : ℤ, 1 ≤ y → ∃ i : ℕ, y = 2 * i + 1 ∨ y = 2 * i + 2 := fun y h =>
    ⟨((y - 1) / 2).toNat, by omega⟩
  -- the exchanges, height by height
  have A₀ : ∀ y : ℤ, 0 ≤ y → y < 2 * k → f₀ y = f₁ y := fun y h1 h2 => by
    obtain ⟨i, rfl | rfl⟩ := half y h1
    exacts [(a₀ i (by omega)).1, (a₀ i (by omega)).2]
  have A₁ : ∀ y : ℤ, 1 ≤ y → y ≤ 2 * k → f₁ y = f₂ y := fun y h1 h2 => by
    obtain ⟨i, rfl | rfl⟩ := half' y h1
    exacts [(a₁ i (by omega)).1, (a₁ i (by omega)).2]
  have B₀ : ∀ y : ℤ, 0 ≤ y → y < 2 * j → f₂ y = σ y := fun y h1 h2 => by
    obtain ⟨i, rfl | rfl⟩ := half y h1
    exacts [(b₀ i (by omega)).1, (b₀ i (by omega)).2]
  have B₁ : ∀ y : ℤ, 1 ≤ y → y ≤ 2 * j → σ y = f₀ (c + y) := fun y h1 h2 => by
    obtain ⟨i, rfl | rfl⟩ := half' y h1
    exacts [(b₁ i (by omega)).1, (b₁ i (by omega)).2]
  -- the column 0 from 1 to `c - 1`
  have low : ∀ y : ℤ, 1 ≤ y → y < c - 1 → f₀ y = f₀ (y + 1) := by
    intro y h1 h2
    by_cases h3 : y < 2 * k ∧ y % 2 = 0
    · rcases lt_or_ge y (2 * j) with h4 | h4
      · rw [A₀ y (by omega) h3.1, A₁ y h1 (by omega), B₀ y (by omega) h4, B₁ y h1 h4.le,
          A₀ (y + 1) (by omega) (by omega), A₁ (y + 1) (by omega) (by omega),
          B₀ (y + 1) (by omega) (by omega), B₁ (y + 1) (by omega) (by omega),
          v₀ (c + y) (by omega) (by omega) (by omega) (by omega) (by omega), add_assoc]
      · rw [A₀ y (by omega) h3.1, A₁ y h1 (by omega), A₀ (y + 1) (by omega) (by omega),
          A₁ (y + 1) (by omega) (by omega),
          v₂ y (by omega) (by omega) (fun _ => h3.2) (by omega)]
    · exact v₀ y (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the single exchange joins both sides of the cut at `c - 1`
  have one : f₀ 1 = f₀ c := by
    rw [A₀ 1 (by omega) (by omega), A₁ 1 le_rfl (by omega), B₀ 1 (by omega) (by omega),
      B₁ 1 le_rfl (by omega), ← v₀ c (by omega) (by omega) (by omega) (by omega) (by omega)]
  have cut : f₀ (c - 1) = f₀ c := by rw [run low (c - 1) (by omega) le_rfl, one]
  have tail : ∀ y : ℤ, 2 * j ≤ y → y ≤ m → σ y = σ (2 * j) := run fun y h1 h2 => by
    by_cases h3 : y = e - 1
    · rw [h3, l.1, cut, sub_add_cancel, l.2]
    · exact vσ y h1 h2 h3
  have zero : f₀ 0 = f₀ c := by
    have h1 := run (f := f₁) v₁ m (by omega) le_rfl
    have h2 := run (f := f₂) (u := 2 * k) (w := m) (fun y h1 h2 => v₂ y (by omega) h2 (by omega)
      (by omega)) m (by omega) le_rfl
    rw [A₀ 0 le_rfl (by omega), ← p₁, h1, A₁ _ (by omega) le_rfl, ← h2, p₂,
      B₀ 0 le_rfl (by omega), ← pσ, tail m (by omega) le_rfl, ← tail e (by omega) e2, l.2]
  have full₀ : ∀ y : ℤ, 0 ≤ y → y ≤ m → f₀ y = f₀ 0 := by
    have up : ∀ y : ℤ, 1 ≤ y → y ≤ c - 1 → f₀ y = f₀ 0 := fun y h1 h2 => by
      rw [run low y h1 h2, one, zero]
    have mid : ∀ y : ℤ, 1 ≤ y → y ≤ 2 * j → σ y = f₀ 0 := by
      intro y h1 h2
      rcases eq_or_lt_of_le h2 with rfl | h2
      · rw [← tail e (by omega) e2, l.2, zero]
      · rw [← B₀ y (by omega) h2, ← A₁ y h1 (by omega), ← A₀ y (by omega) (by omega),
          up y h1 (by omega)]
    have top := run (f := f₀) (u := c + 2 * j) (w := m) fun y h1 h2 =>
      v₀ y (by omega) h2 (by omega) (by omega) (by omega)
    intro y h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rfl
    rcases le_or_gt y (c - 1) with h3 | h3
    · exact up y h1 h3
    rcases le_or_gt y (c + 2 * j) with h4 | h4
    · rcases eq_or_lt_of_le (show c ≤ y by omega) with rfl | h5
      · exact zero.symm
      · have := B₁ (y - c) (by omega) (by omega)
        rwa [add_sub_cancel, mid _ (by omega) (by omega), eq_comm] at this
    · rw [top y h4.le h2, ← B₁ (2 * j) (by omega) le_rfl, mid _ (by omega) le_rfl]
  have full₁ : ∀ y : ℤ, 0 ≤ y → y ≤ m → f₁ y = f₀ 0 := by
    intro y h1 h2
    rcases lt_or_ge y (2 * k) with h3 | h3
    · rw [← A₀ y h1 h3, full₀ y h1 h2]
    · rw [run (f := f₁) v₁ y h3 h2, ← run (f := f₁) v₁ m (by omega) le_rfl, p₁,
        ← A₀ 0 le_rfl (by omega)]
  have full₂ : ∀ y : ℤ, 0 ≤ y → y ≤ m → f₂ y = f₀ 0 := by
    have h4 := run (f := f₂) (u := 2 * k) (w := m) fun y h1 h2 => v₂ y (by omega) h2 (by omega)
      (by omega)
    have pos : ∀ y : ℤ, 1 ≤ y → y ≤ m → f₂ y = f₀ 0 := fun y h1 h2 => by
      rcases le_or_gt y (2 * k) with h3 | h3
      · rw [← A₁ y h1 h3, full₁ y (by omega) h2]
      · rw [h4 y h3.le h2, ← A₁ _ (by omega) le_rfl, full₁ _ (by omega) (by omega)]
    intro y h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [← p₂, pos m (by omega) le_rfl]
    · exact pos y h1 h2
  intro y h1 h2
  refine ⟨full₀ y h1 h2, full₁ y h1 h2, full₂ y h1 h2, ?_⟩
  rcases lt_or_ge y (2 * j) with h3 | h3
  · rw [← B₀ y h1 h3, full₂ y h1 h2]
  · rw [tail y h3 h2, ← tail e (by omega) e2, l.2, zero]

/-! ### The exchanges -/

variable {A : Type v} [AddCommGroup A] {s r t : A} {m k j : ℕ} {c c' e : ℤ} {p q : ℤ → A}

/-- The heights of the first tour: a block in the gaps 0 and 1, and the height `-1` in the
gap 3. -/
def fourB (m k g : ℕ) (y : ℤ) : Prop :=
  g = 0 ∧ Ev m k y ∨ g = 1 ∧ Od m k y ∨ g = 3 ∧ (m : ℤ) ∣ y + 1

theorem heights_fourB (hk : 1 ≤ k) (c1 : 2 * k + 1 ≤ c) (c2 : c + (2 * k + 1) ≤ m) :
    Heights m 4 c (fourB m k) where
  per g y y' h h' := by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.per h⟩
    · exact Or.inr (Or.inl ⟨h1, h2.per h⟩)
    · exact Or.inr (Or.inr ⟨h1, by convert Int.dvd_sub h2 h using 1; ring⟩)
  up g _ y := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    any_goals omega
    · exact ev_up (by omega) h2 h4
    · exact od_up (by omega) h2 h4
    · have := small (Int.dvd_sub h4 h2) (by omega) (by omega); omega
  side g _ y := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    any_goals omega
    exact ev_od (by omega) h2 h4
  wrap y := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    any_goals omega
    obtain ⟨i, hi, h4⟩ := h4
    have := small (Int.dvd_sub h4 h2) (by omega) (by omega)
    omega

theorem connected_fourB (T : Tour s m 4 p c) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (hg : Int.gcd c m = 2 * k + 1) (H : Heights m 4 c (fourB m k)) :
    (graph s p \ rungs s p (squares (4 : ℕ) c (fourB m k)) ⊔
      posts s p (squares (4 : ℕ) c (fourB m k))).Connected := by
  refine connected_of_labels T H (by omega) hm fun β per wrap straight turn =>
    rows_extra β _ (g₀ := 3) (h := -(2 * k + 1 : ℕ)) hk (by omega) hg per wrap straight turn
      (fun y => ?_) (fun y => ?_) (Int.dvd_neg.2 (dvd_refl _)) (by omega) (by omega) (fun y => ?_)
      (fun g h1 h2 => by omega) (fun _ => none) rfl rfl fun g h1 h2 => Trans.idle _ fun y => ?_
  · simp [fourB, Ev]
  · simp [fourB, Od]
  · rw [show y - (-((2 * k + 1 : ℕ) : ℤ) + 2 * k) = y + 1 by push_cast; ring]
    simp [fourB]
  · unfold fourB; omega

/-! ### Joining -/

/-- **Two tours of four classes**, the columns 0, 1, 2 of the second over the columns 2, 3, 4 of the
first, with the heights 0, `-e`, 0. -/
theorem isHamiltonDecomposableInto_of_four [Finite A] (T : Tour s m 4 p c) (T' : Tour s m 4 q c')
    (hj : 1 ≤ j) (hjk : j ≤ k) (hg : Int.gcd c m = 2 * k + 1) (hg' : Int.gcd c' m = 2 * j + 1)
    (c1 : 2 * k + 1 ≤ c) (c2 : c + (2 * k + 1) ≤ m) (e1 : 2 * j + 1 ≤ e) (e2 : e ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G)
    (q0 : ∀ y, pt s q 0 y = pt s p (2 : ℕ) y) (q1 : ∀ y, pt s q 1 y = pt s p (3 : ℕ) (y - e))
    (q2 : ∀ y, pt s q 2 y = pt s p (0 : ℕ) (y + c)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have hm : 3 ≤ m := by omega
  have H := heights_fourB (by omega) c1 c2
  have H' := heights_pairs (d := 4) (c := c') (by omega) (show 2 * j < m by omega)
  set S := squares (4 : ℕ) c (fourB m k)
  set S' := squares (4 : ℕ) c' (pairs m j)
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < 4 → g' < 4 → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- the edges of `s` that each tour takes, seen in the first
  have own : ∀ g : ℕ, g < 4 → ∀ y, (posts s p S).Adj (pt s p g y) (pt s p g (y + 1)) →
      g = 0 ∧ (Ev m k y ∨ (m : ℤ) ∣ y - c + 1) ∨ g = 1 ∧ (Ev m k y ∨ Od m k y) ∨
        g = 2 ∧ Od m k y ∨ g = 3 ∧ (m : ℤ) ∣ y + 1 := by
    intro g hg y h
    rw [post_iff T H (by omega) hm] at h
    rcases h with h | h
    · rcases (squares_nat hg y).1 h with h | h | h
      exacts [Or.inl ⟨h.1, Or.inl h.2⟩, Or.inr (Or.inl ⟨h.1, Or.inr h.2⟩),
        Or.inr (Or.inr (Or.inr h))]
    · rcases Nat.eq_zero_or_pos g with rfl | h1
      · rw [squares_pred (by omega)] at h
        rcases h with h | h | h
        exacts [by omega, by omega, Or.inl ⟨rfl, Or.inr h.2⟩]
      · rw [show (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) by omega, squares_nat (by omega)] at h
        rcases h with h | h | h
        exacts [Or.inr (Or.inl ⟨by omega, Or.inl h.2⟩),
          Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)), by omega]
  have other : ∀ g : ℕ, g < 4 → ∀ y, (posts s q S').Adj (pt s p g y) (pt s p g (y + 1)) →
      g = 0 ∧ Od m j (y - c) ∨ g = 2 ∧ Ev m j y ∨ g = 3 ∧ (Ev m j (y + e) ∨ Od m j (y + e)) := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨y₀, ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ := posts_pairs T' (by omega) hm (by omega) h
    · rw [q0] at h5
      obtain ⟨rfl, h7⟩ := col hg (by omega) h5
      exact Or.inr (Or.inl ⟨rfl, h6.per (by rwa [← Int.dvd_neg, neg_sub])⟩)
    · rw [q1] at h5
      obtain ⟨rfl, h7⟩ := col hg (by omega) h5
      have h8 : (m : ℤ) ∣ y₀ - (y + e) := by rw [← Int.dvd_neg]; convert h7 using 1; ring
      exact Or.inr (Or.inr ⟨rfl, h6.imp (Ev.per h8) (Od.per h8)⟩)
    · rw [q2] at h5
      obtain ⟨rfl, h7⟩ := col hg (by omega) h5
      exact Or.inl ⟨rfl, h6.per (by rw [← Int.dvd_neg]; convert h7 using 1; ring)⟩
  have meet : ∀ v, (posts s p S).Adj v (v + s) → ¬ (posts s q S').Adj v (v + s) := by
    intro v h1 h2
    obtain ⟨i, y, rfl⟩ := T.surj v
    rw [T.pt_mod (by omega) i y, pt_add] at h1 h2
    have hg : (i % (4 : ℕ)).toNat < 4 := by omega
    generalize (i % (4 : ℕ)).toNat = g at *
    generalize y + _ = z at *
    rcases own g hg z h1 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;>
      rcases other _ hg z h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
    any_goals omega
    · obtain ⟨i', hi', h5⟩ := h5
      rcases h3 with ⟨i, hi, h3⟩ | h3
      · have := small (Int.dvd_sub h3 h5) (by omega) (by omega); omega
      · have := small (Int.dvd_sub h3 h5) (by omega) (by omega); omega
    · obtain ⟨i, hi, h3⟩ := h3
      obtain ⟨i', hi', h5⟩ := h5
      have := small (Int.dvd_sub h3 h5) (by omega) (by omega); omega
    · rcases h5 with ⟨i, hi, h5⟩ | ⟨i, hi, h5⟩ <;>
        have := small (Int.dvd_sub h5 h3) (by omega) (by omega) <;> omega
  have D' : Disjoint (posts s p S) (posts s q S') := by
    rw [disjoint_left]
    intro v v' h1 h2
    rcases (step_adj (T.step_ne hm)).1 (posts_le T hm h1) with rfl | rfl
    · exact meet v h1 h2
    · refine meet (v - s) ?_ ?_ <;> rw [sub_add_cancel]
      exacts [h1.symm, h2.symm]
  refine isHamiltonDecomposableInto_of_cuts T T' (by omega) hm (cut_squares T H (by omega))
    (cut_squares T' H' (by omega)) D hG D' (connected_fourB T hm (by omega) hg H)
    (connected_pairs T' (by omega) hm hj hg' (by omega)) ?_
  -- the columns
  set K := (circulantGraph {s} \ posts s p S ⊔ rungs s p S) \ posts s q S' ⊔ rungs s q S'
  let ρ : ℕ → ℤ → K.ConnectedComponent := fun g y => K.connectedComponentMk (pt s p g y)
  have per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y' := fun g y y' h' => by
    simp only [ρ]; rw [T.pt_eq.2 h']
  have wrap : ∀ y, ρ 4 y = ρ 0 (y + c) := fun y => by
    have := T.pt_shift 1 0 y
    rw [zero_add, one_mul, one_mul] at this
    simp only [ρ]; rw [this]; rfl
  have across : ∀ g : ℕ, g < 4 → ∀ y, fourB m k g y →
      ρ g y = ρ (g + 1) y ∧ ρ g (y + 1) = ρ (g + 1) (y + 1) := by
    intro g hg y hy
    have hy := (squares_nat (c := c) hg y).2 hy
    have go : ∀ z, (rungs s p S).Adj (pt s p g z) (pt s p (g + 1) z) → ρ g z = ρ (g + 1) z := by
      intro z hz
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inr ?_, fun h' => ?_⟩))
      · push_cast; exact hz
      · refine disjoint_left.1 (disjoint_step T (by omega) hm) _ _ (rungs_le hz) ?_
        have := posts_le T' hm h'
        push_cast at this; exact this
    exact ⟨go y ((rung_iff T H (by omega)).2 (Or.inl hy)),
      go (y + 1) ((rung_iff T H (by omega)).2 (Or.inr (by rwa [add_sub_cancel_right])))⟩
  have across' : ∀ g : ℕ, g < 4 → ∀ y, pairs m j g y →
      K.connectedComponentMk (pt s q g y) = K.connectedComponentMk (pt s q (g + 1) y) ∧
      K.connectedComponentMk (pt s q g (y + 1)) =
        K.connectedComponentMk (pt s q (g + 1) (y + 1)) := by
    intro g hg y hy
    have hy := (squares_nat (c := c') hg y).2 hy
    exact ⟨ConnectedComponent.sound (Adj.reachable (Or.inr
        ((rung_iff T' H' (by omega)).2 (Or.inl hy)))),
      ConnectedComponent.sound (Adj.reachable (Or.inr ((rung_iff T' H' (by omega)).2
        (Or.inr (by rwa [add_sub_cancel_right])))))⟩
  have vert : ∀ g : ℕ, g < 4 → ∀ y, ¬ (g = 0 ∧ (Ev m k y ∨ (m : ℤ) ∣ y - c + 1) ∨
      g = 1 ∧ (Ev m k y ∨ Od m k y) ∨ g = 2 ∧ Od m k y ∨ g = 3 ∧ (m : ℤ) ∣ y + 1) →
      ¬ (g = 0 ∧ Od m j (y - c) ∨ g = 2 ∧ Ev m j y ∨
        g = 3 ∧ (Ev m j (y + e) ∨ Od m j (y + e))) → ρ g y = ρ g (y + 1) := by
    intro g hg y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, fun h' =>
      h1 (own g hg y h')⟩, fun h' => h2 (other g hg y h')⟩))
    rw [step_adj (T.step_ne hm), pt_add]
    exact Or.inl rfl
  have a0 : ∀ y, Ev m j y → ρ 2 y = ρ 3 (y - e) ∧ ρ 2 (y + 1) = ρ 3 (y + 1 - e) := fun y hy => by
    have := across' 0 (by omega) y (Or.inl ⟨rfl, hy⟩)
    simp only [Nat.cast_zero, zero_add, q0, q1] at this
    exact this
  have a1 : ∀ y, Od m j y → ρ 3 (y - e) = ρ 0 (y + c) ∧ ρ 3 (y + 1 - e) = ρ 0 (y + 1 + c) :=
    fun y hy => by
      have := across' 1 (by omega) y (Or.inr ⟨rfl, hy⟩)
      simp only [Nat.cast_one, one_add_one_eq_two, q1, q2] at this
      exact this
  have ev : ∀ {n : ℕ} {y : ℤ}, 2 * n < m → 0 ≤ y → y < m → Ev m n y → y % 2 = 0 ∧ y < 2 * n := by
    rintro n y h1 h2 h3 ⟨i, hi, h⟩
    have := small h (by omega) (by omega); omega
  have od : ∀ {n : ℕ} {y : ℤ}, 2 * n < m → 0 ≤ y → y < m → Od m n y → y % 2 = 1 ∧ y < 2 * n := by
    rintro n y h1 h2 h3 ⟨i, hi, h⟩
    have := small h (by omega) (by omega); omega
  have lone := across 3 (by omega) (-1) (Or.inr (Or.inr ⟨rfl, by simp⟩))
  rw [show 3 + 1 = 4 from rfl, wrap, wrap] at lone
  have key := four_columns (m := m) (k := k) (j := j) (c := c) (e := e) hj hjk c1 c2 e1 e2
    (f₀ := ρ 0) (f₁ := ρ 1) (f₂ := ρ 2) (σ := fun y => ρ 3 (y - e))
    (per _ _ _ (by simp)) (per _ _ _ (by simp)) (per _ _ _ (by simp))
    (fun i hi => across 0 (by omega) _ (Or.inl ⟨rfl, i, hi, by simp⟩))
    (fun i hi => by
      have := across 1 (by omega) (2 * i + 1) (Or.inr (Or.inl ⟨rfl, i, hi, by simp⟩))
      rwa [show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring] at this)
    (fun i hi => a0 _ ⟨i, hi, by simp⟩)
    (fun i hi => by
      have := a1 (2 * i + 1) ⟨i, hi, by simp⟩
      rw [show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring] at this
      rw [add_comm c, add_comm c]; exact this)
    (by
      simp only [sub_self]
      rw [show e - 1 - e = -1 by ring, show c - 1 = -1 + c by ring]
      simpa using lone)
    (fun y h1 h2 h3 h4 h5 => vert 0 (by omega) y (by
        rintro (⟨-, h | h⟩ | h | h | h)
        · have := ev (by omega) h1 h2 h; omega
        · have := small h (by omega) (by omega); omega
        all_goals omega) (by
        rintro (⟨-, i, hi, h⟩ | h | h)
        · have := small h (by omega) (by omega); omega
        all_goals omega))
    (fun y h1 h2 => vert 1 (by omega) y (by
        rintro (h | ⟨-, h | h⟩ | h | h)
        · omega
        · have := ev (by omega) (by omega) h2 h; omega
        · have := od (by omega) (by omega) h2 h; omega
        all_goals omega) (by omega))
    (fun y h1 h2 h3 h4 => vert 2 (by omega) y (by
        rintro (h | h | ⟨-, h⟩ | h)
        any_goals omega
        have := od (by omega) h1 h2 h; omega) (by
        rintro (h | ⟨-, h⟩ | h)
        any_goals omega
        have := ev (by omega) h1 h2 h; omega))
    (fun y h1 h2 h3 => by
      rw [add_sub_right_comm]
      refine vert 3 (by omega) (y - e) ?_ ?_
      · rintro (h | h | h | ⟨-, h⟩)
        any_goals omega
        have := small h (by omega) (by omega); omega
      · rw [sub_add_cancel]
        rintro (h | h | ⟨-, h | h⟩)
        any_goals omega
        · have := ev (by omega) (by omega) h2 h; omega
        · have := od (by omega) (by omega) h2 h; omega)
  have final : ∀ g : ℕ, g < 4 → ∀ y, ρ g y = ρ 0 0 := by
    have red : ∀ {f : ℤ → K.ConnectedComponent}, (∀ y y', (m : ℤ) ∣ y - y' → f y = f y') →
        (∀ y : ℤ, 0 ≤ y → y < m → f y = ρ 0 0) → ∀ y, f y = ρ 0 0 := fun h1 h2 y =>
      Block.round (by omega) h1 h2 y
    intro g hg
    interval_cases g
    · exact red (per 0) fun y h1 h2 => (key y h1 h2.le).1
    · exact red (per 1) fun y h1 h2 => (key y h1 h2.le).2.1
    · exact red (per 2) fun y h1 h2 => (key y h1 h2.le).2.2.1
    · intro y
      have := red (f := fun y => ρ 3 (y - e)) (fun y y' h => per 3 _ _ (by
        convert h using 1; ring)) (fun y h1 h2 => (key y h1 h2.le).2.2.2) (y + e)
      simpa using this
  refine (connected_iff _).2 ⟨fun v v' => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj v
  obtain ⟨i', z', rfl⟩ := T.surj v'
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact
    ((final _ (by omega) _).trans (final _ (by omega) _).symm)

/-- Two tours through four classes in the same order, `2 k + 1` and `2 j + 1` tours in the bundles.
From the class `i₀` the second is at one height, then `e` lower, then at the first height again. -/
theorem isHamiltonDecomposableInto_of_turn [Finite A] (T : Tour s m 4 p c) (T' : Tour s m 4 q c')
    (hj : 1 ≤ j) (hjk : j ≤ k) (hg : Int.gcd c m = 2 * k + 1) (hg' : Int.gcd c' m = 2 * j + 1)
    (hc : ¬ (m : ℤ) ∣ c) (m0 : 0 < m) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {η : ℤ → ℤ}
    (hη : ∀ i, q i = pt s p i (η i)) {i₀ i₁ b : ℤ} (h₀ : η (i₀ + 2) = η i₀)
    (h₀' : η i₀ - η (i₀ + 1) = b) (h₁ : η (i₁ + 2) = η i₁) (h₁' : η i₁ - η (i₁ + 1) = -b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  -- the shift between `2 k + 1` and `m - (2 k + 1)`
  have mc : (m : ℤ) ∣ c - c % m := Int.dvd_self_sub_emod
  have r1 := Int.emod_nonneg c (show (m : ℤ) ≠ 0 by omega)
  have r2 := Int.emod_lt_of_pos c (show (0 : ℤ) < m by omega)
  have r3 : c % m ≠ 0 := fun h => hc (Int.dvd_of_emod_eq_zero h)
  have g₀ : Int.gcd (c % m) m = 2 * k + 1 := by rw [Int.gcd_emod, hg]
  have d1 : ((2 * k + 1 : ℕ) : ℤ) ∣ c % m := by rw [← g₀]; exact Int.gcd_dvd_left _ _
  have d2 : ((2 * k + 1 : ℕ) : ℤ) ∣ m := by rw [← g₀]; exact Int.gcd_dvd_right _ _
  have c1 := Int.le_of_dvd (by omega) d1
  have c2 := Int.le_of_dvd (by omega) (Int.dvd_sub d2 d1)
  push_cast at c1 c2
  have T₀ : Tour s m 4 p (c % m) := { T with
    shift := fun i => by
      rw [T.shift, add_right_inj, ← sub_eq_zero, ← sub_smul]
      exact (T.order _).2 mc }
  -- the way round that leaves room for the single exchange
  obtain ⟨i, e, h, e1, e2, he⟩ : ∃ i e : ℤ, η (i + 2) = η i ∧ 2 * j + 1 ≤ e ∧ e ≤ m ∧
      (m : ℤ) ∣ η i - η (i + 1) - e := by
    have b1 := Int.emod_nonneg b (show (m : ℤ) ≠ 0 by omega)
    have b2 := Int.emod_lt_of_pos b (show (0 : ℤ) < m by omega)
    have b3 : (m : ℤ) ∣ b - b % m := Int.dvd_self_sub_emod
    by_cases h : 2 * (j : ℤ) + 1 ≤ b % m
    · exact ⟨i₀, b % m, h₀, h, by omega, by rwa [h₀']⟩
    · refine ⟨i₁, m - b % m, h₁, by omega, by omega, ?_⟩
      rw [h₁']
      convert Int.dvd_neg.2 (Int.dvd_add b3 (dvd_refl (m : ℤ))) using 1; ring
  refine isHamiltonDecomposableInto_of_four (T₀.move (i - 2)) ((T'.move i).lift (-η i)) hj hjk
    g₀ hg' (by omega) (by omega) e1 e2 (by rw [graph_move, graph_lift, graph_move]; exact D)
    (by rw [graph_move, graph_lift, graph_move]; exact hG) (fun y => ?_) (fun y => ?_) fun y => ?_
  · simp only [pt, zero_add, hη]
    rw [show ((2 : ℕ) : ℤ) + (i - 2) = i by push_cast; ring]; module
  · have h1 := (T₀.pt_eq (i := i + 1) (y := y + η (i + 1) - η i) (y' := y - e)).2 (by
      convert Int.dvd_neg.2 he using 1; ring)
    simp only [pt, hη] at h1 ⊢
    rw [show ((3 : ℕ) : ℤ) + (i - 2) = i + 1 by push_cast; ring, ← h1, add_comm 1 i]; module
  · have h1 := T₀.shift (i - 2)
    rw [show i - 2 + ((4 : ℕ) : ℤ) = i + 2 by push_cast; ring] at h1
    simp only [pt, hη]
    rw [Nat.cast_zero, zero_add, add_comm 2 i, h, h1]; module

/-! ### The tours -/

/-- **Two tours of four classes that share the steps `r` and `r + b s`**, with no shift a multiple
of `m` and an odd number of tours in each bundle. -/
theorem isHamiltonDecomposableInto_of_shared [Finite A] {a b n : ℤ} (hn : n = 2 ∨ n = 4)
    (T : Tour s m 4 (fun i => i • r) a) (hm : 3 ≤ m) (ht : t = r + b • s) (r2 : r + r ≠ 0)
    (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (o₁ : Int.gcd (a + 4 / n * b) m % 2 = 1) (o₂ : Int.gcd (a + (4 - 4 / n) * b) m % 2 = 1)
    (n₁ : ¬ (m : ℤ) ∣ a + 4 / n * b) (n₂ : ¬ (m : ℤ) ∣ a + (4 - 4 / n) * b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have T₁ := T.share (u := fun i => i / n * b) (w := 4 / n * b) fun i => by
    rcases hn with rfl | rfl
    · rw [show (i + (4 : ℕ)) / 2 = i / 2 + 2 by omega]; norm_num; ring
    · rw [show (i + (4 : ℕ)) / 4 = i / 4 + 1 by omega]; norm_num; ring
  have T₂ := T.share (u := fun i => (i - i / n) * b) (w := (4 - 4 / n) * b) fun i => by
    rcases hn with rfl | rfl
    · rw [show (i + (4 : ℕ)) / 2 = i / 2 + 2 by omega]; push_cast; ring
    · rw [show (i + (4 : ℕ)) / 4 = i / 4 + 1 by omega]; push_cast; ring
  -- the places where the first takes `t`
  let H : AddSubgroup A := AddSubgroup.zmultiples s ⊔ AddSubgroup.zmultiples (n • r)
  have hs : ∀ y : ℤ, y • s ∈ H := fun y =>
    AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples s) y)
  have mem : ∀ i y : ℤ, i • r + y • s + r ∈ H ↔ n ∣ i + 1 := by
    intro i y
    rw [show i • r + y • s + r = (i + 1) • r + y • s by module, add_mem_cancel_right (hs y)]
    constructor
    · rw [AddSubgroup.mem_sup]
      rintro ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, h⟩
      have h3 := T.inj (i := i + 1) (y := 0) (i' := w * n) (y' := u) (by
        simp only [pt] at h ⊢; rw [← h]; module)
      have h4 : n ∣ (4 : ℕ) := by rcases hn with rfl | rfl <;> decide
      convert Int.dvd_add (h4.trans h3) (Dvd.intro_left w rfl) using 1; ring
    · rintro ⟨w, hw⟩
      exact AddSubgroup.mem_sup_right ⟨w, by simp only; rw [hw]; module⟩
  have add : ∀ (x : A) (y : ℤ), x + y • s + r ∈ H ↔ x + r ∈ H := fun x y => by
    rw [add_right_comm, add_mem_cancel_right (hs y)]
  have next : ∀ i : ℤ, (n ∣ i + 1 → (i + 1) / n = i / n + 1) ∧
      (¬ n ∣ i + 1 → (i + 1) / n = i / n) := fun i => by
    rcases hn with rfl | rfl <;> omega
  open Classical in
  obtain ⟨D, hG⟩ := shared_steps (s := s) r2 t2 h1 h2
    (f := fun x => if x + r ∈ H then x + t else x + r)
    (g := fun x => if x + r ∈ H then x + r else x + t) (fun x => by
      by_cases h : x + r ∈ H
      · exact Or.inr ⟨ite_eq_left h, ite_eq_left h⟩
      · exact Or.inl ⟨ite_eq_right h, ite_eq_right h⟩)
    (graph_adj_iff T₁ (by omega) (fun x y => by
      simp only [add]; split_ifs <;> abel) fun i => by
        by_cases h : n ∣ i + 1
        · rw [ite_eq_left ((mem i _).2 h), (next i).1 h, ht]; module
        · rw [ite_eq_right (mt (mem i _).1 h), (next i).2 h]; module)
    (graph_adj_iff T₂ (by omega) (fun x y => by
      simp only [add]; split_ifs <;> abel) fun i => by
        by_cases h : n ∣ i + 1
        · rw [ite_eq_left ((mem i _).2 h), (next i).1 h]; module
        · rw [ite_eq_right (mt (mem i _).1 h), (next i).2 h, ht]; module)
  by_cases g₁ : Int.gcd (a + 4 / n * b) m = 1
  · exact of_whole T₁ T₂ (by omega) hm g₁ D hG
  by_cases g₂ : Int.gcd (a + (4 - 4 / n) * b) m = 1
  · exact of_whole T₂ T₁ (by omega) hm g₂ D.symm (by
      rw [sup_comm (graph s fun i => i • r + ((i - i / n) * b) • s)]; exact hG)
  obtain ⟨k, hk⟩ : ∃ k, Int.gcd (a + 4 / n * b) m = 2 * k + 1 :=
    ⟨Int.gcd (a + 4 / n * b) m / 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, Int.gcd (a + (4 - 4 / n) * b) m = 2 * j + 1 :=
    ⟨Int.gcd (a + (4 - 4 / n) * b) m / 2, by omega⟩
  have q1 : (n - 1) / n = 0 ∧ (n - 1 + 1) / n = 1 ∧ (n - 1 + 2) / n = 1 ∧ (n - 2) / n = 0 ∧
      (n - 2 + 1) / n = 0 ∧ (n - 2 + 2) / n = 1 := by rcases hn with rfl | rfl <;> decide
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q1
  rcases le_total j k with hjk | hjk
  · refine isHamiltonDecomposableInto_of_turn T₁ T₂ (by omega) hjk hk hj n₁ (by omega) D hG
      (η := fun i => (i - 2 * (i / n)) * b) (fun i => by simp only [pt]; module) (i₀ := n - 1)
      (i₁ := n - 2) (b := b) ?_ ?_ ?_ ?_ <;> simp only [q1, q2, q3, q4, q5, q6] <;> ring
  · refine isHamiltonDecomposableInto_of_turn T₂ T₁ (by omega) hjk hj hk n₂ (by omega) D.symm (by
        rw [sup_comm (graph s fun i => i • r + ((i - i / n) * b) • s)]; exact hG)
      (η := fun i => (2 * (i / n) - i) * b) (fun i => by simp only [pt]; module) (i₀ := n - 2)
      (i₁ := n - 1) (b := b) ?_ ?_ ?_ ?_ <;> simp only [q1, q2, q3, q4, q5, q6] <;> ring

/-- **A step of index 4, the two others in the same class modulo it**, in any finite commutative
group: `s` has order 3 or more, and `±s`, `±r`, `±t` are six different elements that generate the
group. -/
theorem isHamiltonDecomposableInto_of_same_class_four [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hd : (AddSubgroup.zmultiples s).index = 4)
    (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r - t ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨a, -, T, -, -, -⟩ := exists_same_class_tours gen (by omega) r2 t2 h1 h2 same
  obtain ⟨z, hz⟩ := same
  simp only at hz
  have ht : t = r + (-z) • s := by rw [neg_smul, hz]; abel
  have ha := T.shift 0
  simp only [zero_add, zero_smul, natCast_zsmul] at ha
  have hb : ¬ (addOrderOf s : ℤ) ∣ -z := fun h => h1 (by
    rw [ht, addOrderOf_dvd_iff_zsmul_eq_zero.1 h, add_zero])
  rw [hd] at T
  have go := fun {n : ℤ} (hn : n = 2 ∨ n = 4) =>
    isHamiltonDecomposableInto_of_shared hn T m3 ht r2 t2 h1 h2
  rcases Nat.mod_two_eq_zero_or_one (addOrderOf s) with m2 | m2
  · have h2m : (2 : ℤ) ∣ addOrderOf s := by exact_mod_cast Nat.dvd_of_mod_eq_zero m2
    have odd : ∀ {x : ℤ}, x % 2 = 1 → ¬ (addOrderOf s : ℤ) ∣ x := fun h h' => by
      have := h2m.trans h'; omega
    rcases Int.emod_two_eq_zero_or_one a with a0 | a1
    · rcases Int.emod_two_eq_zero_or_one z with z0 | z1
      · exact isHamiltonDecomposableInto_of_same_class_even gen (by omega) (by omega) m2 (by omega)
          r2 t2 h1 h2 hz z0 ha a0
      · exact go (Or.inr rfl) (gcd_odd (Or.inr (by omega))) (gcd_odd (Or.inr (by omega)))
          (odd (by omega)) (odd (by omega))
    · exact go (Or.inl rfl) (gcd_odd (Or.inr (by omega))) (gcd_odd (Or.inr (by omega)))
        (odd (by omega)) (odd (by omega))
  · by_cases h : (addOrderOf s : ℤ) ∣ a + 2 * -z
    · refine go (Or.inr rfl) (gcd_odd (Or.inl m2)) (gcd_odd (Or.inl m2)) (fun h3 => hb ?_)
        fun h3 => hb ?_
      · convert Int.dvd_sub h h3 using 1; norm_num; ring
      · convert Int.dvd_sub h3 h using 1; norm_num; ring
    · exact go (Or.inl rfl) (gcd_odd (Or.inl m2)) (gcd_odd (Or.inl m2)) (by simpa using h)
        (by simpa using h)

/-- The same when `r + t` is a multiple of `s`. -/
theorem isHamiltonDecomposableInto_of_opposite_class_four [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hd : (AddSubgroup.zmultiples s).index = 4)
    (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r + t ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  rw [circulantGraph_neg_right]
  exact isHamiltonDecomposableInto_of_same_class_four ((closure_neg_right s r t).trans gen) hd m3 r2
    (fun h => t2 (by rw [← neg_eq_zero, neg_add, h])) (fun h => h2 (by rw [h]; abel))
    (fun h => h1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)) (by rwa [sub_neg_eq_add])

/-- **A step of even index 4 or more**, of any order. The two others may be equal or opposite
modulo it; what is asked is that neither has order 2 there. -/
theorem isHamiltonDecomposableInto_of_even_index_four_le [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (s2 : s + s ≠ 0)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h4 : 4 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  by_cases d4 : (AddSubgroup.zmultiples s).index = 4
  swap
  · exact isHamiltonDecomposableInto_of_even_index_six_le gen s2 hd (by omega) hr ht h1 h2
  have z := zero_mem (AddSubgroup.zmultiples s)
  have m3 : 3 ≤ addOrderOf s := by
    have h0 := addOrderOf_pos s
    have h3 : ¬ addOrderOf s ∣ 2 := fun h => s2 (by
      rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.1 h)
    by_contra h
    exact h3 (by interval_cases addOrderOf s <;> decide)
  have r2 : r + r ≠ 0 := fun h => hr (h ▸ z)
  have t2 : t + t ≠ 0 := fun h => ht (h ▸ z)
  -- `r` alone meets the four classes
  have zero : ∀ x : A, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s :=
    fun x => QuotientAddGroup.eq_zero_iff x
  have card : Nat.card (A ⧸ AddSubgroup.zmultiples s) = 4 := d4
  have two : 2 • cls s r ≠ 0 := fun h => hr ((zero _).1 (by rw [← two_nsmul]; exact h))
  have ord : addOrderOf (cls s r) = 4 := by
    have h3 : addOrderOf (cls s r) ∣ 4 := card ▸ addOrderOf_dvd_natCard _
    have h5 : ¬ addOrderOf (cls s r) ∣ 2 := fun h => two (addOrderOf_dvd_iff_nsmul_eq_zero.1 h)
    have := Nat.le_of_dvd (by omega) h3
    interval_cases addOrderOf (cls s r) <;> revert h3 h5 <;> decide
  have four : ∀ u : ℤ, (4 * u) • r ∈ AddSubgroup.zmultiples s := fun u => by
    rw [mul_comm, mul_smul]
    exact AddSubgroup.zsmul_mem _ ((zero _).1 (by
      change (4 : ℤ) • cls s r = 0
      exact addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [ord]; rfl))) u
  obtain ⟨n, hn⟩ : cls s t ∈ AddSubgroup.zmultiples (cls s r) := by
    rw [AddSubgroup.eq_top_of_card_eq (AddSubgroup.zmultiples (cls s r))
      (by rw [Nat.card_zmultiples, ord, card])]
    trivial
  have diff : t - n • r ∈ AddSubgroup.zmultiples s := (zero _).1 (by
    change cls s t - n • cls s r = 0
    simp only at hn; rw [hn, sub_self])
  have h := Int.emod_add_mul_ediv n 4
  have h3 := Int.emod_nonneg n (show (4 : ℤ) ≠ 0 by decide)
  have h5 := Int.emod_lt_of_pos n (show (0 : ℤ) < 4 by decide)
  have mem := add_mem diff (four (n / 4))
  rw [sub_add, ← sub_smul, show n - 4 * (n / 4) = n % 4 by omega] at mem
  interval_cases n % 4
  · rw [zero_smul, sub_zero] at mem
    exact absurd (add_mem mem mem) ht
  · exact isHamiltonDecomposableInto_of_same_class_four gen d4 m3 r2 t2 h1 h2 (by
      convert neg_mem mem using 1; module)
  · refine absurd ?_ ht
    convert add_mem (add_mem mem mem) (four 1) using 1; module
  · exact isHamiltonDecomposableInto_of_opposite_class_four gen d4 m3 r2 t2 h1 h2 (by
      convert add_mem mem (four 1) using 1; module)

end LiftedTours
