module

public import MusicConjectures.Paths.FreeSquares
public import MusicConjectures.Paths.TwoTours

/-!
# Two circles joined by squares of two kinds

A step `y` makes two circles of `M` places each, and squares join them. The two circles are written
as functions `e` and `o` on the integers with period `M`. A square of the first kind at `i` joins
the edge from `i` to `i + 1` of both circles; a square of the second kind joins this edge of the
first circle to the edge from `i - t` to `i - t + 1` of the second.

* **`window`**: squares at `0, 1, …, g - 3`, of the two kinds in turn, for an odd `g ≥ 3` that
  divides `M` and `t`, when `M` does not divide `t`: one circle is left. On the first circle the
  squares of the two kinds alternate; on the second, those of each kind come together.
* `exists_window`: of three windows that lie one after the other, one avoids two given places.
* `exists_choice`: an edge of each of two cycles, for one more square each, that start at two places
  of one class; among three places of a class, two always serve.

The method is our own.
-/

@[expose] public section

namespace TwoCircles

open SimpleGraph

/-- **Squares of two kinds in turn** leave one circle. `e` and `o` do not change along the edges
that are left. -/
theorem window {e o : ℤ → Bool} {M g t : ℤ} (hM : 0 < M) (g3 : 3 ≤ g) (odd : g % 2 = 1)
    (gM : g ∣ M) (gt : g ∣ t) (nt : ¬ M ∣ t) (pe : ∀ n, e (n + M) = e n)
    (po : ∀ n, o (n + M) = o n)
    (he : ∀ n, (∀ i, 0 ≤ i → i ≤ g - 3 → ¬ M ∣ n - i) → e (n + 1) = e n)
    (ho : ∀ n, (∀ i, 0 ≤ i → i ≤ g - 3 → i % 2 = 0 → ¬ M ∣ n - i) →
      (∀ i, 0 ≤ i → i ≤ g - 3 → i % 2 = 1 → ¬ M ∣ n - (i - t)) → o (n + 1) = o n)
    (p0 : ∀ i, 0 ≤ i → i ≤ g - 3 → i % 2 = 0 → e i = o i ∧ e (i + 1) = o (i + 1))
    (p1 : ∀ i, 0 ≤ i → i ≤ g - 3 → i % 2 = 1 → e i = o (i - t) ∧ e (i + 1) = o (i + 1 - t)) :
    ∀ n, e n = e 0 ∧ o n = e 0 := by
  have per : ∀ {f : ℤ → Bool}, (∀ n, f (n + M) = f n) → ∀ {a b}, M ∣ a - b → f a = f b := by
    rintro f hf a b ⟨k, hk⟩
    have go : ∀ k : ℤ, f (b + M * k) = f b := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [← ih, ← hf (b + M * k)]; congr 1; ring
      | pred k ih => rw [← ih, ← hf (b + M * (-(k : ℤ) - 1))]; congr 1; ring
    rw [← go k, ← hk]; congr 1; ring
  -- a multiple of `M` or of `g` that is too small is 0
  have small : ∀ {N a : ℤ}, N ∣ a → -N < a → a < N → a = 0 := fun h h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩)
  have gle : g ≤ M := Int.le_of_dvd hM gM
  -- inside the window
  have next : ∀ i, 0 ≤ i → i + 2 ≤ g - 3 → e (i + 2) = e (i + 1) := by
    intro i h0 h1
    rcases Int.emod_two_eq_zero_or_one i with h2 | h2
    · have h3 := (p0 i h0 (by omega) h2).2
      have h4 := (p0 (i + 2) (by omega) h1 (by omega)).1
      rw [h3, h4, show i + 2 = i + 1 + 1 by ring]
      refine ho _ (fun j j0 j1 j2 h => ?_) fun j j0 j1 j2 h => nt ?_
      · have := small h (by omega) (by omega); omega
      · have h5 : g ∣ i + 1 - j := by
          have := (gM.trans h).sub gt
          rwa [show i + 1 - (j - t) - t = i + 1 - j by ring] at this
        have := small h5 (by omega) (by omega)
        rwa [show i + 1 - (j - t) = t by linarith] at h
    · have h3 := (p1 i h0 (by omega) h2).2
      have h4 := (p1 (i + 2) (by omega) h1 (by omega)).1
      rw [h3, h4, show i + 2 - t = i + 1 - t + 1 by ring]
      refine ho _ (fun j j0 j1 j2 h => nt ?_) fun j j0 j1 j2 h => ?_
      · have h5 : g ∣ i + 1 - j := by
          have := (gM.trans h).add gt
          rwa [show i + 1 - t - j + t = i + 1 - j by ring] at this
        have := small h5 (by omega) (by omega)
        rw [show i + 1 - t - j = -t by linarith] at h
        exact (Int.dvd_neg).1 h
      · rw [show i + 1 - t - (j - t) = i + 1 - j by ring] at h
        have := small h (by omega) (by omega); omega
  have inside : ∀ k : ℕ, (k : ℤ) + 1 ≤ g - 3 → e (k + 1) = e 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      push_cast at h ⊢
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, next k (by omega) (by omega), ih (by omega)]
  -- from the window all round the first circle
  have round : ∀ k : ℕ, g - 2 + k ≤ M → e (g - 2 + k) = e (g - 2) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      push_cast at h ⊢
      rw [← ih (by omega), ← add_assoc]
      refine he _ fun i h0 h1 h2 => ?_
      have := small h2 (by omega) (by omega); omega
  have far : ∀ n, g - 2 ≤ n → n ≤ M → e n = e 0 := by
    intro n h1 h2
    have h3 := round (n - (g - 2)).toNat (by omega)
    have h4 := round (M - (g - 2)).toNat (by omega)
    rw [show g - 2 + ((n - (g - 2)).toNat : ℤ) = n by omega] at h3
    rw [show g - 2 + ((M - (g - 2)).toNat : ℤ) = 0 + M by omega, pe] at h4
    rw [h3, h4]
  -- along the second circle, from the first kind to the second
  have link : e 1 = e 0 := by
    rcases (show g = 3 ∨ 5 ≤ g by omega) with rfl | g5
    · exact far 1 (by omega) (by omega)
    set t' := (-t) % M with ht'
    have d1 : M ∣ t' + t := by
      rw [show t' + t = -(-t - t') by ring]
      exact (Int.dvd_self_sub_emod).neg_right
    have t0 : 0 ≤ t' := Int.emod_nonneg _ hM.ne'
    have t1 : t' < M := Int.emod_lt_of_pos _ hM
    have g' : g ∣ t' := by
      have := (gM.trans d1).sub gt
      rwa [add_sub_cancel_right] at this
    have t2 : t' ≠ 0 := fun h => nt (by rwa [h, zero_add] at d1)
    have t3 : g ≤ t' := Int.le_of_dvd (by omega) g'
    have walk : ∀ k : ℕ, g - 2 + k ≤ t' + 1 → o (g - 2 + k) = o (g - 2) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro h
        push_cast at h ⊢
        rw [← ih (by omega), ← add_assoc]
        refine ho _ (fun i h0 h1 _ h2 => ?_) fun i h0 h1 h3 h2 => ?_
        · have := small h2 (by omega) (by omega); omega
        · have h4 := h2.sub d1
          have := small h4 (by omega) (by omega); omega
    have h1 := walk (t' + 1 - (g - 2)).toNat (by omega)
    rw [show g - 2 + ((t' + 1 - (g - 2)).toNat : ℤ) = t' + 1 by omega] at h1
    have h2 := (p1 1 (by omega) (by omega) (by omega)).1
    have h3 := (p0 (g - 3) (by omega) le_rfl (by omega)).2
    rw [show g - 3 + 1 = g - 2 by ring] at h3
    rw [h2, per po (b := t' + 1) (by
      rw [show 1 - t - (t' + 1) = -(t' + t) by ring]; exact d1.neg_right), h1, ← h3]
    exact far _ le_rfl (by omega)
  have first : ∀ n, 0 ≤ n → n ≤ M → e n = e 0 := by
    intro n h1 h2
    rcases (show n = 0 ∨ g - 2 ≤ n ∨ 1 ≤ n ∧ n ≤ g - 3 by omega) with rfl | h | ⟨h3, h4⟩
    · rfl
    · exact far n h h2
    · have := inside (n - 1).toNat (by omega)
      rw [show ((n - 1).toNat : ℤ) + 1 = n by omega] at this
      rw [this, link]
  have alle : ∀ n, e n = e 0 := fun n => by
    rw [← first (n % M) (Int.emod_nonneg _ hM.ne') (Int.emod_lt_of_pos _ hM).le]
    exact per pe (Int.dvd_self_sub_emod)
  have down : ∀ k : ℕ, o (-(k : ℤ)) = e 0 := by
    intro k
    induction k with
    | zero => simpa using (p0 0 le_rfl (by omega) rfl).1.symm
    | succ k ih =>
      push_cast
      by_cases h1 : ∃ i, 0 ≤ i ∧ i ≤ g - 3 ∧ i % 2 = 0 ∧ M ∣ -((k : ℤ) + 1) - i
      · obtain ⟨i, h0, h1, h2, h3⟩ := h1
        rw [per po h3, ← (p0 i h0 h1 h2).1, alle]
      by_cases h2 : ∃ i, 0 ≤ i ∧ i ≤ g - 3 ∧ i % 2 = 1 ∧ M ∣ -((k : ℤ) + 1) - (i - t)
      · obtain ⟨i, h0, h1, h2, h3⟩ := h2
        rw [per po h3, ← (p1 i h0 h1 h2).1, alle]
      rw [← ih, ← ho _ (fun i a b c d => h1 ⟨i, a, b, c, d⟩) fun i a b c d => h2 ⟨i, a, b, c, d⟩]
      congr 1; ring
  refine fun n => ⟨alle n, ?_⟩
  rw [← down ((-n) % M).toNat]
  refine per po ?_
  have h0 := Int.emod_nonneg (-n) hM.ne'
  rw [Int.toNat_of_nonneg h0, show n - -(-n % M) = -(-n - -n % M) by ring]
  exact (Int.dvd_self_sub_emod).neg_right

/-- Of three windows of `g - 1` places, one after the other with one place between, one avoids two
given places. -/
theorem exists_window {M g L c : ℤ} (hg : 2 ≤ g) (hL : 3 ≤ L) (hM : M = g * L) (x : Fin 2 → ℤ) :
    ∃ j : ℤ, ∀ k n, 0 ≤ n → n ≤ g - 2 → ¬ M ∣ c + j * g + n - x k := by
  by_contra no
  push Not at no
  choose k n h0 h1 h2 using fun j : Fin 3 => no (j : ℕ)
  obtain ⟨i, j, ne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
  have h3 := (h2 i).sub (h ▸ h2 j)
  have gM : g ∣ M := ⟨L, hM⟩
  have h4 : g ∣ n i - n j := by
    have := (gM.trans h3).sub (Dvd.intro_left ((i : ℕ) - (j : ℕ) : ℤ) rfl)
    rwa [show c + ((i : ℕ) : ℤ) * g + n i - x (k i) - (c + ((j : ℕ) : ℤ) * g + n j - x (k i)) -
      ((i : ℕ) - (j : ℕ) : ℤ) * g = n i - n j by ring] at this
  have := h0 i; have := h0 j; have := h1 i; have := h1 j
  have h5 : n i - n j = 0 := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
  rw [show c + ((i : ℕ) : ℤ) * g + n i - x (k i) - (c + ((j : ℕ) : ℤ) * g + n j - x (k i)) =
    g * (((i : ℕ) : ℤ) - (j : ℕ)) by linear_combination h5, hM] at h3
  have h6 := Int.dvd_of_mul_dvd_mul_left (by omega) h3
  have := i.2; have := j.2
  have := Int.eq_zero_of_abs_lt_dvd h6 (abs_lt.2 ⟨by omega, by omega⟩)
  exact ne (Fin.ext (by omega))

/-- **Two edges at different places of one class.** `q u v` is a number that says how far the class
of `v` is from the class of `u`: 0 for the same class. If every place has a neighbour with an odd
number and one with an even number other than 0, then an edge of `D 0` that changes the class and an
edge of `D 1` start at two places of one class, and the second one stays in the class, or the two
numbers are not both odd or both even. Three places `x`, `p`, `p'` of one class are enough. -/
theorem exists_choice {T : Type*} {D : Fin 2 → SimpleGraph T} {q : T → T → ℤ}
    (both : ∀ (u : T) (i : ℤ), i = 0 ∨ i = 1 → ∃ r v, (D r).Adj u v ∧ q u v ≠ 0 ∧ q u v % 2 = i)
    {x x₂ p p' : T} (hx : (D 0).Adj x x₂) (hq : q x x₂ ≠ 0) (px : p ≠ x) (p'x : p' ≠ x)
    (p'p : p' ≠ p) (qpx : q p x = 0) (qp'x : q p' x = 0) (qp'p : q p' p = 0)
    (some : ∃ v, (D 1).Adj p' v) :
    ∃ a a₂ b b₂, (D 0).Adj a a₂ ∧ q a a₂ ≠ 0 ∧ (D 1).Adj b b₂ ∧ q b a = 0 ∧ b ≠ a ∧ b₂ ≠ a ∧
      (q b b₂ = 0 ∨ (q a a₂ + q b b₂) % 2 = 1) := by
  by_contra no
  push Not at no
  -- the edge at `p` with the other parity is in `D 0`
  obtain ⟨v, hv, v0, v2⟩ : ∃ v, (D 0).Adj p v ∧ q p v ≠ 0 ∧ q p v % 2 = 1 - q x x₂ % 2 := by
    obtain ⟨r, v, hv, v0, v2⟩ := both p (1 - q x x₂ % 2) (by omega)
    fin_cases r
    · exact ⟨v, hv, v0, v2⟩
    · have := (no x x₂ p v hx hq hv qpx px fun h => v0 (h ▸ qpx)).2
      omega
  obtain ⟨w, hw⟩ := some
  by_cases w0 : q p' w = 0
  · by_cases wx : w = x
    · exact (no p v p' w hv v0 hw qp'p p'p fun h => px (h ▸ wx)).1 w0
    · exact (no x x₂ p' w hx hq hw qp'x p'x wx).1 w0
  · have h1 := (no x x₂ p' w hx hq hw qp'x p'x fun h => w0 (h ▸ qp'x)).2
    have h2 := (no p v p' w hv v0 hw qp'p p'p fun h => w0 (h ▸ qp'p)).2
    omega

end TwoCircles
