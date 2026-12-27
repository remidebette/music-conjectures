module

public import MusicConjectures.Paths.LiftedIndexFour
public import MusicConjectures.Paths.SmallLayersGroup

/-!
# A step of index 5, and every index of 4 or more

Three steps `s`, `r`, `t` generate a finite commutative group, and the multiples of `s` have index
5. Neither `r` nor `t` is one of them, so each goes through the five classes by itself, and up to
sign `t` is `r` or `2 r` modulo `s`.

* **The exchanges** (`isHamiltonDecomposableInto_of_five`). Two bundles with an odd number of tours,
  more than one. The rule of `LiftedPlans.lean` for 7 classes or more still serves, unless the
  second tour goes through the classes of the first two by two. Then the two blocks take five
  columns between them and share the middle one (`isHamiltonDecomposableInto_of_middle`). Each block
  closes its own window there (`window`), so all that is asked is that the two windows be apart.
  There is room for that when neither bundle has `m` tours, `m` being the order of `s`.
* **The tours** (`exists_tours_five`, `isHamiltonDecomposableInto_of_five_split`). A bundle has `m`
  tours when `5 r = 0`, or `5 t = 0`. If `5 r = 0` and `t = 2 r + w s`, the classes in the orders
  0, 1, 2, 4, 3 and 0, 2, 3, 1, 4 give the shifts `2 w` and `-w`, which are not multiples of `m`
  unless `w` is. If `w` is, the group is the product of the multiples of `s` and of `r`:
  `SmallLayersGroup.lean`, with layers of 5 places.
* An even order and an even shift: `LiftedZigzag.lean`, `LiftedParity.lean`.

Main results.

* **`isHamiltonDecomposableInto_of_index_five`**: three Hamilton cycles, for every such group.
* **`isHamiltonDecomposableInto_of_index_four_le`**: the same for a step of any index 4 or more and
  any order 3 or more, when neither `2 r` nor `2 t` is a multiple of it.

For a group of odd order this is a case of E. E. Westlund, J. Liu and D. L. Kreher, Discrete Math.
309 (2009) 5106–5110, Main Theorem p. 5107, whose proof treats an index of 5 on pp. 5109–5110 by
exchanges in one or two pairs of heights; for a group of even order, of E. E. Westlund, Discrete
Math. 331 (2014) 117–132, Theorem 3.4 p. 119. To lift two Hamilton cycles and join them by blocks is the method of C. Fan, D. R. Lick and
J. Liu, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61. The common middle and the choice of the
tours are ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

/-! ### The columns -/

section columns

variable {α : Type*} {m j : ℕ} {a b e : ℤ → α}

/-- **A block closes its own window.** Three columns with exchanges at alternating heights, the
outer ones cut by these exchanges only. In the middle column both ends of each edge taken out are in
one piece, whatever else is cut there. -/
theorem window (pos : 1 ≤ j) (lt : 2 * j < m) (pa : ∀ y y', (m : ℤ) ∣ y - y' → a y = a y')
    (pb : ∀ y y', (m : ℤ) ∣ y - y' → b y = b y') (pe : ∀ y y', (m : ℤ) ∣ y - y' → e y = e y')
    (ab : ∀ y, Ev m j y → a y = b y ∧ a (y + 1) = b (y + 1))
    (be : ∀ y, Od m j y → b y = e y ∧ b (y + 1) = e (y + 1))
    (va : ∀ y, ¬ Ev m j y → a y = a (y + 1)) (ve : ∀ y, ¬ Od m j y → e y = e (y + 1)) {y : ℤ}
    (hy : Ev m j y ∨ Od m j y) : b y = b (y + 1) := by
  have A₀ : ∀ y : ℤ, 0 ≤ y → y < 2 * j → a y = b y := fun y h1 h2 => by
    obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i ∨ y = 2 * i + 1 := ⟨(y / 2).toNat, by omega⟩
    exacts [(ab _ ⟨i, by omega, by simp⟩).1, (ab _ ⟨i, by omega, by simp⟩).2]
  have A₁ : ∀ y : ℤ, 1 ≤ y → y ≤ 2 * j → b y = e y := fun y h1 h2 => by
    obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i + 1 ∨ y = 2 * i + 2 :=
      ⟨((y - 1) / 2).toNat, by omega⟩
    · exact (be _ ⟨i, by omega, by simp⟩).1
    · have := (be (2 * i + 1) ⟨i, by omega, by simp⟩).2
      rwa [show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring] at this
  -- from 1 to `2 j - 1`
  have low : ∀ n : ℕ, n + 1 < 2 * j → b (n + 1) = b 1 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [← ih (by omega)]
      push_cast
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [← A₀ _ (by omega) (by omega), ← A₀ _ (by omega) (by omega),
          va (n + 1) (Block.not_ev lt (by omega) (by omega) (by omega))]
      · rw [A₁ _ (by omega) (by omega), A₁ _ (by omega) (by omega),
          ve (n + 1) (Block.not_od lt (by omega) (by omega) (by omega))]
  have last : b (2 * j - 1) = b 1 := by
    have := low (2 * j - 2) (by omega)
    rwa [show ((2 * j - 2 : ℕ) : ℤ) + 1 = 2 * j - 1 by omega] at this
  have zero : b 0 = b 1 := by
    rw [← last, ← A₀ 0 le_rfl (by omega), ← A₀ _ (by omega) (by omega),
      va (2 * j - 1) (Block.not_ev lt (by omega) (by omega) (by omega)), sub_add_cancel,
      Block.top lt pa (fun y h1 h2 => va y (Block.not_ev lt (by omega) h2 (Or.inr h1))) _ le_rfl
        (by omega)]
  have high : b (2 * j) = b 1 := by
    rw [A₁ _ (by omega) le_rfl, A₁ 1 le_rfl (by omega),
      Block.top lt pe (fun y h1 h2 => ve y (Block.not_od lt (by omega) h2 (Or.inr h1))) _ le_rfl
        (by omega), ve 0 (Block.not_od lt le_rfl (by omega) (by omega)), zero_add]
  have all : ∀ y : ℤ, 0 ≤ y → y ≤ 2 * j → b y = b 1 := fun y h1 h2 => by
    rcases eq_or_lt_of_le h1 with rfl | h1
    · exact zero
    rcases eq_or_lt_of_le h2 with rfl | h2
    · exact high
    have := low (y - 1).toNat (by omega)
    rwa [show ((y - 1).toNat : ℤ) + 1 = y by omega] at this
  have near : ∀ z : ℤ, 0 ≤ z → z < 2 * j → (m : ℤ) ∣ y - z → b y = b (y + 1) := fun z h1 h2 h => by
    rw [pb _ _ h, pb (y + 1) (z + 1) (by convert h using 1; ring), all z h1 h2.le,
      all (z + 1) (by omega) (by omega)]
  rcases hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  exacts [near _ (by omega) (by omega) h, near _ (by omega) (by omega) h]

/-- A column without cuts. -/
theorem uncut (h : ∀ y, a y = a (y + 1)) (y : ℤ) : a y = a 0 := by
  induction y using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [← h, ih]
  | pred n ih => rw [h, sub_add_cancel, ih]

end columns

/-! ### Two blocks with a common middle -/

variable {A : Type v} [AddCommGroup A] {s r t : A} {m d k j : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- **Two blocks with a common middle.** The columns 0, 1, 2 of the second tour are the columns `u`,
1, `v` of the first, these five are all columns, and the two blocks do not meet in the column 1. -/
theorem isHamiltonDecomposableInto_of_middle [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : 3 ≤ d) (hm : 3 ≤ m) (hk : 1 ≤ k) (hj : 1 ≤ j) (hkm : 2 * k < m) (hjm : 2 * j < m)
    (hg : Int.gcd c m = 2 * k + 1) (hg' : Int.gcd c' m = 2 * j + 1)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {u v : ℕ} {a b w : ℤ}
    (u3 : 3 ≤ u) (ud : u < d) (v3 : 3 ≤ v) (vd : v < d) (uv : u ≠ v)
    (cover : ∀ g < d, g < 3 ∨ g = u ∨ g = v)
    (q0 : ∀ y, pt s q 0 y = pt s p u (y + a)) (q1 : ∀ y, pt s q 1 y = pt s p (1 : ℕ) (y + w))
    (q2 : ∀ y, pt s q 2 y = pt s p v (y + b))
    (apart : ∀ y, Ev m k y ∨ Od m k y → ¬ (Ev m j (y - w) ∨ Od m j (y - w))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have H := heights_pairs (d := d) (c := c) hd hkm
  have H' := heights_pairs (d := d) (c := c') hd hjm
  set S := squares d c (pairs m k)
  set S' := squares d c' (pairs m j)
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- the edges of `s` that each tour takes, seen in the first
  have own : ∀ g : ℕ, g < d → ∀ y, (posts s p S).Adj (pt s p g y) (pt s p g (y + 1)) →
      g = 0 ∧ Ev m k y ∨ g = 1 ∧ (Ev m k y ∨ Od m k y) ∨ g = 2 ∧ Od m k y := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨y₀, ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ := posts_pairs T hd hm hkm h
    · obtain ⟨rfl, h7⟩ := col (g' := 0) hg (by omega) h5
      rw [← Int.dvd_neg, neg_sub] at h7
      exact Or.inl ⟨rfl, h6.per h7⟩
    · obtain ⟨rfl, h7⟩ := col (g' := 1) hg (by omega) h5
      rw [← Int.dvd_neg, neg_sub] at h7
      exact Or.inr (Or.inl ⟨rfl, h6.imp (Ev.per h7) (Od.per h7)⟩)
    · obtain ⟨rfl, h7⟩ := col (g' := 2) hg (by omega) h5
      rw [← Int.dvd_neg, neg_sub] at h7
      exact Or.inr (Or.inr ⟨rfl, h6.per h7⟩)
  have other : ∀ g : ℕ, g < d → ∀ y, (posts s q S').Adj (pt s p g y) (pt s p g (y + 1)) →
      g = u ∧ Ev m j (y - a) ∨ g = 1 ∧ (Ev m j (y - w) ∨ Od m j (y - w)) ∨
        g = v ∧ Od m j (y - b) := by
    intro g hg y h
    rw [← pt_add] at h
    have turn : ∀ {y₀ z : ℤ}, (m : ℤ) ∣ y - (y₀ + z) → (m : ℤ) ∣ y₀ - (y - z) := fun h => by
      rw [← Int.dvd_neg]; convert h using 1; ring
    obtain ⟨y₀, ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ := posts_pairs T' hd hm hjm h
    · rw [q0] at h5
      obtain ⟨rfl, h7⟩ := col hg ud h5
      exact Or.inl ⟨rfl, h6.per (turn h7)⟩
    · rw [q1] at h5
      obtain ⟨rfl, h7⟩ := col hg (by omega) h5
      exact Or.inr (Or.inl ⟨rfl, h6.imp (Ev.per (turn h7)) (Od.per (turn h7))⟩)
    · rw [q2] at h5
      obtain ⟨rfl, h7⟩ := col hg vd h5
      exact Or.inr (Or.inr ⟨rfl, h6.per (turn h7)⟩)
  have meet : ∀ x, (posts s p S).Adj x (x + s) → ¬ (posts s q S').Adj x (x + s) := by
    intro x h1 h2
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [T.pt_mod (by omega) i y, pt_add] at h1 h2
    have hg : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    generalize (i % d).toNat = g at *
    generalize y + _ = z at *
    rcases own g hg z h1 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;>
      rcases other _ hg z h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
    any_goals omega
    exact apart _ h3 h5
  have D' : Disjoint (posts s p S) (posts s q S') := by
    rw [disjoint_left]
    intro x x' h1 h2
    rcases (step_adj (T.step_ne hm)).1 (posts_le T hm h1) with rfl | rfl
    · exact meet x h1 h2
    · refine meet (x - s) ?_ ?_ <;> rw [sub_add_cancel]
      exacts [h1.symm, h2.symm]
  refine isHamiltonDecomposableInto_of_cuts T T' hd hm (cut_squares T H (by omega))
    (cut_squares T' H' (by omega)) D hG D' (connected_pairs T hd hm hk hg hkm)
    (connected_pairs T' hd hm hj hg' hjm) ?_
  -- the columns
  set K := (circulantGraph {s} \ posts s p S ⊔ rungs s p S) \ posts s q S' ⊔ rungs s q S'
  let ρ : ℕ → ℤ → K.ConnectedComponent := fun g y => K.connectedComponentMk (pt s p g y)
  have per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y' := fun g y y' h' => by
    simp only [ρ]; rw [T.pt_eq.2 h']
  have across : ∀ g : ℕ, g < d → ∀ y, pairs m k g y →
      ρ g y = ρ (g + 1) y ∧ ρ g (y + 1) = ρ (g + 1) (y + 1) := by
    intro g hg y hy
    have hy := (squares_nat (c := c) hg y).2 hy
    have go : ∀ z, (rungs s p S).Adj (pt s p g z) (pt s p (g + 1) z) → ρ g z = ρ (g + 1) z := by
      intro z hz
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inr ?_, fun h' => ?_⟩))
      · push_cast; exact hz
      · refine disjoint_left.1 (disjoint_step T hd hm) _ _ (rungs_le hz) ?_
        have := posts_le T' hm h'
        push_cast at this; exact this
    exact ⟨go y ((rung_iff T H hd).2 (Or.inl hy)),
      go (y + 1) ((rung_iff T H hd).2 (Or.inr (by rwa [add_sub_cancel_right])))⟩
  have across' : ∀ g : ℕ, g < d → ∀ y, pairs m j g y →
      K.connectedComponentMk (pt s q g y) = K.connectedComponentMk (pt s q (g + 1) y) ∧
      K.connectedComponentMk (pt s q g (y + 1)) =
        K.connectedComponentMk (pt s q (g + 1) (y + 1)) := by
    intro g hg y hy
    have hy := (squares_nat (c := c') hg y).2 hy
    exact ⟨ConnectedComponent.sound (Adj.reachable (Or.inr ((rung_iff T' H' hd).2 (Or.inl hy)))),
      ConnectedComponent.sound (Adj.reachable (Or.inr ((rung_iff T' H' hd).2
        (Or.inr (by rwa [add_sub_cancel_right])))))⟩
  have vert : ∀ g : ℕ, g < d → ∀ y,
      ¬ (g = 0 ∧ Ev m k y ∨ g = 1 ∧ (Ev m k y ∨ Od m k y) ∨ g = 2 ∧ Od m k y) →
      ¬ (g = u ∧ Ev m j (y - a) ∨ g = 1 ∧ (Ev m j (y - w) ∨ Od m j (y - w)) ∨
        g = v ∧ Od m j (y - b)) → ρ g y = ρ g (y + 1) := by
    intro g hg y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, fun h' =>
      h1 (own g hg y h')⟩, fun h' => h2 (other g hg y h')⟩))
    rw [step_adj (T.step_ne hm), pt_add]
    exact Or.inl rfl
  have l0 : ∀ y, Ev m k y → ρ 0 y = ρ 1 y ∧ ρ 0 (y + 1) = ρ 1 (y + 1) := fun y h =>
    across 0 (by omega) y (Or.inl ⟨rfl, h⟩)
  have l1 : ∀ y, Od m k y → ρ 1 y = ρ 2 y ∧ ρ 1 (y + 1) = ρ 2 (y + 1) := fun y h =>
    across 1 (by omega) y (Or.inr ⟨rfl, h⟩)
  have r0 : ∀ y, Ev m j y → ρ u (y + a) = ρ 1 (y + w) ∧ ρ u (y + 1 + a) = ρ 1 (y + 1 + w) :=
    fun y h => by
      have := across' 0 (by omega) y (Or.inl ⟨rfl, h⟩)
      simp only [Nat.cast_zero, zero_add, q0, q1] at this
      exact this
  have r1 : ∀ y, Od m j y → ρ 1 (y + w) = ρ v (y + b) ∧ ρ 1 (y + 1 + w) = ρ v (y + 1 + b) :=
    fun y h => by
      have := across' 1 (by omega) y (Or.inr ⟨rfl, h⟩)
      simp only [Nat.cast_one, one_add_one_eq_two, q1, q2] at this
      exact this
  have v0 : ∀ y, ¬ Ev m k y → ρ 0 y = ρ 0 (y + 1) := fun y h => vert 0 (by omega) y
    (by rintro (h' | h' | h'); exacts [h h'.2, by omega, by omega]) (by omega)
  have v2 : ∀ y, ¬ Od m k y → ρ 2 y = ρ 2 (y + 1) := fun y h => vert 2 (by omega) y
    (by rintro (h' | h' | h'); exacts [by omega, by omega, h h'.2]) (by omega)
  have vu : ∀ y, ¬ Ev m j y → ρ u (y + a) = ρ u (y + 1 + a) := fun y h => by
    rw [add_right_comm]
    refine vert u ud _ (by omega) ?_
    rw [add_sub_cancel_right]
    rintro (h' | h' | h'); exacts [h h'.2, by omega, by omega]
  have vv : ∀ y, ¬ Od m j y → ρ v (y + b) = ρ v (y + 1 + b) := fun y h => by
    rw [add_right_comm]
    refine vert v vd _ (by omega) ?_
    rw [add_sub_cancel_right (a := y) (b := b)]
    rintro (h' | h' | h'); exacts [by omega, by omega, h h'.2]
  have shift : ∀ {g : ℕ} {z : ℤ} (y y' : ℤ), (m : ℤ) ∣ y - y' → ρ g (y + z) = ρ g (y' + z) :=
    fun _ _ h' => per _ _ _ (by convert h' using 1; ring)
  have mid : ∀ y, ρ 1 y = ρ 1 0 := uncut fun y => by
    by_cases h1 : Ev m k y ∨ Od m k y
    · exact window hk hkm (per 0) (per 1) (per 2) l0 l1 v0 v2 h1
    by_cases h2 : Ev m j (y - w) ∨ Od m j (y - w)
    · have := window (a := fun y => ρ u (y + a)) (b := fun y => ρ 1 (y + w))
        (e := fun y => ρ v (y + b)) hj hjm shift shift shift r0 r1 vu vv h2
      simp only [sub_add_cancel] at this
      rw [this]; congr 1; ring
    · exact vert 1 (by omega) y (by rintro (h' | h' | h'); exacts [by omega, h1 h'.2, by omega])
        (by rintro (h' | h' | h'); exacts [by omega, h2 h'.2, by omega])
  -- a column next to the middle one
  have side : ∀ {f : ℤ → K.ConnectedComponent} {P : ℤ → Prop} {y₀ : ℤ}, P y₀ →
      (∀ y, ¬ P y → f y = f (y + 1)) → (∀ y, P y → f y = ρ 1 0 ∧ f (y + 1) = ρ 1 0) →
      ∀ y, f y = ρ 1 0 := by
    intro f P y₀ h0 h1 h2 y
    have h3 := uncut (a := f) fun y => by
      by_cases h : P y
      · rw [(h2 y h).1, (h2 y h).2]
      · exact h1 y h
    rw [h3 y, ← h3 y₀, (h2 y₀ h0).1]
  have e0 : ∀ {n : ℕ}, 1 ≤ n → Ev m n 0 := fun h => ⟨0, h, by simp⟩
  have o1 : ∀ {n : ℕ}, 1 ≤ n → Od m n 1 := fun h => ⟨0, h, by simp⟩
  have final : ∀ g : ℕ, g < d → ∀ y, ρ g y = ρ 1 0 := by
    intro g hg y
    rcases cover g hg with h | rfl | rfl
    · interval_cases g
      · exact side (e0 hk) v0 (fun y h => ⟨(l0 y h).1.trans (mid _), (l0 y h).2.trans (mid _)⟩) y
      · exact mid y
      · exact side (o1 hk) v2 (fun y h => ⟨(l1 y h).1.symm.trans (mid _), (l1 y h).2.symm.trans (mid _)⟩) y
    · have := side (f := fun y => ρ g (y + a)) (e0 hj) vu (fun y h =>
        ⟨(r0 y h).1.trans (mid _), (r0 y h).2.trans (mid _)⟩) (y - a)
      simpa using this
    · have := side (f := fun y => ρ g (y + b)) (o1 hj) vv (fun y h =>
        ⟨(r1 y h).1.symm.trans (mid _), (r1 y h).2.symm.trans (mid _)⟩) (y - b)
      simpa using this
  refine (connected_iff _).2 ⟨fun x x' => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj x
  obtain ⟨i', z', rfl⟩ := T.surj x'
  have low : ∀ i : ℤ, (i % d).toNat < d := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((final _ (low i) _).trans (final _ (low i') _).symm)

/-! ### Two bundles of tours of five classes -/

/-- An even order and an even shift: the exchanges of `LiftedZigzag.lean` and `LiftedParity.lean`. -/
theorem isHamiltonDecomposableInto_of_even_shift_five [Finite A] (T : Tour s m 5 p c)
    (T' : Tour s m 5 q c') (hm : m % 2 = 0) (h4 : 4 ≤ m) (h : c % 2 = 0 ∨ c' % 2 = 0)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have hG' : graph s q ⊔ graph s p ⊔ circulantGraph {s} = G := by
    rw [sup_comm (graph s q)]; exact hG
  rcases Int.emod_two_eq_zero_or_one c with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one c' with h2 | h2
  · exact isHamiltonDecomposableInto_of_even_shifts T T' rfl (by omega) hm h4 h1 h2 D hG
  · exact isHamiltonDecomposableInto_of_odd_even T' T rfl le_rfl hm h4 h2 h1 D.symm hG'
  · exact isHamiltonDecomposableInto_of_odd_even T T' rfl le_rfl hm h4 h1 h2 D hG
  · omega

/-- **Two bundles of tours of five classes**, neither shift a multiple of `m`, or both through the
classes in the same order. -/
theorem isHamiltonDecomposableInto_of_five [Finite A] (T : Tour s m 5 p c) (T' : Tour s m 5 q c')
    (hm : 3 ≤ m) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G)
    (h : ¬ (m : ℤ) ∣ c ∧ ¬ (m : ℤ) ∣ c' ∨ ∃ η : ℤ → ℤ, ∀ i, q i = pt s p i (η i)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  by_cases even : m % 2 = 0 ∧ (c % 2 = 0 ∨ c' % 2 = 0)
  · exact isHamiltonDecomposableInto_of_even_shift_five T T' even.1 (by omega) even.2 D hG
  have o₁ : Int.gcd c m % 2 = 1 := gcd_odd (by omega)
  have o₂ : Int.gcd c' m % 2 = 1 := gcd_odd (by omega)
  by_cases g₁ : Int.gcd c m = 1
  · exact of_whole T T' (by omega) hm g₁ D hG
  by_cases g₂ : Int.gcd c' m = 1
  · exact of_whole T' T (by omega) hm g₂ D.symm (by rw [sup_comm (graph s q)]; exact hG)
  rcases h with ⟨n₁, n₂⟩ | ⟨η, hη⟩
  swap
  · exact of_path T T' rfl le_rfl (by omega) o₁ o₂ g₁ g₂ D hG (τ := id) hη
      ⟨0, 1, 1, 1, 2, Or.inl rfl, Or.inl rfl, by simp, by simp, Or.inr ⟨rfl, rfl⟩⟩
  choose τ η hτ using fun i => T.surj (q i)
  rcases path_or_double (d := 5) rfl le_rfl (places_add T T' hτ)
    (places_succ T T' (by omega) hτ) with P | ⟨i, ε, hε, ⟨n, hn⟩, ⟨n', hn'⟩⟩
  · exact of_path T T' rfl le_rfl (by omega) o₁ o₂ g₁ g₂ D hG hτ P
  -- the second goes through the classes two by two
  have half : ∀ {c : ℤ}, Int.gcd c m % 2 = 1 → Int.gcd c m ≠ 1 → ¬ (m : ℤ) ∣ c →
      ∃ k, 1 ≤ k ∧ 2 * (2 * k + 1) ≤ m ∧ Int.gcd c m = 2 * k + 1 := by
    intro c h1 h2 h3
    obtain ⟨e, he⟩ : Int.gcd c m ∣ m := by exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
    have h4 : e ≠ 0 := by rintro rfl; omega
    have h5 : e ≠ 1 := by
      rintro rfl
      refine h3 ?_
      have := Int.gcd_dvd_left c (m : ℤ)
      rwa [show Int.gcd c m = m by omega] at this
    have h6 : Int.gcd c m * 2 ≤ m := by
      conv_rhs => rw [he]
      exact Nat.mul_le_mul_left _ (by omega)
    exact ⟨Int.gcd c m / 2, by omega, by omega, by omega⟩
  obtain ⟨k, k1, k2, k3⟩ := half o₁ g₁ n₁
  obtain ⟨j, j1, j2, j3⟩ := half o₂ g₂ n₂
  have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  obtain ⟨T₁, G₁⟩ := T.read hε (τ i + ε) 0
  set p' := fun n => p (ε * n + (τ i + ε)) + (0 : ℤ) • s with hp'
  have at' : ∀ {l : ℤ} (g : ℕ) (r : ℤ), τ l = ε * g + (τ i + ε) + (ε * r) * (5 : ℕ) →
      ∀ y, pt s q l y = pt s p' g (y + (η l + ε * r * c)) := by
    intro l g r h1 y
    have h3 := hτ l
    rw [h1, T.pt_shift] at h3
    simp only [pt, hp'] at h3 ⊢
    rw [h3]; module
  have a0 := at' (l := i) 4 (-1) (by push_cast; ring)
  have a1 := at' (l := i + 1) 1 (ε * n) (by
    push_cast at hn ⊢; linear_combination hn - 5 * n * ε2)
  have a2 := at' (l := i + 2) 3 (ε * n') (by
    push_cast at hn' ⊢; linear_combination hn' - 5 * n' * ε2)
  generalize η i + _ = b₀ at a0
  generalize η (i + 1) + _ = b₁ at a1
  generalize η (i + 2) + _ = b₂ at a2
  obtain ⟨T₂, G₂⟩ := T'.read (Or.inl rfl) i (2 * k - b₁)
  have lifted : ∀ {l g : ℤ} (l' : ℤ) {b : ℤ}, l = l' + i →
      (∀ y, pt s q l y = pt s p' g (y + b)) → ∀ y,
        q (1 * l' + i) + (2 * k - b₁) • s + y • s = pt s p' g (y + (2 * k - b₁ + b)) := by
    intro l g l' b h1 h2 y
    have := h2 (y + (2 * k - b₁))
    rw [add_assoc] at this
    rw [← this, h1, one_mul, pt]; module
  refine isHamiltonDecomposableInto_of_middle T₁ T₂ (by omega) hm k1 j1 (by omega) (by omega)
    (by rw [gcd_sign hε, k3]) (by rw [one_mul, j3]) (by rw [G₁, G₂]; exact D)
    (by rw [G₁, G₂]; exact hG) (u := 4) (v := 3) (w := 2 * k) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun g hg => by omega) (lifted 0 (by ring) a0) (fun y => ?_)
    (lifted 2 (by ring) a2) fun y h1 h2 => ?_
  · have := lifted 1 (by ring) a1 y
    rwa [sub_add_cancel] at this
  · have r1 : ∀ {n : ℕ} {y : ℤ}, Ev m n y ∨ Od m n y → ∃ z : ℤ, 0 ≤ z ∧ z < 2 * n ∧
        (m : ℤ) ∣ y - z := by
      rintro n y (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      exacts [⟨_, by omega, by omega, h⟩, ⟨_, by omega, by omega, h⟩]
    obtain ⟨z, z1, z2, z3⟩ := r1 h1
    obtain ⟨z', z1', z2', z3'⟩ := r1 h2
    have := small (Int.dvd_sub z3 z3') (by omega) (by omega)
    omega

/-! ### Another pair of tours -/

/-- The classes of the first tour: 0, 1, 2, 4, 3. -/
def fiveX (g : ℤ) : ℤ := if g = 3 then 4 else if g = 4 then 3 else g

/-- The classes of the second tour: 0, 2, 3, 1, 4. -/
def fiveY (g : ℤ) : ℤ := if g = 1 then 2 else if g = 2 then 3 else if g = 3 then 1 else g

/-- A tour given by its first five places. -/
theorem tour_of_table (T : Tour s m 5 (fun i => i • r) c) (h5 : (5 : ℤ) • r = 0) {X Y U : ℤ → ℤ}
    (hY : ∀ g : ℤ, 0 ≤ g → g < 5 → 0 ≤ Y g ∧ Y g < 5 ∧ X (Y g) = g)
    (hX : ∀ g : ℤ, 0 ≤ g → g < 5 → 0 ≤ X g ∧ X g < 5 ∧ Y (X g) = g) (w : ℤ) :
    Tour s m 5 (fun i => X (i % 5) • r + (U (i % 5) + i / 5 * w) • s) w := by
  have red : ∀ i : ℤ, i • r = (i % 5) • r := fun i => by
    conv_lhs => rw [← Int.emod_add_mul_ediv i 5, add_smul, mul_comm, mul_smul, h5, smul_zero,
      add_zero]
  refine tour_of_classes T.order (fun i => ?_) (fun x => ?_) fun i i' h => ?_
  · rw [show (i + (5 : ℕ)) % 5 = i % 5 by omega, show (i + (5 : ℕ)) / 5 = i / 5 + 1 by omega]
    module
  · obtain ⟨i, y, rfl⟩ := T.surj x
    obtain ⟨y1, y2, y3⟩ := hY (i % 5) (by omega) (by omega)
    refine ⟨Y (i % 5), y - U (Y (i % 5)), ?_⟩
    simp only [pt]
    rw [Int.emod_eq_of_lt y1 y2, Int.ediv_eq_zero_of_lt y1 y2, y3, red i]
    module
  · obtain ⟨y, hy⟩ := h
    simp only at hy
    obtain ⟨a1, a2, a3⟩ := hX (i % 5) (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := hX (i' % 5) (by omega) (by omega)
    have h1 := T.inj (i := X (i % 5)) (y := U (i % 5) + i / 5 * w) (i' := X (i' % 5))
      (y' := U (i' % 5) + i' / 5 * w + y) (by
        simp only [pt]; rw [add_smul _ y, hy]; abel)
    have h2 := small h1 (by push_cast; omega) (by push_cast; omega)
    have h3 : i % 5 = i' % 5 := by rw [← a3, ← b3, show X (i % 5) = X (i' % 5) by omega]
    omega

/-- An edge of a bundle is a step from one of the first `d` places. -/
theorem exists_place (T : Tour s m d p c) (hd : 0 < d) {x x' : A} (h : (graph s p).Adj x x') :
    ∃ (g : ℕ) (y : ℤ), g < d ∧ (x = pt s p g y ∧ x' = pt s p (g + 1) y ∨
      x' = pt s p g y ∧ x = pt s p (g + 1) y) := by
  have key : ∀ i y : ℤ, ∃ (g : ℕ) (y' : ℤ), g < d ∧ pt s p i y = pt s p g y' ∧
      pt s p (i + 1) y = pt s p (g + 1) y' := fun i y => by
    have h1 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
    have h3 := T.pt_mod hd i y
    exact ⟨(i % d).toNat, y + i / d * c, by omega, h3, T.pt_move h3 1⟩
  rw [graph, fromRel_adj] at h
  rcases h.2 with ⟨i, y, rfl, rfl⟩ | ⟨i, y, rfl, rfl⟩ <;> obtain ⟨g, y', h1, h2, h3⟩ := key i y
  exacts [⟨g, y', h1, Or.inl ⟨h2, h3⟩⟩, ⟨g, y', h1, Or.inr ⟨h2, h3⟩⟩]

/-- **The second pair of tours**, when `5 r = 0` and `t = 2 r + w s`: the classes in the orders
0, 1, 2, 4, 3 and 0, 2, 3, 1, 4. The shifts are `2 w` and `-w`. -/
theorem exists_tours_five (T : Tour s m 5 (fun i => i • r) c) (h5 : (5 : ℤ) • r = 0) {w : ℤ}
    (ht : t = (2 : ℤ) • r + w • s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) : ∃ p q : ℤ → A, Tour s m 5 p (2 * w) ∧ Tour s m 5 q (-w) ∧
      Disjoint (graph s p) (graph s q) ∧ graph s p ⊔ graph s q ⊔ circulantGraph {s} =
        circulantGraph {s, r, t} := by
  let U : ℤ → ℤ := fun g => if g = 3 ∨ g = 4 then w else 0
  let V : ℤ → ℤ := fun g => if g = 1 ∨ g = 2 then w else if g = 4 then -w else 0
  have T₁ := tour_of_table T h5 (X := fiveX) (Y := fiveX) (U := U)
    (fun g h1 h2 => by unfold fiveX; split_ifs <;> omega)
    (fun g h1 h2 => by unfold fiveX; split_ifs <;> omega) (2 * w)
  have T₂ := tour_of_table T h5 (X := fiveY)
    (Y := fun g => if g = 2 then 1 else if g = 3 then 2 else if g = 1 then 3 else g) (U := V)
    (fun g h1 h2 => by unfold fiveY; split_ifs <;> omega)
    (fun g h1 h2 => by unfold fiveY; split_ifs <;> omega) (-w)
  set p := fun i : ℤ => fiveX (i % 5) • r + (U (i % 5) + i / 5 * (2 * w)) • s with hp
  set q := fun i : ℤ => fiveY (i % 5) • r + (V (i % 5) + i / 5 * -w) • s with hq
  have p0 : p 0 = 0 := by simp [hp, fiveX, U]
  have p1 : p 1 = r := by simp [hp, fiveX, U]
  have p2 : p 2 = (2 : ℤ) • r := by simp [hp, fiveX, U]
  have p3 : p 3 = (4 : ℤ) • r + w • s := by simp [hp, fiveX, U]
  have p4 : p 4 = (3 : ℤ) • r + w • s := by simp [hp, fiveX, U]
  have p5 : p 5 = (2 * w) • s := by simp [hp, fiveX, U]
  have q0 : q 0 = 0 := by simp [hq, fiveY, V]
  have q1 : q 1 = (2 : ℤ) • r + w • s := by simp [hq, fiveY, V]
  have q2 : q 2 = (3 : ℤ) • r + w • s := by simp [hq, fiveY, V]
  have q3 : q 3 = r := by simp [hq, fiveY, V]
  have q4 : q 4 = (4 : ℤ) • r + (-w) • s := by simp [hq, fiveY, V]
  have q5 : q 5 = (-w) • s := by simp [hq, fiveY, V]
  -- the edges of each, by their classes
  have E₁ : ∀ {x x'}, (graph s p).Adj x x' → ∃ a b y y' : ℤ, x = pt s (fun i => i • r) a y ∧
      x' = pt s (fun i => i • r) b y' ∧ (a = 0 ∧ (b = 1 ∨ b = 3) ∨ a = 1 ∧ (b = 0 ∨ b = 2) ∨
        a = 2 ∧ (b = 1 ∨ b = 4) ∨ a = 3 ∧ (b = 0 ∨ b = 4) ∨ a = 4 ∧ (b = 2 ∨ b = 3)) := by
    intro x x' h
    obtain ⟨g, y, hg, h⟩ := exists_place T₁ (by omega) h
    have key : ∃ a b z z' : ℤ, pt s p g y = pt s (fun i => i • r) a z ∧
        pt s p (g + 1) y = pt s (fun i => i • r) b z' ∧ (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨
          a = 2 ∧ b = 4 ∨ a = 4 ∧ b = 3 ∨ a = 3 ∧ b = 0) := by
      interval_cases g
      · exact ⟨0, 1, y, y, by simp [pt, p0], by simp [pt, p1], by omega⟩
      · exact ⟨1, 2, y, y, by simp [pt, p1], by simp [pt, p2], by omega⟩
      · exact ⟨2, 4, y, w + y, by simp [pt, p2], by simp [pt, p3, add_smul, add_assoc], by omega⟩
      · exact ⟨4, 3, w + y, w + y, by simp [pt, p3, add_smul, add_assoc],
          by simp [pt, p4, add_smul, add_assoc], by omega⟩
      · exact ⟨3, 0, w + y, 2 * w + y, by simp [pt, p4, add_smul, add_assoc],
          by simp [pt, p5, add_smul], by omega⟩
    obtain ⟨a, b, z, z', e1, e2, e3⟩ := key
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, z, z', e1, e2, by omega⟩
    · exact ⟨b, a, z', z, e2, e1, by omega⟩
  have E₂ : ∀ {x x'}, (graph s q).Adj x x' → ∃ a b y y' : ℤ, x = pt s (fun i => i • r) a y ∧
      x' = pt s (fun i => i • r) b y' ∧ (a = 0 ∧ (b = 2 ∨ b = 4) ∨ a = 1 ∧ (b = 3 ∨ b = 4) ∨
        a = 2 ∧ (b = 0 ∨ b = 3) ∨ a = 3 ∧ (b = 1 ∨ b = 2) ∨ a = 4 ∧ (b = 0 ∨ b = 1)) := by
    intro x x' h
    obtain ⟨g, y, hg, h⟩ := exists_place T₂ (by omega) h
    have key : ∃ a b z z' : ℤ, pt s q g y = pt s (fun i => i • r) a z ∧
        pt s q (g + 1) y = pt s (fun i => i • r) b z' ∧ (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 3 ∨
          a = 3 ∧ b = 1 ∨ a = 1 ∧ b = 4 ∨ a = 4 ∧ b = 0) := by
      interval_cases g
      · exact ⟨0, 2, y, w + y, by simp [pt, q0], by simp [pt, q1, add_smul, add_assoc], by omega⟩
      · exact ⟨2, 3, w + y, w + y, by simp [pt, q1, add_smul, add_assoc],
          by simp [pt, q2, add_smul, add_assoc], by omega⟩
      · exact ⟨3, 1, w + y, y, by simp [pt, q2, add_smul, add_assoc], by simp [pt, q3], by omega⟩
      · exact ⟨1, 4, y, -w + y, by simp [pt, q3], by simp [pt, q4, add_smul, add_assoc], by omega⟩
      · exact ⟨4, 0, -w + y, -w + y, by simp [pt, q4, add_smul, add_assoc],
          by simp [pt, q5, add_smul], by omega⟩
    obtain ⟨a, b, z, z', e1, e2, e3⟩ := key
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, z, z', e1, e2, by omega⟩
    · exact ⟨b, a, z', z, e2, e1, by omega⟩
  refine ⟨p, q, T₁, T₂, ?_, ?_⟩
  · rw [disjoint_left]
    intro x x' h h'
    obtain ⟨a, b, y, y', e1, e2, e3⟩ := E₁ h
    obtain ⟨a', b', z, z', e1', e2', e3'⟩ := E₂ h'
    have h3 := small (T.inj (e1.symm.trans e1')) (by push_cast; omega) (by push_cast; omega)
    have h4 := small (T.inj (e2.symm.trans e2')) (by push_cast; omega) (by push_cast; omega)
    omega
  -- each step of `r` or `t` is in one of the two
  have r0 : r ≠ 0 := fun h => r2 (by rw [h, add_zero])
  have t0 : t ≠ 0 := fun h => t2 (by rw [h, add_zero])
  have go₁ : ∀ i y : ℤ, (graph s p).Adj (p i + y • s) (p (i + 1) + y • s) := fun i y =>
    (graph_adj T₁ (by omega)).2 (Or.inl rfl)
  have go₂ : ∀ i y : ℤ, (graph s q).Adj (q i + y • s) (q (i + 1) + y • s) := fun i y =>
    (graph_adj T₂ (by omega)).2 (Or.inl rfl)
  have up : ∀ x, ((graph s p).Adj x (x + r) ∨ (graph s q).Adj x (x + r)) ∧
      ((graph s p).Adj x (x + t) ∨ (graph s q).Adj x (x + t)) := by
    intro x
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [T.pt_mod (by omega) i y]
    have hg : (i % (5 : ℕ)).toNat < 5 := by omega
    generalize (i % (5 : ℕ)).toNat = g at *
    generalize y + _ = y
    simp only [pt]
    interval_cases g
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · convert go₁ 0 y using 1 <;> norm_num [p0, p1, add_comm]
      · convert go₂ 0 y using 1 <;> norm_num [q0, q1, ht, add_comm]
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · convert go₁ 1 y using 1 <;> norm_num [p1, p2]; module
      · convert (go₂ 2 y).symm using 1 <;> norm_num [q2, q3, ht]; module
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · convert go₂ 1 (y - w) using 1 <;> norm_num [q1, q2] <;> module
      · convert go₁ 2 y using 1 <;> norm_num [p2, p3, ht]; module
    · refine ⟨Or.inl ?_, Or.inl ?_⟩
      · convert (go₁ 3 (y - w)).symm using 1 <;> norm_num [p3, p4] <;> module
      · convert go₁ 4 (y - w) using 1 <;> norm_num [p4, p5, ht]
        · module
        · linear_combination (norm := module) h5
    · refine ⟨Or.inr ?_, Or.inr ?_⟩
      · convert go₂ 4 (y + w) using 1 <;> norm_num [q4, q5]
        · module
        · linear_combination (norm := module) h5
      · convert (go₂ 3 (y + w)).symm using 1 <;> norm_num [q3, q4, ht]
        · module
        · linear_combination (norm := module) h5
  have down : ∀ {x x'}, (graph s p ⊔ graph s q).Adj x x' →
      x' = x + r ∨ x' = x - r ∨ x' = x + t ∨ x' = x - t := by
    intro x x' h
    have turn : ∀ {x x' : A}, x' = x + r ∨ x' = x - r ∨ x' = x + t ∨ x' = x - t →
        x = x' + r ∨ x = x' - r ∨ x = x' + t ∨ x = x' - t := by
      rintro x x' (rfl | rfl | rfl | rfl) <;> simp
    rcases h with h | h
    · obtain ⟨g, y, hg, h⟩ := exists_place T₁ (by omega) h
      have key : pt s p (g + 1) y = pt s p g y + r ∨ pt s p (g + 1) y = pt s p g y - r ∨
          pt s p (g + 1) y = pt s p g y + t ∨ pt s p (g + 1) y = pt s p g y - t := by
        simp only [pt]
        interval_cases g
        · left; norm_num [p0, p1, add_comm]
        · left; norm_num [p1, p2]; module
        · right; right; left; norm_num [p2, p3, ht]; module
        · right; left; norm_num [p3, p4]; module
        · right; right; left; norm_num [p4, p5, ht]; linear_combination (norm := module) -h5
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [key, turn key]
    · obtain ⟨g, y, hg, h⟩ := exists_place T₂ (by omega) h
      have key : pt s q (g + 1) y = pt s q g y + r ∨ pt s q (g + 1) y = pt s q g y - r ∨
          pt s q (g + 1) y = pt s q g y + t ∨ pt s q (g + 1) y = pt s q g y - t := by
        simp only [pt]
        interval_cases g
        · right; right; left; norm_num [q0, q1, ht, add_comm]
        · left; norm_num [q1, q2]; module
        · right; right; right; norm_num [q2, q3, ht]; module
        · right; right; right; norm_num [q3, q4, ht]; linear_combination (norm := module) h5
        · left; norm_num [q4, q5]; linear_combination (norm := module) -h5
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [key, turn key]
  rw [circulantGraph_split]
  congr 1
  ext x x'
  have e : (circulantGraph {r, t}).Adj x x' ↔
      (circulantGraph {r}).Adj x x' ∨ (circulantGraph {t}).Adj x x' := by
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [e, step_adj r0, step_adj t0]
  refine ⟨fun h => by have := down h; tauto, ?_⟩
  rintro ((rfl | rfl) | rfl | rfl)
  · exact (up x).1
  · have := (up (x - r)).1
    rw [sub_add_cancel] at this
    exact this.imp Adj.symm Adj.symm
  · exact (up x).2
  · have := (up (x - t)).2
    rw [sub_add_cancel] at this
    exact this.imp Adj.symm Adj.symm

/-! ### Any group -/

/-- `5 r = 0` and `t = 2 r + w s`, `s` of odd order. -/
theorem isHamiltonDecomposableInto_of_five_split [Finite A]
    (T : Tour s (addOrderOf s) 5 (fun i => i • r) c) (h5 : (5 : ℤ) • r = 0) {w : ℤ}
    (ht : t = (2 : ℤ) • r + w • s) (hd : (AddSubgroup.zmultiples s).index = 5)
    (hm : addOrderOf s % 2 = 1) (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  by_cases hw : ((addOrderOf s : ℕ) : ℤ) ∣ w
  · -- the product of a cycle with the complete graph on five elements
    obtain rfl : t = 2 • r := by rw [ht, (T.order w).2 hw, add_zero]; module
    have or : addOrderOf r = 5 := by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      refine addOrderOf_eq_prime (by rw [← h5]; module) fun h => r2 (by rw [h, add_zero])
    have := LayerStages.isHamiltonDecomposableInto_of_small_layers (a := s) (e := r) (N := 5)
      (p := 1) (q := 2) (x := addOrderOf s) (r := 0) or
      (by rw [← AddSubgroup.card_mul_index (AddSubgroup.zmultiples s), Nat.card_zmultiples, hd])
      (by
        refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
        obtain ⟨i, y, rfl⟩ := T.surj x
        exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
          (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _))
      (by rw [addOrderOf_nsmul_eq_zero, zero_smul]) m3 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by rw [Nat.gcd_zero_left]; omega) (fun h => absurd h.1 (by decide))
    rwa [one_smul] at this
  · obtain ⟨p, q, T₁, T₂, D, hG⟩ := exists_tours_five T h5 ht r2 t2
    refine isHamiltonDecomposableInto_of_five T₁ T₂ m3 D hG (Or.inl ⟨fun h => hw ?_, fun h =>
      hw (Int.dvd_neg.1 h)⟩)
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h (by
      rw [Int.gcd_eq_natAbs]; simpa using (Nat.coprime_two_right.2 (Nat.odd_iff.2 hm)))

/-- `t = l r + w s`, with `l` 1 or 2. -/
theorem isHamiltonDecomposableInto_of_five_step [Finite A] {c' l w : ℤ}
    (T : Tour s (addOrderOf s) 5 (fun i => i • r) c)
    (T' : Tour s (addOrderOf s) 5 (fun i => i • t) c') (hl : l = 1 ∨ l = 2)
    (ht : t = l • r + w • s) (hd : (AddSubgroup.zmultiples s).index = 5) (m3 : 3 ≤ addOrderOf s)
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨D, hG⟩ := step_tours_graphs (by omega) T T' r2 t2 h1 h2
  rcases hl with rfl | rfl
  · exact isHamiltonDecomposableInto_of_five T T' m3 D hG (Or.inr ⟨fun i => i * w, fun i => by
      simp only [pt]; rw [ht]; module⟩)
  by_cases h : ¬ ((addOrderOf s : ℕ) : ℤ) ∣ c ∧ ¬ ((addOrderOf s : ℕ) : ℤ) ∣ c'
  · exact isHamiltonDecomposableInto_of_five T T' m3 D hG (Or.inl h)
  have h : ((addOrderOf s : ℕ) : ℤ) ∣ c ∨ ((addOrderOf s : ℕ) : ℤ) ∣ c' := by tauto
  by_cases hm : addOrderOf s % 2 = 0
  · have h2m : (2 : ℤ) ∣ addOrderOf s := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
    exact isHamiltonDecomposableInto_of_even_shift_five T T' hm (by omega)
      (h.imp (fun h => Int.emod_eq_zero_of_dvd (h2m.trans h)) fun h =>
        Int.emod_eq_zero_of_dvd (h2m.trans h)) D hG
  have five : ∀ {u : A} {c : ℤ}, Tour s (addOrderOf s) 5 (fun i => i • u) c →
      (5 : ℤ) • u = c • s := fun T => by simpa using T.shift 0
  rcases h with h | h
  · exact isHamiltonDecomposableInto_of_five_split T (by rw [five T, (T.order c).2 h]) ht hd
      (by omega) m3 r2 t2 h1 h2
  · -- `-r = 2 t + …`
    have h6 := five T
    rw [show circulantGraph {s, r, t} = circulantGraph {s, t, r} by rw [Set.pair_comm],
      LiftedTours.circulantGraph_neg_right]
    refine isHamiltonDecomposableInto_of_five_split T' (by rw [five T', (T'.order c').2 h])
      (w := -c - 2 * w) ?_ hd (by omega) m3 t2 (fun h => r2 ?_) (fun h => h2 ?_) fun h => h1 ?_
    · rw [ht]; linear_combination (norm := module) -h6
    · rw [← neg_eq_zero, neg_add, h]
    · rw [h]; abel
    · rwa [← sub_eq_add_neg, sub_eq_zero, eq_comm] at h

theorem three_le_addOrderOf [Finite A] (s2 : s + s ≠ 0) : 3 ≤ addOrderOf s := by
  have h0 := addOrderOf_pos s
  have h1 : addOrderOf s ≠ 1 := fun h => s2 (by
    rw [AddMonoid.addOrderOf_eq_one_iff.1 h, add_zero])
  have h2 : addOrderOf s ≠ 2 := fun h => s2 (by
    rw [← two_nsmul, ← h]; exact addOrderOf_nsmul_eq_zero s)
  omega

/-- **A step of index 5**, in any finite commutative group: `±s`, `±r`, `±t` are six different
elements that generate the group, and neither `r` nor `t` is a multiple of `s`. -/
theorem isHamiltonDecomposableInto_of_index_five [Finite A]
    (hd : (AddSubgroup.zmultiples s).index = 5) (s2 : s + s ≠ 0)
    (hr : r ∉ AddSubgroup.zmultiples s) (ht : t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have m3 := three_le_addOrderOf s2
  have z := zero_mem (AddSubgroup.zmultiples s)
  have o5 : (AddSubgroup.zmultiples s).index % 2 = 1 := by omega
  have twice : ∀ {u : A}, u ∉ AddSubgroup.zmultiples s → u + u ≠ 0 := fun hu h =>
    hu (add_self_mem o5 (h ▸ z))
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have top : ∀ {u : A}, u ∉ AddSubgroup.zmultiples s → AddSubgroup.zmultiples (cls s u) = ⊤ :=
    fun {u} hu => zmultiples_eq_top_of_prime_card (p := 5) hd fun h =>
      hu ((QuotientAddGroup.eq_zero_iff u).1 h)
  obtain ⟨c, T⟩ := exists_step_tour (top hr)
  rw [hd] at T
  have tour : ∀ {u : A}, u ∉ AddSubgroup.zmultiples s →
      ∃ c', Tour s (addOrderOf s) 5 (fun i => i • u) c' := fun hu => by
    have := exists_step_tour (top hu)
    rwa [hd] at this
  -- the class of `t`
  obtain ⟨i, y, hi⟩ := T.surj t
  have h5 := T.shift 0
  simp only [zero_add, zero_smul] at h5
  obtain ⟨l, w, hl, e⟩ : ∃ l w : ℤ, (l = 1 ∨ l = 2 ∨ l = -1 ∨ l = -2) ∧ t = l • r + w • s := by
    have key : ∀ l n : ℤ, i = l + 5 * n → t = l • r + (y + n * c) • s := fun l n h => by
      rw [hi, pt, h]
      push_cast at h5
      linear_combination (norm := module) n • h5
    have h0 : i % 5 ≠ 0 := fun h => ht (by
      have := key 0 (i / 5) (by omega)
      rw [zero_smul, zero_add] at this
      exact ⟨_, this.symm⟩)
    rcases (show i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 by omega) with h | h | h | h
    · exact ⟨1, _, by omega, key 1 (i / 5) (by omega)⟩
    · exact ⟨2, _, by omega, key 2 (i / 5) (by omega)⟩
    · exact ⟨-2, _, by omega, key (-2) (i / 5 + 1) (by omega)⟩
    · exact ⟨-1, _, by omega, key (-1) (i / 5 + 1) (by omega)⟩
  by_cases h : l = 1 ∨ l = 2
  · obtain ⟨c', T'⟩ := tour ht
    exact isHamiltonDecomposableInto_of_five_step T T' h e hd m3 (twice hr) (twice ht) h1 h2
  · have ht' : -t ∉ AddSubgroup.zmultiples s := fun h => ht (by simpa using neg_mem h)
    obtain ⟨c', T'⟩ := tour ht'
    rw [LiftedTours.circulantGraph_neg_right]
    exact isHamiltonDecomposableInto_of_five_step T T' (l := -l) (w := -w) (by omega)
      (by rw [e]; module) hd m3 (twice hr) (twice ht') (fun h => h2 (by rw [h]; abel))
      fun h => h1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)

/-- **A step of odd index 5 or more**, of any order. -/
theorem isHamiltonDecomposableInto_of_odd_index_five_le [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hd : (AddSubgroup.zmultiples s).index % 2 = 1)
    (d5 : 5 ≤ (AddSubgroup.zmultiples s).index) (s2 : s + s ≠ 0)
    (hr : r ∉ AddSubgroup.zmultiples s) (ht : t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  by_cases e5 : (AddSubgroup.zmultiples s).index = 5
  · exact isHamiltonDecomposableInto_of_index_five e5 s2 hr ht h1 h2
  have m3 := three_le_addOrderOf s2
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega)
    (fun h => hr (add_self_mem hd h)) (fun h => ht (add_self_mem hd h)) h1 h2
  have hG₁ : graph s p ⊔ graph s q ⊔ circulantGraph {s} = circulantGraph {s, r, t} := by
    rw [hG, circulantGraph_split]
  have hG₂ : graph s q ⊔ graph s p ⊔ circulantGraph {s} = circulantGraph {s, r, t} := by
    rw [sup_comm (graph s q), hG₁]
  by_cases even : addOrderOf s % 2 = 0 ∧ (c % 2 = 0 ∨ c' % 2 = 0)
  · obtain ⟨hm, h⟩ := even
    rcases Int.emod_two_eq_zero_or_one c with e | e <;>
      rcases Int.emod_two_eq_zero_or_one c' with e' | e'
    · exact isHamiltonDecomposableInto_of_even_shifts T T' hd (by omega) hm (by omega) e e' D hG₁
    · exact isHamiltonDecomposableInto_of_odd_even T' T hd d5 hm (by omega) e' e D.symm hG₂
    · exact isHamiltonDecomposableInto_of_odd_even T T' hd d5 hm (by omega) e e' D hG₁
    · omega
  · exact isHamiltonDecomposableInto_of_odd_tours T T' hd (by omega) m3 (gcd_odd (by omega))
      (gcd_odd (by omega)) D hG₁

/-- **A step of index 4 or more**, of any order 3 or more, in any finite commutative group. What is
asked of the two others is that neither has order 1 or 2 modulo it. -/
theorem isHamiltonDecomposableInto_of_index_four_le [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (d4 : 4 ≤ (AddSubgroup.zmultiples s).index)
    (s2 : s + s ≠ 0) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  rcases Nat.mod_two_eq_zero_or_one (AddSubgroup.zmultiples s).index with hd | hd
  · exact isHamiltonDecomposableInto_of_even_index_four_le gen s2 hd d4 hr ht h1 h2
  · exact isHamiltonDecomposableInto_of_odd_index_five_le gen hd (by omega) s2
      (fun h => hr (add_mem h h)) (fun h => ht (add_mem h h)) h1 h2

end LiftedTours
