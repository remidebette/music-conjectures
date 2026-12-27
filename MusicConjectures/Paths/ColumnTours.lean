module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import MusicConjectures.Paths.TourDirection

/-!
# Two edges a given move apart, passed the same way round

Two steps `a` and `b` generate a finite commutative group. The tour that follows the step `a` in
the columns of `FourNeighbours.lean` goes up one column and down the next. With an odd number of
columns and no switch on the wrap, any move `s` leads from some column to another one that is
passed in the same direction. So some edge of the tour is moved by `s` to another edge of the tour
that is passed the same way round (`exists_dir_pair`).
-/

@[expose] public section

namespace ColumnTours

open SimpleGraph SwitchedTorus ColourSwitch TourDirection

/-! ### Columns with cuts -/

section cuts

variable {α : Type*} {g : ℤ → α} {L : ℤ}

/-- Between two cuts of a column, all is one. -/
theorem run_up (n : ℕ) {x : ℤ} (h : ∀ m : ℕ, m < n → g (x + m) = g (x + m + 1)) :
    g x = g (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih fun m hm => h m (by omega), h n (by omega)]
    congr 1; push_cast; ring

/-- `y` is `d` places above `x`, with `0 < d ≤ L`. -/
theorem exists_above (hL : 0 < L) (x y : ℤ) : ∃ d : ℕ, 0 < d ∧ (d : ℤ) ≤ L ∧ L ∣ y - (x + d) := by
  obtain ⟨h1, h2, h3⟩ := emod_facts hL (y - x - 1)
  refine ⟨((y - x - 1) % L + 1).toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  convert h3 using 1; ring

variable (hg : ∀ j, g (j + L) = g j) (hL : 0 < L)
include hg hL

omit hL in
/-- From the place after the cut `x` up to the next cut `y`. -/
theorem piece {x y : ℤ} {d : ℕ} (hd : 0 < d) (hy : L ∣ y - (x + d))
    (h : ∀ m : ℕ, 0 < m → m < d → g (x + m) = g (x + m + 1)) : g (x + 1) = g y := by
  rw [periodic_of_dvd hg hy, run_up (g := g) (d - 1) (x := x + 1) fun m hm => by
    have := h (m + 1) (by omega) (by omega)
    push_cast at this
    rw [show x + 1 + (m : ℤ) = x + (m + 1) by ring, this]]
  congr 1; omega

omit hg hL in
theorem not_dvd_between {x y : ℤ} {d m : ℕ} (hd : (d : ℤ) ≤ L) (hy : L ∣ y - (x + d))
    (h1 : 0 < m) (h2 : m < d) : ¬ L ∣ x + m - y ∧ ¬ L ∣ x + m - x := by
  constructor <;> intro h
  · have := Int.dvd_add h hy
    rw [show x + (m : ℤ) - y + (y - (x + d)) = -((d : ℤ) - m) by ring, Int.dvd_neg] at this
    have := Int.le_of_dvd (by omega) this
    omega
  · rw [add_sub_cancel_left] at h
    have := Int.le_of_dvd (by omega) h
    omega

/-- One cut. -/
theorem one_cut {x : ℤ} (h : ∀ j, ¬ L ∣ j - x → g j = g (j + 1)) : g (x + 1) = g x := by
  obtain ⟨d, h1, h2, h3⟩ := exists_above hL x x
  exact piece hg h1 h3 fun m m1 m2 => h _ (not_dvd_between h2 h3 m1 m2).2

/-- Two cuts. -/
theorem two_cuts {x y : ℤ} (h : ∀ j, ¬ L ∣ j - x → ¬ L ∣ j - y → g j = g (j + 1)) :
    g (x + 1) = g y := by
  obtain ⟨d, h1, h2, h3⟩ := exists_above hL x y
  exact piece hg h1 h3 fun m m1 m2 =>
    h _ (not_dvd_between h2 h3 m1 m2).2 (not_dvd_between h2 h3 m1 m2).1

/-- Three cuts: after `x` comes `z` or `y`. -/
theorem three_cuts {x y z : ℤ}
    (h : ∀ j, ¬ L ∣ j - x → ¬ L ∣ j - y → ¬ L ∣ j - z → g j = g (j + 1)) :
    g (x + 1) = g z ∨ (g (x + 1) = g y ∧ g (y + 1) = g z) := by
  obtain ⟨d, h1, h2, h3⟩ := exists_above hL x y
  obtain ⟨e, e1, e2, e3⟩ := exists_above hL x z
  have ny := fun m => not_dvd_between (m := m) h2 h3
  have nz := fun m => not_dvd_between (m := m) e2 e3
  rcases Nat.lt_or_ge d e with hde | hde
  · refine Or.inr ⟨piece hg h1 h3 fun m m1 m2 =>
      h _ (ny m m1 m2).2 (ny m m1 m2).1 (nz m m1 (by omega)).1, ?_⟩
    rw [periodic_of_dvd hg (show L ∣ y + 1 - (x + d + 1) by convert h3 using 1; ring)]
    refine piece hg (x := x + d) (d := e - d) (by omega) (by
      convert e3 using 1; push_cast [hde.le]; ring) fun m m1 m2 => ?_
    have k := nz (d + m) (by omega) (by omega)
    have := h (x + (d + m : ℕ)) k.2 (fun h' => by
      have := Int.dvd_add h' h3
      rw [show x + ((d + m : ℕ) : ℤ) - y + (y - (x + d)) = m by push_cast; ring] at this
      have := Int.le_of_dvd (by omega) this
      omega) k.1
    push_cast at this
    rw [show x + (d : ℤ) + m = x + (d + m) by ring, this]
  · exact Or.inl (piece hg e1 e3 fun m m1 m2 =>
      h _ (nz m m1 m2).2 (ny m m1 (by omega)).1 (nz m m1 m2).1)

end cuts

/-- **The columns, with two more cuts**, at `y` in the first and at `y'` in the column `i₀`, an
even number of columns away: the piece above the first cut ends below the second. -/
theorem same_way {α : Type*} {f : ℕ → ℤ → α} {L : ℤ} {H : ℕ} {w : ℕ → ℤ} (hL : 0 < L)
    (per : ∀ i j, f i (j + L) = f i j) (low : ∀ i < H, f i (w i) = f (i + 1) (w i))
    (high : ∀ i < H, f i (w i + 1) = f (i + 1) (w i + 1)) {i₀ : ℕ} {y y' : ℤ} (hi : i₀ ≤ H)
    (h2 : i₀ % 2 = 0)
    (col : ∀ i ≤ H, ∀ j, (i < H → ¬ L ∣ j - w i) → (0 < i → ¬ L ∣ j - w (i - 1)) →
      (i = 0 → ¬ L ∣ j - y) → (i = i₀ → ¬ L ∣ j - y') → f i j = f i (j + 1)) :
    f 0 (y + 1) = f i₀ y' := by
  -- beyond the column `i₀` the two sides of each cut are joined
  have far : ∀ n i, i + n + 1 = H → i₀ ≤ i → f i (w i + 1) = f i (w i) := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      rw [low i (by omega), high i (by omega)]
      exact one_cut (per _) hL fun j h1 =>
        col _ (by omega) j (by omega) (fun _ => by simpa using h1) (by omega) (by omega)
    | succ n ih =>
      intro i hn h
      have h3 := ih (i + 1) (by omega) (by omega)
      have c := fun {x y : ℤ} (hx : x = w i ∧ y = w (i + 1) ∨ x = w (i + 1) ∧ y = w i) =>
        two_cuts (per (i + 1)) hL (x := x) (y := y) fun j h1 h2 => by
          refine col _ (by omega) j (fun _ => ?_) (fun _ => ?_) (by omega) (by omega)
          · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          · rw [Nat.add_sub_cancel]
            rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rw [low i (by omega), high i (by omega), c (Or.inl ⟨rfl, rfl⟩), ← h3, c (Or.inr ⟨rfl, rfl⟩)]
  rcases Nat.eq_zero_or_pos i₀ with rfl | h0
  · rcases Nat.eq_zero_or_pos H with rfl | hH
    · exact two_cuts (per 0) hL fun j h1 h2 =>
        col 0 le_rfl j (by omega) (by omega) (fun _ => h1) (fun _ => h2)
    · rcases three_cuts (per 0) hL (x := y) (y := w 0) (z := y') fun j h1 h2 h3 =>
        col 0 (by omega) j (fun _ => h2) (by omega) (fun _ => h1) (fun _ => h3) with h | ⟨h, h'⟩
      · exact h
      · rw [h, ← far (H - 1) 0 (by omega) le_rfl, h']
  · -- between the two columns
    have first : f 0 (y + 1) = f 0 (w 0) := two_cuts (per 0) hL fun j h1 h2 =>
      col 0 (by omega) j (fun _ => h2) (by omega) (fun _ => h1) (by omega)
    have cross : ∀ i, 0 < i → i < i₀ → f (i - 1) (w (i - 1) + 1) = f i (w i) ∧
        f i (w i + 1) = f (i - 1) (w (i - 1)) := by
      intro i h1 h3
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel, high i (by omega), low i (by omega)]
      constructor
      · exact two_cuts (per _) hL fun j h4 h5 =>
          col _ (by omega) j (fun _ => h5) (fun _ => by simpa using h4) (by omega) (by omega)
      · exact two_cuts (per _) hL fun j h4 h5 =>
          col _ (by omega) j (fun _ => h4) (fun _ => by simpa using h5) (by omega) (by omega)
    have walk : ∀ k, 2 * k + 1 < i₀ → f (2 * k + 1) (w (2 * k + 1) + 1) = f 0 (w 0) := by
      intro k
      induction k with
      | zero => intro h; exact (cross 1 one_pos h).2
      | succ k ih =>
        intro h
        have c1 := cross (2 * k + 2) (by omega) (by omega)
        have c2 := cross (2 * k + 3) (by omega) (by omega)
        simp only [show 2 * k + 2 - 1 = 2 * k + 1 by omega,
          show 2 * k + 3 - 1 = 2 * k + 2 by omega] at c1 c2
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, c2.2, ← c1.1]
        exact ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, i₀ = 2 * k + 1 + 1 := ⟨i₀ / 2 - 1, by omega⟩
    rw [first, ← walk k (by omega), high _ (by omega)]
    rcases Nat.lt_or_ge (2 * k + 1 + 1) H with h | h
    · rcases three_cuts (per (2 * k + 1 + 1)) hL (x := w (2 * k + 1)) (y := w (2 * k + 1 + 1))
        (z := y') fun j h1 h2 h3 => col _ hi j (fun _ => h2) (fun _ => by simpa using h1)
          (by omega) (fun _ => h3) with h | ⟨h4, h5⟩
      · exact h
      · rw [h4, ← far (H - (2 * k + 1 + 1) - 1) _ (by omega) le_rfl, h5]
    · exact two_cuts (per _) hL fun j h1 h2 =>
        col _ hi j (by omega) (fun _ => by simpa using h1) (by omega) (fun _ => h2)

/-! ### The pair of edges -/

section group

universe u

variable {A : Type u} [AddCommGroup A] {a b : A} {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}

/-- Edges of the two steps are different. -/
theorem edge_ne (st : Steps a b) (x z : A) : s(x, x + b) ≠ s(z, z + a) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact st.ne (add_left_cancel h).symm
  · exact st.ne_neg (by rwa [add_assoc, add_eq_left] at h)

theorem exists_free (hL : 4 ≤ L) (r₁ r₂ r₃ : ℤ) :
    ∃ y : ℤ, ¬ L ∣ y - r₁ ∧ ¬ L ∣ y - r₂ ∧ ¬ L ∣ y - r₃ := by
  have key : ∀ y r : ℤ, 0 ≤ y → y < 4 → L ∣ y - r → y = r % L := fun y r h1 h2 h => by
    rw [← Int.emod_eq_of_lt h1 (show y < L by omega)]
    exact Int.emod_emod_of_dvd y dvd_rfl ▸ (Int.emod_emod_of_dvd y dvd_rfl).symm ▸
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h))
  obtain ⟨y, h0, h1, h2, h3, h4⟩ : ∃ y : ℤ, 0 ≤ y ∧ y < 4 ∧ y ≠ r₁ % L ∧ y ≠ r₂ % L ∧
      y ≠ r₃ % L := by
    by_contra h
    push Not at h
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    omega
  exact ⟨y, fun h => h2 (key _ _ h0 h1 h), fun h => h3 (key _ _ h0 h1 h),
    fun h => h4 (key _ _ h0 h1 h)⟩

variable (G : Grid a b L H c) (st : Steps a b)
include G st

/-- The edge from height `j` to `j + 1` in the column `i` is on the tour if nothing is switched
there. -/
theorem adj_column {i : ℕ} (hi : i ≤ H) {j : ℤ} (h1 : i < H → ¬ L ∣ j - w i)
    (h2 : 0 < i → ¬ L ∣ j - w (i - 1)) : (switched a b (Grid.corners a b H w)).Adj
      (place a b i j) (place a b i (j + 1)) := by
  rw [← Grid.place_add_left]
  refine adj_left st ?_ ?_
  · rw [G.mem_corners (by omega) hi]; exact fun h => h1 h.1 h.2
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [G.place_zero_sub, G.mem_corners (by omega) le_rfl]; exact fun h => absurd h.1 (by omega)
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Grid.place_sub_right, G.mem_corners (by omega) (by omega)]
      exact fun h => h2 h0 h.2

omit st in
theorem edge_place {i i' : ℕ} (hi : i ≤ H) (hi' : i' ≤ H) {j j' : ℤ}
    (h : s(place a b i j, place a b i (j + 1)) = s(place a b i' j', place a b i' (j' + 1))) :
    i = i' ∧ L ∣ j - j' := by
  have h3 := G.three_le
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact G.inj _ hi _ hi' _ _ h1
  · have k1 := (G.inj _ hi _ hi' _ _ h1).2
    have k2 := (G.inj _ hi _ hi' _ _ h2).2
    have := Int.le_of_dvd (by omega) (Int.dvd_sub k2 k1)
    omega

/-- Two edges an even number of columns apart are passed the same way round. -/
theorem dir_columns [Finite A] {f : ℕ → A} {N : ℕ}
    (R : IsRun (switched a b (Grid.corners a b H w)) f N) {i₀ : ℕ} {y y' : ℤ} (hi : i₀ ≤ H)
    (h2 : i₀ % 2 = 0) (y1 : 0 < H → ¬ L ∣ y - w 0) (y2 : i₀ < H → ¬ L ∣ y' - w i₀)
    (y3 : 0 < i₀ → ¬ L ∣ y' - w (i₀ - 1)) (hne : i₀ = 0 → ¬ L ∣ y - y') :
    (Dir f N (place a b 0 y) (place a b 0 (y + 1)) ∧
      Dir f N (place a b i₀ y') (place a b i₀ (y' + 1))) ∨
    (Dir f N (place a b 0 (y + 1)) (place a b 0 y) ∧
      Dir f N (place a b i₀ (y' + 1)) (place a b i₀ y')) := by
  have h3 := G.three_le
  refine R.dir_of_piece (adj_column G st (by omega) y1 (by omega)) (adj_column G st hi y2 y3)
    (fun h => ?_) fun F hF => ?_
  · obtain ⟨h4, h5⟩ := edge_place G (by omega) hi h
    exact hne h4.symm h5
  have side : ∀ x, (x ∈ Grid.corners a b H w ∨ x - a ∈ Grid.corners a b H w) →
      (F x ↔ F (x + b)) := fun x hx => by
    refine hF _ _ (adj_right st hx) ?_ ?_ <;> rw [← Grid.place_add_left] <;> exact edge_ne st _ _
  have mem : ∀ i < H, place a b i (w i) ∈ Grid.corners a b H w := fun i h => ⟨i, h, rfl⟩
  refine iff_of_eq (same_way (f := fun i j => F (place a b i j)) (L := L) (H := H) (w := w)
    (by omega) (fun i j => by rw [G.place_period]) (fun i h => ?_) (fun i h => ?_) hi h2
    fun i hiH j c1 c2 c3 c4 => ?_)
  · rw [← Grid.place_add_right]; exact propext (side _ (Or.inl (mem i h)))
  · rw [← Grid.place_add_right]
    exact propext (side _ (Or.inr (by
      rw [Grid.place_sub_left, add_sub_cancel_right]; exact mem i h)))
  · refine propext (hF _ _ (adj_column G st hiH c1 c2) (fun h => ?_) fun h => ?_)
    · obtain ⟨k1, k2⟩ := edge_place G hiH (by omega) h
      exact c3 k1 k2
    · obtain ⟨k1, k2⟩ := edge_place G hiH hi h
      exact c4 k1 k2

/-- Any move `s` takes some edge of the column tour to one that is passed the same way round. -/
theorem exists_dir_columns [Finite A] {f : ℕ → A} {N : ℕ}
    (R : IsRun (switched a b (Grid.corners a b H w)) f N) (hH : H % 2 = 0) (hL : 4 ≤ L) (s : A) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) := by
  obtain ⟨j, hj, k, rfl⟩ := G.surj s
  have add : ∀ i y, place a b i y + place a b j k = place a b (i + j) (y + k) := fun i y => by
    simp only [place, add_smul]; abel
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · obtain ⟨y, h1, h2, h3⟩ := exists_free hL (w 0) (w j - k) (w (j - 1) - k)
    by_cases h0 : j = 0 ∧ L ∣ k
    · obtain ⟨rfl, h0⟩ := h0
      have e : ∀ x : A, x + place a b 0 k = x := fun x => by
        obtain ⟨q, rfl⟩ := h0
        simp [place, mul_comm L, mul_smul, G.period]
      simp only [e]
      rcases R.dir_or (adj_column G st (i := 0) (j := y) (w := w) (by omega) (fun _ => h1)
        (by omega)) with h | h
      exacts [⟨_, _, h, h⟩, ⟨_, _, h, h⟩]
    have := dir_columns G st R (i₀ := j) (y := y) (y' := y + k) hj h (fun _ => h1)
      (fun _ h' => h2 (by convert h' using 1; ring)) (fun _ h' => h3 (by convert h' using 1; ring))
      (fun h1 h' => h0 ⟨h1, by rw [← Int.dvd_neg]; convert h' using 1; ring⟩)
    rcases this with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ⟨_, _, d1, by rwa [add, add, zero_add, add_right_comm]⟩
    · exact ⟨_, _, d1, by rwa [add, add, zero_add, add_right_comm]⟩
  · obtain ⟨y, h1, h2, h3⟩ := exists_free hL (w 0 - k - c) (w (H + 1 - j)) (w (H + 1 - j - 1))
    have := dir_columns G st R (i₀ := H + 1 - j) (y := y + k + c) (y' := y) (by omega) (by omega)
      (fun _ h' => h1 (by convert h' using 1; ring)) (fun _ => h2) (fun _ => h3) (by omega)
    have back : ∀ y, place a b (H + 1 - j) y + place a b j k = place a b 0 (y + k + c) := by
      intro y
      rw [add, show H + 1 - j + j = H + 1 by omega, ← Grid.place_add_right, G.place_wrap]
    rcases this with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ⟨_, _, d2, by rwa [back, back, add_right_comm y 1, add_right_comm (y + k) 1]⟩
    · exact ⟨_, _, d2, by rwa [back, back, add_right_comm y 1, add_right_comm (y + k) 1]⟩

omit G st

/-- Two Hamilton cycles that share out the edges, and in the first an edge that `s` moves to one
passed the same way round. -/
def HasPair (a b s : A) : Prop :=
  ∃ C : Bool → SimpleGraph A,
    (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) (C r)) ∧
    Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {a, b} ∧
    ∃ f N u v, IsRun (C false) f N ∧ Dir f N u v ∧ Dir f N (u + s) (v + s)

theorem hasPair_of_open [Finite A] (G : Grid a b L H c) (st : Steps a b)
    (hS : Grid.GoodAt a b H w) (hH : H % 2 = 0) (hL : 4 ≤ L) (s : A) : HasPair a b s := by
  have e := sup_switched (S := Grid.corners a b H w) st
  have key : ∀ {K}, K ≤ circulantGraph {a, b} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  have k1 := key (e ▸ le_sup_left) (encard_neighborSet st hS.1) hS.2.1
  have k2 := key (e ▸ le_sup_right) (encard_neighborSet st.symm hS.1.symm) hS.2.2
  obtain ⟨f, N, R⟩ := exists_isRun k1
  obtain ⟨u, v, h1, h2⟩ := exists_dir_columns G st R hH hL s
  refine ⟨fun r => bif r then switched b a (Grid.corners a b H w) else
    switched a b (Grid.corners a b H w), ?_, disjoint_switched st, e, f, N, u, v, R, h1, h2⟩
  rintro (_ | _)
  exacts [k1, k2]

theorem HasPair.of_eq {a' b' s : A} (h : HasPair a' b' s)
    (e : circulantGraph {a', b'} = circulantGraph {a, b}) : HasPair a b s := by
  unfold HasPair at h ⊢
  rwa [e] at h

theorem circulantGraph_neg (a b : A) : circulantGraph {a, -b} = circulantGraph {a, b} := by
  ext x y
  have h1 : x - y = -b ↔ y - x = b := by rw [← neg_sub, neg_inj]
  have h2 : y - x = -b ↔ x - y = b := by rw [← neg_sub, neg_inj]
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
  tauto

/-- **The pair of edges.** `a` and `b` generate a finite commutative group, the multiples of each
have an odd number of classes, and a homomorphism to `ZMod 2` sends both to 1. Then for any `s`
there are two Hamilton cycles that share out the edges of the four neighbours, and in the first an
edge that `s` moves to one passed the same way round. -/
theorem exists_hasPair [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤)
    (oa : Odd (AddSubgroup.zmultiples a).index) (ob : Odd (AddSubgroup.zmultiples b).index)
    {φ : A →+ ZMod 2} (ha : φ a = 1) (hb : φ b = 1) (s : A) : HasPair a b s := by
  have main : ∀ {a b : A}, Steps a b → Odd (AddSubgroup.zmultiples a).index → φ a = 1 → φ b = 1 →
      ∀ {L H c}, Grid a b L H c → (AddSubgroup.zmultiples a).index = H + 1 →
        Int.gcd c L ≤ H + 1 → HasPair a b s := by
    intro a b st oa ha hb L H c G hi hgH
    rw [hi, Nat.odd_iff] at oa
    have hL := G.three_le
    have e1 := congrArg φ G.period
    have e2 := congrArg φ G.wrap
    simp only [map_zsmul, map_nsmul, ha, hb, map_zero, zsmul_one, nsmul_one] at e1 e2
    have hL2 : L % 2 = 0 := Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd L 2).1 e1)
    have hc2 : c % 2 = 1 := by
      have : (((H + 1 : ℕ) : ℤ) : ZMod 2) = (c : ZMod 2) := by exact_mod_cast e2
      have := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 this
      push_cast at this
      omega
    have hgo : Int.gcd c L % 2 = 1 := by
      have h1 : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
      rcases Nat.mod_two_eq_zero_or_one (Int.gcd c L) with h | h
      · have := (show (2 : ℤ) ∣ Int.gcd c L by omega).trans h1
        omega
      · exact h
    rcases G.openShape st hgH (by omega) with ⟨w, -, h⟩ | ⟨w, -, h⟩
    · exact hasPair_of_open G st h (by omega) (by omega) s
    · exact (hasPair_of_open G.neg st.neg h (by omega) (by omega) s).of_eq (circulantGraph_neg _ _)
  obtain ⟨L, H, c, G, i1⟩ := exists_grid_index st hab
  obtain ⟨L', H', c', G', i2⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  by_cases h : Int.gcd c L ≤ H + 1
  · exact main st oa ha hb G i1 h
  · have h1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
    have h2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
    exact (main st.symm ob hb ha G' i2 (by omega)).of_eq (by rw [Set.pair_comm])

end group

end ColumnTours
