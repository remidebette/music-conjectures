module

public import MusicConjectures.Paths.LiftedRows

/-!
# The tours of the step `s` become one

The step `s` alone makes `d` closed tours, the columns of the grid of `LiftedTours.lean`; `ρ g y` is
the piece of the place at height `y` in the column `g`, abstractly. An exchange between two columns
takes one edge out of each, at the same height, and joins them at both ends.

* `Block.fwd`, `Block.bwd`: three columns `a, b, e` with exchanges at the heights `0, 2, …` between
  `a` and `b` and at `1, 3, …` between `b` and `e`. If `a` is in one piece but for these, the edges
  taken out of `e` are bridged by the others, and the same from `e` to `a`.
* `chain_up`, `chain_down`: columns in a row, one exchange in each gap.
* `columns_const`: two blocks, on the columns `0, 1, 2` and on `2, x, Y` in one direction or the
  other, and chains that hold `Y` and all remaining columns, make all columns one.

To join the columns by exchanges of two bundles that share one column is the method of C. Fan, D. R.
Lick and J. Liu, Discrete Math. 158 (1996) 49–62, Lemma 3.9 p. 57 and Theorem 3.15 p. 60.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- One edge out of a closed column leaves it in one piece. -/
theorem column_const {m : ℕ} (hm : 0 < m) {f : ℤ → α}
    (per : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y') {x : ℤ}
    (h : ∀ y, ¬ (m : ℤ) ∣ y - x → f y = f (y + 1)) (y y' : ℤ) : f y = f y' := by
  have key : ∀ n : ℕ, n < m → f (x + 1) = f (x + 1 + n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [ih (by omega), h _ fun h' => ?_]
      · congr 1; push_cast; ring
      · have := small h' (by omega) (by omega); omega
  have all : ∀ y, f y = f (x + 1) := fun y => by
    have h1 := Int.emod_nonneg (y - (x + 1)) (show (m : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (y - (x + 1)) (show (0 : ℤ) < m by omega)
    rw [key ((y - (x + 1)) % m).toNat (by omega), Int.toNat_of_nonneg h1]
    exact per _ _ (by
      rw [show y - (x + 1 + (y - (x + 1)) % m) = y - (x + 1) - (y - (x + 1)) % m by ring]
      exact Int.dvd_self_sub_emod)
  rw [all y, all y']

/-- The heights `0, 2, …, 2 j - 2`. -/
def Ev (m j : ℕ) (y : ℤ) : Prop := ∃ i : ℕ, i < j ∧ (m : ℤ) ∣ y - 2 * i

/-- The heights `1, 3, …, 2 j - 1`. -/
def Od (m j : ℕ) (y : ℤ) : Prop := ∃ i : ℕ, i < j ∧ (m : ℤ) ∣ y - (2 * i + 1)

/-- Three columns with exchanges at alternating heights. -/
structure Block (m j : ℕ) (a b e : ℤ → α) : Prop where
  pos : 1 ≤ j
  lt : 2 * j < m
  pa : ∀ y y', (m : ℤ) ∣ y - y' → a y = a y'
  pb : ∀ y y', (m : ℤ) ∣ y - y' → b y = b y'
  pe : ∀ y y', (m : ℤ) ∣ y - y' → e y = e y'
  ab : ∀ y, Ev m j y → a y = b y ∧ a (y + 1) = b (y + 1)
  be : ∀ y, Od m j y → b y = e y ∧ b (y + 1) = e (y + 1)
  mid : ∀ y, ¬ Ev m j y → ¬ Od m j y → b y = b (y + 1)

namespace Block

variable {m j : ℕ} {a b e : ℤ → α} (B : Block m j a b e)
include B

omit B in
theorem not_ev (h : 2 * j < m) {y : ℤ} (h0 : 0 ≤ y) (h1 : y < m) (h2 : y % 2 = 1 ∨ 2 * j ≤ y) :
    ¬ Ev m j y := by
  rintro ⟨i, hi, h'⟩
  have := small h' (by omega) (by omega); omega

omit B in
theorem not_od (h : 2 * j < m) {y : ℤ} (h0 : 0 ≤ y) (h1 : y < m) (h2 : y % 2 = 0 ∨ 2 * j ≤ y) :
    ¬ Od m j y := by
  rintro ⟨i, hi, h'⟩
  have := small h' (by omega) (by omega); omega

theorem ab' (i : ℕ) (hi : i < j) : a (2 * i) = b (2 * i) ∧ a (2 * i + 1) = b (2 * i + 1) :=
  B.ab _ ⟨i, hi, by simp⟩

theorem be' (i : ℕ) (hi : i < j) : b (2 * i + 1) = e (2 * i + 1) ∧ b (2 * i + 2) = e (2 * i + 2) :=
    by
  have := B.be (2 * i + 1) ⟨i, hi, by simp⟩
  rwa [show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring] at this

omit B in
/-- From the height `2 j` up to the height `0` of the next round. -/
theorem top {f : ℤ → α} (h : 2 * j < m) (per : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y')
    (hf : ∀ y : ℤ, 2 * j ≤ y → y < m → f y = f (y + 1)) (y : ℤ) (h1 : 2 * j ≤ y) (h2 : y ≤ m) :
    f y = f 0 := by
  have key : ∀ n : ℕ, 2 * (j : ℤ) ≤ m - n → f (m - n) = f 0 := by
    intro n
    induction n with
    | zero => intro _; exact per _ _ (by simp)
    | succ n ih =>
      intro hn
      rw [← ih (by omega), hf _ hn (by omega)]
      congr 1; push_cast; ring
  have := key (m - y).toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this

theorem mid_top : b (2 * j) = b 0 :=
  top B.lt B.pb (fun y h1 h2 => B.mid y (not_ev B.lt (by omega) h2 (Or.inr h1))
    (not_od B.lt (by omega) h2 (Or.inr h1))) _ le_rfl (by have := B.lt; omega)

theorem fwd (h : ∀ y, ¬ Ev m j y → a y = a (y + 1)) (y : ℤ) (hy : Od m j y) : e y = e (y + 1) := by
  have hlt := B.lt
  obtain ⟨i, hi, hy⟩ := hy
  rw [B.pe _ _ hy, B.pe (y + 1) (2 * i + 2) (by convert hy using 1; ring), ← (B.be' i hi).1,
    ← (B.be' i hi).2, ← (B.ab' i hi).2, h _ (not_ev hlt (by omega) (by omega) (by omega)),
    show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring]
  rcases Nat.lt_or_ge (i + 1) j with h1 | h1
  · have := (B.ab' (i + 1) h1).1
    push_cast at this
    rwa [show 2 * ((i : ℤ) + 1) = 2 * i + 2 by ring] at this
  · obtain rfl : j = i + 1 := by omega
    have h2 := top hlt B.pa (fun y h1 h2 => h y (not_ev hlt (by omega) h2 (Or.inr h1)))
      (2 * i + 2) (by push_cast; omega) (by omega)
    have h3 := B.mid_top
    push_cast at h3
    rw [show 2 * ((i : ℤ) + 1) = 2 * i + 2 by ring] at h3
    have h4 := (B.ab' 0 (by omega)).1
    simp only [Nat.cast_zero, mul_zero] at h4
    rw [h2, h3, h4]

theorem bwd (h : ∀ y, ¬ Od m j y → e y = e (y + 1)) (y : ℤ) (hy : Ev m j y) : a y = a (y + 1) := by
  have hlt := B.lt
  obtain ⟨i, hi, hy⟩ := hy
  rw [B.pa _ _ hy, B.pa (y + 1) (2 * i + 1) (by convert hy using 1; ring), (B.ab' i hi).1,
    (B.ab' i hi).2, (B.be' i hi).1, ← h (2 * i) (not_od hlt (by omega) (by omega) (by omega))]
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · have h2 := top hlt B.pe (fun y h1 h2 => h y (not_od hlt (by omega) h2 (Or.inr h1)))
      (2 * j) le_rfl (by omega)
    have h3 := (B.be' (j - 1) (by have := B.pos; omega)).2
    push_cast [B.pos] at h3
    rw [show 2 * ((j : ℤ) - 1) + 2 = 2 * j by ring] at h3
    simp only [Nat.cast_zero, mul_zero]
    rw [← h2, ← h3, B.mid_top]
  · have h3 := (B.be' (i - 1) (by omega)).2
    push_cast [h1] at h3
    rwa [show 2 * ((i : ℤ) - 1) + 2 = 2 * i by ring] at h3

omit B in
theorem round {m : ℕ} (hm : 0 < m) {f : ℤ → α} {M : α}
    (per : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y') (h : ∀ y : ℤ, 0 ≤ y → y < m → f y = M) (y : ℤ) :
    f y = M := by
  rw [per y (y % m) Int.dvd_self_sub_emod]
  exact h _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))

theorem all_of_right (h : ∀ y, ¬ Ev m j y → a y = a (y + 1)) {M : α} (hM : ∀ y, e y = M) :
    (∀ y, a y = M) ∧ ∀ y, b y = M := by
  have hlt := B.lt
  have hj := B.pos
  have b0 : b 0 = M := by
    have h3 := (B.be' (j - 1) (by omega)).2
    push_cast [hj] at h3
    rw [show 2 * ((j : ℤ) - 1) + 2 = 2 * j by ring] at h3
    rw [← B.mid_top, h3, hM]
  have hb : ∀ y : ℤ, 0 ≤ y → y < m → b y = M := by
    intro y h0 h1
    rcases lt_or_ge (2 * (j : ℤ)) y with h2 | h2
    · rw [top hlt B.pb (fun y h1 h2 => B.mid y (not_ev hlt (by omega) h2 (Or.inr h1))
        (not_od hlt (by omega) h2 (Or.inr h1))) y (by omega) (by omega), b0]
    · rcases eq_or_lt_of_le h0 with rfl | h0
      · exact b0
      obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i + 1 ∨ y = 2 * i + 2 := ⟨((y - 1) / 2).toNat, by
          omega⟩
      · rw [(B.be' i (by omega)).1, hM]
      · rw [(B.be' i (by omega)).2, hM]
  have hb := round (by omega) B.pb hb
  refine ⟨round (by omega) B.pa fun y h0 h1 => ?_, hb⟩
  have a0 : a 0 = M := by
    have h4 := (B.ab' 0 (by omega)).1
    simp only [Nat.cast_zero, mul_zero] at h4
    rw [h4, hb]
  rcases lt_or_ge y (2 * j) with h2 | h2
  · obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i ∨ y = 2 * i + 1 := ⟨(y / 2).toNat, by omega⟩
    · rw [(B.ab' i (by omega)).1, hb]
    · rw [(B.ab' i (by omega)).2, hb]
  · rw [top hlt B.pa (fun y h1 h2 => h y (not_ev hlt (by omega) h2 (Or.inr h1))) y h2 (by omega),
      a0]

theorem all_of_left (h : ∀ y, ¬ Od m j y → e y = e (y + 1)) {M : α} (hM : ∀ y, a y = M) :
    (∀ y, b y = M) ∧ ∀ y, e y = M := by
  have hlt := B.lt
  have hj := B.pos
  have b0 : b 0 = M := by
    have h4 := (B.ab' 0 (by omega)).1
    simp only [Nat.cast_zero, mul_zero] at h4
    rw [← h4, hM]
  have hb : ∀ y : ℤ, 0 ≤ y → y < m → b y = M := by
    intro y h0 h1
    rcases lt_or_ge y (2 * j) with h2 | h2
    · obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i ∨ y = 2 * i + 1 := ⟨(y / 2).toNat, by omega⟩
      · rw [← (B.ab' i (by omega)).1, hM]
      · rw [← (B.ab' i (by omega)).2, hM]
    · rw [top hlt B.pb (fun y h1 h2 => B.mid y (not_ev hlt (by omega) h2 (Or.inr h1))
        (not_od hlt (by omega) h2 (Or.inr h1))) y (by omega) (by omega), b0]
  have hb := round (by omega) B.pb hb
  refine ⟨hb, round (by omega) B.pe fun y h0 h1 => ?_⟩
  have e0 : e 0 = M := by
    have h3 := (B.be' (j - 1) (by omega)).2
    push_cast [hj] at h3
    rw [show 2 * ((j : ℤ) - 1) + 2 = 2 * j by ring] at h3
    rw [← top hlt B.pe (fun y h1 h2 => h y (not_od hlt (by omega) h2 (Or.inr h1)))
      (2 * j) le_rfl (by omega), ← h3, hb]
  rcases eq_or_lt_of_le h0 with rfl | h0
  · exact e0
  rcases lt_or_ge (2 * (j : ℤ)) y with h2 | h2
  · rw [top hlt B.pe (fun y h1 h2 => h y (not_od hlt (by omega) h2 (Or.inr h1))) y (by omega)
      (by omega), e0]
  · obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i + 1 ∨ y = 2 * i + 2 := ⟨((y - 1) / 2).toNat, by
      omega⟩
    · rw [← (B.be' i (by omega)).1, hb]
    · rw [← (B.be' i (by omega)).2, hb]

end Block

section chain

variable {m : ℕ} (hm : 0 < m) {ρ : ℕ → ℤ → α} (per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y')
  {r : ℕ → ℤ} {lo hi : ℕ}
  (link : ∀ g, lo ≤ g → g < hi → ρ g (r g) = ρ (g + 1) (r g) ∧ ρ g (r g + 1) = ρ (g + 1) (r g + 1))
include hm per link

/-- One exchange in each gap from the column `lo` to the column `hi`, whose own edge is bridged. -/
theorem chain_up (v : ∀ g, lo ≤ g → g < hi → ∀ y, ¬ (m : ℤ) ∣ y - r g →
      (lo < g → ¬ (m : ℤ) ∣ y - r (g - 1)) → ρ g y = ρ g (y + 1)) :
    (lo < hi → ∀ y, (m : ℤ) ∣ y - r (hi - 1) → ρ hi y = ρ hi (y + 1)) ∧
      ∀ M, (∀ y, ρ hi y = M) → ∀ g, lo ≤ g → g ≤ hi → ∀ y, ρ g y = M := by
  have full : ∀ g, lo ≤ g → g < hi → ∀ y y', ρ g y = ρ g y' := by
    intro g h1
    induction g, h1 using Nat.le_induction with
    | base =>
      intro h2
      exact column_const hm (per lo) fun y hy => v lo le_rfl h2 y hy (by omega)
    | succ g h1 ih =>
      intro h2
      refine column_const hm (per (g + 1)) (x := r (g + 1)) fun y hy => ?_
      by_cases h3 : (m : ℤ) ∣ y - r g
      · rw [per _ _ _ h3, per _ (y + 1) (r g + 1) (by convert h3 using 1; ring),
          ← (link g h1 (by omega)).1, ← (link g h1 (by omega)).2]
        exact ih (by omega) _ _
      · exact v (g + 1) (by omega) h2 y hy fun _ => by simpa using h3
  constructor
  · intro h y hy
    obtain ⟨l1, l2⟩ := link (hi - 1) (by omega) (by omega)
    rw [show hi - 1 + 1 = hi by omega] at l1 l2
    rw [per _ _ _ hy, per _ (y + 1) (r (hi - 1) + 1) (by convert hy using 1; ring), ← l1, ← l2]
    exact full _ (by omega) (by omega) _ _
  · intro M hM g h1 h2
    induction h2 using Nat.decreasingInduction with
    | self => exact hM
    | of_succ g h2 ih =>
      intro y
      rw [full g h1 h2 y (r g), (link g h1 h2).1, ih (by omega)]

/-- The same from the column `hi` down to the column `lo`. -/
theorem chain_down (v : ∀ g, lo < g → g ≤ hi → ∀ y, ¬ (m : ℤ) ∣ y - r (g - 1) →
      (g < hi → ¬ (m : ℤ) ∣ y - r g) → ρ g y = ρ g (y + 1)) :
    (lo < hi → ∀ y, (m : ℤ) ∣ y - r lo → ρ lo y = ρ lo (y + 1)) ∧
      ∀ M, (∀ y, ρ lo y = M) → ∀ g, lo ≤ g → g ≤ hi → ∀ y, ρ g y = M := by
  have full : ∀ g, g ≤ hi → lo < g → ∀ y y', ρ g y = ρ g y' := by
    intro g h1
    induction h1 using Nat.decreasingInduction with
    | self =>
      intro h2
      exact column_const hm (per hi) fun y hy => v hi h2 le_rfl y hy (by omega)
    | of_succ g h1 ih =>
      intro h2
      refine column_const hm (per g) (x := r (g - 1)) fun y hy => ?_
      by_cases h3 : (m : ℤ) ∣ y - r g
      · rw [per _ _ _ h3, per _ (y + 1) (r g + 1) (by convert h3 using 1; ring),
          (link g h2.le h1).1, (link g h2.le h1).2]
        exact ih (by omega) _ _
      · exact v g h2 h1.le y hy fun _ => h3
  constructor
  · intro h y hy
    obtain ⟨l1, l2⟩ := link lo le_rfl h
    rw [per _ _ _ hy, per _ (y + 1) (r lo + 1) (by convert hy using 1; ring), l1, l2]
    exact full _ (by omega) (by omega) _ _
  · intro M hM g h1
    induction g, h1 using Nat.le_induction with
    | base => intro _; exact hM
    | succ g h1 ih =>
      intro h2 y
      rw [full (g + 1) h2 (by omega) y (r g), ← (link g h1 h2).1, ih (by omega)]

end chain

/-- **The columns become one tour.** The blocks are `0, 1, 2` and, read in one direction or the
other, `2, x, Y`; the chains are the gaps from `lo` to `hi`, with `Y` between them, and from `u` to
`d`, the column 0 again. -/
theorem columns_const {ρ : ℕ → ℤ → α} {m d k j x Y lo hi u : ℕ} {c a b w : ℤ} {r : ℕ → ℤ}
    (hk : 1 ≤ k) (hkm : 2 * k < m) (hj : 1 ≤ j) (hjm : 2 * j < m) (hY : lo ≤ Y) (hY' : Y ≤ hi)
    (hu : u ≤ d) (cover : ∀ g < d, g < 3 ∨ g = x ∨ (lo ≤ g ∧ g ≤ hi) ∨ u ≤ g)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y') (wrap : ∀ y, ρ d y = ρ 0 (y + c))
    (l0 : ∀ y, Ev m k y → ρ 0 y = ρ 1 y ∧ ρ 0 (y + 1) = ρ 1 (y + 1))
    (l1 : ∀ y, Od m k y → ρ 1 y = ρ 2 y ∧ ρ 1 (y + 1) = ρ 2 (y + 1))
    (ll : ∀ g, lo ≤ g ∧ g < hi ∨ u ≤ g ∧ g < d →
      ρ g (r g) = ρ (g + 1) (r g) ∧ ρ g (r g + 1) = ρ (g + 1) (r g + 1))
    (v0 : ∀ y, ¬ Ev m k y → (u < d → ¬ (m : ℤ) ∣ y - (r (d - 1) + c)) → ρ 0 y = ρ 0 (y + 1))
    (v1 : ∀ y, ¬ Ev m k y → ¬ Od m k y → ρ 1 y = ρ 1 (y + 1))
    (vl : ∀ g, lo ≤ g → g ≤ hi → g ≠ Y → ∀ y, (lo < g → ¬ (m : ℤ) ∣ y - r (g - 1)) →
      (g < hi → ¬ (m : ℤ) ∣ y - r g) → ρ g y = ρ g (y + 1))
    (vu : ∀ g, u ≤ g → g < d → ∀ y, ¬ (m : ℤ) ∣ y - r g → (u < g → ¬ (m : ℤ) ∣ y - r (g - 1)) →
      ρ g y = ρ g (y + 1))
    (B : (Block m j (fun y => ρ 2 (y + a)) (fun y => ρ x (y + w)) (fun y => ρ Y (y + b)) ∧
        (∀ y, ¬ Od m k y → ¬ Ev m j (y - a) → ρ 2 y = ρ 2 (y + 1)) ∧
        ∀ y, (lo < Y → ¬ (m : ℤ) ∣ y - r (Y - 1)) → (Y < hi → ¬ (m : ℤ) ∣ y - r Y) →
          ¬ Od m j (y - b) → ρ Y y = ρ Y (y + 1)) ∨
      (Block m j (fun y => ρ Y (y + b)) (fun y => ρ x (y + w)) (fun y => ρ 2 (y + a)) ∧
        (∀ y, ¬ Od m k y → ¬ Od m j (y - a) → ρ 2 y = ρ 2 (y + 1)) ∧
        ∀ y, (lo < Y → ¬ (m : ℤ) ∣ y - r (Y - 1)) → (Y < hi → ¬ (m : ℤ) ∣ y - r Y) →
          ¬ Ev m j (y - b) → ρ Y y = ρ Y (y + 1))) :
    ∀ g ≤ d, ∀ y, ρ g y = ρ 2 0 := by
  have hm : 0 < m := by omega
  obtain ⟨up1, up2⟩ := chain_up hm per (lo := lo) (hi := Y) (r := r)
    (fun g h1 h2 => ll g (Or.inl ⟨h1, by omega⟩))
    (fun g h1 h2 y h3 h4 => vl g h1 (by omega) (by omega) y h4 fun _ => h3)
  obtain ⟨dn1, dn2⟩ := chain_down hm per (lo := Y) (hi := hi) (r := r)
    (fun g h1 h2 => ll g (Or.inl ⟨by omega, h2⟩))
    (fun g h1 h2 y h3 h4 => vl g (by omega) h2 (by omega) y (fun _ => h3) h4)
  obtain ⟨ut1, ut2⟩ := chain_up hm per (lo := u) (hi := d) (r := r)
    (fun g h1 h2 => ll g (Or.inr ⟨h1, h2⟩)) vu
  -- the first block
  have b1 : Block m k (ρ 0) (ρ 1) (ρ 2) := ⟨hk, hkm, per 0, per 1, per 2, l0, l1, v1⟩
  have v0' : ∀ y, ¬ Ev m k y → ρ 0 y = ρ 0 (y + 1) := fun y hy => by
    by_cases h : u < d ∧ (m : ℤ) ∣ y - (r (d - 1) + c)
    · have := ut1 h.1 (y - c) (by convert h.2 using 1; ring)
      rwa [wrap, wrap, sub_add_cancel, sub_add_eq_add_sub, sub_add_cancel] at this
    · exact v0 y hy fun h1 h2 => h ⟨h1, h2⟩
  have o2 := b1.fwd v0'
  have shift : ∀ {f : ℤ → α} {z : ℤ} {P : ℤ → Prop},
      (∀ y, ¬ P (y - z) → f y = f (y + 1)) → ∀ y, ¬ P y → f (y + z) = f (y + 1 + z) := by
    intro f z P h y hy
    rw [h (y + z) (by simpa using hy)]; congr 1; ring
  have finish : (∀ y, ρ 2 y = ρ 2 0) → (∀ y, ρ x y = ρ 2 0) → (∀ y, ρ Y y = ρ 2 0) →
      ∀ g ≤ d, ∀ y, ρ g y = ρ 2 0 := by
    intro h2 hx hy
    obtain ⟨h0, h1⟩ := b1.all_of_right v0' h2
    have hd : ∀ y, ρ d y = ρ 2 0 := fun y => by rw [wrap, h0]
    intro g hg y
    rcases Nat.lt_or_ge g d with hg | hg
    · rcases cover g hg with h | rfl | ⟨h, h'⟩ | h
      · interval_cases g
        exacts [h0 y, h1 y, h2 y]
      · exact hx y
      · rcases le_total g Y with h3 | h3
        exacts [up2 _ hy g h h3 y, dn2 _ hy g h3 h' y]
      · exact ut2 _ hd g h hg.le y
    · obtain rfl : g = d := by omega
      exact hd y
  have unshift : ∀ {f : ℤ → α} {z : ℤ} {M : α}, (∀ y, f (y + z) = M) → ∀ y, f y = M := by
    intro f z M h y
    rw [← h (y - z), sub_add_cancel]
  have vY : ∀ {P : ℤ → Prop}, (∀ y, (lo < Y → ¬ (m : ℤ) ∣ y - r (Y - 1)) →
      (Y < hi → ¬ (m : ℤ) ∣ y - r Y) → ¬ P (y - b) → ρ Y y = ρ Y (y + 1)) →
      ∀ y, ¬ P (y - b) → ρ Y y = ρ Y (y + 1) := by
    intro P h y hy
    by_cases h1 : lo < Y ∧ (m : ℤ) ∣ y - r (Y - 1)
    · exact up1 h1.1 y h1.2
    by_cases h2 : Y < hi ∧ (m : ℤ) ∣ y - r Y
    · exact dn1 h2.1 y h2.2
    exact h y (fun h3 h4 => h1 ⟨h3, h4⟩) (fun h3 h4 => h2 ⟨h3, h4⟩) hy
  have v2 : ∀ {P : ℤ → Prop}, (∀ y, ¬ Od m k y → ¬ P (y - a) → ρ 2 y = ρ 2 (y + 1)) →
      ∀ y, ¬ P (y - a) → ρ 2 y = ρ 2 (y + 1) := fun h y hy => by
    by_cases h1 : Od m k y
    exacts [o2 y h1, h y h1 hy]
  have two : ∀ {P : ℤ → Prop}, (∀ y, ¬ P (y - a) → ρ 2 y = ρ 2 (y + 1)) →
      (∀ y, P y → ρ 2 (y + a) = ρ 2 (y + 1 + a)) → ∀ y, ρ 2 y = ρ 2 0 := by
    intro P h1 h2 y
    refine column_const hm (per 2) (x := 0) (fun y _ => ?_) _ _
    by_cases h3 : P (y - a)
    · have := h2 _ h3
      rwa [sub_add_cancel, show y - a + 1 + a = y + 1 by ring] at this
    · exact h1 y h3
  rcases B with ⟨b2, h2, h3⟩ | ⟨b2, h2, h3⟩
  · have e := shift (vY h3)
    have c2 := two (v2 h2) (b2.bwd e)
    obtain ⟨h4, h5⟩ := b2.all_of_left e fun y => c2 _
    exact finish c2 (unshift h4) (unshift h5)
  · have e := shift (vY h3)
    have c2 := two (v2 h2) (b2.fwd e)
    obtain ⟨h4, h5⟩ := b2.all_of_right e fun y => c2 _
    exact finish c2 (unshift h5) (unshift h4)

end LiftedTours
