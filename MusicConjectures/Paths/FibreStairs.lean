module

public import MusicConjectures.Paths.FibreDirection
public import MusicConjectures.Paths.FibreOpposite

/-!
# Two steps equal to their own opposite: a step of even index

The six neighbours are `±r`, `±s`, `a` and `b`, with `2 a = 0` and `2 b = 0`, in a finite
commutative group `A` of `4 n` elements, and `K` is `0`, `a`, `b`, `a + b`.

**`isHamiltonDecomposableInto_of_index_even`**: `r` generates a subgroup of even index `C` modulo
`K`, and `s` one of index `D ≤ C`. When `a` or `b` is a sum of steps `±r`, `±s`, when `C D < n`
(some multiple of `r` outside `K` is a multiple of `s` modulo `K`) and `n ≥ 8`, the edges split into
three Hamilton cycles. With `D = 1`, `s` generates `A` modulo `K`.

The quotient by `K` is laid out in `C` columns, the cosets of the multiples of `r`, `L` places high.
One square is switched between any two neighbour columns, at the heights `0, 1, 0, 1, …`, then up a
staircase `0, 1, 2, …`; both colours are then Hamilton cycles (`Grid.good_stair`, `Grid.good_odd` in
`KnownResultsPaperLib/Combinatorics/Graph/FourNeighbours.lean`). If one of them closes at `a` or
`b`, `FibreDirection.lean` applies. If not, the first one is followed from column to column
(`first_stairs`), and the marks of the second one at the ends of the rows cannot all agree
(`exists_row`, `exists_row_even`). This gives a square between the last column and the first one for
`FibreSquare.lean` or `FibreOpposite.lean` (`of_corner`). The method is our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks TourDirection Wheel ColourSwitch SwitchedTorus

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4} {x y x' y' z r s : A} {e e₁ : Bool}

/-! ### Which row -/

theorem const_between {E : ℤ → Bool} {p q : ℤ} (h : ∀ y, p ≤ y → y < q → E y = E (y + 1)) :
    ∀ y, p ≤ y → y ≤ q → E y = E p := by
  intro y h1
  induction y, h1 using Int.leInduction with
  | base => exact fun _ => rfl
  | succ y h1 ih => exact fun h2 => by rw [← h y h1 (by omega), ih (by omega)]

section rows

variable {E : ℤ → Bool} {L k q : ℤ} {ε₁ ε₂ : Bool}

/-- **Two neighbour rows with different marks**, when `L` steps `r` come back at `a` or `b`. `E`
marks the end of each row on the second tour; the hypotheses say which ends the tour joins. -/
theorem exists_row (k1 : 1 ≤ k) (kL : k < L - 1) (q0 : 0 < q) (qL : q < L)
    (per : ∀ x, E (x + L) = !E x) (r0 : E (-q) = E (1 - q))
    (r2 : ∀ j, 0 ≤ j → j ≤ k - 2 → E j = (E (j + 2 - q) ^^ ε₁)) (r3 : E (k - 1) = E k)
    (r4 : ∀ j, k < j → j < L → E j = (E (j - q) ^^ ε₁)) (one : k < 3 → ε₁ = false) :
    ∃ y, k - L ≤ y ∧ y ≤ k - 2 ∧ 1 ≤ y + q ∧ y + q ≤ L - 1 ∧ E y ≠ E (y + 1) := by
  by_contra no
  push Not at no
  rcases le_or_gt (k - L) (1 - q) with h | h
  · have c1 : ∀ y, -q ≤ y → y < k → E y = E (y + 1) := fun y h1 h2 => by
      rcases eq_or_lt_of_le h1 with rfl | h1
      · rw [r0]; congr 1; ring
      · rcases eq_or_lt_of_le (show y ≤ k - 1 by omega) with rfl | h2
        · rw [r3]; congr 1; ring
        · exact no y (by omega) (by omega) (by omega) (by omega)
    have c2 := const_between c1
    have e1 : ε₁ = false := by
      rcases lt_or_ge k 3 with h3 | h3
      · exact one h3
      · have := r2 0 le_rfl (by omega)
        rw [c2 0 (by omega) (by omega), c2 (0 + 2 - q) (by omega) (by omega)] at this
        revert this; cases E (-q) <;> cases ε₁ <;> decide
    have c3 : ∀ y, k ≤ y → y < L → E y = E (-q) := by
      intro y h1
      induction y using Int.strongRec (m := k) with
      | lt y h2 => omega
      | ge y h2 ih =>
        intro h3
        rcases eq_or_lt_of_le h1 with rfl | h1
        · exact c2 _ (by omega) le_rfl
        · rw [r4 y h1 h3, e1, Bool.xor_false]
          rcases lt_or_ge (y - q) k with h4 | h4
          · exact c2 _ (by omega) (by omega)
          · exact ih _ (by omega) h4 (by omega)
    have h1 : E (-q + L) = E (-q) := by
      rcases lt_or_ge (-q + L) k with h4 | h4
      · exact c2 _ (by omega) (by omega)
      · exact c3 _ h4 (by omega)
    rw [per] at h1
    revert h1; cases E (-q) <;> decide
  · have sh : ∀ x, E x = !E (x - L) := fun x => by rw [← per, sub_add_cancel]
    have c1 : ∀ y, k - L ≤ y → y < L - q + 1 → E y = E (y + 1) := fun y h1 h2 => by
      rcases eq_or_lt_of_le (show y ≤ L - q by omega) with rfl | h2
      · rw [sh, sh (L - q + 1), show L - q - L = -q by ring, show L - q + 1 - L = 1 - q by ring, r0]
      · exact no y (by omega) (by omega) (by omega) (by omega)
    have c2 := const_between c1
    have e1 : ε₁ = true := by
      have := r4 (L - 1) (by omega) (by omega)
      rw [c2 (L - 1 - q) (by omega) (by omega), sh, show L - 1 - L = -1 by ring,
        c2 (-1) (by omega) (by omega)] at this
      revert this; cases E (k - L) <;> cases ε₁ <;> decide
    have r2' : ∀ j, 0 ≤ j → j ≤ k - 2 → E (j + 2 + (L - q)) = E j := fun j h1 h2 => by
      rw [r2 j h1 h2, e1, sh, show j + 2 + (L - q) - L = j + 2 - q by ring]
      cases E (j + 2 - q) <;> rfl
    have c3 : ∀ y, 0 ≤ y → y ≤ k + (L - q) → E y = E (k - L) := by
      intro y h1
      induction y using Int.strongRec (m := 0) with
      | lt y h2 => omega
      | ge y h2 ih =>
        intro h3
        rcases le_or_gt y (L - q + 1) with h4 | h4
        · exact c2 _ (by omega) h4
        · have := r2' (y - 2 - (L - q)) (by omega) (by omega)
          rw [show y - 2 - (L - q) + 2 + (L - q) = y by ring] at this
          rw [this]
          exact ih _ (by omega) (by omega) (by omega)
    have h1 := c3 k (by omega) (by omega)
    rw [sh] at h1
    revert h1; cases E (k - L) <;> decide

/-- The same, when `L` steps `r` come back at `0` or `a + b`. -/
theorem exists_row_even (k1 : 1 ≤ k) (kL : k < L - 1) (q0 : 0 < q) (qL : q < L)
    (per : ∀ x, E (x + L) = E x) (r0 : E (-q) = E (1 - q)) (r3 : E (k - 1) = E k)
    (r4 : ∀ j, k < j → j < L → E j = !E (j - q)) :
    ∃ y, k - L ≤ y ∧ y ≤ k - 2 ∧ ¬ L ∣ y + q ∧ E y ≠ E (y + 1) := by
  by_contra no
  push Not at no
  have r0' : E (L - q) = E (L - q + 1) := by
    rw [show L - q = -q + L by ring, show -q + L + 1 = 1 - q + L by ring, per, per, r0]
  have c1 : ∀ y, k - L ≤ y → y < k → E y = E (y + 1) := fun y h1 h2 => by
    rcases eq_or_lt_of_le (show y ≤ k - 1 by omega) with rfl | h2
    · rw [r3]; congr 1; ring
    · by_cases h3 : L ∣ y + q
      · obtain ⟨t, ht⟩ := h3
        have t0 : 0 ≤ t := by
          by_contra h4
          have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ L by omega)
          omega
        have t1 : t ≤ 1 := by
          by_contra h4
          have := mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) (show 0 ≤ L by omega)
          omega
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · rw [show y = -q by omega, r0]; congr 1; ring
        · rw [show y = L - q by omega, r0']
      · exact no y h1 (by omega) h3
  have c2 := const_between c1
  have := r4 (k + 1) (by omega) (by omega)
  rw [show k + 1 = k + 1 - L + L by ring, per, c2 (k + 1 - L) (by omega) (by omega),
    show k + 1 - L + L - q = k + 1 - q by ring] at this
  rcases le_or_gt (k - L) (k + 1 - q) with h4 | h4
  · rw [c2 (k + 1 - q) h4 (by omega)] at this
    revert this; cases E (k - L) <;> decide
  · omega

end rows

/-! ### The first tour -/

/-- The place `x` steps `r` up in the column `i`. -/
def node (r s : A) (x : ℤ) (i : ℕ) : A := x • r + i • s

theorem node_up (x : ℤ) (i : ℕ) : node r s (x + 1) i = node r s x i + r := by
  rw [node, node, add_smul, one_smul]; abel

theorem node_right (x : ℤ) (i : ℕ) : node r s x (i + 1) = node r s x i + s := by
  rw [node, node, succ_nsmul]; abel

section walks

variable {L : ℤ} {H : ℕ} {u : A → Bool} {i : ℕ} {x₀ x₁ : ℤ}

theorem climb (W : Side a b P u) (rr : r + r ≠ 0)
    (link : ∀ x, x₀ ≤ x → x < x₁ → Link P (node r s x i) (node r s x i + r))
    (d : Dir P e (node r s x₀ i) (node r s x₀ i + r)) :
    (∀ x, x₀ ≤ x → x < x₁ → Dir P e (node r s x i) (node r s x i + r)) ∧
      ∀ x, x₀ ≤ x → x ≤ x₁ → u (node r s x i) = u (node r s x₀ i) := by
  have ne1 : ∀ z : A, z + r + r ≠ z := fun z h => rr (by rw [add_assoc] at h; simpa using h)
  have key : ∀ x, x₀ ≤ x → x < x₁ → Dir P e (node r s x i) (node r s x i + r) := by
    intro x h1
    induction x, h1 using Int.leInduction with
    | base => exact fun _ => d
    | succ x h1 ih =>
      intro h2
      have l := link (x + 1) (by omega) h2
      rw [node_up] at l ⊢
      exact (ih (by omega)).next l (ne1 _)
  refine ⟨key, fun x h1 => ?_⟩
  induction x, h1 using Int.leInduction with
  | base => exact fun _ => rfl
  | succ x h1 ih => exact fun h2 => by rw [node_up, (key x h1 (by omega)).side W, ih (by omega)]

theorem fall (W : Side a b P u) (rr : r + r ≠ 0)
    (link : ∀ x, x₀ ≤ x → x < x₁ → Link P (node r s x i) (node r s x i + r))
    (d : Dir P e (node r s x₁ i) (node r s (x₁ - 1) i)) :
    (∀ x, x₀ ≤ x → x < x₁ → Dir P (!e) (node r s x i) (node r s x i + r)) ∧
      ∀ x, x₀ ≤ x → x ≤ x₁ → u (node r s x i) = u (node r s x₁ i) := by
  have e1 : ∀ x : ℤ, node (-r) s (-x) i = node r s x i := fun x => by simp [node]
  have e2 : ∀ x : ℤ, node r s x i + -r = node r s (x - 1) i := fun x => by
    rw [← sub_add_cancel x 1, node_up, add_neg_cancel_right, sub_add_cancel]
  have key := climb (r := -r) (s := s) (i := i) (x₀ := -x₁) (x₁ := -x₀) W
    (fun h => rr (by rw [← neg_add, neg_eq_zero] at h; exact h)) (fun x h1 h2 => by
      obtain ⟨x, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
      rw [e1, e2]
      have := link (x - 1) (by omega) (by omega)
      rw [← node_up, sub_add_cancel] at this
      exact this.symm) (e := e) (by rw [e1, e2]; exact d)
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · have := key.1 (-(x + 1)) (by omega) (by omega)
    rw [e1, e2, add_sub_cancel_right, node_up] at this
    exact this.flip
  · have := key.2 (-x) (by omega) (by omega)
    rwa [e1, e1] at this

theorem not_dvd_below {X w x : ℤ} (h : L ∣ X - w) (h1 : X - L < x) (h2 : x < X) : ¬ L ∣ x - w :=
  fun h3 => not_dvd_between (L := L) (z := X - x) (by omega) (by omega) (by
    have := Int.dvd_sub h h3; convert this using 1; ring)

/-- **The first tour**, with one switched square between any two neighbour columns, at the heights
`0, 1, 0, 1, …`, then `0, 1, …, k - 1`: up the first column, down the second one, and so on. The
first column and the last one are passed whole, the opposite way round. -/
theorem first_stairs {ρ k : ℕ} (hL : 3 ≤ L) (hH : H = 2 * ρ + k) (ko : k % 2 = 1) (W : Side a b P u)
    (rr : r + r ≠ 0) (ss : s + s ≠ 0) (rs : r ≠ s) (rs' : r + s ≠ 0)
    (eR : ∀ i ≤ H, ∀ x : ℤ, (i < H → ¬ L ∣ x - word ρ i) → (0 < i → ¬ L ∣ x - word ρ (i - 1)) →
      Link P (node r s x i) (node r s x i + r))
    (eS : ∀ i < H, ∀ x : ℤ, (L ∣ x - word ρ i ∨ L ∣ x - 1 - word ρ i) →
      Link P (node r s x i) (node r s x i + s)) :
    ∃ e c, (∀ x : ℤ, 1 ≤ x → x < L → Dir P e (node r s x 0) (node r s x 0 + r)) ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ L → u (node r s x 0) = c) ∧
      (∀ x : ℤ, k - ((k - 1) / 2 : ℕ) * L ≤ x → x < k - 1 + L - ((k - 1) / 2 : ℕ) * L →
        Dir P (!e) (node r s x H) (node r s x H + r)) ∧
      ∀ x : ℤ, k - ((k - 1) / 2 : ℕ) * L ≤ x → x ≤ k - 1 + L - ((k - 1) / 2 : ℕ) * L →
        u (node r s x H) = c := by
  have ne2 : ∀ z : A, z + r + s ≠ z := fun z h => rs' (by rw [add_assoc] at h; simpa using h)
  have ne3 : ∀ z : A, z + s ≠ z + r := fun z h => rs (add_left_cancel h).symm
  have ne4 : ∀ z : A, z + s + s ≠ z := fun z h => ss (by rw [add_assoc] at h; simpa using h)
  have w0 : word ρ 0 = 0 := by simp only [word]; split_ifs <;> omega
  have wo : ∀ m, 2 * m + 1 < H → word ρ (2 * m + 1) = word ρ (2 * m) + 1 := fun m hm => by
    simp only [word]; split_ifs <;> omega
  let X : ℕ → ℤ := fun m => L - ((m - ρ : ℕ) : ℤ) * (L - 2)
  have Xw : ∀ m, L ∣ X m - word ρ (2 * m) := fun m => by
    have : word ρ (2 * m) = 2 * ((m - ρ : ℕ) : ℤ) := by simp only [word]; split_ifs <;> omega
    exact ⟨1 - ((m - ρ : ℕ) : ℤ), by rw [this]; simp only [X]; ring⟩
  -- the first column
  obtain ⟨e, d0⟩ : ∃ e, Dir P e (node r s 1 0) (node r s 1 0 + r) :=
    (eR 0 (Nat.zero_le _) 1 (fun _ => by
      rw [w0]; exact not_dvd_between (by omega) (by omega)) fun h => absurd h (lt_irrefl
        _)).exists_dir
  obtain ⟨first, fu⟩ := climb (x₀ := 1) (x₁ := L) W rr (fun x h1 h2 =>
    eR 0 (Nat.zero_le _) x (fun _ => by rw [w0]; exact not_dvd_between (by omega) (by omega))
      fun h => absurd h (lt_irrefl _)) d0
  -- how each odd column is reached
  have main : ∀ m, 2 * m < H → Dir P e (node r s (X m) (2 * m)) (node r s (X m) (2 * m + 1)) ∧
      u (node r s (X m) (2 * m + 1)) = u (node r s 1 0) := by
    intro m
    induction m with
    | zero =>
      intro h1
      have x0 : X 0 = L := by simp [X]
      have l := eS 0 h1 L (Or.inl (by rw [w0]; simp))
      have d := first (L - 1) (by omega) (by omega)
      rw [← node_up, sub_add_cancel] at d
      rw [x0, mul_zero, node_right]
      have d1 := d.next l (by
        rw [show L = L - 1 + 1 by ring, node_up, add_sub_cancel_right]; exact ne2 _)
      exact ⟨d1, by rw [d1.side W, fu L (by omega) le_rfl]⟩
    | succ m ih =>
      intro h1
      obtain ⟨d, hu⟩ := ih (by omega)
      have o := wo m (by omega)
      have hw := Xw m
      -- down the odd column
      have lk : ∀ x, X m - L + 2 ≤ x → x < X m →
          Link P (node r s x (2 * m + 1)) (node r s x (2 * m + 1) + r) := fun x h2 h3 =>
        eR (2 * m + 1) (by omega) x (fun _ => by
          rw [o, show x - (word ρ (2 * m) + 1) = x - 1 - word ρ (2 * m) by ring]
          exact not_dvd_below hw (by omega) (by omega)) fun _ => by
          rw [Nat.add_sub_cancel]
          exact not_dvd_below hw (by omega) (by omega)
      have l0 := (lk (X m - 1) (by omega) (by omega)).symm
      rw [← node_up, sub_add_cancel] at l0
      have dn := d.next l0 (fun h => by
        rw [node_right] at h
        have h2 : node r s (X m) (2 * m) = node r s (X m - 1) (2 * m) + r := by
          rw [← node_up, sub_add_cancel]
        rw [h2] at h
        exact ne3 (node r s (X m - 1) (2 * m)) (by rw [h]))
      obtain ⟨fl, gu⟩ := fall W rr lk dn
      -- to the next column
      have l1 := eS (2 * m + 1) (by omega) (X m - L + 2) (Or.inr (by
        rw [o]
        have := Int.dvd_sub hw (dvd_refl L)
        convert this using 1; ring))
      have dY := (fl (X m - L + 2) le_rfl (by omega)).flip
      rw [Bool.not_not] at dY
      have d2 := dY.next l1 (ne3 _)
      have hu2 : u (node r s (X m - L + 2) (2 * m + 1) + s) = u (node r s 1 0) := by
        rw [d2.side W, gu _ le_rfl (by omega), hu]
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      rcases Nat.lt_or_ge m ρ with h2 | h2
      · -- up again
        have X1 : X (m + 1) = X m := by
          simp only [X]; rw [show m + 1 - ρ = 0 by omega, show m - ρ = 0 by omega]
        have w2 : word ρ (2 * m + 1 + 1) = word ρ (2 * m) := by
          simp only [word]; split_ifs <;> omega
        rw [X1]
        have lk2 : ∀ x, X m - L + 2 ≤ x → x < X m →
            Link P (node r s x (2 * m + 1 + 1)) (node r s x (2 * m + 1 + 1) + r) := fun x h3 h4 =>
          eR (2 * m + 1 + 1) (by omega) x (fun _ => by
            rw [w2]; exact not_dvd_below hw (by omega) (by omega)) fun _ => by
            rw [Nat.add_sub_cancel, o,
              show x - (word ρ (2 * m) + 1) = x - 1 - word ρ (2 * m) by ring]
            exact not_dvd_below hw (by omega) (by omega)
        have l2 := lk2 _ le_rfl (by omega)
        rw [node_right] at l2
        have d3 := d2.next l2 (by rw [add_right_comm]; exact ne2 _)
        rw [← node_right] at d3 hu2
        obtain ⟨cl, cu⟩ := climb W rr lk2 d3
        have d4 := cl (X m - 1) (by omega) (by omega)
        rw [← node_up, sub_add_cancel] at d4
        have d5 := d4.next (eS (2 * m + 1 + 1) (by omega) (X m) (Or.inl (by rwa [w2]))) (by
          intro h
          have h3 : node r s (X m) (2 * m + 1 + 1) = node r s (X m - 1) (2 * m + 1 + 1) + r := by
            rw [← node_up, sub_add_cancel]
          rw [h3] at h
          exact ne2 _ h)
        rw [node_right _ (2 * m + 1 + 1)]
        exact ⟨d5, by rw [d5.side W, cu _ (by omega) le_rfl, hu2]⟩
      · -- straight on
        have X1 : X (m + 1) = X m - L + 2 := by
          simp only [X]; rw [show m + 1 - ρ = m - ρ + 1 by omega]; push_cast; ring
        have hw1 := Xw (m + 1)
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at hw1
        have l2 := eS (2 * m + 1 + 1) (by omega) (X (m + 1)) (Or.inl hw1)
        rw [X1] at l2 ⊢
        rw [node_right _ (2 * m + 1)] at l2
        have d3 := d2.next l2 (ne4 _)
        rw [node_right _ (2 * m + 1 + 1), node_right _ (2 * m + 1)]
        exact ⟨d3, by rw [d3.side W, hu2]⟩
  -- the last column
  obtain ⟨m, hm⟩ : ∃ m, H = 2 * m + 1 := ⟨H / 2, by omega⟩
  obtain ⟨d, hu⟩ := main m (by omega)
  have hw := Xw m
  have X1 : X m = k - 1 + L - ((k - 1) / 2 : ℕ) * L := by
    have : ((k : ℕ) : ℤ) = 2 * ((k - 1) / 2 : ℕ) + 1 := by omega
    simp only [X]
    rw [show m - ρ = (k - 1) / 2 by omega, this]; ring
  have lk : ∀ x, X m - L + 1 ≤ x → x < X m →
      Link P (node r s x (2 * m + 1)) (node r s x (2 * m + 1) + r) := fun x h2 h3 =>
    eR (2 * m + 1) (by omega) x (fun h => by omega) fun _ => by
      rw [Nat.add_sub_cancel]
      exact not_dvd_below hw (by omega) (by omega)
  have l0 := (lk (X m - 1) (by omega) (by omega)).symm
  rw [← node_up, sub_add_cancel] at l0
  have dn := d.next l0 (fun h => by
    rw [node_right] at h
    have h2 : node r s (X m) (2 * m) = node r s (X m - 1) (2 * m) + r := by
      rw [← node_up, sub_add_cancel]
    rw [h2] at h
    exact ne3 (node r s (X m - 1) (2 * m)) (by rw [h]))
  obtain ⟨fl, gu⟩ := fall W rr lk dn
  rw [hm]
  refine ⟨e, u (node r s 1 0), first, fu, fun x h1 h2 => fl x (by omega) (by omega),
    fun x h1 h2 => by rw [gu x (by omega) (by omega), hu]⟩

end walks

/-! ### The theorem -/

/-- `0`, `a`, `b` and `a + b`, taken `m` times. -/
theorem zsmul_spot (ha : a + a = 0) (hb : b + b = 0) (m : ℤ) (v : Fin 4) : ∃ w,
    m • spot a b v = spot a b w ∧ (label true w ^^ label false w) =
      ((label true v ^^ label false v) && decide (m % 2 = 1)) := by
  have two : spot a b v + spot a b v = 0 := by rw [← spot_plus ha hb, plus_self]; rfl
  rcases Int.even_or_odd' m with ⟨p, rfl | rfl⟩
  · refine ⟨0, by rw [mul_comm, mul_smul, two_smul, two, smul_zero]; rfl, ?_⟩
    rw [show decide (2 * p % 2 = 1) = false by simp, Bool.and_false]; rfl
  · refine ⟨v, by rw [add_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add, one_smul],
      ?_⟩
    rw [show decide ((2 * p + 1) % 2 = 1) = true by simp, Bool.and_true]

/-- **A square whose first two edges point opposite ways** on the first tour, and lie on lifts that
the second tour keeps apart, and the other way round. -/
theorem of_corner [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) {G : SimpleGraph A}
    {Q : Equiv.Perm A} (st : Steps (r : A ⧸ K) (s : A ⧸ K))
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (nE : n % 2 = 0) (large : 8 ≤ n)
    (hs' : h' = 0 ∨ h' = 3) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x))
    (out' : ∀ x, ∃ t ∈ ({r, -r, s, -s} : Set A), P' x = x + t)
    {u u' : A → Bool} (su : Side a b P u) (su' : Side a b P' u')
    (Dz : Dir P (!e) z (z + r)) (Dw : Dir P e (z + s) (z + s + r)) (uz : u z ≠ u (z + s))
    (O2 : Link P' z (z + s)) (O3 : Link P' (z + r) (z + r + s)) (uo : u' (z + r) ≠ u' z) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  -- places of different classes
  have apart : ∀ {x y d : A}, y = x + d → (d : A ⧸ K) ≠ 0 → ∀ v, y ≠ x + spot a b v := by
    rintro x y d rfl h1 v h2
    exact h1 (by rw [add_left_cancel h2, mk0])
  have apart' : ∀ {x y d : A}, x = y + d → (d : A ⧸ K) ≠ 0 → ∀ v, y ≠ x + spot a b v := by
    rintro x y d rfl h1 v h2
    refine h1 ?_
    have h3 : d = -spot a b v := by
      rw [eq_neg_iff_add_eq_zero]
      have : y + (d + spot a b v) = y + 0 := by rw [← add_assoc, ← h2, add_zero]
      exact add_left_cancel this
    rw [h3, QuotientAddGroup.mk_neg, mk0, neg_zero]
  have n1 : ((r - s : A) : A ⧸ K) ≠ 0 := fun h1 => st.ne (sub_eq_zero.1 h1)
  have n1' : ((s - r : A) : A ⧸ K) ≠ 0 := fun h1 => st.ne (sub_eq_zero.1 h1).symm
  have n2 : ((r + s : A) : A ⧸ K) ≠ 0 := fun h1 => st.ne_neg h1
  -- an edge of the first tour is not one of the second
  have cross : ∀ {x y : A}, Link P x y → (∃ t ∈ ({r, -r, s, -s} : Set A), y = x + t) →
      ∀ v, P' x ≠ y + spot a b v := by
    rintro x y l ⟨t, ht, rfl⟩ v h1
    obtain ⟨t', ht', h2⟩ := out' x
    have h3 : t' = t := class_inj st t' ht' t ht (by
      rw [h2, add_assoc] at h1
      rw [add_left_cancel h1, QuotientAddGroup.mk_add, mk0, add_zero])
    rw [h3] at h2
    rcases l with h4 | h4
    · exact absurd (inj x (a₁ := (0, true)) (a₂ := (1, true)) (h4.symm.trans h2.symm)) (by decide)
    · exact absurd (inj x (a₁ := (0, false)) (a₂ := (1, true)) (h4.symm.trans h2.symm)) (by decide)
  have linkD : ∀ {e : Bool} {x y : A}, Dir P e x y → Link P x y := fun {e x y} d => by
    cases e
    exacts [Or.inr ((Equiv.eq_symm_apply P).2 d), Or.inl (Eq.symm d)]
  have fwd : ∀ x : A, ∃ t ∈ ({r, -r, s, -s} : Set A), x + r = x + t := fun x => ⟨r, by simp, rfl⟩
  have bwd : ∀ x : A, ∃ t ∈ ({r, -r, s, -s} : Set A), x = x + r + t := fun x =>
    ⟨-r, by simp, by abel⟩
  have ha := hK.ha
  have hb := hK.hb
  have uz' := Dz.side su
  have uw' := Dw.side su
  obtain ⟨e₂, D2⟩ := O2.exists_dir
  obtain ⟨e₃, D3⟩ := O3.exists_dir
  rw [add_right_comm z r s] at D3
  have round : (P z = z + r ∧ P (z + s + r) = z + s) ∨ (P (z + r) = z ∧ P (z + s) = z + s + r) := by
    cases e
    exacts [Or.inl ⟨Dz, Dw⟩, Or.inr ⟨Dz, Dw⟩]
  cases e₂ <;> cases e₃
  · exact isHamiltonDecomposableInto_of_dir W W' nE large hs' ha hb ab turn hG inj su su' Dz Dw
      D2 D3 ⟨fun h1 => absurd h1 (by cases e <;> decide), fun h1 => absurd h1.symm uz⟩ uo.symm
      (apart (d := r + s) (by abel) n2) (apart' (d := r - s) (by abel) n1)
      (cross (linkD Dz) (fwd z)) (cross (linkD Dz).symm (bwd z))
  · exact isHamiltonDecomposableInto_of_round W W' nE large hs' ha hb ab turn hG inj su su' round
      (by rw [uw']; exact uz.symm) D2 D3 uo.symm (apart (d := r + s) (by abel) n2)
      (apart' (d := r - s) (by abel) n1) (cross (linkD Dz) (fwd z))
  · refine isHamiltonDecomposableInto_of_round W W' nE large hs' ha hb ab turn hG inj su su'
      (x := z + r) (y := z) (x' := z + s + r) (y' := z + s) ?_ (by rw [uz']; exact uz.symm) D3 D2 uo
      (apart' (d := r - s) (by abel) n1) (apart (d := r + s) (by abel) n2)
      (cross (linkD Dz).symm (bwd z))
    exact round.symm
  · have uo' : u' (z + s) ≠ u' (z + s + r) := by
      rw [D2.side su', D3.side su']
      exact uo.symm
    exact isHamiltonDecomposableInto_of_dir W W' nE large hs' ha hb ab turn hG inj su su' Dw Dz
      D2 D3 ⟨fun h1 => absurd h1 (by cases e <;> decide), fun h1 => absurd h1 uz⟩ uo'
      (apart' (d := s - r) (by abel) n1') (apart' (d := r + s) (by abel) n2)
      (cross (linkD Dw) (fwd _)) (cross (linkD Dw).symm (bwd _))

/-- The theorem on the quotient laid out in columns: `H + 1` of them, `L` steps `r` high, with `s`
from the last one to the first one, `q` places higher. -/
theorem of_stairs [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) (six : Apart ![r, s] a b)
    (card : Nat.card A = 4 * n) (nE : n % 2 = 0) (large : 8 ≤ n)
    (st : Steps (r : A ⧸ K) (s : A ⧸ K)) {L q : ℤ} {H ρ k : ℕ}
    (G : Grid (r : A ⧸ K) (s : A ⧸ K) L H q) (q0 : 0 < q) (qL : q < L)
    (hH : H = 2 * ρ + k) (ko : k % 2 = 1) (kL : (k : ℤ) < L - 1)
    (good : Grid.GoodAt (r : A ⧸ K) (s : A ⧸ K) H (word ρ)) {κ l : Fin 4}
    (hκ : (H + 1) • s = q • r + spot a b κ) (hl : L • r = spot a b l)
    (ne : (label true l ^^ label false l) = false → (label true κ ^^ label false κ) = true)
    (sign : (label true l ^^ label false l) = true →
      (label true κ ^^ label false κ) = decide ((k - 1) / 2 % 2 = 1)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  have ha := hK.ha
  have hb := hK.hb
  have hL := G.three_le
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  obtain ⟨V, C₁, C₂⟩ := good
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn, hG, inj, out', all, all'⟩ :=
    exists_wheels_of hK six st card (by omega) V C₁ C₂
  by_cases hh : (label true h ^^ label false h) = true
  · exact isHamiltonDecomposableInto_of_odd_shift W W' nE (by omega) hh ha hb six.ne turn hG inj
  by_cases hh' : (label true h' ^^ label false h') = true
  · exact isHamiltonDecomposableInto_of_odd_shift W' W nE (by omega) hh' ha hb six.ne turn
      (fun x y => (hG x y).trans (exists_swap x y)) (injective_swap inj)
  rw [Bool.not_eq_true] at hh hh'
  obtain ⟨u, su⟩ := W.exists_side hh
  obtain ⟨u', su'⟩ := W'.exists_side hh'
  have rr : r + r ≠ 0 := fun e => st.left (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  have ss : s + s ≠ 0 := fun e => st.right (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  have rs : r ≠ s := fun e => st.ne (by rw [e])
  have rs' : r + s ≠ 0 := fun e => st.ne_neg (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  -- the switched squares, by column and height
  have cls : ∀ (i : ℕ) (x : ℤ), ((node r s x i : A) : A ⧸ K) =
      place (r : A ⧸ K) (s : A ⧸ K) i x := fun i x => by
    rw [node, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_zsmul, place,
      add_comm]
  have mem : ∀ i ≤ H, ∀ j : ℤ, place (r : A ⧸ K) (s : A ⧸ K) i j ∈
      Grid.corners (r : A ⧸ K) (s : A ⧸ K) H (word ρ) ↔ i < H ∧ L ∣ j - word ρ i :=
    fun i hi j => G.mem_corners (by omega) hi
  have memr : ∀ i ≤ H, ∀ j : ℤ, place (r : A ⧸ K) (s : A ⧸ K) i j - (r : A ⧸ K) ∈
      Grid.corners (r : A ⧸ K) (s : A ⧸ K) H (word ρ) ↔ i < H ∧ L ∣ j - 1 - word ρ i :=
    fun i hi j => by rw [Grid.place_sub_left, mem i hi]
  have mems : ∀ i ≤ H, ∀ j : ℤ, place (r : A ⧸ K) (s : A ⧸ K) i j - (s : A ⧸ K) ∈
      Grid.corners (r : A ⧸ K) (s : A ⧸ K) H (word ρ) ↔ 0 < i ∧ L ∣ j - word ρ (i - 1) := by
    intro i hi j
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [G.place_zero_sub, mem H le_rfl]
      exact ⟨fun h => absurd h.1 (lt_irrefl _), fun h => absurd h.1 (lt_irrefl _)⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Grid.place_sub_right, mem i (by omega)]
      exact ⟨fun h => ⟨h1, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  -- the first tour
  obtain ⟨e, c, Dfirst, ufirst, Dlast, ulast⟩ := first_stairs hL hH ko su rr ss rs rs'
    (fun i hi x h1 h2 => all _ r (by simp) (adj_left st
      (by rw [cls, mem i hi]; exact fun h => h1 h.1 h.2)
      (by rw [cls, mems i hi]; exact fun h => h2 h.1 h.2)))
    fun i hi x h1 => all _ s (by simp) (adj_right st (by
      rw [cls, mem i hi.le, memr i hi.le]
      exact h1.imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩))
  -- the second tour
  have linkU : ∀ {x y : A}, Link P' x y → u' x = u' y := fun l => by
    obtain ⟨e, d⟩ := l.exists_dir
    exact (d.side su').symm
  have oS : ∀ i ≤ H, ∀ x : ℤ, (i < H → ¬ L ∣ x - word ρ i ∧ ¬ L ∣ x - 1 - word ρ i) →
      Link P' (node r s x i) (node r s x i + s) := fun i hi x h1 =>
    all' _ s (by simp) (adj_left st.symm
      (by rw [cls, mem i hi]; exact fun h => (h1 h.1).1 h.2)
      (by rw [cls, memr i hi]; exact fun h => (h1 h.1).2 h.2))
  have oR : ∀ i ≤ H, ∀ x : ℤ, ((i < H ∧ L ∣ x - word ρ i) ∨ (0 < i ∧ L ∣ x - word ρ (i - 1))) →
      Link P' (node r s x i) (node r s x i + r) := fun i hi x h1 =>
    all' _ r (by simp) (adj_right st.symm (by rw [cls, mem i hi, mems i hi]; exact h1))
  let F : ℕ → ℤ → Bool := fun i x => u' (node r s x i)
  have S : Stair F L ρ k := by
    subst hH
    refine ⟨⟨fun i hi x h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_⟩, by omega, by omega, hL⟩
    · have := linkU (oS i hi.le x fun _ => ⟨h1, by
        rwa [show x - 1 - word ρ i = x - (word ρ i + 1) by ring]⟩)
      rwa [← node_right] at this
    · have := linkU (oR i hi.le (word ρ i) (Or.inl ⟨hi, by simp⟩))
      rwa [← node_up] at this
    · have := linkU (oR (i + 1) hi (word ρ i) (Or.inr ⟨by omega, by simp⟩))
      rwa [← node_up] at this
  have start := (S.start 0 le_rfl (by omega)).2.1
  let E : ℤ → Bool := fun x => u' (node r s x H)
  have FH : F (2 * ρ + k) = E := by rw [← hH]
  have wrap_ : ∀ x : ℤ, node r s x H + s = node r s (x + q) 0 + spot a b κ := fun x => by
    rw [node, node, add_assoc, ← succ_nsmul, hκ, zero_smul, add_zero, add_smul, add_assoc]
  have wrapE : ∀ x, E x = (F 0 (x + q) ^^ (label true κ ^^ label false κ)) := fun x => by
    have h1 := linkU (oS H le_rfl x fun h => absurd h (lt_irrefl _))
    rw [wrap_, su'.spot] at h1
    exact h1
  have back_ : ∀ x, F 0 x = (E (x - q) ^^ (label true κ ^^ label false κ)) := fun x => by
    rw [wrapE, sub_add_cancel, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have shift : ∀ (m x : ℤ) (i : ℕ), node r s (x + m * L) i = node r s x i + m • spot a b l :=
    fun m x i => by
      rw [node, node, add_smul, mul_smul, hl]; abel
  have perE : ∀ x, E (x + L) = (E x ^^ (label true l ^^ label false l)) := fun x => by
    have := shift 1 x H
    rw [one_mul, one_smul] at this
    change u' _ = _
    rw [this, su'.spot]
  have r0 : E (-q) = E (1 - q) := by
    rw [wrapE, wrapE, neg_add_cancel, sub_add_cancel, start]
  have r2 : ∀ j : ℤ, 0 ≤ j → j ≤ k - 2 → E j = (E (j + 2 - q) ^^
      (label true κ ^^ label false κ)) := fun j h1 h2 => by
    lift j to ℕ using h1
    rw [← FH, (S.ends_two j (by omega)).2, back_, FH]
  have r3 : E (k - 1) = E k := by rw [← FH]; exact S.ends_last
  have r4 : ∀ j : ℤ, k < j → j < L → E j = (E (j - q) ^^ (label true κ ^^ label false κ)) :=
    fun j h1 h2 => by rw [← FH, S.ends_straight j h1 h2, back_, FH]
  -- the row of the square, `m` rounds of the first column away
  obtain ⟨x, m, x1, x2, x3, x4, differ, um⟩ : ∃ x m : ℤ, k - ((k - 1) / 2 : ℕ) * L ≤ x ∧
      x < k - 1 + L - ((k - 1) / 2 : ℕ) * L ∧ 1 ≤ x + q + m * L ∧ x + q + m * L < L ∧
      E x ≠ E (x + 1) ∧ ((label true κ ^^ label false κ) ^^
        ((label true l ^^ label false l) && decide (-m % 2 = 1))) = true := by
    have move : ∀ (t y : ℤ), E y ≠ E (y + 1) → E (y + t * L) ≠ E (y + t * L + 1) := by
      intro t y h1 h2
      obtain ⟨w, hw, -⟩ := zsmul_spot ha hb t l
      have e1 : ∀ y, E (y + t * L) = (E y ^^ (label true w ^^ label false w)) := fun y => by
        change u' _ = _
        rw [shift, hw, su'.spot]
      rw [show y + t * L + 1 = y + 1 + t * L by ring, e1, e1] at h2
      exact h1 (Bool.xor_left_inj.1 h2)
    set j := ((k - 1) / 2 : ℕ) with hj
    cases hε : (label true l ^^ label false l) with
    | true =>
      obtain ⟨y, y1, y2, y3, y4, y5⟩ := exists_row (E := E) (by omega) kL q0 qL
        (fun x => by rw [perE, hε, Bool.xor_true]) r0 r2 r3 r4
        (fun h => by rw [sign hε]; simp; omega)
      refine ⟨y + (1 - j) * L, j - 1, by linarith, by linarith, by linarith, by linarith,
        move _ _ y5, ?_⟩
      rw [sign hε, Bool.true_and]
      rcases Nat.mod_two_eq_zero_or_one j with h1 | h1
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
      · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
    | false =>
      have hκ' := ne hε
      obtain ⟨y, y1, y2, y3, y5⟩ := exists_row_even (E := E) (by omega) kL q0 qL
        (fun x => by rw [perE, hε, Bool.xor_false]) r0 r3
        (fun j h1 h2 => by rw [r4 j h1 h2, hκ', Bool.xor_true])
      have h1 := Int.emod_nonneg (y + q) (show L ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (y + q) (show 0 < L by omega)
      have h3 : (y + q) % L ≠ 0 := fun h => y3 (Int.dvd_of_emod_eq_zero h)
      have h4 := Int.emod_add_mul_ediv (y + q) L
      refine ⟨y + (1 - j) * L, j - 1 - (y + q) / L, by linarith, by linarith, ?_, ?_,
        move _ _ y5, by rw [hκ', Bool.false_and]; rfl⟩
      · have : y + (1 - j) * L + q + (j - 1 - (y + q) / L) * L = (y + q) % L := by linarith
        omega
      · have : y + (1 - j) * L + q + (j - 1 - (y + q) / L) * L = (y + q) % L := by linarith
        omega
  -- the square
  set z := node r s x H with hz
  obtain ⟨w, hw, ow⟩ := zsmul_spot ha hb (-m) l
  have hzs : z + s = node r s (x + q + m * L) 0 + spot a b (plus w κ) := by
    rw [hz, wrap_, spot_plus ha hb, ← hw, shift, neg_smul]; abel
  have Dz : Dir P (!e) z (z + r) := Dlast x x1 x2
  have Dw : Dir P e (z + s) (z + s + r) := by
    have := (Dfirst _ x3 x4).add W (plus w κ)
    rwa [add_right_comm _ r, ← hzs] at this
  have uz : u z = c := ulast x x1 x2.le
  have uw : u (z + s) = !c := by
    rw [hzs, su.spot, ufirst _ x3 x4.le, label_plus, label_plus]
    have table : ∀ x₁ x₂ x₃ x₄ : Bool, (x₁ ^^ x₃ ^^ (x₂ ^^ x₄)) = (x₃ ^^ x₄ ^^ (x₁ ^^ x₂)) := by
      decide
    have := table (label true w) (label false w) (label true κ) (label false κ)
    rw [ow, um] at this
    rw [this, Bool.xor_true]
  have O2 : Link P' z (z + s) := oS H le_rfl x fun h => absurd h (lt_irrefl _)
  have O3 : Link P' (z + r) (z + r + s) := by
    have := oS H le_rfl (x + 1) fun h => absurd h (lt_irrefl _)
    rwa [node_up] at this
  have uo : u' (z + r) ≠ u' z := by
    rw [hz, ← node_up]; exact differ.symm
  exact of_corner hK st W W' nE large (by revert hh'; generalize h' = l; revert l; decide) six.ne
    turn hG inj out' su su' Dz Dw (by rw [uz, uw]; cases c <;> decide) O2 O3 uo

/-- The number of steps of the staircase, for a common divisor `g`. -/
def steps (g : ℕ) : ℕ := if g % 2 = 1 then g else g - 1

/-- The theorem on the quotient laid out in columns, with the heights chosen. -/
theorem of_grid [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) (six : Apart ![r, s] a b)
    (card : Nat.card A = 4 * n) (nE : n % 2 = 0) (large : 8 ≤ n)
    (st : Steps (r : A ⧸ K) (s : A ⧸ K)) {L q : ℤ} {H g : ℕ}
    (G : Grid (r : A ⧸ K) (s : A ⧸ K) L H q) (q0 : 0 < q) (qL : q < L) (oH : H % 2 = 1)
    (hg : g = Int.gcd q L) (gH : g ≤ H + 1) {κ l : Fin 4}
    (hκ : (H + 1) • s = q • r + spot a b κ) (hl : L • r = spot a b l)
    (ne : (label true l ^^ label false l) = false → (label true κ ^^ label false κ) = true)
    (sign : (label true l ^^ label false l) = true →
      (label true κ ^^ label false κ) = decide ((steps g - 1) / 2 % 2 = 1)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  have hL := G.three_le
  have g0 : 0 < g := hg ▸ Int.gcd_pos_of_ne_zero_right _ (by omega)
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
  have g1 : (g : ℤ) ≤ q := Int.le_of_dvd q0 (hg ▸ Int.gcd_dvd_left ..)
  have g2 : 2 * (g : ℤ) ≤ L := by
    have m2 : 2 ≤ m := by
      by_contra h1
      have := mul_le_mul_of_nonneg_left (show m ≤ 1 by omega) (show 0 ≤ (g : ℤ) by omega)
      omega
    have := mul_le_mul_of_nonneg_left m2 (show 0 ≤ (g : ℤ) by omega)
    omega
  rcases Nat.mod_two_eq_zero_or_one g with h1 | h1
  · have e : steps g = g - 1 := by simp [steps, h1]
    rw [e] at sign
    refine of_stairs hK six card nE large st G q0 qL (ρ := (H + 1 - g) / 2) (k := g - 1) (by omega)
      (by omega) (by omega) ?_ hκ hl ne sign
    refine G.good_stair st ((H + 1 - g) / 2) (g - 1) (by omega) (by omega) (by omega)
      fun F E S hw => S.closed_same ?_ hw
    rw [← hg]
    omega
  · have e : steps g = g := by simp [steps, h1]
    rw [e] at sign
    exact of_stairs hK six card nE large st G q0 qL (ρ := (H - g) / 2) (k := g) (by omega) h1
      (by omega) (G.good_odd st hg h1 oH (by omega)) hκ hl ne sign

/-- **Two steps equal to their own opposite, and a step of even index.** The steps `r`, `s`, `a`,
`b` generate the group, `r` with `a` and `b` a subgroup of even index, and `s` with `a` and `b` one
whose index is not larger. When `a` or `b` is a sum of steps `±r`, `±s`, and some multiple of `r`
outside `0`, `a`, `b`, `a + b` is a multiple of `s` up to one of these four (this is what `share`
says), the edges split into three Hamilton cycles, in a group of `4 n` elements, `n` from 8. -/
theorem isHamiltonDecomposableInto_of_index_even [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![r, s] a b) (gen : AddSubgroup.closure {r, s, a, b} = ⊤)
    (card : Nat.card A = 4 * n) (large : 8 ≤ n)
    (hr : ∀ v, r + r ≠ spot a b v) (hs : ∀ v, s + s ≠ spot a b v)
    (even : (AddSubgroup.closure {r, a, b}).index % 2 = 0)
    (le : (AddSubgroup.closure {s, a, b}).index ≤ (AddSubgroup.closure {r, a, b}).index)
    (share : (AddSubgroup.closure {r, a, b}).index * (AddSubgroup.closure {s, a, b}).index < n)
    (mem : a ∈ AddSubgroup.closure {r, s} ∨ b ∈ AddSubgroup.closure {r, s}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  by_cases c1 : (r : A ⧸ K) = s
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inl c1)
  by_cases c2 : (r : A ⧸ K) + s = 0
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inr c2)
  have twice : ∀ t : A, (∀ v, t + t ≠ spot a b v) → (t : A ⧸ K) + t ≠ 0 := fun t ht h1 => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff (t + t)).1 h1)
    exact ht v hv
  have st : Steps (r : A ⧸ K) (s : A ⧸ K) := ⟨twice r hr, twice s hs, c1, c2⟩
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  have in_ : ∀ {x y : A}, (x : A ⧸ K) = y → ∃ v, y = x + spot a b v := fun {x y} h => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1 h)
    exact ⟨v, by rw [← hv, add_neg_cancel_left]⟩
  have two : ∀ v, spot a b v + spot a b v = 0 := fun v => by rw [← spot_plus ha hb, plus_self]; rfl
  -- the multiples of a step modulo `K`
  have map_ : ∀ t : A, (AddSubgroup.closure {t, a, b}).map (QuotientAddGroup.mk' K) =
      AddSubgroup.zmultiples (t : A ⧸ K) := fun t => by
    rw [AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair]
    have e1 : QuotientAddGroup.mk' K a = 0 := mk0 1
    have e2 : QuotientAddGroup.mk' K b = 0 := mk0 2
    rw [e1, e2, Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
      ← AddSubgroup.zmultiples_eq_closure]
    rfl
  have idx : ∀ t : A, (AddSubgroup.zmultiples (t : A ⧸ K)).index =
      (AddSubgroup.closure {t, a, b}).index := fun t => by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K)]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    have m1 : a ∈ AddSubgroup.closure {t, a, b} := AddSubgroup.subset_closure (by simp)
    have m2 : b ∈ AddSubgroup.closure {t, a, b} := AddSubgroup.subset_closure (by simp)
    fin_cases v
    exacts [zero_mem _, m1, m2, add_mem m1 m2]
  have gen' : AddSubgroup.closure {(r : A ⧸ K), (s : A ⧸ K)} = ⊤ := by
    have h1 := AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K)
    rw [← gen, AddMonoidHom.map_closure] at h1
    rw [← top_le_iff, ← h1, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl | rfl | rfl | rfl, rfl⟩
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
    · exact (show QuotientAddGroup.mk' K x = 0 from mk0 1) ▸ zero_mem _
    · exact (show QuotientAddGroup.mk' K x = 0 from mk0 2) ▸ zero_mem _
  -- the columns
  obtain ⟨L, H, c, G₀, hH⟩ := exists_grid_index st gen'
  obtain ⟨L', H', c', G', hH'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  have hL := G₀.three_le
  have cB := card_quotient hK card
  have nH : H + 1 ∣ n := by rw [← hH, ← cB]; exact AddSubgroup.index_dvd_card _
  rw [← idx, hH] at even
  rw [← idx, ← idx, hH, hH'] at le share
  have nE : n % 2 = 0 := by
    have : 2 ∣ n := (show 2 ∣ H + 1 by omega).trans nH
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = c % L := ⟨_, rfl⟩
  have q1 : 0 ≤ q := hq ▸ Int.emod_nonneg _ (by omega)
  have q2 : q < L := hq ▸ Int.emod_lt_of_pos _ (by omega)
  have wrap : (H + 1) • (s : A ⧸ K) = q • (r : A ⧸ K) := by
    have h1 := Int.emod_add_mul_ediv c L
    rw [G₀.wrap, ← h1, ← hq, add_smul, mul_comm, mul_smul, G₀.period, smul_zero, add_zero]
  have G : Grid (r : A ⧸ K) (s : A ⧸ K) L H q := ⟨hL, G₀.period, wrap, G₀.inj, G₀.surj⟩
  have q0 : q ≠ 0 := by
    rintro rfl
    have h1 : addOrderOf (s : A ⧸ K) ≤ H + 1 :=
      Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [wrap, zero_smul]))
    have h2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (s : A ⧸ K))
    rw [Nat.card_zmultiples, cB, hH'] at h2
    have := Nat.mul_le_mul_right (H' + 1) h1
    omega
  have gH : Int.gcd q L ≤ H + 1 := (Nat.le_of_dvd (by omega) (G.gcd_dvd G')).trans le
  -- `C s` and `L r`
  obtain ⟨κ, hκ⟩ : ∃ κ, (H + 1) • s = q • r + spot a b κ := in_ (by
    rw [QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_nsmul, wrap])
  obtain ⟨l, hl⟩ : ∃ l, L • r = spot a b l := by
    obtain ⟨l, h1⟩ := in_ (x := 0) (y := L • r) (by
      rw [QuotientAddGroup.mk_zsmul, G.period]; rfl)
    exact ⟨l, by rw [h1, zero_add]⟩
  have ne : (label true l ^^ label false l) = false → (label true κ ^^ label false κ) = true := by
    intro h1
    by_contra h2
    rw [Bool.not_eq_true] at h2
    let Z := AddSubgroup.zmultiples (a + b)
    have h3 : ∀ x ∈ AddSubgroup.closure {r, s}, x ∈ K → x ∈ Z := by
      intro x hx xK
      obtain ⟨j, i, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
      have e1 := Int.emod_add_mul_ediv i (H + 1 : ℕ)
      have e2 := Int.emod_nonneg i (show ((H + 1 : ℕ) : ℤ) ≠ 0 by omega)
      have e3 := Int.emod_lt_of_pos i (show (0 : ℤ) < (H + 1 : ℕ) by omega)
      set i₀ := i % (H + 1 : ℕ)
      set m := i / (H + 1 : ℕ)
      lift i₀ to ℕ using e2 with i₁
      have e4 : j • r + i • s = i₁ • s + (j + m * q) • r + m • spot a b κ := by
        rw [← e1, add_smul, mul_comm, mul_smul, natCast_zsmul, natCast_zsmul, hκ, smul_add,
          add_smul, mul_smul]
        abel
      have e5 := (QuotientAddGroup.eq_zero_iff _).2 xK
      rw [e4, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul _ (spot a b κ), mk0, smul_zero,
        add_zero, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_zsmul]
        at e5
      obtain ⟨rfl, t, ht⟩ := G.inj i₁ (by omega) 0 (Nat.zero_le _) (j + m * q) 0 (by
        rw [place, e5, place, zero_smul, zero_smul, add_zero])
      rw [e4, show j + m * q = t * L by rw [mul_comm t]; omega, mul_smul, hl, zero_smul, zero_add]
      exact add_mem (zsmul_mem ((even_mem hK _).2 h1) _) (zsmul_mem ((even_mem hK _).2 h2) _)
    rcases mem with h4 | h4
    · exact absurd ((even_mem hK 1).1 (h3 a h4 ((hK.mem _).2 ⟨1, rfl⟩))) (by decide)
    · exact absurd ((even_mem hK 2).1 (h3 b h4 ((hK.mem _).2 ⟨2, rfl⟩))) (by decide)
  by_cases sign : (label true l ^^ label false l) = true →
      (label true κ ^^ label false κ) = decide ((steps (Int.gcd q L) - 1) / 2 % 2 = 1)
  · exact of_grid hK six card nE large st G (by omega) q2 (by omega) rfl gH hκ hl ne sign
  -- the step `s` turned round
  obtain ⟨h1, h2⟩ := Classical.not_imp.1 sign
  have eg : Int.gcd (L - q) L = Int.gcd q L := by
    rw [Int.gcd_self_sub_left]
  have G₁ : Grid (r : A ⧸ K) ((-s : A) : A ⧸ K) L H (L - q) := by
    have h3 := G.neg
    refine ⟨hL, G.period, ?_, h3.inj, h3.surj⟩
    rw [QuotientAddGroup.mk_neg, h3.wrap, sub_smul, G.period, zero_sub, neg_smul]
  rw [graph_neg ha hb six]
  refine of_grid hK six.neg_right card nE large st.neg G₁ (by omega) (by omega) (by omega) eg.symm
    gH (κ := plus l κ) (l := l) ?_ hl (fun h => absurd (h.symm.trans h1) (by decide)) fun _ => ?_
  · rw [smul_neg, hκ, sub_smul, hl, spot_plus ha hb, neg_add, neg_eq_of_add_eq_zero_left (two κ)]
    have := two l
    calc -(q • r) + spot a b κ = -(q • r) + spot a b κ + (spot a b l + spot a b l) := by
          rw [this, add_zero]
      _ = _ := by abel
  · rw [label_plus, label_plus]
    have table : ∀ x₁ x₂ x₃ x₄ y : Bool, (x₁ ^^ x₂) = true → ¬ (x₃ ^^ x₄) = y →
        (x₁ ^^ x₃ ^^ (x₂ ^^ x₄)) = y := by decide
    exact table _ _ _ _ _ h1 h2

end FibreSwitches
