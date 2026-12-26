module

public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A torus of columns with one colour switch per gap: which places end up joined

The combinatorial half of `FourNeighbours.lean`, without groups or graphs. A grid has columns `0,
1, …, H` (a natural number `i`) and heights `j` (an integer, read modulo `L`). A function `f i j`
names the piece that the place `(i, j)` belongs to; the hypotheses say which neighbouring places
are in the same piece, and the conclusions say that there is only one piece.

* One colour runs from column to column. In the gap between columns `i` and `i + 1` it is
  interrupted at the two heights `w i` and `w i + 1`, where it turns back (`Strip`). The heights
  are those of `word r`: `2 r` gaps in zigzag `0, 1, 0, 1, …`, which change nothing but the order
  of two ends, then a staircase `0, 1, 2, …, k - 1`, which moves every end by two (`Stair.ends`).
* The last column is joined to the first one `c` places higher (`wrap`). The six closing cases
  `Ends.closed_same`, `closed_odd`, `closed_full`, `closed_one`, `closed_even` and `closed_two`
  follow the ends round, according to the greatest common divisor of `c` and `L` and to the number
  of columns; the last two use one more switch on the wrap itself (`Wrap`).
* The other colour runs up the columns, each cut in at most two places (`Columns`): `Columns.all`
  and `Columns.all_wrap`.

The pattern of heights was found by a computer search over small grids and is proved here for all.
-/

@[expose] public section

namespace SwitchedTorus

variable {α : Type*} {f : ℕ → ℤ → α} {L : ℤ}

theorem not_dvd_sub {x y : ℤ} (hx : 0 ≤ x) (hxL : x < L) (hy : 0 ≤ y) (hyL : y < L)
    (h : x ≠ y) : ¬ L ∣ x - y := by
  intro hd
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

theorem periodic_of_dvd {F : ℤ → α} (hF : ∀ j, F (j + L) = F j) {x y : ℤ} (h : L ∣ x - y) :
    F x = F y := by
  obtain ⟨t, ht⟩ := h
  have key : ∀ (n : ℕ) (z : ℤ), F (z + L * n) = F z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [← ih z, ← hF (z + L * n)]; congr 1; push_cast; ring
  obtain ⟨n, rfl | rfl⟩ := t.eq_nat_or_neg
  · rw [← key n y]; congr 1; linarith
  · rw [← key n x]; congr 1; linarith

/-- What the colour that runs from column to column joins: across the gap `i` at every height but
`w i` and `w i + 1`, and there the two ends on each side of the gap. -/
structure Strip (f : ℕ → ℤ → α) (L : ℤ) (H : ℕ) (w : ℕ → ℤ) : Prop where
  row : ∀ i < H, ∀ j, ¬ L ∣ j - w i → ¬ L ∣ j - (w i + 1) → f i j = f (i + 1) j
  left : ∀ i < H, f i (w i) = f i (w i + 1)
  right : ∀ i < H, f (i + 1) (w i) = f (i + 1) (w i + 1)

/-- The heights of the switches: `2 r` gaps in zigzag, then a staircase. -/
def word (r i : ℕ) : ℤ := if i < 2 * r then ((i % 2 : ℕ) : ℤ) else ((i - 2 * r : ℕ) : ℤ)

theorem word_even {r s : ℕ} (h : s < r) : word r (2 * s) = 0 := by
  simp only [word]; split_ifs <;> omega

theorem word_odd {r s : ℕ} (h : s < r) : word r (2 * s + 1) = 1 := by
  simp only [word]; split_ifs <;> omega

theorem word_add (r t : ℕ) : word r (2 * r + t) = t := by
  simp only [word]; split_ifs <;> omega

theorem word_nonneg (r i : ℕ) : 0 ≤ word r i := by
  simp only [word]; split_ifs <;> omega

theorem Strip.row' {H : ℕ} {w : ℕ → ℤ} (S : Strip f L H w) {i : ℕ} (hi : i < H) {j : ℤ}
    (hw : 0 ≤ w i) (hwL : w i + 1 < L) (hj : 0 ≤ j) (hjL : j < L) (h1 : j ≠ w i)
    (h2 : j ≠ w i + 1) : f i j = f (i + 1) j :=
  S.row i hi j (not_dvd_sub hj hjL hw (by omega) h1) (not_dvd_sub hj hjL (by omega) hwL h2)

/-- The strip with `2 r` gaps in zigzag, then a staircase of `k` gaps that stays below row `L`. -/
structure Stair (f : ℕ → ℤ → α) (L : ℤ) (r k : ℕ) : Prop extends
    Strip f L (2 * r + k) (word r) where
  one_le : 1 ≤ k
  lt : (k : ℤ) < L
  three_le : 3 ≤ L

namespace Stair

variable {r k : ℕ} (S : Stair f L r k)
include S

theorem pad (s : ℕ) (hs : s ≤ r) : f (2 * s) 2 = f 0 2 ∧
    (1 ≤ s → f (2 * s) 0 = f 0 2 ∧ f (2 * s) 1 = f 0 2 ∧ f (2 * s - 1) 0 = f 0 2 ∧
      f (2 * s - 1) 1 = f 0 2 ∧ f (2 * s - 1) 2 = f 0 2) := by
  have hk := S.one_le
  have h3 := S.three_le
  induction s with
  | zero => simp
  | succ s ih =>
    have h0 := (ih (by omega)).1
    have w0 : word r (2 * s) = 0 := word_even (by omega)
    have w1 : word r (2 * s + 1) = 1 := word_odd (by omega)
    have w2 : word r (2 * s + 2) = 0 := by
      rcases Nat.lt_or_ge (s + 1) r with h | h
      · exact word_even (s := s + 1) h
      · have : 2 * s + 2 = 2 * r + 0 := by omega
        rw [this, word_add]; rfl
    have e1 := S.toStrip.row' (i := 2 * s) (j := 2) (by omega) (by omega) (by omega) (by omega)
      (by omega)
      (by omega) (by omega)
    have e2 := S.left (2 * s + 1) (by omega)
    have e3 := S.right (2 * s) (by omega)
    have e4 := S.toStrip.row' (i := 2 * s + 1) (j := 0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have e5 := S.left (2 * s + 2) (by omega)
    have e6 := S.right (2 * s + 1) (by omega)
    rw [w1] at e2 e6
    rw [w0] at e3
    rw [w2] at e5
    norm_num at e2 e3 e5 e6
    have a1 : 2 * (s + 1) = 2 * s + 2 := by ring
    have a2 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    have a3 : 2 * s + 1 + 1 = 2 * s + 2 := by ring
    rw [a3] at e4 e6
    simp only [a1, show 2 * s + 2 - 1 = 2 * s + 1 by omega]
    grind

/-- Column `2 r` against column `0`. -/
theorem start (j : ℤ) (hj : 0 ≤ j) (hjL : j < L) :
    f (2 * r) 0 = f (2 * r) 1 ∧ f 0 0 = f 0 1 ∧ (2 ≤ j → f (2 * r) j = f 0 j) := by
  have hk := S.one_le
  have h3 := S.three_le
  have w0 : word r (2 * r + 0) = 0 := by rw [word_add]; rfl
  refine ⟨?_, ?_, fun h2 => ?_⟩
  · have := S.left (2 * r) (by omega)
    rw [add_zero] at w0
    rw [w0] at this
    simpa using this
  · have := S.left 0 (by omega)
    have w : word r 0 = 0 := by simp only [word]; split_ifs <;> omega
    rw [w] at this
    simpa using this
  · rcases eq_or_lt_of_le h2 with rfl | h2
    · exact (pad S r le_rfl).1
    · have : ∀ i ≤ 2 * r, f i j = f 0 j := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hi
          rw [← ih (by omega)]
          have hw : word r i ≤ 1 := by simp only [word]; split_ifs <;> omega
          have := word_nonneg r i
          exact (S.toStrip.row' (by omega) (by omega) (by omega) hj hjL (by omega) (by omega)).symm
      exact this _ le_rfl

theorem start_low : ∃ j', 0 ≤ j' ∧ j' < L ∧ f (2 * r) 0 = f 0 j' ∧ f (2 * r) 1 = f 0 j' := by
  have hk := S.one_le
  have hkL := S.lt
  have h3 := S.three_le
  have h := start S 0 le_rfl (by omega)
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, by omega, by omega, ?_⟩
    simpa [hr] using h.2.1
  · have := (pad S r le_rfl).2 hr
    exact ⟨2, by omega, by omega, this.1, this.2.1⟩

/-- Left of its gaps, row `j` of the staircase runs straight from column `2 r`. -/
theorem stair_left (t : ℕ) (htk : t ≤ k) (j : ℤ) (hj : (t : ℤ) < j) (hjL : j < L) :
    f (2 * r + t) j = f (2 * r) j := by
  have hkL := S.lt
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih (by omega) (by omega)]
    have hw := word_add r t
    exact (S.toStrip.row' (i := 2 * r + t) (by omega) (by omega) (by omega) (by omega) hjL
      (by omega)
      (by omega)).symm

/-- Right of its gaps, row `j` of the staircase runs straight to the last column. -/
theorem stair_right (d t : ℕ) (htk : t + d = k) (j : ℤ) (hj : 0 ≤ j) (hjt : j < t) :
    f (2 * r + t) j = f (2 * r + k) j := by
  have hkL := S.lt
  induction d generalizing t with
  | zero => rw [← htk]; rfl
  | succ d ih =>
    rw [← ih (t + 1) (by omega) (by omega)]
    have hw := word_add r t
    exact S.toStrip.row' (i := 2 * r + t) (by omega) (by omega) (by omega) hj (by omega) (by omega)
      (by omega)

theorem rung_left (t : ℕ) (ht : t < k) : f (2 * r + t) t = f (2 * r + t) (t + 1) := by
  have := S.left (2 * r + t) (by omega)
  rwa [word_add] at this

theorem rung_right (t : ℕ) (ht : t < k) :
    f (2 * r + (t + 1 : ℕ)) t = f (2 * r + (t + 1 : ℕ)) (t + 1) := by
  have := S.right (2 * r + t) (by omega)
  rwa [word_add] at this

theorem ends_two (j : ℕ) (hj : j + 2 ≤ k) :
    f (2 * r + (j + 1 : ℕ)) (j + 1) = f 0 (j + 2) ∧ f (2 * r + k) j = f 0 (j + 2) := by
  have hk := S.one_le
  have hkL := S.lt
  have h3 := S.three_le
  have h1 := (start S (j + 2) (by omega) (by omega)).2.2 (by omega)
  have h2 := stair_left S (j + 1) (by omega) (j + 2) (by push_cast; omega) (by omega)
  have h3' := rung_left S (j + 1) (by omega)
  have h4 := rung_right S j (by omega)
  have h5 := stair_right S (k - (j + 1)) (j + 1) (by omega) j (by omega)
    (by push_cast; omega)
  have e : ((j + 1 : ℕ) : ℤ) + 1 = j + 2 := by push_cast; ring
  rw [e] at h3'
  have e' : ((j + 1 : ℕ) : ℤ) = j + 1 := by push_cast; ring
  rw [e'] at h3'
  constructor
  · rw [h3', h2, h1]
  · rw [← h5, h4, h3', h2, h1]

theorem ends_last : f (2 * r + k) (k - 1) = f (2 * r + k) k := by
  have hk := S.one_le
  have hkL := S.lt
  have h3 := S.three_le
  have := rung_right S (k - 1) (by omega)
  have e : k - 1 + 1 = k := by omega
  have e' : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
  rw [e, e'] at this
  simpa using this

theorem ends_straight (j : ℤ) (hj : (k : ℤ) < j) (hjL : j < L) :
    f (2 * r + k) j = f 0 j := by
  have hk := S.one_le
  have hkL := S.lt
  have h3 := S.three_le
  rw [stair_left S k le_rfl j hj hjL]
  exact (start S j (by omega) hjL).2.2 (by omega)

/-- Every place of the strip is joined to an end. -/
theorem ends_all (i : ℕ) (hi : i ≤ 2 * r + k) (j : ℤ) (hj : 0 ≤ j) (hjL : j < L) :
    ∃ j', 0 ≤ j' ∧ j' < L ∧ (f i j = f 0 j' ∨ f i j = f (2 * r + k) j') := by
  have hk := S.one_le
  have hkL := S.lt
  have h3 := S.three_le
  rcases Nat.lt_or_ge i (2 * r) with h | h
  · by_cases hj2 : j ≤ 2
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact ⟨j, hj, hjL, Or.inl rfl⟩
      · refine ⟨2, by omega, by omega, Or.inl ?_⟩
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases Nat.even_or_odd' i with ⟨s, rfl | rfl⟩
        · have := pad S s (by omega)
          have := this.2 (by omega)
          rcases hj' with rfl | rfl | rfl <;> grind
        · have := (pad S (s + 1) (by omega)).2 (by omega)
          have e : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
          rw [e] at this
          rcases hj' with rfl | rfl | rfl <;> grind
    · refine ⟨j, hj, hjL, Or.inl ?_⟩
      clear hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih (by omega)]
        have hw : word r i ≤ 1 := by simp only [word]; split_ifs <;> omega
        have := word_nonneg r i
        exact (S.toStrip.row' (by omega) (by omega) (by omega) hj hjL (by omega) (by omega)).symm
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases lt_trichotomy (t : ℤ) j with h | h | h
    · rw [stair_left S t (by omega) j h hjL]
      rcases lt_or_ge j 2 with h2 | h2
      · obtain ⟨j', h0', hL', -, e⟩ := start_low S
        obtain rfl : j = 1 := by omega
        exact ⟨j', h0', hL', Or.inl e⟩
      · exact ⟨j, hj, hjL, Or.inl ((start S j hj hjL).2.2 h2)⟩
    · subst h
      rcases Nat.lt_or_ge t k with htk | htk
      · rcases Nat.eq_zero_or_pos t with rfl | ht0
        · obtain ⟨j', h0', hL', e, -⟩ := start_low S
          exact ⟨j', h0', hL', Or.inl (by simpa using e)⟩
        · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht0
          rcases Nat.lt_or_ge (u + 1) k with hu | hu
          · refine ⟨u + 2, by omega, by push_cast at hjL; omega, Or.inl ?_⟩
            have := (ends_two S u (by omega)).1
            push_cast at this ⊢
            exact this
          · omega
      · obtain rfl : t = k := by omega
        exact ⟨t, hj, hjL, Or.inr rfl⟩
    · exact ⟨j, hj, hjL, Or.inr
        (stair_right S (k - t) t (by omega) j hj h)⟩

end Stair

/-! ### Closing the strip -/

/-- What the strip says about its two end columns `F` (left) and `E` (right). -/
structure Ends (F E : ℤ → α) (L k : ℤ) : Prop where
  perF : ∀ j, F (j + L) = F j
  perE : ∀ j, E (j + L) = E j
  one : F 0 = F 1
  two : ∀ j, 0 ≤ j → j + 2 ≤ k → E j = F (j + 2)
  last : E (k - 1) = E k
  straight : ∀ j, k < j → j < L → E j = F j
  one_le : 1 ≤ k
  lt : k < L
  three_le : 3 ≤ L

theorem Stair.ends {r k : ℕ} (S : Stair f L r k) (hf : ∀ i j, f i (j + L) = f i j) :
    Ends (f 0) (f (2 * r + k)) L k where
  perF := hf 0
  perE := hf _
  one := (S.start 0 le_rfl (by have := S.three_le; omega)).2.1
  two j hj hjk := by
    lift j to ℕ using hj
    exact (S.ends_two j (by omega)).2
  last := S.ends_last
  straight := S.ends_straight
  one_le := by have := S.one_le; omega
  lt := S.lt
  three_le := S.three_le

section closing

variable {F E : ℤ → α} {k c : ℤ}

theorem exists_nat_mul (hL : 0 < L) {d : ℤ} (hd : (Int.gcd c L : ℤ) ∣ d) :
    ∃ n : ℕ, L ∣ d - (n + 1) * c := by
  obtain ⟨q, rfl⟩ := hd
  rw [Int.gcd_eq_gcd_ab]
  set u := Int.gcdA c L
  set v := Int.gcdB c L
  have h : 0 ≤ u * q + L * (|u * q| + 1) - 1 := by
    have h1 := neg_abs_le (u * q)
    have h2 := abs_nonneg (u * q)
    nlinarith
  refine ⟨(u * q + L * (|u * q| + 1) - 1).toNat, ?_⟩
  rw [Int.toNat_of_nonneg h]
  exact ⟨v * q - (|u * q| + 1) * c, by ring⟩

theorem emod_facts (hL : 0 < L) (x : ℤ) : 0 ≤ x % L ∧ x % L < L ∧ L ∣ x - x % L :=
  ⟨Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL, Int.dvd_self_sub_emod⟩

/-- A residue class met only once by the staircase is joined along the wrap. -/
theorem class_eq (hF : ∀ j, F (j + L) = F j) (hL : 0 < L) {ρ : ℤ}
    (link : ∀ x, (Int.gcd c L : ℤ) ∣ x - ρ → ¬ L ∣ x - ρ → F x = F (x + c)) {x : ℤ}
    (hx : (Int.gcd c L : ℤ) ∣ x - ρ) : F x = F ρ := by
  have hc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have key : ∀ n : ℕ, F (ρ + (n + 1) * c) = F (ρ + c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ρ + ((n + 1 : ℕ) + 1) * c = ρ + (n + 1) * c + c := by push_cast; ring
      rw [e]
      by_cases h : L ∣ ρ + (n + 1) * c - ρ
      · exact periodic_of_dvd hF (by convert h using 1; ring)
      · rw [← link _ (by rw [add_sub_cancel_left]; exact hc.mul_left _) h, ih]
  have all : ∀ y, (Int.gcd c L : ℤ) ∣ y - ρ → F y = F (ρ + c) := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_mul hL hy
    rw [← key n]
    exact periodic_of_dvd hF (by convert hn using 1; ring)
  rw [all x hx, all ρ (by simp)]

/-- Along an arc that meets no staircase row, the wrap joins its two ends. -/
theorem arc_eq {p : ℤ} (M : ℕ)
    (link : ∀ m : ℕ, 1 ≤ m → m < M → F (p + m * c) = F (p + m * c + c)) (hM : 1 ≤ M) :
    F (p + M * c) = F (p + c) := by
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ M → F (p + m * c) = F (p + c) := by
    intro m hm hmM
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simp
      · rw [← ih h0 (by omega), link m h0 (by omega)]
        congr 1; push_cast; ring
  exact key M hM le_rfl

/-- The arc from `p` to the next touched place `q`: no place before `q` on it comes after `q`. -/
theorem arc_to' (hF : ∀ j, F (j + L) = F j) (hL : 0 < L) {p q : ℤ}
    (hpq : (Int.gcd c L : ℤ) ∣ q - p)
    (link : ∀ x, (Int.gcd c L : ℤ) ∣ x - p → ¬ L ∣ x - p → ¬ L ∣ x - q →
      (¬ L ∣ q - p → ¬ L ∣ x - c - q) → F x = F (x + c)) :
    F (p + c) = F q := by
  classical
  have hc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have hex := exists_nat_mul hL hpq
  have h1 := Nat.find_spec hex
  have h2 := fun n (h : n < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = n at h1 h2
  have := arc_eq (F := F) (c := c) (p := p) (n + 1) (fun m hm hmn => link _ ?_ ?_ ?_ ?_) (by omega)
  · rw [← this]
    refine periodic_of_dvd hF ?_
    rw [← Int.dvd_neg]
    convert h1 using 1; push_cast; ring
  · rw [add_sub_cancel_left]; exact hc.mul_left _
  · intro h
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    refine h2 u (by omega) ?_
    have := Int.dvd_add h1 h
    convert this using 1; push_cast; ring
  · intro h
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine h2 u (by omega) ?_
    rw [← Int.dvd_neg]
    convert h using 1; push_cast; ring
  · intro hqp h
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact hqp (by rw [← Int.dvd_neg]; convert h using 1; push_cast; ring)
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hu
      refine h2 v (by omega) ?_
      rw [← Int.dvd_neg]
      convert h using 1; push_cast; ring

/-- The arc from `p` to the next touched place `q`. -/
theorem arc_to (hF : ∀ j, F (j + L) = F j) (hL : 0 < L) {p q : ℤ}
    (hpq : (Int.gcd c L : ℤ) ∣ q - p)
    (link : ∀ x, (Int.gcd c L : ℤ) ∣ x - p → ¬ L ∣ x - p → ¬ L ∣ x - q → F x = F (x + c)) :
    F (p + c) = F q :=
  arc_to' hF hL hpq fun x h1 h2 h3 _ => link x h1 h2 h3

/-- Every place of a class lies on the arc that leaves some touched place. -/
theorem all_eq (hF : ∀ j, F (j + L) = F j) (hL : 0 < L) {T : ℤ → Prop} {p : ℤ} {A : α} (hp : T p)
    (link : ∀ x, (Int.gcd c L : ℤ) ∣ x - p → ¬ T x → F x = F (x + c))
    (hA : ∀ t, T t → (Int.gcd c L : ℤ) ∣ t - p → F (t + c) = A) {x : ℤ}
    (hx : (Int.gcd c L : ℤ) ∣ x - p) : F x = A := by
  have hc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have key : ∀ n : ℕ, F (p + (n + 1) * c) = A := by
    intro n
    induction n with
    | zero => simpa using hA p hp (by simp)
    | succ n ih =>
      have e : p + ((n + 1 : ℕ) + 1) * c = p + (n + 1) * c + c := by push_cast; ring
      have hm : (Int.gcd c L : ℤ) ∣ p + (n + 1) * c - p := by
        rw [add_sub_cancel_left]; exact hc.mul_left _
      rw [e]
      by_cases h : T (p + (n + 1) * c)
      · exact hA _ h hm
      · rw [← link _ hm h, ih]
  obtain ⟨n, hn⟩ := exists_nat_mul hL hx
  rw [← key n]
  exact periodic_of_dvd hF (by convert hn using 1; ring)

theorem Ends.eq_of_not_mem (S : Ends F E L k) {x : ℤ} (hx : k < x % L) : E x = F x := by
  have hL : 0 < L := by have := S.three_le; omega
  obtain ⟨-, h2, h3⟩ := emod_facts hL x
  rw [periodic_of_dvd S.perE h3, periodic_of_dvd S.perF h3]
  exact S.straight _ hx h2

/-- Same parity: the staircase meets every class but the last pair once. -/
theorem Ends.closed_same (S : Ends F E L k) (hg : (Int.gcd c L : ℤ) = k + 1)
    (wrap : ∀ x, E x = F (x + c)) (x : ℤ) : F x = F 0 ∧ E x = F 0 := by
  have hL : 0 < L := by have := S.three_le; omega
  have hc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hk := S.one_le
  have cls : ∀ ρ, 0 ≤ ρ → ρ ≤ k → ∀ x, (Int.gcd c L : ℤ) ∣ x - ρ → F x = F ρ := by
    intro ρ h0 hρ x hx
    refine class_eq S.perF hL (fun y hy hyL => ?_) hx
    rw [← wrap, S.eq_of_not_mem]
    obtain ⟨h1, h2, h3⟩ := emod_facts hL y
    by_contra hlt
    have : (Int.gcd c L : ℤ) ∣ y % L - ρ := by
      have := Int.dvd_sub hy (hgL.trans h3)
      convert this using 1; ring
    have : y % L - ρ = 0 := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
    exact hyL (by rw [show ρ = y % L by omega]; exact h3)
  have low : ∀ n : ℕ, (n : ℤ) ≤ k → F n = F 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => intro _; simpa using S.one.symm
    | more n ih _ =>
      intro hn
      push_cast at hn ⊢
      rw [← ih (by omega), ← S.two n (by omega) (by omega), wrap]
      exact cls n (by omega) (by omega) _ (by simpa using hc)
  have all : ∀ x, F x = F 0 := by
    intro x
    have hg0 : (0 : ℤ) < Int.gcd c L := by omega
    obtain ⟨h1, h2, h3⟩ := emod_facts hg0 x
    rw [cls _ h1 (by omega) x h3]
    lift x % (Int.gcd c L : ℤ) to ℕ using h1 with n
    exact low n (by omega)
  exact ⟨all x, by rw [wrap, all]⟩

/-- A place of the class of `ρ` whose remainder is small is `ρ` itself. -/
theorem dvd_of_class {g ρ x : ℤ} (hL : 0 < L) (hgL : g ∣ L) (h0 : 0 ≤ ρ) (hρ : ρ < g)
    (hx : g ∣ x - ρ) (hlt : x % L < g) : L ∣ x - ρ := by
  obtain ⟨h1, h2, h3⟩ := emod_facts hL x
  have h4 : g ∣ x % L - ρ := by
    have := Int.dvd_sub hx (hgL.trans h3)
    convert this using 1; ring
  have : x % L - ρ = 0 := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
  rw [show ρ = x % L by omega]; exact h3

/-- From the classes to everything. -/
theorem all_of_classes {g : ℤ} (hg : 0 < g) {A : α}
    (h : ∀ ρ, 0 ≤ ρ → ρ < g → ∀ x, g ∣ x - ρ → F x = A) (x : ℤ) : F x = A := by
  obtain ⟨h1, h2, h3⟩ := emod_facts hg x
  exact h _ h1 h2 x h3

/-- Going up by twos. -/
theorem two_step {G : ℤ → α} {A : α} {m : ℤ} (h0 : G 0 = A) (h1 : 1 ≤ m → G 1 = A)
    (h : ∀ j, 0 ≤ j → j + 2 ≤ m → G j = A → G (j + 2) = A) (j : ℤ) (hj : 0 ≤ j) (hjm : j ≤ m) :
    G j = A := by
  lift j to ℕ using hj
  induction j using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1 (by simpa using hjm)
  | more n ih _ =>
    push_cast at hjm ⊢
    exact h n (by omega) hjm (ih (by omega))

/-- Odd greatest common divisor `g < L`, staircase of `g` gaps. -/
theorem Ends.closed_odd (S : Ends F E L k) (hg : (Int.gcd c L : ℤ) = k) (hodd : k % 2 = 1)
    (wrap : ∀ x, E x = F (x + c)) (x : ℤ) : F x = F 0 ∧ E x = F 0 := by
  have hL : 0 < L := by have := S.three_le; omega
  have hc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hk := S.one_le
  have hkL := S.lt
  rw [hg] at hgL hc
  have link : ∀ x, k < x % L → F x = F (x + c) := fun x hx => by
    rw [← wrap, S.eq_of_not_mem hx]
  -- the touched places of class 0
  have low : ∀ x, k ∣ x → ¬ L ∣ x → ¬ L ∣ x - k → k < x % L := by
    intro x hx h1 h2
    obtain ⟨h3, h4, h5⟩ := emod_facts hL x
    by_contra hlt
    rcases lt_or_eq_of_le (not_lt.1 hlt) with h | h
    · have := dvd_of_class hL hgL le_rfl (by omega) (by simpa using hx) h
      exact h1 (by simpa using this)
    · exact h2 (by rw [← h]; exact h5)
  have e0 : E 0 = F k := by
    rw [wrap]
    refine arc_to S.perF hL (by simp [hg]) fun x hx h1 h2 => link x (low x ?_ ?_ h2)
    · simpa [hg] using hx
    · simpa using h1
  have ek : E k = F 0 := by
    rw [wrap]
    refine arc_to S.perF hL (by simp [hg]) fun x hx h1 h2 => link x (low x ?_ ?_ h1)
    · rw [hg] at hx; simpa using Int.dvd_add hx (dvd_refl k)
    · simpa using h2
  have cls : ∀ ρ, 1 ≤ ρ → ρ < k → ∀ x, k ∣ x - ρ → F x = F ρ := by
    intro ρ h0 hρ x hx
    refine class_eq S.perF hL (c := c) (fun y hy hyL => link y ?_) (by rwa [hg])
    rw [hg] at hy
    by_contra hlt
    rcases lt_or_eq_of_le (not_lt.1 hlt) with h | h
    · exact hyL (dvd_of_class hL hgL (by omega) hρ hy h)
    · obtain ⟨-, -, h5⟩ := emod_facts hL y
      rw [h] at h5
      have h6 : k ∣ ρ := by
        have := Int.dvd_sub (hgL.trans h5) hy
        have := Int.dvd_add this (dvd_refl k)
        convert this using 1; ring
      have := Int.le_of_dvd (by omega) h6
      omega
  have eρ : ∀ ρ, 1 ≤ ρ → ρ < k → E ρ = F ρ := fun ρ h0 hρ => by
    rw [wrap]; exact cls ρ h0 hρ _ (by simpa using hc)
  have odd : ∀ n : ℕ, (2 * n + 1 : ℤ) ≤ k → F (2 * n + 1) = F 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using S.one.symm
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [← ih (by omega), ← eρ (2 * n + 1) (by omega) (by omega),
        S.two _ (by omega) (by omega)]
      congr 1
  have hkF : F k = F 0 := by
    have := odd ((k - 1) / 2).toNat
    rw [Int.toNat_of_nonneg (by omega), show 2 * ((k - 1) / 2) + 1 = k by omega] at this
    exact this le_rfl
  have even : ∀ n : ℕ, (2 * n : ℤ) ≤ k → F (2 * n) = F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · have := S.two 0 le_rfl (by simpa using hn)
        simp only [Nat.cast_zero, zero_add] at this ⊢
        rw [mul_one, ← this, e0, hkF]
      · rw [← ih (by omega), ← eρ (2 * n) (by omega) (by omega), S.two _ (by omega) (by omega)]
        congr 1
  have all : ∀ x, F x = F 0 := by
    refine all_of_classes (g := k) (by omega) fun ρ h0 hρ x hx => ?_
    rcases eq_or_lt_of_le h0 with rfl | h1
    · refine all_eq S.perF hL (c := c) (T := fun x => L ∣ x ∨ L ∣ x - k) (p := 0) (Or.inl (by simp))
        (fun x hx hT => link x (low x (by simpa [hg] using hx) (fun h => hT (Or.inl h))
          (fun h => hT (Or.inr h)))) ?_ (by rwa [hg])
      rintro t (ht | ht) -
      · rw [← wrap, periodic_of_dvd S.perE (y := 0) (by simpa using ht), e0, hkF]
      · rw [← wrap, periodic_of_dvd S.perE ht, ek]
    · rw [cls ρ h1 hρ x hx]
      rcases Int.emod_two_eq_zero_or_one ρ with h | h
      · have := even (ρ / 2).toNat
        rw [Int.toNat_of_nonneg (by omega), show 2 * (ρ / 2) = ρ by omega] at this
        exact this (by omega)
      · have := odd (ρ / 2).toNat
        rw [Int.toNat_of_nonneg (by omega), show 2 * (ρ / 2) + 1 = ρ by omega] at this
        exact this (by omega)
  exact ⟨all x, by rw [wrap, all]⟩

/-- Greatest common divisor 1, staircase of two gaps: the three touched places follow each other
in the order 0, 1, 2 along the wrap. -/
theorem Ends.closed_one (S : Ends F E L 2) {d : ℕ} (hd0 : 1 ≤ d) (hd : L ∣ d * c - 1)
    (hdL : 2 * (d : ℤ) < L) (wrap : ∀ x, E x = F (x + c)) (x : ℤ) : F x = F 0 ∧ E x = F 0 := by
  have hL : 0 < L := by have := S.three_le; omega
  -- `m * c` is `j` exactly when `m` is `j * d`
  have key : ∀ m j : ℤ, L ∣ m * c - j → L ∣ m - j * d := by
    intro m j h
    have := Int.dvd_sub (h.mul_right (d : ℤ)) (hd.mul_right m)
    convert this using 1; ring
  have link : ∀ m : ℤ, ¬ L ∣ m → ¬ L ∣ m - d → ¬ L ∣ m - 2 * d → ∀ x, L ∣ x - m * c →
      F x = F (x + c) := by
    intro m h0 h1 h2 x hx
    rw [← wrap, S.eq_of_not_mem]
    obtain ⟨h3, h4, h5⟩ := emod_facts hL x
    have h6 : L ∣ m * c - x % L := by
      have := Int.dvd_sub h5 hx
      convert this using 1; ring
    have h7 := key m _ h6
    by_contra hlt
    obtain h | h | h : x % L = 0 ∨ x % L = 1 ∨ x % L = 2 := by omega
    · rw [h] at h7; exact h0 (by simpa using h7)
    · rw [h] at h7; exact h1 (by simpa using h7)
    · rw [h] at h7; exact h2 h7
  have nd : ∀ m j : ℤ, 0 < |m - j| → |m - j| < L → ¬ L ∣ m - j := fun m j h h' hd => by
    have := Int.eq_zero_of_abs_lt_dvd hd h'
    rw [this] at h; simp at h
  have nd' : ∀ m : ℤ, m ≠ 0 → -L < m → m < L → ¬ L ∣ m := fun m h h1 h2 hd =>
    h (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨h1, h2⟩))
  have e0 : E 0 = F 1 := by
    rw [wrap, ← arc_eq (F := F) (c := c) (p := 0) d (fun m hm hmd => ?_) hd0]
    · exact periodic_of_dvd S.perF (by simpa using hd)
    · exact link m (nd' _ (by omega) (by omega) (by omega)) (nd' _ (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega)) _ (by simp)
  have e1 : E 1 = F 2 := by
    rw [wrap, ← arc_eq (F := F) (c := c) (p := 1) d (fun m hm hmd => ?_) hd0]
    · refine periodic_of_dvd S.perF ?_
      convert hd using 1; ring
    · refine link (m + d) (nd' _ (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega)) (nd' _ (by omega) (by omega) (by omega)) _ ?_
      rw [← Int.dvd_neg]
      convert hd using 1; ring
  have e2 : E 2 = F 0 := by
    have hM : ((L - 2 * d).toNat : ℤ) = L - 2 * d := Int.toNat_of_nonneg (by omega)
    rw [wrap, ← arc_eq (F := F) (c := c) (p := 2) (L - 2 * d).toNat (fun m hm hmd => ?_) (by omega)]
    · refine periodic_of_dvd S.perF ?_
      rw [hM]
      have := Int.dvd_sub (dvd_mul_right L c) (hd.mul_left 2)
      convert this using 1; ring
    · refine link (m + 2 * d) (nd' _ (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega)) (nd' _ (by omega) (by omega) (by omega)) _ ?_
      rw [← Int.dvd_neg]
      convert hd.mul_left 2 using 1; ring
  have f1 : F 1 = F 0 := S.one.symm
  have f2 : F 2 = F 0 := by have := S.two 0 le_rfl (by norm_num); simp at this; rw [← this, e0, f1]
  have hg : (Int.gcd c L : ℤ) ∣ 1 := by
    have := Int.dvd_sub ((Int.gcd_dvd_left c L).mul_left (d : ℤ)) ((Int.gcd_dvd_right c L).trans hd)
    convert this using 1; ring
  have all : ∀ x, F x = F 0 := fun x => by
    refine all_eq S.perF hL (c := c) (T := fun x => x % L ≤ 2) (p := 0) (by simp)
      (fun x _ hT => by rw [← wrap, S.eq_of_not_mem (not_le.1 hT)]) ?_ (hg.trans (one_dvd _))
    intro t ht _
    obtain ⟨h3, h4, h5⟩ := emod_facts hL t
    rw [← wrap, periodic_of_dvd S.perE h5]
    obtain h | h | h : t % L = 0 ∨ t % L = 1 ∨ t % L = 2 := by omega
    · rw [h, e0, f1]
    · rw [h, e1, f2]
    · rw [h, e2]
  exact ⟨all x, by rw [wrap, all]⟩

/-- The wrap with one more switch, at height `y`. -/
structure Wrap (F E : ℤ → α) (L c y : ℤ) : Prop where
  row : ∀ x, ¬ L ∣ x - y → ¬ L ∣ x - (y + 1) → E x = F (x + c)
  left : E y = E (y + 1)
  right : F (y + c) = F (y + 1 + c)

/-- Everything on the left column gives everything on the right one. -/
theorem Ends.all_right (S : Ends F E L k) {y : ℤ} {A : α} (W : Wrap F E L c y)
    (h : ∀ x, F x = A) (hy : E y = A) (x : ℤ) : E x = A := by
  by_cases h1 : L ∣ x - y
  · rw [periodic_of_dvd S.perE h1, hy]
  by_cases h2 : L ∣ x - (y + 1)
  · rw [periodic_of_dvd S.perE h2, ← W.left, hy]
  rw [W.row x h1 h2, h]

/-- Greatest common divisor `k + 2 ≥ 4`, one more switch on the wrap at height `k`. -/
theorem Ends.closed_even (S : Ends F E L k) (hg : (Int.gcd c L : ℤ) = k + 2) (hk : 2 ≤ k)
    (W : Wrap F E L c k) (x : ℤ) : F x = F 0 ∧ E x = F 0 := by
  have hL : 0 < L := by have := S.three_le; omega
  have hc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hgL' := Int.le_of_dvd hL hgL
  have big : ∀ ρ, 0 ≤ ρ → ρ < k + 2 → ∀ x, (Int.gcd c L : ℤ) ∣ x - ρ → ¬ L ∣ x - ρ →
      F x = F (x + c) := by
    intro ρ h0 hρ x hx hxL
    have h1 : ¬ x % L < Int.gcd c L := fun h =>
      hxL (dvd_of_class hL hgL h0 (by omega) hx h)
    have h2 : ∀ z, 0 ≤ z → z < k + 2 → ¬ L ∣ x - z := by
      intro z hz hzk hd
      have : z = ρ := by
        have h3 := Int.dvd_sub hx (hgL.trans hd)
        have := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
        omega
      exact hxL (this ▸ hd)
    rw [← W.row x (h2 _ (by omega) (by omega)) (h2 _ (by omega) (by omega)),
      S.eq_of_not_mem (by omega)]
  have cls : ∀ ρ, 0 ≤ ρ → ρ < k + 2 → ∀ x, (Int.gcd c L : ℤ) ∣ x - ρ → F x = F ρ :=
    fun ρ h0 hρ x hx => class_eq S.perF hL (big ρ h0 hρ) hx
  have eρ : ∀ ρ, 0 ≤ ρ → ρ < k → E ρ = F ρ := fun ρ h0 hρ => by
    rw [W.row ρ (not_dvd_sub h0 (by omega) (by omega) (by omega) (by omega))
      (not_dvd_sub h0 (by omega) (by omega) (by omega) (by omega))]
    exact cls ρ h0 (by omega) _ (by simpa using hc)
  have low := two_step (G := F) (A := F 0) (m := k) rfl (fun _ => S.one.symm)
    (fun j h0 h2 h => by rw [← S.two j h0 h2, eρ j h0 (by omega), h])
  have ek : E k = F 0 := by
    rw [← S.last, eρ _ (by omega) (by omega), low _ (by omega) (by omega)]
  have top : F (k + 1) = F 0 := by
    rw [← S.straight _ (by omega) (by omega), ← W.left, ek]
  have all : ∀ x, F x = F 0 := by
    refine all_of_classes (g := k + 2) (by omega) fun ρ h0 hρ x hx => ?_
    rw [cls ρ h0 hρ x (by rwa [hg])]
    rcases eq_or_lt_of_le (show ρ ≤ k + 1 by omega) with rfl | h
    · exact top
    · exact low _ h0 (by omega)
  exact ⟨all x, S.all_right W all ek x⟩

/-- Greatest common divisor 2, staircase of two gaps, one more switch on the wrap. -/
theorem Ends.closed_two (S : Ends F E L 2) (hg : Int.gcd c L = 2) (hc0 : ¬ L ∣ c)
    (W : Wrap F E L c (1 - c)) (x : ℤ) : F x = F 0 ∧ E x = F 0 := by
  have hL : 0 < L := by have := S.three_le; omega
  have hc : (2 : ℤ) ∣ c := by have := Int.gcd_dvd_left c L; rwa [hg] at this
  have hgL : (2 : ℤ) ∣ L := by have := Int.gcd_dvd_right c L; rwa [hg] at this
  have f1 : F 1 = F 0 := S.one.symm
  have f2 : F 2 = F 0 := by
    have := W.right
    rw [show 1 - c + c = 1 by ring, show 1 - c + 1 + c = 2 by ring] at this
    rw [← this, f1]
  have e0 : E 0 = F 0 := by have := S.two 0 le_rfl (by norm_num); simpa [f2] using this
  have e12 : E 1 = E 2 := by simpa using S.last
  -- a place that is neither touched nor cut
  have link : ∀ x, 2 < x % L → ¬ L ∣ x - (1 - c) → ¬ L ∣ x - (1 - c + 1) → F x = F (x + c) :=
    fun x hx h1 h2 => by rw [← W.row x h1 h2, S.eq_of_not_mem hx]
  have oddE : E 1 = E (1 - c) := by
    rw [W.row 1 (by simpa using hc0) (fun h => by have := hgL.trans h; omega)]
    have h1c : ¬ L ∣ 1 - c - 1 := fun h => hc0 (by rw [← Int.dvd_neg]; convert h using 1; ring)
    rw [arc_to (q := 1 - c) S.perF hL (by rw [hg]; push_cast; omega)
      fun x hx h1 h2 => link x ?_ h2 ?_]
    · rw [← S.eq_of_not_mem]
      by_contra hlt
      obtain ⟨h3, h4, h5⟩ := emod_facts hL (1 - c)
      have h6 := hgL.trans h5
      rw [show (1 - c) % L = 1 by omega] at h5
      exact h1c h5
    · rw [hg] at hx; push_cast at hx
      by_contra hlt
      obtain ⟨h3, h4, h5⟩ := emod_facts hL x
      have h6 := hgL.trans h5
      rw [show x % L = 1 by omega] at h5
      exact h1 h5
    · intro h; rw [hg] at hx; push_cast at hx; have := hgL.trans h; omega
  have evenE : E (1 - c + 1) = E 0 := by
    by_cases h2c : L ∣ 1 - c + 1
    · exact periodic_of_dvd S.perE (by simpa using h2c)
    rw [W.row 0 (fun h => by have := hgL.trans h; omega)
      (fun h => h2c (by rw [← Int.dvd_neg]; simpa using h))]
    -- the cut comes just before 2
    rw [arc_to' (q := 1 - c + 1) S.perF hL (by rw [hg]; push_cast; omega)
      fun x hx h1 h2 h3 => link x ?_ ?_ h2]
    · refine S.eq_of_not_mem ?_
      by_contra hlt
      obtain ⟨h3, h4, h5⟩ := emod_facts hL (1 - c + 1)
      have h6 := hgL.trans h5
      obtain h | h : (1 - c + 1) % L = 0 ∨ (1 - c + 1) % L = 2 := by omega
      · rw [h] at h5; exact h2c (by simpa using h5)
      · rw [h] at h5; exact hc0 (by rw [← Int.dvd_neg]; convert h5 using 1; ring)
    · rw [hg] at hx; push_cast at hx
      by_contra hlt
      obtain ⟨h4, h5, h6⟩ := emod_facts hL x
      have h7 := hgL.trans h6
      obtain h | h : x % L = 0 ∨ x % L = 2 := by omega
      · rw [h] at h6; exact h1 h6
      · rw [h] at h6
        exact h3 (by simpa using h2c) (by convert h6 using 1; ring)
    · intro h; rw [hg] at hx; push_cast at hx; have := hgL.trans h; omega
  have ey : E (1 - c) = F 0 := by rw [W.left, evenE, e0]
  have e1 : E 1 = F 0 := by rw [oddE, ey]
  have all : ∀ x, F x = F 0 := fun x => by
    refine all_of_classes (g := 2) (by norm_num) (fun ρ h0 hρ x hx => ?_) x
    refine all_eq S.perF hL (c := c) (p := ρ)
      (T := fun x => x % L ≤ 2 ∨ L ∣ x - (1 - c) ∨ L ∣ x - (1 - c + 1))
      (Or.inl (by rw [Int.emod_eq_of_lt h0 (by have := S.three_le; omega)]; omega))
      (fun x _ hT => ?_) ?_
      (by rw [hg]; exact_mod_cast hx)
    · push Not at hT
      exact link x hT.1 hT.2.1 hT.2.2
    · intro t ht _
      by_cases h1 : L ∣ t - (1 - c)
      · rw [periodic_of_dvd S.perF (y := 1) (by convert h1 using 1; ring), f1]
      by_cases h2 : L ∣ t - (1 - c + 1)
      · rw [periodic_of_dvd S.perF (y := 2) (by convert h2 using 1; ring), f2]
      obtain ⟨h3, h4, h5⟩ := emod_facts hL t
      have h6 : t % L ≤ 2 := by tauto
      rw [← W.row t h1 h2, periodic_of_dvd S.perE h5]
      obtain h | h | h : t % L = 0 ∨ t % L = 1 ∨ t % L = 2 := by omega
      · rw [h, e0]
      · rw [h, e1]
      · rw [h, ← e12, e1]
  exact ⟨all x, S.all_right W all ey x⟩

/-- `c = 0` and `L` odd: a staircase of `L - 1` gaps, then one more gap at height `L - 1`. -/
theorem Ends.closed_full {M : ℤ → α} (S : Ends F M L (L - 1)) (hodd : L % 2 = 1)
    (left : M (L - 1) = M 0) (right : E (L - 1) = E 0)
    (row : ∀ j, 0 < j → j < L - 1 → M j = E j) (wrap : ∀ x, E x = F x) (x : ℤ) :
    F x = F 0 ∧ M x = F 0 ∧ E x = F 0 := by
  have h3 := S.three_le
  have two : ∀ j, 0 < j → j + 2 ≤ L - 1 → F j = F (j + 2) := fun j h0 h2 => by
    rw [← S.two j h0.le h2, row j h0 (by omega), wrap]
  have last : F (L - 1) = F 0 := by rw [← wrap, right, wrap]
  have odd : ∀ n : ℕ, (2 * n + 1 : ℤ) ≤ L - 1 → F (2 * n + 1) = F 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using S.one.symm
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [← ih (by omega), two (2 * n + 1) (by omega) (by omega)]
      congr 1
  have even : ∀ n : ℕ, (2 * n : ℤ) ≤ L - 1 → F (L - 1 - 2 * n) = F 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using last
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rcases eq_or_lt_of_le hn with h | h
      · congr 1; omega
      · rw [← ih (by omega), two _ (by omega) (by omega)]
        congr 1; ring
  have all : ∀ x, F x = F 0 := by
    refine all_of_classes (g := L) (by omega) fun ρ h0 hρ x hx => ?_
    rw [periodic_of_dvd S.perF hx]
    rcases Int.emod_two_eq_zero_or_one ρ with h | h
    · have := even ((L - 1 - ρ) / 2).toNat
      rw [Int.toNat_of_nonneg (by omega),
        show L - 1 - 2 * ((L - 1 - ρ) / 2) = ρ by omega] at this
      exact this (by omega)
    · have := odd (ρ / 2).toNat
      rw [Int.toNat_of_nonneg (by omega), show 2 * (ρ / 2) + 1 = ρ by omega] at this
      exact this (by omega)
  have m0 : M 0 = F 0 := by rw [S.two 0 le_rfl (by omega), all]
  refine ⟨all x, ?_, by rw [wrap, all]⟩
  refine all_of_classes (g := L) (by omega) (fun ρ h0 hρ x hx => ?_) x
  rw [periodic_of_dvd S.perE hx]
  rcases eq_or_lt_of_le h0 with rfl | h
  · exact m0
  rcases eq_or_lt_of_le (show ρ ≤ L - 1 by omega) with rfl | h'
  · rw [left, m0]
  · rw [row _ h h', wrap, all]

/-- Once the two end columns are one piece, so is everything between them. -/
theorem Stair.all {r k : ℕ} (S : Stair f L r k) (hf : ∀ i j, f i (j + L) = f i j)
    (h : ∀ x, f 0 x = f 0 0 ∧ f (2 * r + k) x = f 0 0) :
    ∀ i ≤ 2 * r + k, ∀ j, f i j = f 0 0 := by
  intro i hi j
  obtain ⟨h1, h2, h3⟩ := emod_facts (L := L) (by have := S.three_le; omega) j
  obtain ⟨j', -, -, h4 | h4⟩ := S.ends_all i hi _ h1 h2
  · rw [periodic_of_dvd (hf i) h3, h4, (h j').1]
  · rw [periodic_of_dvd (hf i) h3, h4, (h j').2]

theorem Strip.congr {H : ℕ} {w w' : ℕ → ℤ} (S : Strip f L H w) (h : ∀ i < H, w i = w' i) :
    Strip f L H w' where
  row i hi := by rw [← h i hi]; exact S.row i hi
  left i hi := by rw [← h i hi]; exact S.left i hi
  right i hi := by rw [← h i hi]; exact S.right i hi

theorem word_step (r i : ℕ) : word r (i + 1) - word r i = 1 ∨ word r (i + 1) - word r i = -1 := by
  simp only [word]; split_ifs <;> omega

theorem not_dvd_word_step (hL : 3 ≤ L) (r i : ℕ) : ¬ L ∣ word r (i + 1) - word r i := by
  intro h
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by have := word_step r i; omega,
    by have := word_step r i; omega⟩)
  have := word_step r i
  omega

end closing

/-! ### The other colour: columns cut in at most two places -/

section columns

variable {g : ℤ → α}

/-- A run of kept edges. -/
theorem run_eq (n : ℕ) {p : ℤ} (h : ∀ m : ℕ, m < n → g (p + m) = g (p + m + 1)) :
    ∀ m : ℕ, m ≤ n → g (p + m) = g p := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih (by omega), h m (by omega)]
    congr 1; push_cast; ring

/-- A column of period `L` cut above `p` and above `e`: every place is joined
to `p + 1` or to `e + 1`. -/
theorem column_arc (hL : 0 < L) {p e : ℤ} (hg : ∀ j, g (j + L) = g j)
    (h : ∀ j, ¬ L ∣ j - p → ¬ L ∣ j - e → g j = g (j + 1)) :
    ∀ x, g x = g (p + 1) ∨ g x = g (e + 1) := by
  intro x
  obtain ⟨h1, h2, h3⟩ := emod_facts hL (x - (p + 1))
  have key : ∀ n : ℕ, g (p + 1 + n) = g (p + 1) ∨ g (p + 1 + n) = g (e + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : p + 1 + ((n + 1 : ℕ) : ℤ) = p + 1 + n + 1 := by push_cast; ring
      rw [e1]
      by_cases hp : L ∣ p + 1 + n - p
      · exact Or.inl (periodic_of_dvd hg (by convert hp using 1; ring))
      by_cases he : L ∣ p + 1 + n - e
      · exact Or.inr (periodic_of_dvd hg (by convert he using 1; ring))
      rwa [← h _ hp he]
  have := key ((x - (p + 1)) % L).toNat
  rw [Int.toNat_of_nonneg h1] at this
  rwa [periodic_of_dvd hg (y := x) (by rw [← Int.dvd_neg]; convert h3 using 1; ring)] at this

/-- With two different cuts, the arc after `p` ends at `e`. -/
theorem column_end (hL : 0 < L) {p e : ℤ} (hg : ∀ j, g (j + L) = g j) (hpe : ¬ L ∣ e - p)
    (h : ∀ j, ¬ L ∣ j - p → ¬ L ∣ j - e → g j = g (j + 1)) : g (p + 1) = g e := by
  obtain ⟨h1, h2, h3⟩ := emod_facts hL (e - p)
  have h0 : (e - p) % L ≠ 0 := fun h0 => hpe (Int.dvd_of_emod_eq_zero h0)
  have hn : (((e - p) % L - 1).toNat : ℤ) = (e - p) % L - 1 := Int.toNat_of_nonneg (by omega)
  have := run_eq (g := g) (p := p + 1) ((e - p) % L - 1).toNat (fun m hm => h _ ?_ ?_) _ le_rfl
  · rw [← this, hn]
    refine periodic_of_dvd hg ?_
    rw [← Int.dvd_neg]; convert h3 using 1; ring
  · intro hd
    have := Int.eq_zero_of_abs_lt_dvd (by convert hd using 1) (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · intro hd
    have h4 := Int.dvd_add hd h3
    have := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
    omega

end columns

/-- The relations of the other colour: column `i` is cut above `w i` and above `w (i - 1)`, and
the cut ends are joined to the next column. -/
structure Columns (f : ℕ → ℤ → α) (L : ℤ) (H : ℕ) (w : ℕ → ℤ) : Prop where
  per : ∀ i j, f i (j + L) = f i j
  col : ∀ i, i + 1 ≤ H → ∀ j, ¬ L ∣ j - w i → ¬ L ∣ j - w (i + 1) → f (i + 1) j = f (i + 1) (j + 1)
  low : ∀ i < H, f i (w i) = f (i + 1) (w i)
  high : ∀ i < H, f i (w i + 1) = f (i + 1) (w i + 1)

/-- No switch on the wrap: the first column is whole, then each column hangs from the last. -/
theorem Columns.all {H : ℕ} {w : ℕ → ℤ} (C : Columns f L H w) (hL : 0 < L)
    (h0 : ∀ j, ¬ L ∣ j - w 0 → f 0 j = f 0 (j + 1))
    (hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i) : ∀ i ≤ H, ∀ j, f i j = f 0 0 := by
  have base : ∀ j, f 0 j = f 0 0 := by
    have : ∀ x, f 0 x = f 0 (w 0 + 1) := fun x => by
      simpa using column_arc (g := f 0) (p := w 0) (e := w 0) hL (C.per 0) (fun j h _ => h0 j h) x
    intro j; rw [this, ← this 0]
  intro i hi
  induction i with
  | zero => exact base
  | succ i ih =>
    have ih := ih (by omega)
    have h1 : f (i + 1) (w i) = f 0 0 := by rw [← C.low i hi, ih]
    have h2 : f (i + 1) (w i + 1) = f 0 0 := by rw [← C.high i hi, ih]
    have h3 := column_end (g := f (i + 1)) (p := w (i + 1)) (e := w i) hL (C.per _)
      (fun h => hw i hi (by rw [← Int.dvd_neg]; convert h using 1; ring))
      (fun j h h' => C.col i hi j h' h)
    intro j
    rcases column_arc (g := f (i + 1)) (p := w i) (e := w (i + 1)) hL (C.per _) (C.col i hi) j
      with h | h
    · rw [h, h2]
    · rw [h, h3, h1]

/-- One switch on the wrap, joining height `w H` of the last column to height `q` of the first:
the two halves change places at each column, so an even number of columns closes one cycle. -/
theorem Columns.all_wrap {H : ℕ} {w : ℕ → ℤ} (C : Columns f L H w) (hL : 0 < L) {q : ℤ}
    (h0 : ∀ j, ¬ L ∣ j - w 0 → ¬ L ∣ j - q → f 0 j = f 0 (j + 1))
    (hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i) (hq : ¬ L ∣ w 0 - q) (hH : H % 2 = 0)
    (hlow : f H (w H) = f 0 q) : ∀ i ≤ H, ∀ j, f i j = f 0 0 := by
  have swap : ∀ i < H, f (i + 1) (w (i + 1)) = f i (w i + 1) ∧
      f (i + 1) (w (i + 1) + 1) = f i (w i) := by
    intro i hi
    have h1 := column_end (g := f (i + 1)) (p := w i) (e := w (i + 1)) hL (C.per _) (hw i hi)
      (C.col i hi)
    have h2 := column_end (g := f (i + 1)) (p := w (i + 1)) (e := w i) hL (C.per _)
      (fun h => hw i hi (by rw [← Int.dvd_neg]; convert h using 1; ring))
      (fun j h h' => C.col i hi j h' h)
    exact ⟨by rw [← h1, C.high i hi], by rw [h2, C.low i hi]⟩
  have two : ∀ n : ℕ, 2 * n ≤ H → f (2 * n) (w (2 * n)) = f 0 (w 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, (swap (2 * n + 1) (by omega)).1,
        (swap (2 * n) (by omega)).2, ih (by omega)]
  have hab : f 0 (w 0) = f 0 (w 0 + 1) := by
    have h1 := two (H / 2) (by omega)
    rw [show 2 * (H / 2) = H by omega] at h1
    rw [← h1, hlow]
    exact (column_end (g := f 0) hL (C.per 0)
      (fun h => hq (by rw [← Int.dvd_neg]; convert h using 1; ring)) h0).symm
  have hq' : f 0 (q + 1) = f 0 (w 0) :=
    column_end (g := f 0) hL (C.per 0) hq fun j h h' => h0 j h' h
  have base : ∀ j, f 0 j = f 0 0 := by
    have : ∀ x, f 0 x = f 0 (w 0) := fun x => by
      rcases column_arc (g := f 0) hL (C.per 0) h0 x with h | h
      · rw [h, hab]
      · rw [h, hq']
    intro j; rw [this, ← this 0]
  have both : ∀ i ≤ H, f i (w i) = f 0 0 ∧ f i (w i + 1) = f 0 0 := by
    intro i hi
    induction i with
    | zero => exact ⟨base _, base _⟩
    | succ i ih =>
      have ih := ih (by omega)
      exact ⟨by rw [(swap i hi).1, ih.2], by rw [(swap i hi).2, ih.1]⟩
  intro i hi j
  rcases i with - | i
  · exact base j
  rcases column_arc (g := f (i + 1)) (p := w i) (e := w (i + 1)) hL (C.per _) (C.col i hi) j
    with h | h
  · rw [h, ← C.high i hi, (both i (by omega)).2]
  · rw [h, (both _ hi).2]

end SwitchedTorus
