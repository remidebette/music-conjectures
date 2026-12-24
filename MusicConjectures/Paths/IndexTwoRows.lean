module

public import Mathlib.Tactic.LinearCombination
public import MusicConjectures.Paths.IndexTwoColumns

/-!
# A step of index two: the tour across the columns

As in `IndexTwoColumns.lean`, but now the columns are the tours of the step `a` that stays in one
tour of `s`, and `b` leads from one tour of `s` to the other. The number `d` of tours of `b` is odd,
and there are more columns than that. One switch is made in each gap, none on the wrap; all edges of
the step `b` on the wrap are kept. We follow the tour that has most edges of the step `b`.

* `turn_up`, `turn_down`: how it goes on from one gap to the next.
* `rows_inv`: up to the last gaps, each edge is passed like an edge of the first gap.
* `wrap_all`: on the wrap, all edges at heights that `d` does not divide are passed the same way.
* `exists_dir_rows`: the edge and its image under `s`. `exists_dir_three`: columns of 3 places.
* `hasCross_of_one`: all cases with one step of each kind, but 12 elements.
-/

@[expose] public section

namespace IndexTwo

open SimpleGraph SwitchedTorus ColourSwitch TourDirection ColumnTours

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A} {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}
  {f : ℕ → A} {N : ℕ}

/-- The edge of the step `b` in the gap after the column `i` is passed forwards. -/
def Fwd (a b : A) (f : ℕ → A) (N : ℕ) (i : ℕ) (y : ℤ) : Prop :=
  Dir f N (place a b i y) (place a b (i + 1) y)

section
variable (G : Grid a b L H c)
include G

theorem fwd_congr {i : ℕ} {y y' : ℤ} (h : L ∣ y - y') : Fwd a b f N i y ↔ Fwd a b f N i y' := by
  unfold Fwd; rw [place_congr G h, place_congr G h]

theorem across_ne (hH : 2 ≤ H) {i : ℕ} (hi : i + 1 ≤ H) (y y' : ℤ) :
    place a b i y ≠ place a b (i + 1 + 1) y' := by
  rcases hi.lt_or_eq with h | h
  · exact place_ne_col G (by omega) (by omega) (by omega) _ _
  · rw [h, place_succ G]
    exact place_ne_col G (by omega) (by omega) (by omega) _ _

variable (st : Steps a b)
include st

/-- The edges of the step `b` that are kept, with a switch in each gap and none on the wrap. -/
theorem adj_across {i : ℕ} (hi : i ≤ H) {y : ℤ} (h1 : i < H → ¬ L ∣ y - w i)
    (h2 : i < H → ¬ L ∣ y - (w i + 1)) :
    (switched b a (Grid.corners a b H w)).Adj (place a b i y) (place a b (i + 1) y) := by
  rw [← Grid.place_add_right]
  refine adj_left st.symm ?_ ?_
  · rw [G.mem_corners (Nat.le_succ H) hi]; exact fun h => h1 h.1 h.2
  · rw [Grid.place_sub_left, G.mem_corners (Nat.le_succ H) hi]
    exact fun h => h2 h.1 (by convert h.2 using 1; ring)

theorem adj_turn {i : ℕ} (hi : i + 1 ≤ H) {y : ℤ}
    (h : (i + 1 < H ∧ L ∣ y - w (i + 1)) ∨ L ∣ y - w i) :
    (switched b a (Grid.corners a b H w)).Adj (place a b (i + 1) y)
      (place a b (i + 1) (y + 1)) := by
  rw [← Grid.place_add_left]
  refine adj_right st.symm ?_
  rw [Grid.place_sub_right, G.mem_corners (Nat.le_succ H) hi,
    G.mem_corners (Nat.le_succ H) (by omega)]
  exact h.imp id fun h => ⟨by omega, h⟩

variable (R : IsRun (switched b a (Grid.corners a b H w)) f N) (hH : 2 ≤ H)
include R hH

theorem straight {i : ℕ} (hi : i + 1 ≤ H) {y : ℤ} (h1 : ¬ L ∣ y - w i) (h2 : ¬ L ∣ y - (w i + 1))
    (h3 : i + 1 < H → ¬ L ∣ y - w (i + 1)) (h4 : i + 1 < H → ¬ L ∣ y - (w (i + 1) + 1)) :
    Fwd a b f N (i + 1) y ↔ Fwd a b f N i y :=
  (R.through (adj_across G st (by omega) (fun _ => h1) fun _ => h2) (adj_across G st hi h3 h4)
    (across_ne G hH hi _ _)).symm

omit hH in
theorem turn_up {i : ℕ} (hi : i + 1 < H) (hw : w (i + 1) = w i + 1) :
    Fwd a b f N (i + 1) (w i) ↔ Fwd a b f N i (w i + 1 + 1) := by
  have hL := G.three_le
  have e1 := adj_across (w := w) G st (i := i) (by omega) (y := w i + 1 + 1)
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
  have e2 := (adj_turn (w := w) G st hi.le (y := w i + 1) (Or.inl ⟨hi, by simp [hw]⟩)).symm
  have e3 := (adj_turn (w := w) G st hi.le (y := w i) (Or.inr (by simp))).symm
  have e4 := adj_across (w := w) G st (i := i + 1) hi.le (y := w i)
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
  exact ((R.through e1 e2 (place_ne_col G (by omega) hi.le (by omega) _ _)).trans
    ((R.through e2 e3 (place_ne G hi.le (not_dvd_small (by omega) (by omega) (by omega)))).trans
      (R.through e3 e4 (by
        rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
        · exact place_ne_col G hi.le (by omega) (by omega) _ _
        · exact place_ne_col G hi.le h.le (by omega) _ _)))).symm

omit hH in
theorem turn_down {i : ℕ} (hi : i + 1 < H) (hw : w (i + 1) = w i - 1) :
    Fwd a b f N (i + 1) (w i + 1) ↔ Fwd a b f N i (w i - 1) := by
  have hL := G.three_le
  have e1 := adj_across (w := w) G st (i := i) (by omega) (y := w i - 1)
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
  have e2 := adj_turn (w := w) G st hi.le (y := w i - 1) (Or.inl ⟨hi, by simp [hw]⟩)
  rw [sub_add_cancel] at e2
  have e3 := adj_turn (w := w) G st hi.le (y := w i) (Or.inr (by simp))
  have e4 := adj_across (w := w) G st (i := i + 1) hi.le (y := w i + 1)
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
    (fun _ => not_dvd_small (by omega) (by omega) (by omega))
  exact ((R.through e1 e2 (place_ne_col G (by omega) hi.le (by omega) _ _)).trans
    ((R.through e2 e3 (place_ne G hi.le (not_dvd_small (by omega) (by omega) (by omega)))).trans
      (R.through e3 e4 (place_ne_col G hi.le (Nat.succ_le_of_lt hi) (by omega) _ _)))).symm

end

section rows
variable {d z h : ℕ} (G : Grid a b L (h + 2) c) (st : Steps a b)
  (R : IsRun (switched b a (Grid.corners a b (h + 2) (word z))) f N) (hz : h + 2 = 2 * z + d)
  (hd : 3 ≤ d) (hdL : (d : ℤ) ≤ L)
include G st R hz hd hdL

omit G st R hdL in
theorem word_range {i : ℕ} (hi : i ≤ h) : 0 ≤ word z i ∧ word z i ≤ d - 2 := by
  simp only [word]; split_ifs <;> omega

theorem rows_inv (i : ℕ) (hi : i ≤ h) (y : ℤ) (y0 : 0 ≤ y) (yL : y < L) :
    (y < word z i → (Fwd a b f N i y ↔ Fwd a b f N 0 (y + 2))) ∧
      (word z i + 1 < y → (Fwd a b f N i y ↔ Fwd a b f N 0 y)) := by
  induction i generalizing y with
  | zero =>
    refine ⟨fun h1 => ?_, fun _ => Iff.rfl⟩
    have : word z 0 = 0 := by simp only [word]; split_ifs <;> omega
    omega
  | succ i ih =>
    have ih := ih (by omega)
    have r0 := word_range (z := z) hz hd (show i ≤ h by omega)
    have r1 := word_range (z := z) hz hd hi
    have str : y ≠ word z i → y ≠ word z i + 1 → y ≠ word z (i + 1) → y ≠ word z (i + 1) + 1 →
        (Fwd a b f N (i + 1) y ↔ Fwd a b f N i y) := fun h1 h2 h3 h4 =>
      straight G st R (by omega) (by omega)
        (not_dvd_small (by omega) (by omega) (by omega))
        (not_dvd_small (by omega) (by omega) (by omega))
        (fun _ => not_dvd_small (by omega) (by omega) (by omega))
        (fun _ => not_dvd_small (by omega) (by omega) (by omega))
    rcases word_step z i with hw | hw
    · refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · by_cases h2 : y = word z i
        · have := turn_up G st R (i := i) (by omega) (by omega)
          rw [h2, this, add_assoc]
          exact (ih _ (by omega) (by omega)).2 (by omega)
        · rw [str h2 (by omega) (by omega) (by omega)]
          exact (ih y y0 yL).1 (by omega)
      · rw [str (by omega) (by omega) (by omega) (by omega)]
        exact (ih y y0 yL).2 (by omega)
    · refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · rw [str (by omega) (by omega) (by omega) (by omega)]
        exact (ih y y0 yL).1 (by omega)
      · by_cases h2 : y = word z i + 1
        · have := turn_down G st R (i := i) (by omega) (by omega)
          rw [h2, this, show word z i + 1 = word z i - 1 + 2 by ring]
          exact (ih _ (by omega) (by omega)).1 (by omega)
        · rw [str (by omega) h2 (by omega) (by omega)]
          exact (ih y y0 yL).2 (by omega)

omit hd hdL in
/-- From the wrap to the first gap. -/
theorem wrap_first {y : ℤ} (h0 : ¬ L ∣ y) (h1 : ¬ L ∣ y - 1) :
    Fwd a b f N (h + 2) (y - c) ↔ Fwd a b f N 0 y := by
  have w0 : word z 0 = 0 := by simp only [word]; split_ifs <;> omega
  have e1 := adj_across (w := word z) G st (i := h + 2) le_rfl (y := y - c) (by omega) (by omega)
  have e2 := adj_across (w := word z) G st (i := 0) (by omega) (y := y)
    (fun _ => by rwa [w0, sub_zero]) (fun _ => by rwa [w0, zero_add])
  rw [place_succ G, sub_add_cancel] at e1
  have := R.through e1 e2 (place_ne_col G le_rfl (by omega) (by omega) _ _)
  unfold Fwd
  rwa [place_succ G, sub_add_cancel]

omit hdL in
/-- The last two columns. -/
theorem wrap_last {y : ℤ} (h1 : ¬ L ∣ y - (d - 1 : ℤ)) (h2 : ¬ L ∣ y - d) :
    (¬ L ∣ y - (d - 2 : ℤ) → (Fwd a b f N (h + 2) y ↔ Fwd a b f N h y)) ∧
      (y = d - 2 → (Fwd a b f N (h + 2) y ↔ Fwd a b f N h d)) := by
  have w0 : word z h = d - 2 := by simp only [word]; split_ifs <;> omega
  have w1 : word z (h + 1) = d - 1 := by simp only [word]; split_ifs <;> omega
  have e : Fwd a b f N (h + 1 + 1) y ↔ Fwd a b f N (h + 1) y :=
    straight G st R (by omega) (i := h + 1) le_rfl (by rwa [w1])
      (by rwa [w1, sub_add_cancel]) (by omega) (by omega)
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rw [e]
    refine straight G st R (by omega) (i := h) (by omega) (by rwa [w0]) ?_ (fun _ => by rwa [w1])
      (fun _ => by rwa [w1, sub_add_cancel])
    rwa [w0, show (d : ℤ) - 2 + 1 = d - 1 by ring]
  · rw [e]
    have := turn_up G st R (i := h) (by omega) (by rw [w0, w1]; ring)
    rw [w0, show (d : ℤ) - 2 + 1 + 1 = d by ring] at this
    rw [h3]; exact this

variable (hg : Int.gcd c L = d) (hd2 : d % 2 = 1)
include hg

omit hd2 in
/-- On the wrap, going on by `c`, but for the first heights. -/
theorem wrap_link {x : ℤ} (hx : (d : ℤ) < x % L) :
    Fwd a b f N (h + 2) (x - c) ↔ Fwd a b f N (h + 2) (x + c - c) := by
  have hL := G.three_le
  obtain ⟨m0, m1, m2⟩ := emod_facts (L := L) (by omega) x
  have w0 : word z h = d - 2 := by simp only [word]; split_ifs <;> omega
  rw [fwd_congr G (y := x - c) (y' := x % L - c) (by convert m2 using 1; ring),
    fwd_congr G (y := x + c - c) (y' := x % L) (by convert m2 using 1; ring),
    wrap_first G st R hz (not_dvd_small (by omega) (by omega) (by omega))
      (not_dvd_small (by omega) (by omega) (by omega)),
    (wrap_last G st R hz hd (not_dvd_small (by omega) (by omega) (by omega))
      (not_dvd_small (by omega) (by omega) (by omega))).1
      (not_dvd_small (by omega) (by omega) (by omega)),
    (rows_inv G st R hz hd hdL h le_rfl _ m0 m1).2 (by omega)]

include hd2

/-- **On the wrap**, all edges at heights that `d` does not divide are passed the same way. -/
theorem wrap_all {y : ℤ} (hy : ¬ (d : ℤ) ∣ y) :
    Fwd a b f N (h + 2) (y - c) ↔ Fwd a b f N (h + 2) (1 - c) := by
  have hL := G.three_le
  have dL : (d : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
  have dc : (d : ℤ) ∣ c := hg ▸ Int.gcd_dvd_left ..
  have w0 : word z h = d - 2 := by simp only [word]; split_ifs <;> omega
  have big : (d : ℤ) = L ∨ 2 * (d : ℤ) ≤ L := by
    rcases hdL.lt_or_eq with h1 | h1
    · have := Int.le_of_dvd (by omega) (Int.dvd_sub dL (dvd_refl (d : ℤ)))
      right; omega
    · exact Or.inl h1
  -- a residue class is passed the same way
  have cls : ∀ ρ : ℤ, 0 < ρ → ρ < d → ∀ x : ℤ, (d : ℤ) ∣ x - ρ →
      (Fwd a b f N (h + 2) (x - c) ↔ Fwd a b f N (h + 2) (ρ - c)) := by
    intro ρ h0 h1 x hx
    refine iff_of_eq (class_eq (F := fun y => Fwd a b f N (h + 2) (y - c)) (c := c) (L := L)
      (fun j => propext (fwd_congr G (by ring_nf; exact dvd_refl L))) (by omega)
      (fun x h2 h3 => propext (wrap_link G st R hz hd hdL hg ?_)) (by rwa [hg]))
    rw [hg] at h2
    obtain ⟨m0, m1, m2⟩ := emod_facts (L := L) (by omega) x
    have h4 : (d : ℤ) ∣ x % L - ρ := by
      have := Int.dvd_sub h2 (dL.trans m2); convert this using 1; ring
    by_contra h5
    have h6 : x % L - ρ = 0 := Int.eq_zero_of_abs_lt_dvd (m := (d : ℤ)) h4
      (abs_lt.2 ⟨by omega, by omega⟩)
    exact h3 (by rwa [show ρ = x % L by omega])
  -- from a height to the second next
  have two : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ d - 3 → (ρ = 0 → 2 * (d : ℤ) ≤ L) →
      (Fwd a b f N (h + 2) ρ ↔ Fwd a b f N (h + 2) (ρ + 2 - c)) := by
    intro ρ h0 h1 h2
    have h3 : ¬ L ∣ ρ - d := by
      rcases big with h | h
      · by_cases h4 : ρ = 0
        · have := h2 h4; omega
        · exact not_dvd_small (by omega) (by omega) (by omega)
      · exact not_dvd_small (by omega) (by omega) (by omega)
    rw [(wrap_last G st R hz hd (not_dvd_small (by omega) (by omega) (by omega)) h3).1
      (not_dvd_small (by omega) (by omega) (by omega)),
      (rows_inv G st R hz hd hdL h le_rfl _ h0 (by omega)).1 (by omega),
      wrap_first G st R hz (not_dvd_small (by omega) (by omega) (by omega))
      (not_dvd_small (by omega) (by omega) (by omega))]
  have shift : ∀ ρ : ℤ, 0 < ρ → ρ < d →
      (Fwd a b f N (h + 2) ρ ↔ Fwd a b f N (h + 2) (ρ - c)) := fun ρ h0 h1 => by
    have := cls ρ h0 h1 (ρ + c) (by simpa using dc)
    rwa [add_sub_cancel_right] at this
  have two' : ∀ ρ : ℤ, 0 < ρ → ρ ≤ d - 3 →
      (Fwd a b f N (h + 2) (ρ - c) ↔ Fwd a b f N (h + 2) (ρ + 2 - c)) := fun ρ h0 h1 => by
    rw [← shift ρ h0 (by omega)]; exact two ρ h0.le h1 (by omega)
  -- odd heights and even heights
  have top : Fwd a b f N (h + 2) (d - 2 - c) ↔ Fwd a b f N (h + 2) (2 - c) := by
    rw [← shift _ (by omega) (by omega),
      (wrap_last G st R hz hd (not_dvd_small (by omega) (by omega) (by omega))
        (not_dvd_small (by omega) (by omega) (by omega))).2 rfl]
    rcases big with h1 | h1
    · rw [fwd_congr G (y' := 0) (by rw [h1, sub_zero]),
        (rows_inv G st R hz hd hdL h le_rfl 0 le_rfl (by omega)).1 (by omega), zero_add,
        wrap_first G st R hz (not_dvd_small (by omega) (by omega) (by omega))
          (not_dvd_small (by omega) (by omega) (by omega))]
    · rw [(rows_inv G st R hz hd hdL h le_rfl d (by omega) (by omega)).2 (by omega),
        ← wrap_first G st R hz (not_dvd_small (by omega) (by omega) (by omega))
          (not_dvd_small (by omega) (by omega) (by omega))]
      have start := two 0 le_rfl (by omega) fun _ => h1
      rw [zero_add] at start
      rw [← start]
      -- from `d` back to `c`, by steps `c`
      have ex : ∃ m : ℕ, L ∣ m * c - d := by
        have bz := Int.gcd_eq_gcd_ab c L
        rw [hg] at bz
        obtain ⟨u0, u1, u, hu⟩ := emod_facts (L := L) (by omega) (Int.gcdA c L)
        refine ⟨(Int.gcdA c L % L).toNat, -u * c - Int.gcdB c L, ?_⟩
        rw [Int.toNat_of_nonneg u0, bz]
        linear_combination -c * hu
      classical
      have hm := Nat.find_spec ex
      have hmin := fun j => Nat.find_min (H := ex) (m := j)
      set m := Nat.find ex
      have m0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h2 | h2
        · rw [h2] at hm
          exact absurd hm (not_dvd_small (by push_cast; omega) (by push_cast; omega)
            (by push_cast; omega))
        · exact h2
      have walk : ∀ j : ℕ, j < m →
          (Fwd a b f N (h + 2) (((j + 1 : ℕ) : ℤ) * c - c) ↔ Fwd a b f N (h + 2) 0) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          rw [← ih (by omega), show ((j + 1 + 1 : ℕ) : ℤ) * c - c = ((j + 1 : ℕ) : ℤ) * c + c - c by
            push_cast; ring]
          refine (wrap_link G st R hz hd hdL hg ?_).symm
          set x := ((j + 1 : ℕ) : ℤ) * c with hx
          obtain ⟨x0, x1, x2⟩ := emod_facts (L := L) (by omega) x
          have dx : (d : ℤ) ∣ x % L := by
            have := Int.dvd_sub (Dvd.dvd.mul_left dc ((j + 1 : ℕ) : ℤ)) (dL.trans x2)
            rwa [← hx, sub_sub_cancel] at this
          have n0 : x % L ≠ 0 := fun h0 => by
            rw [h0, sub_zero] at x2
            refine hmin (m - (j + 1)) (by omega) ?_
            have := Int.dvd_sub hm x2
            rw [hx] at this
            push_cast [show j + 1 ≤ m by omega] at this ⊢
            convert this using 1; ring
          have n1 : x % L ≠ d := fun h0 => hmin (j + 1) hj (by rwa [h0] at x2)
          have := Int.le_of_dvd (by omega) dx
          omega
      have := walk (m - 1) (by omega)
      rw [← this, show m - 1 + 1 = m by omega]
      refine fwd_congr G ?_
      rw [← Int.dvd_neg]; convert hm using 1; ring
  have odds : ∀ j : ℕ, 2 * j + 1 ≤ d - 2 →
      (Fwd a b f N (h + 2) (2 * j + 1 - c) ↔ Fwd a b f N (h + 2) (1 - c)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [← ih (by omega), two' (2 * j + 1) (by omega) (by omega)]
      push_cast; ring_nf
  have evens : ∀ j : ℕ, 2 * j + 2 ≤ d - 1 →
      (Fwd a b f N (h + 2) (2 * j + 2 - c) ↔ Fwd a b f N (h + 2) (2 - c)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [← ih (by omega), two' (2 * j + 2) (by omega) (by omega)]
      push_cast; ring_nf
  have mid := odds ((d - 3) / 2) (by omega)
  rw [show 2 * (((d - 3) / 2 : ℕ) : ℤ) + 1 = d - 2 by omega, top] at mid
  -- any height
  obtain ⟨y0, y1, y2⟩ := emod_facts (L := (d : ℤ)) (by omega) y
  have yn : y % d ≠ 0 := fun h => hy (Int.dvd_of_emod_eq_zero h)
  rw [cls (y % d) (by omega) y1 y y2]
  rcases Int.emod_two_eq_zero_or_one (y % d) with h1 | h1
  · have := evens ((y % d - 2) / 2).toNat (by omega)
    rw [show 2 * ((((y % d - 2) / 2).toNat : ℕ) : ℤ) + 2 = y % d by omega] at this
    exact this.trans mid
  · have := odds ((y % d - 1) / 2).toNat (by omega)
    rwa [show 2 * ((((y % d - 1) / 2).toNat : ℕ) : ℤ) + 1 = y % d by omega] at this

/-- The same in the gaps before the last two. -/
theorem rows_all {i : ℕ} (hi : i ≤ h) {y : ℤ} (hy : ¬ (d : ℤ) ∣ y) (h1 : ¬ L ∣ y - word z i)
    (h2 : ¬ L ∣ y - (word z i + 1)) :
    Fwd a b f N i y ↔ Fwd a b f N (h + 2) (1 - c) := by
  have hL := G.three_le
  have dL : (d : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
  obtain ⟨m0, m1, m2⟩ := emod_facts (L := L) (by omega) y
  have r := word_range (z := z) hz hd hi
  have hy' : ¬ (d : ℤ) ∣ y % L := fun h => hy (by
    have := Int.dvd_add h (dL.trans m2); rwa [add_sub_cancel] at this)
  have h0 : y % L ≠ 0 := fun h => hy' (h ▸ dvd_zero _)
  have n1 : y % L ≠ word z i := fun h => h1 (h ▸ m2)
  have n2 : y % L ≠ word z i + 1 := fun h => h2 (h ▸ m2)
  rw [fwd_congr G m2]
  rcases lt_or_ge (y % L) (word z i) with h3 | h3
  · rw [(rows_inv G st R hz hd hdL i hi _ m0 m1).1 h3,
      ← wrap_first G st R hz (not_dvd_small (by omega) (by omega) (by omega))
        (not_dvd_small (by omega) (by omega) (by omega))]
    exact wrap_all G st R hz hd hdL hg hd2 (not_dvd_small (by omega) (by omega) (by omega))
  · rw [(rows_inv G st R hz hd hdL i hi _ m0 m1).2 (by omega),
      ← wrap_first G st R hz (not_dvd_small (by omega) (by omega) (by omega))
        (not_dvd_small (by omega) (by omega) (by omega))]
    exact wrap_all G st R hz hd hdL hg hd2 hy'

/-- **More tours of `a` than of `b`**, but for columns of 3 places. -/
theorem exists_dir_rows {φ : A →+ ZMod 2} (hh : h % 2 = 1) (h5 : 5 ≤ L) (ha : φ a = 0)
    (hb : φ b = 1) (φs : φ s = 0) (hsa : s ∉ AddSubgroup.zmultiples a) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v := by
  have hL := G.three_le
  have dL : (d : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
  have dc : (d : ℤ) ∣ c := hg ▸ Int.gcd_dvd_left ..
  refine exists_dir_of_not_alt R hb fun alt => ?_
  obtain ⟨j, hj, k, rfl⟩ := G.surj s
  have j2 : j % 2 = 0 := by
    simp only [place, map_add, map_nsmul, map_zsmul, ha, hb, smul_zero, add_zero, nsmul_one] at φs
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff j 2).1 φs)
  have j0 : j ≠ 0 := by
    rintro rfl; exact hsa (by simp [place])
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i ≤ h := by omega
  have r := word_range (z := z) hz hd hi
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y : ℤ, ¬ (d : ℤ) ∣ y ∧ ¬ (d : ℤ) ∣ y - k ∧ ¬ L ∣ y - word z i ∧
      ¬ L ∣ y - (word z i + 1) := by
    obtain ⟨k0, k1, k2⟩ := emod_facts (L := (d : ℤ)) (by omega) k
    have red : ∀ y : ℤ, ¬ (d : ℤ) ∣ y - k % d → ¬ (d : ℤ) ∣ y - k := fun y h1 h2 => h1 (by
      have := Int.dvd_add h2 k2; convert this using 1; ring)
    rcases hdL.lt_or_eq with h1 | h1
    · have big : 2 * (d : ℤ) ≤ L := by
        have := Int.le_of_dvd (by omega) (Int.dvd_sub dL (dvd_refl (d : ℤ))); omega
      obtain ⟨ρ, p0, p1, p2⟩ : ∃ ρ : ℤ, 1 ≤ ρ ∧ ρ ≤ 2 ∧ ρ ≠ k % d := by
        by_cases h : k % d = 1
        · exact ⟨2, by omega, by omega, by omega⟩
        · exact ⟨1, by omega, by omega, by omega⟩
      by_cases h : ρ = word z i ∨ ρ = word z i + 1
      · refine ⟨ρ + d, ?_, red _ ?_, ?_, ?_⟩
        · rw [dvd_add_self_right]
          exact not_dvd_small (by omega) (by omega) (by omega)
        · rw [add_sub_right_comm, dvd_add_self_right]
          exact not_dvd_small (by omega) (by omega) (by omega)
        · exact not_dvd_small (by omega) (by omega) (by omega)
        · exact not_dvd_small (by omega) (by omega) (by omega)
      · exact ⟨ρ, not_dvd_small (by omega) (by omega) (by omega),
          red _ (not_dvd_small (by omega) (by omega) (by omega)),
          not_dvd_small (by omega) (by omega) (by omega),
          not_dvd_small (by omega) (by omega) (by omega)⟩
    · obtain ⟨y, p0, p1, p2, p3, p4⟩ : ∃ y : ℤ, 1 ≤ y ∧ y ≤ 4 ∧ y ≠ word z i ∧ y ≠ word z i + 1 ∧
          y ≠ k % d := by
        by_contra h
        push Not at h
        have a1 := h 1 (by omega) (by omega)
        have a2 := h 2 (by omega) (by omega)
        have a3 := h 3 (by omega) (by omega)
        have a4 := h 4 (by omega) (by omega)
        omega
      exact ⟨y, not_dvd_small (by omega) (by omega) (by omega),
          red _ (not_dvd_small (by omega) (by omega) (by omega)),
          not_dvd_small (by omega) (by omega) (by omega),
          not_dvd_small (by omega) (by omega) (by omega)⟩
  have e1 := wrap_all G st R hz hd hdL hg hd2 y2
  have e2 := rows_all G st R hz hd hdL hg hd2 hi y1 y3 y4
  have g1 := adj_across (w := word z) G st (i := h + 2) le_rfl (y := y - k - c) (by omega)
    (by omega)
  have g2 := adj_across (w := word z) G st (i := i) (by omega) (fun _ => y3) fun _ => y4
  have wr := place_succ G (y - c)
  have e : place a b (h + 2) (y - k - c) + place a b (i + 1) k = place a b i y := by
    rw [add_place, show h + 2 + (i + 1) = h + 2 + 1 + i by ring,
      show y - k - c + k = y - c + 0 by ring, ← add_place, wr, add_place]
    congr 1
    · omega
    · ring
  have := alt (place a b (h + 2) (y - k - c))
  rw [e, Grid.place_add_right, Grid.place_add_right] at this
  have := this g1 g2
  unfold Fwd at e1 e2
  tauto

end rows

/-- **Columns of 3 places.** The tour along the columns. -/
theorem exists_dir_three {φ : A →+ ZMod 2} {z : ℕ} (G : Grid a b 3 (2 * z + 3) c)
    (st : Steps a b) (R : IsRun (switched a b (Grid.corners a b (2 * z + 3) (word z))) f N)
    (hc : 3 ∣ c) (ha : φ a = 0) (hb : φ b = 1) (φs : φ s = 0)
    (hsa : s ∉ AddSubgroup.zmultiples a) (hsb : s ∉ AddSubgroup.zmultiples b) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v := by
  have we : ∀ m ≤ z, word z (2 * m) = 0 := fun m hm => by
    simp only [word]; split_ifs <;> omega
  have wo : ∀ m ≤ z, word z (2 * m + 1) = 1 := fun m hm => by
    simp only [word]; split_ifs <;> omega
  have wt : word z (2 * z + 2) = 2 := by simp only [word]; split_ifs <;> omega
  have gap : ∀ {i : ℕ}, i < 2 * z + 3 → ∀ {y : ℤ}, 3 ∣ y - word z i ∨ 3 ∣ y - (word z i + 1) →
      (switched a b (Grid.corners a b (2 * z + 3) (word z))).Adj (place a b i y)
        (place a b (i + 1) y) := by
    intro i hi y h
    rw [← Grid.place_add_right]
    refine adj_right st ?_
    rw [Grid.place_sub_left, G.mem_corners (Nat.le_succ _) hi.le,
      G.mem_corners (Nat.le_succ _) hi.le]
    exact h.imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, by convert h using 1; ring⟩
  have col : ∀ {i : ℕ}, i + 1 < 2 * z + 3 → ∀ {y : ℤ}, ¬ 3 ∣ y - word z (i + 1) →
      ¬ 3 ∣ y - word z i → (switched a b (Grid.corners a b (2 * z + 3) (word z))).Adj
        (place a b (i + 1) y) (place a b (i + 1) (y + 1)) := by
    intro i hi y h1 h2
    rw [← Grid.place_add_left]
    refine adj_left st ?_ ?_
    · rw [G.mem_corners (Nat.le_succ _) hi.le]; exact fun h => h1 h.2
    · rw [Grid.place_sub_right, G.mem_corners (Nat.le_succ _) (by omega)]; exact fun h => h2 h.2
  -- from an even gap to the next, below
  have half : ∀ m ≤ z, (Fwd a b f N (2 * m) 0 ↔ Fwd a b f N (2 * m + 1) (-1)) := by
    intro m hm
    have g1 := gap (i := 2 * m) (by omega) (y := 0) (by rw [we m hm]; norm_num)
    have g2 := (col (i := 2 * m) (by omega) (y := -1) (by rw [wo m hm]; norm_num)
      (by rw [we m hm]; norm_num)).symm
    have g3 := gap (i := 2 * m + 1) (by omega) (y := -1) (by rw [wo m hm]; norm_num)
    exact (R.through g1 g2 (place_ne_col G (by omega) (by omega) (by omega) _ _)).trans
      (R.through g2 g3 (place_ne_col G (by omega) (by omega) (by omega) _ _))
  have even : ∀ m ≤ z, (Fwd a b f N (2 * m) 0 ↔ Fwd a b f N 0 0) := by
    intro m
    induction m with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega), half m (by omega)]
      have g3 := gap (i := 2 * m + 1) (by omega) (y := -1) (by rw [wo m (by omega)]; norm_num)
      have w2 : word z (2 * m + 1 + 1) = 0 := we (m + 1) hm
      have g4 := col (i := 2 * m + 1) (by omega) (y := -1) (by rw [w2]; norm_num)
        (by rw [wo m (by omega)]; norm_num)
      have g5 := gap (i := 2 * m + 1 + 1) (by omega) (y := -1 + 1) (by rw [w2]; norm_num)
      exact ((R.through g3 g4 (place_ne_col G (by omega) (by omega) (by omega) _ _)).trans
        (R.through g4 g5 (place_ne_col G (by omega) (by omega) (by omega) _ _))).symm
  have last : Fwd a b f N (2 * z + 2) (-1) ↔ Fwd a b f N 0 0 := by
    rw [← even z le_rfl, half z le_rfl]
    have g3 := gap (i := 2 * z + 1) (by omega) (y := -1) (by rw [wo z le_rfl]; norm_num)
    have g4 := gap (i := 2 * z + 1 + 1) (by omega) (y := -1) (by rw [wt]; norm_num)
    exact (R.through g3 g4 (place_ne_col G (by omega) (by omega) (by omega) _ _)).symm
  refine exists_dir_of_not_alt R hb fun alt => ?_
  obtain ⟨j, hj, k, rfl⟩ := G.surj s
  have j2 : j % 2 = 0 := by
    simp only [place, map_add, map_nsmul, map_zsmul, ha, hb, smul_zero, add_zero, nsmul_one] at φs
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff j 2).1 φs)
  have j0 : j ≠ 0 := by
    rintro rfl; exact hsa (by simp [place])
  have k3 : ¬ (3 : ℤ) ∣ k := by
    rintro ⟨t, rfl⟩
    refine hsb ?_
    rw [place, mul_comm, mul_smul, G.period, smul_zero, add_zero]
    exact AddSubgroup.nsmul_mem_zmultiples _ _
  have low := fun {i : ℕ} (hi : i < 2 * z + 2) (h2 : i % 2 = 0) =>
    gap (i := i) (by omega) (y := 0) (by
      rw [show i = 2 * (i / 2) by omega, we _ (by omega)]; norm_num)
  have low' := fun {i : ℕ} (hi : i < 2 * z + 2) (h2 : i % 2 = 0) => even (i / 2) (by omega)
  have g4 := gap (i := 2 * z + 2) (by omega) (y := -1) (by rw [wt]; norm_num)
  have hk : 3 ∣ k + 1 ∨ 3 ∣ k - 1 := by omega
  rcases hk with hk | hk
  · have e : place a b (2 * z + 2 - j) 0 + place a b j k = place a b (2 * z + 2) (-1) := by
      rw [add_place, show 2 * z + 2 - j + j = 2 * z + 2 by omega]
      exact place_congr G (by convert hk using 1; ring)
    have := alt (place a b (2 * z + 2 - j) 0)
    rw [e, Grid.place_add_right, Grid.place_add_right] at this
    have h1 := this (low (by omega) (by omega)) g4
    have h2 := low' (i := 2 * z + 2 - j) (by omega) (by omega)
    rw [show 2 * ((2 * z + 2 - j) / 2) = 2 * z + 2 - j by omega] at h2
    unfold Fwd at h2 last
    tauto
  · have e : place a b (2 * z + 2) (-1) + place a b j k = place a b (j - 2 + 1 + 1 - 2) 0 := by
      have wr := place_succ G (-1 + k)
      rw [add_place, show 2 * z + 2 + j = 2 * z + 3 + 1 + (j - 2) by omega,
        show (-1 + k : ℤ) = -1 + k + 0 by ring, ← add_place, wr, add_place,
        show 0 + (j - 2) = j - 2 + 1 + 1 - 2 by omega]
      exact place_congr G (by omega)
    rw [show j - 2 + 1 + 1 - 2 = j - 2 by omega] at e
    have := alt (place a b (2 * z + 2) (-1))
    rw [e, Grid.place_add_right, Grid.place_add_right] at this
    have h1 := this g4 (low (by omega) (by omega))
    have h2 := low' (i := j - 2) (by omega) (by omega)
    rw [show 2 * ((j - 2) / 2) = j - 2 by omega] at h2
    unfold Fwd at h2 last
    tauto

/-! ### All cases -/

/-- When a multiple of `b` is a multiple of `a`. -/
theorem col_dvd (G : Grid a b L H c) {k m : ℤ} (h : k • b = m • a) :
    ((H + 1 : ℕ) : ℤ) ∣ k ∧ L ∣ k / (H + 1 : ℕ) * c - m := by
  have hp : (0 : ℤ) < ((H + 1 : ℕ) : ℤ) := by omega
  have r0 := Int.emod_nonneg k hp.ne'
  have r1 := Int.emod_lt_of_pos k hp
  have e : place a b (k % (H + 1 : ℕ)).toNat (k / (H + 1 : ℕ) * c) = place a b 0 m := by
    simp only [place, zero_smul, zero_add]
    rw [← h, mul_smul, ← G.wrap, ← natCast_zsmul b, Int.toNat_of_nonneg r0,
      ← natCast_zsmul b (H + 1), smul_smul, ← add_smul]
    congr 1
    rw [mul_comm]; exact Int.emod_add_mul_ediv k _
  have := G.inj _ (by omega) _ (Nat.zero_le _) _ _ e
  exact ⟨Int.dvd_of_emod_eq_zero (by omega), this.2⟩

/-- In the grid along `a`, the greatest common divisor is the number of tours of `b`. -/
theorem gcd_eq_index {L' c' : ℤ} {H' : ℕ} (G : Grid a b L H c) (G' : Grid b a L' H' c') :
    Int.gcd c L = H' + 1 := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h := (col_dvd G (k := c') (m := ((H' + 1 : ℕ) : ℤ)) (by
      rw [natCast_zsmul]; exact G'.wrap.symm)).2
    have h1 : (Int.gcd c L : ℤ) ∣ c' / (H + 1 : ℕ) * c := Dvd.dvd.mul_left (Int.gcd_dvd_left ..) _
    have := Int.dvd_sub h1 ((Int.gcd_dvd_right c L).trans h)
    rw [sub_sub_cancel] at this
    exact Int.natCast_dvd_natCast.1 this
  · refine Int.natCast_dvd_natCast.1 (col_dvd G' (k := (Int.gcd c L : ℤ))
      (m := Int.gcdA c L * ((H + 1 : ℕ) : ℤ)) ?_).1
    rw [Int.gcd_eq_gcd_ab, add_smul, mul_comm c, mul_smul, mul_comm L, mul_smul, G.period,
      smul_zero, add_zero, ← G.wrap, mul_smul, natCast_zsmul]

/-- **One step of each kind.** The step `a` leads from one tour of `s` to the other, `b` does not,
and the number of tours of `a` is odd. -/
theorem hasCross_of_one [Finite A] {φ : A →+ ZMod 2} (st : Steps a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (ha : φ a = 1) (hb : φ b = 0) (φs : φ s = 0)
    (hs : ∀ x, φ x = 0 → x ∈ AddSubgroup.zmultiples s)
    (oa : Odd (AddSubgroup.zmultiples a).index) (o1 : (AddSubgroup.zmultiples a).index ≠ 1)
    (h12 : Nat.card A ≠ 12) : HasCross a b s φ := by
  obtain ⟨L, H, c, G, hI⟩ := exists_grid_index st hab
  obtain ⟨L', H', c', G', hI'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  have g := gcd_eq_index G G'
  have g' := gcd_eq_index G' G
  have hL := G.three_le
  rw [hI] at oa o1
  have H2 : H % 2 = 0 := by obtain ⟨k, hk⟩ := oa; omega
  have par : ∀ x : ℤ, φ (x • a) = 0 → x % 2 = 0 := fun x h => by
    rw [map_zsmul, ha, zsmul_one] at h
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 h)
  have L2 : L % 2 = 0 := par L (by rw [G.period, map_zero])
  have c2 : c % 2 = 0 := par c (by rw [← G.wrap, map_nsmul, hb, smul_zero])
  have g2 : Int.gcd c L % 2 = 0 := by
    have := Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero c2) (Int.dvd_of_emod_eq_zero L2)
    omega
  have gL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have gc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have gL' := Int.le_of_dvd (by omega) gL
  -- `s` is a multiple of neither step
  have hsa : s ∉ AddSubgroup.zmultiples a := fun h => by
    have : b ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.zmultiples_le_of_mem h (hs b hb)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have := (col_dvd G (k := 1) (m := m) (by rw [one_smul, hm])).1
    have := Int.le_of_dvd one_pos this
    omega
  have hsb : 2 < Int.gcd c L → s ∉ AddSubgroup.zmultiples b := fun h2 h => by
    have : a + a ∈ AddSubgroup.zmultiples b :=
      AddSubgroup.zmultiples_le_of_mem h (hs (a + a) (by rw [map_add, ha]; decide))
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have := (col_dvd G' (k := 2) (m := m) (by rw [two_smul, hm])).1
    have := Int.le_of_dvd two_pos this
    omega
  rcases Nat.lt_or_ge H (Int.gcd c L) with hgH | hgH
  · -- the columns along `b`
    have hL' := G'.three_le
    have good := G'.good_odd st.symm g'.symm (by omega) (by omega) (by omega)
    have dL : ((H + 1 : ℕ) : ℤ) ∣ L' := g' ▸ Int.gcd_dvd_right ..
    have dc : ((H + 1 : ℕ) : ℤ) ∣ c' := g' ▸ Int.gcd_dvd_left ..
    have dL' := Int.le_of_dvd (by omega) dL
    have hH3 : 3 ≤ H + 1 := by omega
    by_cases h3 : L' = 3
    · subst h3
      have hH : H = 2 := by omega
      subst hH
      obtain ⟨z, rfl⟩ : ∃ z, H' = 2 * z + 3 := ⟨(H' - 3) / 2, by omega⟩
      rw [show (2 * z + 3 - (2 + 1)) / 2 = z by omega] at good
      exact (hasCross_of_switched st.symm good.1 good.2.1 good.2.2 fun f N R =>
        exists_dir_three G' st.symm R (by exact_mod_cast dc) hb ha φs (hsb (by omega)) hsa).symm
    · have h5 : 5 ≤ L' := by
        have : L' ≠ 4 := fun h => by
          rw [h] at dL dL'
          have : H = 2 := by omega
          subst this
          norm_num at dL
        omega
      obtain ⟨h, rfl⟩ : ∃ h, H' = h + 2 := ⟨H' - 2, by omega⟩
      have R := fun f N (R : IsRun (switched a b (Grid.corners b a (h + 2)
        (word ((h + 2 - (H + 1)) / 2)))) f N) => exists_dir_rows (s := s) G' st.symm R (by omega)
          hH3 dL' g' (by omega) (by omega) h5 hb ha φs (hsb (by omega))
      exact hasCross_of_switched st good.1.symm good.2.2 good.2.1 R
  · -- the columns along `a`
    have idx : (H + 1) • s ∈ AddSubgroup.zmultiples a := by
      rw [← hI]; exact AddSubgroup.nsmul_index_mem _ _
    have H0 : 2 ≤ H := by omega
    have w0 : ∀ r, word r 0 = 0 := fun r => by simp only [word]; split_ifs <;> omega
    by_cases h2 : Int.gcd c L = 2
    · have hc0 : ¬ L ∣ c := fun h => by
        have : (Int.gcd c L : ℤ) = L := (Int.gcd_eq_right_iff_dvd (by omega)).2 h
        omega
      by_cases h6 : 6 ≤ L
      · have good := G.good_wrap_two st h2 H2 H0
        set w : ℕ → ℤ := fun i => if i = 2 * ((H - 2) / 2) + 2 then 1 - c
          else word ((H - 2) / 2) i with hw
        have wH : w H = 1 - c := by simp only [hw]; rw [ite_eq_left (by omega)]
        have wi : ∀ i < H, w i = word ((H - 2) / 2) i := fun i hi => by
          simp only [hw]; rw [ite_eq_right (by omega)]
        have wl : w (H - 1) = 1 := by
          rw [wi _ (by omega)]; simp only [word]; split_ifs <;> omega
        have near : ∀ i ≤ H, i ≠ H → w i - (if i = 0 then w H + c else w (i - 1)) = 1 ∨
            w i - (if i = 0 then w H + c else w (i - 1)) = -1 := by
          intro i hi h0
          split_ifs with h1
          · rw [h1, wi 0 (by omega), w0, wH]; right; ring
          · rw [wi i (by omega), wi _ (by omega)]
            have := word_step ((H - 2) / 2) (i - 1)
            rwa [show i - 1 + 1 = i by omega] at this
        refine hasCross_of_switched st good.1 good.2.1 good.2.2 fun f N R =>
          exists_dir_columns_wrap G st R h6 L2 H2 ha hsa idx H
            (fun i hi h0 => (near i hi h0).imp (fun h => by rw [h]; norm_num)
              fun h => by rw [h]; norm_num) fun i hi hL6 => ?_
        rw [hL6]
        by_cases h0 : i = H
        · rw [h0, ite_eq_right (by omega), wH, wl]; omega
        · have := near i hi h0; omega
      · have hL4 : L = 4 := by omega
        subst hL4
        have H4 : H ≠ 2 := fun h => h12 (by
          have e := AddSubgroup.card_mul_index (AddSubgroup.zmultiples a)
          have o : addOrderOf a ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero (by
            have := G.period; rwa [ofNat_zsmul] at this)
          have o' : (4 : ℤ) ∣ addOrderOf a := by
            have := (col_dvd G (k := 0) (m := addOrderOf a) (by
              rw [zero_smul, natCast_zsmul, addOrderOf_nsmul_eq_zero])).2
            simpa using this
          rw [← e, hI, h, Nat.card_zmultiples,
            Nat.dvd_antisymm o (Int.natCast_dvd_natCast.1 o')])
        obtain ⟨r, hr⟩ : ∃ r, H = 2 * r + 4 := ⟨(H - 4) / 2, by omega⟩
        have c4 : c % 4 = 2 := by omega
        have good := good_four G st hr c4
        refine hasCross_of_switched st good.1 good.2.1 good.2.2 fun f N R =>
          exists_dir_four_two (h := 2 * r) G st hr R c4 (by omega) (fun i hi => ?_) ?_ ?_ ?_ ha hb
            φs hs hsa
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [word]; split_ifs <;> omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), word_add]; rfl
        · rw [ite_eq_right (by omega), ite_eq_left rfl]
        · rw [ite_eq_left rfl]
    · have h4 : 4 ≤ Int.gcd c L := by
        have : Int.gcd c L ≠ 0 := by omega
        omega
      obtain ⟨e, he⟩ : ∃ e, e = Int.gcd c L := ⟨_, rfl⟩
      have good := G.good_wrap_even st he (by omega) (by omega) H2 (by omega)
      rw [← he] at h4 hgH g2 gL gc gL'
      by_cases h6 : 6 ≤ L
      · set w : ℕ → ℤ := fun i => if i = 2 * ((H + 2 - e) / 2) + (e - 2) then ((e - 2 : ℕ) : ℤ)
          else word ((H + 2 - e) / 2) i with hw
        have wH : w H = e - 2 := by simp only [hw]; rw [ite_eq_left (by omega)]; omega
        have wi : ∀ i < H, w i = word ((H + 2 - e) / 2) i := fun i hi => by
          simp only [hw]; rw [ite_eq_right (by omega)]
        have wl : w (H - 1) = e - 3 := by
          rw [wi _ (by omega)]; simp only [word]; split_ifs <;> omega
        have near : ∀ i ≤ H, i ≠ 0 → w i - (if i = 0 then w H + c else w (i - 1)) = 1 ∨
            w i - (if i = 0 then w H + c else w (i - 1)) = -1 := by
          intro i hi h0
          rw [ite_eq_right h0]
          by_cases h1 : i = H
          · rw [h1, wH, wl]; left; ring
          · rw [wi i (by omega), wi _ (by omega)]
            have := word_step ((H + 2 - e) / 2) (i - 1)
            rwa [show i - 1 + 1 = i by omega] at this
        refine hasCross_of_switched st good.1 good.2.1 good.2.2 fun f N R =>
          exists_dir_columns_wrap G st R h6 L2 H2 ha hsa idx 0
            (fun i hi h0 => (near i hi h0).imp (fun h => by rw [h]; norm_num)
              fun h => by rw [h]; norm_num) fun i hi hL6 => ?_
        rw [hL6]
        by_cases h0 : i = 0
        · have e6 : e = 6 := by
            rw [hL6] at gL gL'
            have : e = 4 ∨ e = 6 := by omega
            rcases this with h | h
            · rw [h] at gL; norm_num at gL
            · exact h
          rw [h0, ite_eq_left rfl, wH, wi 0 (by omega), w0]
          rw [e6] at gc ⊢
          omega
        · have := near i hi h0; omega
      · have hL4 : L = 4 := by omega
        subst hL4
        have e4 : e = 4 := by omega
        subst e4
        refine hasCross_of_switched st good.1 good.2.1 good.2.2 fun f N R =>
          exists_dir_four G st R (by exact_mod_cast gc) H2 H0 (fun i hi => ?_) ?_ ha hb φs hsa
            (hsb (by omega))
        · rw [ite_eq_right (by omega)]; simp only [word]; split_ifs <;> omega
        · rw [ite_eq_left (by omega)]; rfl

end IndexTwo
