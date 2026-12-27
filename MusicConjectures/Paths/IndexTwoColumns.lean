module

public import Mathlib.Tactic.Module
public import MusicConjectures.Paths.IndexTwo

/-!
# A step of index two: the tour along the columns

The step `s` alone makes two tours; of the two others, `a` leads from one to the other and `b` does
not. The group is laid out in columns, the tours of `a` (`FourNeighbours.lean`). Their number is
odd. One switch is made in each gap between two columns, and one on the wrap. Suppose `s` moved no
edge of a column to one that is passed the same way round. Then `s` turns the direction of each
column, and going on by `s` leads back to the first column after an odd number of columns: a
contradiction (`not_alt_of_runs`). This needs columns of 6 places or more. Columns of 4 places are
treated apart, in `exists_dir_four` and `exists_dir_four_two`.
-/

@[expose] public section

namespace IndexTwo

open SimpleGraph SwitchedTorus ColourSwitch TourDirection ColumnTours

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A} {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}

theorem not_dvd_small {x : ℤ} (h0 : x ≠ 0) (h1 : -L < x) (h2 : x < L) : ¬ L ∣ x := fun h =>
  h0 (Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩))

/-- The edges of the step `a`: passed upwards, or not. -/
def Up (a b : A) (f : ℕ → A) (N : ℕ) (i : ℕ) (y : ℤ) : Prop :=
  Dir f N (place a b i y) (place a b i (y + 1))

section
variable (G : Grid a b L H c)
include G

theorem place_congr {i : ℕ} {y y' : ℤ} (h : L ∣ y - y') : place a b i y = place a b i y' :=
  periodic_of_dvd (G.place_period i) h

theorem place_succ (y : ℤ) : place a b (H + 1) y = place a b 0 (y + c) := by
  rw [← Grid.place_add_right, G.place_wrap]

theorem place_ne {i : ℕ} (hi : i ≤ H) {y y' : ℤ} (h : ¬ L ∣ y - y') :
    place a b i y ≠ place a b i y' := fun h' => h (G.inj i hi i hi _ _ h').2

theorem place_ne_col {i i' : ℕ} (hi : i ≤ H) (hi' : i' ≤ H) (h : i ≠ i') (y y' : ℤ) :
    place a b i y ≠ place a b i' y' := fun h' => h (G.inj i hi i' hi' _ _ h').1

theorem up_congr {f : ℕ → A} {N i : ℕ} {y y' : ℤ} (h : L ∣ y - y') :
    Up a b f N i y ↔ Up a b f N i y' := by
  unfold Up
  rw [place_congr G h, place_congr G (show L ∣ y + 1 - (y' + 1) by convert h using 1; ring)]

end

omit [AddCommGroup A] in
theorem add_place [AddCommGroup A] {i j : ℕ} {y k : ℤ} :
    place a b i y + place a b j k = place a b (i + j) (y + k) := by
  simp only [place, add_smul]; abel

section edges
variable (G : Grid a b L H c) (st : Steps a b)
include G st

/-- The edges of a column that are kept, with a switch in each gap and on the wrap. -/
theorem adj_col {i : ℕ} (hi : i ≤ H) {y : ℤ} (h1 : ¬ L ∣ y - w i)
    (h2 : ¬ L ∣ y - if i = 0 then w H + c else w (i - 1)) :
    (switched a b (Grid.corners a b (H + 1) w)).Adj (place a b i y) (place a b i (y + 1)) := by
  rw [← Grid.place_add_left]
  refine adj_left st ?_ ?_
  · rw [G.mem_corners le_rfl hi]; exact fun h => h1 h.2
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [G.place_zero_sub, G.mem_corners le_rfl le_rfl]
      exact fun h => h2 (by rw [ite_eq_left rfl]; convert h.2 using 1; ring)
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Grid.place_sub_right, G.mem_corners le_rfl (by omega)]
      exact fun h => h2 (by simpa using h.2)

/-- The two edges of the step `b` in the gap after the column `i`. -/
theorem adj_gap {i : ℕ} (hi : i ≤ H) {y : ℤ} (h : L ∣ y - w i ∨ L ∣ y - (w i + 1)) :
    (switched a b (Grid.corners a b (H + 1) w)).Adj (place a b i y) (place a b (i + 1) y) := by
  rw [← Grid.place_add_right]
  refine adj_right st ?_
  rw [Grid.place_sub_left, G.mem_corners le_rfl hi, G.mem_corners le_rfl hi]
  exact h.imp (fun h => ⟨by omega, h⟩) fun h => ⟨by omega, by convert h using 1; ring⟩

variable {C : SimpleGraph A} {f : ℕ → A} {N : ℕ} (R : IsRun C f N)
include R

omit st in
theorem up_succ {i : ℕ} (hi : i ≤ H) {y : ℤ} (h1 : C.Adj (place a b i y) (place a b i (y + 1)))
    (h2 : C.Adj (place a b i (y + 1)) (place a b i (y + 1 + 1))) :
    Up a b f N i y ↔ Up a b f N i (y + 1) := by
  have := G.three_le
  exact R.through h1 h2 (place_ne G hi (not_dvd_small (by omega) (by omega) (by omega)))

omit G st R in
/-- If `s` turns every edge of the step `a`, written with places. -/
theorem alt_place (alt : ∀ x, C.Adj x (x + a) → C.Adj (x + s) (x + s + a) →
    (Dir f N (x + s) (x + s + a) ↔ ¬ Dir f N x (x + a))) {i i' : ℕ} {y y' : ℤ}
    (e : place a b i y + s = place a b i' y')
    (h1 : C.Adj (place a b i y) (place a b i (y + 1)))
    (h2 : C.Adj (place a b i' y') (place a b i' (y' + 1))) :
    Up a b f N i' y' ↔ ¬ Up a b f N i y := by
  have := alt (place a b i y)
  rw [e, Grid.place_add_left, Grid.place_add_left] at this
  exact this h1 h2

omit st in
/-- **Going round by `s`.** In each column three edges `q i`, `q i + 1`, `q i + 2` are on the tour,
and in each column but one all edges but two neighbours. Then `s` does not turn every edge. -/
theorem not_alt_of_runs (hL : 5 ≤ L) {q : ℕ → ℤ} {i₀ : ℕ}
    (good : ∀ i ≤ H, i ≠ i₀ → ∀ m, ¬ L ∣ m - (q i - 1) → ¬ L ∣ m - (q i - 2) →
      C.Adj (place a b i m) (place a b i (m + 1)))
    (run : ∀ i ≤ H, ∀ m, m = q i ∨ m = q i + 1 ∨ m = q i + 2 →
      C.Adj (place a b i m) (place a b i (m + 1)))
    (hs : s ∉ AddSubgroup.zmultiples a) (hH : H % 2 = 0)
    (idx : (H + 1) • s ∈ AddSubgroup.zmultiples a) :
    ¬ ∀ x, C.Adj x (x + a) → C.Adj (x + s) (x + s + a) →
      (Dir f N (x + s) (x + s + a) ↔ ¬ Dir f N x (x + a)) := by
  intro alt
  -- all edges of a good column, and the three of any column, are passed the same way
  have three : ∀ i ≤ H, ∀ m, m = q i ∨ m = q i + 1 ∨ m = q i + 2 →
      (Up a b f N i m ↔ Up a b f N i (q i)) := by
    intro i hi m hm
    have h1 := up_succ G R hi (run i hi _ (Or.inl rfl)) (run i hi _ (Or.inr (Or.inl rfl)))
    have h2 := up_succ G R hi (run i hi _ (Or.inr (Or.inl rfl)))
      (by rw [show q i + 1 + 1 = q i + 2 by ring]; exact run i hi _ (Or.inr (Or.inr rfl)))
    rw [show q i + 1 + 1 = q i + 2 by ring] at h2
    rcases hm with rfl | rfl | rfl
    exacts [Iff.rfl, h1.symm, (h1.trans h2).symm]
  have whole : ∀ i ≤ H, i ≠ i₀ → ∀ m, ¬ L ∣ m - (q i - 1) → ¬ L ∣ m - (q i - 2) →
      (Up a b f N i m ↔ Up a b f N i (q i)) := by
    intro i hi h0 m h1 h2
    obtain ⟨d, d0, dL, hd⟩ := exists_above (L := L) (by omega) (q i - 1) m
    have dne : (d : ℤ) ≠ L := fun h => h1 (by
      have := Int.dvd_add hd (dvd_refl L); convert this using 1; rw [← h]; ring)
    have dne' : (d : ℤ) ≠ L - 1 := fun h => h2 (by
      have := Int.dvd_add hd (dvd_refl L); convert this using 1
      rw [show (d : ℤ) = L - 1 from h]; ring)
    have pres : ∀ k : ℕ, k + 1 ≤ d → C.Adj (place a b i (q i + k)) (place a b i (q i + k + 1)) :=
      fun k hk => good i hi h0 _
        (by rw [show q i + k - (q i - 1) = (k : ℤ) + 1 by ring]
            exact not_dvd_small (by omega) (by omega) (by omega))
        (by rw [show q i + k - (q i - 2) = (k : ℤ) + 2 by ring]
            exact not_dvd_small (by omega) (by omega) (by omega))
    have climb : ∀ k : ℕ, k + 1 ≤ d → (Up a b f N i (q i + k) ↔ Up a b f N i (q i)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [← ih (by omega)]
        have h3 := pres (k + 1) hk
        push_cast at h3 ⊢
        rw [← add_assoc] at h3 ⊢
        exact (up_succ G R hi (pres k (by omega)) h3).symm
    rw [up_congr G (y' := q i + (d - 1 : ℕ)) (by
      convert hd using 1; push_cast [show 1 ≤ d by omega]; ring)]
    exact climb _ (by omega)
  -- of three places in a row, one is not among two neighbours
  have pick : ∀ z r : ℤ, ∃ m, (m = z ∨ m = z + 1 ∨ m = z + 2) ∧ ¬ L ∣ m - (r - 1) ∧
      ¬ L ∣ m - (r - 2) := by
    intro z r
    have far : ∀ x y : ℤ, L ∣ x → L ∣ y → x ≠ y → -L < x - y → x - y < L → False :=
      fun x y h1 h2 h3 h4 h5 => not_dvd_small (by omega) h4 h5 (Int.dvd_sub h1 h2)
    by_contra h
    push Not at h
    have k0 := h z (Or.inl rfl)
    have k1 := h (z + 1) (Or.inr (Or.inl rfl))
    have k2 := h (z + 2) (Or.inr (Or.inr rfl))
    by_cases h1 : L ∣ z - (r - 1)
    · by_cases h2 : L ∣ z + 1 - (r - 1)
      · exact far _ _ h1 h2 (by omega) (by omega) (by omega)
      · by_cases h3 : L ∣ z + 2 - (r - 1)
        · exact far _ _ h1 h3 (by omega) (by omega) (by omega)
        · exact far _ _ h1 (k2 h3) (by omega) (by omega) (by omega)
    · have h0 := k0 h1
      by_cases h3 : L ∣ z + 2 - (r - 1)
      · exact far _ _ h0 h3 (by omega) (by omega) (by omega)
      · exact far _ _ h0 (k2 h3) (by omega) (by omega) (by omega)
  have turn : ∀ i ≤ H, ∀ i' ≤ H, i ≠ i' → ∀ κ : ℤ,
      (∀ m, place a b i m + s = place a b i' (m + κ)) →
      (Up a b f N i' (q i') ↔ ¬ Up a b f N i (q i)) := by
    intro i hi i' hi' hne κ hκ
    by_cases h0 : i' = i₀
    · obtain ⟨m, hm, h1, h2⟩ := pick (q i' - κ) (q i)
      have hm' : m + κ = q i' ∨ m + κ = q i' + 1 ∨ m + κ = q i' + 2 := by omega
      rw [← three i' hi' _ hm', ← whole i hi (by omega) m h1 h2]
      exact alt_place alt (hκ m) (good i hi (by omega) m h1 h2) (run i' hi' _ hm')
    · obtain ⟨m, hm, h1, h2⟩ := pick (q i + κ) (q i')
      have hm' : m - κ = q i ∨ m - κ = q i + 1 ∨ m - κ = q i + 2 := by omega
      rw [← three i hi _ hm', ← whole i' hi' h0 m h1 h2]
      exact alt_place alt (by rw [hκ, sub_add_cancel]) (run i hi _ hm')
        (good i' hi' h0 m h1 h2)
  -- round the columns
  choose I hI J hJ using G.surj
  have mem : ∀ x (z : ℤ), I (x + z • a) = I x := fun x z =>
    (G.inj _ (hI _) _ (hI _) _ (J x + z) (by
      rw [← hJ]
      conv_lhs => rw [hJ x]
      simp only [place, add_smul]; abel)).1
  have along : ∀ x m, place a b (I x) m = x + (m - J x) • a := fun x m => by
    have h : place a b (I x) m = place a b (I x) (J x) + (m - J x) • a := by
      simp only [place, sub_smul]; abel
    rw [h, ← hJ x]
  have step : ∀ x, Up a b f N (I (x + s)) (q (I (x + s))) ↔ ¬ Up a b f N (I x) (q (I x)) := by
    intro x
    refine turn _ (hI _) _ (hI _) (fun h => hs ?_) (J (x + s) - J x) fun m => ?_
    · have e : s = (J (x + s) - J x) • a := by
        have h1 := along x (J (x + s))
        rw [h, ← hJ (x + s)] at h1
        exact add_left_cancel h1
      rw [e]; exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [along, along, show m + (J (x + s) - J x) - J (x + s) = m - J x by ring]; abel
  have walk : ∀ n : ℕ, Up a b f N (I (n • s)) (q (I (n • s))) ↔
      (n % 2 = 0 ↔ Up a b f N (I 0) (q (I 0))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, step, ih]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [h, show (n + 1) % 2 = 1 by omega]
      · simp [h, show (n + 1) % 2 = 0 by omega]
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 idx
  have := walk (H + 1)
  rw [← hz, show z • a = 0 + z • a by abel, mem] at this
  simp only [show (H + 1) % 2 = 1 by omega, one_ne_zero, false_iff] at this
  tauto

end edges

/-- Three edges in a row that avoid two cuts. -/
theorem exists_three (hL : 6 ≤ L) (h2 : L % 2 = 0) (p p' : ℤ) (h : L = 6 → ¬ L ∣ p - p' - 3) :
    ∃ q, ∀ m, m = q ∨ m = q + 1 ∨ m = q + 2 → ¬ L ∣ m - p ∧ ¬ L ∣ m - p' := by
  obtain ⟨h0, h1, t, ht⟩ := emod_facts (L := L) (by omega) (p - p')
  generalize (p - p') % L = e at h0 h1 ht
  have key : ∀ x : ℤ, 0 < x → x < L → x ≠ e → ¬ L ∣ p' + x - p ∧ ¬ L ∣ p' + x - p' := by
    intro x x0 xL xe
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · refine not_dvd_small (L := L) (x := x - e) (by omega) (by omega) (by omega) ?_
      have := Int.dvd_add hd (dvd_mul_right L t)
      convert this using 1; linarith
    · exact not_dvd_small (L := L) (x := x) (by omega) (by omega) (by omega)
        (by rwa [add_sub_cancel_left] at hd)
  by_cases h3 : 4 ≤ e
  · refine ⟨p' + 1, ?_⟩
    rintro m (rfl | rfl | rfl)
    · exact key 1 (by omega) (by omega) (by omega)
    · rw [add_assoc]; exact key (1 + 1) (by omega) (by omega) (by omega)
    · rw [add_assoc]; exact key (1 + 2) (by omega) (by omega) (by omega)
  · have h6 : L = 6 → e ≠ 3 := fun h6 h3 => h h6 ⟨t, by omega⟩
    refine ⟨p' + (e + 1), ?_⟩
    rintro m (rfl | rfl | rfl)
    · exact key _ (by omega) (by omega) (by omega)
    · rw [add_assoc]; exact key _ (by omega) (by omega) (by omega)
    · rw [add_assoc]; exact key _ (by omega) (by omega) (by omega)

/-- **Columns of 6 places or more.** The two cuts of each column but one are neighbours. -/
theorem exists_dir_columns_wrap {φ : A →+ ZMod 2} (G : Grid a b L H c) (st : Steps a b)
    {f : ℕ → A} {N : ℕ} (R : IsRun (switched a b (Grid.corners a b (H + 1) w)) f N) (hL : 6 ≤ L)
    (h2 : L % 2 = 0) (hH : H % 2 = 0) (ha : φ a = 1) (hs : s ∉ AddSubgroup.zmultiples a)
    (idx : (H + 1) • s ∈ AddSubgroup.zmultiples a) (i₀ : ℕ)
    (near : ∀ i ≤ H, i ≠ i₀ → L ∣ w i - (if i = 0 then w H + c else w (i - 1)) - 1 ∨
      L ∣ w i - (if i = 0 then w H + c else w (i - 1)) + 1)
    (far : ∀ i ≤ H, L = 6 → ¬ L ∣ w i - (if i = 0 then w H + c else w (i - 1)) - 3) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v := by
  refine exists_dir_of_not_alt R ha ?_
  let P : ℕ → ℤ := fun i => if i = 0 then w H + c else w (i - 1)
  have data : ∀ i, ∃ q, i ≤ H → (i ≠ i₀ → ∀ m, ¬ L ∣ m - (q - 1) → ¬ L ∣ m - (q - 2) →
      ¬ L ∣ m - w i ∧ ¬ L ∣ m - P i) ∧
      ∀ m, m = q ∨ m = q + 1 ∨ m = q + 2 → ¬ L ∣ m - w i ∧ ¬ L ∣ m - P i := by
    intro i
    by_cases hi : i ≤ H
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    by_cases h0 : i = i₀
    · obtain ⟨q, hq⟩ := exists_three hL h2 (w i) (P i) (far i hi)
      exact ⟨q, fun _ => ⟨fun h => absurd h0 h, hq⟩⟩
    · have fin : ∀ x y : ℤ, L ∣ x - y - 1 → ∀ m,
          (¬ L ∣ m - (x + 1 - 1) → ¬ L ∣ m - (x + 1 - 2) → ¬ L ∣ m - x ∧ ¬ L ∣ m - y) ∧
          (m = x + 1 ∨ m = x + 1 + 1 ∨ m = x + 1 + 2 → ¬ L ∣ m - x ∧ ¬ L ∣ m - y) := by
        intro x y h m
        have h' : L ∣ m - y → L ∣ m - (x + 1 - 2) := fun h'' => by
          have := Int.dvd_sub h'' h; convert this using 1; ring
        refine ⟨fun h1 h3 => ⟨by simpa using h1, fun h4 => h3 (h' h4)⟩, fun hm =>
          ⟨not_dvd_small (by omega) (by omega) (by omega), fun h4 =>
            not_dvd_small (by omega) (by omega) (by omega) (h' h4)⟩⟩
      rcases near i hi h0 with h | h
      · exact ⟨w i + 1, fun _ => ⟨fun _ m => (fin _ _ h m).1, fun m => (fin _ _ h m).2⟩⟩
      · have h : L ∣ P i - w i - 1 := by rw [← Int.dvd_neg]; convert h using 1; ring
        exact ⟨P i + 1, fun _ => ⟨fun _ m h1 h3 => ((fin _ _ h m).1 h1 h3).symm,
          fun m hm => ((fin _ _ h m).2 hm).symm⟩⟩
  choose q hq using data
  exact not_alt_of_runs G R (by omega) (q := q) (i₀ := i₀)
    (fun i hi h0 m h1 h3 => adj_col G st hi ((hq i hi).1 h0 m h1 h3).1 ((hq i hi).1 h0 m h1 h3).2)
    (fun i hi m hm => adj_col G st hi ((hq i hi).2 m hm).1 ((hq i hi).2 m hm).2) hs hH idx

/-! ### Columns of 4 places -/

section four

variable {G' : SimpleGraph A} {f : ℕ → A} {N : ℕ}

/-- Two columns joined at the height `z + 1`, and the edges below. -/
theorem up_flip_below (G : Grid a b L H c) (R : IsRun G' f N) {i : ℕ} (hi : i < H) {z : ℤ}
    (h1 : G'.Adj (place a b i z) (place a b i (z + 1)))
    (h2 : G'.Adj (place a b i (z + 1)) (place a b (i + 1) (z + 1)))
    (h3 : G'.Adj (place a b (i + 1) z) (place a b (i + 1) (z + 1))) :
    Up a b f N (i + 1) z ↔ ¬ Up a b f N i z := by
  have ne := fun y y' => place_ne_col G hi.le (Nat.succ_le_of_lt hi) (by omega) y y'
  have e1 := R.through h1 h2 (ne _ _)
  have e2 := R.through h2 h3.symm (ne _ _)
  have e3 := R.flip h3
  unfold Up
  tauto

/-- Two columns joined at the height `z`, and the edges above. -/
theorem up_flip_above (G : Grid a b L H c) (R : IsRun G' f N) {i : ℕ} (hi : i < H) {z : ℤ}
    (h1 : G'.Adj (place a b i z) (place a b i (z + 1)))
    (h2 : G'.Adj (place a b i z) (place a b (i + 1) z))
    (h3 : G'.Adj (place a b (i + 1) z) (place a b (i + 1) (z + 1))) :
    Up a b f N (i + 1) z ↔ ¬ Up a b f N i z := by
  have ne := fun y y' => place_ne_col G hi.le (Nat.succ_le_of_lt hi) (by omega) y y'
  have e1 := R.through h1.symm h2 (ne _ _)
  have e2 := R.through h2 h3 (ne _ _)
  have e3 := R.flip h1
  unfold Up
  tauto

variable (G : Grid a b 4 H c) (st : Steps a b)
include G st

/-- Along the zigzag the columns turn, one after the other. -/
theorem up_zigzag (R : IsRun (switched a b (Grid.corners a b (H + 1) w)) f N) {lo hi : ℕ}
    (hH : hi ≤ H) (hw : ∀ i, lo ≤ i → i < hi → w i = (i % 2 : ℕ))
    (h2 : ∀ i, lo ≤ i → i ≤ hi → (switched a b (Grid.corners a b (H + 1) w)).Adj
      (place a b i 2) (place a b i (2 + 1)))
    (h3 : ∀ i, lo ≤ i → i ≤ hi → (switched a b (Grid.corners a b (H + 1) w)).Adj
      (place a b i 3) (place a b i (3 + 1))) (n : ℕ) (hn : lo + n ≤ hi) :
    Up a b f N (lo + n) 3 ↔ (n % 2 = 0 ↔ Up a b f N lo 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    have w' := hw (lo + n) (by omega) (by omega)
    have key : Up a b f N (lo + n + 1) 3 ↔ ¬ Up a b f N (lo + n) 3 := by
      rcases Nat.mod_two_eq_zero_or_one (lo + n) with h | h <;> rw [h] at w'
      · exact up_flip_below G R (by omega) (h3 _ (by omega) (by omega))
          (adj_gap G st (by omega) (Or.inl (by rw [w']; norm_num)))
          (h3 (lo + n + 1) (by omega) (by omega))
      · have e : ∀ i, lo ≤ i → i ≤ hi → (Up a b f N i 2 ↔ Up a b f N i 3) := fun i h1 h4 =>
          up_succ G R (by omega) (h2 i h1 h4) (h3 i h1 h4)
        rw [← e _ (by omega) (by omega), ← e _ (by omega) (by omega)]
        exact up_flip_above G R (by omega) (h2 _ (by omega) (by omega))
          (adj_gap G st (by omega) (Or.inr (by rw [w']; norm_num)))
          (h2 (lo + n + 1) (by omega) (by omega))
    rw [← add_assoc, key, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, show (n + 1) % 2 = 1 by omega]
    · simp [h, show (n + 1) % 2 = 0 by omega]

omit G st in
theorem even_height {φ : A →+ ZMod 2} (ha : φ a = 1) (hb : φ b = 0) {j : ℕ} {k : ℤ}
    (h : φ (place a b j k) = 0) : k % 2 = 0 := by
  simp only [place, map_add, map_nsmul, map_zsmul, ha, hb, smul_zero, zero_add, zsmul_one] at h
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 h)

/-- **Columns of 4 places, four tours or more of `b`.** -/
theorem exists_dir_four {φ : A →+ ZMod 2}
    (R : IsRun (switched a b (Grid.corners a b (H + 1) w)) f N) (hc : 4 ∣ c) (hH : H % 2 = 0)
    (hH2 : 2 ≤ H) (hw : ∀ i < H, w i = (i % 2 : ℕ)) (hwH : w H = 2) (ha : φ a = 1) (hb : φ b = 0)
    (φs : φ s = 0) (hsa : s ∉ AddSubgroup.zmultiples a) (hsb : s ∉ AddSubgroup.zmultiples b) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v := by
  refine exists_dir_of_not_alt R ha fun alt => ?_
  obtain ⟨j, hj, k, rfl⟩ := G.surj s
  have k2 := even_height ha hb φs
  have j0 : j ≠ 0 := by
    rintro rfl; exact hsa (by simp [place])
  have k4 : k % 4 = 2 := by
    by_contra h
    obtain ⟨t, rfl⟩ : (4 : ℤ) ∣ k := by omega
    exact hsb (by simp [place, mul_comm (4 : ℤ), mul_smul, G.period])
  -- the edges that are used
  have col : ∀ {i : ℕ}, 1 ≤ i → i ≤ H → ∀ {y : ℤ}, (i < H → y % 4 = 2 ∨ y % 4 = 3) →
      (i = H → y % 4 = 3 ∨ y % 4 = 0) → (switched a b (Grid.corners a b (H + 1) w)).Adj
        (place a b i y) (place a b i (y + 1)) := by
    intro i h1 h2 y h3 h4
    have w1 := hw (i - 1) (by omega)
    refine adj_col G st h2 ?_ ?_
    · rcases h2.lt_or_eq with h | h
      · rw [hw i h]; have := h3 h; omega
      · rw [h, hwH]; have := h4 h; omega
    · rw [ite_eq_right (by omega), w1]
      rcases h2.lt_or_eq with h | h
      · have := h3 h; omega
      · have := h4 h; omega
  have col0 : ∀ {y : ℤ}, y % 4 = 1 → (switched a b (Grid.corners a b (H + 1) w)).Adj
      (place a b 0 y) (place a b 0 (y + 1)) := fun {y} h =>
    adj_col G st (Nat.zero_le _) (by rw [hw 0 (by omega)]; omega)
      (by rw [ite_eq_left rfl, hwH]; omega)
  -- the first column and the last
  have back : ∀ i < H, (Dir f N (place a b (i + 1) 5) (place a b i 5) ↔
      Dir f N (place a b 1 5) (place a b 0 5)) := by
    have gap : ∀ i < H, (switched a b (Grid.corners a b (H + 1) w)).Adj (place a b i 5)
        (place a b (i + 1) 5) := fun i hi => adj_gap G st hi.le (by rw [hw i hi]; omega)
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      exact R.through (gap _ hi).symm (gap i (by omega)).symm
        (place_ne_col G (by omega) (by omega) (by omega) _ _)
  have ends : Up a b f N H 3 ↔ Up a b f N 0 1 := by
    obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
    have g1 := (adj_gap (w := w) G st (i := h) (by omega) (y := 5)
      (by rw [hw h (by omega)]; omega)).symm
    have g0 := (adj_gap (w := w) G st (i := 0) (by omega) (y := 5)
      (by rw [hw 0 (by omega)]; omega)).symm
    have e1 := up_succ G R le_rfl (col (by omega) le_rfl (y := 3) (by omega) (by omega))
      (col (by omega) le_rfl (y := 3 + 1) (by omega) (by omega))
    have e2 := R.through (col (by omega) le_rfl (y := 4) (by omega) (by omega)) g1
      (place_ne_col G le_rfl (by omega) (by omega) _ _)
    have e3 := R.through g0 (col0 (y := 5) (by omega))
      (place_ne_col G (by omega) (by omega) (by omega) _ _)
    rw [e1, up_congr G (y := 1) (y' := 5) (by norm_num)]
    exact e2.trans ((back h (by omega)).trans e3)
  have low := alt_place alt (i := 0) (i' := j) (y := 1) (y' := 1 + k)
    (by rw [add_place, zero_add]) (col0 (by omega)) (col (by omega) hj (by omega) (by omega))
  have high := alt_place alt (i := H + 1 - j) (i' := 0) (y := 3) (y' := 3 + k + c)
    (by rw [add_place, show H + 1 - j + j = H + 1 by omega, place_succ G])
    (col (by omega) (by omega) (by omega) (by omega)) (col0 (by omega))
  rw [up_congr G (y' := 3) (by omega)] at low
  rw [up_congr G (y' := 1) (by omega)] at high
  by_cases h1 : j = H
  · subst h1; tauto
  by_cases h2 : H + 1 - j = H
  · rw [h2] at high; tauto
  have zig := fun n hn => up_zigzag G st R (lo := 1) (hi := H - 1) (by omega)
    (fun i _ _ => hw i (by omega)) (fun i h3 h4 => col h3 (by omega) (by omega) (by omega))
    (fun i h3 h4 => col h3 (by omega) (by omega) (by omega)) n hn
  have z1 := zig (j - 1) (by omega)
  have z2 := zig (H - j) (by omega)
  rw [show 1 + (j - 1) = j by omega] at z1
  rw [show 1 + (H - j) = H + 1 - j by omega] at z2
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · simp only [show (j - 1) % 2 = 1 by omega, one_ne_zero, false_iff] at z1
    simp only [show (H - j) % 2 = 0 by omega, true_iff] at z2
    tauto
  · simp only [show (j - 1) % 2 = 0 by omega, true_iff] at z1
    simp only [show (H - j) % 2 = 1 by omega, one_ne_zero, false_iff] at z2
    tauto

/-- **Columns of 4 places, two tours of `b`.** -/
theorem exists_dir_four_two {φ : A →+ ZMod 2} {h : ℕ} (hH : H = h + 4)
    (R : IsRun (switched a b (Grid.corners a b (H + 1) w)) f N) (hc : c % 4 = 2) (h2 : h % 2 = 0)
    (hw : ∀ i < h + 2, w i = (i % 2 : ℕ)) (w2 : w (h + 2) = 2) (w3 : w (h + 3) = 0)
    (w4 : w (h + 4) = 3) (ha : φ a = 1) (hb : φ b = 0) (φs : φ s = 0)
    (hs : ∀ x, φ x = 0 → x ∈ AddSubgroup.zmultiples s) (hsa : s ∉ AddSubgroup.zmultiples a) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v := by
  subst hH
  refine exists_dir_of_not_alt R ha fun alt => ?_
  obtain ⟨j, hj, k, rfl⟩ := G.surj s
  have k2 := even_height ha hb φs
  have j0 : j ≠ 0 := by
    rintro rfl; exact hsa (by simp [place])
  -- the height that belongs to the column of `s`
  have k4 : (k - (2 * j + 2)) % 4 = 0 := by
    by_contra hk
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hs (a + a) (by
      rw [map_add, ha]; decide))
    have e : (h + 5) • place a b j k = 0 := by
      have e1 : (h + 5) • place a b j k = place a b 0 (j * c + (h + 5 : ℕ) * k) := by
        have e0 : (h + 5) • b = c • a := G.wrap
        have e1 : (h + 5) • (j • b + k • a) = j • ((h + 5) • b) + (((h + 5 : ℕ) : ℤ) * k) • a := by
          module
        rw [place, e1, e0, place]; module
      rw [e1, place_congr G (y' := 0)]
      · simp [place]
      · rw [sub_zero]
        obtain ⟨c', rfl⟩ : ∃ c', c = 4 * c' + 2 := ⟨c / 4, by omega⟩
        obtain ⟨h', rfl⟩ : ∃ h', h = 2 * h' := ⟨h / 2, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
        obtain ⟨t, ht⟩ : ∃ t, k' = 2 * t - j := ⟨(k' + j) / 2, by omega⟩
        refine ⟨j * c' + h' * k' + 5 * t - 2 * j, ?_⟩
        subst ht
        push_cast; ring
    have e2 : ((h + 5 : ℕ) : ℤ) • (a + a) = 0 := by
      rw [← hm, smul_comm, natCast_zsmul, e, smul_zero]
    have e3 : place a b 0 ((h + 5 : ℕ) * 2 : ℤ) = place a b 0 0 := by
      simp only [place, zero_smul, zero_add]
      rw [mul_smul, two_smul, e2]
    have := (G.inj _ (Nat.zero_le _) _ (Nat.zero_le _) _ _ e3).2
    push_cast at this
    omega
  -- the edges that are used
  have col : ∀ {i : ℕ}, i ≤ h + 1 → ∀ {y : ℤ}, y % 4 = 2 ∨ y % 4 = 3 →
      (switched a b (Grid.corners a b (h + 4 + 1) w)).Adj
        (place a b i y) (place a b i (y + 1)) := by
    intro i h1 y h3
    refine adj_col G st (by omega) (by rw [hw i (by omega)]; omega) ?_
    split_ifs with h0
    · rw [w4]; omega
    · rw [hw (i - 1) (by omega)]; omega
  have col3 : ∀ {y : ℤ}, y % 4 = 1 ∨ y % 4 = 3 →
      (switched a b (Grid.corners a b (h + 4 + 1) w)).Adj
        (place a b (h + 3) y) (place a b (h + 3) (y + 1)) := fun {y} h3 =>
    adj_col G st (by omega) (by rw [w3]; omega)
      (by rw [ite_eq_right (by omega), show h + 3 - 1 = h + 2 by omega, w2]; omega)
  have col4 : ∀ {y : ℤ}, y % 4 = 1 ∨ y % 4 = 2 →
      (switched a b (Grid.corners a b (h + 4 + 1) w)).Adj
        (place a b (h + 4) y) (place a b (h + 4) (y + 1)) := fun {y} h3 =>
    adj_col G st le_rfl (by rw [w4]; omega)
      (by rw [ite_eq_right (by omega), show h + 4 - 1 = h + 3 by omega, w3]; omega)
  have u23 : ∀ i ≤ h + 1, (Up a b f N i 2 ↔ Up a b f N i 3) := fun i hi =>
    up_succ G R (by omega) (col hi (by omega)) (col hi (by omega))
  have zig := fun n hn => up_zigzag G st R (lo := 0) (hi := h + 1) (by omega)
    (fun i _ _ => hw i (by omega)) (fun i _ h4 => col h4 (by omega))
    (fun i _ h4 => col h4 (by omega)) n hn
  simp only [zero_add] at zig
  have ne := fun {i i' : ℕ} (hi : i ≤ h + 4) (hi' : i' ≤ h + 4) (hne : i ≠ i') y y' =>
    place_ne_col G hi hi' hne y y'
  -- the last columns
  have fA : Up a b f N (h + 3) 3 ↔ Up a b f N 0 3 := by
    have g1 := adj_gap (w := w) G st (i := h + 3) (by omega) (y := 4) (by rw [w3]; omega)
    have g2 := adj_gap (w := w) G st (i := h + 4) (by omega) (y := 4) (by rw [w4]; omega)
    rw [place_succ G] at g2
    have e1 := R.through (col3 (y := 3) (by omega)) g1 (ne (by omega) (by omega) (by omega) _ _)
    have e2 := R.through g1 g2 (ne (by omega) (by omega) (by omega) _ _)
    have e3 := R.through g2 (col (i := 0) (by omega) (y := 4 + c) (by omega))
      (ne (by omega) (by omega) (by omega) _ _)
    rw [← u23 0 (by omega), up_congr G (y := 2) (y' := 4 + c) (by omega)]
    exact e1.trans (e2.trans e3)
  have fB : Up a b f N (h + 3) 1 ↔ ¬ Up a b f N 0 3 := by
    have g1 := (adj_gap (w := w) G st (i := h + 2) (by omega) (y := 2) (by rw [w2]; omega)).symm
    have g2 := (adj_gap (w := w) G st (i := h + 1) (by omega) (y := 2)
      (by rw [hw _ (by omega)]; omega)).symm
    have e1 := R.through (col3 (y := 1) (by omega)) g1 (ne (by omega) (by omega) (by omega) _ _)
    have e2 := R.through g1 g2 (ne (by omega) (by omega) (by omega) _ _)
    have e3 := R.through g2 (col (i := h + 1) (by omega) (y := 2) (by omega))
      (ne (by omega) (by omega) (by omega) _ _)
    have e4 := zig (h + 1) le_rfl
    simp only [show (h + 1) % 2 = 1 by omega, one_ne_zero, false_iff] at e4
    rw [← e4, ← u23 _ le_rfl]
    exact e1.trans (e2.trans e3)
  have fC : Up a b f N (h + 4) 1 ↔ Up a b f N 0 3 := by
    have := up_flip_above G R (i := h + 3) (by omega) (col3 (y := 1) (by omega))
      (adj_gap G st (by omega) (by rw [w3]; omega)) (col4 (y := 1) (by omega))
    rw [this, fB, not_not]
  by_cases j1 : j = 1
  · subst j1
    have := alt_place alt (i := h + 4) (i' := 0) (y := 1) (y' := 1 + k + c)
      (by rw [add_place, place_succ G]) (col4 (by omega)) (col (by omega) (by omega))
    rw [up_congr G (y' := 3) (by omega)] at this
    tauto
  by_cases jH : j = h + 4
  · subst jH
    have := alt_place alt (i := 0) (i' := h + 4) (y := 3) (y' := 3 + k)
      (by rw [add_place, zero_add]) (col (by omega) (by omega)) (col4 (by omega))
    rw [up_congr G (y' := 1) (by omega)] at this
    tauto
  have main := alt_place alt (i := h + 3 - j) (i' := h + 3) (y := 3) (y' := 3 + k)
    (by rw [add_place, show h + 3 - j + j = h + 3 by omega]) (col (by omega) (by omega))
    (col3 (by omega))
  have z := zig (h + 3 - j) (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with h3 | h3
  · rw [up_congr G (y' := 1) (by omega)] at main
    simp only [show (h + 3 - j) % 2 = 1 by omega, one_ne_zero, false_iff] at z
    tauto
  · rw [up_congr G (y' := 3) (by omega)] at main
    simp only [show (h + 3 - j) % 2 = 0 by omega, true_iff] at z
    tauto

/-- The switches for columns of 4 places and two tours of `b`: zigzags, then the heights 0, 1, 2,
0, and 3 on the wrap. -/
theorem good_four {r : ℕ} (hH : H = 2 * r + 4) (hc : c % 4 = 2) :
    Grid.GoodAt a b (H + 1) fun i => if i = 2 * r + 4 then 3 else if i = 2 * r + 3 then 0
      else word r i := by
  subst hH
  set w : ℕ → ℤ := fun i => if i = 2 * r + 4 then 3 else if i = 2 * r + 3 then 0 else word r i
  have w4 : w (2 * r + 4) = 3 := by simp [w]
  have w3 : w (2 * r + 3) = 0 := by simp [w]
  have wl : ∀ i < 2 * r + 3, w i = word r i := fun i hi => by
    simp only [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have w2 : w (2 * r + 2) = 2 := by rw [wl _ (by omega), word_add]; rfl
  have w0 : w 0 = 0 := by
    rw [wl _ (by omega)]; simp only [word]; split_ifs <;> omega
  refine G.good_wrap st w (fun i hi => ?_) (by rw [w0, w4]; omega) (by omega)
    fun f hf S W => ?_
  · rcases Nat.lt_or_ge i (2 * r + 2) with h | h
    · rw [wl _ (by omega), wl _ (by omega)]; exact not_dvd_word_step (by norm_num) r i
    · obtain rfl | rfl : i = 2 * r + 2 ∨ i = 2 * r + 3 := by omega
      · rw [w3, w2]; norm_num
      · rw [w4, w3]; norm_num
  have S' : Stair f 4 r 3 := ⟨⟨fun i hi j h1 h2 => S.row i (by omega) j (by rwa [wl i hi])
      (by rwa [wl i hi]), fun i hi => by rw [← wl i hi]; exact S.left i (by omega),
      fun i hi => by rw [← wl i hi]; exact S.right i (by omega)⟩, by omega, by norm_num,
      by norm_num⟩
  have E := S'.ends hf
  have cg : ∀ i {x y : ℤ}, (4 : ℤ) ∣ x - y → f i x = f i y := fun i _ _ h =>
    periodic_of_dvd (hf i) h
  have a1 := E.one
  have a2 := E.two 0 le_rfl (by norm_num)
  have a3 := E.two 1 (by norm_num) (by norm_num)
  have a4 := E.last
  have b1 := S.left (2 * r + 3) (by omega)
  have b2 := S.right (2 * r + 3) (by omega)
  have b3 := S.row (2 * r + 3) (by omega) 2 (by rw [w3]; norm_num) (by rw [w3]; norm_num)
  have b4 := S.row (2 * r + 3) (by omega) 3 (by rw [w3]; norm_num) (by rw [w3]; norm_num)
  rw [w3] at b1 b2
  rw [w4] at W
  have c1 := (W.row 1 (by norm_num) (by norm_num)).trans (cg 0 (y := 3) (by omega))
  have c2 := (W.row 2 (by norm_num) (by norm_num)).trans (cg 0 (y := 0) (by omega))
  have c3 := W.left.trans (cg _ (y := 0) (by norm_num))
  have c4 := ((cg 0 (x := 1) (by omega)).trans W.right).trans (cg 0 (y := 2) (by omega))
  norm_num at a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  have four : ∀ i {A₀ : _}, f i 0 = A₀ → f i 1 = A₀ → f i 2 = A₀ → f i 3 = A₀ → ∀ x, f i x = A₀ :=
    fun i A₀ h0 h1 h2 h3 x => by
      obtain ⟨m1, m2, m3⟩ := emod_facts (L := 4) (by norm_num) x
      rw [cg i m3]
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> assumption
  have g1 : f 0 1 = f 0 0 := a1.symm
  have g2 : f 0 2 = f 0 0 := c4.symm.trans g1
  have m0 : f (2 * r + 3) 0 = f 0 0 := a2.trans g2
  have m1 : f (2 * r + 3) 1 = f 0 0 := b1.symm.trans m0
  have g3 : f 0 3 = f 0 0 := a3.symm.trans m1
  have z1 : f (2 * r + 4) 1 = f 0 0 := c1.trans g3
  have z2 : f (2 * r + 4) 2 = f 0 0 := c2
  have z0 : f (2 * r + 4) 0 = f 0 0 := b2.trans z1
  have z3 : f (2 * r + 4) 3 = f 0 0 := c3.trans z0
  have M := four (2 * r + 3) m0 m1 (b3.trans z2) (b4.trans z3)
  have F0 := four 0 rfl g1 g2 g3
  intro i hi j
  rcases Nat.lt_or_ge i (2 * r + 4) with h | h
  · exact S'.all hf (fun x => ⟨F0 x, M x⟩) i (by omega) j
  · obtain rfl : i = 2 * r + 4 := by omega
    exact four _ z0 z1 z2 z3 j

end four

end IndexTwo
