module

public import MusicConjectures.Paths.ExtraRowFirst
public import MusicConjectures.Paths.LiftedLong

/-!
# Two bundles with an odd number of tours, on eight classes or more

`isHamiltonDecomposableInto_of_two_odd`: two tours modulo the step `s` (`LiftedTours.lean`) on
`d ≥ 8` classes, that never join the same two classes, and an odd number of closed tours in each
bundle. The bundles and the step `s` split into three Hamilton cycles. The order of `s` may be
even, and so may `d`.

* By the long step of `LiftedLong.lean` (`exists_long`), three places in a row of the second tour
  are in the columns 2, `x` and `Y` of the first, with `3 ≤ Y ≤ x - 2`.
* The gaps `3` to `x - 2` and `x + 1` to `d - 1` are used: with `d` even there are an odd number of
  them, so one exchange stays alone beside the pairs. It is the last (`ExtraRow.lean`) or the first
  (`ExtraRowFirst.lean`), so that the gaps before and after the column `Y` make a pair.
* `exists_heights_pair`: a pair of heights in a row, `v` and `v + 1`, avoids the second bundle.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

/-! ### The heights -/

theorem exists_heights_pair {m k j : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) (hjm : 2 * j < m)
    (a b : ℤ) : ∃ (z h : ℤ) (e : ℕ) (σ : ℤ), ((2 * k + 1 : ℕ) : ℤ) ∣ h ∧ e < k ∧
      (σ = 1 ∨ σ = -1 ∧ 1 ≤ e) ∧
      (((∀ y, Od m k y → ¬ Ev m j (y - (a + z))) ∧ ∀ y, Od m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - (h + 2 * e) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e + σ)) ∨
        ((∀ y, Od m k y → ¬ Od m j (y - (a + z))) ∧ ∀ y, Ev m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - (h + 2 * e) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e + σ))) := by
  -- a pair at `v`, unless `v` is `-1` or `-2` modulo `2 k + 1`
  have pair : ∀ v : ℤ, v % (2 * k + 1) ≤ 2 * k - 2 → ∃ (h : ℤ) (e : ℕ) (σ : ℤ),
      ((2 * k + 1 : ℕ) : ℤ) ∣ h ∧ e < k ∧ (σ = 1 ∨ σ = -1 ∧ 1 ≤ e) ∧
        ∀ P : ℤ → Prop, P v → P (v + 1) → P (h + 2 * e) ∧ P (h + 2 * e + σ) := by
    intro v hv
    have h0 := Int.emod_nonneg v (show (2 * (k : ℤ) + 1) ≠ 0 by omega)
    have h1 := Int.emod_add_mul_ediv v (2 * k + 1)
    generalize v % (2 * k + 1) = w at *
    have hd : ((2 * k + 1 : ℕ) : ℤ) ∣ v - w := ⟨v / (2 * k + 1), by push_cast; linarith⟩
    rcases Int.emod_two_eq_zero_or_one w with h2 | h2
    · refine ⟨v - w, (w / 2).toNat, 1, hd, by omega, Or.inl rfl, fun P p1 p2 => ?_⟩
      rw [show v - w + 2 * ((w / 2).toNat : ℤ) = v by omega]
      exact ⟨p1, p2⟩
    · refine ⟨v - w, ((w + 1) / 2).toNat, -1, hd, by omega, Or.inr ⟨rfl, by omega⟩,
        fun P p1 p2 => ?_⟩
      rw [show v - w + 2 * (((w + 1) / 2).toNat : ℤ) = v + 1 by omega, add_neg_cancel_right]
      exact ⟨p2, p1⟩
  -- the second bundle starts at the height `0` or `2` beside the first
  have first : ∀ t : ℤ, t = 0 ∨ t = 2 → ∀ y : ℤ, Od m k y → ∀ i : ℕ, i < j →
      ¬ (m : ℤ) ∣ y - (t + 2 * i) := by
    rintro t ht y ⟨i', hi', h1⟩ i hi h2
    have := small (Int.dvd_sub h2 h1) (by omega) (by omega)
    omega
  -- and leaves the two heights below its start by the column `Y`
  have second : ∀ B y : ℤ, ∀ i : ℕ, i < j → (m : ℤ) ∣ y - (B + 2 + 2 * i) →
      ¬ (m : ℤ) ∣ y - B ∧ ¬ (m : ℤ) ∣ y - (B + 1) := by
    intro B y i hi h1
    constructor <;> intro h2 <;> have := small (Int.dvd_sub h2 h1) (by omega) (by omega) <;> omega
  have good : (b - a - 1) % (2 * k + 1) ≤ 2 * k - 2 ∨ (b - a + 1) % (2 * k + 1) ≤ 2 * k - 2 ∨
      (b - a - 3) % (2 * k + 1) ≤ 2 * k - 2 := by
    by_contra! H
    obtain ⟨H1, H2, H3⟩ := H
    have q : (0 : ℤ) < 2 * k + 1 := by omega
    have l1 := Int.emod_lt_of_pos (b - a - 1) q
    have l2 := Int.emod_lt_of_pos (b - a + 1) q
    have l3 := Int.emod_lt_of_pos (b - a - 3) q
    have d1 : (2 * (k : ℤ) + 1) ∣ b - a - 1 - (b - a - 1) % (2 * k + 1) := Int.dvd_self_sub_emod
    have d2 : (2 * (k : ℤ) + 1) ∣ b - a + 1 - (b - a + 1) % (2 * k + 1) := Int.dvd_self_sub_emod
    have d3 : (2 * (k : ℤ) + 1) ∣ b - a - 3 - (b - a - 3) % (2 * k + 1) := Int.dvd_self_sub_emod
    generalize (b - a - 1) % (2 * (k : ℤ) + 1) = r1 at *
    generalize (b - a + 1) % (2 * (k : ℤ) + 1) = r2 at *
    generalize (b - a - 3) % (2 * (k : ℤ) + 1) = r3 at *
    obtain ⟨n1, e1⟩ := Int.dvd_sub d2 d1
    obtain ⟨n2, e2⟩ := Int.dvd_sub d1 d3
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have a1 : n1 = 0 ∨ n1 = 1 := by
      have : n1 < 2 := by by_contra! h; nlinarith
      have : -1 < n1 := by by_contra! h; nlinarith
      omega
    have a2 : n2 = 0 ∨ n2 = 1 := by
      have : n2 < 2 := by by_contra! h; nlinarith
      have : -1 < n2 := by by_contra! h; nlinarith
      omega
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> omega
  rcases good with h | h | h
  · obtain ⟨h, e, σ, h1, h2, h3, h4⟩ := pair _ h
    refine ⟨-a, h, e, σ, h1, h2, h3, Or.inl ⟨fun y hy => ?_, fun y => ?_⟩⟩
    · rintro ⟨i, hi, h'⟩
      exact first 0 (Or.inl rfl) y hy i hi (by convert h' using 1; ring)
    · rintro ⟨i, hi, h'⟩
      obtain ⟨p1, p2⟩ := second (b - a - 1) y i hi (by convert h' using 1; ring)
      exact h4 (fun v => ¬ (m : ℤ) ∣ y - v) p1 p2
  · obtain ⟨h, e, σ, h1, h2, h3, h4⟩ := pair _ h
    refine ⟨2 - a, h, e, σ, h1, h2, h3, Or.inl ⟨fun y hy => ?_, fun y => ?_⟩⟩
    · rintro ⟨i, hi, h'⟩
      exact first 2 (Or.inr rfl) y hy i hi (by convert h' using 1; ring)
    · rintro ⟨i, hi, h'⟩
      obtain ⟨p1, p2⟩ := second (b - a + 1) y i hi (by convert h' using 1; ring)
      exact h4 (fun v => ¬ (m : ℤ) ∣ y - v) p1 p2
  · obtain ⟨h, e, σ, h1, h2, h3, h4⟩ := pair _ h
    refine ⟨-a - 1, h, e, σ, h1, h2, h3, Or.inr ⟨fun y hy => ?_, fun y => ?_⟩⟩
    · rintro ⟨i, hi, h'⟩
      exact first 0 (Or.inl rfl) y hy i hi (by convert h' using 1; ring)
    · rintro ⟨i, hi, h'⟩
      obtain ⟨p1, p2⟩ := second (b - a - 3) y i hi (by convert h' using 1; ring)
      exact h4 (fun v => ¬ (m : ℤ) ∣ y - v) p1 p2

/-! ### The gaps -/

/-- The number of used gaps before the gap `g`. -/
def cnt (x g : ℕ) : ℕ := if g < x then g - 3 else if g = x then x - 4 else g - 5

/-- The heights with the lone exchange last. -/
def rL (h : ℤ) (k e : ℕ) (σ : ℤ) (x g₀ g : ℕ) : ℤ :=
  if g = g₀ then h + 2 * k else if cnt x g % 2 = 0 then h + 2 * e else h + 2 * e + σ

/-- The heights with the lone exchange first. -/
def rF (h : ℤ) (e : ℕ) (σ : ℤ) (x g : ℕ) : ℤ :=
  if g = 3 then h - 1 else if cnt x g % 2 = 1 then h + 2 * e else h + 2 * e + σ

section layouts

variable {m d k x Y e : ℕ} {c h σ : ℤ}

theorem cnt_succ (h4 : 4 ≤ x) {g : ℕ} (hg : 3 ≤ g) :
    cnt x (g + 1) = cnt x g + if g = x - 1 ∨ g = x then 0 else 1 := by
  unfold cnt; split_ifs <;> omega

theorem layoutL (hd : d % 2 = 0) (hY : Y % 2 = 0 ∨ Y = 3) (Y3 : 3 ≤ Y) (hYx : Y + 2 ≤ x)
    (hx : x < d) (h8 : 8 ≤ d) (hkm : (2 * k + 1) ∣ m) (hk : 2 * k < m) (he : e < k)
    (hσ : σ = 1 ∨ σ = -1 ∧ 1 ≤ e) (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) (hc : ((2 * k + 1 : ℕ) : ℤ) ∣ c)
    {g₀ : ℕ} (h₀ : g₀ = if x = d - 1 then d - 3 else d - 1) :
    Layout m d k c (h + 2 * e) (if Y = 3 then h + 2 * e else h + 2 * e + σ) x Y 3 (x - 1) (x + 1)
      (rL h k e σ x g₀) where
  lo3 := le_rfl
  loY := Y3
  Yhi := by omega
  hiu := by omega
  ud := by omega
  hid := by omega
  x3 := by omega
  xd := hx
  xY := by omega
  cover g hg := by omega
  free := by unfold Used; omega
  side g h1 h2 h' := by
    unfold Used at h1 h2
    have h3 := cnt_succ (x := x) (by omega) (show 3 ≤ g by omega)
    rw [ite_eq_right (by omega)] at h3
    have g1 : g ≠ g₀ := by rw [h₀]; split_ifs <;> omega
    unfold rL at h'
    rw [ite_eq_right g1, h3] at h'
    have := small h' (by split_ifs <;> omega) (by split_ifs <;> omega)
    split_ifs at this <;> omega
  wrap hU i hi h' := by
    unfold Used at hU
    have h1 : ((2 * k + 1 : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hkm
    have h2 := Int.dvd_sub (Int.dvd_sub (h1.trans h') hh) hc
    rw [rL, ite_eq_left (by rw [h₀, ite_eq_right (by omega)])] at h2
    have := small h2 (by omega) (by omega)
    omega
  below hY' := by
    have g1 : Y - 1 ≠ g₀ := by rw [h₀]; split_ifs <;> omega
    rw [rL, ite_eq_right g1, ite_eq_left (by unfold cnt; split_ifs <;> omega)]
  above _ := by
    have g1 : Y ≠ g₀ := by rw [h₀]; split_ifs <;> omega
    rw [rL, ite_eq_right g1]
    unfold cnt
    split_ifs <;> first | rfl | omega

theorem layoutF (hd : d % 2 = 0) (hY : Y % 2 = 1) (Y3 : 5 ≤ Y) (hYx : Y + 2 ≤ x)
    (hx : x < d) (hkm : (2 * k + 1) ∣ m) (hk : 2 * k < m) (he : e < k)
    (hσ : σ = 1 ∨ σ = -1 ∧ 1 ≤ e) (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) (hc : ((2 * k + 1 : ℕ) : ℤ) ∣ c)
        :
    Layout m d k c (h + 2 * e) (h + 2 * e + σ) x Y 3 (x - 1) (x + 1) (rF h e σ x) where
  lo3 := le_rfl
  loY := by omega
  Yhi := by omega
  hiu := by omega
  ud := by omega
  hid := by omega
  x3 := by omega
  xd := hx
  xY := by omega
  cover g hg := by omega
  free := by unfold Used; omega
  side g h1 h2 h' := by
    unfold Used at h1 h2
    have h3 := cnt_succ (x := x) (by omega) (show 3 ≤ g by omega)
    rw [ite_eq_right (by omega)] at h3
    have h4 : g = 3 → cnt x g = 0 := fun h => by unfold cnt; split_ifs <;> omega
    unfold rF at h'
    rw [ite_eq_right (show ¬ g + 1 = 3 by omega), h3] at h'
    have := small h' (by split_ifs <;> omega) (by split_ifs <;> omega)
    split_ifs at this <;> omega
  wrap hU i hi h' := by
    unfold Used at hU
    have h1 : ((2 * k + 1 : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hkm
    have h2 := Int.dvd_sub (Int.dvd_sub (h1.trans h') hh) hc
    rw [rF, ite_eq_right (by omega), ite_eq_right (by unfold cnt; split_ifs <;> omega)] at h2
    have := small h2 (by omega) (by omega)
    omega
  below hY' := by
    rw [rF, ite_eq_right (by omega), ite_eq_left (by unfold cnt; split_ifs <;> omega)]
  above _ := by
    rw [rF, ite_eq_right (by omega), ite_eq_right (by unfold cnt; split_ifs <;> omega)]

end layouts

section fits

variable {A : Type v} [AddCommGroup A] {s : A} {m d k j x Y e : ℕ} {c c' h σ : ℤ} {p q : ℤ → A}

theorem chosen_zero {lo hi u : ℕ} {r : ℕ → ℤ} (hlo : 3 ≤ lo) (hu : lo ≤ u) (y : ℤ) :
    chosen m d k lo hi u r 0 y ↔ Ev m k y := by
  simp only [chosen, Used]; constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [h, by omega, by omega]
  · exact fun h => Or.inl ⟨trivial, h⟩

theorem chosen_one {lo hi u : ℕ} {r : ℕ → ℤ} (hlo : 3 ≤ lo) (hu : lo ≤ u) (y : ℤ) :
    chosen m d k lo hi u r 1 y ↔ Od m k y := by
  simp only [chosen, Used]; constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    exacts [by omega, h, by omega]
  · exact fun h => Or.inr (Or.inl ⟨trivial, h⟩)

theorem chosen_late {lo hi u : ℕ} {r : ℕ → ℤ} {g : ℕ} (hg : 2 ≤ g) (y : ℤ) :
    chosen m d k lo hi u r g y ↔ Used d lo hi u g ∧ (m : ℤ) ∣ y - r g := by
  simp only [chosen]; constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
    exacts [by omega, by omega, h]
  · exact fun h => Or.inr (Or.inr h)

/-- The lone exchange last: one tour. -/
theorem connectedL (T : Tour s m d p c) (hd : d % 2 = 0) (h4 : 4 ≤ x) (hx : x < d) (h6 : 6 ≤ d)
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hg : Int.gcd c m = 2 * k + 1) (he : e < k)
    (hσ : σ = 1 ∨ σ = -1 ∧ 1 ≤ e) (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) {g₀ : ℕ}
    (h₀ : g₀ = if x = d - 1 then d - 3 else d - 1)
    (H : Heights m d c (chosen m d k 3 (x - 1) (x + 1) (rL h k e σ x g₀))) :
    (graph s p \ rungs s p (squares d c (chosen m d k 3 (x - 1) (x + 1) (rL h k e σ x g₀))) ⊔
      posts s p (squares d c (chosen m d k 3 (x - 1) (x + 1) (rL h k e σ x g₀)))).Connected := by
  have hg₀ : (x = d - 1 ∧ g₀ = d - 3) ∨ (x ≠ d - 1 ∧ g₀ = d - 1) := by
    rw [h₀]; split_ifs <;> omega
  clear h₀
  refine connected_of_labels T H (by omega) hm fun β per wrap straight turn =>
    rows_extra β _ (g₀ := g₀) (h := h) hk (by omega) hg per wrap straight turn
      (chosen_zero le_rfl (by omega)) (chosen_one le_rfl (by omega)) hh (by omega) (by omega)
      (fun y => ?_) (fun g h1 h2 y => ?_) (fun g => if cnt x g % 2 = 1 then some e else none)
      (ite_eq_right (by rw [cnt, ite_eq_left (by omega)]; decide))
      (ite_eq_right (by unfold cnt; split_ifs <;> omega)) fun g h1 h2 => ?_
  · rw [chosen_late (by omega), rL, ite_eq_left rfl]
    exact and_iff_right (by unfold Used; omega)
  · rw [chosen_late (by omega)]
    rintro ⟨h3, -⟩
    unfold Used at h3; omega
  · have ch := fun y => chosen_late (m := m) (d := d) (k := k) (lo := 3) (hi := x - 1)
      (u := x + 1) (r := rL h k e σ x g₀) h1 y
    by_cases hU : Used d 3 (x - 1) (x + 1) g
    · have hU' := hU
      unfold Used at hU'
      have h3 := cnt_succ (x := x) (by omega) (show 3 ≤ g by omega)
      rw [ite_eq_right (by omega)] at h3
      simp only [hU, true_and, rL, ite_eq_right (show g ≠ g₀ by omega)] at ch
      rcases Nat.mod_two_eq_zero_or_one (cnt x g) with h4 | h4
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact Trans.first _ he fun y => by rw [ch, ite_eq_left h4]
      · rw [ite_eq_left h4, ite_eq_right (by omega)]
        rcases hσ with rfl | ⟨rfl, e1⟩
        · exact Trans.second _ he fun y => by rw [ch, ite_eq_right (by omega)]
        · exact Trans.second' _ e1 he fun y => by rw [ch, ite_eq_right (by omega)]; rfl
    · have h3 : cnt x (g + 1) = cnt x g := by
        unfold Used at hU; unfold cnt; split_ifs <;> omega
      rw [h3]
      exact Trans.idle _ fun y h' => hU ((ch y).1 h').1

/-- The lone exchange first: one tour. -/
theorem connectedF (T : Tour s m d p c) (hd : d % 2 = 0) (h7 : 7 ≤ x) (hx : x < d)
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hg : Int.gcd c m = 2 * k + 1) (he : e < k)
    (hσ : σ = 1 ∨ σ = -1 ∧ 1 ≤ e) (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h)
    (H : Heights m d c (chosen m d k 3 (x - 1) (x + 1) (rF h e σ x))) :
    (graph s p \ rungs s p (squares d c (chosen m d k 3 (x - 1) (x + 1) (rF h e σ x))) ⊔
      posts s p (squares d c (chosen m d k 3 (x - 1) (x + 1) (rF h e σ x)))).Connected := by
  obtain ⟨e', e1, e2, e3⟩ : ∃ e' : ℕ, (2 * e' : ℤ) = 2 * k - 1 - 2 * e - σ ∧ e' < k ∧
      (σ = 1 ∨ σ = -1 ∧ 1 ≤ e') := by
    rcases hσ with rfl | ⟨rfl, h1⟩
    · exact ⟨k - 1 - e, by omega, by omega, Or.inl rfl⟩
    · exact ⟨k - e, by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩
  refine connected_of_labels T H (by omega) hm fun β per wrap straight turn => ?_
  have key := rows_extra_first β _ (g₀ := 3) (h := h) hk (by omega) hg per wrap straight turn
      (chosen_zero le_rfl (by omega)) (chosen_one le_rfl (by omega)) hh (by omega) (by omega)
      (fun y => ?_) (fun g h1 h2 y => ?_)
      (fun g => if cnt x g % 2 = 0 then some e' else none)
      (ite_eq_right (by unfold cnt; split_ifs <;> omega))
      (ite_eq_right (by rw [cnt, ite_eq_left (by omega)]; decide)) fun g h1 h2 => ?_
  · intro g hgd y
    rw [key g hgd, key 1 (by omega) 0]
  · rw [chosen_late (by omega), rF, ite_eq_left rfl]
    exact and_iff_right (by unfold Used; omega)
  · rw [chosen_late (by omega)]
    rintro ⟨h3, -⟩
    unfold Used at h3; omega
  · have ch := fun y => chosen_late (m := m) (d := d) (k := k) (lo := 3) (hi := x - 1)
      (u := x + 1) (r := rF h e σ x) (show 2 ≤ g by omega) (2 * k - 1 - y - c)
    have neg : ∀ {a b : ℤ}, a = -b → ((m : ℤ) ∣ a ↔ (m : ℤ) ∣ b) := fun h => by
      rw [h, Int.dvd_neg]
    by_cases hU : Used d 3 (x - 1) (x + 1) g
    · have hU' := hU
      unfold Used at hU'
      have h3 := cnt_succ (x := x) (by omega) (show 3 ≤ g by omega)
      rw [ite_eq_right (by omega)] at h3
      simp only [hU, true_and, rF, ite_eq_right (show g ≠ 3 by omega)] at ch
      rcases Nat.mod_two_eq_zero_or_one (cnt x g) with h4 | h4
      · rw [ite_eq_right (by omega), ite_eq_left h4]
        exact Trans.first _ e2 fun y => by
          rw [ch, ite_eq_right (by omega)]; exact neg (by linarith)
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        rcases e3 with rfl | ⟨rfl, e4⟩
        · exact Trans.second _ e2 fun y => by
            rw [ch, ite_eq_left h4]; exact neg (by linarith)
        · exact Trans.second' _ e4 e2 fun y => by
            rw [ch, ite_eq_left h4]; exact neg (by linarith)
    · have h3 : cnt x (g + 1) = cnt x g := by
        unfold Used at hU; unfold cnt; split_ifs <;> omega
      rw [h3]
      exact Trans.idle _ fun y h' => hU ((ch y).1 h').1

/-- Every layout of `exists_place` fits. -/
theorem fits_even (hd : d % 2 = 0) (h8 : 8 ≤ d) (Y3 : 3 ≤ Y) (hYx : Y + 2 ≤ x) (hx : x < d)
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : (2 * k + 1) ∣ m) (hk' : 2 * k < m) (hj : 2 * j < m)
    (hg : Int.gcd c m = 2 * k + 1) (a b : ℤ) : Fits s m d k j c x Y a b := by
  obtain ⟨z, h, e, σ, hh, he, hσ, H⟩ := exists_heights_pair hk hk' hj a b
  have hc : ((2 * k + 1 : ℕ) : ℤ) ∣ c := by rw [← hg]; exact Int.gcd_dvd_left _ _
  by_cases hY : Y % 2 = 0 ∨ Y = 3
  · have P := layoutL (x := x) hd hY Y3 hYx hx h8 hkm hk' he hσ hh hc rfl
    refine ⟨z, _, _, _, _, _, _, P,
      fun _ T => connectedL T hd (by omega) hx (by omega) hm hk hg he hσ hh rfl (P.heights hk' hm),
          ?_⟩
    refine H.imp (And.imp_right fun h1 y hy => ?_) (And.imp_right fun h1 y hy => ?_) <;>
      obtain ⟨h2, h3⟩ := h1 y hy <;> refine ⟨h2, ?_⟩ <;> split_ifs <;> assumption
  · have P := layoutF (x := x) hd (by omega) (by omega) hYx hx hkm hk' he hσ hh hc
    exact ⟨z, _, _, _, _, _, _, P,
      fun _ T => connectedF T hd (by omega) hx hm hk hg he hσ hh (P.heights hk' hm), H⟩

/-- **Two bundles, each with an odd number of tours.** -/
theorem isHamiltonDecomposableInto_of_two_odd [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (h8 : 8 ≤ d) (hm : 3 ≤ m)
    (o₁ : Int.gcd c m % 2 = 1) (o₂ : Int.gcd c' m % 2 = 1)
    (D : Disjoint (graph s p) (graph s q)) (hA : Apart s p q)
    {G : SimpleGraph A} (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  by_cases g₁ : Int.gcd c m = 1
  · exact of_whole T T' (by omega) hm g₁ D hG
  by_cases g₂ : Int.gcd c' m = 1
  · exact of_whole T' T (by omega) hm g₂ D.symm (by rw [sup_comm (graph s q)]; exact hG)
  have odd : ∀ {c : ℤ}, Int.gcd c m % 2 = 1 → Int.gcd c m ≠ 1 → ∃ k, 1 ≤ k ∧ 2 * k < m ∧
      Int.gcd c m = 2 * k + 1 ∧ (2 * k + 1) ∣ m := by
    intro c h4 h1
    have h2 : Int.gcd c m ∣ m := by exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
    have h3 := Nat.le_of_dvd (by omega) h2
    have h5 : 2 * (Int.gcd c m / 2) + 1 = Int.gcd c m := by omega
    exact ⟨Int.gcd c m / 2, by omega, by omega, by omega, by rwa [h5]⟩
  obtain ⟨k, k1, k2, k3, k4⟩ := odd o₁ g₁
  obtain ⟨j, j1, j2, j3, -⟩ := odd o₂ g₂
  choose τ η hτ using fun i => T.surj (q i)
  obtain ⟨i, x1, x2⟩ := exists_long T T' hd (by omega) hA hτ
  -- the next step is not 0 or 1 long, and does not come back
  have n1 := not_short T T' (by omega) hA hτ (i + 1)
  have n2 : ¬ (d : ℤ) ∣ τ (i + 2) - τ i := by
    rintro ⟨n, hn⟩
    have h1 := hτ (i + 2)
    rw [show τ (i + 2) = τ i + n * d by linarith, T.pt_shift] at h1
    have h2 : pt s q (i + 2) 0 = pt s q i (η (i + 2) + n * c - η i) := by
      have := hτ i
      simp only [pt] at h1 this ⊢
      rw [h1, this]; module
    have := small (T'.inj h2) (by omega) (by omega)
    omega
  rw [add_assoc, one_add_one_eq_two] at n1
  have r3 := Int.emod_add_mul_ediv (τ (i + 1) - τ i) d
  have r4 := Int.emod_add_mul_ediv (τ (i + 2) - τ (i + 1)) d
  have b0 := Int.emod_nonneg (τ (i + 2) - τ (i + 1)) (show (d : ℤ) ≠ 0 by omega)
  have b1 := Int.emod_lt_of_pos (τ (i + 2) - τ (i + 1)) (show (0 : ℤ) < d by omega)
  generalize (τ (i + 1) - τ i) % (d : ℤ) = X at *
  generalize (τ (i + 1) - τ i) / (d : ℤ) = n at *
  generalize (τ (i + 2) - τ (i + 1)) % (d : ℤ) = B at *
  generalize (τ (i + 2) - τ (i + 1)) / (d : ℤ) = n' at *
  have B0 : B ≠ 0 := fun h => n1 0 (by omega) ⟨n', by rw [h] at r4; linarith⟩
  have B1 : B ≠ 1 := fun h => n1 1 (by omega) ⟨n', by rw [h] at r4; linarith⟩
  have B2 : B ≠ d - 1 := fun h => n1 (-1) (by omega) ⟨n' + 1, by rw [h] at r4; linarith⟩
  have B3 : X + B ≠ d := fun h => n2 ⟨n + n' + 1, by linarith⟩
  have go : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ X' Y' : ℤ, 1 ≤ Y' → Y' + 2 ≤ X' → X' ≤ d - 3 →
      (d : ℤ) ∣ ε * (τ (i + 1) - τ i) - X' → (d : ℤ) ∣ ε * (τ (i + 2) - τ i) - Y' →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
    intro ε hε X' Y' h1 h2 h3 h4 h5
    obtain ⟨x, rfl⟩ : ∃ x : ℕ, X' = x := ⟨X'.toNat, by omega⟩
    obtain ⟨y₀, rfl⟩ : ∃ x : ℕ, Y' = x := ⟨Y'.toNat, by omega⟩
    exact of_places T T' (by omega) hm k1 j1 k2 j2 j3 D hG hτ hε (ε' := 1) (Or.inl rfl) h4
      (by rwa [mul_one]) fun a b => fits_even hd h8 (by omega) (by omega) (by omega) hm k1 k4 k2
        j2 (by rw [gcd_sign hε, k3]) a b
  rcases lt_or_ge (X + B) (d : ℤ) with h | h
  · exact go (-1) (Or.inr rfl) (d - X) (d - X - B) (by omega) (by omega) (by omega)
      ⟨-n - 1, by linarith⟩ ⟨-n - n' - 1, by linarith⟩
  · exact go 1 (Or.inl rfl) X (X + B - d) (by omega) (by omega) (by omega)
      ⟨n, by linarith⟩ ⟨n + n' + 1, by linarith⟩

end fits

end LiftedTours
