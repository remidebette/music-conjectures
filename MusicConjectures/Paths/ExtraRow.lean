module

public import MusicConjectures.Paths.LiftedRows

/-!
# One more exchange after the block and the pairs

The rows of a bundle of `2 k + 1` closed tours (`LiftedRows.lean`): a block in the gaps 0 and 1,
then pairs of exchanges, then in the gap `g₀` one exchange at the heights `h + 2 k` and `h + 2 k + 1`,
between the last tour and the first, and nothing after it.

* `rows_extra`: the rows are one tour. The two pieces cut at the last exchange already have the
  label of the whole, so the exchange may be forgotten, and `rows_const` ends the proof.

The exchange between the last tour and the first is that of J. Liu, J. Combin. Theory Ser. B 88
(2003) 305–321, quoted by E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.8 p. 121.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- **A block, pairs, and one more exchange.** -/
theorem rows_extra (β : ℕ → ℤ → α) (S : ℕ → ℤ → Prop) {m d k g₀ : ℕ} {c h : ℤ}
    (hk : 1 ≤ k) (hm : 0 < m) (hg : Int.gcd c m = 2 * k + 1)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (wrap : ∀ y, β d y = β 0 (y + c))
    (straight : ∀ g < d, ∀ y, ¬ S g y → ¬ S g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < d, ∀ y, S g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (s0 : ∀ y, S 0 y ↔ ∃ i : ℕ, i < k ∧ (m : ℤ) ∣ y - 2 * i)
    (s1 : ∀ y, S 1 y ↔ ∃ i : ℕ, i < k ∧ (m : ℤ) ∣ y - (2 * i + 1))
    (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) (g2 : 2 ≤ g₀) (gd : g₀ < d)
    (sg : ∀ y, S g₀ y ↔ (m : ℤ) ∣ y - (h + 2 * k)) (late : ∀ g, g₀ < g → g < d → ∀ y, ¬ S g y)
    (st : ℕ → Option ℕ) (st2 : st 2 = none) (stg : st g₀ = none)
    (tr : ∀ g, 2 ≤ g → g < g₀ → Trans m k h (S g) (st g) (st (g + 1))) :
    ∀ g ≤ d, ∀ y, β g y = β 1 0 := by
  set M := β 1 0
  have dm : ((2 * k + 1 : ℕ) : ℤ) ∣ m := by rw [← hg]; exact Int.gcd_dvd_right c m
  have dc : ((2 * k + 1 : ℕ) : ℤ) ∣ c := by rw [← hg]; exact Int.gcd_dvd_left c m
  have hkm : 2 * k < m := by have := Int.le_of_dvd (by omega) dm; omega
  let W : ℤ → Prop := fun y => ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ ≤ 2 * k ∧ (m : ℤ) ∣ y - ρ
  have cls : ∀ ρ ρ' : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → 0 ≤ ρ' → ρ' ≤ 2 * k →
      ((2 * k + 1 : ℕ) : ℤ) ∣ ρ - ρ' → ρ = ρ' := fun ρ ρ' h1 h2 h3 h4 h5 => by
    have := small h5 (by push_cast; omega) (by push_cast; omega); omega
  have hit : ∀ (y ρ : ℤ), 0 ≤ ρ → ρ ≤ 2 * k → ((2 * k + 1 : ℕ) : ℤ) ∣ y - ρ →
      (W y → (m : ℤ) ∣ y - ρ) ∧ (W (y - h) → (m : ℤ) ∣ y - (h + ρ)) := by
    intro y ρ h1 h2 h3
    constructor <;> rintro ⟨ρ', h4, h5, h6⟩
    · rwa [cls ρ ρ' h1 h2 h4 h5 (by
        have := Int.dvd_sub (dm.trans h6) h3
        convert this using 1; ring)]
    · rw [cls ρ ρ' h1 h2 h4 h5 (by
        have := Int.dvd_add (Int.dvd_sub (dm.trans h6) h3) hh
        convert this using 1; ring)]
      convert h6 using 1; ring
  -- the rows that meet no exchange
  have a0 : ∀ y, ¬ W y → β 0 y = β 2 y := by
    intro y hy
    rw [straight 0 (by omega) y, straight 1 (by omega) y]
    · rw [s1]; rintro ⟨i, hi, h'⟩; exact hy ⟨2 * i + 1, by omega, by omega, h'⟩
    · rw [s1]; rintro ⟨i, hi, h'⟩
      exact hy ⟨2 * i + 2, by omega, by omega, by convert h' using 1; ring⟩
    · rw [s0]; rintro ⟨i, hi, h'⟩; exact hy ⟨2 * i, by omega, by omega, h'⟩
    · rw [s0]; rintro ⟨i, hi, h'⟩
      exact hy ⟨2 * i + 1, by omega, by omega, by convert h' using 1; ring⟩
  have no2 : ∀ g, 2 ≤ g → g < g₀ → ∀ y, ¬ W (y - h) → ¬ S g y ∧ ¬ S g (y - 1) := by
    intro g h1 h2 y hy
    have key : ∀ e : ℤ, 0 ≤ e → e ≤ 2 * k → ¬ (m : ℤ) ∣ y - (h + e) := fun e h3 h4 h' =>
      hy ⟨e, h3, h4, by convert h' using 1; ring⟩
    have t := tr g h1 h2
    generalize S g = Sg at t
    generalize st g = o, st (g + 1) = o' at t
    cases t with
    | idle o h3 => exact ⟨h3 _, h3 _⟩
    | first e he h3 =>
      rw [h3, h3]
      exact ⟨key _ (by omega) (by omega), fun h' => key (2 * e + 1) (by omega) (by omega) (by
        convert h' using 1; ring)⟩
    | second e he h3 =>
      rw [h3, h3]
      exact ⟨fun h' => key (2 * e + 1) (by omega) (by omega) (by convert h' using 1; ring),
        fun h' => key (2 * e + 2) (by omega) (by omega) (by convert h' using 1; ring)⟩
    | second' e e1 he h3 =>
      rw [h3, h3]
      exact ⟨fun h' => key (2 * e - 1) (by omega) (by omega) (by convert h' using 1; ring),
        fun h' => key (2 * e) (by omega) (by omega) (by convert h' using 1; ring)⟩
  have a2 : ∀ y, ¬ W (y - h) → β 2 y = β g₀ y := by
    intro y hy
    have : ∀ g, 2 ≤ g → g ≤ g₀ → β 2 y = β g y := by
      intro g h1
      induction g, h1 using Nat.le_induction with
      | base => intro _; rfl
      | succ g h1 ih =>
        intro h2
        obtain ⟨h3, h4⟩ := no2 g h1 (by omega) y hy
        rw [ih (by omega), straight g (by omega) y h3 h4]
    exact this g₀ g2 le_rfl
  have a3 : ∀ y, β (g₀ + 1) y = β d y := by
    intro y
    have : ∀ g, g₀ + 1 ≤ g → g ≤ d → β (g₀ + 1) y = β g y := by
      intro g h1
      induction g, h1 using Nat.le_induction with
      | base => intro _; rfl
      | succ g h1 ih =>
        intro h2
        rw [ih (by omega), straight g (by omega) y (late g (by omega) (by omega) _)
          (late g (by omega) (by omega) _)]
    exact this d (by omega) le_rfl
  have a4 : ∀ y, ¬ (m : ℤ) ∣ y - (h + 2 * k) → ¬ (m : ℤ) ∣ y - (h + (2 * k + 1)) →
      β g₀ y = β d y := by
    intro y h1 h2
    rw [straight g₀ gd y (by rwa [sg]) (by
      rw [sg]; intro h'; exact h2 (by convert h' using 1; ring)), a3]
  obtain ⟨u1, w1⟩ := turn g₀ gd (h + 2 * k) ((sg _).2 (by simp))
  rw [a3, a3] at w1
  rw [add_assoc] at u1 w1
  -- the block
  have t0 : ∀ i : ℕ, i < k → β 1 (2 * i) = β 1 (2 * i + 1) :=
    fun i hi => (turn 0 (by omega) _ ((s0 _).2 ⟨i, hi, by simp⟩)).2
  have t1 : ∀ i : ℕ, i < k → β 1 (2 * i + 1) = β 1 (2 * i + 2) ∧
      β 2 (2 * i + 1) = β 2 (2 * i + 2) := fun i hi => by
    have := turn 1 (by omega) _ ((s1 (2 * i + 1)).2 ⟨i, hi, by simp⟩)
    rwa [show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring] at this
  have c1 : ∀ i : ℕ, i ≤ k → β 1 (2 * i) = M := by
    intro i
    induction i with
    | zero => intro _; simp [M]
    | succ i ih =>
      intro hi
      rw [← ih (by omega), t0 i hi, (t1 i hi).1]
      congr 1
  have top : β 0 (2 * k) = M := by
    rw [straight 0 (by omega), c1 k le_rfl] <;> rw [s0] <;> rintro ⟨i, hi, h'⟩
    · have := small h' (by omega) (by omega); omega
    · have := small h' (by omega) (by omega); omega
  have bot : β 2 0 = M := by
    refine (straight 1 (by omega) 0 ?_ ?_).symm <;> rw [s1] <;> rintro ⟨i, hi, h'⟩
    · have := small h' (by omega) (by omega); omega
    · have := small ((Int.dvd_neg).2 h') (by omega) (by omega); omega
  -- after the last exchange: on to the last row of the block
  have wM : β d (h + 2 * k) = M := by
    have ex := exists_turns hm (c := c) (y := h + 2 * k) (z := 2 * k) (by
      rw [hg]; convert (Int.dvd_neg).2 hh using 1; ring)
    classical
    obtain ⟨n0, n1⟩ := Nat.find_spec ex
    set n := Nat.find ex
    have mn : ∀ l < n, 0 < l → ¬ (m : ℤ) ∣ h + 2 * k + l * c - 2 * k := fun l hl h0 h' =>
      Nat.find_min ex hl ⟨h0, h'⟩
    have go : ∀ l : ℕ, 1 ≤ l → l ≤ n → β d (h + 2 * k) = β 0 (h + 2 * k + l * c) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; rw [wrap]; simp
      | succ l hl ih =>
        intro hln
        have nz := mn l (by omega) (by omega)
        have ny : ¬ (m : ℤ) ∣ h + 2 * k + l * c - (h + 2 * k) := fun h' =>
          mn (n - l) (by omega) (by omega) (by
            have := Int.dvd_sub n1 h'
            push_cast [show l ≤ n by omega]
            convert this using 1; ring)
        have cl : ((2 * k + 1 : ℕ) : ℤ) ∣ h + 2 * k + l * c - 2 * k := by
          have := Int.dvd_add hh (Dvd.dvd.mul_left dc (l : ℤ))
          convert this using 1; ring
        obtain ⟨c1, c2⟩ := hit _ (2 * k) (by omega) le_rfl cl
        rw [ih (by omega), a0 _ fun h' => nz (c1 h'), a2 _ fun h' => ny (c2 h'), a4 _ ny, wrap]
        · congr 1; push_cast; ring
        · intro h'
          have h1 := Int.dvd_sub (dm.trans h') cl
          rw [show h + 2 * k + l * c - (h + (2 * k + 1)) - (h + 2 * k + l * c - 2 * k)
            = -(h + 1) by ring, Int.dvd_neg] at h1
          have h2 := Int.dvd_sub h1 hh
          rw [add_sub_cancel_left] at h2
          have := Int.le_of_dvd one_pos h2
          push_cast at this; omega
    rw [go n n0 le_rfl, per 0 _ _ n1, top]
  -- the first rows
  have notop : ∀ y, ((2 * k + 1 : ℕ) : ℤ) ∣ y → ¬ (m : ℤ) ∣ y - (h + 2 * k) := by
    intro y hy h'
    have h1 := Int.dvd_add (Int.dvd_sub (dm.trans h') hy) hh
    rw [show y - (h + 2 * k) - y + h = -(2 * k) by ring, Int.dvd_neg] at h1
    have := small h1 (by push_cast; omega) (by push_cast; omega)
    omega
  have wM' : ∀ y, (m : ℤ) ∣ y - (h + (2 * k + 1)) → β d y = M := fun y hy => by
    rw [per d _ _ hy, ← w1, wM]
  have h0 : β 2 h = M := by
    by_cases hz : (m : ℤ) ∣ h
    · rw [per 2 h 0 (by simpa using hz), bot]
    have ex := exists_turns hm (c := c) (y := 0) (z := h) (by rw [hg]; simpa using hh)
    classical
    obtain ⟨n0, n1⟩ := Nat.find_spec ex
    set n := Nat.find ex
    have mn : ∀ l < n, 0 < l → ¬ (m : ℤ) ∣ 0 + l * c - h := fun l hl h0 h' =>
      Nat.find_min ex hl ⟨h0, h'⟩
    have cl : ∀ l : ℕ, ((2 * k + 1 : ℕ) : ℤ) ∣ 0 + l * c := fun l => by
      rw [zero_add]; exact Dvd.dvd.mul_left dc (l : ℤ)
    have pass : ∀ l < n, β 2 (0 + l * c) = β d (0 + l * c) ∨ β d (0 + l * c) = M := by
      intro l hl
      by_cases h1 : (m : ℤ) ∣ 0 + l * c - (h + (2 * k + 1))
      · exact Or.inr (wM' _ h1)
      refine Or.inl ?_
      rw [a2 _ fun h' => ?_, a4 _ (notop _ (cl l)) h1]
      have h2 := (hit _ 0 le_rfl (by omega) (by simpa using cl l)).2 h'
      rw [add_zero] at h2
      rcases Nat.eq_zero_or_pos l with rfl | h3
      · exact hz (by rw [← Int.dvd_neg]; simpa using h2)
      · exact mn l hl h3 h2
    have go : ∀ l : ℕ, 1 ≤ l → l ≤ n → β 0 (0 + l * c) = M := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base =>
        intro _
        have := pass 0 (by omega)
        rw [show (0 : ℤ) + ((0 : ℕ) : ℤ) * c = 0 by simp, bot] at this
        rw [Nat.cast_one, one_mul, ← wrap]
        exact this.elim Eq.symm id
      | succ l hl ih =>
        intro hln
        have h1 : β 2 (0 + l * c) = M := by
          by_cases h2 : W (0 + l * c)
          · have := (hit _ 0 le_rfl (by omega) (by simpa using cl l)).1 h2
            rw [per 2 _ _ this, bot]
          · rw [← a0 _ h2, ih (by omega)]
        have h3 := pass l (by omega)
        rw [h1] at h3
        rw [show (0 : ℤ) + ((l + 1 : ℕ) : ℤ) * c = 0 + l * c + c by push_cast; ring, ← wrap]
        exact h3.elim Eq.symm id
    rw [← per 2 _ _ n1]
    by_cases h2 : W (0 + n * c)
    · have := (hit _ 0 le_rfl (by omega) (by simpa using cl n)).1 h2
      rw [per 2 _ _ this, bot]
    · rw [← a0 _ h2, go n n0 le_rfl]
  -- the window of the pairs, seen from the block
  have A : ∀ ρ : ℤ, 1 ≤ ρ → ρ ≤ 2 * k → β 2 ρ = β 2 (h + ρ) := by
    intro ρ r1 r2
    by_cases hz : (m : ℤ) ∣ h
    · exact per _ _ _ (by rw [show ρ - (h + ρ) = -h by ring]; exact (Int.dvd_neg).2 hz)
    have ex := exists_turns hm (c := c) (y := ρ) (z := h + ρ) (by rw [hg]; simpa using hh)
    classical
    obtain ⟨n0, n1⟩ := Nat.find_spec ex
    set n := Nat.find ex
    have mn : ∀ l < n, 0 < l → ¬ (m : ℤ) ∣ ρ + l * c - (h + ρ) := fun l hl h0 h' =>
      Nat.find_min ex hl ⟨h0, h'⟩
    have cl : ∀ l : ℕ, ((2 * k + 1 : ℕ) : ℤ) ∣ ρ + l * c - ρ := fun l => by
      rw [add_sub_cancel_left]; exact Dvd.dvd.mul_left dc (l : ℤ)
    have nw : ∀ l < n, ¬ W (ρ + l * c - h) := fun l hl h' => by
      have h2 := (hit _ ρ (by omega) r2 (cl l)).2 h'
      rcases Nat.eq_zero_or_pos l with rfl | h3
      · exact hz (by rw [← Int.dvd_neg]; convert h2 using 1; push_cast; ring)
      · exact mn l hl h3 h2
    have pass : ∀ l < n, β 2 (ρ + l * c) = β d (ρ + l * c) := by
      intro l hl
      rw [a2 _ (nw l hl), a4]
      · exact fun h' => nw l hl ⟨2 * k, by omega, le_rfl, by convert h' using 1; ring⟩
      · intro h'
        have h1 := Int.dvd_add (Int.dvd_sub (dm.trans h') (cl l)) hh
        rw [show ρ + l * c - (h + (2 * k + 1)) - (ρ + l * c - ρ) + h = ρ - (2 * k + 1) by ring]
          at h1
        have := small h1 (by push_cast; omega) (by push_cast; omega)
        omega
    have go : ∀ l : ℕ, 1 ≤ l → l ≤ n → β 0 (ρ + l * c) = β 2 ρ := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base =>
        intro _
        have := pass 0 (by omega)
        rw [show ρ + ((0 : ℕ) : ℤ) * c = ρ by simp] at this
        rw [this, wrap]; simp
      | succ l hl ih =>
        intro hln
        have h1 : β 2 (ρ + l * c) = β 2 ρ := by
          by_cases h2 : W (ρ + l * c)
          · exact per 2 _ _ ((hit _ ρ (by omega) r2 (cl l)).1 h2)
          · rw [← a0 _ h2, ih (by omega)]
        rw [← h1, pass l (by omega), wrap]
        congr 1; push_cast; ring
    rw [← per 2 _ _ n1]
    by_cases h2 : W (ρ + n * c)
    · exact (per 2 _ _ ((hit _ ρ (by omega) r2 (cl n)).1 h2)).symm
    · rw [← a0 _ h2, go n n0 le_rfl]
  -- the pairs keep the first row
  let R : ℕ → ℤ → α := fun g ρ => β g (h + ρ)
  have ph : ∀ g, 2 ≤ g → g ≤ g₀ → Phase k M (R g) (st g) := by
    intro g h1
    induction g, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [st2]
      refine ⟨by simpa [R] using h0, fun i hi => ?_⟩
      show β 2 (h + (2 * i + 1)) = β 2 (h + (2 * i + 2))
      rw [← A _ (by omega) (by omega), ← A _ (by omega) (by omega), (t1 i hi).2]
    | succ g h1 ih =>
      intro h2
      exact (ih (by omega)).next hkm (tr g h1 (by omega))
        (fun ρ => straight g (by omega) _)
        (fun ρ h' => by simpa only [R, add_assoc] using turn g (by omega) _ h')
  have r0 : β g₀ h = M := by
    have := ph g₀ g2 le_rfl
    rw [stg] at this
    simpa [R] using this.1
  -- the other side of the last exchange
  have uM : β g₀ (h + (2 * k + 1)) = M := by
    by_cases ht : (m : ℤ) ∣ 2 * k + 1
    · rw [per g₀ _ h (by simpa using ht), r0]
    have cl : ∀ l : ℕ, ((2 * k + 1 : ℕ) : ℤ) ∣ 0 + l * c := fun l => by
      rw [zero_add]; exact Dvd.dvd.mul_left dc (l : ℤ)
    have go : ∀ l : ℕ, β 2 (0 + l * c) = M ∧ β d (0 + l * c) = M := by
      intro l
      have step : β 2 (0 + l * c) = M → β d (0 + l * c) = M := by
        intro h2
        by_cases h1 : (m : ℤ) ∣ 0 + l * c - (h + (2 * k + 1))
        · exact wM' _ h1
        rw [← a4 _ (notop _ (cl l)) h1]
        by_cases h3 : W (0 + l * c - h)
        · have := (hit _ 0 le_rfl (by omega) (by simpa using cl l)).2 h3
          rw [add_zero] at this
          rw [per g₀ _ _ this, r0]
        · rw [← a2 _ h3, h2]
      suffices β 2 (0 + l * c) = M from ⟨this, step this⟩
      clear step
      induction l with
      | zero => simpa using bot
      | succ l ih =>
        by_cases h2 : W (0 + ((l + 1 : ℕ) : ℤ) * c)
        · rw [per 2 _ _ ((hit _ 0 le_rfl (by omega) (by simpa using cl (l + 1))).1 h2), bot]
        rw [← a0 _ h2, show (0 : ℤ) + ((l + 1 : ℕ) : ℤ) * c = 0 + l * c + c by push_cast; ring,
          ← wrap]
        by_cases h1 : (m : ℤ) ∣ 0 + l * c - (h + (2 * k + 1))
        · exact wM' _ h1
        rw [← a4 _ (notop _ (cl l)) h1]
        by_cases h3 : W (0 + l * c - h)
        · have := (hit _ 0 le_rfl (by omega) (by simpa using cl l)).2 h3
          rw [add_zero] at this
          rw [per g₀ _ _ this, r0]
        · rw [← a2 _ h3, ih]
    obtain ⟨n, -, hn⟩ := exists_turns hm (c := c) (y := 0) (z := h + (2 * k + 1)) (by
      rw [hg, sub_zero]; exact Int.dvd_add hh (by push_cast; exact dvd_refl _))
    rw [← a2, ← per 2 _ _ hn, (go n).1]
    rintro ⟨ρ, h1, h2, h3⟩
    have h4 := dm.trans h3
    rw [show h + (2 * k + 1) - h - ρ = 2 * k + 1 - ρ by ring] at h4
    have h5 : ρ = 0 := by
      have := Int.dvd_sub h4 (dvd_refl ((2 * k + 1 : ℕ) : ℤ))
      rw [show 2 * (k : ℤ) + 1 - ρ - ((2 * k + 1 : ℕ) : ℤ) = -ρ by push_cast; ring, Int.dvd_neg]
        at this
      exact small this (by push_cast; omega) (by push_cast; omega)
    rw [h5] at h3
    exact ht (by convert h3 using 1; ring)
  -- without the last exchange
  refine rows_const β (fun g y => S g y ∧ g ≠ g₀) (by omega) hk hm hg per wrap
    (fun g hgd y h1 h2 => ?_) (fun g hgd y h1 => turn g hgd y h1.1) (fun y => ?_) (fun y => ?_) hh
    (fun g => if g ≤ g₀ then st g else none) (by rw [ite_eq_left g2, st2]) (ite_eq_right (by omega))
    fun g h1 h2 => ?_
  · by_cases h3 : g = g₀
    · subst h3
      by_cases h4 : S g y
      · have h5 := (sg y).1 h4
        rw [per _ _ _ h5, per (g + 1) _ _ h5, u1, uM, a3, wM]
      by_cases h5 : S g (y - 1)
      · have h6 : (m : ℤ) ∣ y - (h + (2 * k + 1)) := by
          convert (sg _).1 h5 using 1; ring
        rw [per _ _ _ h6, uM, a3, wM' _ h6]
      exact straight g hgd y h4 h5
    · exact straight g hgd y (fun h => h1 ⟨h, h3⟩) (fun h => h2 ⟨h, h3⟩)
  · rw [← s0]; exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
  · rw [← s1]; exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
  · rcases lt_trichotomy g g₀ with h3 | rfl | h3
    · rw [ite_eq_left h3.le, ite_eq_left (by omega)]
      have : (fun y => S g y ∧ g ≠ g₀) = S g := by
        funext y; exact propext ⟨And.left, fun h => ⟨h, h3.ne⟩⟩
      rw [this]
      exact tr g h1 h3
    · rw [ite_eq_left le_rfl, stg, ite_eq_right (by omega)]
      exact Trans.idle _ fun y h => h.2 rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Trans.idle _ fun y h => late g h3 h2 y h.1

end LiftedTours
