module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = 3` and `K = 6`

Covers the remaining `(3, 1)` band where `inv < d`, `N < 3 * inv`, and `5 * inv < 2 * N`
(with `N = m + 1`, `inv * (m - l) ≡ 1 (mod N)`, `d = N - inv`, `l + 6 < m`) by switching the
`K = 6` consecutive squares `(l + 1) (s - r), …, (l + 6) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_red_three_k6`**: reuses `farBlock`, `nearBlock`, and
  `balanceBlock` from `FibreCornerBlock.lean`.

The first (red) colour splits `{1, …, m - 1}` into three residue classes mod `3`: classes `1` and
`2` each split into two arcs (`1A, 1B` and `2A, 2B`), while class `0` splits into three arcs
(`0a, 0b, 0c`) in one of two orders depending on `2 * inv_r < N_r` vs `2 * inv_r > N_r`. In both
cases the seven bridges link all seven arcs into a single 7-cycle (`red_constRed3K6`), whose
total flip parity is `3 * N_r - 7 + 5 ≡ 1 (mod 2)` (`no_sideRed3K6`). The second (blue) colour
breaks the rotation of `N = m + 1` places into eight arcs linked in the single path
`a5 — a4 — a3 — a2 — a1 — a6 — a7 — a0` (`blue_constRed3K6`).

The method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B} {m l : ℕ}

namespace Corner

variable (C : Corner s r m l)
include C

/-- The first colour is a single cycle on the quotient after switching `K = 6` consecutive squares,
when `gcd(m - l, m - 1) = 3` and `l + 6 < m`. -/
theorem red_constRed3K6 {α : Type*} (F : B → α)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (hK : l + 6 < m)
    (hs : ∀ x ∈ farBlock s r l 6, F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l 6, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have dP : 3 ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have dM : 3 ∣ m - 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m - 1)
  have dL : 3 ∣ l - 1 := by
    have : m - 1 = (m - l) + (l - 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 3) ((m - 1) / 3) := by
    have hmul : ((m - l) / 3).gcd ((m - 1) / 3) * 3 = 3 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, gM]
    change ((m - l) / 3).gcd ((m - 1) / 3) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3) (by rwa [one_mul])
  set N := (m - 1) / 3 with hN
  set p := (m - l) / 3 with hp
  have hNg : 3 * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : 3 * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hN_ge3 : 3 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have sq_s : ∀ j, 1 ≤ j → j ≤ 6 → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 6 → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rw [C.add_close, C.mod, show l + j + m - l = j + m by omega, Nat.add_mod_right, ← C.mod] at h
    exact h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl (by omega)
    simpa using h.trans h1
  have top_eq : F (7 • (s - r)) = F (6 • (s - r)) := by
    have h1 := sq_r 6 (by omega) le_rfl
    have h2 := hs ((l + 6) • (s - r) + s)
      ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega)
    rw [C.s_s (by omega), show l + 6 + 1 - l = 7 by omega] at h2
    exact h2.trans h1.symm
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    have e := hs (k • (s - r) + r) (by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s', C.mem_farBlock_odd hK (by omega)]
      intro j _ e; omega)
    rw [add_assoc, add_comm r s, ← add_assoc, C.add_close,
      hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at e
    exact e
  have high : ∀ k, l + 6 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have bj : ∀ j, 1 ≤ j → j < 6 → F (j • (s - r)) = F ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    exact h1.trans (h2.trans (by congr 2))
  have step : ∀ i < m - 1, (∀ j, j ≤ 6 → i ≠ l - 1 + j) →
      F (((i + (m - l)) % (m - 1) + 1) • (s - r)) = F ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 6)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hgt : l + 6 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  set t0 := (l - 1) / 3 with ht0
  have hl1 : 3 * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have ht02_lt : t0 + 2 < N := by
    have : 3 * (t0 + 2) < 3 * N := by rw [Nat.mul_add, hl1, hNg]; omega
    omega
  have class_step : ∀ rem < 3, ∀ j < N, (∀ q ≤ 6, 3 * j + rem ≠ l - 1 + q) →
      F ((3 * ((j + p) % N) + rem + 1) • (s - r)) = F ((3 * j + rem + 1) • (s - r)) :=
    fun rem hrem j hj havoid => by
      have h := step (3 * j + rem) (by nlinarith) havoid
      have e : (3 * j + rem + (m - l)) % (m - 1) = 3 * ((j + p) % N) + rem := by
        rw [show 3 * j + rem + (m - l) = 3 * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + rem =
            (3 * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
            have := Nat.mod_lt (j + p) hNpos; nlinarith)]
      rwa [e] at h
  have : NeZero N := ⟨by omega⟩
  have hunit : IsUnit (p : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
  set inv_r : ℕ := ((↑hunit.unit⁻¹ : ZMod N)).val with hinv_r_def
  have hinv_r_lt : inv_r < N := ZMod.val_lt _
  have hinv_r : (inv_r * p) % N = 1 := by
    have hmul : (↑hunit.unit⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
      have := Units.inv_mul hunit.unit
      exact (congrArg ((↑hunit.unit⁻¹ : ZMod N) * ·) hunit.unit_spec).symm.trans this
    have h := (ZMod.natCast_eq_natCast_iff' (inv_r * p) 1 N).1 (by
      rw [Nat.cast_mul, hinv_r_def, ZMod.natCast_zmod_val, hmul, Nat.cast_one])
    rwa [Nat.mod_eq_of_lt (show 1 < N by omega)] at h
  have hinv_r_pos : 0 < inv_r := by
    by_contra h; rw [show inv_r = 0 by omega, zero_mul, Nat.zero_mod] at hinv_r; omega
  have inj_p : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  have surj_p : ∀ j < N, ∃ t < N, (t * p) % N = j := fun j hj => by
    let u := hunit.unit
    let t : ℕ := ((j : ZMod N) * (↑u⁻¹ : ZMod N)).val
    refine ⟨t, ZMod.val_lt _, ?_⟩
    have h := (ZMod.natCast_eq_natCast_iff' (t * p) j N).1 (by
      simp only [t, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]
      have hmul : (↑u⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
        have : (u : ZMod N) = (p : ZMod N) := hunit.unit_spec
        rw [← this, Units.inv_mul]
      rw [hmul, mul_one])
    rwa [Nat.mod_eq_of_lt hj] at h
  have pos_t0 : ((N - 1) * p) % N = t0 := by
    have h1 : (((N - 1) * p + p) : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)],
        Nat.mul_mod_right]
    have z : (((N - 1) * p : ℕ) : ZMod N) = ((t0 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((t0 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, ht0_next, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt ht0_lt] at this
  have pos_t01 : ((inv_r - 1) * p) % N = t0 + 1 := by
    have z : (((inv_r - 1) * p : ℕ) : ZMod N) = ((t0 + 1 : ℕ) : ZMod N) := by
      have z1 : (((inv_r - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show (inv_r - 1) * p + p = inv_r * p by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hinv_r_pos],
          ← ZMod.natCast_mod, hinv_r, Nat.cast_one]
      have z2 : ((t0 + 1 : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show t0 + 1 + p = (t0 + p) + 1 by omega, Nat.cast_add,
          ← ZMod.natCast_mod, ht0_next, Nat.cast_zero, zero_add, Nat.cast_one]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show t0 + 1 < N by omega)] at this
  have pos_t02 : (((2 * inv_r - 1) % N) * p) % N = t0 + 2 := by
    have h2 : 0 < 2 * inv_r := by omega
    have z : ((((2 * inv_r - 1) % N) * p : ℕ) : ZMod N) = ((t0 + 2 : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, ← Nat.cast_mul]
      have z1 : (((2 * inv_r - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 2 := by
        rw [← Nat.cast_add, show (2 * inv_r - 1) * p + p = 2 * (inv_r * p) by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h2]; ring,
          Nat.cast_mul, show ((inv_r * p : ℕ) : ZMod N) = 1 by
            rw [← ZMod.natCast_mod, hinv_r, Nat.cast_one], mul_one, Nat.cast_ofNat]
      have z2 : ((t0 + 2 : ℕ) : ZMod N) + (p : ZMod N) = 2 := by
        rw [← Nat.cast_add, show t0 + 2 + p = (t0 + p) + 2 by omega, Nat.cast_add,
          ← ZMod.natCast_mod, ht0_next, Nat.cast_zero, zero_add, Nat.cast_ofNat]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt ht02_lt] at this
  have pos_2inv : (((2 * inv_r) % N) * p) % N = 2 := by
    have z : ((((2 * inv_r) % N) * p : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, ← Nat.cast_mul, mul_assoc,
        Nat.cast_mul, show ((inv_r * p : ℕ) : ZMod N) = 1 by
          rw [← ZMod.natCast_mod, hinv_r, Nat.cast_one], mul_one]
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show 2 < N by omega)] at this
  -- Helpers for arcs in classes `1`, `2` (cuts `inv_r - 1`, `N - 1`) and `0` (also `(2*inv_r - 1) % N`).
  let g1 : ℕ → α := fun t => F ((3 * ((t * p) % N) + 2) • (s - r))
  let g2 : ℕ → α := fun t => F ((3 * ((t * p) % N) + 3) • (s - r))
  let g0 : ℕ → α := fun t => F ((3 * ((t * p) % N) + 1) • (s - r))
  have g1_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g1 ((t + 1) % N) = g1 t := by
    intro t ht h1 h2; dsimp only [g1]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 1 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 := by omega
      rcases this with he | he
      · exact h2 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
  have g2_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g2 ((t + 1) % N) = g2 t := by
    intro t ht h1 h2; dsimp only [g2]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 2 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 := by omega
      rcases this with he | he
      · exact h2 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
  have g0_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ (2 * inv_r - 1) % N → t ≠ N - 1 →
      g0 ((t + 1) % N) = g0 t := by
    intro t ht h1 h2 h3; dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 0 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 ∨ (t * p) % N = t0 + 2 := by omega
      rcases this with he | he | he
      · exact h3 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
      · exact h2 (inj_p t ht ((2 * inv_r - 1) % N) (Nat.mod_lt _ hNpos) (he.trans pos_t02.symm))
  have arc_of : ∀ {g : ℕ → α} (a b : ℕ), a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → g ((t + 1) % N) = g t) → g b = g a := by
    intro g a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := h b (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  have g1A : ∀ t ≤ inv_r - 1, g1 t = g1 0 := fun t ht =>
    arc_of 0 t (Nat.zero_le _) (by omega) fun u _ hu => g1_step u (by omega) (by omega) (by omega)
  have g1B : ∀ t, inv_r ≤ t → t < N → g1 t = g1 inv_r := fun t h1 h2 =>
    arc_of inv_r t h1 h2 fun u hu1 hu2 => g1_step u (by omega) (by omega) (by omega)
  have g2A : ∀ t ≤ inv_r - 1, g2 t = g2 0 := fun t ht =>
    arc_of 0 t (Nat.zero_le _) (by omega) fun u _ hu => g2_step u (by omega) (by omega) (by omega)
  have g2B : ∀ t, inv_r ≤ t → t < N → g2 t = g2 inv_r := fun t h1 h2 =>
    arc_of inv_r t h1 h2 fun u hu1 hu2 => g2_step u (by omega) (by omega) (by omega)
  -- Endpoint equalities for classes `1` and `2`:
  have h1A_e : g1 0 = g1 (inv_r - 1) := (g1A (inv_r - 1) le_rfl).symm
  have h1B_e : g1 inv_r = g1 (N - 1) := (g1B (N - 1) (by omega) (by omega)).symm
  have h2A_e : g2 0 = g2 (inv_r - 1) := (g2A (inv_r - 1) le_rfl).symm
  have h2B_e : g2 inv_r = g2 (N - 1) := (g2B (N - 1) (by omega) (by omega)).symm
  -- Rewrite endpoint values in terms of `F (k • d)`:
  have v1A_l : g1 0 = F (2 • (s - r)) := by simp [g1]
  have v1A_r : g1 (inv_r - 1) = F ((l + 4) • (s - r)) := by
    dsimp only [g1]; rw [pos_t01]; congr 2; omega
  have v1B_l : g1 inv_r = F (5 • (s - r)) := by dsimp only [g1]; rw [hinv_r]
  have v1B_r : g1 (N - 1) = F ((l + 1) • (s - r)) := by
    dsimp only [g1]; rw [pos_t0]; congr 2; omega
  have v2A_l : g2 0 = F (3 • (s - r)) := by simp [g2]
  have v2A_r : g2 (inv_r - 1) = F ((l + 5) • (s - r)) := by
    dsimp only [g2]; rw [pos_t01]; congr 2; omega
  have v2B_l : g2 inv_r = F (6 • (s - r)) := by dsimp only [g2]; rw [hinv_r]
  have v2B_r : g2 (N - 1) = F ((l + 2) • (s - r)) := by
    dsimp only [g2]; rw [pos_t0]; congr 2; omega
  -- Shared bridge equalities between `0a, 0b, 0c` and `1A, 1B, 2A, 2B`:
  have h1A_eq : F (2 • (s - r)) = F ((l + 4) • (s - r)) := v1A_l.symm.trans (h1A_e.trans v1A_r)
  have h1B_eq : F (5 • (s - r)) = F ((l + 1) • (s - r)) := v1B_l.symm.trans (h1B_e.trans v1B_r)
  have h2A_eq : F (3 • (s - r)) = F ((l + 5) • (s - r)) := v2A_l.symm.trans (h2A_e.trans v2A_r)
  have h2B_eq : F (6 • (s - r)) = F ((l + 2) • (s - r)) := v2B_l.symm.trans (h2B_e.trans v2B_r)
  -- Bridges: `1 = l + 2`, `2 = l + 3`, `3 = l + 4`, `4 = l + 5`, `5 = l + 6`, `6 = 7`, `l = l + 1`.
  have e_1_2B : F (1 • (s - r)) = F (6 • (s - r)) :=
    (by simpa using bj 1 le_rfl (by omega) : F (1 • (s - r)) = F ((l + 2) • (s - r))).trans
      h2B_eq.symm
  have e_6_7 : F (6 • (s - r)) = F (7 • (s - r)) := top_eq.symm
  have e_l_1B : F (l • (s - r)) = F ((l + 1) • (s - r)) := b0
  have e_1B_l6 : F ((l + 1) • (s - r)) = F ((l + 6) • (s - r)) :=
    h1B_eq.symm.trans (by simpa using bj 5 (by omega) (by omega))
  have e_1A_l3 : F ((l + 4) • (s - r)) = F ((l + 3) • (s - r)) :=
    h1A_eq.symm.trans (by simpa using bj 2 (by omega) (by omega))
  have e_2A_l4 : F ((l + 5) • (s - r)) = F ((l + 4) • (s - r)) :=
    h2A_eq.symm.trans (by simpa using bj 3 (by omega) (by omega))
  have e_4_2A : F (4 • (s - r)) = F ((l + 5) • (s - r)) :=
    by simpa using bj 4 (by omega) (by omega)
  -- Chain `4 = l + 5 = l + 4 = l + 3` and `l = l + 1 = 5 = l + 6` and `7 = 6 = l + 2 = 1`!
  have e_4_l3 : F (4 • (s - r)) = F ((l + 3) • (s - r)) :=
    e_4_2A.trans (e_2A_l4.trans e_1A_l3)
  have e_7_1 : F (7 • (s - r)) = F (1 • (s - r)) := e_6_7.symm.trans e_1_2B.symm
  have e_l6_1B : F ((l + 6) • (s - r)) = F ((l + 1) • (s - r)) := e_1B_l6.symm
  have h2inv_ne : 2 * inv_r ≠ N := by
    intro e
    have h := pos_2inv
    rw [e, Nat.mod_self, zero_mul, Nat.zero_mod] at h; omega
  have h_c0_all : ∀ j < N, F ((3 * j + 1) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := surj_p j hj
    change g0 t = F ((l + 1) • (s - r))
    rcases lt_or_gt_of_ne h2inv_ne with hlt | hgt
    · -- Case 1: `2 * inv_r < N` (`0a: [0, inv-1]`, `0b: [inv, 2*inv-1]`, `0c: [2*inv, N-1]`).
      have hm : (2 * inv_r - 1) % N = 2 * inv_r - 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (2 * inv_r) % N = 2 * inv_r := Nat.mod_eq_of_lt hlt
      have a0a : ∀ u ≤ inv_r - 1, g0 u = g0 0 := fun u hu =>
        arc_of 0 u (Nat.zero_le _) (by omega) fun w _ hw =>
          g0_step w (by omega) (by omega) (by rw [hm]; omega) (by omega)
      have a0b : ∀ u, inv_r ≤ u → u ≤ 2 * inv_r - 1 → g0 u = g0 inv_r := fun u h1 h2 =>
        arc_of inv_r u h1 (by omega) fun w hw1 hw2 =>
          g0_step w (by omega) (by omega) (by rw [hm]; omega) (by omega)
      have a0c : ∀ u, 2 * inv_r ≤ u → u < N → g0 u = g0 (2 * inv_r) := fun u h1 h2 =>
        arc_of (2 * inv_r) u h1 h2 fun w hw1 hw2 =>
          g0_step w (by omega) (by omega) (by rw [hm]; omega) (by omega)
      have v0_0 : g0 0 = F (1 • (s - r)) := by simp [g0]
      have v0_i1 : g0 (inv_r - 1) = F ((l + 3) • (s - r)) := by
        dsimp only [g0]; rw [pos_t01]; congr 2; omega
      have v0_i : g0 inv_r = F (4 • (s - r)) := by dsimp only [g0]; rw [hinv_r]
      have v0_2i1 : g0 (2 * inv_r - 1) = F ((l + 6) • (s - r)) := by
        dsimp only [g0]; rw [← hm, pos_t02]; congr 2; omega
      have v0_2i : g0 (2 * inv_r) = F (7 • (s - r)) := by
        dsimp only [g0]; rw [← hm2, pos_2inv]
      have v0_N : g0 (N - 1) = F (l • (s - r)) := by
        dsimp only [g0]; rw [pos_t0]; congr 2; omega
      have h0c : g0 (2 * inv_r) = F ((l + 1) • (s - r)) := by
        rw [← a0c (N - 1) (by omega) (by omega), v0_N, e_l_1B]
      have h0a : g0 0 = F ((l + 1) • (s - r)) := by rw [v0_0, ← e_7_1, ← v0_2i, h0c]
      have h0b : g0 inv_r = F ((l + 1) • (s - r)) := by
        rw [v0_i, e_4_l3, ← v0_i1, a0a (inv_r - 1) le_rfl, h0a]
      rcases le_or_gt t (inv_r - 1) with h1 | h1
      · rw [a0a t h1, h0a]
      · rcases le_or_gt t (2 * inv_r - 1) with h2 | h2
        · rw [a0b t (by omega) h2, h0b]
        · rw [a0c t (by omega) ht, h0c]
    · -- Case 2: `2 * inv_r > N` (`0a: [0, 2*inv-N-1]`, `0b: [2*inv-N, inv-1]`, `0c: [inv, N-1]`).
      have hm : (2 * inv_r - 1) % N = 2 * inv_r - N - 1 := by
        rw [show 2 * inv_r - 1 = (2 * inv_r - N - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hm2 : (2 * inv_r) % N = 2 * inv_r - N := by
        conv_lhs => rw [show 2 * inv_r = (2 * inv_r - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have a0a : ∀ u ≤ 2 * inv_r - N - 1, g0 u = g0 0 := fun u hu =>
        arc_of 0 u (Nat.zero_le _) (by omega) fun w _ hw =>
          g0_step w (by omega) (by omega) (by rw [hm]; omega) (by omega)
      have a0b : ∀ u, 2 * inv_r - N ≤ u → u ≤ inv_r - 1 → g0 u = g0 (2 * inv_r - N) :=
        fun u h1 h2 =>
          arc_of (2 * inv_r - N) u h1 (by omega) fun w hw1 hw2 =>
            g0_step w (by omega) (by omega) (by rw [hm]; omega) (by omega)
      have a0c : ∀ u, inv_r ≤ u → u < N → g0 u = g0 inv_r := fun u h1 h2 =>
        arc_of inv_r u h1 h2 fun w hw1 hw2 =>
          g0_step w (by omega) (by omega) (by rw [hm]; omega) (by omega)
      have v0_0 : g0 0 = F (1 • (s - r)) := by simp [g0]
      have v0_2i1 : g0 (2 * inv_r - N - 1) = F ((l + 6) • (s - r)) := by
        dsimp only [g0]; rw [← hm, pos_t02]; congr 2; omega
      have v0_2i : g0 (2 * inv_r - N) = F (7 • (s - r)) := by
        dsimp only [g0]; rw [← hm2, pos_2inv]
      have v0_i1 : g0 (inv_r - 1) = F ((l + 3) • (s - r)) := by
        dsimp only [g0]; rw [pos_t01]; congr 2; omega
      have v0_i : g0 inv_r = F (4 • (s - r)) := by dsimp only [g0]; rw [hinv_r]
      have v0_N : g0 (N - 1) = F (l • (s - r)) := by
        dsimp only [g0]; rw [pos_t0]; congr 2; omega
      have h0c : g0 inv_r = F ((l + 1) • (s - r)) := by
        rw [← a0c (N - 1) (by omega) (by omega), v0_N, e_l_1B]
      have h0a : g0 0 = F ((l + 1) • (s - r)) := by
        rw [← a0a (2 * inv_r - N - 1) le_rfl, v0_2i1, e_l6_1B]
      have h0b : g0 (2 * inv_r - N) = F ((l + 1) • (s - r)) := by
        rw [v0_2i, e_7_1, ← v0_0, h0a]
      rcases le_or_gt t (2 * inv_r - N - 1) with h1 | h1
      · rw [a0a t h1, h0a]
      · rcases le_or_gt t (inv_r - 1) with h2 | h2
        · rw [a0b t (by omega) h2, h0b]
        · rw [a0c t (by omega) ht, h0c]
  have h_c1_all : ∀ j < N, F ((3 * j + 2) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := surj_p j hj
    change g1 t = F ((l + 1) • (s - r))
    rcases le_or_gt t (inv_r - 1) with h1 | h1
    · rw [g1A t h1, v1A_l, h1A_eq, e_1A_l3, ← e_4_l3]
      have := h_c0_all 1 (by omega); simpa using this
    · rw [g1B t (by omega) ht, v1B_l, h1B_eq]
  have h_c2_all : ∀ j < N, F ((3 * j + 3) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := surj_p j hj
    change g2 t = F ((l + 1) • (s - r))
    rcases le_or_gt t (inv_r - 1) with h1 | h1
    · rw [g2A t h1, v2A_l, h2A_eq, ← e_4_2A]
      have := h_c0_all 1 (by omega); simpa using this
    · rw [g2B t (by omega) ht, v2B_l, ← e_1_2B]
      have := h_c0_all 0 hNpos; simpa using this
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with hkz | hkpos
    · rw [hkz, zero_smul, zero_eq]
    · have hq : (k - 1) / 3 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
      have hr_eq : k = 3 * ((k - 1) / 3) + (k - 1) % 3 + 1 := by
        have := Nat.div_add_mod (k - 1) 3; omega
      rw [hr_eq]
      rcases (show (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 by omega) with h | h | h
      · rw [h]; exact h_c0_all _ hq
      · rw [h]; exact h_c1_all _ hq
      · rw [h]; exact h_c2_all _ hq
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + 6) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [← r_s' j, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨by omega, by omega⟩), even_]
      · have := sq_s (j - l + 1) (by omega) (by omega)
        rw [show l + (j - l + 1 - 1) = j by omega] at this
        exact this.trans (even_ _)
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · exact (sq_r 6 (by omega) le_rfl).symm.trans (even_ _)
      · rw [← hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun q hq => by omega),
          C.s_s (by omega), even_]

/-- The second colour is a single cycle on the quotient after switching `K = 6` consecutive squares,
when `gcd(m - l, m + 1) = 1`, `N < 3 * inv`, and `5 * inv < 2 * N` (`N = m + 1`, `l + 6 < m`). -/
theorem blue_constRed3K6 {α : Type*} (F : B → α)
    (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hN_lt : m + 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m + 1))
    (hK : l + 6 < m)
    (hs : ∀ x ∉ farBlock s r l 6, F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l 6, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  set N := m + 1 with hN
  set p := m - l with hp
  have inv_pos : 0 < inv := by omega
  have ip_z : ((inv : ℕ) : ZMod N) * (p : ZMod N) = 1 := by
    have : NeZero N := ⟨by omega⟩
    have := (ZMod.natCast_eq_natCast_iff' (inv * p) 1 N).2 (by
      rw [Nat.mod_eq_of_lt (show 1 < N by omega)]; exact hinv)
    simpa [Nat.cast_mul] using this
  have lp_z : ((l + 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
    have : NeZero N := ⟨by omega⟩
    rw [← Nat.cast_add, show l + 1 + p = N by omega, ← ZMod.natCast_mod, Nat.mod_self,
      Nat.cast_zero]
  have far_ : ∀ k ≤ l + 6, F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + 6 → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + 6 < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt'
    · exact hr _ fun h3 => by
        rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)] at h3; omega
    · exact hr _ fun h3 => by rw [C.mem_nearBlock hK hlt'] at h3; omega
  have step : ∀ i < N, (∀ j, j ≤ 7 → i ≠ l + j) →
      F (((i + p) % N) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h1 | h1
    · have hnr : i • (s - r) + s ∉ nearBlock s r l 6 := by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega
      rw [Nat.mod_eq_of_lt (show i + p < N by omega), show i + p = i + m - l by omega,
        ← C.add_close i, hr _ hnr, far_ i (by omega)]
    · have hgt : l + 7 < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      have h5 : i • (s - r) + r ∉ nearBlock s r l 6 := by
        obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rw [hi', r_s', C.mem_nearBlock_odd hK (by omega)]; omega
      rw [← near_ i (by omega) (by omega), ← hr _ h5, C.r_r (by omega),
        show i + p = i - l - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let f : ℕ → α := fun t => F (((t * p) % N) • (s - r))
  have f_step : ∀ t < N, (∀ j, j ≤ 7 → (t * p) % N ≠ l + j) → f ((t + 1) % N) = f t := by
    intro t ht havoid; dsimp only [f]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact step _ (Nat.mod_lt _ (by omega)) havoid
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ 7 → (t * p) % N ≠ l + j) → f b = f a := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := f_step b (by omega) (h b (by omega) (by omega))
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have : NeZero N := ⟨by omega⟩
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  have pos_cut : ∀ q t : ℕ, t < N → q ≤ 7 →
      ((t : ZMod N) * (p : ZMod N) = ((l + q : ℕ) : ZMod N)) → (t * p) % N = l + q := by
    intro q t _ hq h
    have : NeZero N := ⟨by omega⟩
    have := (ZMod.natCast_eq_natCast_iff' (t * p) (l + q) N).1 (by rwa [Nat.cast_mul])
    rwa [Nat.mod_eq_of_lt (show l + q < N by omega)] at this
  have lp' : (l : ZMod N) + 1 + (p : ZMod N) = 0 := by simpa [Nat.cast_add] using lp_z
  -- Eight sorted cuts:
  -- `c0 = 3*inv - 1 - N` (j=4), `c1 = 6*inv - 1 - 2*N` (j=7), `c2 = inv - 1` (j=2),
  -- `c3 = 4*inv - 1 - N` (j=5), `c4 = N - 1 - inv` (j=0), `c5 = 2*inv - 1` (j=3),
  -- `c6 = 5*inv - 1 - N` (j=6), `c7 = N - 1` (j=1).
  set c0 := 3 * inv - 1 - N
  set c1 := 6 * inv - 1 - 2 * N
  set c2 := inv - 1
  set c3 := 4 * inv - 1 - N
  set c4 := N - 1 - inv
  set c5 := 2 * inv - 1
  set c6 := 5 * inv - 1 - N
  set c7 := N - 1
  have pc : ∀ q k t : ℕ, t < N → q ≤ 7 →
      ((t : ZMod N) = (k : ZMod N) * (inv : ZMod N) - 1) →
      (k : ZMod N) = (q : ZMod N) - 1 →
      (t * p) % N = l + q := fun q k t ht hq ht_eq hk_eq =>
    pos_cut q t ht hq (by
      rw [ht_eq, sub_mul, one_mul, mul_assoc, ip_z, mul_one, hk_eq, Nat.cast_add]
      linear_combination -lp')
  have p0 : (c4 * p) % N = l + 0 := by
    have : NeZero N := ⟨by omega⟩
    exact pos_cut 0 c4 (by omega) (by omega) (by
      have h1 : (c4 : ZMod N) = -(inv : ZMod N) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
          Nat.cast_one]
        ring
      rw [h1, sub_mul, neg_mul, one_mul, ip_z, Nat.cast_add, Nat.cast_zero]
      linear_combination -lp')
  have p1 : (c7 * p) % N = l + 1 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 1 0 c7 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one, Nat.cast_zero,
        zero_mul, zero_sub]) (by simp)
  have p2 : (c2 * p) % N = l + 2 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 2 1 c2 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one, one_mul]) (by norm_num)
  have p3 : (c5 * p) % N = l + 3 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 3 2 c5 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]) (by norm_num)
  have p4 : (c0 * p) % N = l + 4 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 4 3 c0 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]) (by norm_num)
  have p5 : (c3 * p) % N = l + 5 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 5 4 c3 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]) (by norm_num)
  have p6 : (c6 * p) % N = l + 6 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 6 5 c6 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]) (by norm_num)
  have p7 : (c1 * p) % N = l + 7 := by
    have : NeZero N := ⟨by omega⟩
    exact pc 7 6 c1 (by omega) (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul 2 N, ZMod.natCast_self,
        mul_zero, sub_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]) (by norm_num)
  have pos_q : ∀ q, 1 ≤ q → q ≤ 6 → (((q * inv) % N) * p) % N = q := fun q _ hq2 => by
    have : NeZero N := ⟨by omega⟩
    have h := (ZMod.natCast_eq_natCast_iff' ((q * inv) % N * p) q N).1 (by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ip_z, mul_one])
    rwa [Nat.mod_eq_of_lt (show q < N by omega)] at h
  have avoid : ∀ u < N, u ≠ c0 → u ≠ c1 → u ≠ c2 → u ≠ c3 → u ≠ c4 → u ≠ c5 →
      u ≠ c6 → u ≠ c7 → ∀ j, j ≤ 7 → (u * p) % N ≠ l + j := by
    intro u hu h0' h1' h2' h3' h4' h5' h6' h7' j hj e
    match j, hj with
    | 0, _ => exact h4' (inj u hu c4 (by omega) (e.trans p0.symm))
    | 1, _ => exact h7' (inj u hu c7 (by omega) (e.trans p1.symm))
    | 2, _ => exact h2' (inj u hu c2 (by omega) (e.trans p2.symm))
    | 3, _ => exact h5' (inj u hu c5 (by omega) (e.trans p3.symm))
    | 4, _ => exact h0' (inj u hu c0 (by omega) (e.trans p4.symm))
    | 5, _ => exact h3' (inj u hu c3 (by omega) (e.trans p5.symm))
    | 6, _ => exact h6' (inj u hu c6 (by omega) (e.trans p6.symm))
    | 7, _ => exact h1' (inj u hu c1 (by omega) (e.trans p7.symm))
  -- Eight constant arcs:
  have a0 : ∀ t ≤ c0, f t = f c0 := fun t ht =>
    (arc t c0 ht (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a1 : ∀ t, c0 + 1 ≤ t → t ≤ c1 → f t = f c1 := fun t h1 h2 =>
    (arc t c1 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a2 : ∀ t, c1 + 1 ≤ t → t ≤ c2 → f t = f c2 := fun t h1 h2 =>
    (arc t c2 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a3 : ∀ t, c2 + 1 ≤ t → t ≤ c3 → f t = f c3 := fun t h1 h2 =>
    (arc t c3 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a4 : ∀ t, c3 + 1 ≤ t → t ≤ c4 → f t = f c4 := fun t h1 h2 =>
    (arc t c4 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a5 : ∀ t, c4 + 1 ≤ t → t ≤ c5 → f t = f c5 := fun t h1 h2 =>
    (arc t c5 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a6 : ∀ t, c5 + 1 ≤ t → t ≤ c6 → f t = f c6 := fun t h1 h2 =>
    (arc t c6 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  have a7 : ∀ t, c6 + 1 ≤ t → t ≤ c7 → f t = f c7 := fun t h1 h2 =>
    (arc t c7 h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).symm
  -- Bridges: `a5 — a4 — a3 — a2 — a1 — a6 — a7 — a0`:
  have b_step : ∀ j < 6, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + 6) • (s - r)) = F ((l + 7) • (s - r)) := by
    have h1 := near_ (l + 7) (by omega) (by omega)
    rw [r_s'] at h1
    rw [← h1, far_ (l + 6) le_rfl]
  have q1 : (1 * inv) % N = inv := by rw [one_mul, Nat.mod_eq_of_lt (by omega)]
  have q2 : (2 * inv) % N = 2 * inv := Nat.mod_eq_of_lt (by omega)
  have q3 : (3 * inv) % N = 3 * inv - N := by
    conv_lhs => rw [show 3 * inv = (3 * inv - N) + N by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have q4 : (4 * inv) % N = 4 * inv - N := by
    conv_lhs => rw [show 4 * inv = (4 * inv - N) + N by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have q5 : (5 * inv) % N = 5 * inv - N := by
    conv_lhs => rw [show 5 * inv = (5 * inv - N) + N by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have q6 : (6 * inv) % N = 6 * inv - 2 * N := by
    conv_lhs => rw [show 6 * inv = (6 * inv - 2 * N) + N * 2 by omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e_0 : f c4 = f inv := by
    dsimp only [f]; rw [p0, ← q1, pos_q 1 le_rfl (by omega)]; simpa using b_step 0 (by omega)
  have e_1 : f c7 = f (2 * inv) := by
    dsimp only [f]; rw [p1, ← q2, pos_q 2 (by omega) (by omega)]; simpa using b_step 1 (by omega)
  have e_2 : f c2 = f (3 * inv - N) := by
    dsimp only [f]; rw [p2, ← q3, pos_q 3 (by omega) (by omega)]; simpa using b_step 2 (by omega)
  have e_3 : f c5 = f (4 * inv - N) := by
    dsimp only [f]; rw [p3, ← q4, pos_q 4 (by omega) (by omega)]; simpa using b_step 3 (by omega)
  have e_4 : f c0 = f (5 * inv - N) := by
    dsimp only [f]; rw [p4, ← q5, pos_q 5 (by omega) (by omega)]; simpa using b_step 4 (by omega)
  have e_5 : f c3 = f (6 * inv - 2 * N) := by
    dsimp only [f]; rw [p5, ← q6, pos_q 6 (by omega) le_rfl]; simpa using b_step 5 (by omega)
  have e_last : f c6 = f c1 := by dsimp only [f]; rw [p6, p7]; exact b_last
  have h_a6 : f c6 = f c7 :=
    (a6 (2 * inv) (by omega) (by omega)).symm.trans e_1.symm
  have h_a0 : f c0 = f c7 :=
    e_4.trans (a7 (5 * inv - N) (by omega) (by omega))
  have h_a1 : f c1 = f c7 := e_last.symm.trans h_a6
  have h_a2 : f c2 = f c7 :=
    e_2.trans ((a1 (3 * inv - N) (by omega) (by omega)).trans h_a1)
  have h_a3 : f c3 = f c7 :=
    e_5.trans ((a2 (6 * inv - 2 * N) (by omega) (by omega)).trans h_a2)
  have h_a4 : f c4 = f c7 :=
    e_0.trans ((a3 inv (by omega) (by omega)).trans h_a3)
  have h_a5 : f c5 = f c7 :=
    e_3.trans ((a4 (4 * inv - N) (by omega) (by omega)).trans h_a4)
  have f_all : ∀ t < N, f t = f c7 := fun t ht => by
    rcases le_or_gt t c0 with h1 | h1
    · exact (a0 t h1).trans h_a0
    · rcases le_or_gt t c1 with h2 | h2
      · exact (a1 t (by omega) h2).trans h_a1
      · rcases le_or_gt t c2 with h3 | h3
        · exact (a2 t (by omega) h3).trans h_a2
        · rcases le_or_gt t c3 with h4 | h4
          · exact (a3 t (by omega) h4).trans h_a3
          · rcases le_or_gt t c4 with h5 | h5
            · exact (a4 t (by omega) h5).trans h_a4
            · rcases le_or_gt t c5 with h6 | h6
              · exact (a5 t (by omega) h6).trans h_a5
              · rcases le_or_gt t c6 with h7 | h7
                · exact (a6 t (by omega) h7).trans h_a6
                · exact a7 t (by omega) (by omega)
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < N := lt_of_lt_of_le (Nat.mod_lt j (by omega)) (by omega)
    have hsurj : ∀ i < N, ∃ t < N, (t * p) % N = i := fun i hi => by
      have : NeZero N := ⟨by omega⟩
      have hunit : IsUnit (p : ZMod N) := by
        rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
      let u := hunit.unit
      let t : ℕ := ((i : ZMod N) * (↑u⁻¹ : ZMod N)).val
      refine ⟨t, ZMod.val_lt _, ?_⟩
      have h := (ZMod.natCast_eq_natCast_iff' (t * p) i N).1 (by
        simp only [t, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]
        have hmul : (↑u⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
          have : (u : ZMod N) = (p : ZMod N) := hunit.unit_spec
          rw [← this, Units.inv_mul]
        rw [hmul, mul_one])
      rwa [Nat.mod_eq_of_lt hi] at h
    have key : ∀ i < N, F (i • (s - r)) = f c7 := fun i hi => by
      obtain ⟨t, ht, rfl⟩ := hsurj i hi
      exact f_all t ht
    exact (key k hk).trans (key (l + 1) (by omega)).symm
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + 6) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [far_ j (by omega), even_]
      · rw [far_ j (by omega), even_]
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · have h1 := near_ (l + 7) (by omega) (by omega)
        rw [r_s'] at h1
        rw [h1, even_]
      · rw [← hr _ (fun h => by rw [C.mem_nearBlock_odd hK hj] at h; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = 6` consecutive squares,
when `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 1`, `N < 3 * inv`, `5 * inv < 2 * N`, and
`l + 6 < m`. -/
theorem connectedRed3K6 (st : Steps s r)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hN_lt : m + 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m + 1))
    (hK : l + 6 < m) :
    (taken s r (farBlock s r l 6) (nearBlock s r l 6)).Connected ∧
      (taken s r (farBlock s r l 6)ᶜ (nearBlock s r l 6)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRed3K6 _ gM hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constRed3K6 _ cop inv hinv_lt hinv hN_lt h5inv hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **The first tour closes at `a` or `b`** after switching `K = 6` consecutive squares when
`gcd(m - l, m - 1) = 3`: the seven red arcs form a single cycle whose flip parity is
`3 * N_r - 7 + 5 ≡ 1 (mod 2)` in both cases `2 * inv_r < N_r` and `2 * inv_r > N_r`. -/
theorem no_sideRed3K6 {G : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool}
    (su : Side a b P u) (C : Corner (s : A ⧸ G) (r : A ⧸ G) m l) (even : m % 2 = 0)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (hK : l + 6 < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l 6 → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ G) ∈ nearBlock (s : A ⧸ G) r l 6 → u (z + r) = u z) :
    False := by
  have hl := C.lt
  have h0 := C.pos
  have dP : 3 ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have dM : 3 ∣ m - 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m - 1)
  have dL : 3 ∣ l - 1 := by
    have : m - 1 = (m - l) + (l - 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 3) ((m - 1) / 3) := by
    have hmul : ((m - l) / 3).gcd ((m - 1) / 3) * 3 = 3 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, gM]
    change ((m - l) / 3).gcd ((m - 1) / 3) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3) (by rwa [one_mul])
  set N := (m - 1) / 3 with hN
  set p := (m - l) / 3 with hp
  have hNg : 3 * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : 3 * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hN_ge3 : 3 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNodd : N % 2 = 1 := by
    have hmul : (3 * N) % 2 = 1 := by rw [hNg]; omega
    rw [Nat.mul_mod] at hmul; omega
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  have sq_s : ∀ j, 1 ≤ j → j ≤ 6 → u ((l + (j - 1)) • (s - r) + s) = u ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 6 → u (j • (s - r)) = !u ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    have e : (l + j) • (s - r) + s + r = j • (s - r) + spot a b κ := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        add_comm l j, add_smul]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have zero_eq : u 0 = !u ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel] at h
    have hneg : u (l • (s - r) + s) = !u (-r) := by
      have := congrArg u (show l • (s - r) + s = (-r) + spot a b κ by rw [← hκ]; abel)
      rwa [odd_] at this
    have h1 := sq_s 1 le_rfl (by omega)
    rw [Nat.sub_self, add_zero] at h1
    rw [h, ← h1, hneg, Bool.not_not]
  have top_eq : u (7 • (s - r)) = u (6 • (s - r)) := by
    have h1 := sq_r 6 (by omega) le_rfl
    have e : (l + 6) • (s - r) + s + s = 7 • (s - r) + spot a b κ := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 7 + l = (l + 6) + 1 by omega, succ_nsmul (s - r) (l + 6)]; abel
    have h3 := congrArg u e
    have h4 : u ((l + 6) • (s - r) + s) = !u (6 • (s - r)) := by
      have := congrArg (!·) h1; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this.symm
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have hkr : ((k • (s - r) + r : A) : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l 6 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change ((k' + 1) • ((s : A ⧸ G) - r) + r) ∈ farBlock (s : A ⧸ G) r l 6
      rw [show ((k' + 1) • ((s : A ⧸ G) - r) + r) = k' • ((s : A ⧸ G) - r) + s by
        rw [succ_nsmul]; abel, C.mem_farBlock_odd hK (by omega)]
      intro j _ e; omega
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ hkr, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 6 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)] at h3
    rw [← h3, Bool.not_not]
  have b0 : u (l • (s - r)) = u ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, hω, ← zero_add (spot a b ω), even_, zero_eq] at h1
    have := congrArg (!·) h1; simpa using this.symm
  have bj : ∀ j, 1 ≤ j → j < 6 → u ((l + j + 1) • (s - r)) = !u (j • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [show l + j + 1 = l + (j + 1) by omega, ← h2, h1, Bool.not_not]
  have step : ∀ i < m - 1, (∀ j, j ≤ 6 → i ≠ l - 1 + j) →
      u (((i + (m - l)) % (m - 1) + 1) • (s - r)) = !u ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 6)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
    · have hgt : l + 6 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
  set t0 := (l - 1) / 3 with ht0
  have hl1 : 3 * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have ht02_lt : t0 + 2 < N := by
    have : 3 * (t0 + 2) < 3 * N := by rw [Nat.mul_add, hl1, hNg]; omega
    omega
  have class_step : ∀ rem < 3, ∀ j < N, (∀ q ≤ 6, 3 * j + rem ≠ l - 1 + q) →
      u ((3 * ((j + p) % N) + rem + 1) • (s - r)) = !u ((3 * j + rem + 1) • (s - r)) :=
    fun rem hrem j hj havoid => by
      have h := step (3 * j + rem) (by nlinarith) havoid
      have e : (3 * j + rem + (m - l)) % (m - 1) = 3 * ((j + p) % N) + rem := by
        rw [show 3 * j + rem + (m - l) = 3 * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + rem =
            (3 * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
            have := Nat.mod_lt (j + p) hNpos; nlinarith)]
      rwa [e] at h
  have : NeZero N := ⟨by omega⟩
  have hunit : IsUnit (p : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
  set inv_r : ℕ := ((↑hunit.unit⁻¹ : ZMod N)).val with hinv_r_def
  have hinv_r_lt : inv_r < N := ZMod.val_lt _
  have hinv_r : (inv_r * p) % N = 1 := by
    have hmul : (↑hunit.unit⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
      have := Units.inv_mul hunit.unit
      exact (congrArg ((↑hunit.unit⁻¹ : ZMod N) * ·) hunit.unit_spec).symm.trans this
    have h := (ZMod.natCast_eq_natCast_iff' (inv_r * p) 1 N).1 (by
      rw [Nat.cast_mul, hinv_r_def, ZMod.natCast_zmod_val, hmul, Nat.cast_one])
    rwa [Nat.mod_eq_of_lt (show 1 < N by omega)] at h
  have hinv_r_pos : 0 < inv_r := by
    by_contra h; rw [show inv_r = 0 by omega, zero_mul, Nat.zero_mod] at hinv_r; omega
  have inj_p : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  have pos_t0 : ((N - 1) * p) % N = t0 := by
    have h1 : (((N - 1) * p + p) : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)],
        Nat.mul_mod_right]
    have z : (((N - 1) * p : ℕ) : ZMod N) = ((t0 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((t0 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, ht0_next, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt ht0_lt] at this
  have pos_t01 : ((inv_r - 1) * p) % N = t0 + 1 := by
    have z : (((inv_r - 1) * p : ℕ) : ZMod N) = ((t0 + 1 : ℕ) : ZMod N) := by
      have z1 : (((inv_r - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show (inv_r - 1) * p + p = inv_r * p by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hinv_r_pos],
          ← ZMod.natCast_mod, hinv_r, Nat.cast_one]
      have z2 : ((t0 + 1 : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show t0 + 1 + p = (t0 + p) + 1 by omega, Nat.cast_add,
          ← ZMod.natCast_mod, ht0_next, Nat.cast_zero, zero_add, Nat.cast_one]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show t0 + 1 < N by omega)] at this
  have pos_t02 : (((2 * inv_r - 1) % N) * p) % N = t0 + 2 := by
    have h2 : 0 < 2 * inv_r := by omega
    have z : ((((2 * inv_r - 1) % N) * p : ℕ) : ZMod N) = ((t0 + 2 : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, ← Nat.cast_mul]
      have z1 : (((2 * inv_r - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 2 := by
        rw [← Nat.cast_add, show (2 * inv_r - 1) * p + p = 2 * (inv_r * p) by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h2]; ring,
          Nat.cast_mul, show ((inv_r * p : ℕ) : ZMod N) = 1 by
            rw [← ZMod.natCast_mod, hinv_r, Nat.cast_one], mul_one, Nat.cast_ofNat]
      have z2 : ((t0 + 2 : ℕ) : ZMod N) + (p : ZMod N) = 2 := by
        rw [← Nat.cast_add, show t0 + 2 + p = (t0 + p) + 2 by omega, Nat.cast_add,
          ← ZMod.natCast_mod, ht0_next, Nat.cast_zero, zero_add, Nat.cast_ofNat]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt ht02_lt] at this
  have pos_2inv : (((2 * inv_r) % N) * p) % N = 2 := by
    have z : ((((2 * inv_r) % N) * p : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, ← Nat.cast_mul, mul_assoc,
        Nat.cast_mul, show ((inv_r * p : ℕ) : ZMod N) = 1 by
          rw [← ZMod.natCast_mod, hinv_r, Nat.cast_one], mul_one]
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show 2 < N by omega)] at this
  let g1 : ℕ → Bool := fun t => u ((3 * ((t * p) % N) + 2) • (s - r))
  let g2 : ℕ → Bool := fun t => u ((3 * ((t * p) % N) + 3) • (s - r))
  let g0 : ℕ → Bool := fun t => u ((3 * ((t * p) % N) + 1) • (s - r))
  have g1_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g1 ((t + 1) % N) = !g1 t := by
    intro t ht h1 h2; dsimp only [g1]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 1 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 := by omega
      rcases this with he | he
      · exact h2 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
  have g2_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g2 ((t + 1) % N) = !g2 t := by
    intro t ht h1 h2; dsimp only [g2]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 2 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 := by omega
      rcases this with he | he
      · exact h2 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
  have g0_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ (2 * inv_r - 1) % N → t ≠ N - 1 →
      g0 ((t + 1) % N) = !g0 t := by
    intro t ht h1 h2 h3; dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 0 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 ∨ (t * p) % N = t0 + 2 := by omega
      rcases this with he | he | he
      · exact h3 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
      · exact h2 (inj_p t ht ((2 * inv_r - 1) % N) (Nat.mod_lt _ hNpos) (he.trans pos_t02.symm))
  have flip_arc : ∀ {g : ℕ → Bool} (a b : ℕ), a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → g ((t + 1) % N) = !g t) →
      g b = (g a ^^ decide ((b - a) % 2 = 1)) := by
    intro g a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hs' := h b (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
        rcases Nat.mod_two_eq_zero_or_one (b - a) with h1 | h1
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases g a <;> rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases g a <;> rfl
  -- Flip equations for `1A, 1B, 2A, 2B`:
  have f1A : u ((l + 4) • (s - r)) = (u (2 • (s - r)) ^^ decide ((inv_r - 1) % 2 = 1)) := by
    have h := flip_arc (g := g1) 0 (inv_r - 1) (Nat.zero_le _) (by omega) fun u _ hu =>
      g1_step u (by omega) (by omega) (by omega)
    dsimp only [g1] at h
    rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add, Nat.sub_zero] at h
    simpa [show 3 * (t0 + 1) + 2 = l + 4 by omega] using h
  have f1B : u ((l + 1) • (s - r)) = (u (5 • (s - r)) ^^ decide ((N - 1 - inv_r) % 2 = 1)) := by
    have h := flip_arc (g := g1) inv_r (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      g1_step u (by omega) (by omega) (by omega)
    dsimp only [g1] at h; rw [pos_t0, hinv_r] at h
    simpa [show 3 * t0 + 2 = l + 1 by omega] using h
  have f2A : u ((l + 5) • (s - r)) = (u (3 • (s - r)) ^^ decide ((inv_r - 1) % 2 = 1)) := by
    have h := flip_arc (g := g2) 0 (inv_r - 1) (Nat.zero_le _) (by omega) fun u _ hu =>
      g2_step u (by omega) (by omega) (by omega)
    dsimp only [g2] at h
    rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add, Nat.sub_zero] at h
    simpa [show 3 * (t0 + 1) + 3 = l + 5 by omega] using h
  have f2B : u ((l + 2) • (s - r)) = (u (6 • (s - r)) ^^ decide ((N - 1 - inv_r) % 2 = 1)) := by
    have h := flip_arc (g := g2) inv_r (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      g2_step u (by omega) (by omega) (by omega)
    dsimp only [g2] at h; rw [pos_t0, hinv_r] at h
    simpa [show 3 * t0 + 3 = l + 2 by omega] using h
  -- Rewrite the 7 bridges directly in terms of `1, 2, 3, 4, 5, 6, 7, l`:
  have h1_l2 : u ((l + 2) • (s - r)) = !u (1 • (s - r)) := by simpa using bj 1 le_rfl (by omega)
  have h2_l3 : u ((l + 3) • (s - r)) = !u (2 • (s - r)) := by simpa using bj 2 (by omega) (by omega)
  have h3_l4 : u ((l + 4) • (s - r)) = !u (3 • (s - r)) := by simpa using bj 3 (by omega) (by omega)
  have h4_l5 : u ((l + 5) • (s - r)) = !u (4 • (s - r)) := by simpa using bj 4 (by omega) (by omega)
  have h5_l6 : u ((l + 6) • (s - r)) = !u (5 • (s - r)) := by simpa using bj 5 (by omega) (by omega)
  have h2inv_ne : 2 * inv_r ≠ N := by
    intro e
    have h := pos_2inv
    rw [e, Nat.mod_self, zero_mul, Nat.zero_mod] at h; omega
  -- Helper: XOR-parity of an arc sum mod 2 gives a contradiction whenever the flip count is odd.
  rcases lt_or_gt_of_ne h2inv_ne with hlt | hgt
  · -- Case 1: `2 * inv_r < N`.
    have hm : (2 * inv_r - 1) % N = 2 * inv_r - 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (2 * inv_r) % N = 2 * inv_r := Nat.mod_eq_of_lt hlt
    have f0a : u ((l + 3) • (s - r)) = (u (1 • (s - r)) ^^ decide ((inv_r - 1) % 2 = 1)) := by
      have h := flip_arc (g := g0) 0 (inv_r - 1) (Nat.zero_le _) (by omega) fun u _ hu =>
        g0_step u (by omega) (by omega) (by rw [hm]; omega) (by omega)
      dsimp only [g0] at h
      rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add, Nat.sub_zero] at h
      simpa [show 3 * (t0 + 1) + 1 = l + 3 by omega] using h
    have f0b : u ((l + 6) • (s - r)) = (u (4 • (s - r)) ^^ decide ((inv_r - 1) % 2 = 1)) := by
      have h := flip_arc (g := g0) inv_r (2 * inv_r - 1) (by omega) (by omega) fun u hu1 hu2 =>
        g0_step u (by omega) (by omega) (by rw [hm]; omega) (by omega)
      dsimp only [g0] at h
      rw [← hm, pos_t02, hinv_r, hm, show 2 * inv_r - 1 - inv_r = inv_r - 1 by omega] at h
      simpa [show 3 * (t0 + 2) + 1 = l + 6 by omega] using h
    have f0c : u (l • (s - r)) = (u (7 • (s - r)) ^^ decide ((N - 1 - 2 * inv_r) % 2 = 1)) := by
      have h := flip_arc (g := g0) (2 * inv_r) (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
        g0_step u (by omega) (by omega) (by rw [hm]; omega) (by omega)
      dsimp only [g0] at h; rw [pos_t0, ← hm2, pos_2inv, hm2] at h
      simpa [show 3 * t0 + 1 = l by omega] using h
    have h_l1 : u ((l + 1) • (s - r)) = u (l • (s - r)) := b0.symm
    have h_7 : u (7 • (s - r)) = u (6 • (s - r)) := top_eq
    generalize u (1 • (s - r)) = b1 at h1_l2 f0a
    generalize u (2 • (s - r)) = b2 at h2_l3 f1A
    generalize u (3 • (s - r)) = b3 at h3_l4 f2A
    generalize u (4 • (s - r)) = b4 at h4_l5 f0b
    generalize u (5 • (s - r)) = b5 at h5_l6 f1B
    generalize u (6 • (s - r)) = b6 at h_7 f2B
    generalize u (7 • (s - r)) = b7 at h_7 f0c
    generalize u (l • (s - r)) = bl at h_l1 f0c
    generalize u ((l + 1) • (s - r)) = bl1 at h_l1 f1B
    generalize u ((l + 2) • (s - r)) = bl2 at h1_l2 f2B
    generalize u ((l + 3) • (s - r)) = bl3 at h2_l3 f0a
    generalize u ((l + 4) • (s - r)) = bl4 at h3_l4 f1A
    generalize u ((l + 5) • (s - r)) = bl5 at h4_l5 f2A
    generalize u ((l + 6) • (s - r)) = bl6 at h5_l6 f0b
    rcases Nat.mod_two_eq_zero_or_one (inv_r - 1) with hp1 | hp1
    · have hp2 : (N - 1 - inv_r) % 2 = 1 := by omega
      have hp3 : (N - 1 - 2 * inv_r) % 2 = 0 := by omega
      have c1 : ¬ (inv_r - 1) % 2 = 1 := by omega
      have c3 : ¬ (N - 1 - 2 * inv_r) % 2 = 1 := by omega
      rw [decide_eq_false c1, Bool.xor_false] at f0a f0b f1A f2A
      rw [decide_eq_true hp2, Bool.xor_true] at f1B f2B
      rw [decide_eq_false c3, Bool.xor_false] at f0c
      -- Cycle: b1 -> bl3 -> b2 -> bl4 -> b3 -> bl5 -> b4 -> bl6 -> b5 -> bl1 -> bl -> b7 -> b6 -> bl2 -> !b1
      have : b1 = !b1 := by
        calc b1 = bl3 := f0a.symm
          _ = !b2 := h2_l3
          _ = !bl4 := by rw [f1A]
          _ = b3 := by rw [h3_l4, Bool.not_not]
          _ = bl5 := f2A.symm
          _ = !b4 := h4_l5
          _ = !bl6 := by rw [f0b]
          _ = b5 := by rw [h5_l6, Bool.not_not]
          _ = !bl1 := by rw [f1B, Bool.not_not]
          _ = !bl := by rw [h_l1]
          _ = !b7 := by rw [f0c]
          _ = !b6 := by rw [h_7]
          _ = bl2 := f2B.symm
          _ = !b1 := h1_l2
      cases b1 <;> simp at this
    · have hp2 : (N - 1 - inv_r) % 2 = 0 := by omega
      have hp3 : (N - 1 - 2 * inv_r) % 2 = 0 := by omega
      have c2 : ¬ (N - 1 - inv_r) % 2 = 1 := by omega
      have c3 : ¬ (N - 1 - 2 * inv_r) % 2 = 1 := by omega
      rw [decide_eq_true hp1, Bool.xor_true] at f0a f0b f1A f2A
      rw [decide_eq_false c2, Bool.xor_false] at f1B f2B
      rw [decide_eq_false c3, Bool.xor_false] at f0c
      have : b1 = !b1 := by
        calc b1 = !bl3 := by rw [f0a, Bool.not_not]
          _ = b2 := by rw [h2_l3, Bool.not_not]
          _ = !bl4 := by rw [f1A, Bool.not_not]
          _ = b3 := by rw [h3_l4, Bool.not_not]
          _ = !bl5 := by rw [f2A, Bool.not_not]
          _ = b4 := by rw [h4_l5, Bool.not_not]
          _ = !bl6 := by rw [f0b, Bool.not_not]
          _ = b5 := by rw [h5_l6, Bool.not_not]
          _ = bl1 := f1B.symm
          _ = bl := h_l1
          _ = b7 := f0c
          _ = b6 := h_7
          _ = bl2 := f2B.symm
          _ = !b1 := h1_l2
      cases b1 <;> simp at this
  · -- Case 2: `2 * inv_r > N`.
    have hm : (2 * inv_r - 1) % N = 2 * inv_r - N - 1 := by
      conv_lhs => rw [show 2 * inv_r - 1 = (2 * inv_r - N - 1) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (2 * inv_r) % N = 2 * inv_r - N := by
      conv_lhs => rw [show 2 * inv_r = (2 * inv_r - N) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have f0a : u ((l + 6) • (s - r)) =
        (u (1 • (s - r)) ^^ decide ((2 * inv_r - N - 1) % 2 = 1)) := by
      have h := flip_arc (g := g0) 0 (2 * inv_r - N - 1) (Nat.zero_le _) (by omega) fun u _ hu =>
        g0_step u (by omega) (by omega) (by rw [hm]; omega) (by omega)
      dsimp only [g0] at h
      rw [← hm, pos_t02, hm, zero_mul, Nat.zero_mod, mul_zero, zero_add, Nat.sub_zero] at h
      simpa [show 3 * (t0 + 2) + 1 = l + 6 by omega] using h
    have f0b : u ((l + 3) • (s - r)) =
        (u (7 • (s - r)) ^^ decide ((N - inv_r - 1) % 2 = 1)) := by
      have h := flip_arc (g := g0) (2 * inv_r - N) (inv_r - 1) (by omega) (by omega)
        fun u hu1 hu2 => g0_step u (by omega) (by omega) (by rw [hm]; omega) (by omega)
      dsimp only [g0] at h
      rw [pos_t01, ← hm2, pos_2inv, hm2, show inv_r - 1 - (2 * inv_r - N) = N - inv_r - 1 by omega] at h
      simpa [show 3 * (t0 + 1) + 1 = l + 3 by omega] using h
    have f0c : u (l • (s - r)) = (u (4 • (s - r)) ^^ decide ((N - 1 - inv_r) % 2 = 1)) := by
      have h := flip_arc (g := g0) inv_r (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
        g0_step u (by omega) (by omega) (by rw [hm]; omega) (by omega)
      dsimp only [g0] at h; rw [pos_t0, hinv_r] at h
      simpa [show 3 * t0 + 1 = l by omega] using h
    have h_l1 : u ((l + 1) • (s - r)) = u (l • (s - r)) := b0.symm
    have h_7 : u (7 • (s - r)) = u (6 • (s - r)) := top_eq
    generalize u (1 • (s - r)) = b1 at h1_l2 f0a
    generalize u (2 • (s - r)) = b2 at h2_l3 f1A
    generalize u (3 • (s - r)) = b3 at h3_l4 f2A
    generalize u (4 • (s - r)) = b4 at h4_l5 f0c
    generalize u (5 • (s - r)) = b5 at h5_l6 f1B
    generalize u (6 • (s - r)) = b6 at h_7 f2B
    generalize u (7 • (s - r)) = b7 at h_7 f0b
    generalize u (l • (s - r)) = bl at h_l1 f0c
    generalize u ((l + 1) • (s - r)) = bl1 at h_l1 f1B
    generalize u ((l + 2) • (s - r)) = bl2 at h1_l2 f2B
    generalize u ((l + 3) • (s - r)) = bl3 at h2_l3 f0b
    generalize u ((l + 4) • (s - r)) = bl4 at h3_l4 f1A
    generalize u ((l + 5) • (s - r)) = bl5 at h4_l5 f2A
    generalize u ((l + 6) • (s - r)) = bl6 at h5_l6 f0a
    rcases Nat.mod_two_eq_zero_or_one (inv_r - 1) with hp1 | hp1
    · have hp2 : (N - 1 - inv_r) % 2 = 1 := by omega
      have hp3 : (2 * inv_r - N - 1) % 2 = 0 := by omega
      have hp4 : (N - inv_r - 1) % 2 = 1 := by omega
      have c1 : ¬ (inv_r - 1) % 2 = 1 := by omega
      have c3 : ¬ (2 * inv_r - N - 1) % 2 = 1 := by omega
      rw [decide_eq_false c1, Bool.xor_false] at f1A f2A
      rw [decide_eq_true hp2, Bool.xor_true] at f0c f1B f2B
      rw [decide_eq_false c3, Bool.xor_false] at f0a
      rw [decide_eq_true hp4, Bool.xor_true] at f0b
      have : b1 = !b1 := by
        calc b1 = bl6 := f0a.symm
          _ = !b5 := h5_l6
          _ = bl1 := by rw [f1B]
          _ = bl := h_l1
          _ = !b4 := f0c
          _ = bl5 := by rw [h4_l5]
          _ = b3 := f2A
          _ = !bl4 := by rw [h3_l4, Bool.not_not]
          _ = !b2 := by rw [f1A]
          _ = bl3 := by rw [h2_l3]
          _ = !b7 := f0b
          _ = !b6 := by rw [h_7]
          _ = bl2 := by rw [f2B]
          _ = !b1 := h1_l2
      cases b1 <;> simp at this
    · have hp2 : (N - 1 - inv_r) % 2 = 0 := by omega
      have hp3 : (2 * inv_r - N - 1) % 2 = 0 := by omega
      have hp4 : (N - inv_r - 1) % 2 = 0 := by omega
      have c2 : ¬ (N - 1 - inv_r) % 2 = 1 := by omega
      have c3 : ¬ (2 * inv_r - N - 1) % 2 = 1 := by omega
      have c4 : ¬ (N - inv_r - 1) % 2 = 1 := by omega
      rw [decide_eq_true hp1, Bool.xor_true] at f1A f2A
      rw [decide_eq_false c2, Bool.xor_false] at f0c f1B f2B
      rw [decide_eq_false c3, Bool.xor_false] at f0a
      rw [decide_eq_false c4, Bool.xor_false] at f0b
      have : b1 = !b1 := by
        calc b1 = bl6 := f0a.symm
          _ = !b5 := h5_l6
          _ = !bl1 := by rw [f1B]
          _ = !bl := by rw [h_l1]
          _ = !b4 := by rw [f0c]
          _ = bl5 := by rw [h4_l5]
          _ = !b3 := f2A
          _ = bl4 := by rw [h3_l4]
          _ = !b2 := f1A
          _ = bl3 := by rw [h2_l3]
          _ = b7 := f0b
          _ = b6 := h_7
          _ = bl2 := f2B.symm
          _ = !b1 := h1_l2
      cases b1 <;> simp at this

/-- **A diagonal and one corner, `gcd(m - l, m - 1) = 3`, `N < 3 * inv`, and `5 * inv < 2 * N`**:
switching the six adjacent squares `(l + 1) (s - r), …, (l + 6) (s - r)` yields three Hamilton
cycles, where `N = m + 1`, `inv * (m - l) ≡ 1 (mod N)`, and `l + 6 < m`. -/
theorem isHamiltonDecomposableInto_of_corner_red_three_k6 [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hN_lt : m + 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m + 1))
    (hK : l + 6 < m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  let Kgrp := fibreGroup ha hb
  have hKgrp : Fibre Kgrp a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  set M := AddSubgroup.closure {s - r, a, b} with hM
  have aM : a ∈ M := AddSubgroup.subset_closure (by simp)
  have bM : b ∈ M := AddSubgroup.subset_closure (by simp)
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ Kgrp) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hKgrp.mem _).2 ⟨v, rfl⟩)
  have cB : Nat.card (A ⧸ Kgrp) = 2 * m := card_quotient hKgrp (by omega)
  obtain ⟨κ, hκ, oκ⟩ : ∃ κ, l • (s - r) + s + r = spot a b κ ∧
      (label true κ ^^ label false κ) = true := by
    rcases close with h | h
    exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  obtain ⟨ω, hω, oω⟩ : ∃ ω, m • (s - r) = spot a b ω ∧
      (label true ω ^^ label false ω) = false := by
    rcases turn with h | h
    exacts [⟨0, h, by decide⟩, ⟨3, h, by decide⟩]
  have map_ : M.map (QuotientAddGroup.mk' Kgrp) = AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r) := by
    have k1 : QuotientAddGroup.mk' Kgrp a = 0 := mk0 1
    have k2 : QuotientAddGroup.mk' Kgrp b = 0 := mk0 2
    rw [hM, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair, k1, k2,
      Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
      ← AddSubgroup.zmultiples_eq_closure]
    rfl
  have index' : (AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r)).index = 2 := by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective Kgrp), index]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hKgrp.mem x).1 hx
    fin_cases v
    exacts [zero_mem _, aM, bM, add_mem aM bM]
  have order : addOrderOf ((s : A ⧸ Kgrp) - r) = m := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r))
    rw [Nat.card_zmultiples, index', cB] at this
    omega
  have sM : (s : A ⧸ Kgrp) ∉ AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r) := by
    intro h1
    have h2 : (r : A ⧸ Kgrp) ∈ AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r) := by
      have := sub_mem h1 (AddSubgroup.mem_zmultiples ((s : A ⧸ Kgrp) - r))
      rwa [sub_sub_cancel] at this
    have h3 : AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r) = ⊤ := by
      rw [← top_le_iff, ← closure_class hKgrp gen, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h1, h2]
    rw [h3, AddSubgroup.index_top] at index'
    omega
  have mult : ∀ x ∈ AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r), ∃ j < m,
      x = j • ((s : A ⧸ Kgrp) - r) := fun x hx => by
    obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 hx)
    rw [Finset.mem_range, order] at hj
    exact ⟨j, hj, h1.symm⟩
  have C : Corner (s : A ⧸ Kgrp) (r : A ⧸ Kgrp) m l := by
    refine ⟨order, fun k h1 => sM ?_, fun x => ?_, ?_, pos, lt⟩
    · have := AddSubgroup.nsmul_mem_zmultiples ((s : A ⧸ Kgrp) - r) k
      rwa [← h1] at this
    · by_cases h1 : x ∈ AddSubgroup.zmultiples ((s : A ⧸ Kgrp) - r)
      · exact Or.inl (mult x h1)
      · obtain ⟨j, hj, h2⟩ := mult (x - s) (by
          rw [sub_eq_add_neg x, AddSubgroup.add_mem_iff_of_index_two index', neg_mem_iff]
          exact iff_of_false h1 sM)
        exact Or.inr ⟨j, hj, by rw [← h2, sub_add_cancel]⟩
    · exact (congrArg (fun z : A => (z : A ⧸ Kgrp)) hκ).trans (mk0 κ)
  have hz : ∀ i < m, i • ((s : A ⧸ Kgrp) - r) = 0 → i = 0 := fun i hi h =>
    C.inj hi (by omega) (by rw [h, zero_smul])
  have st : Steps (s : A ⧸ Kgrp) (r : A ⧸ Kgrp) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := C.add_close 1
      have h2 : (1 + m - l) • ((s : A ⧸ Kgrp) - r) = 0 := by rw [← h1, ← h]; abel
      rcases eq_or_lt_of_le (show 1 ≤ l by omega) with h3 | h3
      · have hml : m - l = m - 1 := by rw [← h3]
        have hg_eq : 3 = m - 1 := by rw [hml, Nat.gcd_self] at gM; exact gM.symm
        omega
      · have := hz _ (by omega) h2; omega
    · have h1 := C.close
      have h2 : (l + 1) • ((s : A ⧸ Kgrp) - r) = 0 := by
        have h3 : (l + 1) • ((s : A ⧸ Kgrp) - r) + (r + r) = 0 := by
          rw [← C.close, succ_nsmul]; abel
        rwa [h, add_zero] at h3
      have := hz _ lt h2; omega
    · have := hz 1 (by omega) (by rw [one_smul, h, sub_self]); omega
    · have h1 := C.close
      rw [add_assoc, h, add_zero] at h1
      have := hz l (by omega) h1; omega
  obtain ⟨con₁, con₂⟩ := C.connectedRed3K6 st gM cop inv hinv_lt hinv hN_lt h5inv hK
  obtain ⟨P, P', Q, f, g', h, h', W, W', turn', hG, inj, -, all, -⟩ :=
    exists_wheels_of_split hKgrp six st (n := 2 * m) (by omega) (by omega) (sup_taken st)
      (disjoint_taken st) ((C.balanceBlock hK).encard st) ((C.balanceBlock hK).compl.encard st)
      con₁ con₂
  refine isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) ?_ ha hb six.ne turn' hG
    inj
  by_contra hh
  obtain ⟨u, su⟩ := W.exists_side (Bool.not_eq_true _ ▸ hh)
  have link : ∀ {x y : A}, y = P x ∨ y = P.symm x → u y = u x := fun {x y} h => by
    obtain ⟨e, d⟩ := Link.exists_dir h
    exact d.side su
  exact no_sideRed3K6 su C even gM hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
