module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = 3` and `K = 3`

Covers the remaining `(3, 1)` band where `N < 3 * d` and `2 * d < N` (with `N = m + 1`,
`inv * (m - l) ≡ 1 (mod N)`, `d = N - inv < inv`) by switching the `K = 3` consecutive squares
`(l + 1) (s - r), (l + 2) (s - r), (l + 3) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_red_three_k3`**: reuses `farBlock`, `nearBlock`, and
  `balanceBlock` from `FibreCornerBlock.lean`.

The first (red) colour splits `{1, …, m - 1}` into three residue classes mod `3`; classes `1` and
`2` each have one cut, while class `0` splits into two arcs `0a` (`4 … l`) and `0b` (`1 … l + 3`).
The bridges join them into the chain `0b — class 2 — 0a — class 1` (`red_constRed3K3`). The second
(blue) colour breaks the rotation of `N = m + 1` places into five arcs linked in the single path
`a2 — a4 — a1 — a3 — a0` (`blue_constRed3K3`). Along class `0`, `0b` has length `inv_r - 1` and
`0a` has length `N_r - inv_r - 1`; the bridges force these two lengths to have the same parity,
contradicting that their sum `N_r - 2` is odd (`no_sideRed3K3`).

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

/-- The first colour is a single cycle on the quotient after switching `K = 3` consecutive squares,
when `gcd(m - l, m - 1) = 3` and `l + 3 < m`. -/
theorem red_constRed3K3 {α : Type*} (F : B → α)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (hK : l + 3 < m)
    (hs : ∀ x ∈ farBlock s r l 3, F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l 3, F (x + r) = F x) :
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
  have hNpos : 0 < N := by
    by_contra h
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0', mul_zero] at hNg; omega
  have hN_ge2 : 2 ≤ N := by omega
  have sq_s : ∀ j, 1 ≤ j → j ≤ 3 → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 3 → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rw [C.add_close, C.mod, show l + j + m - l = j + m by omega, Nat.add_mod_right, ← C.mod] at h
    exact h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl (by omega)
    simpa using h.trans h1
  have top_eq : F (4 • (s - r)) = F (3 • (s - r)) := by
    have h1 := sq_r 3 (by omega) le_rfl
    have h2 := hs ((l + 3) • (s - r) + s)
      ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega)
    rw [C.s_s (by omega), show l + 3 + 1 - l = 4 by omega] at h2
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
  have high : ∀ k, l + 3 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have bj : ∀ j, 1 ≤ j → j < 3 → F (j • (s - r)) = F ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    exact h1.trans (h2.trans (by congr 2))
  have step : ∀ i < m - 1, (∀ j, j ≤ 3 → i ≠ l - 1 + j) →
      F (((i + (m - l)) % (m - 1) + 1) • (s - r)) = F ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 3)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hgt : l + 3 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  have const_one : ∀ {f : ℕ → α} {t : ℕ}, t < N →
      (∀ j < N, j ≠ t → f ((j + p) % N) = f j) → ∀ j₁ < N, ∀ j₂ < N, f j₁ = f j₂ := by
    intro f t ht go
    have : NeZero N := ⟨by omega⟩
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
    have hinj : ∀ j₁ < N, ∀ j₂ < N, (t + j₁ * p) % N = (t + j₂ * p) % N → j₁ = j₂ := by
      intro j₁ h1 j₂ h2 heq
      have hz : ((j₁ : ℕ) : ZMod N) * (p : ZMod N) = ((j₂ : ℕ) : ZMod N) * (p : ZMod N) := by
        have h : ((t + j₁ * p : ℕ) : ZMod N) = ((t + j₂ * p : ℕ) : ZMod N) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
        push_cast at h; exact add_left_cancel h
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    have surj : ∀ j < N, ∃ k < N, (t + p + k * p) % N = j := by
      intro j hj
      let u := hunit.unit
      let k : ℕ := (((j : ZMod N) - ((t + p : ℕ) : ZMod N)) * (↑u⁻¹ : ZMod N)).val
      refine ⟨k, ZMod.val_lt _, ?_⟩
      have h := (ZMod.natCast_eq_natCast_iff' (t + p + k * p) j N).1 (by
        simp only [k, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]
        have hmul : (↑u⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
          have : (u : ZMod N) = (p : ZMod N) := hunit.unit_spec
          rw [← this, Units.inv_mul]
        rw [hmul, mul_one]; ring)
      rwa [Nat.mod_eq_of_lt hj] at h
    have walk : ∀ k < N, f ((t + p + k * p) % N) = f ((t + p) % N) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hne : (t + p + k * p) % N ≠ t := fun e => by
          have := hinj (k + 1) (by omega) 0 (by omega) (by
            rw [show t + (k + 1) * p = t + p + k * p by ring, zero_mul, add_zero,
              Nat.mod_eq_of_lt ht]; exact e)
          omega
        rw [show t + p + (k + 1) * p = (t + p + k * p) + p by ring, ← Nat.mod_add_mod,
          go _ (Nat.mod_lt _ hNpos) hne, ih (by omega)]
    intro j₁ h1 j₂ h2
    obtain ⟨k₁, hk₁, rfl⟩ := surj j₁ h1
    obtain ⟨k₂, hk₂, rfl⟩ := surj j₂ h2
    exact (walk k₁ hk₁).trans (walk k₂ hk₂).symm
  set t0 := (l - 1) / 3 with ht0
  have hl1 : 3 * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have class_step : ∀ rem < 3, ∀ j < N, (∀ q ≤ 3, 3 * j + rem ≠ l - 1 + q) →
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
  -- Classes `1` and `2` each have a single cut (`t0`):
  have c1_const : ∀ j₁ < N, ∀ j₂ < N,
      F ((3 * j₁ + 2) • (s - r)) = F ((3 * j₂ + 2) • (s - r)) :=
    const_one ht0_lt fun j hj hne =>
      class_step 1 (by omega) j hj fun q hq e => by omega
  have c2_const : ∀ j₁ < N, ∀ j₂ < N,
      F ((3 * j₁ + 3) • (s - r)) = F ((3 * j₂ + 3) • (s - r)) :=
    const_one ht0_lt fun j hj hne =>
      class_step 2 (by omega) j hj fun q hq e => by omega
  -- Class `0` has two cuts: `t0` (`l - 1`) and `t0 + 1` (`l + 2`).
  have c0_step : ∀ j < N, j ≠ t0 → j ≠ t0 + 1 →
      F ((3 * ((j + p) % N) + 1) • (s - r)) = F ((3 * j + 1) • (s - r)) :=
    fun j hj h1 h2 => class_step 0 (by omega) j hj fun q hq e => by omega
  -- Using `inv_r * p ≡ 1 (mod N)`, list class `0` as `t ↦ (t * p) % N`:
  -- `t = 0 → j = 0 (k = 1)`; `t = N - 1 → j = t0 (k = l)`.
  -- Between `0` and `t = inv_r`: `t = inv_r` has `j = t0 + 1 (k = l + 3)`!
  -- Wait: `(t0 + 1) = t0 + 1`, and `t0 = (N - 1) * p % N`.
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
  have pos_t0 : ((N - 1) * p) % N = t0 := by
    have h1 : (((N - 1) * p + p) : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)],
        Nat.mul_mod_right]
    have h2 : (t0 + p) % N = 0 := ht0_next
    have z : (((N - 1) * p : ℕ) : ZMod N) = ((t0 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((t0 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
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
  have inj_p : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  let g0 : ℕ → α := fun t => F ((3 * ((t * p) % N) + 1) • (s - r))
  have g0_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g0 ((t + 1) % N) = g0 t := by
    intro t ht h1 h2
    dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact c0_step _ (Nat.mod_lt _ hNpos)
      (fun e => h2 (inj_p t ht (N - 1) (by omega) (e.trans pos_t0.symm)))
      (fun e => h1 (inj_p t ht (inv_r - 1) (by omega) (e.trans pos_t01.symm)))
  have g0_arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → t ≠ inv_r - 1 ∧ t ≠ N - 1) → g0 b = g0 a := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := g0_step b (by omega) (h b (by omega) (by omega)).1 (h b (by omega) (by omega)).2
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  have arc_0b : ∀ t ≤ inv_r - 1, g0 t = g0 0 := fun t ht =>
    g0_arc 0 t (Nat.zero_le t) (by omega) fun u _ hu => ⟨by omega, by omega⟩
  have arc_0a : ∀ t, inv_r ≤ t → t < N → g0 t = g0 inv_r := fun t h1 h2 =>
    g0_arc inv_r t h1 h2 fun u hu1 hu2 => ⟨by omega, by omega⟩
  -- Values at the 4 endpoints of `0a` and `0b`:
  have hg0_0 : g0 0 = F (1 • (s - r)) := by simp [g0]
  have hg0_inv_m1 : g0 (inv_r - 1) = F ((l + 3) • (s - r)) := by
    dsimp only [g0]; rw [pos_t01]; congr 2; omega
  have hg0_inv : g0 inv_r = F (4 • (s - r)) := by
    dsimp only [g0]; rw [hinv_r]
  have hg0_Nm1 : g0 (N - 1) = F (l • (s - r)) := by
    dsimp only [g0]; rw [pos_t0]; congr 2; omega
  -- Connect all 4 arcs: `0b — class 2 — 0a — class 1`:
  have e_0b_c2 : F (1 • (s - r)) = F ((l + 2) • (s - r)) := by
    simpa using bj 1 le_rfl (by omega)
  have e_c2_0a : F ((l + 2) • (s - r)) = F (4 • (s - r)) := by
    have h1 := c2_const t0 ht0_lt 0 hNpos
    rw [show 3 * t0 + 3 = l + 2 by omega] at h1
    exact h1.trans top_eq.symm
  have e_0a_c1 : F (4 • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 : F (4 • (s - r)) = F (l • (s - r)) := by
      rw [← hg0_inv, ← hg0_Nm1]; exact (arc_0a (N - 1) (by omega) (by omega)).symm
    exact h1.trans b0
  have e_c1_eq : ∀ j < N, F ((3 * j + 2) • (s - r)) = F ((l + 1) • (s - r)) := fun j hj => by
    have h1 := c1_const j hj t0 ht0_lt
    rwa [show 3 * t0 + 2 = l + 1 by omega] at h1
  have e_c2_eq : ∀ j < N, F ((3 * j + 3) • (s - r)) = F ((l + 1) • (s - r)) := fun j hj => by
    have h1 := c2_const j hj t0 ht0_lt
    rw [show 3 * t0 + 3 = l + 2 by omega] at h1
    exact h1.trans (e_c2_0a.trans e_0a_c1)
  have e_c0_eq : ∀ j < N, F ((3 * j + 1) • (s - r)) = F ((l + 1) • (s - r)) := fun j hj => by
    have hsurj : ∃ t < N, (t * p) % N = j := by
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
    obtain ⟨t, ht, rfl⟩ := hsurj
    change g0 t = F ((l + 1) • (s - r))
    rcases le_or_gt t (inv_r - 1) with h1 | h1
    · rw [arc_0b t h1, hg0_0, e_0b_c2, e_c2_0a, e_0a_c1]
    · rw [arc_0a t (by omega) ht, hg0_inv, e_0a_c1]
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
      · rw [h]; exact e_c0_eq _ hq
      · rw [h]; exact e_c1_eq _ hq
      · rw [h]; exact e_c2_eq _ hq
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + 3) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [← r_s' j, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨by omega, by omega⟩), even_]
      · have := sq_s (j - l + 1) (by omega) (by omega)
        rw [show l + (j - l + 1 - 1) = j by omega] at this
        exact this.trans (even_ _)
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · exact (sq_r 3 (by omega) le_rfl).symm.trans (even_ _)
      · rw [← hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun q hq => by omega),
          C.s_s (by omega), even_]

/-- The second colour is a single cycle on the quotient after switching `K = 3` consecutive squares,
when `gcd(m - l, m + 1) = 1`, `N < 3 * d`, and `2 * d < N` (with `N = m + 1`, `d = N - inv`). -/
theorem blue_constRed3K3 {α : Type*} (F : B → α)
    (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hN_lt : m + 1 < 3 * (m + 1 - inv)) (h2d : 2 * (m + 1 - inv) < m + 1)
    (hK : l + 3 < m)
    (hs : ∀ x ∉ farBlock s r l 3, F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l 3, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  set N := m + 1 with hN
  set p := m - l with hp
  set d := N - inv with hd
  have hd_pos : 0 < d := by omega
  have inv_pos : 0 < inv := by omega
  have dp_mod : (d * p) % N = N - 1 := by
    have : NeZero N := ⟨by omega⟩
    have z : ((d * p : ℕ) : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
      have h1 : ((d * p : ℕ) : ZMod N) + ((inv * p : ℕ) : ZMod N) = 0 := by
        rw [← Nat.cast_add, show d * p + inv * p = N * p by
          rw [← Nat.add_mul, show d + inv = N by omega], ← ZMod.natCast_mod,
          Nat.mul_mod_right, Nat.cast_zero]
      have h2 : ((inv * p : ℕ) : ZMod N) = 1 := by
        rw [← ZMod.natCast_mod, hinv, Nat.cast_one]
      have h3 : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
        rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ← Nat.cast_add,
          show N - 1 + 1 = N by omega, ← ZMod.natCast_mod, Nat.mod_self, Nat.cast_zero]
      exact add_right_cancel (by rw [h1, h2, h3])
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show N - 1 < N by omega)] at this
  have dp_zmod : ((d * p : ℕ) : ZMod N) = -1 := by
    have : NeZero N := ⟨by omega⟩
    have : ((d * p : ℕ) : ZMod N) + 1 = 0 := by
      rw [← ZMod.natCast_mod, dp_mod, show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp,
        ← Nat.cast_add, show N - 1 + 1 = N by omega, ← ZMod.natCast_mod,
        Nat.mod_self, Nat.cast_zero]
    exact eq_neg_of_add_eq_zero_left this
  have far_ : ∀ k ≤ l + 3, F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + 3 → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + 3 < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt'
    · exact hr _ fun h3 => by
        rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)] at h3; omega
    · exact hr _ fun h3 => by rw [C.mem_nearBlock hK hlt'] at h3; omega
  have step : ∀ i < N, (∀ j, j ≤ 4 → i ≠ l + j) →
      F (((i + p) % N) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h1 | h1
    · have hnr : i • (s - r) + s ∉ nearBlock s r l 3 := by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega
      rw [Nat.mod_eq_of_lt (show i + p < N by omega), show i + p = i + m - l by omega,
        ← C.add_close i, hr _ hnr, far_ i (by omega)]
    · have hgt : l + 4 < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      have h5 : i • (s - r) + r ∉ nearBlock s r l 3 := by
        obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rw [hi', r_s', C.mem_nearBlock_odd hK (by omega)]; omega
      rw [← near_ i (by omega) (by omega), ← hr _ h5, C.r_r (by omega),
        show i + p = i - l - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let f : ℕ → α := fun t => F (((t * p) % N) • (s - r))
  have f_step : ∀ t < N, (∀ j, j ≤ 4 → (t * p) % N ≠ l + j) → f ((t + 1) % N) = f t := by
    intro t ht havoid
    dsimp only [f]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact step _ (Nat.mod_lt _ (by omega)) havoid
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ 4 → (t * p) % N ≠ l + j) → f b = f a := by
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
  -- The 5 cut positions: `N - 1 - 2d (l+3)`, `d - 1 (l)`, `N - 1 - d (l+2)`,
  -- `2N - 1 - 3d (l+4)`, `N - 1 (l+1)`.
  have lp_z : ((l + 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
    have : NeZero N := ⟨by omega⟩
    rw [← Nat.cast_add, show l + 1 + p = N by omega, ← ZMod.natCast_mod, Nat.mod_self,
      Nat.cast_zero]
  have pos_cut : ∀ q t : ℕ, t < N → q ≤ 4 →
      ((t : ZMod N) * (p : ZMod N) = ((l + q : ℕ) : ZMod N)) → (t * p) % N = l + q := by
    intro q t _ hq h
    have : NeZero N := ⟨by omega⟩
    have := (ZMod.natCast_eq_natCast_iff' (t * p) (l + q) N).1 (by rwa [Nat.cast_mul])
    rwa [Nat.mod_eq_of_lt (show l + q < N by omega)] at this
  have p0 : ((d - 1) * p) % N = l := pos_cut 0 (d - 1) (by omega) (by omega) (by
    have h1 : (((d - 1 : ℕ) : ZMod N)) = ((d : ℕ) : ZMod N) - 1 := by
      rw [Nat.cast_sub hd_pos, Nat.cast_one]
    rw [h1, sub_mul, one_mul, ← Nat.cast_mul, dp_zmod]
    have : (l : ZMod N) + 1 + (p : ZMod N) = 0 := by simpa [Nat.cast_add] using lp_z
    linear_combination -this)
  have p1 : ((N - 1) * p) % N = l + 1 := pos_cut 1 (N - 1) (by omega) (by omega) (by
    have h1 : (((N - 1 : ℕ) : ZMod N)) = -1 := by
      have : NeZero N := ⟨by omega⟩
      rw [Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [h1]; linear_combination -lp_z)
  have p2 : ((N - 1 - d) * p) % N = l + 2 := pos_cut 2 (N - 1 - d) (by omega) (by omega) (by
    have : NeZero N := ⟨by omega⟩
    have h1 : (((N - 1 - d : ℕ) : ZMod N)) = -1 - ((d : ℕ) : ZMod N) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
        Nat.cast_one]
    have hdp : ((d : ℕ) : ZMod N) * (p : ZMod N) = -1 := by simpa [Nat.cast_mul] using dp_zmod
    rw [h1, sub_mul, neg_one_mul, hdp]
    have : (l : ZMod N) + 1 + (p : ZMod N) = 0 := by simpa [Nat.cast_add] using lp_z
    rw [Nat.cast_add, Nat.cast_ofNat]; linear_combination -this)
  have p3 : ((N - 1 - 2 * d) * p) % N = l + 3 := pos_cut 3 (N - 1 - 2 * d) (by omega) (by omega)
    (by
      have : NeZero N := ⟨by omega⟩
      have h1 : (((N - 1 - 2 * d : ℕ) : ZMod N)) = -1 - 2 * ((d : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
          Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have hdp : ((d : ℕ) : ZMod N) * (p : ZMod N) = -1 := by simpa [Nat.cast_mul] using dp_zmod
      rw [h1, sub_mul, neg_one_mul, mul_assoc, hdp]
      have : (l : ZMod N) + 1 + (p : ZMod N) = 0 := by simpa [Nat.cast_add] using lp_z
      rw [Nat.cast_add, Nat.cast_ofNat]; linear_combination -this)
  have p4 : ((2 * N - 1 - 3 * d) * p) % N = l + 4 := pos_cut 4 (2 * N - 1 - 3 * d) (by omega)
    (by omega) (by
      have : NeZero N := ⟨by omega⟩
      have h1 : (((2 * N - 1 - 3 * d : ℕ) : ZMod N)) = -1 - 3 * ((d : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self,
          mul_zero, zero_sub, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have hdp : ((d : ℕ) : ZMod N) * (p : ZMod N) = -1 := by simpa [Nat.cast_mul] using dp_zmod
      rw [h1, sub_mul, neg_one_mul, mul_assoc, hdp]
      have : (l : ZMod N) + 1 + (p : ZMod N) = 0 := by simpa [Nat.cast_add] using lp_z
      rw [Nat.cast_add, Nat.cast_ofNat]; linear_combination -this)
  have p_nd : ∀ q, 1 ≤ q → q ≤ 3 → (((q * (N - d)) % N) * p) % N = q := fun q _ hq2 => by
    have : NeZero N := ⟨by omega⟩
    have h := (ZMod.natCast_eq_natCast_iff' ((q * (N - d)) % N * p) q N).1 (by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub, mul_assoc, neg_mul,
        show ((d : ℕ) : ZMod N) * (p : ZMod N) = -1 by simpa [Nat.cast_mul] using dp_zmod,
        neg_neg, mul_one])
    rwa [Nat.mod_eq_of_lt (show q < N by omega)] at h
  have pos_1 : ((N - d) * p) % N = 1 := by
    have := p_nd 1 le_rfl (by omega)
    rwa [one_mul, Nat.mod_eq_of_lt (show N - d < N by omega)] at this
  have pos_2 : ((N - 2 * d) * p) % N = 2 := by
    have := p_nd 2 (by omega) (by omega)
    have e : (2 * (N - d)) % N = N - 2 * d := by
      rw [show 2 * (N - d) = (N - 2 * d) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rwa [e] at this
  have pos_3 : ((2 * N - 3 * d) * p) % N = 3 := by
    have := p_nd 3 (by omega) le_rfl
    have e : (3 * (N - d)) % N = 2 * N - 3 * d := by
      rw [show 3 * (N - d) = (2 * N - 3 * d) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rwa [e] at this
  have avoid : ∀ u < N, u ≠ N - 1 - 2 * d → u ≠ d - 1 → u ≠ N - 1 - d →
      u ≠ 2 * N - 1 - 3 * d → u ≠ N - 1 → ∀ j, j ≤ 4 → (u * p) % N ≠ l + j := by
    intro u hu h3 h0' h2 h4 h1 j hj e
    match j, hj with
    | 0, _ => exact h0' (inj u hu (d - 1) (by omega) (e.trans p0.symm))
    | 1, _ => exact h1 (inj u hu (N - 1) (by omega) (e.trans p1.symm))
    | 2, _ => exact h2 (inj u hu (N - 1 - d) (by omega) (e.trans p2.symm))
    | 3, _ => exact h3 (inj u hu (N - 1 - 2 * d) (by omega) (e.trans p3.symm))
    | 4, _ => exact h4 (inj u hu (2 * N - 1 - 3 * d) (by omega) (e.trans p4.symm))
  -- Five constant arcs:
  have a0 : ∀ t ≤ N - 1 - 2 * d, f t = f (N - 1 - 2 * d) := fun t ht =>
    (arc t (N - 1 - 2 * d) ht (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a1 : ∀ t, N - 2 * d ≤ t → t ≤ d - 1 → f t = f (d - 1) := fun t h1 h2 =>
    (arc t (d - 1) h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a2 : ∀ t, d ≤ t → t ≤ N - 1 - d → f t = f (N - 1 - d) := fun t h1 h2 =>
    (arc t (N - 1 - d) h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a3 : ∀ t, N - d ≤ t → t ≤ 2 * N - 1 - 3 * d → f t = f (2 * N - 1 - 3 * d) :=
    fun t h1 h2 =>
      (arc t (2 * N - 1 - 3 * d) h2 (by omega) fun u _ _ =>
        avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a4 : ∀ t, 2 * N - 3 * d ≤ t → t ≤ N - 1 → f t = f (N - 1) := fun t h1 h2 =>
    (arc t (N - 1) h2 (by omega) fun u _ _ =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  -- Bridges: `a2 — a4 — a1 — a3 — a0`:
  have b_step : ∀ j < 3, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + 3) • (s - r)) = F ((l + 4) • (s - r)) := by
    have h1 := near_ (l + 4) (by omega) (by omega)
    rw [r_s'] at h1
    rw [← h1, far_ (l + 3) le_rfl]
  have e_03 : f (d - 1) = f (N - d) := by
    dsimp only [f]; rw [p0, pos_1]; simpa using b_step 0 (by omega)
  have e_14 : f (N - 1) = f (N - 2 * d) := by
    dsimp only [f]; rw [p1, pos_2]; simpa using b_step 1 (by omega)
  have e_24 : f (N - 1 - d) = f (2 * N - 3 * d) := by
    dsimp only [f]; rw [p2, pos_3]; simpa using b_step 2 (by omega)
  have e_30 : f (N - 1 - 2 * d) = f (2 * N - 1 - 3 * d) := by
    dsimp only [f]; rw [p3, p4]; exact b_last
  have h_a1 : f (d - 1) = f (N - 1) := by
    have := a1 (N - 2 * d) le_rfl (by omega); exact this.symm.trans e_14.symm
  have h_a2 : f (N - 1 - d) = f (N - 1) :=
    e_24.trans (a4 (2 * N - 3 * d) le_rfl (by omega))
  have h_a3 : f (2 * N - 1 - 3 * d) = f (N - 1) :=
    (a3 (N - d) le_rfl (by omega)).symm.trans (e_03.symm.trans h_a1)
  have h_a0 : f (N - 1 - 2 * d) = f (N - 1) := e_30.trans h_a3
  have f_all : ∀ t < N, f t = f (N - 1) := fun t ht => by
    rcases le_or_gt t (N - 1 - 2 * d) with h1 | h1
    · exact (a0 t h1).trans h_a0
    · rcases le_or_gt t (d - 1) with h2 | h2
      · exact (a1 t (by omega) h2).trans h_a1
      · rcases le_or_gt t (N - 1 - d) with h3 | h3
        · exact (a2 t (by omega) h3).trans h_a2
        · rcases le_or_gt t (2 * N - 1 - 3 * d) with h4 | h4
          · exact (a3 t (by omega) h4).trans h_a3
          · exact a4 t (by omega) (by omega)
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
    have key : ∀ i < N, F (i • (s - r)) = f (N - 1) := fun i hi => by
      obtain ⟨t, ht, rfl⟩ := hsurj i hi
      exact f_all t ht
    exact (key k hk).trans (key (l + 1) (by omega)).symm
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + 3) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [far_ j (by omega), even_]
      · rw [far_ j (by omega), even_]
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · have h1 := near_ (l + 4) (by omega) (by omega)
        rw [r_s'] at h1
        rw [h1, even_]
      · rw [← hr _ (fun h => by rw [C.mem_nearBlock_odd hK hj] at h; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = 3` consecutive squares,
when `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 1`, `N < 3 * d`, and `2 * d < N`. -/
theorem connectedRed3K3 (st : Steps s r)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hN_lt : m + 1 < 3 * (m + 1 - inv)) (h2d : 2 * (m + 1 - inv) < m + 1)
    (hK : l + 3 < m) :
    (taken s r (farBlock s r l 3) (nearBlock s r l 3)).Connected ∧
      (taken s r (farBlock s r l 3)ᶜ (nearBlock s r l 3)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRed3K3 _ gM hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constRed3K3 _ cop inv hinv_lt hinv hN_lt h2d hK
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

/-- **The first tour closes at `a` or `b`** after switching `K = 3` consecutive squares when
`gcd(m - l, m - 1) = 3`: along class `0` mod `3`, the two arcs `0b` (`1 … l + 3`, length
`inv_r - 1`) and `0a` (`4 … l`, length `N - inv_r - 1`) are linked by the bridges with opposite
parity, contradicting that `N = (m - 1) / 3` is odd. -/
theorem no_sideRed3K3 {G : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool}
    (su : Side a b P u) (C : Corner (s : A ⧸ G) (r : A ⧸ G) m l) (even : m % 2 = 0)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (hK : l + 3 < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l 3 → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ G) ∈ nearBlock (s : A ⧸ G) r l 3 → u (z + r) = u z) :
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
  have hNpos : 0 < N := by
    by_contra h
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0', mul_zero] at hNg; omega
  have hNodd : N % 2 = 1 := by
    have hmul : (3 * N) % 2 = 1 := by rw [hNg]; omega
    rw [Nat.mul_mod] at hmul; omega
  have hN_ge2 : 2 ≤ N := by omega
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  have sq_s : ∀ j, 1 ≤ j → j ≤ 3 → u ((l + (j - 1)) • (s - r) + s) = u ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 3 → u (j • (s - r)) = !u ((l + j) • (s - r) + s) := by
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
  have top_eq : u (4 • (s - r)) = u (3 • (s - r)) := by
    have h1 := sq_r 3 (by omega) le_rfl
    have e : (l + 3) • (s - r) + s + s = 4 • (s - r) + spot a b κ := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 4 + l = (l + 3) + 1 by omega, succ_nsmul (s - r) (l + 3)]; abel
    have h3 := congrArg u e
    have h4 : u ((l + 3) • (s - r) + s) = !u (3 • (s - r)) := by
      have := congrArg (!·) h1; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this.symm
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have hkr : ((k • (s - r) + r : A) : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l 3 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change ((k' + 1) • ((s : A ⧸ G) - r) + r) ∈ farBlock (s : A ⧸ G) r l 3
      rw [show ((k' + 1) • ((s : A ⧸ G) - r) + r) = k' • ((s : A ⧸ G) - r) + s by
        rw [succ_nsmul]; abel, C.mem_farBlock_odd hK (by omega)]
      intro j _ e; omega
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ hkr, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 3 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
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
  have bj : ∀ j, 1 ≤ j → j < 3 → u ((l + j + 1) • (s - r)) = !u (j • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [show l + j + 1 = l + (j + 1) by omega, ← h2, h1, Bool.not_not]
  have step : ∀ i < m - 1, (∀ j, j ≤ 3 → i ≠ l - 1 + j) →
      u (((i + (m - l)) % (m - 1) + 1) • (s - r)) = !u ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 3)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
    · have hgt : l + 3 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
  have flip_one : ∀ {f : ℕ → Bool} {t : ℕ}, t < N →
      (∀ j < N, j ≠ t → f ((j + p) % N) = !f j) → f t = f ((t + p) % N) := by
    intro f t ht go
    have : NeZero N := ⟨by omega⟩
    have hinj : ∀ j₁ < N, ∀ j₂ < N, (t + j₁ * p) % N = (t + j₂ * p) % N → j₁ = j₂ := by
      intro j₁ h1 j₂ h2 heq
      have hz : ((j₁ : ℕ) : ZMod N) * (p : ZMod N) = ((j₂ : ℕ) : ZMod N) * (p : ZMod N) := by
        have h : ((t + j₁ * p : ℕ) : ZMod N) = ((t + j₂ * p : ℕ) : ZMod N) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
        push_cast at h; exact add_left_cancel h
      have hunit : IsUnit (p : ZMod N) := by
        rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    have walk : ∀ k ≤ N - 1,
        f ((t + p + k * p) % N) = (f ((t + p) % N) ^^ decide (k % 2 = 1)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hne : (t + p + k * p) % N ≠ t := fun e => by
          have := hinj (k + 1) (by omega) 0 (by omega) (by
            rw [show t + (k + 1) * p = t + p + k * p by ring, zero_mul, add_zero,
              Nat.mod_eq_of_lt ht]; exact e)
          omega
        rw [show t + p + (k + 1) * p = (t + p + k * p) + p by ring, ← Nat.mod_add_mod,
          go _ (Nat.mod_lt _ hNpos) hne, ih (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]
          cases f ((t + p) % N) <;> rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]
          cases f ((t + p) % N) <;> rfl
    have h := walk (N - 1) le_rfl
    have end_eq : (t + p + (N - 1) * p) % N = t := by
      rw [show t + p + (N - 1) * p = t + N * p by
        have : p + (N - 1) * p = N * p := by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [add_assoc, this], Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    rw [end_eq, decide_eq_false (by omega), Bool.xor_false] at h
    exact h
  set t0 := (l - 1) / 3 with ht0
  have hl1 : 3 * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have class_step : ∀ rem < 3, ∀ j < N, (∀ q ≤ 3, 3 * j + rem ≠ l - 1 + q) →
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
  -- Classes `1` and `2` preserve side across their single cut:
  have c1_eq : u ((l + 1) • (s - r)) = u (2 • (s - r)) := by
    have h := flip_one (f := fun j => u ((3 * j + 2) • (s - r))) ht0_lt fun j hj hne =>
      class_step 1 (by omega) j hj fun q hq e => by omega
    rw [ht0_next] at h
    simpa [show 3 * t0 + 2 = l + 1 by omega] using h
  have c2_eq : u ((l + 2) • (s - r)) = u (3 • (s - r)) := by
    have h := flip_one (f := fun j => u ((3 * j + 3) • (s - r))) ht0_lt fun j hj hne =>
      class_step 2 (by omega) j hj fun q hq e => by omega
    rw [ht0_next] at h
    simpa [show 3 * t0 + 3 = l + 2 by omega] using h
  -- Class `0` splits into `0b` (`1 … l + 3`) and `0a` (`4 … l`):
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
  have inj_p : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  let g0 : ℕ → Bool := fun t => u ((3 * ((t * p) % N) + 1) • (s - r))
  have g0_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g0 ((t + 1) % N) = !g0 t := by
    intro t ht h1 h2
    dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 0 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have ht_eq : (t * p) % N = t0 ∨ (t * p) % N = t0 + 1 := by omega
      rcases ht_eq with he | he
      · exact h2 (inj_p t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · exact h1 (inj_p t ht (inv_r - 1) (by omega) (he.trans pos_t01.symm))
  have flip_arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → t ≠ inv_r - 1 ∧ t ≠ N - 1) →
      g0 b = (g0 a ^^ decide ((b - a) % 2 = 1)) := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hs' := g0_step b (by omega) (h b (by omega) (by omega)).1
          (h b (by omega) (by omega)).2
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
        rcases Nat.mod_two_eq_zero_or_one (b - a) with h1 | h1
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases g0 a <;> rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases g0 a <;> rfl
  have eq_0b : u ((l + 3) • (s - r)) = (u (1 • (s - r)) ^^ decide ((inv_r - 1) % 2 = 1)) := by
    have h := flip_arc 0 (inv_r - 1) (Nat.zero_le _) (by omega) fun t _ ht => ⟨by omega, by omega⟩
    dsimp only [g0] at h
    rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add, Nat.sub_zero] at h
    simpa [show 3 * (t0 + 1) + 1 = l + 3 by omega] using h
  have eq_0a : u (l • (s - r)) = (u (4 • (s - r)) ^^ decide ((N - 1 - inv_r) % 2 = 1)) := by
    have h := flip_arc inv_r (N - 1) (by omega) (by omega) fun t h1 h2 => ⟨by omega, by omega⟩
    dsimp only [g0] at h
    rw [pos_t0, hinv_r] at h
    simpa [show 3 * t0 + 1 = l by omega] using h
  have h_l_eq : u (l • (s - r)) = !u ((l + 3) • (s - r)) := by
    have h2 : u ((l + 3) • (s - r)) = !u (2 • (s - r)) := by simpa using bj 2 (by omega) (by omega)
    rw [b0, c1_eq, h2, Bool.not_not]
  have h_4_eq : u (4 • (s - r)) = !u (1 • (s - r)) := by
    have h1 : u ((l + 2) • (s - r)) = !u (1 • (s - r)) := by simpa using bj 1 le_rfl (by omega)
    rw [top_eq, ← c2_eq, h1]
  rw [h_l_eq, h_4_eq, eq_0b] at eq_0a
  generalize u (1 • (s - r)) = b0 at eq_0a
  rcases Nat.mod_two_eq_zero_or_one (inv_r - 1) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (N - 1 - inv_r) with h2 | h2
  · omega
  · rw [decide_eq_false (by omega), decide_eq_true h2] at eq_0a
    cases b0 <;> simp at eq_0a
  · rw [decide_eq_true h1, decide_eq_false (by omega)] at eq_0a
    cases b0 <;> simp at eq_0a
  · omega

/-- **A diagonal and one corner, `gcd(m - l, m - 1) = 3` and `N < 3 * d`, `2 * d < N`**: switching
the three adjacent squares `(l + 1) (s - r), (l + 2) (s - r), (l + 3) (s - r)` yields three
Hamilton cycles, where `N = m + 1`, `inv * (m - l) ≡ 1 (mod N)`, and `d = N - inv`. -/
theorem isHamiltonDecomposableInto_of_corner_red_three_k3 [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hd_lt : m + 1 - inv < inv)
    (hN_lt : m + 1 < 3 * (m + 1 - inv)) (h2d : 2 * (m + 1 - inv) < m + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have dP : 3 ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have hK : l + 3 < m := by
    obtain ⟨q, hq⟩ := dP
    have hq_ge2 : 2 ≤ q := by
      rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl | rfl | hq2
      · omega
      · have hml : m - l = 3 := by omega
        rw [hml] at hinv
        have : 3 * (m + 1 - inv) = 2 * (m + 1) - 1 := by
          have : (inv * 3) % (m + 1) = 1 := hinv
          have hmul : (3 * (m + 1 - inv)) % (m + 1) = m := by
            have hz : ((3 * (m + 1 - inv) : ℕ) : ZMod (m + 1)) = (m : ZMod (m + 1)) := by
              have : NeZero (m + 1) := ⟨by omega⟩
              rw [Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
              have h1 : ((inv : ℕ) : ZMod (m + 1)) * 3 = 1 := by
                have := (ZMod.natCast_eq_natCast_iff' (inv * 3) 1 (m + 1)).2 (by
                  rw [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]; exact hinv)
                simpa [Nat.cast_mul] using this
              have h2 : ((m : ℕ) : ZMod (m + 1)) + 1 = 0 := by
                rw [show (1 : ZMod (m + 1)) = ((1 : ℕ) : ZMod (m + 1)) by simp, ← Nat.cast_add,
                  ← ZMod.natCast_mod, Nat.mod_self, Nat.cast_zero]
              linear_combination -h1 - h2
            have := (ZMod.natCast_eq_natCast_iff' (3 * (m + 1 - inv)) m (m + 1)).1 hz
            rwa [Nat.mod_eq_of_lt (show m < m + 1 by omega)] at this
          have hlt_2N : 3 * (m + 1 - inv) < 2 * (m + 1) := by omega
          have hdiv : 3 * (m + 1 - inv) / (m + 1) = 1 := by
            have h1 := Nat.div_add_mod (3 * (m + 1 - inv)) (m + 1)
            rw [hmul] at h1
            have : (m + 1) * (3 * (m + 1 - inv) / (m + 1)) = 3 * (m + 1 - inv) - m := by omega
            nlinarith
          have h1 := Nat.div_add_mod (3 * (m + 1 - inv)) (m + 1)
          rw [hdiv, hmul] at h1; omega
        omega
      · exact hq2
    omega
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
  obtain ⟨con₁, con₂⟩ := C.connectedRed3K3 st gM cop inv hinv_lt hinv hN_lt h2d hK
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
  exact no_sideRed3K3 su C even gM hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
