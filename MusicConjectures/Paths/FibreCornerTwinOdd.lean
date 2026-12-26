module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk for every odd twin pair `(g, g + 2)`

Combines `blue_constBlock` from `FibreCornerBlock.lean` (at `g + 2`, `K = g`) with a general proof
for the first (red) colour when `gcd(m - l, m - 1) = g` (any odd `g ≥ 3`) and `K = g`:

- **`isHamiltonDecomposableInto_of_corner_twin_odd`**: for **any** odd `g ≥ 3`, whenever
  `gcd(m - l, m - 1) = g` and `gcd(m - l, m + 1) = g + 2` (with `m` even, `0 < l`, `l + 1 < m`),
  switching the `K = g` consecutive squares `(l + 1) (s - r), …, (l + g) (s - r)` splits the
  edges into three Hamilton cycles. No extra inequality on `inv` is needed (`(g + 2) ∣ m - l` and
  `l + 1 < m` automatically give `l + g < m`).

On the red colour, classes `1, …, g - 1` mod `g` each have a single cut (`t0 = (l - 1) / g`), while
class `0` splits at `t0` (`t = N - 1`) and `t0 + 1` (`t = inv - 1`) into `0A = [0, inv - 1]`
(from `1` to `l + g`) and `0B = [inv, N - 1]` (from `g + 1` to `l`). The `g + 1` bridges link all
`g + 1` arcs into the single cycle
`0B —(b0)— c1 —(b2)— c3 — … — c_{g-2} —(b_{g-1})— 0A —(b1)— c2 — … — c_{g-1} —(top)— 0B`
(`red_constTwinOdd`). Tracking flip parity yields `u (l • d) = !u (l • d)` because the `g - 1`
flipping bridges `b1, …, b_{g-1}` cancel in pairs, `b0` and `top` preserve `u`, and the two arcs
of class `0` have lengths `inv - 1` and `N - 1 - inv` summing to `N - 2`, which is odd since
`g * N = m - 1` is odd (`no_sideTwinOdd`).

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

/-- The first colour is a single cycle on the quotient after switching `K = g` consecutive squares,
for any odd `g ≥ 3` with `gcd(m - l, m - 1) = g` and `l + g < m`. -/
theorem red_constTwinOdd {α : Type*} (F : B → α) {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (hK : l + g < m)
    (hs : ∀ x ∈ farBlock s r l g, F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l g, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have dM : g ∣ m - 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m - 1)
  have dL : g ∣ l - 1 := by
    have : m - 1 = (m - l) + (l - 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / g) ((m - 1) / g) := by
    have hmul : ((m - l) / g).gcd ((m - 1) / g) * g = g := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, gM]
    change ((m - l) / g).gcd ((m - 1) / g) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < g) (by rwa [one_mul])
  set N := (m - 1) / g with hN
  set p := (m - l) / g with hp
  set t0 := (l - 1) / g with ht0
  have hNg : g * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : g * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hl1 : g * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht01_lt : t0 + 1 < N := Nat.lt_of_mul_lt_mul_left (a := g) (by
    rw [Nat.mul_add, mul_one, hl1, hNg]; omega)
  have hNpos : 0 < N := Nat.zero_lt_of_lt ht01_lt
  have hN_ge2 : 1 < N := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le t0)) ht01_lt
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  -- Bridges at the `g` switched squares.
  have sq_s : ∀ j, 1 ≤ j → j ≤ g → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ g → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rw [C.add_close, C.mod, show l + j + m - l = j + m by omega, Nat.add_mod_right, ← C.mod] at h
    exact h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl (by omega)
    simpa using h.trans h1
  have top_eq : F ((g + 1) • (s - r)) = F (g • (s - r)) := by
    have h1 := sq_r g (by omega) le_rfl
    have h2 := hs ((l + g) • (s - r) + s)
      ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega)
    rw [C.s_s (by omega), show l + g + 1 - l = g + 1 by omega] at h2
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
  have high : ∀ k, l + g < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have bj : ∀ j, 1 ≤ j → j < g → F (j • (s - r)) = F ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    exact h1.trans (h2.trans (by congr 2))
  have step : ∀ i < m - 1, (∀ j, j ≤ g → i ≠ l - 1 + j) →
      F (((i + (m - l)) % (m - 1) + 1) • (s - r)) = F ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le g)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; congr 2; omega
    · have hgt : l + g < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  have class_step : ∀ rem < g, ∀ j < N, (∀ q ≤ g, g * j + rem ≠ l - 1 + q) →
      F ((g * ((j + p) % N) + rem + 1) • (s - r)) = F ((g * j + rem + 1) • (s - r)) := by
    intro rem hrem j hj havoid
    have h := step (g * j + rem) (by nlinarith) havoid
    have e : (g * j + rem + (m - l)) % (m - 1) = g * ((j + p) % N) + rem := by
      rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
      conv_lhs => rw [← Nat.div_add_mod (j + p) N]
      rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
          (g * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt (j + p) hNpos; nlinarith)]
    rwa [e] at h
  -- Every class `rem ∈ {1, …, g - 1}` has a single cut at `t0`, so it is constant.
  have class_const : ∀ rem, 1 ≤ rem → rem < g → ∀ j₁ < N, ∀ j₂ < N,
      F ((g * j₁ + rem + 1) • (s - r)) = F ((g * j₂ + rem + 1) • (s - r)) := by
    intro rem hr1 hr2
    have hconst := const_of_rotation (t := t0) (t' := t0)
      (f := fun j => F ((g * j + rem + 1) • (s - r))) cop ht0_lt
      (fun j hj hne _ => class_step rem hr2 j hj fun q hq e => by
        rcases eq_or_lt_of_le (show q ≤ g by omega) with hqg | hqlt
        · rw [hqg] at e
          have : g * j + rem = g * (t0 + 1) := by rw [Nat.mul_add, mul_one, hl1]; omega
          have hmod := congrArg (· % g) this
          rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hr2] at hmod
          omega
        · have : q = rem := by
            have hmod := congrArg (· % g) e
            rw [Nat.mul_add_mod, show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod,
              Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hqlt] at hmod
            exact hmod.symm
          have : g * j = g * t0 := by omega
          exact hne (Nat.eq_of_mul_eq_mul_left (by omega) this)) rfl
    intro j₁ h1 j₂ h2
    exact (hconst j₁ h1).trans (hconst j₂ h2).symm
  -- Class `0` has two cuts: `t0` (`l`) and `t0 + 1` (`l + g`), splitting into `0A` (`1`) and `0B` (`l`).
  have : NeZero N := ⟨by omega⟩
  have hunit : IsUnit (p : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
  set inv : ℕ := ((↑hunit.unit⁻¹ : ZMod N)).val with hinv_def
  have hinv_lt : inv < N := ZMod.val_lt _
  have hinv : (inv * p) % N = 1 := by
    have hmul : (↑hunit.unit⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
      have := Units.inv_mul hunit.unit
      exact (congrArg ((↑hunit.unit⁻¹ : ZMod N) * ·) hunit.unit_spec).symm.trans this
    have h := (ZMod.natCast_eq_natCast_iff' (inv * p) 1 N).1 (by
      rw [Nat.cast_mul, hinv_def, ZMod.natCast_zmod_val, hmul, Nat.cast_one])
    rwa [Nat.mod_eq_of_lt hN_ge2] at h
  have hinv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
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
  have pos_t01 : ((inv - 1) * p) % N = t0 + 1 := by
    have z : (((inv - 1) * p : ℕ) : ZMod N) = ((t0 + 1 : ℕ) : ZMod N) := by
      have z1 : (((inv - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show (inv - 1) * p + p = inv * p by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hinv_pos],
          ← ZMod.natCast_mod, hinv, Nat.cast_one]
      have z2 : ((t0 + 1 : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show t0 + 1 + p = (t0 + p) + 1 by omega, Nat.cast_add,
          ← ZMod.natCast_mod, ht0_next, Nat.cast_zero, zero_add, Nat.cast_one]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt ht01_lt] at this
  let g0 : ℕ → α := fun t => F ((g * ((t * p) % N) + 1) • (s - r))
  have g0_step : ∀ t < N, t ≠ inv - 1 → t ≠ N - 1 → g0 ((t + 1) % N) = g0 t := by
    intro t ht h1 h2
    dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    simpa using class_step 0 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have hq_eq : q = 0 ∨ q = g := by
        rcases eq_or_lt_of_le hq with hqg | hqlt
        · exact Or.inr hqg
        · left
          have hmod := congrArg (· % g) e
          rw [Nat.mul_add_mod, Nat.zero_mod, show l - 1 + q = g * t0 + q by rw [hl1],
            Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt] at hmod
          exact hmod.symm
      rcases hq_eq with rfl | hqg
      · have he : (t * p) % N = t0 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by omega)
        exact h2 (inj t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · rw [hqg] at e
        have he : (t * p) % N = t0 + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
          rw [Nat.mul_add, mul_one, hl1]; omega)
        exact h1 (inj t ht (inv - 1) (by omega) (he.trans pos_t01.symm))
  have g0_arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → t ≠ inv - 1 ∧ t ≠ N - 1) → g0 b = g0 a := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := g0_step b (by omega) (h b (by omega) (by omega)).1 (h b (by omega) (by omega)).2
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  have arcA : ∀ t < inv, g0 t = g0 0 := fun t ht =>
    g0_arc 0 t (Nat.zero_le _) (by omega) fun u _ hu2 => ⟨by omega, by omega⟩
  have arcB : ∀ t, inv ≤ t → t < N → g0 t = g0 (N - 1) := fun t h1 h2 =>
    (g0_arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 => ⟨by omega, by omega⟩).symm
  -- Connect all residue classes `1..g-1` and both arcs `0A, 0B` to `F ((l + 1) • (s - r))`.
  have h_l_eq : F (l • (s - r)) = F ((l + 1) • (s - r)) := b0
  have h_0B : g0 (N - 1) = F ((l + 1) • (s - r)) := by
    dsimp only [g0]; rw [pos_t0, show g * t0 + 1 = l by omega]; exact h_l_eq
  have h_c1 : ∀ j < N, F ((g * j + 1 + 1) • (s - r)) = F ((l + 1) • (s - r)) := fun j hj => by
    rw [class_const 1 (by omega) (by omega) j hj t0 ht0_lt]
    congr 2; omega
  have h_step2 : ∀ rem, 1 ≤ rem → rem + 2 < g →
      F ((rem + 3) • (s - r)) = F ((rem + 1) • (s - r)) := fun rem h1 h2 => by
    have hb := bj (rem + 1) (by omega) (by omega)
    have hc1 := class_const rem (by omega) (by omega) 0 (by omega) t0 ht0_lt
    have hc2 := class_const (rem + 2) (by omega) (by omega) t0 ht0_lt 0 (by omega)
    simp only [mul_zero, zero_add] at hc1 hc2
    rw [← hc2, show g * t0 + (rem + 2) + 1 = l + (rem + 1) + 1 by omega, ← hb,
      show rem + 1 = rem + 1 from rfl]
  have h_odd : ∀ rem, 1 ≤ rem → rem < g → rem % 2 = 1 →
      F ((rem + 1) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro rem h1 h2 hodd'
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · simpa using h_c1 0 (by omega)
      · rw [show rem + 1 = (rem - 2) + 3 by omega, h_step2 (rem - 2) (by omega) (by omega),
          show rem - 2 + 1 = (rem - 2) + 1 from rfl]
        exact ih (rem - 2) (by omega) (by omega) (by omega) (by omega)
  -- `0A` attaches to `g - 2` (which is odd!) via `b_{g-1}`.
  have h_0A : g0 0 = F ((l + 1) • (s - r)) := by
    have h1 : g0 (inv - 1) = F ((l + g) • (s - r)) := by
      dsimp only [g0]; rw [pos_t01]; congr 2; rw [Nat.mul_add, mul_one, hl1]; omega
    have h2 : F ((g - 1) • (s - r)) = F ((l + g) • (s - r)) := by
      simpa [show l + (g - 1) + 1 = l + g by omega] using bj (g - 1) (by omega) (by omega)
    rw [← arcA (inv - 1) (by omega), h1, ← h2,
      show g - 1 = (g - 2) + 1 by omega, h_odd (g - 2) (by omega) (by omega) (by omega)]
  -- `g - 1` (which is even!) attaches to `0B` via `top`.
  have h_gm1 : F (((g - 1) + 1) • (s - r)) = F ((l + 1) • (s - r)) := by
    rw [show g - 1 + 1 = g by omega, ← top_eq]
    have h1 : g0 inv = F ((g + 1) • (s - r)) := by dsimp only [g0]; rw [hinv, mul_one]
    rw [← h1, arcB inv le_rfl (by omega), h_0B]
  have h_even : ∀ rem, 1 ≤ rem → rem < g → rem % 2 = 0 →
      F ((rem + 1) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro rem h1 h2 hev
    have hd : ∀ d, rem + 2 * d ≤ g - 1 →
        F ((rem + 1) • (s - r)) = F ((rem + 2 * d + 1) • (s - r)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        rw [ih (by omega), show rem + 2 * (d + 1) + 1 = (rem + 2 * d) + 3 by omega,
          h_step2 (rem + 2 * d) (by omega) (by omega)]
    have hle := hd ((g - 1 - rem) / 2) (by omega)
    rw [show rem + 2 * ((g - 1 - rem) / 2) = g - 1 by omega] at hle
    exact hle.trans h_gm1
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_smul, zero_eq]
    · set qk := (k - 1) / g
      set rem := (k - 1) % g
      have hrem : rem < g := Nat.mod_lt _ (by omega)
      have hqk : qk < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
      have hk_eq : k = g * qk + rem + 1 := by
        have hdm : g * qk + rem = k - 1 := Nat.div_add_mod (k - 1) g
        omega
      rw [hk_eq]
      rcases Nat.eq_zero_or_pos rem with hr0 | hrpos
      · rw [hr0, add_zero]
        let t := (qk * inv) % N
        have ht : t < N := Nat.mod_lt _ hNpos
        have htp : (t * p) % N = qk := by
          rw [Nat.mod_mul_mod, show qk * inv * p = qk * (inv * p) by ring, Nat.mul_mod,
            hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hqk]
        have hg0_eq : g0 t = F ((g * qk + 1) • (s - r)) := by dsimp only [g0]; rw [htp]
        rw [← hg0_eq]
        rcases lt_or_ge t inv with ht1 | ht1
        · exact (arcA t ht1).trans h_0A
        · exact (arcB t ht1 ht).trans h_0B
      · rw [class_const rem hrpos hrem qk hqk 0 (by omega), mul_zero, zero_add]
        rcases Nat.mod_two_eq_zero_or_one rem with hev | hodd'
        · exact h_even rem hrpos hrem hev
        · exact h_odd rem hrpos hrem hodd'
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases hlt' : j < l + g
    · rcases Nat.lt_or_ge j l with h1 | h1
      · have h4 : j • (s - r) + s + s = (j + 1 + m - l) • (s - r) := by
          rw [← C.add_close, succ_nsmul]; abel
        rw [← hs _ ((C.mem_farBlock_odd hK hj).2 fun k _ => by omega), h4, even_]
      · have h' := sq_s (j - l + 1) (by omega) (by omega)
        rw [show l + (j - l + 1 - 1) = j by omega] at h'
        rw [h', even_]
    · have h4 : j • (s - r) + s + s = (j + 1 + m - l) • (s - r) := by
        rw [← C.add_close, succ_nsmul]; abel
      rw [← hs _ ((C.mem_farBlock_odd hK hj).2 fun k hk => by omega), h4, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = g` consecutive squares,
for any odd `g ≥ 3` with `gcd(m - l, m - 1) = g` and `gcd(m - l, m + 1) = g + 2`. -/
theorem connectedTwinOdd {g : ℕ} (st : Steps s r) (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (gP : Nat.gcd (m - l) (m + 1) = g + 2) :
    (taken s r (farBlock s r l g) (nearBlock s r l g)).Connected ∧
      (taken s r (farBlock s r l g)ᶜ (nearBlock s r l g)ᶜ).Connected := by
  have hl := C.lt
  have hge : g + 2 ≤ m - l := Nat.le_of_dvd (by omega) (gP ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hK : l + g < m := by omega
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constTwinOdd _ hg hodd gM hK (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constBlock (g := g + 2) (by omega) (by omega) gP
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

/-- **The first tour closes at `a` or `b`** after switching `K = g` consecutive squares for any odd
`g ≥ 3` with `gcd(m - l, m - 1) = g` and `l + g < m`. -/
theorem no_sideTwinOdd {g : ℕ} {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool}
    (su : Side a b P u) (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0)
    (hg : 3 ≤ g) (hodd : g % 2 = 1) (gM : Nat.gcd (m - l) (m - 1) = g) (hK : l + g < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l g → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearBlock (s : A ⧸ K) r l g → u (z + r) = u z) : False := by
  have hl := C.lt
  have h0 := C.pos
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have dM : g ∣ m - 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m - 1)
  have dL : g ∣ l - 1 := by
    have : m - 1 = (m - l) + (l - 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / g) ((m - 1) / g) := by
    have hmul : ((m - l) / g).gcd ((m - 1) / g) * g = g := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, gM]
    change ((m - l) / g).gcd ((m - 1) / g) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < g) (by rwa [one_mul])
  set N := (m - 1) / g with hN
  set p := (m - l) / g with hp
  set t0 := (l - 1) / g with ht0
  have hNg : g * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : g * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hl1 : g * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht01_lt : t0 + 1 < N := Nat.lt_of_mul_lt_mul_left (a := g) (by
    rw [Nat.mul_add, mul_one, hl1, hNg]; omega)
  have hNpos : 0 < N := Nat.zero_lt_of_lt ht01_lt
  have hN_ge2 : 1 < N := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le t0)) ht01_lt
  have hNodd : N % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ N := by omega
    have : 2 ∣ g * N := dvd_mul_of_dvd_right h2 g
    rw [hNg] at this; omega
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  have sq_s : ∀ j, 1 ≤ j → j ≤ g → u ((l + (j - 1)) • (s - r) + s) = u ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ g → u (j • (s - r)) = !u ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    have e : (l + j) • (s - r) + s + r = j • (s - r) + spot a b κ := by
      rw [← hκ, add_nsmul]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have zero_eq : u 0 = !u ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel] at h
    have hneg : u (l • (s - r) + s) = !u (-r) := by
      have := congrArg u (show l • (s - r) + s = (-r) + spot a b κ by rw [← hκ]; abel)
      rwa [odd_] at this
    rw [h, ← sq_s 1 le_rfl (by omega), show l + (1 - 1) = l by omega, hneg, Bool.not_not]
  have top_eq : u ((g + 1) • (s - r)) = u (g • (s - r)) := by
    have e : (g + 1) • (s - r) + spot a b κ = (l + g) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show g + 1 + l = (l + g) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + g) • (s - r) + s) = !u (g • (s - r)) := by
      have := congrArg (!·) (sq_r g (by omega) le_rfl); simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    have hfar : ((k • (s - r) + r : A) : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l g := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change (k' + 1) • ((s : A ⧸ K) - r) + r ∈ farBlock (s : A ⧸ K) r l g
      rw [r_s', C.mem_farBlock_odd hK (by omega)]
      intro j _ e'; omega
    rw [odd_, even_, hs _ hfar, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + g < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    rw [odd_, hs _ ((C.mem_farBlock_odd hK h2).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)] at h3
    have := congrArg (!·) h3; simpa using this
  have b0 : u (l • (s - r)) = u ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    have h2 : u (m • (s - r)) = u 0 := by rw [hω]; simpa [zero_add] using even_ 0
    rw [show l + m - l = m by omega, h2, zero_eq] at h1
    have := congrArg (!·) h1; simpa using this.symm
  have bj : ∀ j, 1 ≤ j → j < g → u (j • (s - r)) = !u ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [h1, h2, show l + (j + 1) = l + j + 1 by omega]
  have step : ∀ i < m - 1, (∀ j, j ≤ g → i ≠ l - 1 + j) →
      u (((i + (m - l)) % (m - 1) + 1) • (s - r)) = !u ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le g)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
    · have hgt : l + g < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
  have class_step : ∀ rem < g, ∀ j < N, (∀ q ≤ g, g * j + rem ≠ l - 1 + q) →
      u ((g * ((j + p) % N) + rem + 1) • (s - r)) = !u ((g * j + rem + 1) • (s - r)) := by
    intro rem hrem j hj havoid
    have h := step (g * j + rem) (by nlinarith) havoid
    have e : (g * j + rem + (m - l)) % (m - 1) = g * ((j + p) % N) + rem := by
      rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
      conv_lhs => rw [← Nat.div_add_mod (j + p) N]
      rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
          (g * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt (j + p) hNpos; nlinarith)]
    rwa [e] at h
  -- Single-cut classes `1, …, g - 1` preserve `u` across their cut.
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
        cases f ((t + p) % N) <;> by_cases hp' : k % 2 = 1 <;>
          simp [hp', show (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 by omega]
    have h := walk (N - 1) le_rfl
    have end_eq : (t + p + (N - 1) * p) % N = t := by
      rw [show t + p + (N - 1) * p = t + N * p by
        have : p + (N - 1) * p = N * p := by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [add_assoc, this], Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    rw [end_eq, decide_eq_false (by omega), Bool.xor_false] at h
    exact h
  have class_eq : ∀ rem, 1 ≤ rem → rem < g →
      u ((g * t0 + rem + 1) • (s - r)) = u ((rem + 1) • (s - r)) := by
    intro rem hr1 hr2
    have h := flip_one (f := fun j => u ((g * j + rem + 1) • (s - r))) ht0_lt fun j hj hne =>
      class_step rem hr2 j hj fun q hq e => by
        rcases eq_or_lt_of_le (show q ≤ g by omega) with hqg | hqlt
        · rw [hqg] at e
          have : g * j + rem = g * (t0 + 1) := by rw [Nat.mul_add, mul_one, hl1]; omega
          have hmod := congrArg (· % g) this
          rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hr2] at hmod
          omega
        · have : q = rem := by
            have hmod := congrArg (· % g) e
            rw [Nat.mul_add_mod, show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod,
              Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hqlt] at hmod
            exact hmod.symm
          have : g * j = g * t0 := by omega
          exact hne (Nat.eq_of_mul_eq_mul_left (by omega) this)
    rwa [ht0_next, mul_zero, zero_add] at h
  -- Step along bridge chain: `u ((rem + 3) • d) = !u ((rem + 1) • d)`.
  have step2 : ∀ rem, 1 ≤ rem → rem + 2 < g →
      u ((rem + 3) • (s - r)) = !u ((rem + 1) • (s - r)) := by
    intro rem h1 h2
    have hb := bj (rem + 1) (by omega) (by omega)
    have h1' := class_eq rem h1 (by omega)
    have h2' := class_eq (rem + 2) (by omega) (by omega)
    rw [show g * t0 + rem + 1 = l + rem by omega] at h1'
    rw [show g * t0 + (rem + 2) + 1 = l + (rem + 1) + 1 by omega] at h2'
    have := congrArg (!·) hb
    simp only [Bool.not_not] at this
    rw [show rem + 3 = rem + 2 + 1 by omega, ← h2', ← this]
  -- Odd chain (`1 → g - 2`) and even chain (`2 → g - 1`).
  have odd_chain : ∀ d, 1 + 2 * d < g →
      u ((1 + 2 * d + 1) • (s - r)) = (u (2 • (s - r)) ^^ decide (d % 2 = 1)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt'
      rw [show 1 + 2 * (d + 1) + 1 = (1 + 2 * d) + 3 by omega,
        step2 (1 + 2 * d) (by omega) (by omega), ih (by omega)]
      cases u (2 • (s - r)) <;> by_cases hp' : d % 2 = 1 <;>
        simp [hp', show (d + 1) % 2 = 1 ↔ d % 2 ≠ 1 by omega]
  have even_chain : ∀ d, 2 + 2 * d < g →
      u ((2 + 2 * d + 1) • (s - r)) = (u (3 • (s - r)) ^^ decide (d % 2 = 1)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt'
      rw [show 2 + 2 * (d + 1) + 1 = (2 + 2 * d) + 3 by omega,
        step2 (2 + 2 * d) (by omega) (by omega), ih (by omega)]
      cases u (3 • (s - r)) <;> by_cases hp' : d % 2 = 1 <;>
        simp [hp', show (d + 1) % 2 = 1 ↔ d % 2 ≠ 1 by omega]
  -- Connect endpoints of class `0`: `0A` = `[0, inv - 1]`, `0B` = `[inv, N - 1]`.
  have : NeZero N := ⟨by omega⟩
  have hunit : IsUnit (p : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
  set inv : ℕ := ((↑hunit.unit⁻¹ : ZMod N)).val with hinv_def
  have hinv_lt : inv < N := ZMod.val_lt _
  have hinv : (inv * p) % N = 1 := by
    have hmul : (↑hunit.unit⁻¹ : ZMod N) * (p : ZMod N) = 1 := by
      have := Units.inv_mul hunit.unit
      exact (congrArg ((↑hunit.unit⁻¹ : ZMod N) * ·) hunit.unit_spec).symm.trans this
    have h := (ZMod.natCast_eq_natCast_iff' (inv * p) 1 N).1 (by
      rw [Nat.cast_mul, hinv_def, ZMod.natCast_zmod_val, hmul, Nat.cast_one])
    rwa [Nat.mod_eq_of_lt hN_ge2] at h
  have hinv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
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
  have pos_t01 : ((inv - 1) * p) % N = t0 + 1 := by
    have z : (((inv - 1) * p : ℕ) : ZMod N) = ((t0 + 1 : ℕ) : ZMod N) := by
      have z1 : (((inv - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show (inv - 1) * p + p = inv * p by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hinv_pos],
          ← ZMod.natCast_mod, hinv, Nat.cast_one]
      have z2 : ((t0 + 1 : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show t0 + 1 + p = (t0 + p) + 1 by omega, Nat.cast_add,
          ← ZMod.natCast_mod, ht0_next, Nat.cast_zero, zero_add, Nat.cast_one]
      exact add_right_cancel (z1.trans z2.symm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt ht01_lt] at this
  let g0 : ℕ → Bool := fun t => u ((g * ((t * p) % N) + 1) • (s - r))
  have g0_step : ∀ t < N, t ≠ inv - 1 → t ≠ N - 1 → g0 ((t + 1) % N) = !g0 t := by
    intro t ht h1 h2
    dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    simpa using class_step 0 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have hq_eq : q = 0 ∨ q = g := by
        rcases eq_or_lt_of_le hq with hqg | hqlt
        · exact Or.inr hqg
        · left
          have hmod := congrArg (· % g) e
          rw [Nat.mul_add_mod, Nat.zero_mod, show l - 1 + q = g * t0 + q by rw [hl1],
            Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt] at hmod
          exact hmod.symm
      rcases hq_eq with rfl | hqg
      · have he : (t * p) % N = t0 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by omega)
        exact h2 (inj t ht (N - 1) (by omega) (he.trans pos_t0.symm))
      · rw [hqg] at e
        have he : (t * p) % N = t0 + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
          rw [Nat.mul_add, mul_one, hl1]; omega)
        exact h1 (inj t ht (inv - 1) (by omega) (he.trans pos_t01.symm))
  have g0_arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → t ≠ inv - 1 ∧ t ≠ N - 1) →
      g0 b = (g0 a ^^ decide ((b - a) % 2 = 1)) := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hs' := g0_step b (by omega) (h b (by omega) (by omega)).1 (h b (by omega) (by omega)).2
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
        cases g0 a <;> by_cases hp' : (b - a) % 2 = 1 <;>
          simp [hp', show (b + 1 - a) % 2 = 1 ↔ (b - a) % 2 ≠ 1 by omega]
  set pA : Bool := decide ((inv - 1) % 2 = 1) with hpA
  have hpB : decide ((N - 1 - inv) % 2 = 1) = !pA := by
    rw [hpA]; by_cases h : (inv - 1) % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  have arcA : g0 (inv - 1) = (g0 0 ^^ pA) := by
    simpa [hpA] using g0_arc 0 (inv - 1) (Nat.zero_le _) (by omega) fun u _ hu2 =>
      ⟨by omega, by omega⟩
  have arcB : g0 (N - 1) = (g0 inv ^^ !pA) := by
    rw [← hpB]; exact g0_arc inv (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      ⟨by omega, by omega⟩
  -- Bridge equations at the 4 ends of `0A` and `0B`.
  have h_0B_end : g0 (N - 1) = u (2 • (s - r)) := by
    have h1 : g0 (N - 1) = u (l • (s - r)) := by dsimp only [g0]; rw [pos_t0]; congr 2; omega
    have h2 : u ((l + 1) • (s - r)) = u (2 • (s - r)) := by
      simpa [show g * t0 + 1 + 1 = l + 1 by omega] using class_eq 1 (by omega) (by omega)
    exact h1.trans (b0.trans h2)
  have h_0A_start : g0 0 = !u (3 • (s - r)) := by
    have h1 : g0 0 = u (1 • (s - r)) := by dsimp only [g0]; simp
    have h2 : u (1 • (s - r)) = !u ((l + 2) • (s - r)) := by
      simpa using bj 1 le_rfl (by omega)
    have h3 : u ((l + 2) • (s - r)) = u (3 • (s - r)) := by
      simpa [show g * t0 + 2 + 1 = l + 2 by omega] using class_eq 2 (by omega) (by omega)
    exact h1.trans (h2.trans (by rw [h3]))
  set d := (g - 3) / 2 with hd
  have hodd_end : u ((g - 1) • (s - r)) = (u (2 • (s - r)) ^^ decide (d % 2 = 1)) := by
    have h := odd_chain d (by omega)
    rwa [show 1 + 2 * d + 1 = g - 1 by omega] at h
  have heven_end : u (g • (s - r)) = (u (3 • (s - r)) ^^ decide (d % 2 = 1)) := by
    have h := even_chain d (by omega)
    rwa [show 2 + 2 * d + 1 = g by omega] at h
  have h_0A_end : g0 (inv - 1) = !u ((g - 1) • (s - r)) := by
    have h1 : g0 (inv - 1) = u ((l + g) • (s - r)) := by
      dsimp only [g0]; rw [pos_t01]; congr 2; rw [Nat.mul_add, mul_one, hl1]; omega
    have h2 := bj (g - 1) (by omega) (by omega)
    rw [show l + (g - 1) + 1 = l + g by omega] at h2
    have := congrArg (!·) h2
    simpa [h1] using this.symm
  have h_0B_start : g0 inv = u (g • (s - r)) := by
    have h1 : g0 inv = u ((g + 1) • (s - r)) := by dsimp only [g0]; rw [hinv, mul_one]
    exact h1.trans top_eq
  -- Combine: the two `decide (d % 2 = 1)` cancel, leaving `u 2 = u 2 ^^ true`!
  have e1 : u (2 • (s - r)) = (u (3 • (s - r)) ^^ pA ^^ decide (d % 2 = 1)) := by
    have ha := h_0A_end.symm.trans arcA
    rw [hodd_end, h_0A_start] at ha
    have ha' := congrArg (!·) ha
    simp only [Bool.not_not] at ha'
    have h2 := congrArg (· ^^ decide (d % 2 = 1)) ha'
    have hcancel : ((u (2 • (s - r)) ^^ decide (d % 2 = 1)) ^^ decide (d % 2 = 1)) =
        u (2 • (s - r)) := by cases u (2 • (s - r)) <;> cases decide (d % 2 = 1) <;> rfl
    rw [hcancel] at h2
    have hflip : (!((!u (3 • (s - r))) ^^ pA)) = (u (3 • (s - r)) ^^ pA) := by
      cases u (3 • (s - r)) <;> cases pA <;> rfl
    rwa [hflip] at h2
  have e2 : u (2 • (s - r)) = (u (3 • (s - r)) ^^ decide (d % 2 = 1) ^^ !pA) := by
    rw [← h_0B_end, arcB, h_0B_start, heven_end]
  have contr := e1.symm.trans e2
  revert contr
  cases u (3 • (s - r)) <;> cases pA <;> cases decide (d % 2 = 1) <;> decide

/-- **Two steps equal to their own opposite: corner walk for every odd twin pair `(g, g + 2)`.**

For **any** odd `g ≥ 3`, whenever `gcd(m - l, m - 1) = g` and `gcd(m - l, m + 1) = g + 2`
(with `m` even, `0 < l`, `l + 1 < m`), switching the `K = g` consecutive squares
`(l + 1) (s - r), …, (l + g) (s - r)` splits the edges into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_corner_twin_odd [Finite A] {g : ℕ}
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (gP : Nat.gcd (m - l) (m + 1) = g + 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have hge : g + 2 ≤ m - l := Nat.le_of_dvd (by omega) (gP ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hK : l + g < m := by omega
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
        have hg_eq : g = m - 1 := by rw [hml, Nat.gcd_self] at gM; exact gM.symm
        have hgp_eq : g + 2 ≤ m - 1 := by rw [hml] at hge; exact hge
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
  obtain ⟨con₁, con₂⟩ := C.connectedTwinOdd st hg hodd gM gP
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
  exact no_sideTwinOdd su C even hg hodd gM hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
