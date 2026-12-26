module

public import MusicConjectures.Paths.FibreCornerRedGen

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = 5` and `gcd(m - l, m + 1) = 3`

Combines `red_constRedGen` and `no_sideRedGen` from `FibreCornerRedGen.lean` (at `g = 5`, `K = 4`)
with a direct proof that the second (blue) colour is a single cycle when `gcd(m - l, m + 1) = 3`
and `K = 4`:

- **`isHamiltonDecomposableInto_of_corner_red_five_blue_three`**: whenever `gcd(m - l, m - 1) = 5`,
  `gcd(m - l, m + 1) = 3`, and `l + 4 < m` (actually guaranteed whenever `5 ∣ m - l` and `l + 1 < m`),
  switching the `K = 4` consecutive squares `(l + 1) (s - r), …, (l + 4) (s - r)` splits the
  edges into three Hamilton cycles. No extra inequality on `inv` is needed.

On the blue colour, each residue class `rem ∈ {0, 1, 2}` mod `3` has exactly two cuts (consecutive
in the rotation by `p = (m - l) / 3` modulo `N = (m + 1) / 3`):
- classes `0` and `1` split at `t = inv - 1` (`q + 1`) and `t = N - 1` (`q`) into `A = [0, inv - 1]`
  and `B = [inv, N - 1]`;
- class `2` splits at `t = N - 1 - inv` (`q - 1`) and `t = N - 1` (`q`) into `A = [0, N - 1 - inv]`
  and `B = [N - inv, N - 1]`.

The five bridges link all six arcs in the single path
`(0, A) —(last)— (1, A) —(b0)— (2, A) —(b1)— (0, B) —(b2)— (1, B) —(b3)— (2, B)`
(`blue_constBlue3K4`).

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

/-- The second colour is a single cycle on the quotient after switching `K = 4` consecutive
squares, when `gcd(m - l, m + 1) = 3` and `l + 4 < m`. -/
theorem blue_constBlue3K4 {α : Type*} (F : B → α)
    (g3 : Nat.gcd (m - l) (m + 1) = 3) (hK : l + 4 < m)
    (hs : ∀ x ∉ farBlock s r l 4, F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l 4, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have dP : 3 ∣ m - l := g3 ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have dM : 3 ∣ m + 1 := g3 ▸ Nat.gcd_dvd_right (m - l) (m + 1)
  have hlt := C.lt
  have hpos := C.pos
  have dL : 3 ∣ l + 1 := by
    have : m + 1 = (m - l) + (l + 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 3) ((m + 1) / 3) := by
    have hmul : ((m - l) / 3).gcd ((m + 1) / 3) * 3 = 3 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, g3]
    change ((m - l) / 3).gcd ((m + 1) / 3) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3) (by rwa [one_mul])
  set N := (m + 1) / 3 with hN
  set p := (m - l) / 3 with hp
  set q := (l + 1) / 3 with hqdef
  have hNg : 3 * N = m + 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : 3 * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hl1 : 3 * q = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have hqpos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) dL) (by omega)
  have hqp : q + p = N := by omega
  have hq1_lt : q + 1 < N := by omega
  have hNpos : 0 < N := by omega
  have far_ : ∀ k ≤ l + 4, F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + 4 → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + 4 < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)]; omega
    · rw [C.mem_nearBlock hK h2]; omega
  have step : ∀ i < m + 1, (∀ j, j ≤ 5 → i ≠ l + j) →
      F (((i + (m - l)) % (m + 1)) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h6 | h6
    · rw [← far_ i (by omega), ← hr (i • (s - r) + s) (by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega), C.add_close, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hnr' : i • (s - r) + r ∉ nearBlock s r l 4 := by
        have hnr : i • (s - r) + r ∉ near s r l := by
          rcases eq_or_lt_of_le (show i ≤ m by omega) with h7 | h7
          · rw [h7, C.full, ← zero_smul ℕ (s - r)]
            exact C.mem_near_r (by omega) (by omega)
          · exact C.mem_near_r h7 (havoid 1 (by omega))
        simp only [nearBlock, Set.mem_ofPred_eq]
        have ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rintro (h | ⟨k, hk1, hk2, h⟩ | ⟨k, hk1, hk2, h⟩)
        · exact hnr h
        · rw [hi', r_s'] at h; exact C.odd' i' (l + k) h.symm
        · rw [hi', r_s'] at h
          have hi'eq : i' = l + k := C.inj (by omega) (by omega) (add_right_cancel h)
          exact havoid (k + 1) (by omega) (by omega)
      have hgt : l + 4 < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      rw [← near_ i hgt (by omega), ← hr _ hnr', C.r_r (by omega),
        show i + (m - l) = i - l - 1 + (m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  -- Modular inverse of `p` mod `N`.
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
    rwa [Nat.mod_eq_of_lt (show 1 < N by omega)] at h
  have hinv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  have pos_q : ((N - 1) * p) % N = q := by
    have h1 : (((N - 1) * p) + p : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)], Nat.mul_mod_right]
    have h2 : (q + p : ℕ) % N = 0 := by rw [hqp, Nat.mod_self]
    have e : (((N - 1) * p : ℕ) : ZMod N) = ((q : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((q : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show q < N by omega)] at h3
  have pos_q1 : ((inv - 1) * p) % N = q + 1 := by
    have z : (((inv - 1) * p : ℕ) : ZMod N) = ((q + 1 : ℕ) : ZMod N) := by
      have z1 : (((inv - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show (inv - 1) * p + p = inv * p by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hinv_pos],
          ← ZMod.natCast_mod, hinv, Nat.cast_one]
      have z2 : ((q + 1 : ℕ) : ZMod N) + (p : ZMod N) = 1 := by
        rw [← Nat.cast_add, show q + 1 + p = N + 1 by omega, Nat.cast_add,
          ZMod.natCast_self, zero_add, Nat.cast_one]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt hq1_lt] at h3
  have pos_qm1 : ((N - 1 - inv) * p) % N = q - 1 := by
    have h1 : ((N - 1 - inv) * p + inv * p) % N = q := by
      rw [show (N - 1 - inv) * p + inv * p = (N - 1) * p by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)], pos_q]
    have h2 : (((q - 1 : ℕ) : ZMod N) + 1) = ((q : ℕ) : ZMod N) := by
      push_cast [Nat.cast_sub hqpos]; ring
    have e : (((N - 1 - inv) * p : ℕ) : ZMod N) = ((q - 1 : ℕ) : ZMod N) := by
      have z1 : (((N - 1 - inv) * p : ℕ) : ZMod N) + 1 = ((q : ℕ) : ZMod N) := by
        have zi : ((inv * p : ℕ) : ZMod N) = 1 := by
          rw [← ZMod.natCast_mod, hinv, Nat.cast_one]
        rw [← zi, ← Nat.cast_add, ← ZMod.natCast_mod, h1]
      exact add_right_cancel (z1.trans h2.symm)
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show q - 1 < N by omega)] at h3
  -- Parameterized arcs for each residue class `rem ∈ {0, 1, 2}`.
  let g : ℕ → ℕ → α := fun rem t => F ((3 * ((t * p) % N) + rem) • (s - r))
  have g_step : ∀ rem < 3, ∀ t < N, (∀ j ≤ 5, 3 * ((t * p) % N) + rem ≠ l + j) →
      g rem ((t + 1) % N) = g rem t := by
    intro rem hrem t ht havoid
    dsimp only [g]
    have h := step (3 * ((t * p) % N) + rem) (by have := Nat.mod_lt (t * p) hNpos; nlinarith) havoid
    have e : (3 * ((t * p) % N) + rem + (m - l)) % (m + 1) =
        3 * (((t + 1) % N * p) % N) + rem := by
      have h1 : ((t + 1) % N * p) % N = ((t * p) % N + p) % N := by
        rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
      rw [h1, show 3 * ((t * p) % N) + rem + (m - l) = 3 * ((t * p) % N + p) + rem by
        rw [← hpg]; ring]
      conv_lhs => rw [← Nat.div_add_mod ((t * p) % N + p) N]
      rw [show 3 * (N * (((t * p) % N + p) / N) + ((t * p) % N + p) % N) + rem =
          (3 * (((t * p) % N + p) % N) + rem) + (m + 1) * (((t * p) % N + p) / N) by
            rw [← hNg]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt ((t * p) % N + p) hNpos; nlinarith)]
    rwa [e] at h
  have g_arc : ∀ rem < 3, ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j ≤ 5, 3 * ((t * p) % N) + rem ≠ l + j) →
      g rem b = g rem a := by
    intro rem hrem a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := g_step rem hrem b (by omega) (h b (by omega) (by omega))
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  -- Cut avoidance for classes `0, 1` (`q` at `N - 1`, `q + 1` at `inv - 1`) and class `2` (`q - 1` at `N - 1 - inv`, `q` at `N - 1`).
  have a0A : ∀ t < inv, g 0 t = g 0 (inv - 1) := fun t ht =>
    (g_arc 0 (by omega) t (inv - 1) (by omega) (by omega) fun u hu1 hu2 j hj e => by
      have : (u * p) % N = q ∨ (u * p) % N = q + 1 := by omega
      rcases this with he | he
      · have := inj u (by omega) (N - 1) (by omega) (he.trans pos_q.symm); omega
      · have := inj u (by omega) (inv - 1) (by omega) (he.trans pos_q1.symm); omega).symm
  have a0B : ∀ t, inv ≤ t → t < N → g 0 t = g 0 (N - 1) := fun t h1 h2 =>
    (g_arc 0 (by omega) t (N - 1) (by omega) (by omega) fun u hu1 hu2 j hj e => by
      have : (u * p) % N = q ∨ (u * p) % N = q + 1 := by omega
      rcases this with he | he
      · have := inj u (by omega) (N - 1) (by omega) (he.trans pos_q.symm); omega
      · have := inj u (by omega) (inv - 1) (by omega) (he.trans pos_q1.symm); omega).symm
  have a1A : ∀ t < inv, g 1 t = g 1 (inv - 1) := fun t ht =>
    (g_arc 1 (by omega) t (inv - 1) (by omega) (by omega) fun u hu1 hu2 j hj e => by
      have : (u * p) % N = q ∨ (u * p) % N = q + 1 := by omega
      rcases this with he | he
      · have := inj u (by omega) (N - 1) (by omega) (he.trans pos_q.symm); omega
      · have := inj u (by omega) (inv - 1) (by omega) (he.trans pos_q1.symm); omega).symm
  have a1B : ∀ t, inv ≤ t → t < N → g 1 t = g 1 (N - 1) := fun t h1 h2 =>
    (g_arc 1 (by omega) t (N - 1) (by omega) (by omega) fun u hu1 hu2 j hj e => by
      have : (u * p) % N = q ∨ (u * p) % N = q + 1 := by omega
      rcases this with he | he
      · have := inj u (by omega) (N - 1) (by omega) (he.trans pos_q.symm); omega
      · have := inj u (by omega) (inv - 1) (by omega) (he.trans pos_q1.symm); omega).symm
  have a2A : ∀ t < N - inv, g 2 t = g 2 (N - 1 - inv) := fun t ht =>
    (g_arc 2 (by omega) t (N - 1 - inv) (by omega) (by omega) fun u hu1 hu2 j hj e => by
      have : (u * p) % N = q - 1 ∨ (u * p) % N = q := by omega
      rcases this with he | he
      · have := inj u (by omega) (N - 1 - inv) (by omega) (he.trans pos_qm1.symm); omega
      · have := inj u (by omega) (N - 1) (by omega) (he.trans pos_q.symm); omega).symm
  have a2B : ∀ t, N - inv ≤ t → t < N → g 2 t = g 2 (N - 1) := fun t h1 h2 =>
    (g_arc 2 (by omega) t (N - 1) (by omega) (by omega) fun u hu1 hu2 j hj e => by
      have : (u * p) % N = q - 1 ∨ (u * p) % N = q := by omega
      rcases this with he | he
      · have := inj u (by omega) (N - 1 - inv) (by omega) (he.trans pos_qm1.symm); omega
      · have := inj u (by omega) (N - 1) (by omega) (he.trans pos_q.symm); omega).symm
  -- Five bridges: `l + j = j + 1` (`0 ≤ j < 4`) and `l + 4 = l + 5`.
  have b_step : ∀ j < 4, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + 4) • (s - r)) = F ((l + 5) • (s - r)) := by
    have h1 := near_ (l + 5) (by omega) (by omega)
    rw [show l + 5 = (l + 4) + 1 by omega, r_s'] at h1
    exact (far_ (l + 4) le_rfl).symm.trans h1
  -- Chain: `(0, A) —(last)— (1, A) —(b0)— (2, A) —(b1)— (0, B) —(b2)— (1, B) —(b3)— (2, B)`.
  have e_last : g 0 (inv - 1) = g 1 (inv - 1) := by
    dsimp only [g]; rw [pos_q1]
    simpa [show 3 * (q + 1) = l + 4 by omega, show 3 * (q + 1) + 1 = l + 5 by omega] using b_last
  have e_b0 : g 2 (N - 1 - inv) = g 1 0 := by
    dsimp only [g]; rw [pos_qm1, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    simpa [show 3 * (q - 1) + 2 = l by omega] using b_step 0 (by omega)
  have e_b1 : g 0 (N - 1) = g 2 0 := by
    dsimp only [g]; rw [pos_q, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    simpa [show 3 * q = l + 1 by omega] using b_step 1 (by omega)
  have e_b2 : g 1 (N - 1) = g 0 inv := by
    dsimp only [g]; rw [pos_q, hinv]
    simpa [show 3 * q + 1 = l + 2 by omega] using b_step 2 (by omega)
  have e_b3 : g 2 (N - 1) = g 1 inv := by
    dsimp only [g]; rw [pos_q, hinv]
    simpa [show 3 * q + 2 = l + 3 by omega] using b_step 3 (by omega)
  -- Express all 6 arc representatives in terms of `g 0 (N - 1) = F ((l + 1) • (s - r))`.
  have r2A : g 2 (N - 1 - inv) = g 0 (N - 1) :=
    (a2A 0 (by omega)).symm.trans e_b1.symm
  have r1A : g 1 (inv - 1) = g 0 (N - 1) :=
    (a1A 0 (by omega)).symm.trans (e_b0.symm.trans r2A)
  have r0A : g 0 (inv - 1) = g 0 (N - 1) :=
    e_last.trans r1A
  have r1B : g 1 (N - 1) = g 0 (N - 1) :=
    e_b2.trans (a0B inv le_rfl (by omega))
  have r2B : g 2 (N - 1) = g 0 (N - 1) :=
    e_b3.trans ((a1B inv le_rfl (by omega)).trans r1B)
  have g_all : ∀ rem < 3, ∀ t < N, g rem t = g 0 (N - 1) := fun rem hrem t ht => by
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
    · rcases lt_or_ge t inv with h | h
      · exact (a0A t h).trans r0A
      · exact a0B t h ht
    · rcases lt_or_ge t inv with h | h
      · exact (a1A t h).trans r1A
      · exact (a1B t h ht).trans r1B
    · rcases lt_or_ge t (N - inv) with h | h
      · exact (a2A t h).trans r2A
      · exact (a2B t h ht).trans r2B
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    let qk := k / 3
    let rem := k % 3
    have hrem : rem < 3 := Nat.mod_lt _ (by omega)
    have hqk : qk < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    let t := (qk * inv) % N
    have ht : t < N := Nat.mod_lt _ hNpos
    have htp : (t * p) % N = qk := by
      rw [Nat.mod_mul_mod, show qk * inv * p = qk * (inv * p) by ring, Nat.mul_mod,
        hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hqk]
    have h := g_all rem hrem t ht
    dsimp only [g] at h
    rw [htp, pos_q, show 3 * qk + rem = k by exact Nat.div_add_mod k 3,
      show 3 * q + 0 = l + 1 by omega] at h
    exact h
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j ≤ l + 4
    · rw [far_ j h1, even_]
    · rw [← hr _ (by rw [C.mem_nearBlock_odd hK hj]; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = 4` consecutive squares,
when `gcd(m - l, m - 1) = 5` and `gcd(m - l, m + 1) = 3`. -/
theorem connectedRed5B3 (st : Steps s r) (g5 : Nat.gcd (m - l) (m - 1) = 5)
    (g3 : Nat.gcd (m - l) (m + 1) = 3) :
    (taken s r (farBlock s r l 4) (nearBlock s r l 4)).Connected ∧
      (taken s r (farBlock s r l 4)ᶜ (nearBlock s r l 4)ᶜ).Connected := by
  have hl := C.lt
  have h5 : 5 ≤ m - l := Nat.le_of_dvd (by omega) (g5 ▸ Nat.gcd_dvd_left (m - l) (m - 1))
  have hK : l + 4 < m := by omega
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRedGen _ (g := 5) (by omega) (by omega) g5 hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constBlue3K4 _ g3 hK (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **A diagonal and one corner, `gcd(m - l, m - 1) = 5` and `gcd(m - l, m + 1) = 3`**:
switching the four adjacent squares `(l + 1) (s - r), …, (l + 4) (s - r)` yields three Hamilton
cycles, unconditionally for every even `m` and `0 < l`, `l + 1 < m`. -/
theorem isHamiltonDecomposableInto_of_corner_red_five_blue_three [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (g5 : Nat.gcd (m - l) (m - 1) = 5) (g3 : Nat.gcd (m - l) (m + 1) = 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have h5 : 5 ≤ m - l := Nat.le_of_dvd (by omega) (g5 ▸ Nat.gcd_dvd_left (m - l) (m - 1))
  have hK : l + 4 < m := by omega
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
        have hm_eq : m = 6 := by
          have hg_eq : 5 = m - 1 := by rw [hml, Nat.gcd_self] at g5; exact g5.symm
          omega
        rw [hml, hm_eq] at g3
        have : Nat.gcd (6 - 1) (6 + 1) = 1 := by decide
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
  obtain ⟨con₁, con₂⟩ := C.connectedRed5B3 st g5 g3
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
  exact no_sideRedGen (g := 5) su C even (by omega) (by omega) g5 hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
