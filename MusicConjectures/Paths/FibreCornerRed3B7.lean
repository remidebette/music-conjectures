module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = 3` and `gcd(m - l, m + 1) = 7`

Combines `blue_constBlock` from `FibreCornerBlock.lean` (at `g = 7`, `K = 5`) with a direct proof
of the first (red) colour when `gcd(m - l, m - 1) = 3` and `K = 5`:

- **`isHamiltonDecomposableInto_of_corner_red_three_blue_seven`**: whenever `gcd(m - l, m - 1) = 3`
  and `gcd(m - l, m + 1) = 7` (with `m` even, `0 < l`, `l + 1 < m`), switching the `K = 5`
  consecutive squares `(l + 1) (s - r), …, (l + 5) (s - r)` splits the edges into three Hamilton
  cycles. No extra inequality on `inv` is needed (`7 ∣ m - l` and `l + 1 < m` automatically give
  `l + 5 < m`).

On the red colour, each residue class `rem ∈ {0, 1, 2}` mod `3` has exactly two cuts, at `t0`
(`t = N - 1`) and `t0 + 1` (`t = inv - 1`), splitting into `A = [0, inv - 1]` (length `inv - 1`)
and `B = [inv, N - 1]` (length `N - 1 - inv`). The six bridges link all six arcs in the single
6-cycle
`(0, A) —(b2)— (1, A) —(b3)— (2, A) —(b4)— (0, B) —(b0)— (1, B) —(top)— (2, B) —(b1)— (0, A)`
(`red_constRed3K5`). Along that cycle, four bridges (`b1, b2, b3, b4`) flip `u` and two (`b0, top`)
preserve it, while the arc lengths sum to `3 * (inv - 1) + 3 * (N - 1 - inv) = 3 * (N - 2)`, which
is odd because `3 * N = m - 1` is odd (`no_sideRed3K5`).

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

/-- The first colour is a single cycle on the quotient after switching `K = 5` consecutive squares,
when `gcd(m - l, m - 1) = 3` and `l + 5 < m`. -/
theorem red_constRed3K5 {α : Type*} (F : B → α)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (hK : l + 5 < m)
    (hs : ∀ x ∈ farBlock s r l 5, F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l 5, F (x + r) = F x) :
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
  set t0 := (l - 1) / 3 with ht0
  have hNg : 3 * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : 3 * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hl1 : 3 * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht01_lt : t0 + 1 < N := by omega
  have hNpos : 0 < N := by omega
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  -- Bridges at the 5 switched squares.
  have sq_s : ∀ j, 1 ≤ j → j ≤ 5 → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 5 → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rw [C.add_close, C.mod, show l + j + m - l = j + m by omega, Nat.add_mod_right, ← C.mod] at h
    exact h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl (by omega)
    simpa using h.trans h1
  have top_eq : F (6 • (s - r)) = F (5 • (s - r)) := by
    have h1 := sq_r 5 (by omega) le_rfl
    have h2 := hs ((l + 5) • (s - r) + s)
      ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega)
    rw [C.s_s (by omega), show l + 5 + 1 - l = 6 by omega] at h2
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
  have high : ∀ k, l + 5 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have bj : ∀ j, 1 ≤ j → j < 5 → F (j • (s - r)) = F ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    exact h1.trans (h2.trans (by congr 2))
  have step : ∀ i < m - 1, (∀ j, j ≤ 5 → i ≠ l - 1 + j) →
      F (((i + (m - l)) % (m - 1) + 1) • (s - r)) = F ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 5)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; congr 2; omega
    · have hgt : l + 5 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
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
  -- Parameterized arcs for each residue class `rem ∈ {0, 1, 2}`.
  let g : ℕ → ℕ → α := fun rem t => F ((3 * ((t * p) % N) + rem + 1) • (s - r))
  have g_step : ∀ rem < 3, ∀ t < N, (∀ j ≤ 5, 3 * ((t * p) % N) + rem ≠ l - 1 + j) →
      g rem ((t + 1) % N) = g rem t := by
    intro rem hrem t ht havoid
    dsimp only [g]
    have h := step (3 * ((t * p) % N) + rem) (by have := Nat.mod_lt (t * p) hNpos; nlinarith) havoid
    have e : (3 * ((t * p) % N) + rem + (m - l)) % (m - 1) =
        3 * (((t + 1) % N * p) % N) + rem := by
      have h1 : ((t + 1) % N * p) % N = ((t * p) % N + p) % N := by
        rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
      rw [h1, show 3 * ((t * p) % N) + rem + (m - l) = 3 * ((t * p) % N + p) + rem by
        rw [← hpg]; ring]
      conv_lhs => rw [← Nat.div_add_mod ((t * p) % N + p) N]
      rw [show 3 * (N * (((t * p) % N + p) / N) + ((t * p) % N + p) % N) + rem =
          (3 * (((t * p) % N + p) % N) + rem) + (m - 1) * (((t * p) % N + p) / N) by
            rw [← hNg]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt ((t * p) % N + p) hNpos; nlinarith)]
    rwa [e] at h
  have g_arc : ∀ rem < 3, ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j ≤ 5, 3 * ((t * p) % N) + rem ≠ l - 1 + j) →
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
  have avoid : ∀ rem < 3, ∀ u < N, u ≠ inv - 1 → u ≠ N - 1 →
      ∀ j ≤ 5, 3 * ((u * p) % N) + rem ≠ l - 1 + j := by
    intro rem hrem u hu h1 h2 j hj e
    have ht_eq : (u * p) % N = t0 ∨ (u * p) % N = t0 + 1 := by omega
    rcases ht_eq with he | he
    · exact h2 (inj u hu (N - 1) (by omega) (he.trans pos_t0.symm))
    · exact h1 (inj u hu (inv - 1) (by omega) (he.trans pos_t01.symm))
  have arcA : ∀ rem < 3, ∀ t < inv, g rem t = g rem (inv - 1) := fun rem hrem t ht =>
    (g_arc rem hrem t (inv - 1) (by omega) (by omega) fun u _ hu2 =>
      avoid rem hrem u (by omega) (by omega) (by omega)).symm
  have arcB : ∀ rem < 3, ∀ t, inv ≤ t → t < N → g rem t = g rem (N - 1) := fun rem hrem t h1 h2 =>
    (g_arc rem hrem t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid rem hrem u (by omega) (by omega) (by omega)).symm
  -- Six bridges forming a single 6-cycle:
  -- `(0, A) —(b2)— (1, A) —(b3)— (2, A) —(b4)— (0, B) —(b0)— (1, B) —(top)— (2, B) —(b1)— (0, A)`.
  have eb2 : g 0 (inv - 1) = g 1 0 := by
    dsimp only [g]; rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    simpa [show 3 * (t0 + 1) + 0 + 1 = l + 3 by omega] using (bj 2 (by omega) (by omega)).symm
  have eb3 : g 1 (inv - 1) = g 2 0 := by
    dsimp only [g]; rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    simpa [show 3 * (t0 + 1) + 1 + 1 = l + 4 by omega] using (bj 3 (by omega) (by omega)).symm
  have eb4 : g 2 (inv - 1) = g 0 inv := by
    dsimp only [g]; rw [pos_t01, hinv]
    simpa [show 3 * (t0 + 1) + 2 + 1 = l + 5 by omega] using (bj 4 (by omega) (by omega)).symm
  have eb0 : g 0 (N - 1) = g 1 (N - 1) := by
    dsimp only [g]; rw [pos_t0]
    simpa [show 3 * t0 + 0 + 1 = l by omega, show 3 * t0 + 1 + 1 = l + 1 by omega] using b0
  have etop : g 1 inv = g 2 inv := by
    dsimp only [g]; rw [hinv]
    simpa [show 3 * 1 + 1 + 1 = 5 by omega, show 3 * 1 + 2 + 1 = 6 by omega] using top_eq.symm
  have eb1 : g 2 (N - 1) = g 0 0 := by
    dsimp only [g]; rw [pos_t0, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    simpa [show 3 * t0 + 2 + 1 = l + 2 by omega] using (bj 1 (by omega) (by omega)).symm
  -- Express all 6 arc representatives in terms of `g 1 (N - 1) = F ((l + 1) • (s - r))`.
  have r0B : g 0 (N - 1) = g 1 (N - 1) := eb0
  have r2B : g 2 (N - 1) = g 1 (N - 1) :=
    (arcB 2 (by omega) inv le_rfl (by omega)).symm.trans
      (etop.symm.trans (arcB 1 (by omega) inv le_rfl (by omega)))
  have r0A : g 0 (inv - 1) = g 1 (N - 1) :=
    (arcA 0 (by omega) 0 (by omega)).symm.trans (eb1.symm.trans r2B)
  have r1A : g 1 (inv - 1) = g 1 (N - 1) :=
    (arcA 1 (by omega) 0 (by omega)).symm.trans (eb2.symm.trans r0A)
  have r2A : g 2 (inv - 1) = g 1 (N - 1) :=
    (arcA 2 (by omega) 0 (by omega)).symm.trans (eb3.symm.trans r1A)
  have g_all : ∀ rem < 3, ∀ t < N, g rem t = g 1 (N - 1) := fun rem hrem t ht => by
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
    · rcases lt_or_ge t inv with h | h
      · exact (arcA 0 (by omega) t h).trans r0A
      · exact (arcB 0 (by omega) t h ht).trans r0B
    · rcases lt_or_ge t inv with h | h
      · exact (arcA 1 (by omega) t h).trans r1A
      · exact arcB 1 (by omega) t h ht
    · rcases lt_or_ge t inv with h | h
      · exact (arcA 2 (by omega) t h).trans r2A
      · exact (arcB 2 (by omega) t h ht).trans r2B
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_smul, zero_eq]
    · let qk := (k - 1) / 3
      let rem := (k - 1) % 3
      have hrem : rem < 3 := Nat.mod_lt _ (by omega)
      have hqk : qk < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
      let t := (qk * inv) % N
      have ht : t < N := Nat.mod_lt _ hNpos
      have htp : (t * p) % N = qk := by
        rw [Nat.mod_mul_mod, show qk * inv * p = qk * (inv * p) by ring, Nat.mul_mod,
          hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hqk]
      have h' := g_all rem hrem t ht
      dsimp only [g] at h'
      rw [htp, pos_t0, show 3 * qk + rem + 1 = k by have := Nat.div_add_mod (k - 1) 3; omega,
        show 3 * t0 + 1 + 1 = l + 1 by omega] at h'
      exact h'
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases hlt' : j < l + 5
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

/-- Both colours are Hamilton cycles of the quotient after switching `K = 5` consecutive squares,
when `gcd(m - l, m - 1) = 3` and `gcd(m - l, m + 1) = 7`. -/
theorem connectedRed3B7 (st : Steps s r) (gM : Nat.gcd (m - l) (m - 1) = 3)
    (g7 : Nat.gcd (m - l) (m + 1) = 7) :
    (taken s r (farBlock s r l 5) (nearBlock s r l 5)).Connected ∧
      (taken s r (farBlock s r l 5)ᶜ (nearBlock s r l 5)ᶜ).Connected := by
  have hl := C.lt
  have h7 : 7 ≤ m - l := Nat.le_of_dvd (by omega) (g7 ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hK : l + 5 < m := by omega
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRed3K5 _ gM hK (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constBlock (g := 7) (by omega) (by omega) g7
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

/-- **The first tour closes at `a` or `b`** after switching `K = 5` consecutive squares when
`gcd(m - l, m - 1) = 3` and `l + 5 < m`: around the 6-cycle of red arcs, four bridges flip `u`
and two preserve it, while the arc lengths sum to `3 * (N - 2)`, which is odd. -/
theorem no_sideRed3K5 {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (hK : l + 5 < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l 5 → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearBlock (s : A ⧸ K) r l 5 → u (z + r) = u z) : False := by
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
  set t0 := (l - 1) / 3 with ht0
  have hNg : 3 * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : 3 * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hl1 : 3 * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht01_lt : t0 + 1 < N := by omega
  have hNpos : 0 < N := by omega
  have hNodd : N % 2 = 1 := by omega
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  -- Bridges at the 5 switched squares.
  have sq_s : ∀ j, 1 ≤ j → j ≤ 5 → u ((l + (j - 1)) • (s - r) + s) = u ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 5 → u (j • (s - r)) = !u ((l + j) • (s - r) + s) := by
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
  have top_eq : u (6 • (s - r)) = u (5 • (s - r)) := by
    have e : 6 • (s - r) + spot a b κ = (l + 5) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 6 + l = l + 6 by omega, show l + 6 = (l + 5) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + 5) • (s - r) + s) = !u (5 • (s - r)) := by
      have := congrArg (!·) (sq_r 5 (by omega) le_rfl); simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    have hfar : ((k • (s - r) + r : A) : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l 5 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change (k' + 1) • ((s : A ⧸ K) - r) + r ∈ farBlock (s : A ⧸ K) r l 5
      rw [r_s', C.mem_farBlock_odd hK (by omega)]
      intro j _ e'; omega
    rw [odd_, even_, hs _ hfar, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 5 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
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
  have bj : ∀ j, 1 ≤ j → j < 5 → u (j • (s - r)) = !u ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [h1, h2, show l + (j + 1) = l + j + 1 by omega]
  have step : ∀ i < m - 1, (∀ j, j ≤ 5 → i ≠ l - 1 + j) →
      u (((i + (m - l)) % (m - 1) + 1) • (s - r)) = !u ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 5)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
    · have hgt : l + 5 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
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
  let g : ℕ → ℕ → Bool := fun rem t => u ((3 * ((t * p) % N) + rem + 1) • (s - r))
  have g_step : ∀ rem < 3, ∀ t < N, (∀ j ≤ 5, 3 * ((t * p) % N) + rem ≠ l - 1 + j) →
      g rem ((t + 1) % N) = !g rem t := by
    intro rem hrem t ht havoid
    dsimp only [g]
    have h := step (3 * ((t * p) % N) + rem) (by have := Nat.mod_lt (t * p) hNpos; nlinarith) havoid
    have e : (3 * ((t * p) % N) + rem + (m - l)) % (m - 1) =
        3 * (((t + 1) % N * p) % N) + rem := by
      have h1 : ((t + 1) % N * p) % N = ((t * p) % N + p) % N := by
        rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
      rw [h1, show 3 * ((t * p) % N) + rem + (m - l) = 3 * ((t * p) % N + p) + rem by
        rw [← hpg]; ring]
      conv_lhs => rw [← Nat.div_add_mod ((t * p) % N + p) N]
      rw [show 3 * (N * (((t * p) % N + p) / N) + ((t * p) % N + p) % N) + rem =
          (3 * (((t * p) % N + p) % N) + rem) + (m - 1) * (((t * p) % N + p) / N) by
            rw [← hNg]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt ((t * p) % N + p) hNpos; nlinarith)]
    rwa [e] at h
  have g_arc : ∀ rem < 3, ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j ≤ 5, 3 * ((t * p) % N) + rem ≠ l - 1 + j) →
      g rem b = (g rem a ^^ decide ((b - a) % 2 = 1)) := by
    intro rem hrem a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hs' := g_step rem hrem b (by omega) (h b (by omega) (by omega))
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
        cases g rem a <;> by_cases hp' : (b - a) % 2 = 1 <;>
          simp [hp', show (b + 1 - a) % 2 = 1 ↔ (b - a) % 2 ≠ 1 by omega]
  have avoid : ∀ rem < 3, ∀ u < N, u ≠ inv - 1 → u ≠ N - 1 →
      ∀ j ≤ 5, 3 * ((u * p) % N) + rem ≠ l - 1 + j := by
    intro rem hrem u hu h1 h2 j hj e
    have ht_eq : (u * p) % N = t0 ∨ (u * p) % N = t0 + 1 := by omega
    rcases ht_eq with he | he
    · exact h2 (inj u hu (N - 1) (by omega) (he.trans pos_t0.symm))
    · exact h1 (inj u hu (inv - 1) (by omega) (he.trans pos_t01.symm))
  set pA : Bool := decide ((inv - 1) % 2 = 1) with hpA
  have hpB : decide ((N - 1 - inv) % 2 = 1) = !pA := by
    rw [hpA]; by_cases h : (inv - 1) % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  have arcA : ∀ rem < 3, g rem (inv - 1) = (g rem 0 ^^ pA) := fun rem hrem => by
    simpa [hpA] using g_arc rem hrem 0 (inv - 1) (by omega) (by omega) fun u _ hu2 =>
      avoid rem hrem u (by omega) (by omega) (by omega)
  have arcB : ∀ rem < 3, g rem (N - 1) = (g rem inv ^^ !pA) := fun rem hrem => by
    rw [← hpB]; exact g_arc rem hrem inv (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid rem hrem u (by omega) (by omega) (by omega)
  -- Six bridges along the 6-cycle: `b1, b2, b3, b4` flip `u`; `b0, top` preserve `u`.
  have eb2 : g 0 (inv - 1) = !g 1 0 := by
    dsimp only [g]; rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    have h := bj 2 (by omega) (by omega)
    have := congrArg (!·) h; simpa [show 3 * (t0 + 1) + 0 + 1 = l + 3 by omega] using this.symm
  have eb3 : g 1 (inv - 1) = !g 2 0 := by
    dsimp only [g]; rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    have h := bj 3 (by omega) (by omega)
    have := congrArg (!·) h; simpa [show 3 * (t0 + 1) + 1 + 1 = l + 4 by omega] using this.symm
  have eb4 : g 2 (inv - 1) = !g 0 inv := by
    dsimp only [g]; rw [pos_t01, hinv]
    have h := bj 4 (by omega) (by omega)
    have := congrArg (!·) h; simpa [show 3 * (t0 + 1) + 2 + 1 = l + 5 by omega] using this.symm
  have eb0 : g 0 (N - 1) = g 1 (N - 1) := by
    dsimp only [g]; rw [pos_t0]
    simpa [show 3 * t0 + 0 + 1 = l by omega, show 3 * t0 + 1 + 1 = l + 1 by omega] using b0
  have etop : g 1 inv = g 2 inv := by
    dsimp only [g]; rw [hinv]
    simpa [show 3 * 1 + 1 + 1 = 5 by omega, show 3 * 1 + 2 + 1 = 6 by omega] using top_eq.symm
  have eb1 : g 2 (N - 1) = !g 0 0 := by
    dsimp only [g]; rw [pos_t0, zero_mul, Nat.zero_mod, mul_zero, zero_add]
    have h := bj 1 (by omega) (by omega)
    have := congrArg (!·) h; simpa [show 3 * t0 + 2 + 1 = l + 2 by omega] using this.symm
  have step1 : g 1 0 = !(g 0 0 ^^ pA) := by
    have := congrArg (!·) eb2; rw [arcA 0 (by omega)] at this; simpa using this.symm
  have step2 : g 2 0 = g 0 0 := by
    have h := congrArg (!·) eb3; rw [arcA 1 (by omega), step1] at h
    have heq : (!(!(g 0 0 ^^ pA) ^^ pA)) = g 0 0 := by cases g 0 0 <;> cases pA <;> rfl
    rw [heq] at h; simpa using h.symm
  have step3 : g 0 inv = !(g 0 0 ^^ pA) := by
    have := congrArg (!·) eb4; rw [arcA 2 (by omega), step2] at this; simpa using this.symm
  have step4 : g 0 (N - 1) = g 0 0 := by
    rw [arcB 0 (by omega), step3]; cases g 0 0 <;> cases pA <;> rfl
  have step5 : g 1 inv = (g 0 0 ^^ !pA) := by
    have h := (arcB 1 (by omega)).symm.trans (eb0.symm.trans step4)
    have h2 := congrArg (· ^^ !pA) h
    have heq1 : ((g 1 inv ^^ !pA) ^^ !pA) = g 1 inv := by cases g 1 inv <;> cases pA <;> rfl
    rwa [heq1] at h2
  have step6 : g 2 (N - 1) = g 0 0 := by
    rw [arcB 2 (by omega), ← etop, step5]; cases g 0 0 <;> cases pA <;> rfl
  have contr : g 0 0 = !g 0 0 := step6.symm.trans eb1
  cases h : g 0 0 <;> rw [h] at contr <;> cases contr

/-- **A diagonal and one corner, `gcd(m - l, m - 1) = 3` and `gcd(m - l, m + 1) = 7`**:
switching the five adjacent squares `(l + 1) (s - r), …, (l + 5) (s - r)` yields three Hamilton
cycles, unconditionally for every even `m` and `0 < l`, `l + 1 < m`. -/
theorem isHamiltonDecomposableInto_of_corner_red_three_blue_seven [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (g7 : Nat.gcd (m - l) (m + 1) = 7) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have h7 : 7 ≤ m - l := Nat.le_of_dvd (by omega) (g7 ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hK : l + 5 < m := by omega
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
        have hm_eq : m = 4 := by
          have hg_eq : 3 = m - 1 := by rw [hml, Nat.gcd_self] at gM; exact gM.symm
          omega
        rw [hml, hm_eq] at g7
        have : Nat.gcd (4 - 1) (4 + 1) = 1 := by decide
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
  obtain ⟨con₁, con₂⟩ := C.connectedRed3B7 st gM g7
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
  exact no_sideRed3K5 su C even gM hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
