module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = g ≡ 3, 5 (mod 6)`

Generalizes `FibreCornerRed5K5.lean` to **every** odd `g ≥ 3` with `g % 3 ≠ 1`
(i.e. `g % 6 = 3 ∨ g % 6 = 5`), switching `K = g` consecutive squares
`(l + 1) (s - r), …, (l + g) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_red_gen_k`**: when `gcd(m - l, m - 1) = g`,
  `gcd(m - l, m + 1) = 1`, `inv * (m - l) ≡ 1 (mod m + 1)`, `(g + 1) * inv < m + 1`, and
  `l + g < m`, switching `K = g` consecutive squares gives three Hamilton cycles.

The first (red) colour splits `{1, …, m - 1}` into `g` residue classes mod `g`: classes
`1, …, g - 1` each have one cut (`t0`), while class `0` splits into two arcs `0b` (`1 … l + g`)
and `0a` (`g + 1 … l`). The `g + 1` bridges link all `g + 1` arcs into one cycle
(`red_constRedGenK`), and `flip_one` forces `(inv_r - 1) % 2 = (N_r - 1 - inv_r) % 2`,
contradicting that `N_r = (m - 1) / g` is odd (`no_sideRedGenK`). The second (blue) colour breaks
the rotation of `N = m + 1` places into `g + 2` arcs `a_0, …, a_{g+1}`, where the bridges shift
indices by `+3` (`b_step`) and join `a_{g-2}` to `a_{g-1}` (`b_last`), connecting all three
residue chains mod `3` whenever `g % 3 ≠ 1` (`blue_constRedGenK`).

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
theorem red_constRedGenK {α : Type*} (F : B → α) {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1)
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
  have hNg : g * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : g * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hN_ge2 : 2 ≤ N := by
    have h1 : g * 1 < g * N := by rw [mul_one, hNg]; omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hNpos : 0 < N := by omega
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
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hgt : l + g < i + 1 := by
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
  set t0 := (l - 1) / g with ht0
  have hl1 : g * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have ht01_lt : t0 + 1 < N := by
    have : g * (t0 + 1) < g * N := by rw [Nat.mul_add, mul_one, hl1, hNg]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have class_step : ∀ rem < g, ∀ j < N, (∀ q ≤ g, g * j + rem ≠ l - 1 + q) →
      F ((g * ((j + p) % N) + rem + 1) • (s - r)) = F ((g * j + rem + 1) • (s - r)) :=
    fun rem hrem j hj havoid => by
      have h := step (g * j + rem) (by nlinarith) havoid
      have e : (g * j + rem + (m - l)) % (m - 1) = g * ((j + p) % N) + rem := by
        rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
            (g * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
            have := Nat.mod_lt (j + p) hNpos; nlinarith)]
      rwa [e] at h
  -- Classes `1, …, g - 1` each have a single cut (`t0`).
  have c_const : ∀ rem, 1 ≤ rem → rem < g → ∀ j₁ < N, ∀ j₂ < N,
      F ((g * j₁ + rem + 1) • (s - r)) = F ((g * j₂ + rem + 1) • (s - r)) :=
    fun rem h1 h2 => const_one ht0_lt fun j hj hne =>
      class_step rem h2 j hj fun q hq e => by
        have hq_eq : q = rem := by
          have ha : (g * j + rem) % g = rem := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          have hb : (l - 1 + q) % g = q % g := by
            rw [show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod]
          rw [e, hb] at ha
          have hq_lt : q < g := by
            by_contra hge
            have hq_eq_g : q = g := by omega
            subst hq_eq_g; rw [Nat.mod_self] at ha; omega
          rw [Nat.mod_eq_of_lt hq_lt] at ha; exact ha
        subst hq_eq
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [hl1]; omega))
  -- Class `0` has two cuts: `t0` (`l - 1`) and `t0 + 1` (`l + g - 1`).
  have c0_step : ∀ j < N, j ≠ t0 → j ≠ t0 + 1 →
      F ((g * ((j + p) % N) + 1) • (s - r)) = F ((g * j + 1) • (s - r)) :=
    fun j hj h1 h2 => class_step 0 (by omega) j hj fun q hq e => by
      have hq_mod : q % g = 0 := by
        have ha : (g * j + 0) % g = 0 := by rw [add_zero, Nat.mul_mod_right]
        have hb : (l - 1 + q) % g = q % g := by
          rw [show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod]
        rw [e, hb] at ha; exact ha
      rcases (show q = 0 ∨ q = g by
        rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hpos
        · exact Or.inl hq0.symm
        · rcases eq_or_lt_of_le hq with hqg | hlt
          · exact Or.inr hqg
          · rw [Nat.mod_eq_of_lt hlt] at hq_mod; omega) with hq0 | hqg
      · subst hq0
        exact h1 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [hl1]; omega))
      · rw [hqg] at e
        exact h2 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
          rw [Nat.mul_add, mul_one, hl1]; omega))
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
    rwa [Nat.mod_eq_of_lt ht01_lt] at this
  have inj_p : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  let g0 : ℕ → α := fun t => F ((g * ((t * p) % N) + 1) • (s - r))
  have g0_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g0 ((t + 1) % N) = g0 t := by
    intro t ht h1 h2; dsimp only [g0]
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
  have hg0_0 : g0 0 = F (1 • (s - r)) := by simp [g0]
  have hg0_i1 : g0 (inv_r - 1) = F ((l + g) • (s - r)) := by
    dsimp only [g0]; rw [pos_t01]; congr 2; rw [Nat.mul_add, mul_one, hl1]; omega
  have hg0_i : g0 inv_r = F ((g + 1) • (s - r)) := by dsimp only [g0]; rw [hinv_r, mul_one]
  have hg0_N : g0 (N - 1) = F (l • (s - r)) := by
    dsimp only [g0]; rw [pos_t0]; congr 2; omega
  have h_0a_l : F ((g + 1) • (s - r)) = F (l • (s - r)) := by
    rw [← hg0_i, ← hg0_N]; exact (arc_0a (N - 1) (by omega) (by omega)).symm
  have h_0b_1 : F (1 • (s - r)) = F ((l + g) • (s - r)) := by
    rw [← hg0_0, ← hg0_i1]; exact (arc_0b (inv_r - 1) le_rfl).symm
  -- Helper: `F ((rem + 1) • d) = F ((l + rem) • d)` for `1 ≤ rem < g`:
  have c_end : ∀ rem, 1 ≤ rem → rem < g →
      F ((l + rem) • (s - r)) = F ((rem + 1) • (s - r)) := fun rem h1 h2 => by
    have := c_const rem h1 h2 t0 ht0_lt 0 hNpos
    have e1 : g * t0 + rem + 1 = l + rem := by omega
    rw [e1, mul_zero, zero_add] at this; exact this
  -- Step by `+2`: `F ((l + rem + 2) • d) = F ((l + rem) • d)` for `1 ≤ rem`, `rem + 2 ≤ g`.
  have step2 : ∀ rem, 1 ≤ rem → rem + 2 ≤ g →
      F ((l + (rem + 2)) • (s - r)) = F ((l + rem) • (s - r)) := fun rem h1 h2 => by
    rw [show l + (rem + 2) = l + (rem + 1) + 1 by omega, ← bj (rem + 1) (by omega) (by omega),
      ← c_end rem h1 (by omega)]
  -- Odd indices `2 * j + 1 ≤ g` equal `F ((l + 1) • d)`:
  have h_odd_cls : ∀ j, 2 * j + 1 ≤ g → F ((l + (2 * j + 1)) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
        step2 (2 * j + 1) (by omega) (by omega), ih (by omega)]
  have h_0b_eq : F ((l + g) • (s - r)) = F ((l + 1) • (s - r)) := by
    have := h_odd_cls (g / 2) (by omega)
    rwa [show 2 * (g / 2) + 1 = g by omega] at this
  -- Even indices `2 * j + 2 < g` equal `F (1 • d) = F ((l + g) • d) = F ((l + 1) • d)`:
  have h_even_cls : ∀ j, 2 * j + 2 < g →
      F ((l + (2 * j + 2)) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := bj 1 le_rfl (by omega)
      rw [show l + 1 + 1 = l + (2 * 0 + 2) by omega] at this
      exact this.symm.trans (h_0b_1.trans h_0b_eq)
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega,
        step2 (2 * j + 2) (by omega) (by omega), ih (by omega)]
  have e_cls : ∀ rem, 1 ≤ rem → rem < g → ∀ j < N,
      F ((g * j + rem + 1) • (s - r)) = F ((l + 1) • (s - r)) := fun rem h1 h2 j hj => by
    have h0' := c_const rem h1 h2 j hj t0 ht0_lt
    rw [show g * t0 + rem + 1 = l + rem by omega] at h0'
    rw [h0']
    rcases Nat.mod_two_eq_zero_or_one rem with hpar | hpar
    · have := h_even_cls (rem / 2 - 1) (by omega)
      rwa [show 2 * (rem / 2 - 1) + 2 = rem by omega] at this
    · have := h_odd_cls (rem / 2) (by omega)
      rwa [show 2 * (rem / 2) + 1 = rem by omega] at this
  have e_c0 : ∀ j < N, F ((g * j + 1) • (s - r)) = F ((l + 1) • (s - r)) := fun j hj => by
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
    · rw [arc_0b t h1, hg0_0, h_0b_1, h_0b_eq]
    · rw [arc_0a t (by omega) ht, hg0_i, h_0a_l, b0]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with hkz | hkpos
    · rw [hkz, zero_smul, zero_eq]
    · have hq : (k - 1) / g < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
      have hr_eq : k = g * ((k - 1) / g) + (k - 1) % g + 1 := by
        have := Nat.div_add_mod (k - 1) g; omega
      rw [hr_eq]
      rcases Nat.eq_zero_or_pos ((k - 1) % g) with hz | hp'
      · rw [hz, add_zero]; exact e_c0 _ hq
      · exact e_cls _ hp' (Nat.mod_lt _ (by omega)) _ hq
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + g) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [← r_s' j, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨by omega, by omega⟩), even_]
      · have := sq_s (j - l + 1) (by omega) (by omega)
        rw [show l + (j - l + 1 - 1) = j by omega] at this
        exact this.trans (even_ _)
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · exact (sq_r g (by omega) le_rfl).symm.trans (even_ _)
      · rw [← hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun q hq => by omega),
          C.s_s (by omega), even_]

/-- The second colour is a single cycle on the quotient after switching `K = g` consecutive squares,
for any odd `g ≥ 3` with `g % 3 ≠ 1`, `gcd(m - l, m + 1) = 1`, `(g + 1) * inv < m + 1`, and
`l + g < m`. -/
theorem blue_constRedGenK {α : Type*} (F : B → α) {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (hmod3 : g % 3 ≠ 1) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hginv : (g + 1) * inv < m + 1) (hK : l + g < m)
    (hs : ∀ x ∉ farBlock s r l g, F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l g, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  set N := m + 1 with hN
  set p := m - l with hp
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have ip_z : ((inv : ℕ) : ZMod N) * (p : ZMod N) = 1 := by
    have : NeZero N := ⟨by omega⟩
    have := (ZMod.natCast_eq_natCast_iff' (inv * p) 1 N).2 (by
      rw [Nat.mod_eq_of_lt (show 1 < N by omega)]; exact hinv)
    simpa [Nat.cast_mul] using this
  have lp_z : ((l + 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
    have : NeZero N := ⟨by omega⟩
    rw [← Nat.cast_add, show l + 1 + p = N by omega, ← ZMod.natCast_mod, Nat.mod_self,
      Nat.cast_zero]
  have lp' : (l : ZMod N) + 1 + (p : ZMod N) = 0 := by simpa [Nat.cast_add] using lp_z
  have far_ : ∀ k ≤ l + g, F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + g → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + g < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt'
    · exact hr _ fun h3 => by
        rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)] at h3; omega
    · exact hr _ fun h3 => by rw [C.mem_nearBlock hK hlt'] at h3; omega
  have step : ∀ i < N, (∀ j, j ≤ g + 1 → i ≠ l + j) →
      F (((i + p) % N) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h1 | h1
    · have hnr : i • (s - r) + s ∉ nearBlock s r l g := by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega
      rw [Nat.mod_eq_of_lt (show i + p < N by omega), show i + p = i + m - l by omega,
        ← C.add_close i, hr _ hnr, far_ i (by omega)]
    · have hgt : l + g + 1 < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      have h5 : i • (s - r) + r ∉ nearBlock s r l g := by
        obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rw [hi', r_s', C.mem_nearBlock_odd hK (by omega)]; omega
      rw [← near_ i (by omega) (by omega), ← hr _ h5, C.r_r (by omega),
        show i + p = i - l - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let f : ℕ → α := fun t => F (((t * p) % N) • (s - r))
  have f_step : ∀ t < N, (∀ j, j ≤ g + 1 → (t * p) % N ≠ l + j) → f ((t + 1) % N) = f t := by
    intro t ht havoid; dsimp only [f]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact step _ (Nat.mod_lt _ (by omega)) havoid
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ g + 1 → (t * p) % N ≠ l + j) → f b = f a := by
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
  have pos_cut : ∀ q t : ℕ, t < N → q ≤ g + 1 →
      ((t : ZMod N) * (p : ZMod N) = ((l + q : ℕ) : ZMod N)) → (t * p) % N = l + q := by
    intro q t _ hq h
    have : NeZero N := ⟨by omega⟩
    have := (ZMod.natCast_eq_natCast_iff' (t * p) (l + q) N).1 (by rwa [Nat.cast_mul])
    rwa [Nat.mod_eq_of_lt (show l + q < N by omega)] at this
  have p0 : ((N - 1 - inv) * p) % N = l + 0 := pos_cut 0 (N - 1 - inv) (by omega) (by omega) (by
    have : NeZero N := ⟨by omega⟩
    have h1 : (((N - 1 - inv : ℕ) : ZMod N)) = -(inv : ZMod N) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
        Nat.cast_one]; ring
    rw [h1, sub_mul, neg_mul, one_mul, ip_z, Nat.cast_add, Nat.cast_zero]
    linear_combination -lp')
  have p1 : ((N - 1) * p) % N = l + 1 := pos_cut 1 (N - 1) (by omega) (by omega) (by
    have : NeZero N := ⟨by omega⟩
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one, Nat.cast_add,
      Nat.cast_one]
    linear_combination -lp')
  have p_hi : ∀ q, 2 ≤ q → q ≤ g + 1 → (((q - 1) * inv - 1) * p) % N = l + q := fun q hq1 hq2 =>
    pos_cut q ((q - 1) * inv - 1) (by
      have := Nat.mul_le_mul_right inv (show q - 1 ≤ g + 1 by omega); omega) hq2 (by
      have : NeZero N := ⟨by omega⟩
      have hpos : 1 ≤ (q - 1) * inv := Nat.mul_pos (by omega) inv_pos
      rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one, sub_mul, one_mul, mul_assoc, ip_z,
        mul_one, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
      linear_combination -lp')
  have pos_q : ∀ q, 1 ≤ q → q ≤ g → ((q * inv) * p) % N = q := fun q _ hq2 => by
    have : NeZero N := ⟨by omega⟩
    have h := (ZMod.natCast_eq_natCast_iff' (q * inv * p) q N).1 (by
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, ip_z, mul_one])
    rwa [Nat.mod_eq_of_lt (show q < N by omega)] at h
  have avoid : ∀ u < N, u ≠ N - 1 - inv → u ≠ N - 1 →
      (∀ q, 1 ≤ q → q ≤ g → u ≠ q * inv - 1) →
      ∀ j, j ≤ g + 1 → (u * p) % N ≠ l + j := by
    intro u hu h0' h1' hqs j hj e
    match j with
    | 0 => exact h0' (inj u hu (N - 1 - inv) (by omega) (e.trans p0.symm))
    | 1 => exact h1' (inj u hu (N - 1) (by omega) (e.trans p1.symm))
    | j' + 2 =>
      have hlt_j : (j' + 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hginv
      have hpos_j : 0 < (j' + 1) * inv := Nat.mul_pos (by omega) inv_pos
      exact hqs (j' + 1) (by omega) (by omega)
        (inj u hu ((j' + 1) * inv - 1) (by omega) (e.trans (p_hi (j' + 2) (by omega) hj).symm))
  -- Define arc representative `rep : ℕ → ℕ` for `k ≤ g + 1`:
  let rep : ℕ → ℕ := fun k =>
    if k < g then (k + 1) * inv - 1 else if k = g then N - 1 - inv else N - 1
  have arc_k : ∀ k, k < g → ∀ t, k * inv ≤ t → t ≤ (k + 1) * inv - 1 → f t = f (rep k) := by
    intro k hk t h1 h2
    have hlt_k : (k + 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hginv
    have hgk : (k + 1) * inv + inv ≤ (g + 1) * inv := by
      have := Nat.mul_le_mul_right inv (show k + 2 ≤ g + 1 by omega)
      linarith
    have hpos_k : 0 < (k + 1) * inv := Nat.mul_pos (by omega) inv_pos
    have hrep : rep k = (k + 1) * inv - 1 := ite_eq_left hk
    rw [hrep]
    exact (arc t ((k + 1) * inv - 1) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) fun q hq1 hq2 _ => by
        rcases le_or_gt q (k + 1) with hle' | hgt'
        · rcases eq_or_lt_of_le hle' with rfl | hlt'
          · omega
          · have : q * inv ≤ k * inv := Nat.mul_le_mul_right inv (by omega)
            have : 0 < q * inv := Nat.mul_pos (by omega) inv_pos
            omega
        · have : (k + 1) * inv + inv ≤ q * inv := by
            have := Nat.mul_le_mul_right inv (show k + 2 ≤ q by omega)
            linarith
          have : 0 < q * inv := Nat.mul_pos (by omega) inv_pos
          omega).symm
  have arc_g : ∀ t, g * inv ≤ t → t ≤ N - 1 - inv → f t = f (rep g) := by
    intro t h1 h2
    have hrep : rep g = N - 1 - inv := by simp [rep]
    rw [hrep]
    exact (arc t (N - 1 - inv) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) fun q hq1 hq2 _ => by
        have := Nat.mul_le_mul_right inv hq2
        have : 0 < q * inv := Nat.mul_pos (by omega) inv_pos
        omega).symm
  have arc_g1 : ∀ t, N - inv ≤ t → t ≤ N - 1 → f t = f (rep (g + 1)) := by
    intro t h1 h2
    have hrep : rep (g + 1) = N - 1 := by simp [rep]
    rw [hrep]
    exact (arc t (N - 1) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) fun q hq1 hq2 _ => by
        have hq_le : q * inv ≤ g * inv := Nat.mul_le_mul_right inv hq2
        have hginv' : g * inv + inv < N := by linarith [show (g + 1) * inv = g * inv + inv by ring]
        have : 0 < q * inv := Nat.mul_pos (by omega) inv_pos
        omega).symm
  -- Bridges:
  have b_step : ∀ j < g, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + g) • (s - r)) = F ((l + g + 1) • (s - r)) := by
    have h1 := near_ (l + g + 1) (by omega) (by omega)
    rw [r_s'] at h1
    rw [← h1, far_ (l + g) le_rfl]
  have br_0 : f (rep g) = f (rep 1) := by
    have hr1 : rep g = N - 1 - inv := by simp [rep]
    have h1 : f (N - 1 - inv) = f (1 * inv) := by
      dsimp only [f]; rw [p0, pos_q 1 le_rfl (by omega)]; simpa using b_step 0 (by omega)
    rw [hr1, h1]
    exact arc_k 1 (by omega) (1 * inv) le_rfl (by
      have : 1 * inv < 2 * inv := Nat.mul_lt_mul_of_pos_right (by omega) inv_pos; omega)
  have br_1 : f (rep (g + 1)) = f (rep 2) := by
    have hr1 : rep (g + 1) = N - 1 := by simp [rep]
    have h1 : f (N - 1) = f (2 * inv) := by
      dsimp only [f]; rw [p1, pos_q 2 (by omega) (by omega)]; simpa using b_step 1 (by omega)
    rw [hr1, h1]
    exact arc_k 2 (by omega) (2 * inv) le_rfl (by
      have : 2 * inv < 3 * inv := Nat.mul_lt_mul_of_pos_right (by omega) inv_pos; omega)
  have br_shift : ∀ k, k + 3 ≤ g → f (rep k) = f (rep (k + 3)) := fun k hk => by
    have hrk : rep k = (k + 1) * inv - 1 := ite_eq_left (by omega)
    have h1 : f ((k + 1) * inv - 1) = f ((k + 3) * inv) := by
      dsimp only [f]
      have hp' : (((k + 1) * inv - 1) * p) % N = l + (k + 2) := by
        simpa using p_hi (k + 2) (by omega) (by omega)
      rw [hp', pos_q (k + 3) (by omega) hk]
      simpa [show l + (k + 2) = l + (k + 2) by rfl] using b_step (k + 2) (by omega)
    rw [hrk, h1]
    by_cases hlt' : k + 3 < g
    · exact arc_k (k + 3) hlt' ((k + 3) * inv) le_rfl (by
        have : (k + 3) * inv < (k + 3 + 1) * inv :=
          Nat.mul_lt_mul_of_pos_right (by omega) inv_pos; omega)
    · have heq : k + 3 = g := by omega
      have hginv' : g * inv + inv < N := by linarith [show (g + 1) * inv = g * inv + inv by ring]
      rw [heq]; exact arc_g (g * inv) le_rfl (by omega)
  have br_last : f (rep (g - 2)) = f (rep (g - 1)) := by
    dsimp only [f]
    have h1 : rep (g - 2) = (g - 1) * inv - 1 := by
      rw [show rep (g - 2) = (g - 2 + 1) * inv - 1 from ite_eq_left (by omega),
        show g - 2 + 1 = g - 1 by omega]
    have h2 : rep (g - 1) = g * inv - 1 := by
      rw [show rep (g - 1) = (g - 1 + 1) * inv - 1 from ite_eq_left (by omega),
        show g - 1 + 1 = g by omega]
    rw [h1, h2]
    have hp1 : (((g - 1) * inv - 1) * p) % N = l + g := by
      simpa [show g - 1 = g - 1 by rfl, show g - 1 + 1 = g by omega] using
        p_hi g (by omega) (by omega)
    have hp2 : ((g * inv - 1) * p) % N = l + (g + 1) := by
      simpa [show g + 1 - 1 = g by omega] using p_hi (g + 1) (by omega) le_rfl
    rw [hp1, hp2]; simpa [add_assoc] using b_last
  -- Residue chains mod 3: `f (rep k) = f (rep (k % 3))` for all `k ≤ g`.
  have chain_mod3 : ∀ k ≤ g, f (rep k) = f (rep (k % 3)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases lt_or_ge k 3 with hlt' | hge'
      · rw [Nat.mod_eq_of_lt hlt']
      · have h := br_shift (k - 3) (by omega)
        rw [show k - 3 + 3 = k by omega] at h
        rw [← h, ih (k - 3) (by omega) (by omega),
          show (k - 3) % 3 = k % 3 by
            conv_rhs => rw [show k = (k - 3) + 3 by omega]
            rw [Nat.add_mod_right]]
  -- Connect the three chains mod `3` using `br_0`, `br_1`, and `br_last`:
  have h_all_rep : ∀ k ≤ g + 1, f (rep k) = f (rep 0) := by
    have h012 : f (rep 1) = f (rep 0) ∧ f (rep 2) = f (rep 0) := by
      rcases (show g % 3 = 0 ∨ g % 3 = 2 by omega) with hm | hm
      · -- `g % 3 = 0`: `g ≡ 0`, `g - 2 ≡ 1`, `g - 1 ≡ 2` mod `3`.
        have h10 : f (rep 1) = f (rep 0) := by
          rw [← br_0, chain_mod3 g le_rfl, hm]
        have h21 : f (rep 2) = f (rep 1) := by
          rw [← show f (rep (g - 1)) = f (rep 2) by
              rw [chain_mod3 (g - 1) (by omega), show (g - 1) % 3 = 2 by omega],
            ← br_last, chain_mod3 (g - 2) (by omega), show (g - 2) % 3 = 1 by omega]
        exact ⟨h10, h21.trans h10⟩
      · -- `g % 3 = 2`: `g ≡ 2`, `g - 2 ≡ 0`, `g - 1 ≡ 1` mod `3`.
        have h21 : f (rep 2) = f (rep 1) := by
          rw [← show f (rep g) = f (rep 2) by rw [chain_mod3 g le_rfl, hm]]
          exact br_0
        have h10 : f (rep 1) = f (rep 0) := by
          rw [← show f (rep (g - 1)) = f (rep 1) by
              rw [chain_mod3 (g - 1) (by omega), show (g - 1) % 3 = 1 by omega],
            ← br_last, chain_mod3 (g - 2) (by omega), show (g - 2) % 3 = 0 by omega]
        exact ⟨h10, h21.trans h10⟩
    intro k hk
    rcases le_or_gt k g with hle' | hgt'
    · rw [chain_mod3 k hle']
      rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
      · rw [h]
      · rw [h]; exact h012.1
      · rw [h]; exact h012.2
    · rw [show k = g + 1 by omega, br_1]; exact h012.2
  have f_all : ∀ t < N, f t = f (rep 0) := fun t ht => by
    rcases lt_or_ge t (g * inv) with h1 | h1
    · set k := t / inv
      have hk : k < g := (Nat.div_lt_iff_lt_mul inv_pos).2 h1
      have hlo : k * inv ≤ t := Nat.div_mul_le_self t inv
      have hhi : t ≤ (k + 1) * inv - 1 := by
        have hlt_k : t < k * inv + inv := Nat.lt_div_mul_add (a := t) inv_pos
        rw [Nat.add_mul, one_mul]; omega
      exact (arc_k k hk t hlo hhi).trans (h_all_rep k (by omega))
    · rcases le_or_gt t (N - 1 - inv) with h2 | h2
      · exact (arc_g t h1 h2).trans (h_all_rep g (by omega))
      · exact (arc_g1 t (by omega) (by omega)).trans (h_all_rep (g + 1) le_rfl)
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
    have key : ∀ i < N, F (i • (s - r)) = f (rep 0) := fun i hi => by
      obtain ⟨t, ht, rfl⟩ := hsurj i hi
      exact f_all t ht
    exact (key k hk).trans (key (l + 1) (by omega)).symm
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + g) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [far_ j (by omega), even_]
      · rw [far_ j (by omega), even_]
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · have h1 := near_ (l + g + 1) (by omega) (by omega)
        rw [r_s'] at h1
        rw [h1, even_]
      · rw [← hr _ (fun h => by rw [C.mem_nearBlock_odd hK hj] at h; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = g` consecutive squares,
for any odd `g ≥ 3` with `g % 3 ≠ 1`, `gcd(m - l, m - 1) = g`, `gcd(m - l, m + 1) = 1`,
`(g + 1) * inv < m + 1`, and `l + g < m`. -/
theorem connectedRedGenK {g : ℕ} (st : Steps s r) (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (hmod3 : g % 3 ≠ 1) (gM : Nat.gcd (m - l) (m - 1) = g) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hginv : (g + 1) * inv < m + 1) (hK : l + g < m) :
    (taken s r (farBlock s r l g) (nearBlock s r l g)).Connected ∧
      (taken s r (farBlock s r l g)ᶜ (nearBlock s r l g)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRedGenK _ hg hodd gM hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constRedGenK _ hg hodd hmod3 cop inv hinv_lt hinv hginv hK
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

/-- **The first tour closes at `a` or `b`** after switching `K = g` consecutive squares for any
odd `g ≥ 3` with `gcd(m - l, m - 1) = g`: the odd and even bridge chains link `0a` and `0b` with
equal parity, forcing `(inv_r - 1) % 2 = (N_r - 1 - inv_r) % 2`, contradicting that
`N_r = (m - 1) / g` is odd. -/
theorem no_sideRedGenK {g : ℕ} {G : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool}
    (su : Side a b P u) (C : Corner (s : A ⧸ G) (r : A ⧸ G) m l) (even : m % 2 = 0)
    (hg : 3 ≤ g) (hodd : g % 2 = 1) (gM : Nat.gcd (m - l) (m - 1) = g) (hK : l + g < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l g → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ G) ∈ nearBlock (s : A ⧸ G) r l g → u (z + r) = u z) :
    False := by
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
  have hNg : g * N = m - 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : g * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hN_ge2 : 2 ≤ N := by
    have h1 : g * 1 < g * N := by rw [mul_one, hNg]; omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hNpos : 0 < N := by omega
  have hNodd : N % 2 = 1 := by
    have hmul : (g * N) % 2 = 1 := by rw [hNg]; omega
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at hmul; exact hmul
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
  have top_eq : u ((g + 1) • (s - r)) = u (g • (s - r)) := by
    have h1 := sq_r g (by omega) le_rfl
    have e : (l + g) • (s - r) + s + s = (g + 1) • (s - r) + spot a b κ := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show (g + 1) + l = (l + g) + 1 by omega, succ_nsmul (s - r) (l + g)]; abel
    have h3 := congrArg u e
    have h4 : u ((l + g) • (s - r) + s) = !u (g • (s - r)) := by
      have := congrArg (!·) h1; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this.symm
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have hkr : ((k • (s - r) + r : A) : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l g := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change ((k' + 1) • ((s : A ⧸ G) - r) + r) ∈ farBlock (s : A ⧸ G) r l g
      rw [show ((k' + 1) • ((s : A ⧸ G) - r) + r) = k' • ((s : A ⧸ G) - r) + s by
        rw [succ_nsmul]; abel, C.mem_farBlock_odd hK (by omega)]
      intro j _ e; omega
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ hkr, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + g < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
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
  have bj : ∀ j, 1 ≤ j → j < g → u ((l + j + 1) • (s - r)) = !u (j • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [show l + j + 1 = l + (j + 1) by omega, ← h2, h1, Bool.not_not]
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
  set t0 := (l - 1) / g with ht0
  have hl1 : g * t0 = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
      rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have ht01_lt : t0 + 1 < N := by
    have : g * (t0 + 1) < g * N := by rw [Nat.mul_add, mul_one, hl1, hNg]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have class_step : ∀ rem < g, ∀ j < N, (∀ q ≤ g, g * j + rem ≠ l - 1 + q) →
      u ((g * ((j + p) % N) + rem + 1) • (s - r)) = !u ((g * j + rem + 1) • (s - r)) :=
    fun rem hrem j hj havoid => by
      have h := step (g * j + rem) (by nlinarith) havoid
      have e : (g * j + rem + (m - l)) % (m - 1) = g * ((j + p) % N) + rem := by
        rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
            (g * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
            have := Nat.mod_lt (j + p) hNpos; nlinarith)]
      rwa [e] at h
  have c_eq : ∀ rem, 1 ≤ rem → rem < g →
      u ((l + rem) • (s - r)) = u ((rem + 1) • (s - r)) := fun rem h1 h2 => by
    have h := flip_one (f := fun j => u ((g * j + rem + 1) • (s - r))) ht0_lt fun j hj hne =>
      class_step rem h2 j hj fun q hq e => by
        have hq_eq : q = rem := by
          have ha : (g * j + rem) % g = rem := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          have hb : (l - 1 + q) % g = q % g := by
            rw [show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod]
          rw [e, hb] at ha
          have hq_lt : q < g := by
            by_contra hge
            have hq_eq_g : q = g := by omega
            subst hq_eq_g; rw [Nat.mod_self] at ha; omega
          rw [Nat.mod_eq_of_lt hq_lt] at ha; exact ha
        subst hq_eq
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [hl1]; omega))
    rw [ht0_next] at h
    simpa [show g * t0 + rem + 1 = l + rem by omega] using h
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
    rwa [Nat.mod_eq_of_lt ht01_lt] at this
  have inj_p : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  let g0 : ℕ → Bool := fun t => u ((g * ((t * p) % N) + 1) • (s - r))
  have g0_step : ∀ t < N, t ≠ inv_r - 1 → t ≠ N - 1 → g0 ((t + 1) % N) = !g0 t := by
    intro t ht h1 h2; dsimp only [g0]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step 0 (by omega) _ (Nat.mod_lt _ hNpos) fun q hq e => by
      have hq_mod : q % g = 0 := by
        have ha : (g * ((t * p) % N) + 0) % g = 0 := by rw [add_zero, Nat.mul_mod_right]
        have hb : (l - 1 + q) % g = q % g := by
          rw [show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod]
        rw [e, hb] at ha; exact ha
      rcases (show q = 0 ∨ q = g by
        rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hpos
        · exact Or.inl hq0.symm
        · rcases eq_or_lt_of_le hq with hqg | hlt
          · exact Or.inr hqg
          · rw [Nat.mod_eq_of_lt hlt] at hq_mod; omega) with hq0 | hqg
      · subst hq0
        exact h2 (inj_p t ht (N - 1) (by omega)
          ((Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [hl1]; omega)).trans pos_t0.symm))
      · rw [hqg] at e
        exact h1 (inj_p t ht (inv_r - 1) (by omega)
          ((Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
            rw [Nat.mul_add, mul_one, hl1]; omega)).trans pos_t01.symm))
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
  have eq_0b : u ((l + g) • (s - r)) = (u (1 • (s - r)) ^^ decide ((inv_r - 1) % 2 = 1)) := by
    have h := flip_arc 0 (inv_r - 1) (Nat.zero_le _) (by omega) fun t _ ht => ⟨by omega, by omega⟩
    dsimp only [g0] at h
    rw [pos_t01, zero_mul, Nat.zero_mod, mul_zero, zero_add, Nat.sub_zero] at h
    simpa [show g * (t0 + 1) + 1 = l + g by rw [Nat.mul_add, mul_one, hl1]; omega] using h
  have eq_0a : u (l • (s - r)) = (u ((g + 1) • (s - r)) ^^ decide ((N - 1 - inv_r) % 2 = 1)) := by
    have h := flip_arc inv_r (N - 1) (by omega) (by omega) fun t h1 h2 => ⟨by omega, by omega⟩
    dsimp only [g0] at h; rw [pos_t0, hinv_r] at h
    simpa [show g * t0 + 1 = l by omega] using h
  -- Step by `+2`: `u ((l + (rem + 2)) • d) = !u ((l + rem) • d)` for `1 ≤ rem`, `rem + 2 ≤ g`.
  have step2 : ∀ rem, 1 ≤ rem → rem + 2 ≤ g →
      u ((l + (rem + 2)) • (s - r)) = !u ((l + rem) • (s - r)) := fun rem h1 h2 => by
    rw [show l + (rem + 2) = l + (rem + 1) + 1 by omega, bj (rem + 1) (by omega) (by omega),
      c_eq rem h1 (by omega)]
  have h_odd_cls : ∀ j, 2 * j + 1 ≤ g →
      u ((l + (2 * j + 1)) • (s - r)) = (u ((l + 1) • (s - r)) ^^ decide (j % 2 = 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
        step2 (2 * j + 1) (by omega) (by omega), ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with h1 | h1
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]
        cases u ((l + 1) • (s - r)) <;> rfl
      · rw [decide_eq_true h1, decide_eq_false (by omega)]
        cases u ((l + 1) • (s - r)) <;> rfl
  have h_even_cls : ∀ j, 2 * j + 2 < g →
      u ((l + (2 * j + 2)) • (s - r)) = (u (1 • (s - r)) ^^ decide ((j + 1) % 2 = 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := bj 1 le_rfl (by omega)
      rw [show l + 1 + 1 = l + (2 * 0 + 2) by omega] at this
      rw [this]; simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega,
        step2 (2 * j + 2) (by omega) (by omega), ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with h1 | h1
      · rw [decide_eq_true (by omega), decide_eq_false (by omega)]
        cases u (1 • (s - r)) <;> rfl
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]
        cases u (1 • (s - r)) <;> rfl
  have h_l_eq : u (l • (s - r)) = (u ((l + g) • (s - r)) ^^ decide ((g / 2) % 2 = 1)) := by
    have := h_odd_cls (g / 2) (by omega)
    rw [show 2 * (g / 2) + 1 = g by omega] at this
    rw [b0, this]; cases u ((l + 1) • (s - r)) <;> cases decide ((g / 2) % 2 = 1) <;> rfl
  have h_g1_eq : u ((g + 1) • (s - r)) = (u (1 • (s - r)) ^^ decide ((g / 2) % 2 = 1)) := by
    have h1 := h_even_cls (g / 2 - 1) (by omega)
    rw [show 2 * (g / 2 - 1) + 2 = g - 1 by omega, show g / 2 - 1 + 1 = g / 2 by omega] at h1
    have h2 : u (g • (s - r)) = u ((l + (g - 1)) • (s - r)) := by
      have := c_eq (g - 1) (by omega) (by omega)
      rw [show g - 1 + 1 = g by omega] at this
      exact this.symm
    exact top_eq.trans (h2.trans h1)
  rw [h_l_eq, h_g1_eq, eq_0b] at eq_0a
  generalize u (1 • (s - r)) = b0 at eq_0a
  rcases Nat.mod_two_eq_zero_or_one (inv_r - 1) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (N - 1 - inv_r) with h2 | h2
  · omega
  · rw [decide_eq_false (by omega), decide_eq_true h2] at eq_0a
    cases b0 <;> cases decide ((g / 2) % 2 = 1) <;> simp at eq_0a
  · have c2 : ¬ (N - 1 - inv_r) % 2 = 1 := by omega
    rw [decide_eq_true h1, decide_eq_false c2] at eq_0a
    cases b0 <;> cases decide ((g / 2) % 2 = 1) <;> simp at eq_0a
  · omega

/-- **A diagonal and one corner, for any odd `g ≥ 3` with `g % 3 ≠ 1`, `gcd(m - l, m - 1) = g`,
`gcd(m - l, m + 1) = 1`, `(g + 1) * inv < m + 1`, and `l + g < m`**: switching the `g` adjacent
squares `(l + 1) (s - r), …, (l + g) (s - r)` yields three Hamilton cycles, where
`inv * (m - l) ≡ 1 (mod m + 1)`. -/
theorem isHamiltonDecomposableInto_of_corner_red_gen_k {g : ℕ} [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 3 ≤ g) (hodd : g % 2 = 1) (hmod3 : g % 3 ≠ 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hginv : (g + 1) * inv < m + 1) (hK : l + g < m) :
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
        have hg_eq : g = m - 1 := by rw [hml, Nat.gcd_self] at gM; exact gM.symm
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
  obtain ⟨con₁, con₂⟩ := C.connectedRedGenK st hg hodd hmod3 gM cop inv hinv_lt hinv hginv hK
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
  exact no_sideRedGenK su C even hg hodd gM hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
