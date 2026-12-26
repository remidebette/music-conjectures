module

public import MusicConjectures.Paths.FibreCornerRedGen

/-!
# Two steps equal to their own opposite: corner walk for every odd reverse twin pair `(g + 2, g)`

Combines `red_constRedGen` and `no_sideRedGen` from `FibreCornerRedGen.lean` (at `g + 2`,
`K = g + 1`) with a general proof for the second (blue) colour when `gcd(m - l, m + 1) = g`
(any odd `g ≥ 5`) and `K = g + 1`:

- **`isHamiltonDecomposableInto_of_corner_rev_twin_odd`**: for **any** odd `g ≥ 5`, whenever
  `gcd(m - l, m - 1) = g + 2` and `gcd(m - l, m + 1) = g` (with `m` even, `0 < l`, `l + 1 < m`),
  switching the `K = g + 1` consecutive squares `(l + 1) (s - r), …, (l + g + 1) (s - r)` splits
  the edges into three Hamilton cycles. No extra inequality on `inv` is needed (`(g + 2) ∣ m - l`
  and `l + 1 < m` automatically give `l + g + 1 < m`).

On the blue colour, classes `2, …, g - 2` mod `g` each have a single cut (`q = (l + 1) / g`),
classes `0` and `1` split at `t = inv - 1` (`q + 1`) and `t = N - 1` (`q`) into `A = [0, inv - 1]`
and `B = [inv, N - 1]`, and class `g - 1` splits at `t = N - 1 - inv` (`q - 1`) and `t = N - 1`
(`q`) into `A = [0, N - 1 - inv]` and `B = [N - inv, N - 1]`. The `g + 2` bridges link all `g + 3`
arcs in the single path
`(0, A) —(last)— (1, A) —(b0)— (g - 1, A) —(b_{g-2})— c_{g-3} — … — c2 —(b1)— (0, B) —(b_{g-1})— c_{g-2} — … — c3 —(b2)— (1, B) —(b_g)— (g - 1, B)`
(`blue_constRevTwinOdd`).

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

/-- The second colour is a single cycle on the quotient after switching `K = g + 1` consecutive
squares, for any odd `g ≥ 5` with `gcd(m - l, m + 1) = g` and `l + g + 1 < m`. -/
theorem blue_constRevTwinOdd {α : Type*} (F : B → α) {g : ℕ} (hg : 5 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m + 1) = g) (hK : l + g + 1 < m)
    (hs : ∀ x ∉ farBlock s r l (g + 1), F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l (g + 1), F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have dM : g ∣ m + 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m + 1)
  have hlt := C.lt
  have hpos := C.pos
  have dL : g ∣ l + 1 := by
    have : m + 1 = (m - l) + (l + 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / g) ((m + 1) / g) := by
    have hmul : ((m - l) / g).gcd ((m + 1) / g) * g = g := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, gM]
    change ((m - l) / g).gcd ((m + 1) / g) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < g) (by rwa [one_mul])
  set N := (m + 1) / g with hN
  set p := (m - l) / g with hp
  set q := (l + 1) / g with hqdef
  have hNg : g * N = m + 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : g * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hl1 : g * q = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have hqpos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) dL) (by omega)
  have hqp : q + p = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
    rw [Nat.mul_add, hl1, hpg, hNg]; omega)
  have hq1_lt : q + 1 < N := Nat.lt_of_mul_lt_mul_left (a := g) (by
    rw [Nat.mul_add, mul_one, hl1, hNg]; omega)
  have hNpos : 0 < N := Nat.zero_lt_of_lt hq1_lt
  have hN_ge2 : 1 < N := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le q)) hq1_lt
  have far_ : ∀ k ≤ l + (g + 1), F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + (g + 1) → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + (g + 1) < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)]; omega
    · rw [C.mem_nearBlock hK h2]; omega
  have step : ∀ i < m + 1, (∀ c, c ≤ g + 2 → i ≠ l + c) →
      F (((i + (m - l)) % (m + 1)) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h6 | h6
    · rw [← far_ i (by omega), ← hr (i • (s - r) + s) (by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega), C.add_close, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hnr' : i • (s - r) + r ∉ nearBlock s r l (g + 1) := by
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
      have hgt : l + (g + 1) < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      rw [← near_ i hgt (by omega), ← hr _ hnr', C.r_r (by omega),
        show i + (m - l) = i - l - 1 + (m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have class_step : ∀ rem < g, ∀ j < N, (∀ c ≤ g + 2, g * j + rem ≠ l + c) →
      F ((g * ((j + p) % N) + rem) • (s - r)) = F ((g * j + rem) • (s - r)) := by
    intro rem hrem j hj havoid
    have h := step (g * j + rem) (by nlinarith) havoid
    have e : (g * j + rem + (m - l)) % (m + 1) = g * ((j + p) % N) + rem := by
      rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
      conv_lhs => rw [← Nat.div_add_mod (j + p) N]
      rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
          (g * ((j + p) % N) + rem) + (m + 1) * ((j + p) / N) by rw [← hNg]; ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt (j + p) hNpos; nlinarith)]
    rwa [e] at h
  -- Single-cut classes `2, …, g - 2` are constant (cut only at `q`, with `c = rem + 1`).
  have class_const : ∀ rem, 2 ≤ rem → rem + 1 < g → ∀ j₁ < N, ∀ j₂ < N,
      F ((g * j₁ + rem) • (s - r)) = F ((g * j₂ + rem) • (s - r)) := by
    intro rem hr1 hr2
    have hconst := const_of_rotation (t := q) (t' := q)
      (f := fun j => F ((g * j + rem) • (s - r))) cop (by omega)
      (fun j hj hne _ => class_step rem (by omega) j hj fun c hc e => by
        rcases eq_or_lt_of_le (show 0 ≤ c by omega) with hc0 | hcpos
        · have : g * j + rem = g * (q - 1) + (g - 1) := by
            have : g * (q - 1) + g = g * q := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
            omega
          have hmod := congrArg (· % g) this
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : rem < g),
            Nat.mod_eq_of_lt (by omega : g - 1 < g)] at hmod
          omega
        · rcases lt_or_ge c (g + 1) with hclt | hcge
          · have : c - 1 = rem := by
              have hmod := congrArg (· % g) e
              rw [Nat.mul_add_mod, show l + c = g * q + (c - 1) by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : rem < g),
                Nat.mod_eq_of_lt (by omega : c - 1 < g)] at hmod
              exact hmod.symm
            have : g * j = g * q := by omega
            exact hne (Nat.eq_of_mul_eq_mul_left (by omega) this)
          · have : c - (g + 1) = rem := by
              have hmod := congrArg (· % g) e
              rw [Nat.mul_add_mod, show l + c = g * (q + 1) + (c - (g + 1)) by
                rw [Nat.mul_add, mul_one, hl1]; omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : rem < g),
                Nat.mod_eq_of_lt (by omega : c - (g + 1) < g)] at hmod
              exact hmod.symm
            omega) rfl
    intro j₁ h1 j₂ h2
    exact (hconst j₁ h1).trans (hconst j₂ h2).symm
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
    rwa [Nat.mod_eq_of_lt hN_ge2] at h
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
  -- Parameterized arcs for classes `0, 1, g - 1`.
  let gc : ℕ → ℕ → α := fun rem t => F ((g * ((t * p) % N) + rem) • (s - r))
  have gc_step : ∀ rem < g, ∀ t < N, (∀ c ≤ g + 2, g * ((t * p) % N) + rem ≠ l + c) →
      gc rem ((t + 1) % N) = gc rem t := by
    intro rem hrem t ht havoid
    dsimp only [gc]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact class_step rem hrem _ (Nat.mod_lt _ hNpos) havoid
  have gc_arc : ∀ rem < g, ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ c ≤ g + 2, g * ((t * p) % N) + rem ≠ l + c) →
      gc rem b = gc rem a := by
    intro rem hrem a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := gc_step rem hrem b (by omega) (h b (by omega) (by omega))
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  have avoid01 : ∀ rem, rem ≤ 1 → ∀ u < N, u ≠ inv - 1 → u ≠ N - 1 →
      ∀ c ≤ g + 2, g * ((u * p) % N) + rem ≠ l + c := by
    intro rem hr u hu h1 h2 c hc e
    have hq_eq : (u * p) % N = q ∨ (u * p) % N = q + 1 := by
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · have : g * ((u * p) % N) + rem = g * (q - 1) + (g - 1) := by
          have : g * (q - 1) + g = g * q := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
          omega
        have hmod := congrArg (· % g) this
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : rem < g),
          Nat.mod_eq_of_lt (by omega : g - 1 < g)] at hmod
        omega
      · rcases lt_or_ge c (g + 1) with hclt | hcge
        · left
          have hmod := congrArg (· % g) e
          rw [Nat.mul_add_mod, show l + c = g * q + (c - 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : rem < g),
            Nat.mod_eq_of_lt (by omega : c - 1 < g)] at hmod
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by omega)
        · right
          have hmod := congrArg (· % g) e
          rw [Nat.mul_add_mod, show l + c = g * (q + 1) + (c - (g + 1)) by
            rw [Nat.mul_add, mul_one, hl1]; omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : rem < g),
            Nat.mod_eq_of_lt (by omega : c - (g + 1) < g)] at hmod
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
            rw [Nat.mul_add, mul_one, hl1]; omega)
    rcases hq_eq with he | he
    · exact h2 (inj u hu (N - 1) (by omega) (he.trans pos_q.symm))
    · exact h1 (inj u hu (inv - 1) (by omega) (he.trans pos_q1.symm))
  have avoid_last : ∀ u < N, u ≠ N - 1 - inv → u ≠ N - 1 →
      ∀ c ≤ g + 2, g * ((u * p) % N) + (g - 1) ≠ l + c := by
    intro u hu h1 h2 c hc e
    have hq_eq : (u * p) % N = q - 1 ∨ (u * p) % N = q := by
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · left
        have hgq : g * (q - 1) + g = g * q := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by omega)
      · rcases lt_or_ge c (g + 1) with hclt | hcge
        · right
          have hmod := congrArg (· % g) e
          rw [Nat.mul_add_mod, show l + c = g * q + (c - 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : g - 1 < g),
            Nat.mod_eq_of_lt (by omega : c - 1 < g)] at hmod
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by omega)
        · have hmod := congrArg (· % g) e
          rw [Nat.mul_add_mod, show l + c = g * (q + 1) + (c - (g + 1)) by
            rw [Nat.mul_add, mul_one, hl1]; omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : g - 1 < g),
            Nat.mod_eq_of_lt (by omega : c - (g + 1) < g)] at hmod
          omega
    rcases hq_eq with he | he
    · exact h1 (inj u hu (N - 1 - inv) (by omega) (he.trans pos_qm1.symm))
    · exact h2 (inj u hu (N - 1) (by omega) (he.trans pos_q.symm))
  have arc01A : ∀ rem, rem ≤ 1 → ∀ t < inv, gc rem t = gc rem (inv - 1) := fun rem hr t ht =>
    (gc_arc rem (by omega) t (inv - 1) (by omega) (by omega) fun u _ hu2 =>
      avoid01 rem hr u (by omega) (by omega) (by omega)).symm
  have arc01B : ∀ rem, rem ≤ 1 → ∀ t, inv ≤ t → t < N → gc rem t = gc rem (N - 1) :=
    fun rem hr t h1 h2 =>
      (gc_arc rem (by omega) t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
        avoid01 rem hr u (by omega) (by omega) (by omega)).symm
  have arclA : ∀ t < N - inv, gc (g - 1) t = gc (g - 1) (N - 1 - inv) := fun t ht =>
    (gc_arc (g - 1) (by omega) t (N - 1 - inv) (by omega) (by omega) fun u _ hu2 =>
      avoid_last u (by omega) (by omega) (by omega)).symm
  have arclB : ∀ t, N - inv ≤ t → t < N → gc (g - 1) t = gc (g - 1) (N - 1) := fun t h1 h2 =>
    (gc_arc (g - 1) (by omega) t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid_last u (by omega) (by omega) (by omega)).symm
  -- Bridges: `l + j = j + 1` (`0 ≤ j < g + 1`) and `l + (g + 1) = l + (g + 2)`.
  have b_step : ∀ j < g + 1, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + (g + 1)) • (s - r)) = F ((l + (g + 2)) • (s - r)) := by
    have h1 := near_ (l + (g + 2)) (by omega) (by omega)
    rw [show l + (g + 2) = (l + (g + 1)) + 1 by omega, r_s'] at h1
    exact (far_ (l + (g + 1)) le_rfl).symm.trans h1
  -- Connect all single-cut classes `2..g-2` to `F ((l + 1) • (s - r))`:
  have h_0B : gc 0 (N - 1) = F ((l + 1) • (s - r)) := by
    dsimp only [gc]; rw [pos_q, add_zero, hl1]
  have h_step2 : ∀ rem, 2 ≤ rem → rem + 3 < g →
      F ((rem + 2) • (s - r)) = F (rem • (s - r)) := fun rem h1 h2 => by
    have hc := class_const rem h1 (by omega) 0 (by omega) q (by omega)
    simp only [mul_zero, zero_add] at hc
    rw [hc, show g * q + rem = l + (rem + 1) by omega, b_step (rem + 1) (by omega)]
  -- Even chain: `c2 = (0, B)`, then `c2 = c4 = … = c_{g-3} = (g - 1, A)`.
  have h_c2 : F (2 • (s - r)) = F ((l + 1) • (s - r)) := (b_step 1 (by omega)).symm
  have h_even : ∀ rem, 2 ≤ rem → rem + 1 < g → rem % 2 = 0 →
      F (rem • (s - r)) = F ((l + 1) • (s - r)) := by
    intro rem h1 h2 hev
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact h_c2
      · rw [show rem = (rem - 2) + 2 by omega, h_step2 (rem - 2) (by omega) (by omega)]
        exact ih (rem - 2) (by omega) (by omega) (by omega) (by omega)
  have h_lA : gc (g - 1) (N - 1 - inv) = F ((l + 1) • (s - r)) := by
    rw [← arclA 0 (by omega)]
    have h0 : gc (g - 1) 0 = F ((g - 1) • (s - r)) := by dsimp only [gc]; simp
    have hb := (b_step (g - 2) (by omega)).symm
    have hc := class_const (g - 3) (by omega) (by omega) q (by omega) 0 (by omega)
    simp only [mul_zero, zero_add] at hc
    rw [h0, show g - 1 = g - 2 + 1 by omega, hb,
      show l + (g - 2) = g * q + (g - 3) by omega, hc, h_even (g - 3) (by omega) (by omega) (by omega)]
  have h_1A : gc 1 (inv - 1) = F ((l + 1) • (s - r)) := by
    rw [← arc01A 1 le_rfl 0 (by omega)]
    have h0 : gc 1 0 = F (1 • (s - r)) := by dsimp only [gc]; simp
    have hgq : g * (q - 1) + (g - 1) = l := by
      have : g * (q - 1) + g = g * q := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
      omega
    have h1 : gc (g - 1) (N - 1 - inv) = F (l • (s - r)) := by
      dsimp only [gc]; rw [pos_qm1, hgq]
    rw [h0, ← show F (l • (s - r)) = F (1 • (s - r)) by simpa using b_step 0 (by omega),
      ← h1, h_lA]
  have h_0A : gc 0 (inv - 1) = F ((l + 1) • (s - r)) := by
    have h0 : gc 0 (inv - 1) = F ((l + (g + 1)) • (s - r)) := by
      dsimp only [gc]; rw [pos_q1]; congr 2; rw [Nat.mul_add, mul_one, hl1]; omega
    have h1 : gc 1 (inv - 1) = F ((l + (g + 2)) • (s - r)) := by
      dsimp only [gc]; rw [pos_q1]; congr 2; rw [Nat.mul_add, mul_one, hl1]; omega
    rw [h0, b_last, ← h1, h_1A]
  -- Odd chain: `c_{g-2} = (0, B)`, then `c_{g-2} = … = c3 = (1, B) = (g - 1, B)`.
  have h_cg2 : F ((g - 2) • (s - r)) = F ((l + 1) • (s - r)) := by
    have hc := class_const (g - 2) (by omega) (by omega) 0 (by omega) q (by omega)
    simp only [mul_zero, zero_add] at hc
    rw [hc, show g * q + (g - 2) = l + (g - 1) by omega, b_step (g - 1) (by omega)]
    have h0 : gc 0 inv = F (g • (s - r)) := by dsimp only [gc]; rw [hinv, mul_one, add_zero]
    rw [show g - 1 + 1 = g by omega, ← h0, arc01B 0 (Nat.zero_le _) inv le_rfl (by omega), h_0B]
  have h_odd : ∀ rem, 2 ≤ rem → rem + 1 < g → rem % 2 = 1 →
      F (rem • (s - r)) = F ((l + 1) • (s - r)) := by
    intro rem h1 h2 hodd'
    have hd : ∀ d, rem + 2 * d ≤ g - 2 →
        F (rem • (s - r)) = F ((rem + 2 * d) • (s - r)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        rw [ih (by omega), show rem + 2 * (d + 1) = (rem + 2 * d) + 2 by omega,
          h_step2 (rem + 2 * d) (by omega) (by omega)]
    have hle := hd ((g - 2 - rem) / 2) (by omega)
    rw [show rem + 2 * ((g - 2 - rem) / 2) = g - 2 by omega] at hle
    exact hle.trans h_cg2
  have h_1B : gc 1 (N - 1) = F ((l + 1) • (s - r)) := by
    have h1 : gc 1 (N - 1) = F ((l + 2) • (s - r)) := by dsimp only [gc]; rw [pos_q]; congr 2; omega
    rw [h1, b_step 2 (by omega), h_odd 3 (by omega) (by omega) (by omega)]
  have h_lB : gc (g - 1) (N - 1) = F ((l + 1) • (s - r)) := by
    have h1 : gc (g - 1) (N - 1) = F ((l + g) • (s - r)) := by
      dsimp only [gc]; rw [pos_q]; congr 2; omega
    have h2 : gc 1 inv = F ((g + 1) • (s - r)) := by dsimp only [gc]; rw [hinv, mul_one]
    rw [h1, b_step g (by omega), ← h2, arc01B 1 le_rfl inv le_rfl (by omega), h_1B]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    set qk := k / g
    set rem := k % g
    have hrem : rem < g := Nat.mod_lt _ (by omega)
    have hqk : qk < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    have hk_eq : k = g * qk + rem := (Nat.div_add_mod k g).symm
    rw [hk_eq]
    by_cases hr0 : rem = 0
    · rw [hr0]
      let t := (qk * inv) % N
      have ht : t < N := Nat.mod_lt _ hNpos
      have htp : (t * p) % N = qk := by
        rw [Nat.mod_mul_mod, show qk * inv * p = qk * (inv * p) by ring, Nat.mul_mod,
          hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hqk]
      have hg_eq : gc 0 t = F ((g * qk + 0) • (s - r)) := by dsimp only [gc]; rw [htp]
      rw [← hg_eq]
      rcases lt_or_ge t inv with ht1 | ht1
      · exact (arc01A 0 (Nat.zero_le _) t ht1).trans h_0A
      · exact (arc01B 0 (Nat.zero_le _) t ht1 ht).trans h_0B
    · by_cases hr1 : rem = 1
      · rw [hr1]
        let t := (qk * inv) % N
        have ht : t < N := Nat.mod_lt _ hNpos
        have htp : (t * p) % N = qk := by
          rw [Nat.mod_mul_mod, show qk * inv * p = qk * (inv * p) by ring, Nat.mul_mod,
            hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hqk]
        have hg_eq : gc 1 t = F ((g * qk + 1) • (s - r)) := by dsimp only [gc]; rw [htp]
        rw [← hg_eq]
        rcases lt_or_ge t inv with ht1 | ht1
        · exact (arc01A 1 le_rfl t ht1).trans h_1A
        · exact (arc01B 1 le_rfl t ht1 ht).trans h_1B
      · by_cases hrl : rem = g - 1
        · rw [hrl]
          let t := (qk * inv) % N
          have ht : t < N := Nat.mod_lt _ hNpos
          have htp : (t * p) % N = qk := by
            rw [Nat.mod_mul_mod, show qk * inv * p = qk * (inv * p) by ring, Nat.mul_mod,
              hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hqk]
          have hg_eq : gc (g - 1) t = F ((g * qk + (g - 1)) • (s - r)) := by
            dsimp only [gc]; rw [htp]
          rw [← hg_eq]
          rcases lt_or_ge t (N - inv) with ht1 | ht1
          · exact (arclA t ht1).trans h_lA
          · exact (arclB t ht1 ht).trans h_lB
        · rw [class_const rem (by omega) (by omega) qk hqk 0 (by omega), mul_zero, zero_add]
          rcases Nat.mod_two_eq_zero_or_one rem with hev | hodd'
          · exact h_even rem (by omega) (by omega) hev
          · exact h_odd rem (by omega) (by omega) hodd'
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j ≤ l + (g + 1)
    · rw [far_ j h1, even_]
    · rw [← hr _ (by rw [C.mem_nearBlock_odd hK hj]; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = g + 1` consecutive
squares, for any odd `g ≥ 5` with `gcd(m - l, m - 1) = g + 2` and `gcd(m - l, m + 1) = g`. -/
theorem connectedRevTwinOdd {g : ℕ} (st : Steps s r) (hg : 5 ≤ g) (hodd : g % 2 = 1)
    (gP : Nat.gcd (m - l) (m - 1) = g + 2) (gM : Nat.gcd (m - l) (m + 1) = g) :
    (taken s r (farBlock s r l (g + 1)) (nearBlock s r l (g + 1))).Connected ∧
      (taken s r (farBlock s r l (g + 1))ᶜ (nearBlock s r l (g + 1))ᶜ).Connected := by
  have hl := C.lt
  have hge : g + 2 ≤ m - l := Nat.le_of_dvd (by omega) (gP ▸ Nat.gcd_dvd_left (m - l) (m - 1))
  have hK : l + (g + 1) < m := by omega
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRedGen _ (g := g + 2) (by omega) (by omega) gP hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constRevTwinOdd _ hg hodd gM (by omega)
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

/-- **Two steps equal to their own opposite: corner walk for every odd reverse twin pair
`(g + 2, g)`.**

For **any** odd `g ≥ 5`, whenever `gcd(m - l, m - 1) = g + 2` and `gcd(m - l, m + 1) = g`
(with `m` even, `0 < l`, `l + 1 < m`), switching the `K = g + 1` consecutive squares
`(l + 1) (s - r), …, (l + g + 1) (s - r)` splits the edges into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_corner_rev_twin_odd [Finite A] {g : ℕ}
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 5 ≤ g) (hodd : g % 2 = 1)
    (gP : Nat.gcd (m - l) (m - 1) = g + 2) (gM : Nat.gcd (m - l) (m + 1) = g) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have hge : g + 2 ≤ m - l := Nat.le_of_dvd (by omega) (gP ▸ Nat.gcd_dvd_left (m - l) (m - 1))
  have hK : l + (g + 1) < m := by omega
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
        have hg_eq : g + 2 = m - 1 := by rw [hml, Nat.gcd_self] at gP; exact gP.symm
        have hgm : g ∣ m + 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m + 1)
        have h4d : g ∣ 4 := by
          have hsum : m + 1 = g + 4 := by omega
          exact (Nat.dvd_add_right (dvd_refl g)).1 (hsum ▸ hgm)
        have := Nat.le_of_dvd (by omega) h4d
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
  obtain ⟨con₁, con₂⟩ := C.connectedRevTwinOdd st hg hodd gP gM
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
  exact no_sideRedGen (g := g + 2) su C even (by omega) (by omega) gP hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
