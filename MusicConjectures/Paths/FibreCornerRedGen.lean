module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with arbitrary odd `gcd(m - l, m - 1) = g`

Reuses `farBlock`, `nearBlock`, and `balanceBlock` from `FibreCornerBlock.lean` to switch
`K = g - 1` consecutive squares `(l + 1) (s - r), …, (l + g - 1) (s - r)` for **any** odd
`g ≥ 3`:

- **`isHamiltonDecomposableInto_of_corner_red_odd`**: when `gcd(m - l, m - 1) = g` (odd `≥ 3`),
  `gcd(m - l, m + 1) = 1`, `d < inv`, and `g * d < m + 1` (where `inv * (m - l) ≡ 1 (mod m + 1)`
  and `d = m + 1 - inv`), switching `K = g - 1` consecutive squares splits the edges into three
  Hamilton cycles.

The first (red) colour splits `{1, …, m - 1}` into `g` residue classes mod `g`; the bridges link
all odd classes `1, 3, …, g - 2` and all even classes `2, 4, …, g - 1`, join `1` to `2`, and
attach `0` to `g - 1` (`red_constRedGen`). The second (blue) colour breaks the rotation of `m + 1`
places into `K + 2` arcs linked in the single path `a_0 — a_1 — … — a_K — a_mid`
(`blue_constRedGen`). Along the `g` red classes, `flip_one` preserves the colour across every cut
while the bridges flip between consecutive odd/even indices, yielding `u (K • d) = !u ((K + 1) • d)`
and contradicting `top_eq` (`no_sideRedGen`).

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

/-- The first colour is a single cycle on the quotient after switching `K = g - 1` consecutive
squares, when `gcd(m - l, m - 1) = g` is odd `≥ 3`. -/
theorem red_constRedGen {α : Type*} (F : B → α) {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g)
    (hK : l + (g - 1) < m)
    (hs : ∀ x ∈ farBlock s r l (g - 1), F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l (g - 1), F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  set K := g - 1 with hKdef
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
  have hNpos : 0 < N := by
    by_contra h
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0', mul_zero] at hNg; omega
  have sq_s : ∀ j, 1 ≤ j → j ≤ K → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ K → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rw [C.add_close, C.mod, show l + j + m - l = j + m by omega, Nat.add_mod_right, ← C.mod] at h
    exact h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl (by omega)
    simpa using h.trans h1
  have top_eq : F ((K + 1) • (s - r)) = F (K • (s - r)) := by
    have h1 := sq_r K (by omega) le_rfl
    have h2 := hs ((l + K) • (s - r) + s)
      ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega)
    rw [C.s_s (by omega), show l + K + 1 - l = K + 1 by omega] at h2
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
  have high : ∀ k, l + K < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have bj : ∀ j, 1 ≤ j → j < K → F (j • (s - r)) = F ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    exact h1.trans (h2.trans (by congr 2))
  have step : ∀ i < m - 1, (∀ j, j ≤ K → i ≠ l - 1 + j) →
      F (((i + (m - l)) % (m - 1) + 1) • (s - r)) = F ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le K)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hgt : l + K < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  -- Helper: on a rotation of length `N` by `p` (coprime to `N`), if `f` is constant everywhere
  -- except at one index `t`, then `f` is constant on all of `{0, …, N - 1}`.
  have const_one : ∀ {f : ℕ → α} {t : ℕ}, t < N →
      (∀ j < N, j ≠ t → f ((j + p) % N) = f j) → ∀ j₁ < N, ∀ j₂ < N, f j₁ = f j₂ := by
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
    have surj : ∀ j < N, ∃ k < N, (t + p + k * p) % N = j := by
      intro j hj
      have hunit : IsUnit (p : ZMod N) := by
        rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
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
    have hconst : ∀ j < N, f j = f ((t + p) % N) := fun j hj => by
      obtain ⟨k, hk, rfl⟩ := surj j hj
      exact walk k hk
    intro j₁ h1 j₂ h2
    exact (hconst j₁ h1).trans (hconst j₂ h2).symm
  -- Every residue class `rem < g` on `{1, …, m - 1}` has exactly one cut in `{l - 1, …, l - 1 + K}`.
  have hl1 : g * ((l - 1) / g) = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  have class_const : ∀ rem < g, ∀ j₁ < N, ∀ j₂ < N,
      F ((g * j₁ + rem + 1) • (s - r)) = F ((g * j₂ + rem + 1) • (s - r)) := by
    intro rem hrem
    have hcut_ex : ∃ t < N, ∀ j < N, j ≠ t → ∀ q ≤ K, g * j + rem ≠ l - 1 + q := by
      refine ⟨(l - 1) / g, by
        have : l - 1 < m - 1 := by omega
        exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith), fun j hj hne q hq e => ?_⟩
      have hq_eq : q = rem := by
        have h1 : (g * j + rem) % g = rem := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have h2 : (l - 1 + q) % g = q % g := by
          rw [show l - 1 + q = g * ((l - 1) / g) + q by rw [hl1], Nat.mul_add_mod]
        rw [e, h2, Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      subst hq_eq
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [hl1]; omega :
        g * j = g * ((l - 1) / g))
      exact hne this
    obtain ⟨t, ht, havoid⟩ := hcut_ex
    exact const_one ht fun j hj hne => by
      have h := step (g * j + rem) (by nlinarith) (havoid j hj hne)
      have e : (g * j + rem + (m - l)) % (m - 1) = g * ((j + p) % N) + rem := by
        rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
            (g * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
            have := Nat.mod_lt (j + p) hNpos; nlinarith)]
      rwa [e] at h
  have mod_eq : ∀ k₁ k₂, 1 ≤ k₁ → k₁ < m → 1 ≤ k₂ → k₂ < m → (k₁ - 1) % g = (k₂ - 1) % g →
      F (k₁ • (s - r)) = F (k₂ • (s - r)) := by
    intro k₁ k₂ h1 h2 h3 h4 hmod
    have hr1 : k₁ = g * ((k₁ - 1) / g) + (k₁ - 1) % g + 1 := by
      have := Nat.div_add_mod (k₁ - 1) g; omega
    have hr2 : k₂ = g * ((k₂ - 1) / g) + (k₂ - 1) % g + 1 := by
      have := Nat.div_add_mod (k₂ - 1) g; omega
    have hd1 : (k₁ - 1) / g < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
    have hd2 : (k₂ - 1) / g < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
    rw [hr1, hr2, ← hmod]
    exact class_const ((k₁ - 1) % g) (Nat.mod_lt _ (by omega)) _ hd1 _ hd2
  have hl_mod : (l - 1) % g = 0 := Nat.mod_eq_zero_of_dvd dL
  -- Every class `1, …, g - 1` equals `F (1 • d)`:
  have c_l_eq : ∀ q < g, F ((l + q) • (s - r)) = F ((q + 1) • (s - r)) := fun q hq =>
    mod_eq (l + q) (q + 1) (by omega) (by omega) (by omega) (by omega) (by
      rw [show l + q - 1 = (l - 1) + q by omega, Nat.add_mod, hl_mod, zero_add, Nat.mod_mod,
        Nat.add_sub_cancel])
  have chain2 : ∀ q, 1 ≤ q → q + 2 ≤ K → F ((q + 2) • (s - r)) = F (q • (s - r)) :=
    fun q hq1 hq2 => by
      have e1 := c_l_eq (q + 1) (by omega)
      have e2 := bj q hq1 (by omega)
      exact e1.symm.trans (by
        rw [show l + (q + 1) = l + q + 1 by omega]
        exact e2.symm)
  have h12 : F (2 • (s - r)) = F (1 • (s - r)) := by
    have e1 := c_l_eq 1 (by omega)
    have e2 := c_l_eq 0 (by omega)
    rw [show 1 + 1 = 2 by omega] at e1
    rw [add_zero] at e2
    exact e1.symm.trans (b0.symm.trans e2)
  have h_all_small : ∀ k, 1 ≤ k → k ≤ K + 1 → F (k • (s - r)) = F (1 • (s - r)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hk2
      rcases eq_or_lt_of_le hk1 with rfl | hgt1
      · rfl
      · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hgt2
        · exact h12
        · rcases eq_or_lt_of_le hk2 with rfl | hltK
          · exact top_eq.trans (ih K (by omega) (by omega) (by omega))
          · have hstep : F (k • (s - r)) = F ((k - 2) • (s - r)) := by
              have := chain2 (k - 2) (by omega) (by omega)
              rwa [show k - 2 + 2 = k by omega] at this
            exact hstep.trans (ih (k - 2) (by omega) (by omega) (by omega))
  have h1_eq : F (1 • (s - r)) = F ((l + 1) • (s - r)) :=
    (c_l_eq 0 (by omega)).symm.trans b0
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with hkz | hkpos
    · rw [hkz, zero_smul, zero_eq]
    · set rem := (k - 1) % g + 1
      have hrem1 : 1 ≤ rem := by omega
      have hrem2 : rem ≤ K + 1 := by
        have := Nat.mod_lt (k - 1) (show 0 < g by omega); omega
      rw [mod_eq k rem hkpos hk hrem1 (by omega) (by
        rw [show rem - 1 = (k - 1) % g by omega, Nat.mod_mod])]
      exact (h_all_small rem hrem1 hrem2).trans h1_eq
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + K) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [← r_s' j, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨by omega, by omega⟩), even_]
      · have := sq_s (j - l + 1) (by omega) (by omega)
        rw [show l + (j - l + 1 - 1) = j by omega] at this
        exact this.trans (even_ _)
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · exact (sq_r K (by omega) le_rfl).symm.trans (even_ _)
      · rw [← hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun q hq => by omega),
          C.s_s (by omega), even_]

/-- The second colour is a single cycle on the quotient after switching `K = g - 1` consecutive
squares, when `gcd(m - l, m + 1) = 1`, `d = m + 1 - inv < inv`, and `g * d < m + 1`. -/
theorem blue_constRedGen {α : Type*} (F : B → α) {g : ℕ} (hg : 3 ≤ g)
    (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hd_lt : m + 1 - inv < inv) (hgd : g * (m + 1 - inv) < m + 1)
    (hK : l + (g - 1) < m)
    (hs : ∀ x ∉ farBlock s r l (g - 1), F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l (g - 1), F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  set K := g - 1 with hKdef
  have hl := C.lt
  have h0 := C.pos
  set N := m + 1 with hN
  set p := m - l with hp
  set d := N - inv with hd
  have hd_pos : 0 < d := by omega
  have hKd : (K + 1) * d < N := by rwa [show K + 1 = g by omega]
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
  have far_ : ∀ k ≤ l + K, F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + K → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + K < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt'
    · exact hr _ fun h3 => by
        rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)] at h3; omega
    · exact hr _ fun h3 => by rw [C.mem_nearBlock hK hlt'] at h3; omega
  have step : ∀ i < N, (∀ j, j ≤ K + 1 → i ≠ l + j) →
      F (((i + p) % N) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h1 | h1
    · have hnr : i • (s - r) + s ∉ nearBlock s r l K := by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega
      rw [Nat.mod_eq_of_lt (show i + p < N by omega), show i + p = i + m - l by omega,
        ← C.add_close i, hr _ hnr, far_ i (by omega)]
    · have hgt : l + K + 1 < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      have h5 : i • (s - r) + r ∉ nearBlock s r l K := by
        obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rw [hi', r_s', C.mem_nearBlock_odd hK (by omega)]; omega
      rw [← near_ i (by omega) (by omega), ← hr _ h5, C.r_r (by omega),
        show i + p = i - l - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let f : ℕ → α := fun t => F (((t * p) % N) • (s - r))
  have f_step : ∀ t < N, (∀ j, j ≤ K + 1 → (t * p) % N ≠ l + j) → f ((t + 1) % N) = f t := by
    intro t ht havoid
    dsimp only [f]
    rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, ← Nat.mod_add_mod]
    exact step _ (Nat.mod_lt _ (by omega)) havoid
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ K + 1 → (t * p) % N ≠ l + j) → f b = f a := by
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
  -- Exact positions of the `K + 2` cuts: `d - 1` (`j = 0`), and `N - 1 - (q - 1) * d` (`1 ≤ q ≤ K + 1`).
  have pos_0 : ((d - 1) * p) % N = l := by
    have : NeZero N := ⟨by omega⟩
    have z : (((d - 1) * p : ℕ) : ZMod N) = ((l : ℕ) : ZMod N) := by
      have h1 : (((d - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = ((d * p : ℕ) : ZMod N) := by
        rw [← Nat.cast_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd_pos]
      have h2 : ((d * p : ℕ) : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
        rw [← ZMod.natCast_mod, dp_mod, ← ZMod.natCast_mod, Nat.mod_eq_of_lt (show N - 1 < N by omega)]
      have h3 : ((l : ℕ) : ZMod N) + (p : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
        rw [← Nat.cast_add, show l + p = N - 1 by omega]
      exact add_right_cancel (by rw [h1, h2, h3])
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show l < N by omega)] at this
  have pos_q : ∀ q, 1 ≤ q → q ≤ K + 1 → ((N - 1 - (q - 1) * d) * p) % N = l + q := by
    intro q hq1 hq2
    have hlt_q : (q - 1) * d < N := lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hKd
    have : NeZero N := ⟨by omega⟩
    have z : (((N - 1 - (q - 1) * d) * p : ℕ) : ZMod N) = ((l + q : ℕ) : ZMod N) := by
      have h1 : (((N - 1 - (q - 1) * d) * p : ℕ) : ZMod N) +
          (((q - 1) * d * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_add,
          show (N - 1 - (q - 1) * d) * p + (q - 1) * d * p + p = N * p by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), ← Nat.succ_mul,
              Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)],
          ← ZMod.natCast_mod, Nat.mul_mod_right, Nat.cast_zero]
      have h2 : (((q - 1) * d * p : ℕ) : ZMod N) = -(((q - 1 : ℕ) : ZMod N)) := by
        rw [mul_assoc, Nat.cast_mul, show ((d * p : ℕ) : ZMod N) = -1 by
          have : ((d * p : ℕ) : ZMod N) + 1 = 0 := by
            rw [← ZMod.natCast_mod, dp_mod, show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp,
              ← Nat.cast_add, show N - 1 + 1 = N by omega, ← ZMod.natCast_mod,
              Nat.mod_self, Nat.cast_zero]
          exact eq_neg_of_add_eq_zero_left this]; ring
      have h3 : ((l + q : ℕ) : ZMod N) + (-(((q - 1 : ℕ) : ZMod N))) + (p : ZMod N) = 0 := by
        rw [show ((l + q : ℕ) : ZMod N) = ((l + 1 : ℕ) : ZMod N) + ((q - 1 : ℕ) : ZMod N) by
          rw [← Nat.cast_add]; congr 1; omega]
        have : ((l + 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
          rw [← Nat.cast_add, show l + 1 + p = N by omega, ← ZMod.natCast_mod,
            Nat.mod_self, Nat.cast_zero]
        linear_combination this
      exact add_right_cancel (add_right_cancel (by
        calc (((N - 1 - (q - 1) * d) * p : ℕ) : ZMod N) +
            (-(((q - 1 : ℕ) : ZMod N))) + (p : ZMod N)
          _ = (((N - 1 - (q - 1) * d) * p : ℕ) : ZMod N) +
              (((q - 1) * d * p : ℕ) : ZMod N) + (p : ZMod N) := by rw [h2]
          _ = 0 := h1
          _ = ((l + q : ℕ) : ZMod N) + (-(((q - 1 : ℕ) : ZMod N))) + (p : ZMod N) := h3.symm))
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show l + q < N by omega)] at this
  have pos_nd : ∀ q, 1 ≤ q → q ≤ K → ((N - q * d) * p) % N = q := by
    intro q hq1 hq2
    have hlt_q : q * d < N := lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hKd
    have : NeZero N := ⟨by omega⟩
    have z : (((N - q * d) * p : ℕ) : ZMod N) = ((q : ℕ) : ZMod N) := by
      have h1 : (((N - q * d) * p : ℕ) : ZMod N) + ((q * d * p : ℕ) : ZMod N) = 0 := by
        rw [← Nat.cast_add, show (N - q * d) * p + q * d * p = N * p by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)],
          ← ZMod.natCast_mod, Nat.mul_mod_right, Nat.cast_zero]
      have h2 : ((q * d * p : ℕ) : ZMod N) = -((q : ℕ) : ZMod N) := by
        rw [mul_assoc, Nat.cast_mul, show ((d * p : ℕ) : ZMod N) = -1 by
          have : ((d * p : ℕ) : ZMod N) + 1 = 0 := by
            rw [← ZMod.natCast_mod, dp_mod, show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp,
              ← Nat.cast_add, show N - 1 + 1 = N by omega, ← ZMod.natCast_mod,
              Nat.mod_self, Nat.cast_zero]
          exact eq_neg_of_add_eq_zero_left this]; ring
      rw [h2] at h1
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z
    rwa [Nat.mod_eq_of_lt (show q < N by omega)] at this
  have avoid : ∀ u < N, u ≠ d - 1 →
      (∀ q, 1 ≤ q → q ≤ K + 1 → u ≠ N - 1 - (q - 1) * d) →
      ∀ j, j ≤ K + 1 → (u * p) % N ≠ l + j := by
    intro u hu hd0 hqs j hj e
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hd0 (inj u hu (d - 1) (by omega) (by simpa [pos_0] using e))
    · have hlt_j : (j - 1) * d < N := lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hKd
      exact hqs j hjpos hj (inj u hu (N - 1 - (j - 1) * d) (by omega)
        (e.trans (pos_q j hjpos hj).symm))
  -- Bridges: `l + j ≡ j + 1` (`0 ≤ j < K`) and `l + K ≡ l + K + 1`.
  have b_step : ∀ j < K, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + K) • (s - r)) = F ((l + K + 1) • (s - r)) := by
    have h1 := near_ (l + K + 1) (by omega) (by omega)
    rw [r_s'] at h1
    rw [← h1, far_ (l + K) le_rfl]
  -- Arcs are constant:
  have arc_0 : ∀ t ≤ d - 1, f t = f (d - 1) := fun t ht =>
    (arc t (d - 1) ht (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) fun q hq1 hq2 _ => by
        have h1 : (q - 1) * d ≤ K * d := Nat.mul_le_mul_right d (show q - 1 ≤ K by omega)
        have h2 : K * d + d < N := by linarith [show (K + 1) * d = K * d + d by ring]
        omega).symm
  have arc_mid : ∀ t, d ≤ t → t ≤ N - 1 - K * d → f t = f (N - 1 - K * d) := fun t h1 h2 =>
    (arc t (N - 1 - K * d) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) fun q hq1 hq2 _ => by
        have := Nat.mul_le_mul_right d (show q - 1 ≤ K by omega)
        omega).symm
  have arc_q : ∀ q, 1 ≤ q → q ≤ K → ∀ t, N - q * d ≤ t → t ≤ N - 1 - (q - 1) * d →
      f t = f (N - 1 - (q - 1) * d) := fun q hq1 hq2 t h1 h2 => by
    have hlt_q : q * d < N := lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hKd
    have hlt_q1 : (q - 1) * d < N := lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hKd
    have hKmul : K * d + d < N := by linarith [show (K + 1) * d = K * d + d by ring]
    have hq_le_K : q * d ≤ K * d := Nat.mul_le_mul_right d hq2
    have hq_sub : q * d = (q - 1) * d + d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
    exact (arc t (N - 1 - (q - 1) * d) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) fun j hj1 hj2 _ => by
        rcases le_or_gt j q with hle' | hgt'
        · rcases eq_or_lt_of_le hle' with rfl | hlt'
          · omega
          · have : (j - 1) * d + d ≤ (q - 1) * d := by
              have h3 := Nat.mul_le_mul_right d (show j ≤ q - 1 by omega)
              rwa [show j * d = (j - 1) * d + d by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]] at h3
            omega
        · have : q * d ≤ (j - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega).symm
  -- Path `a_0 — a_1 — … — a_K — a_mid`:
  have h_chain : ∀ q, 1 ≤ q → q ≤ K → f (N - q * d) = f (d - 1) := by
    intro q
    induction q with
    | zero => intro h; omega
    | succ q ih =>
      intro _ hq2
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · dsimp only [f]
        rw [show (0 + 1) * d = d by simp, show N - d = N - 1 * d by simp,
          pos_nd 1 le_rfl (by omega), pos_0]
        exact (b_step 0 (by omega)).symm
      · have he : f (N - 1 - (q - 1) * d) = f (N - (q + 1) * d) := by
          dsimp only [f]
          rw [pos_q q (by omega) (by omega), pos_nd (q + 1) (by omega) hq2]
          exact b_step q (by omega)
        have ha : f (N - q * d) = f (N - 1 - (q - 1) * d) :=
          arc_q q (by omega) (by omega) (N - q * d) le_rfl (by
            have : q * d = (q - 1) * d + d := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
            omega)
        exact he.symm.trans (ha.symm.trans (ih (by omega) (by omega)))
  have h_mid : f (N - 1 - K * d) = f (d - 1) := by
    have he : f (N - 1 - (K - 1) * d) = f (N - 1 - K * d) := by
      dsimp only [f]
      rw [pos_q K (by omega) (by omega), show K * d = (K + 1 - 1) * d by simp,
        pos_q (K + 1) (by omega) le_rfl]
      exact b_last
    have ha : f (N - K * d) = f (N - 1 - (K - 1) * d) :=
      arc_q K (by omega) le_rfl (N - K * d) le_rfl (by
        have : K * d = (K - 1) * d + d := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega)
    exact he.symm.trans (ha.symm.trans (h_chain K (by omega) le_rfl))
  have f_all : ∀ t < N, f t = f (d - 1) := fun t ht => by
    rcases le_or_gt t (d - 1) with h1 | h1
    · exact arc_0 t h1
    · rcases le_or_gt t (N - 1 - K * d) with h2 | h2
      · exact (arc_mid t (by omega) h2).trans h_mid
      · set q := (N - 1 - t) / d + 1
        have hq1 : 1 ≤ q := Nat.succ_pos _
        have hq2 : q ≤ K := by
          have hKmul : K * d < N := lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hKd
          have : (N - 1 - t) / d < K := (Nat.div_lt_iff_lt_mul hd_pos).2 (by omega)
          omega
        have hlo : N - q * d ≤ t := by
          have := Nat.lt_div_mul_add (a := N - 1 - t) hd_pos
          have hq_mul : q * d = (N - 1 - t) / d * d + d := by
            dsimp [q]; rw [Nat.add_mul, one_mul]
          omega
        have hhi : t ≤ N - 1 - (q - 1) * d := by
          have := Nat.div_mul_le_self (N - 1 - t) d
          have : q - 1 = (N - 1 - t) / d := by omega
          rw [this]; omega
        have hst : f (N - q * d) = f (N - 1 - (q - 1) * d) :=
          arc_q q hq1 hq2 (N - q * d) le_rfl (by
            have : q * d = (q - 1) * d + d := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
            omega)
        exact (arc_q q hq1 hq2 t hlo hhi).trans (hst.symm.trans (h_chain q hq1 hq2))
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
    have key : ∀ i < N, F (i • (s - r)) = f (d - 1) := fun i hi => by
      obtain ⟨t, ht, rfl⟩ := hsurj i hi
      exact f_all t ht
    exact (key k hk).trans (key (l + 1) (by omega)).symm
  intro x
  rcases C.cover x with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · rcases lt_or_ge j (l + K) with hlt' | hge'
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [far_ j (by omega), even_]
      · rw [far_ j (by omega), even_]
    · rcases eq_or_lt_of_le hge' with rfl | hgt'
      · have h1 := near_ (l + K + 1) (by omega) (by omega)
        rw [r_s'] at h1
        rw [h1, even_]
      · rw [← hr _ (fun h => by rw [C.mem_nearBlock_odd hK hj] at h; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = g - 1` consecutive
squares, for any odd `g ≥ 3`. -/
theorem connectedRedGen {g : ℕ} (st : Steps s r) (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hd_lt : m + 1 - inv < inv) (hgd : g * (m + 1 - inv) < m + 1) :
    (taken s r (farBlock s r l (g - 1)) (nearBlock s r l (g - 1))).Connected ∧
      (taken s r (farBlock s r l (g - 1))ᶜ (nearBlock s r l (g - 1))ᶜ).Connected := by
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have hge_g : g ≤ m - l := Nat.le_of_dvd (by have := C.lt; omega) dP
  have hK : l + (g - 1) < m := by omega
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRedGen _ hg hodd gM hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constRedGen _ hg cop inv hinv_lt hinv hd_lt hgd hK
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

/-- **The first tour closes at `a` or `b`** after switching `K = g - 1` consecutive squares for any
odd `g ≥ 3` with `gcd(m - l, m - 1) = g`: `flip_one` preserves the side across every residue class
mod `g`, while the bridges force `u (K • d) = !u ((K + 1) • d)`, contradicting `top_eq`. -/
theorem no_sideRedGen {g : ℕ} {G : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool}
    (su : Side a b P u) (C : Corner (s : A ⧸ G) (r : A ⧸ G) m l) (even : m % 2 = 0)
    (hg : 3 ≤ g) (hodd : g % 2 = 1) (gM : Nat.gcd (m - l) (m - 1) = g)
    (hK : l + (g - 1) < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l (g - 1) → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ G) ∈ nearBlock (s : A ⧸ G) r l (g - 1) → u (z + r) = u z) :
    False := by
  set K := g - 1 with hKdef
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
  have hNpos : 0 < N := by
    by_contra h
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0', mul_zero] at hNg; omega
  have hNodd : N % 2 = 1 := by
    have hmul : (g * N) % 2 = 1 := by rw [hNg]; omega
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at hmul; exact hmul
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  have sq_s : ∀ j, 1 ≤ j → j ≤ K → u ((l + (j - 1)) • (s - r) + s) = u ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ K → u (j • (s - r)) = !u ((l + j) • (s - r) + s) := by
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
  have top_eq : u ((K + 1) • (s - r)) = u (K • (s - r)) := by
    have h1 := sq_r K (by omega) le_rfl
    have e : (l + K) • (s - r) + s + s = (K + 1) • (s - r) + spot a b κ := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show K + 1 + l = (l + K) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + K) • (s - r) + s) = !u (K • (s - r)) := by
      have := congrArg (!·) h1; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this.symm
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have hkr : ((k • (s - r) + r : A) : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l K := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change ((k' + 1) • ((s : A ⧸ G) - r) + r) ∈ farBlock (s : A ⧸ G) r l K
      rw [show ((k' + 1) • ((s : A ⧸ G) - r) + r) = k' • ((s : A ⧸ G) - r) + s by
        rw [succ_nsmul]; abel, C.mem_farBlock_odd hK (by omega)]
      intro j _ e; omega
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ hkr, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + K < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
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
  have bj : ∀ j, 1 ≤ j → j < K → u ((l + j + 1) • (s - r)) = !u (j • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [show l + j + 1 = l + (j + 1) by omega, ← h2, h1, Bool.not_not]
  have step : ∀ i < m - 1, (∀ j, j ≤ K → i ≠ l - 1 + j) →
      u (((i + (m - l)) % (m - 1) + 1) • (s - r)) = !u ((i + 1) • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le K)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
    · have hgt : l + K < i + 1 := by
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
  have hl1 : g * ((l - 1) / g) = l - 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
  set t0 := (l - 1) / g with ht0
  have ht0_lt : t0 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, hNg]; omega)
  have ht0_next : (t0 + p) % N = 0 := by
    have : t0 + p = N := by
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by
        rw [Nat.mul_add, hl1, hpg, hNg]; omega)
    rw [this, Nat.mod_self]
  have c_eq : ∀ rem < g, u ((l + rem) • (s - r)) = u ((rem + 1) • (s - r)) := fun rem hrem => by
    have h := flip_one (f := fun j => u ((g * j + rem + 1) • (s - r))) ht0_lt
      fun j hj hne => by
        have havoid : ∀ q ≤ K, g * j + rem ≠ l - 1 + q := fun q hq e => by
          have hq_eq : q = rem := by
            have h1 : (g * j + rem) % g = rem := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
            have h2 : (l - 1 + q) % g = q % g := by
              rw [show l - 1 + q = g * t0 + q by rw [hl1], Nat.mul_add_mod]
            rw [e, h2, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
          subst hq_eq
          have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [hl1]; omega :
            g * j = g * t0)
          exact hne this
        have hs' := step (g * j + rem) (by nlinarith) havoid
        have e : (g * j + rem + (m - l)) % (m - 1) = g * ((j + p) % N) + rem := by
          rw [show g * j + rem + (m - l) = g * (j + p) + rem by rw [Nat.mul_add, hpg]; omega]
          conv_lhs => rw [← Nat.div_add_mod (j + p) N]
          rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
              (g * ((j + p) % N) + rem) + (m - 1) * ((j + p) / N) by rw [← hNg]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
              have := Nat.mod_lt (j + p) hNpos; nlinarith)]
        rwa [e] at hs'
    rw [ht0_next] at h
    simpa [show g * t0 + rem + 1 = l + rem by omega] using h
  -- `u (1 • d) = u (2 • d)`, and `u ((q + 2) • d) = !u (q • d)` for `1 ≤ q < K`:
  have h12 : u (2 • (s - r)) = u (1 • (s - r)) := by
    have e1 := c_eq 1 (by omega)
    have e2 := c_eq 0 (by omega)
    rw [show 1 + 1 = 2 by omega] at e1; rw [add_zero] at e2
    exact e1.symm.trans (b0.symm.trans e2)
  have hstep2 : ∀ q, 1 ≤ q → q < K → u ((q + 2) • (s - r)) = !u (q • (s - r)) :=
    fun q hq1 hq2 => by
      have e1 := c_eq (q + 1) (by omega)
      have e2 := bj q hq1 hq2
      rw [show l + (q + 1) = l + q + 1 by omega] at e1
      exact e1.symm.trans e2
  have h_odd : ∀ j, 2 * j + 1 ≤ K + 1 →
      u ((2 * j + 1) • (s - r)) = (u (1 • (s - r)) ^^ decide (j % 2 = 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hstep2 (2 * j + 1) (by omega) (by omega)
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, h1, ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases u (1 • (s - r)) <;> rfl
      · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases u (1 • (s - r)) <;> rfl
  have h_even : ∀ j, 2 * j + 2 ≤ K + 1 →
      u ((2 * j + 2) • (s - r)) = (u (1 • (s - r)) ^^ decide (j % 2 = 1)) := by
    intro j
    induction j with
    | zero => intro _; simpa using h12
    | succ j ih =>
      intro hj
      have h1 := hstep2 (2 * j + 2) (by omega) (by omega)
      rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega, h1, ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases u (1 • (s - r)) <;> rfl
      · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases u (1 • (s - r)) <;> rfl
  -- Since `K = g - 1` is even (`K ≥ 2`), `K = 2 * (K / 2 - 1) + 2` and `K + 1 = 2 * (K / 2) + 1`:
  have hKpos_half : 1 ≤ K / 2 := by omega
  have hKeq := h_even (K / 2 - 1) (by omega)
  have hK1eq := h_odd (K / 2) (by omega)
  rw [show 2 * (K / 2 - 1) + 2 = K by omega] at hKeq
  rw [show 2 * (K / 2) + 1 = K + 1 by omega] at hK1eq
  rw [hKeq, hK1eq] at top_eq
  generalize u (1 • (s - r)) = b0 at top_eq
  rcases Nat.mod_two_eq_zero_or_one (K / 2 - 1) with h1 | h1
  · have h2 : (K / 2) % 2 = 1 := by omega
    rw [decide_eq_false (by omega : ¬ (K / 2 - 1) % 2 = 1), decide_eq_true h2] at top_eq
    cases b0 <;> simp at top_eq
  · have h2 : (K / 2) % 2 = 0 := by omega
    have h3 : ¬ (K / 2) % 2 = 1 := by omega
    rw [decide_eq_true h1, decide_eq_false h3] at top_eq
    cases b0 <;> simp at top_eq

/-- **A diagonal and one corner, for any odd `gcd(m - l, m - 1) = g ≥ 3`**: switching the `g - 1`
adjacent squares `(l + 1) (s - r), …, (l + g - 1) (s - r)` merges the `g` red cycles and keeps
the blue cycle whole whenever `d < inv` and `g * d < m + 1`, where `inv * (m - l) ≡ 1 (mod m + 1)`
and `d = m + 1 - inv`. -/
theorem isHamiltonDecomposableInto_of_corner_red_odd {g : ℕ} [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hd_lt : m + 1 - inv < inv) (hgd : g * (m + 1 - inv) < m + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have hge_g : g ≤ m - l := Nat.le_of_dvd (by omega) dP
  have hK : l + (g - 1) < m := by omega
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
        have hd_ge : 1 ≤ m + 1 - inv := by omega
        have hmul_lt : (m - 1) * (m + 1 - inv) < m + 1 := by rwa [← hg_eq]
        have hd1 : m + 1 - inv = 1 := by
          have : 1 * (m - 1) < m + 1 := by omega
          by_contra hne
          have h2 : 2 ≤ m + 1 - inv := by omega
          have : 2 * (m - 1) ≤ (m - 1) * (m + 1 - inv) := by
            rw [mul_comm (m - 1)]; exact Nat.mul_le_mul_right _ h2
          omega
        have hinv_eq : inv = m := by omega
        have : (m * (m - 1)) % (m + 1) = 1 := by rwa [hinv_eq, hml] at hinv
        have hmod : (m * (m - 1)) % (m + 1) = 2 := by
          have : m * (m - 1) = (m - 2) * (m + 1) + 2 := by
            zify [show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
          rw [this, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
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
  obtain ⟨con₁, con₂⟩ := C.connectedRedGen st hg hodd gM cop inv hinv_lt hinv hd_lt hgd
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
  exact no_sideRedGen su C even hg hodd gM hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
