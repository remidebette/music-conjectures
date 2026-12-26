module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m + 1) = 5` and `K = 4`

Covers the `(1, 5)` band where `N < 3 * inv` and `5 * inv < 2 * N` (with `N = m - 1`,
`inv * (m - l) ≡ 1 (mod N)`, `l + 4 < m`) by switching the `K = 4` consecutive squares
`(l + 1) (s - r), …, (l + 4) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_blue_five_k4`**: reuses `farBlock`, `nearBlock`, and
  `balanceBlock` from `FibreCornerBlock.lean`.

The first (red) colour breaks the rotation of `N = m - 1` places into five arcs ordered by cuts
`0 < 3 * inv - N < inv < 4 * inv - N < 2 * inv < N`, linked in the single 5-cycle
`a0 —(b1)— a3 —(top)— a1 —(b0)— a4 —(b3)— a2 —(b2)— a0` (`red_constBlue5K4`).
The second (blue) colour splits into five residue classes mod `5` on `{0, …, m}`, linked in the
chain `c0 — c2 — c4 — c1 — c3` (`blue_constBlue5K4`). Tracking the flip parity along the five red
arcs yields `u ((2 * inv) • …) = !u ((2 * inv) • …)`, since `a4, a1, a3` have even length
`N - 1 - 2 * inv`, `a0` and `a2` share the same length `3 * inv - N - 1`, and exactly three of the
five bridges (`b1, b2, b3`) flip `u` (`no_sideBlue5K4`).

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

/-- The first colour is a single cycle on the quotient after switching `K = 4` consecutive squares,
when `gcd(m - l, m - 1) = 1`, `N < 3 * inv`, `5 * inv < 2 * N`, and `l + 4 < m`. -/
theorem red_constBlue5K4 {α : Type*} (F : B → α)
    (cop : Nat.Coprime (m - l) (m - 1)) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hN_lt : m - 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m - 1))
    (hK : l + 4 < m)
    (hs : ∀ x ∈ farBlock s r l 4, F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l 4, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  have hNpos : 0 < N := by omega
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  -- Bridges at the 4 switched squares.
  have sq_s : ∀ j, 1 ≤ j → j ≤ 4 → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 4 → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rw [C.add_close, C.mod, show l + j + m - l = j + m by omega, Nat.add_mod_right, ← C.mod] at h
    exact h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl (by omega)
    simpa using h.trans h1
  have top_eq : F (5 • (s - r)) = F (4 • (s - r)) := by
    have h1 := sq_r 4 (by omega) le_rfl
    have h2 := hs ((l + 4) • (s - r) + s)
      ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega)
    rw [C.s_s (by omega), show l + 4 + 1 - l = 5 by omega] at h2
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
  have high : ∀ k, l + 4 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have bj : ∀ j, 1 ≤ j → j < 4 → F (j • (s - r)) = F ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    exact h1.trans (h2.trans (by congr 2))
  -- Parameterize `i = k - 1 ∈ 0..N-1` by `g t := F (((t * p) % N + 1) • (s - r))`.
  let g : ℕ → α := fun t => F (((t * p) % N + 1) • (s - r))
  have step : ∀ t < N, (∀ j, j ≤ 4 → (t * p) % N ≠ l - 1 + j) → g ((t + 1) % N) = g t := by
    intro t ht havoid
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ hNpos
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 4)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; congr 2; omega
    · have hgt : l + 4 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ 4 → (t * p) % N ≠ l - 1 + j) → g b = g a := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := step b (by omega) (h b (by omega) (by omega))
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
  -- Exact cut positions: `0 < 3*inv - N < inv < 4*inv - N < 2*inv < N`.
  have pos_l : ((N - 1) * p) % N = l - 1 := by
    have h1 : (((N - 1) * p) + p : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)], Nat.mul_mod_right]
    have h2 : ((l - 1) + p : ℕ) % N = 0 := by
      rw [show l - 1 + p = N by omega, Nat.mod_self]
    have : NeZero N := ⟨by omega⟩
    have e : (((N - 1) * p : ℕ) : ZMod N) = ((l - 1 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((l - 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((N - 1) * p) % N = (l - 1) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l - 1 < N by omega)] at h3
  have pos_j : ∀ j, 1 ≤ j → j ≤ 4 → (((N - 1 + j * inv) % N) * p) % N = l - 1 + j := by
    intro j hj1 hj2
    rw [Nat.mod_mul_mod, show (N - 1 + j * inv) * p = (N - 1) * p + j * (inv * p) by ring,
      Nat.add_mod, pos_l, Nat.mul_mod, hinv, mul_one,
      Nat.mod_eq_of_lt (show j < N by omega), Nat.mod_eq_of_lt (show j < N by omega),
      Nat.mod_eq_of_lt (show l - 1 + j < N by omega)]
  have pos_m : ∀ k, 1 ≤ k → k ≤ 5 → (((k - 1) * inv % N) * p) % N = k - 1 := by
    intro k hk1 hk2
    rw [Nat.mod_mul_mod, show (k - 1) * inv * p = (k - 1) * (inv * p) by ring,
      Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show k - 1 < N by omega),
      Nat.mod_eq_of_lt (show k - 1 < N by omega)]
  have t_l1 : (N - 1 + 1 * inv) % N = inv - 1 := by
    rw [show N - 1 + 1 * inv = (inv - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have t_l2 : (N - 1 + 2 * inv) % N = 2 * inv - 1 := by
    rw [show N - 1 + 2 * inv = (2 * inv - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have t_l3 : (N - 1 + 3 * inv) % N = 3 * inv - N - 1 := by
    rw [show N - 1 + 3 * inv = (3 * inv - N - 1) + N * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have t_l4 : (N - 1 + 4 * inv) % N = 4 * inv - N - 1 := by
    rw [show N - 1 + 4 * inv = (4 * inv - N - 1) + N * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have avoid : ∀ u < N, u ≠ 3 * inv - N - 1 → u ≠ inv - 1 → u ≠ 4 * inv - N - 1 →
      u ≠ 2 * inv - 1 → u ≠ N - 1 → ∀ j, j ≤ 4 → (u * p) % N ≠ l - 1 + j := by
    intro u hu h3 h1 h4 h2 h0' j hj e
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact h0' (inj u hu (N - 1) (by omega) (by simpa using e.trans pos_l.symm))
    · exact h1 (inj u hu (inv - 1) (by omega) (by rw [← t_l1]; exact e.trans (pos_j 1 (by omega) (by omega)).symm))
    · exact h2 (inj u hu (2 * inv - 1) (by omega) (by rw [← t_l2]; exact e.trans (pos_j 2 (by omega) (by omega)).symm))
    · exact h3 (inj u hu (3 * inv - N - 1) (by omega) (by rw [← t_l3]; exact e.trans (pos_j 3 (by omega) (by omega)).symm))
    · exact h4 (inj u hu (4 * inv - N - 1) (by omega) (by rw [← t_l4]; exact e.trans (pos_j 4 (by omega) (by omega)).symm))
  -- Five arcs:
  -- a0: [0, 3*inv - N - 1]
  -- a1: [3*inv - N, inv - 1]
  -- a2: [inv, 4*inv - N - 1]
  -- a3: [4*inv - N, 2*inv - 1]
  -- a4: [2*inv, N - 1]
  have a0 : ∀ t < 3 * inv - N, g t = g (3 * inv - N - 1) := fun t ht =>
    (arc t (3 * inv - N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a1 : ∀ t, 3 * inv - N ≤ t → t < inv → g t = g (inv - 1) := fun t h1 h2 =>
    (arc t (inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a2 : ∀ t, inv ≤ t → t < 4 * inv - N → g t = g (4 * inv - N - 1) := fun t h1 h2 =>
    (arc t (4 * inv - N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a3 : ∀ t, 4 * inv - N ≤ t → t < 2 * inv → g t = g (2 * inv - 1) := fun t h1 h2 =>
    (arc t (2 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have a4 : ∀ t, 2 * inv ≤ t → t < N → g t = g (N - 1) := fun t h1 h2 =>
    (arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  -- Five bridges: b0 (a4—a1), top (a1—a3), b1 (a3—a0), b2 (a0—a2), b3 (a2—a4).
  have eb0 : g (N - 1) = g (inv - 1) := by
    dsimp only [g]
    rw [pos_l, show l - 1 + 1 = l by omega, ← t_l1, pos_j 1 (by omega) (by omega),
      show l - 1 + 1 + 1 = l + 1 by omega]
    exact b0
  have etop : g (4 * inv - N) = g (3 * inv - N) := by
    dsimp only [g]
    have h4m : (4 * inv - N) = 4 * inv % N := by
      conv_rhs => rw [show 4 * inv = (4 * inv - N) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h3m : (3 * inv - N) = 3 * inv % N := by
      conv_rhs => rw [show 3 * inv = (3 * inv - N) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h4m, h3m, show (4 * inv % N * p) % N = 4 by simpa using pos_m 5 (by omega) (by omega),
      show (3 * inv % N * p) % N = 3 by simpa using pos_m 4 (by omega) (by omega)]
    exact top_eq
  have eb1 : g 0 = g (2 * inv - 1) := by
    dsimp only [g]
    rw [zero_mul, Nat.zero_mod, zero_add, ← t_l2, pos_j 2 (by omega) (by omega),
      show l - 1 + 2 + 1 = l + 1 + 1 by omega]
    simpa using bj 1 (by omega) (by omega)
  have eb2 : g inv = g (3 * inv - N - 1) := by
    dsimp only [g]
    have h1m : (inv * p) % N = 1 := by simpa using hinv
    rw [h1m, ← t_l3, pos_j 3 (by omega) (by omega), show l - 1 + 3 + 1 = l + 2 + 1 by omega]
    simpa using bj 2 (by omega) (by omega)
  have eb3 : g (2 * inv) = g (4 * inv - N - 1) := by
    dsimp only [g]
    have h2m : (2 * inv * p) % N = 2 := by
      rw [show 2 * inv * p = 2 * (inv * p) by ring, Nat.mul_mod, hinv, mul_one,
        Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (show 2 < N by omega)]
    rw [h2m, ← t_l4, pos_j 4 (by omega) (by omega), show l - 1 + 4 + 1 = l + 3 + 1 by omega]
    simpa using bj 3 (by omega) (by omega)
  -- Chain all five arcs to `g (inv - 1)`: a1, a4, a3, a0, a2.
  have c4 : g (N - 1) = g (inv - 1) := eb0
  have c3 : g (2 * inv - 1) = g (inv - 1) := by
    rw [← a3 (4 * inv - N) le_rfl (by omega), etop, a1 (3 * inv - N) le_rfl (by omega)]
  have c0 : g (3 * inv - N - 1) = g (inv - 1) := by
    rw [← a0 0 (by omega), eb1, c3]
  have c2 : g (4 * inv - N - 1) = g (inv - 1) := by
    rw [← a2 inv le_rfl (by omega), eb2, c0]
  have g_all : ∀ t < N, g t = g (inv - 1) := fun t ht => by
    rcases lt_or_ge t (3 * inv - N) with h | h
    · exact (a0 t h).trans c0
    · rcases lt_or_ge t inv with h2 | h2
      · exact a1 t h h2
      · rcases lt_or_ge t (4 * inv - N) with h3 | h3
        · exact (a2 t h2 h3).trans c2
        · rcases lt_or_ge t (2 * inv) with h4 | h4
          · exact (a3 t h3 h4).trans c3
          · exact (a4 t h4 ht).trans c4
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_smul, zero_eq]
    · let t := ((k - 1) * inv) % N
      have ht : t < N := Nat.mod_lt _ hNpos
      have htp : (t * p) % N = k - 1 := by
        rw [Nat.mod_mul_mod, show (k - 1) * inv * p = (k - 1) * (inv * p) by ring, Nat.mul_mod,
          hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have h' := g_all t ht
      dsimp only [g] at h'
      rw [htp, show k - 1 + 1 = k by omega, ← t_l1, pos_j 1 (by omega) (by omega),
        show l - 1 + 1 + 1 = l + 1 by omega] at h'
      exact h'
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases hlt' : j < l + 4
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

/-- The second colour is a single cycle on the quotient after switching `K = 4` consecutive
squares, when `gcd(m - l, m + 1) = 5` and `l + 4 < m`. -/
theorem blue_constBlue5K4 {α : Type*} (F : B → α)
    (g5 : Nat.gcd (m - l) (m + 1) = 5) (hK : l + 4 < m)
    (hs : ∀ x ∉ farBlock s r l 4, F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l 4, F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  have dP : 5 ∣ m - l := g5 ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have dM : 5 ∣ m + 1 := g5 ▸ Nat.gcd_dvd_right (m - l) (m + 1)
  have hlt := C.lt
  have hpos := C.pos
  have dL : 5 ∣ l + 1 := by
    have : m + 1 = (m - l) + (l + 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 5) ((m + 1) / 5) := by
    have hmul : ((m - l) / 5).gcd ((m + 1) / 5) * 5 = 5 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, g5]
    change ((m - l) / 5).gcd ((m + 1) / 5) = 1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 5) (by rwa [one_mul])
  set N := (m + 1) / 5 with hN
  set p := (m - l) / 5 with hp
  have hNg : 5 * N = m + 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : 5 * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hNpos : 0 < N := by
    by_contra h
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0', mul_zero] at hNg; omega
  have hK1 : l + 5 ≤ m := by
    have : 5 ≤ m - l := Nat.le_of_dvd (by omega) dP
    omega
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
  -- Classes `0, 1, 2, 3` each have a single cut, so each is constant.
  have class_const : ∀ (rem : ℕ), rem < 4 →
      ∀ (j₁ j₂ : ℕ), j₁ < N → j₂ < N →
      F ((5 * j₁ + rem) • (s - r)) = F ((5 * j₂ + rem) • (s - r)) := by
    intro rem hrem
    have hl1 : 5 * ((l + 1) / 5) = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
    have hq_lt : (l + 1) / 5 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    have huniq : ∀ j < N, j ≠ (l + 1) / 5 → ∀ q, q ≤ 5 → 5 * j + rem ≠ l + q := by
      intro j _ hne q hq e
      have : q = rem + 1 := by omega
      have : j = (l + 1) / 5 := by omega
      exact hne this
    have hconst := const_of_rotation (t := (l + 1) / 5) (t' := (l + 1) / 5)
      (f := fun j => F ((5 * j + rem) • (s - r))) cop hq_lt
      (fun j hj h1 _ => by
        have h := step (5 * j + rem) (by nlinarith) (huniq j hj h1)
        have e : (5 * j + rem + (m - l)) % (m + 1) = 5 * ((j + p) % N) + rem := by
          have hlt' := Nat.mod_lt (j + p) hNpos
          rw [show 5 * j + rem + (m - l) = 5 * (j + p) + rem by rw [← hpg]; ring]
          conv_lhs => rw [← Nat.div_add_mod (j + p) N]
          rw [show 5 * (N * ((j + p) / N) + (j + p) % N) + rem =
              (5 * ((j + p) % N) + rem) + (m + 1) * ((j + p) / N) by rw [← hNg]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
        rwa [e] at h) rfl
    intro j₁ j₂ h1 h2
    exact (hconst j₁ h1).trans (hconst j₂ h2).symm
  -- Helper: equality modulo `5` for classes `0, 1, 2, 3`.
  have mod_eq : ∀ k₁ k₂, k₁ < m + 1 → k₂ < m + 1 → k₁ % 5 < 4 → k₁ % 5 = k₂ % 5 →
      F (k₁ • (s - r)) = F (k₂ • (s - r)) := by
    intro k₁ k₂ h1 h2 hlt4 hmod
    have hr1 : k₁ = 5 * (k₁ / 5) + k₁ % 5 := (Nat.div_add_mod k₁ 5).symm
    have hr2 : k₂ = 5 * (k₂ / 5) + k₂ % 5 := (Nat.div_add_mod k₂ 5).symm
    have hd1 : k₁ / 5 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    have hd2 : k₂ / 5 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    rw [hr1, hr2, ← hmod]
    exact class_const (k₁ % 5) hlt4 _ _ hd1 hd2
  -- Class `4` has two cuts: `l = 5 * (q - 1) + 4` and `l + 5 = 5 * q + 4`, where `q = (l + 1) / 5`.
  -- Since `q + p = N`, `t(q) = N - 1` and `t(0) = 0`, so every `j < N` shares a cut-free arc with
  -- either `0` (`k = 4`) or `q` (`k = l + 5`), and `0` shares its arc with `q - 1` (`k = l`).
  have c4_eq : ∀ j < N, F ((5 * j + 4) • (s - r)) = F (4 • (s - r)) ∨
      F ((5 * j + 4) • (s - r)) = F ((l + 5) • (s - r)) := by
    set q := (l + 1) / 5 with hqdef
    have hl1 : 5 * q = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
    have hqpos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) dL) (by omega)
    have hqp : q + p = N := by omega
    have step4 : ∀ j < N, j ≠ q - 1 → j ≠ q →
        F ((5 * ((j + p) % N) + 4) • (s - r)) = F ((5 * j + 4) • (s - r)) := by
      intro j hj h1 h2
      have h := step (5 * j + 4) (by nlinarith) fun q' hq' e => by
        rcases (show q' = 0 ∨ q' = 5 by omega) with rfl | rfl <;> omega
      have e : (5 * j + 4 + (m - l)) % (m + 1) = 5 * ((j + p) % N) + 4 := by
        have hlt' := Nat.mod_lt (j + p) hNpos
        rw [show 5 * j + 4 + (m - l) = 5 * (j + p) + 4 by rw [← hpg]; ring]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 5 * (N * ((j + p) / N) + (j + p) % N) + 4 =
            (5 * ((j + p) % N) + 4) + (m + 1) * ((j + p) / N) by rw [← hNg]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
      rwa [e] at h
    -- Forward walk from any `j` along `j ↦ (j + p) % N` hits `q - 1` or `q`!
    -- Even better: show `F ((5 * j + 4) • d)` equals `F (4 • d)` or `F ((l + 5) • d)` by
    -- induction on the distance `t` to `q` in the rotation `j ↦ (j + p) % N`.
    have : NeZero N := ⟨by omega⟩
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
    let invB := (ZMod.unitOfCoprime p cop)⁻¹.val.val
    have hinvB_lt : invB < N := ZMod.val_lt _
    have hinvB : (invB * p) % N = 1 := by
      have hz : ((invB * p : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
        push_cast [invB]
        simp [ZMod.coe_unitOfCoprime]
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hz
      rw [Nat.mod_eq_of_lt (show 1 < N by omega)] at this
      exact this
    let g4 : ℕ → α := fun t => F ((5 * ((t * p) % N) + 4) • (s - r))
    have g4_step : ∀ t < N, (t * p) % N ≠ q - 1 → (t * p) % N ≠ q →
        g4 ((t + 1) % N) = g4 t := by
      intro t ht h1 h2
      dsimp only [g4]
      have e : ((t + 1) % N * p) % N = ((t * p) % N + p) % N := by
        rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
      rw [e]
      exact step4 ((t * p) % N) (Nat.mod_lt _ hNpos) h1 h2
    have g4_arc : ∀ a b, a ≤ b → b < N →
        (∀ t, a ≤ t → t < b → (t * p) % N ≠ q - 1 ∧ (t * p) % N ≠ q) → g4 b = g4 a := by
      intro a b hab hb h
      induction b with
      | zero => rw [Nat.le_zero.1 hab]
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · have hs' := g4_step b (by omega) (h b (by omega) (by omega)).1 (h b (by omega) (by omega)).2
          rw [Nat.mod_eq_of_lt hb] at hs'
          rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
    have injB : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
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
    have pos_q1 : ((N - 1 - invB) * p) % N = q - 1 := by
      have hinvB_pos : 0 < invB := by
        by_contra h; rw [show invB = 0 by omega, zero_mul, Nat.zero_mod] at hinvB; omega
      have h1 : ((N - 1 - invB) * p + invB * p) % N = q := by
        rw [show (N - 1 - invB) * p + invB * p = (N - 1) * p by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)], pos_q]
      have h2 : (((q - 1 : ℕ) : ZMod N) + 1) = (q : ZMod N) := by
        push_cast [Nat.cast_sub hqpos]; ring
      have e : (((N - 1 - invB) * p : ℕ) : ZMod N) = ((q - 1 : ℕ) : ZMod N) := by
        have z1 : (((N - 1 - invB) * p : ℕ) : ZMod N) + 1 = (q : ZMod N) := by
          have zi : ((invB * p : ℕ) : ZMod N) = 1 := by
            rw [← ZMod.natCast_mod, hinvB, Nat.cast_one]
          rw [← zi, ← Nat.cast_add, ← ZMod.natCast_mod, h1]
        exact add_right_cancel (z1.trans h2.symm)
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rwa [Nat.mod_eq_of_lt (show q - 1 < N by omega)] at h3
    have hinvB_pos : 0 < invB := by
      by_contra h; rw [show invB = 0 by omega, zero_mul, Nat.zero_mod] at hinvB; omega
    intro j hj
    let t := (j * invB) % N
    have ht : t < N := Nat.mod_lt _ hNpos
    have htp : (t * p) % N = j := by
      rw [Nat.mod_mul_mod, show j * invB * p = j * (invB * p) by ring, Nat.mul_mod,
        hinvB, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hj]
    have hg4_t : g4 t = F ((5 * j + 4) • (s - r)) := by dsimp only [g4]; rw [htp]
    rw [← hg4_t]
    rcases le_or_gt t (N - 1 - invB) with h | h
    · left
      have := g4_arc 0 t (Nat.zero_le _) ht fun u _ hu2 =>
        ⟨fun e => by have := injB u (by omega) (N - 1 - invB) (by omega) (e.trans pos_q1.symm); omega,
         fun e => by have := injB u (by omega) (N - 1) (by omega) (e.trans pos_q.symm); omega⟩
      simpa [g4] using this
    · right
      have := g4_arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
        ⟨fun e => by have := injB u (by omega) (N - 1 - invB) (by omega) (e.trans pos_q1.symm); omega,
         fun e => by have := injB u (by omega) (N - 1) (by omega) (e.trans pos_q.symm); omega⟩
      have hq_eq : g4 (N - 1) = F ((l + 5) • (s - r)) := by
        dsimp only [g4]; rw [pos_q]; congr 2; omega
      exact this.symm.trans hq_eq
  -- Bridges: `l + j ≡ j + 1 (mod 5)` for `0 ≤ j < 4`, and `l + 4 ≡ l + 5 (mod 5)`.
  have b_step : ∀ j < 4, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + 4) • (s - r)) = F ((l + 5) • (s - r)) := by
    have h1 := near_ (l + 5) (by omega) (by omega)
    rw [show l + 5 = (l + 4) + 1 by omega, r_s'] at h1
    exact (far_ (l + 4) le_rfl).symm.trans h1
  have hl_mod : (l + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd dL
  -- Chain: c0 —(b1)— c2 —(b3)— c4(4) —(arc_lo)— c4(l) —(b0)— c1 —(b2)— c3 —(b_last)— c4(l+5).
  have h4_l : F (4 • (s - r)) = F (l • (s - r)) := by
    have hl1 : 5 * ((l + 1) / 5) = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
    have hq_pos : 1 ≤ (l + 1) / 5 := Nat.div_pos (Nat.le_of_dvd (by omega) dL) (by omega)
    have hq_lt : (l + 1) / 5 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    -- `l` is in the same arc as `4`: proved directly by the same `g4_arc 0 (N - 1 - invB)`.
    have hqp : (l + 1) / 5 + p = N := by omega
    have : NeZero N := ⟨by omega⟩
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
    let invB := (ZMod.unitOfCoprime p cop)⁻¹.val.val
    have hinvB_lt : invB < N := ZMod.val_lt _
    have hinvB : (invB * p) % N = 1 := by
      have hz : ((invB * p : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
        push_cast [invB]
        simp [ZMod.coe_unitOfCoprime]
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hz
      rw [Nat.mod_eq_of_lt (show 1 < N by omega)] at this
      exact this
    have hinvB_pos : 0 < invB := by
      by_contra h; rw [show invB = 0 by omega, zero_mul, Nat.zero_mod] at hinvB; omega
    let g4 : ℕ → α := fun t => F ((5 * ((t * p) % N) + 4) • (s - r))
    have g4_arc : ∀ a b, a ≤ b → b < N →
        (∀ t, a ≤ t → t < b → (t * p) % N ≠ (l + 1) / 5 - 1 ∧ (t * p) % N ≠ (l + 1) / 5) →
        g4 b = g4 a := by
      intro a b hab hb h
      induction b with
      | zero => rw [Nat.le_zero.1 hab]
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · have hs' : g4 (b + 1) = g4 b := by
            dsimp only [g4]
            have e : ((b + 1) * p) % N = ((b * p) % N + p) % N := by
              rw [show (b + 1) * p = b * p + p by ring, Nat.mod_add_mod]
            rw [e]
            have hst := step (5 * ((b * p) % N) + 4) (by
              have := Nat.mod_lt (b * p) hNpos; nlinarith) fun q' hq' e' => by
              have h1 := (h b (by omega) (by omega)).1
              have h2 := (h b (by omega) (by omega)).2
              rcases (show q' = 0 ∨ q' = 5 by omega) with rfl | rfl <;> omega
            have e2 : (5 * ((b * p) % N) + 4 + (m - l)) % (m + 1) =
                5 * (((b * p) % N + p) % N) + 4 := by
              have hlt' := Nat.mod_lt ((b * p) % N + p) hNpos
              rw [show 5 * ((b * p) % N) + 4 + (m - l) = 5 * ((b * p) % N + p) + 4 by
                rw [← hpg]; ring]
              conv_lhs => rw [← Nat.div_add_mod ((b * p) % N + p) N]
              rw [show 5 * (N * (((b * p) % N + p) / N) + ((b * p) % N + p) % N) + 4 =
                  (5 * (((b * p) % N + p) % N) + 4) + (m + 1) * (((b * p) % N + p) / N) by
                    rw [← hNg]; ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
            rwa [e2] at hst
          rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
    have injB : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
      intro t₁ h1 t₂ h2 heq
      have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    have pos_q : ((N - 1) * p) % N = (l + 1) / 5 := by
      have h1 : (((N - 1) * p) + p : ℕ) % N = 0 := by
        rw [show (N - 1) * p + p = N * p by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)], Nat.mul_mod_right]
      have h2 : ((l + 1) / 5 + p : ℕ) % N = 0 := by rw [hqp, Nat.mod_self]
      have e : (((N - 1) * p : ℕ) : ZMod N) = (((l + 1) / 5 : ℕ) : ZMod N) := by
        have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
          rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
        have z2 : (((l + 1) / 5 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
          rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
        exact add_right_cancel (z1.trans z2.symm)
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rwa [Nat.mod_eq_of_lt hq_lt] at h3
    have pos_q1 : ((N - 1 - invB) * p) % N = (l + 1) / 5 - 1 := by
      have h1 : ((N - 1 - invB) * p + invB * p) % N = (l + 1) / 5 := by
        rw [show (N - 1 - invB) * p + invB * p = (N - 1) * p by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)], pos_q]
      have h2 : ((((l + 1) / 5 - 1 : ℕ) : ZMod N) + 1) = (((l + 1) / 5 : ℕ) : ZMod N) := by
        push_cast [Nat.cast_sub hq_pos]; ring
      have e : (((N - 1 - invB) * p : ℕ) : ZMod N) = (((l + 1) / 5 - 1 : ℕ) : ZMod N) := by
        have z1 : (((N - 1 - invB) * p : ℕ) : ZMod N) + 1 = (((l + 1) / 5 : ℕ) : ZMod N) := by
          have zi : ((invB * p : ℕ) : ZMod N) = 1 := by
            rw [← ZMod.natCast_mod, hinvB, Nat.cast_one]
          rw [← zi, ← Nat.cast_add, ← ZMod.natCast_mod, h1]
        exact add_right_cancel (z1.trans h2.symm)
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rwa [Nat.mod_eq_of_lt (show (l + 1) / 5 - 1 < N by omega)] at h3
    have := g4_arc 0 (N - 1 - invB) (Nat.zero_le _) (by omega) fun u _ hu2 =>
      ⟨fun e => by have := injB u (by omega) (N - 1 - invB) (by omega) (e.trans pos_q1.symm); omega,
       fun e => by have := injB u (by omega) (N - 1) (by omega) (e.trans pos_q.symm); omega⟩
    dsimp only [g4] at this
    rw [pos_q1, zero_mul, Nat.zero_mod, mul_zero, zero_add,
      show 5 * ((l + 1) / 5 - 1) + 4 = l by omega] at this
    exact this.symm
  have c0_c2 : F ((l + 1) • (s - r)) = F (2 • (s - r)) := b_step 1 (by omega)
  have c2_c4 : F (2 • (s - r)) = F (4 • (s - r)) := by
    rw [mod_eq 2 (l + 3) (by omega) (by omega) (by omega) (by omega), b_step 3 (by omega)]
  have c4_c1 : F (4 • (s - r)) = F (1 • (s - r)) := by
    rw [h4_l]; simpa using b_step 0 (by omega)
  have c1_c3 : F (1 • (s - r)) = F (3 • (s - r)) := by
    rw [mod_eq 1 (l + 2) (by omega) (by omega) (by omega) (by omega), b_step 2 (by omega)]
  have c3_c4h : F (3 • (s - r)) = F ((l + 5) • (s - r)) := by
    rw [mod_eq 3 (l + 4) (by omega) (by omega) (by omega) (by omega), b_last]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
      h | h | h | h | h
    · exact mod_eq k (l + 1) (by omega) (by omega) (by omega) (by omega)
    · rw [mod_eq k 1 (by omega) (by omega) (by omega) (by omega), ← c4_c1, ← c2_c4, ← c0_c2]
    · rw [mod_eq k 2 (by omega) (by omega) (by omega) (by omega), ← c0_c2]
    · rw [mod_eq k 3 (by omega) (by omega) (by omega) (by omega),
        ← c1_c3, ← c4_c1, ← c2_c4, ← c0_c2]
    · have hk4 : k = 5 * (k / 5) + 4 := by have := Nat.div_add_mod k 5; omega
      have hkd : k / 5 < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
      rw [hk4]
      rcases c4_eq (k / 5) hkd with h4 | h4
      · rw [h4, ← c2_c4, ← c0_c2]
      · rw [h4, ← c3_c4h, ← c1_c3, ← c4_c1, ← c2_c4, ← c0_c2]
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j ≤ l + 4
    · rw [far_ j h1, even_]
    · rw [← hr _ (by rw [C.mem_nearBlock_odd hK hj]; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = 4` consecutive squares. -/
theorem connectedBlue5K4 (st : Steps s r) (cop : Nat.Coprime (m - l) (m - 1))
    (g5 : Nat.gcd (m - l) (m + 1) = 5) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hN_lt : m - 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m - 1))
    (hK : l + 4 < m) :
    (taken s r (farBlock s r l 4) (nearBlock s r l 4)).Connected ∧
      (taken s r (farBlock s r l 4)ᶜ (nearBlock s r l 4)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constBlue5K4 _ cop inv hinv_lt hinv hN_lt h5inv hK (fun x hx => ?_)
      fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constBlue5K4 _ g5 hK (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **The first tour closes at `a` or `b`** after switching `K = 4` consecutive squares when
`gcd(m - l, m - 1) = 1`, `N < 3 * inv`, `5 * inv < 2 * N`, and `l + 4 < m`. -/
theorem no_sideBlue5K4 {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0)
    (cop : Nat.Coprime (m - l) (m - 1)) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hN_lt : m - 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m - 1))
    (hK : l + 4 < m)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l 4 → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearBlock (s : A ⧸ K) r l 4 → u (z + r) = u z) : False := by
  have hl := C.lt
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  have hNpos : 0 < N := by omega
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  -- Bridges at the 4 switched squares.
  have sq_s : ∀ j, 1 ≤ j → j ≤ 4 → u ((l + (j - 1)) • (s - r) + s) = u ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    rw [show l + j = (l + (j - 1)) + 1 by omega, r_s'] at h
    simpa [show l + (j - 1) + 1 = l + j by omega] using h
  have sq_r : ∀ j, 1 ≤ j → j ≤ 4 → u (j • (s - r)) = !u ((l + j) • (s - r) + s) := by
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
  have top_eq : u (5 • (s - r)) = u (4 • (s - r)) := by
    have e : 5 • (s - r) + spot a b κ = (l + 4) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 5 + l = l + 5 by omega, show l + 5 = (l + 4) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + 4) • (s - r) + s) = !u (4 • (s - r)) := by
      have := congrArg (!·) (sq_r 4 (by omega) le_rfl); simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    have hfar : ((k • (s - r) + r : A) : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l 4 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      change (k' + 1) • ((s : A ⧸ K) - r) + r ∈ farBlock (s : A ⧸ K) r l 4
      rw [r_s', C.mem_farBlock_odd hK (by omega)]
      intro j _ e'; omega
    rw [odd_, even_, hs _ hfar, hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 4 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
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
  have bj : ∀ j, 1 ≤ j → j < 4 → u (j • (s - r)) = !u ((l + j + 1) • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [h1, h2, show l + (j + 1) = l + j + 1 by omega]
  -- Parameterize `i = k - 1 ∈ 0..N-1` by `g t := u (((t * p) % N + 1) • (s - r))`.
  let g : ℕ → Bool := fun t => u (((t * p) % N + 1) • (s - r))
  have step : ∀ t < N, (∀ j, j ≤ 4 → (t * p) % N ≠ l - 1 + j) → g ((t + 1) % N) = !g t := by
    intro t ht havoid
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ hNpos
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le 4)
      have h1 := low (i + 1) (by omega) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]
      simpa [show i + 1 + m - l = i + p + 1 by omega] using h1
    · have hgt : l + 4 < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      have h1 := high (i + 1) hgt (by omega)
      rw [show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simpa [show i + 1 + 1 - l = i + 1 - l + 1 by omega] using h1
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ 4 → (t * p) % N ≠ l - 1 + j) →
      g b = (g a ^^ decide ((b - a) % 2 = 1)) := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hs' := step b (by omega) (h b (by omega) (by omega))
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
        cases g a <;> by_cases hp' : (b - a) % 2 = 1 <;>
          simp [hp', show (b + 1 - a) % 2 = 1 ↔ (b - a) % 2 ≠ 1 by omega]
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have : NeZero N := ⟨by omega⟩
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  have pos_l : ((N - 1) * p) % N = l - 1 := by
    have h1 : (((N - 1) * p) + p : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)], Nat.mul_mod_right]
    have h2 : ((l - 1) + p : ℕ) % N = 0 := by
      rw [show l - 1 + p = N by omega, Nat.mod_self]
    have : NeZero N := ⟨by omega⟩
    have e : (((N - 1) * p : ℕ) : ZMod N) = ((l - 1 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((l - 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((N - 1) * p) % N = (l - 1) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l - 1 < N by omega)] at h3
  have pos_j : ∀ j, 1 ≤ j → j ≤ 4 → (((N - 1 + j * inv) % N) * p) % N = l - 1 + j := by
    intro j hj1 hj2
    rw [Nat.mod_mul_mod, show (N - 1 + j * inv) * p = (N - 1) * p + j * (inv * p) by ring,
      Nat.add_mod, pos_l, Nat.mul_mod, hinv, mul_one,
      Nat.mod_eq_of_lt (show j < N by omega), Nat.mod_eq_of_lt (show j < N by omega),
      Nat.mod_eq_of_lt (show l - 1 + j < N by omega)]
  have pos_m : ∀ k, 1 ≤ k → k ≤ 5 → (((k - 1) * inv % N) * p) % N = k - 1 := by
    intro k hk1 hk2
    rw [Nat.mod_mul_mod, show (k - 1) * inv * p = (k - 1) * (inv * p) by ring,
      Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show k - 1 < N by omega),
      Nat.mod_eq_of_lt (show k - 1 < N by omega)]
  have t_l1 : (N - 1 + 1 * inv) % N = inv - 1 := by
    rw [show N - 1 + 1 * inv = (inv - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have t_l2 : (N - 1 + 2 * inv) % N = 2 * inv - 1 := by
    rw [show N - 1 + 2 * inv = (2 * inv - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have t_l3 : (N - 1 + 3 * inv) % N = 3 * inv - N - 1 := by
    rw [show N - 1 + 3 * inv = (3 * inv - N - 1) + N * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have t_l4 : (N - 1 + 4 * inv) % N = 4 * inv - N - 1 := by
    rw [show N - 1 + 4 * inv = (4 * inv - N - 1) + N * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have avoid : ∀ u < N, u ≠ 3 * inv - N - 1 → u ≠ inv - 1 → u ≠ 4 * inv - N - 1 →
      u ≠ 2 * inv - 1 → u ≠ N - 1 → ∀ j, j ≤ 4 → (u * p) % N ≠ l - 1 + j := by
    intro u hu h3 h1 h4 h2 h0' j hj e
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact h0' (inj u hu (N - 1) (by omega) (by simpa using e.trans pos_l.symm))
    · exact h1 (inj u hu (inv - 1) (by omega) (by rw [← t_l1]; exact e.trans (pos_j 1 (by omega) (by omega)).symm))
    · exact h2 (inj u hu (2 * inv - 1) (by omega) (by rw [← t_l2]; exact e.trans (pos_j 2 (by omega) (by omega)).symm))
    · exact h3 (inj u hu (3 * inv - N - 1) (by omega) (by rw [← t_l3]; exact e.trans (pos_j 3 (by omega) (by omega)).symm))
    · exact h4 (inj u hu (4 * inv - N - 1) (by omega) (by rw [← t_l4]; exact e.trans (pos_j 4 (by omega) (by omega)).symm))
  -- Lengths: `a4, a1, a3` all have even length `N - 1 - 2 * inv`; `a0, a2` both have `3 * inv - N - 1`.
  have a0 : g (3 * inv - N - 1) = (g 0 ^^ decide ((3 * inv - N - 1) % 2 = 1)) := by
    simpa using arc 0 (3 * inv - N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a1 : g (inv - 1) = g (3 * inv - N) := by
    have h := arc (3 * inv - N) (inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show (inv - 1 - (3 * inv - N)) % 2 = 0 by omega] at h; simpa using h
  have a2 : g (4 * inv - N - 1) = (g inv ^^ decide ((3 * inv - N - 1) % 2 = 1)) := by
    have h := arc inv (4 * inv - N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show 4 * inv - N - 1 - inv = 3 * inv - N - 1 by omega] at h
  have a3 : g (2 * inv - 1) = g (4 * inv - N) := by
    have h := arc (4 * inv - N) (2 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show (2 * inv - 1 - (4 * inv - N)) % 2 = 0 by omega] at h; simpa using h
  have a4 : g (N - 1) = g (2 * inv) := by
    have h := arc (2 * inv) (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show (N - 1 - 2 * inv) % 2 = 0 by omega] at h; simpa using h
  -- Five bridges: `b0` and `top` preserve `u`; `b1, b2, b3` flip `u`.
  have eb0 : g (N - 1) = g (inv - 1) := by
    dsimp only [g]
    rw [pos_l, show l - 1 + 1 = l by omega, ← t_l1, pos_j 1 (by omega) (by omega),
      show l - 1 + 1 + 1 = l + 1 by omega]
    exact b0
  have etop : g (4 * inv - N) = g (3 * inv - N) := by
    dsimp only [g]
    have h4m : (4 * inv - N) = 4 * inv % N := by
      conv_rhs => rw [show 4 * inv = (4 * inv - N) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h3m : (3 * inv - N) = 3 * inv % N := by
      conv_rhs => rw [show 3 * inv = (3 * inv - N) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h4m, h3m, show (4 * inv % N * p) % N = 4 by simpa using pos_m 5 (by omega) (by omega),
      show (3 * inv % N * p) % N = 3 by simpa using pos_m 4 (by omega) (by omega)]
    exact top_eq
  have eb1 : g 0 = !g (2 * inv - 1) := by
    dsimp only [g]
    rw [zero_mul, Nat.zero_mod, zero_add, ← t_l2, pos_j 2 (by omega) (by omega),
      show l - 1 + 2 + 1 = l + 1 + 1 by omega]
    simpa using bj 1 (by omega) (by omega)
  have eb2 : g inv = !g (3 * inv - N - 1) := by
    dsimp only [g]
    have h1m : (inv * p) % N = 1 := by simpa using hinv
    rw [h1m, ← t_l3, pos_j 3 (by omega) (by omega), show l - 1 + 3 + 1 = l + 2 + 1 by omega]
    simpa using bj 2 (by omega) (by omega)
  have eb3 : g (2 * inv) = !g (4 * inv - N - 1) := by
    dsimp only [g]
    have h2m : (2 * inv * p) % N = 2 := by
      rw [show 2 * inv * p = 2 * (inv * p) by ring, Nat.mul_mod, hinv, mul_one,
        Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (show 2 < N by omega)]
    rw [h2m, ← t_l4, pos_j 4 (by omega) (by omega), show l - 1 + 4 + 1 = l + 3 + 1 by omega]
    simpa using bj 3 (by omega) (by omega)
  have contr : g (2 * inv) = !g (2 * inv) := by
    calc g (2 * inv)
        = !g (4 * inv - N - 1) := eb3
      _ = !(g inv ^^ decide ((3 * inv - N - 1) % 2 = 1)) := by rw [a2]
      _ = !((!g (3 * inv - N - 1)) ^^ decide ((3 * inv - N - 1) % 2 = 1)) := by rw [eb2]
      _ = !((!(g 0 ^^ decide ((3 * inv - N - 1) % 2 = 1))) ^^
            decide ((3 * inv - N - 1) % 2 = 1)) := by rw [a0]
      _ = !((!((!g (2 * inv - 1)) ^^ decide ((3 * inv - N - 1) % 2 = 1))) ^^
            decide ((3 * inv - N - 1) % 2 = 1)) := by rw [eb1]
      _ = !g (2 * inv - 1) := by
          cases g (2 * inv - 1) <;> cases decide ((3 * inv - N - 1) % 2 = 1) <;> rfl
      _ = !g (4 * inv - N) := by rw [a3]
      _ = !g (3 * inv - N) := by rw [etop]
      _ = !g (inv - 1) := by rw [a1]
      _ = !g (N - 1) := by rw [eb0]
      _ = !g (2 * inv) := by rw [a4]
  cases h : g (2 * inv) <;> rw [h] at contr <;> cases contr

/-- **Two steps equal to their own opposite: corner walk with `gcd(m - l, m + 1) = 5` and
`K = 4`.**

When `gcd(m - l, m - 1) = 1`, `gcd(m - l, m + 1) = 5`, `m - 1 < 3 * inv`, `5 * inv < 2 * (m - 1)`
(where `inv * (m - l) ≡ 1 (mod m - 1)`), and `l + 4 < m`, switching the `K = 4` consecutive
squares `(l + 1) (s - r), …, (l + 4) (s - r)` splits the edges into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_corner_blue_five_k4 [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (cop : Nat.Coprime (m - l) (m - 1)) (g5 : Nat.gcd (m - l) (m + 1) = 5)
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hN_lt : m - 1 < 3 * inv) (h5inv : 5 * inv < 2 * (m - 1))
    (hK : l + 4 < m) :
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
        have hg_eq : 1 = m - 1 := by
          rw [hml] at cop
          exact (Nat.coprime_self _).1 cop |>.symm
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
  obtain ⟨con₁, con₂⟩ := C.connectedBlue5K4 st cop g5 inv hinv_lt hinv hN_lt h5inv hK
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
  exact no_sideBlue5K4 su C even cop inv hinv_lt hinv hN_lt h5inv hK hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
