module

public import MusicConjectures.Paths.FibreCornerBlock
public import MusicConjectures.Paths.FibreCornerRedGenK

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = 3` and `K = 3`

Covers the remaining `(3, 1)` band where `N < 3 * d` and `2 * d < N` (with `N = m + 1`,
`inv * (m - l) ≡ 1 (mod N)`, `d = N - inv < inv`) by switching the `K = 3` consecutive squares
`(l + 1) (s - r), (l + 2) (s - r), (l + 3) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_red_three_k3`**: reuses `farBlock`, `nearBlock`, and
  `balanceBlock` from `FibreCornerBlock.lean`.

The first (red) colour splits `{1, …, m - 1}` into three residue classes mod `3`; classes `1` and
`2` each have one cut, while class `0` splits into two arcs `0a` (`4 … l`) and `0b` (`1 … l + 3`).
The bridges join them into the chain `0b — class 2 — 0a — class 1` (`red_constRedGenK`,
in `FibreCornerRedGenK.lean`). The second
(blue) colour breaks the rotation of `N = m + 1` places into five arcs linked in the single path
`a2 — a4 — a1 — a3 — a0` (`blue_constRed3K3`). Along class `0`, `0b` has length `inv_r - 1` and
`0a` has length `N_r - inv_r - 1`; the bridges force these two lengths to have the same parity,
contradicting that their sum `N_r - 2` is odd (`no_sideRedGenK`).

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
        rw [hi', r_s, C.mem_nearBlock_odd hK (by omega)]; omega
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
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := mul_mod_inj cop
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
    rw [r_s] at h1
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
    have hsurj : ∀ i < N, ∃ t < N, (t * p) % N = i := fun _ h => exists_mul_mod cop h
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
        rw [r_s] at h1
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
  constructor
  · exact connected_of_const st fun _ hs hr => ⟨_, C.red_constRedGenK _ le_rfl rfl gM hK hs hr⟩
  · exact connected_of_const st fun _ hs hr =>
      ⟨_, C.blue_constRed3K3 _ cop inv hinv_lt hinv hN_lt h2d hK hs hr⟩

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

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
  refine isHamiltonDecomposableInto_of_corner_sets ha hb six gen card index turn close pos lt ?_
    fun C st hκ oκ hω oω => ⟨_, _,
      C.balanceBlock hK,
      C.connectedRed3K3 st gM cop inv hinv_lt hinv hN_lt h2d hK,
      fun su => no_sideRedGenK su C even le_rfl rfl gM hK hκ oκ hω oω⟩
  rintro rfl
  rw [Nat.gcd_self] at gM
  omega

end FibreSwitches
