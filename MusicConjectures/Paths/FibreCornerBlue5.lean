module

public import MusicConjectures.Paths.FibreCornerBlock

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m + 1) = 5`

Extends `FibreCorner.lean` and `FibreCornerRed.lean` by switching the three adjacent squares at
`(l + 1) (s - r)`, `(l + 2) (s - r)`, and `(l + 3) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_blue_five`**: when `gcd(m - l, m - 1) = 1`,
  `gcd(m - l, m + 1) = 5`, and `3 * d < m - 1` (where `d = min(inv, m - 1 - inv)` and
  `inv = (m - l)⁻¹ mod (m - 1)`), the edges split into three Hamilton cycles.

Since `5 ∣ m - l` and `l + 1 < m`, we automatically have `l + 4 < m`. The first (red) colour is a
rotation of `m - 1` places with four cuts; the condition `3 * d < m - 1` links all four arcs into
a single tree via the three bridges (`red_constBlue5`). The second (blue) colour splits into five
residue classes mod `5` on `{0, …, m}`, merged into one cycle by the four bridges
`c4 — c1 — c3 — c2 — c0` (`blue_constSq3`). Tracking the flip parity of `u` along the four red
arcs yields `N - 1 - 3 d ≡ d - 1 (mod 2)`, contradicting that `N = m - 1` is odd (`no_sideBlue5`).

The method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B}

namespace Corner

variable {m l : ℕ} (C : Corner s r m l)

include C

variable {α : Type*} {F : B → α}

/-- The first colour after switching `(l + 1) d`, `(l + 2) d`, `(l + 3) d`, when
`gcd(m - l, m - 1) = 1` and `3 * d < m - 1`. -/
theorem red_constBlue5 (hlt4 : l + 4 < m) (cop : Nat.Coprime (m - l) (m - 1))
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hd : 3 * (m - 1 - inv) < m - 1)
    (hs : ∀ x ∈ farBlock s r l 3, F (x + s) = F x) (hr : ∀ x ∈ nearBlock s r l 3, F (x + r) = F x)
    (x : B) : F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have hlt2 : l + 2 < m := by omega
  have hlt3 : l + 3 < m := by omega
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  -- Bridges at the three switched squares.
  have sq1_s : F (l • (s - r) + s) = F ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r)) (Or.inr (Or.inl ⟨1, by omega, by omega, rfl⟩))
    rwa [r_s] at h
  have sq2_s : F ((l + 1) • (s - r) + s) = F ((l + 2) • (s - r)) := by
    have h := hr ((l + 2) • (s - r)) (Or.inr (Or.inl ⟨2, by omega, by omega, rfl⟩))
    rwa [r_s] at h
  have sq3_s : F ((l + 2) • (s - r) + s) = F ((l + 3) • (s - r)) := by
    have h := hr ((l + 3) • (s - r)) (Or.inr (Or.inl ⟨3, by omega, by omega, rfl⟩))
    rwa [r_s] at h
  have sq1_r : F (1 • (s - r)) = F ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s)
      (Or.inr (Or.inr ⟨1, by omega, by omega, rfl⟩))
    rwa [C.add_close, show l + 1 + m - l = 1 + m by omega, add_smul, C.full, add_zero] at h
  have sq2_r : F (2 • (s - r)) = F ((l + 2) • (s - r) + s) := by
    have h := hr ((l + 2) • (s - r) + s)
      (Or.inr (Or.inr ⟨2, by omega, by omega, rfl⟩))
    rwa [C.add_close, show l + 2 + m - l = 2 + m by omega, add_smul, C.full, add_zero] at h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    rw [h, sq1_s]
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    have hkr : k • (s - r) + r ∈ farBlock s r l 3 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s, C.mem_farBlock_odd hlt3 (by omega)]
      intro j _ e; omega
    rw [← C.add_close, add_right_comm, hs _ hkr,
      hr _ ((C.mem_nearBlock hlt3 (by omega)).2 ⟨h1, by omega⟩)]
  have high : ∀ k, l + 3 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hlt3 h2).2 fun _ _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)]
  -- Bridges on `k ∈ 1..m-1`: `l = l + 1`, `1 = l + 2`, `2 = l + 3`.
  have b0 : F (l • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1.symm
  have b1 : F (1 • (s - r)) = F ((l + 2) • (s - r)) := sq1_r.trans sq2_s
  have b2 : F (2 • (s - r)) = F ((l + 3) • (s - r)) := sq2_r.trans sq3_s
  -- Parameterize `i = k - 1 ∈ 0..N-1` by `g t := F (((t * p) % N + 1) • (s - r))`.
  let g : ℕ → α := fun t => F (((t * p) % N + 1) • (s - r))
  have step : ∀ t < N, (t * p) % N ≠ l - 1 → (t * p) % N ≠ l → (t * p) % N ≠ l + 1 →
      (t * p) % N ≠ l + 2 → g ((t + 1) % N) = g t := by
    intro t ht h1 h2 h3 h4
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ (by omega)
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h5 | h5
    · rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; congr 2; omega
    · rw [← high (i + 1) (by omega) (by omega),
        show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → (t * p) % N ≠ l - 1 ∧ (t * p) % N ≠ l ∧ (t * p) % N ≠ l + 1 ∧
        (t * p) % N ≠ l + 2) → g b = g a := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hs' := step b (by omega) (h b (by omega) (by omega)).1
          (h b (by omega) (by omega)).2.1 (h b (by omega) (by omega)).2.2.1
          (h b (by omega) (by omega)).2.2.2
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have inj : ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := by
    intro t₁ h1 t₂ h2 heq
    have hz : ((t₁ : ℕ) : ZMod N) * (p : ZMod N) = ((t₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have : NeZero N := ⟨by omega⟩
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact (ZMod.unitOfCoprime p cop).isUnit
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hunit.mul_right_cancel hz)
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  -- Exact positions of `l - 1, l, l + 1, l + 2` and `0, 1` (`k = 1, 2`):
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
  have pos_l1 : (((N - 1 + inv) % N) * p) % N = l := by
    rw [Nat.mod_mul_mod, show (N - 1 + inv) * p = (N - 1) * p + inv * p by ring,
      Nat.add_mod, pos_l, hinv, Nat.mod_eq_of_lt (show l - 1 + 1 < N by omega)]
    omega
  have pos_l2 : (((N - 1 + 2 * inv) % N) * p) % N = l + 1 := by
    rw [Nat.mod_mul_mod, show (N - 1 + 2 * inv) * p = (N - 1) * p + 2 * (inv * p) by ring,
      Nat.add_mod, pos_l, Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show 2 < N by omega),
      Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (show l - 1 + 2 < N by omega)]
    omega
  have pos_l3 : (((N - 1 + 3 * inv) % N) * p) % N = l + 2 := by
    rw [Nat.mod_mul_mod, show (N - 1 + 3 * inv) * p = (N - 1) * p + 3 * (inv * p) by ring,
      Nat.add_mod, pos_l, Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show 3 < N by omega),
      Nat.mod_eq_of_lt (show 3 < N by omega), Nat.mod_eq_of_lt (show l - 1 + 3 < N by omega)]
    omega
  have g_all : ∀ t < N, g t = g ((N - 1 + inv) % N) := by
    set d := N - inv
    have h3 : 3 * d < N := hd
    have hd_pos : 0 < d := by omega
    have t_l1 : (N - 1 + inv) % N = N - 1 - d := by
      rw [show N - 1 + inv = (N - 1 - d) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have t_l2 : (N - 1 + 2 * inv) % N = N - 1 - 2 * d := by
      rw [show N - 1 + 2 * inv = (N - 1 - 2 * d) + N * 2 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have t_l3 : (N - 1 + 3 * inv) % N = N - 1 - 3 * d := by
      rw [show N - 1 + 3 * inv = (N - 1 - 3 * d) + N * 3 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have avoid : ∀ u < N, u ≠ N - 1 - d → u ≠ N - 1 - 2 * d → u ≠ N - 1 - 3 * d → u ≠ N - 1 →
        (u * p) % N ≠ l - 1 ∧ (u * p) % N ≠ l ∧ (u * p) % N ≠ l + 1 ∧ (u * p) % N ≠ l + 2 :=
      fun u hu h1 h2 h3' h4 =>
        ⟨fun e => h4 (inj u hu (N - 1) (by omega) (e.trans pos_l.symm)),
         fun e => h1 (inj u hu (N - 1 - d) (by omega) (by rw [← t_l1]; exact e.trans pos_l1.symm)),
         fun e => h2 (inj u hu (N - 1 - 2 * d) (by omega) (by rw [← t_l2]; exact e.trans pos_l2.symm)),
         fun e => h3' (inj u hu (N - 1 - 3 * d) (by omega) (by rw [← t_l3]; exact e.trans pos_l3.symm))⟩
    have a0 : ∀ t < N - 3 * d, g t = g (N - 1 - 3 * d) := fun t ht =>
      (arc t (N - 1 - 3 * d) (by omega) (by omega) fun u hu1 hu2 =>
        avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    have a1 : ∀ t, N - 3 * d ≤ t → t < N - 2 * d → g t = g (N - 1 - 2 * d) := fun t h1 h2 =>
      (arc t (N - 1 - 2 * d) (by omega) (by omega) fun u hu1 hu2 =>
        avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    have a2 : ∀ t, N - 2 * d ≤ t → t < N - d → g t = g (N - 1 - d) := fun t h1 h2 =>
      (arc t (N - 1 - d) (by omega) (by omega) fun u hu1 hu2 =>
        avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    have a3 : ∀ t, N - d ≤ t → t < N → g t = g (N - 1) := fun t h1 h2 =>
      (arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
        avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    have e32 : g (N - 1) = g (N - 1 - d) := by
      dsimp only [g]
      rw [pos_l, show l - 1 + 1 = l by omega,
        show (N - 1 - d) * p % N = l by rw [← t_l1, pos_l1]]
      exact b0
    have e01 : g 0 = g (N - 1 - 2 * d) := by
      dsimp only [g]
      rw [zero_mul, Nat.zero_mod, zero_add,
        show (N - 1 - 2 * d) * p % N = l + 1 by rw [← t_l2, pos_l2]]
      exact b1
    have e30 : g inv = g (N - 1 - 3 * d) := by
      dsimp only [g]
      rw [hinv, show (N - 1 - 3 * d) * p % N = l + 2 by rw [← t_l3, pos_l3]]
      exact b2
    have h0_0 : g 0 = g (N - 1 - 3 * d) := a0 0 (by omega)
    have h3_inv : g inv = g (N - 1) := a3 inv (by omega) hinv_lt
    intro t ht
    rw [t_l1]
    rcases lt_or_ge t (N - 3 * d) with h | h
    · rw [a0 t h, ← e30, h3_inv, e32]
    · rcases lt_or_ge t (N - 2 * d) with h2 | h2
      · rw [a1 t h h2, ← e01, h0_0, ← e30, h3_inv, e32]
      · rcases lt_or_ge t (N - d) with h3' | h3'
        · exact a2 t h2 h3'
        · rw [a3 t h3' ht, e32]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_smul, zero_eq]
    · let t := ((k - 1) * inv) % N
      have ht : t < N := Nat.mod_lt _ (by omega)
      have htp : (t * p) % N = k - 1 := by
        rw [Nat.mod_mul_mod, show (k - 1) * inv * p = (k - 1) * (inv * p) by ring, Nat.mul_mod,
          hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have h' := g_all t ht
      dsimp only [g] at h'
      rw [htp, show k - 1 + 1 = k by omega, pos_l1] at h'
      exact h'
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, sq1_s, even_]
    · by_cases h2 : j = l + 1
      · rw [h2, sq2_s, even_]
      · by_cases h3 : j = l + 2
        · rw [h3, sq3_s, even_]
        · have h4 : j • (s - r) + s + s = (j + 1 + m - l) • (s - r) := by
            rw [← C.add_close, succ_nsmul]; abel
          rw [← hs _ ((C.mem_farBlock_odd hlt3 hj).2 fun _ _ => by omega), h4, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `(l + 1) d`, `(l + 2) d`,
`(l + 3) d`. -/
theorem connectedBlue5 (st : Steps s r) (hlt4 : l + 4 < m) (cop : Nat.Coprime (m - l) (m - 1))
    (g5 : Nat.gcd (m - l) (m + 1) = 5) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1) (hd : 3 * (m - 1 - inv) < m - 1) :
    (taken s r (farBlock s r l 3) (nearBlock s r l 3)).Connected ∧
      (taken s r (farBlock s r l 3)ᶜ (nearBlock s r l 3)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constBlue5 hlt4 cop inv hinv_lt hinv hd (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constBlock (g := 5) (by omega) rfl g5 (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **The first tour closes at `a` or `b`** after switching `(l + 1) d`, `(l + 2) d`, `(l + 3) d`:
flip parity along the four red arcs yields `N - 1 - 3 d ≡ d - 1 (mod 2)`, contradicting `m % 2 = 0`. -/
theorem no_sideBlue5 {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0) (hlt4 : l + 4 < m)
    (cop : Nat.Coprime (m - l) (m - 1)) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1) (hd : 3 * (m - 1 - inv) < m - 1)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l 3 → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearBlock (s : A ⧸ K) r l 3 → u (z + r) = u z) : False := by
  have hl := C.lt
  have hlt2 : l + 2 < m := by omega
  have hlt3 : l + 3 < m := by omega
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  -- Bridges at the three switched squares.
  have sq1_s : u (l • (s - r) + s) = u ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r)) (Or.inr (Or.inl ⟨1, by omega, by omega, rfl⟩))
    rwa [r_s] at h
  have sq2_s : u ((l + 1) • (s - r) + s) = u ((l + 2) • (s - r)) := by
    have h := hr ((l + 2) • (s - r)) (Or.inr (Or.inl ⟨2, by omega, by omega, rfl⟩))
    rwa [r_s] at h
  have sq3_s : u ((l + 2) • (s - r) + s) = u ((l + 3) • (s - r)) := by
    have h := hr ((l + 3) • (s - r)) (Or.inr (Or.inl ⟨3, by omega, by omega, rfl⟩))
    rwa [r_s] at h
  have sq1_r : u (1 • (s - r)) = !u ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s)
      (Or.inr (Or.inr ⟨1, by omega, by omega, rfl⟩))
    have e : (l + 1) • (s - r) + s + r = 1 • (s - r) + spot a b κ := by
      rw [← hκ, succ_nsmul, one_smul]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have sq2_r : u (2 • (s - r)) = !u ((l + 2) • (s - r) + s) := by
    have h := hr ((l + 2) • (s - r) + s)
      (Or.inr (Or.inr ⟨2, by omega, by omega, rfl⟩))
    have e : (l + 2) • (s - r) + s + r = 2 • (s - r) + spot a b κ := by
      rw [← hκ, show l + 2 = (l + 1) + 1 by omega, succ_nsmul, succ_nsmul,
        show (2 : ℕ) • (s - r) = (s - r) + (s - r) by rw [two_nsmul]]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have sq3_r : u (3 • (s - r)) = !u ((l + 3) • (s - r) + s) := by
    have h := hr ((l + 3) • (s - r) + s)
      (Or.inr (Or.inr ⟨3, by omega, by omega, rfl⟩))
    have e : (l + 3) • (s - r) + s + r = 3 • (s - r) + spot a b κ := by
      rw [← hκ, show l + 3 = (l + 2) + 1 by omega, succ_nsmul, succ_nsmul, succ_nsmul,
        show (3 : ℕ) • (s - r) = (s - r) + (s - r) + (s - r) by
          rw [show (3 : ℕ) = 2 + 1 by omega, add_nsmul, two_nsmul, one_smul]]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have zero_eq : u 0 = !u ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel] at h
    have hneg : u (l • (s - r) + s) = !u (-r) := by
      have := congrArg u (show l • (s - r) + s = (-r) + spot a b κ by rw [← hκ]; abel)
      rwa [odd_] at this
    rw [h, ← sq1_s, hneg, Bool.not_not]
  have four_eq : u (4 • (s - r)) = u (3 • (s - r)) := by
    have e : 4 • (s - r) + spot a b κ = (l + 3) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 4 + l = l + 4 by omega, show l + 4 = (l + 3) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + 3) • (s - r) + s) = !u (3 • (s - r)) := by
      have := congrArg (!·) sq3_r; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hlt3 hlt3).2 fun _ _ => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this
  have hlow_r : ∀ k, 1 ≤ k → k ≤ l →
      ((k • (s - r) + r : A) : A ⧸ K) ∈ farBlock (s : A ⧸ K) r l 3 := by
    intro k h1 h2
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
    change ((k' + 1) • ((s : A ⧸ K) - r) + r) ∈ farBlock (s : A ⧸ K) r l 3
    rw [r_s, C.mem_farBlock_odd hlt3 (by omega)]
    intro j _ e; omega
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ (hlow_r k h1 h2), hr _ ((C.mem_nearBlock hlt3 (by omega)).2 ⟨h1, by omega⟩)]
      at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 3 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    rw [odd_, hs _ ((C.mem_farBlock_odd hlt3 h2).2 fun _ _ => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)] at h3
    rw [← h3, Bool.not_not]
  have b0 : u (l • (s - r)) = u ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, hω] at h1
    have h1' : u (0 + spot a b ω) = !u (l • (s - r)) := by rwa [zero_add]
    rw [even_] at h1'
    rw [h1'] at zero_eq; have := congrArg (!·) zero_eq; simpa using this
  have b1 : u ((l + 2) • (s - r)) = !u (1 • (s - r)) := by
    rw [← sq2_s]; have := congrArg (!·) sq1_r; simpa using this.symm
  have b2 : u ((l + 3) • (s - r)) = !u (2 • (s - r)) := by
    rw [← sq3_s]; have := congrArg (!·) sq2_r; simpa using this.symm
  let g : ℕ → Bool := fun t => u (((t * p) % N + 1) • (s - r))
  have step : ∀ t < N, (t * p) % N ≠ l - 1 → (t * p) % N ≠ l → (t * p) % N ≠ l + 1 →
      (t * p) % N ≠ l + 2 → g ((t + 1) % N) = !g t := by
    intro t ht h1 h2 h3 h4
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ (by omega)
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h5 | h5
    · rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; congr 3; omega
    · rw [← high (i + 1) (by omega) (by omega),
        show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
  have flip_arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → (t * p) % N ≠ l - 1 ∧ (t * p) % N ≠ l ∧ (t * p) % N ≠ l + 1 ∧
        (t * p) % N ≠ l + 2) → g b = (g a ^^ decide ((b - a) % 2 = 1)) := by
    intro a b hab hb h
    induction b with
    | zero => rw [Nat.le_zero.1 hab]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hs' := step b (by omega) (h b (by omega) (by omega)).1
          (h b (by omega) (by omega)).2.1 (h b (by omega) (by omega)).2.2.1
          (h b (by omega) (by omega)).2.2.2
        rw [Nat.mod_eq_of_lt hb] at hs'
        rw [hs', ih (by omega) (by omega) fun t h1 h2 => h t h1 (by omega)]
        rcases Nat.mod_two_eq_zero_or_one (b - a) with h1 | h1
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases g a <;> rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases g a <;> rfl
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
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
    have h2 : ((l - 1) + p : ℕ) % N = 0 := by rw [show l - 1 + p = N by omega, Nat.mod_self]
    have : NeZero N := ⟨by omega⟩
    have e : (((N - 1) * p : ℕ) : ZMod N) = ((l - 1 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((l - 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((N - 1) * p) % N = (l - 1) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l - 1 < N by omega)] at h3
  have pos_l1 : (((N - 1 + inv) % N) * p) % N = l := by
    rw [Nat.mod_mul_mod, show (N - 1 + inv) * p = (N - 1) * p + inv * p by ring,
      Nat.add_mod, pos_l, hinv, Nat.mod_eq_of_lt (show l - 1 + 1 < N by omega)]
    omega
  have pos_l2 : (((N - 1 + 2 * inv) % N) * p) % N = l + 1 := by
    rw [Nat.mod_mul_mod, show (N - 1 + 2 * inv) * p = (N - 1) * p + 2 * (inv * p) by ring,
      Nat.add_mod, pos_l, Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show 2 < N by omega),
      Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (show l - 1 + 2 < N by omega)]
    omega
  have pos_l3 : (((N - 1 + 3 * inv) % N) * p) % N = l + 2 := by
    rw [Nat.mod_mul_mod, show (N - 1 + 3 * inv) * p = (N - 1) * p + 3 * (inv * p) by ring,
      Nat.add_mod, pos_l, Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show 3 < N by omega),
      Nat.mod_eq_of_lt (show 3 < N by omega), Nat.mod_eq_of_lt (show l - 1 + 3 < N by omega)]
    omega
  have pos_2 : ((2 * inv) % N * p) % N = 2 := by
    rw [Nat.mod_mul_mod, show 2 * inv * p = 2 * (inv * p) by ring, Nat.mul_mod, hinv, mul_one,
      Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (show 2 < N by omega)]
  have pos_3 : ((3 * inv) % N * p) % N = 3 := by
    rw [Nat.mod_mul_mod, show 3 * inv * p = 3 * (inv * p) by ring, Nat.mul_mod, hinv, mul_one,
      Nat.mod_eq_of_lt (show 3 < N by omega), Nat.mod_eq_of_lt (show 3 < N by omega)]
  have g_bool : ∀ x y : Bool, ∀ c₁ c₂ : Bool, x = (y ^^ c₁) → x = (y ^^ c₂) → c₁ = c₂ := by
    intro x y c₁ c₂ h1 h2; rw [h1] at h2; cases y <;> cases c₁ <;> cases c₂ <;> simp at h2 ⊢
  set d := N - inv
  have h3 : 3 * d < N := hd
  have hd_pos : 0 < d := by omega
  have t_l1 : (N - 1 + inv) % N = N - 1 - d := by
    rw [show N - 1 + inv = (N - 1 - d) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have t_l2 : (N - 1 + 2 * inv) % N = N - 1 - 2 * d := by
    rw [show N - 1 + 2 * inv = (N - 1 - 2 * d) + N * 2 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have t_l3 : (N - 1 + 3 * inv) % N = N - 1 - 3 * d := by
    rw [show N - 1 + 3 * inv = (N - 1 - 3 * d) + N * 3 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have avoid : ∀ u < N, u ≠ N - 1 - d → u ≠ N - 1 - 2 * d → u ≠ N - 1 - 3 * d → u ≠ N - 1 →
      (u * p) % N ≠ l - 1 ∧ (u * p) % N ≠ l ∧ (u * p) % N ≠ l + 1 ∧ (u * p) % N ≠ l + 2 :=
    fun u hu h1 h2 h3' h4 =>
      ⟨fun e => h4 (inj u hu (N - 1) (by omega) (e.trans pos_l.symm)),
       fun e => h1 (inj u hu (N - 1 - d) (by omega) (by rw [← t_l1]; exact e.trans pos_l1.symm)),
       fun e => h2 (inj u hu (N - 1 - 2 * d) (by omega) (by rw [← t_l2]; exact e.trans pos_l2.symm)),
       fun e => h3' (inj u hu (N - 1 - 3 * d) (by omega) (by rw [← t_l3]; exact e.trans pos_l3.symm))⟩
  have f0 := flip_arc 0 (N - 1 - 3 * d) (by omega) (by omega) fun u hu1 hu2 =>
    avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
  have f1 := flip_arc (N - 3 * d) (N - 1 - 2 * d) (by omega) (by omega) fun u hu1 hu2 =>
    avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
  have f2 := flip_arc (N - 2 * d) (N - 1 - d) (by omega) (by omega) fun u hu1 hu2 =>
    avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
  have f3 := flip_arc (N - d) (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
    avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show N - 1 - 3 * d - 0 = N - 1 - 3 * d by omega] at f0
  rw [show N - 1 - 2 * d - (N - 3 * d) = d - 1 by omega] at f1
  rw [show N - 1 - d - (N - 2 * d) = d - 1 by omega] at f2
  rw [show N - 1 - (N - d) = d - 1 by omega] at f3
  have e32 : g (N - 1) = g (N - 1 - d) := by
    dsimp only [g]
    rw [pos_l, show l - 1 + 1 = l by omega,
      show (N - 1 - d) * p % N = l by rw [← t_l1, pos_l1]]
    exact b0
  have e01 : g (N - 1 - 2 * d) = (!g 0) := by
    dsimp only [g]
    rw [zero_mul, Nat.zero_mod, zero_add,
      show (N - 1 - 2 * d) * p % N = l + 1 by rw [← t_l2, pos_l2]]
    exact b1
  have e30 : g (N - 1 - 3 * d) = (!g (N - d)) := by
    dsimp only [g]
    rw [show N - d = inv by omega, hinv,
      show (N - 1 - 3 * d) * p % N = l + 2 by rw [← t_l3, pos_l3]]
    exact b2
  have e12 : g (N - 3 * d) = g (N - 2 * d) := by
    dsimp only [g]
    have h2m : (2 * inv) % N = N - 2 * d := by
      rw [show 2 * inv = (N - 2 * d) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have h3m : (3 * inv) % N = N - 3 * d := by
      rw [show 3 * inv = (N - 3 * d) + N * 2 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [show (N - 2 * d) * p % N = 2 by rw [← h2m, pos_2],
      show (N - 3 * d) * p % N = 3 by rw [← h3m, pos_3]]
    exact four_eq
  have h2_eq : g (N - 2 * d) = g (N - d) := by
    have ha : g (N - 1 - d) = (g (N - d) ^^ decide ((d - 1) % 2 = 1)) := e32.symm.trans f3
    rw [ha] at f2
    generalize g (N - 2 * d) = b2 at f2 ⊢; generalize g (N - d) = bd at f2 ⊢
    generalize decide ((d - 1) % 2 = 1) = bc at f2 ⊢
    cases b2 <;> cases bd <;> cases bc <;> simp at f2 ⊢
  have h_d : (!g 0) = (g (N - d) ^^ decide ((d - 1) % 2 = 1)) := by
    rwa [e01, e12, h2_eq] at f1
  have h_eq1 : (!g (N - d)) = (g 0 ^^ decide ((N - 1 - 3 * d) % 2 = 1)) := e30.symm.trans f0
  have h_eq2 : (!g (N - d)) = (g 0 ^^ decide ((d - 1) % 2 = 1)) := by
    generalize g 0 = b0 at h_d ⊢; generalize g (N - d) = bd at h_d ⊢
    generalize decide ((d - 1) % 2 = 1) = bc at h_d ⊢
    cases b0 <;> cases bd <;> cases bc <;> simp at h_d ⊢
  have hc := g_bool _ _ _ _ h_eq1 h_eq2
  have : (N - 1 - 3 * d) % 2 = (d - 1) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (N - 1 - 3 * d) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (d - 1) with h2 | h2 <;> simp [h1, h2] at hc ⊢
  omega

/-- **A diagonal and one corner, with `gcd(m - l, m + 1) = 5`**: switching the three adjacent
squares at `(l + 1) (s - r)`, `(l + 2) (s - r)`, and `(l + 3) (s - r)` merges the five blue cycles
and keeps the red cycle whole whenever `3 * min inv (m - 1 - inv) < m - 1`, where
`inv * (m - l) ≡ 1 (mod m - 1)`. -/
theorem isHamiltonDecomposableInto_of_corner_blue_five [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (cop : Nat.Coprime (m - l) (m - 1)) (g5 : Nat.gcd (m - l) (m + 1) = 5)
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hd : 3 * min inv (m - 1 - inv) < m - 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have hle := Nat.le_of_dvd (by omega) (g5 ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hlt4 : l + 4 < m := by omega
  by_cases h : 3 * inv < m - 1
  · exact isHamiltonDecomposableInto_of_corner_blue_odd ha hb six gen card even index turn close pos
      lt (by omega) rfl cop g5 inv hinv_lt hinv h
  have hd' : 3 * (m - 1 - inv) < m - 1 := by omega
  refine isHamiltonDecomposableInto_of_corner_sets ha hb six gen card index turn close pos lt
    ?_ fun C st hκ oκ hω oω => ⟨_, _, C.balanceBlock (by omega),
      C.connectedBlue5 st hlt4 cop g5 inv hinv_lt hinv hd',
      fun su => no_sideBlue5 su C even hlt4 cop inv hinv_lt hinv hd' hκ oκ hω oω⟩
  rintro rfl
  have := (Nat.coprime_self _).1 cop
  omega

end FibreSwitches
