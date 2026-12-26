module

public import MusicConjectures.Paths.FibreCornerRedGen

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = g ≡ 1, 3 (mod 6)`

Reuses `red_constRedGen` and `no_sideRedGen` directly from `FibreCornerRedGen.lean` to cover
**every** odd `g ≥ 3` with `g % 3 ≠ 2` (i.e. `g % 6 = 1 ∨ g % 6 = 3`), switching `K = g - 1`
consecutive squares `(l + 1) (s - r), …, (l + g - 1) (s - r)` when `g * inv < m + 1`:

- **`isHamiltonDecomposableInto_of_corner_red_gen_k1`**: together with
  `FibreCornerRedGenK.lean` (`g % 3 ≠ 1`, `K = g`, `(g + 1) * inv < m + 1`), this settles
  **every** odd `g ≥ 3` in the small-`inv` regime (`g = 3, 5, 7, 9, 11, 13, 15, …`).

Only the second (blue) colour needs a new proof (`blue_constRedGenK1`): it breaks the rotation of
`N = m + 1` places into `g + 1` arcs `a_0, …, a_g`, where the bridges shift indices by `+3`
(`br_shift`) and link `a_{g-1} ↔ a_1`, `a_g ↔ a_2`, and `a_{g-3} ↔ a_{g-2}`, connecting all three
residue chains mod `3` whenever `g % 3 ≠ 2`.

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

/-- The second colour is a single cycle on the quotient after switching `K = g - 1` consecutive
squares, for any odd `g ≥ 3` with `g % 3 ≠ 2`, `gcd(m - l, m + 1) = 1`, `g * inv < m + 1`, and
`l + (g - 1) < m`. -/
theorem blue_constRedGenK1 {α : Type*} (F : B → α) {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (hmod3 : g % 3 ≠ 2) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hginv : g * inv < m + 1) (hK : l + (g - 1) < m)
    (hs : ∀ x ∉ farBlock s r l (g - 1), F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l (g - 1), F (x + r) = F x) :
    ∀ x, F x = F ((l + 1) • (s - r)) := by
  set K := g - 1 with hKdef
  have hl := C.lt
  have h0 := C.pos
  set N := m + 1 with hN
  set p := m - l with hp
  have hKinv : (K + 1) * inv < N := by rwa [show K + 1 = g by omega]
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
    intro t ht havoid; dsimp only [f]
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
  have pos_cut : ∀ q t : ℕ, t < N → q ≤ K + 1 →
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
  have p_hi : ∀ q, 2 ≤ q → q ≤ K + 1 → (((q - 1) * inv - 1) * p) % N = l + q := fun q hq1 hq2 =>
    pos_cut q ((q - 1) * inv - 1) (by
      have := Nat.mul_le_mul_right inv (show q - 1 ≤ K + 1 by omega); omega) hq2 (by
      have : NeZero N := ⟨by omega⟩
      have hpos : 1 ≤ (q - 1) * inv := Nat.mul_pos (by omega) inv_pos
      rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one, sub_mul, one_mul, mul_assoc, ip_z,
        mul_one, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
      linear_combination -lp')
  have pos_q : ∀ q, 1 ≤ q → q ≤ K → ((q * inv) * p) % N = q := fun q _ hq2 => by
    have : NeZero N := ⟨by omega⟩
    have h := (ZMod.natCast_eq_natCast_iff' (q * inv * p) q N).1 (by
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, ip_z, mul_one])
    rwa [Nat.mod_eq_of_lt (show q < N by omega)] at h
  have avoid : ∀ u < N, u ≠ N - 1 - inv → u ≠ N - 1 →
      (∀ q, 1 ≤ q → q ≤ K → u ≠ q * inv - 1) →
      ∀ j, j ≤ K + 1 → (u * p) % N ≠ l + j := by
    intro u hu h0' h1' hqs j hj e
    match j with
    | 0 => exact h0' (inj u hu (N - 1 - inv) (by omega) (e.trans p0.symm))
    | 1 => exact h1' (inj u hu (N - 1) (by omega) (e.trans p1.symm))
    | j' + 2 =>
      have hlt_j : (j' + 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
      have hpos_j : 0 < (j' + 1) * inv := Nat.mul_pos (by omega) inv_pos
      exact hqs (j' + 1) (by omega) (by omega)
        (inj u hu ((j' + 1) * inv - 1) (by omega) (e.trans (p_hi (j' + 2) (by omega) hj).symm))
  -- Arc representatives `rep k` for `k ≤ K + 1 = g`.
  let rep : ℕ → ℕ := fun k =>
    if k < K then (k + 1) * inv - 1 else if k = K then N - 1 - inv else N - 1
  have arc_k : ∀ k, k < K → ∀ t, k * inv ≤ t → t ≤ (k + 1) * inv - 1 → f t = f (rep k) := by
    intro k hk t h1 h2
    have hlt_k : (k + 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
    have hgk : (k + 1) * inv + inv ≤ (K + 1) * inv := by
      have := Nat.mul_le_mul_right inv (show k + 2 ≤ K + 1 by omega)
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
  have arc_K : ∀ t, K * inv ≤ t → t ≤ N - 1 - inv → f t = f (rep K) := by
    intro t h1 h2
    have hrep : rep K = N - 1 - inv := by simp [rep]
    rw [hrep]
    exact (arc t (N - 1 - inv) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) fun q hq1 hq2 _ => by
        have := Nat.mul_le_mul_right inv hq2
        have : 0 < q * inv := Nat.mul_pos (by omega) inv_pos
        omega).symm
  have arc_K1 : ∀ t, N - inv ≤ t → t ≤ N - 1 → f t = f (rep (K + 1)) := by
    intro t h1 h2
    have hrep : rep (K + 1) = N - 1 := by simp [rep]
    rw [hrep]
    exact (arc t (N - 1) h2 (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) fun q hq1 hq2 _ => by
        have hq_le : q * inv ≤ K * inv := Nat.mul_le_mul_right inv hq2
        have hKinv' : K * inv + inv < N := by linarith [show (K + 1) * inv = K * inv + inv by ring]
        have : 0 < q * inv := Nat.mul_pos (by omega) inv_pos
        omega).symm
  -- Bridges:
  have b_step : ∀ j < K, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + K) • (s - r)) = F ((l + K + 1) • (s - r)) := by
    have h1 := near_ (l + K + 1) (by omega) (by omega)
    rw [r_s'] at h1
    rw [← h1, far_ (l + K) le_rfl]
  have br_0 : f (rep K) = f (rep 1) := by
    have hr1 : rep K = N - 1 - inv := by simp [rep]
    have h1 : f (N - 1 - inv) = f (1 * inv) := by
      dsimp only [f]; rw [p0, pos_q 1 le_rfl (by omega)]; simpa using b_step 0 (by omega)
    rw [hr1, h1]
    exact arc_k 1 (by omega) (1 * inv) le_rfl (by
      have : 1 * inv < 2 * inv := Nat.mul_lt_mul_of_pos_right (by omega) inv_pos; omega)
  have br_1 : f (rep (K + 1)) = f (rep 2) := by
    have hr1 : rep (K + 1) = N - 1 := by simp [rep]
    have h1 : f (N - 1) = f (2 * inv) := by
      dsimp only [f]; rw [p1, pos_q 2 (by omega) (by omega)]; simpa using b_step 1 (by omega)
    rw [hr1, h1]
    by_cases h2 : 2 < K
    · exact arc_k 2 h2 (2 * inv) le_rfl (by
        have : 2 * inv < 3 * inv := Nat.mul_lt_mul_of_pos_right (by omega) inv_pos; omega)
    · have hK2 : K = 2 := by omega
      have hKinv' : K * inv + inv < N := by linarith [show (K + 1) * inv = K * inv + inv by ring]
      rw [← hK2] at *; exact arc_K (K * inv) le_rfl (by omega)
  have br_shift : ∀ k, k + 3 ≤ K → f (rep k) = f (rep (k + 3)) := fun k hk => by
    have hrk : rep k = (k + 1) * inv - 1 := ite_eq_left (by omega)
    have h1 : f ((k + 1) * inv - 1) = f ((k + 3) * inv) := by
      dsimp only [f]
      have hp' : (((k + 1) * inv - 1) * p) % N = l + (k + 2) := by
        simpa using p_hi (k + 2) (by omega) (by omega)
      rw [hp', pos_q (k + 3) (by omega) hk]
      exact b_step (k + 2) (by omega)
    rw [hrk, h1]
    by_cases hlt' : k + 3 < K
    · exact arc_k (k + 3) hlt' ((k + 3) * inv) le_rfl (by
        have : (k + 3) * inv < (k + 3 + 1) * inv :=
          Nat.mul_lt_mul_of_pos_right (by omega) inv_pos; omega)
    · have heq : k + 3 = K := by omega
      have hKinv' : K * inv + inv < N := by linarith [show (K + 1) * inv = K * inv + inv by ring]
      rw [heq]; exact arc_K (K * inv) le_rfl (by omega)
  have br_last : f (rep (K - 2)) = f (rep (K - 1)) := by
    dsimp only [f]
    have h1 : rep (K - 2) = (K - 1) * inv - 1 := by
      rw [show rep (K - 2) = (K - 2 + 1) * inv - 1 from ite_eq_left (by omega),
        show K - 2 + 1 = K - 1 by omega]
    have h2 : rep (K - 1) = K * inv - 1 := by
      rw [show rep (K - 1) = (K - 1 + 1) * inv - 1 from ite_eq_left (by omega),
        show K - 1 + 1 = K by omega]
    rw [h1, h2]
    have hp1 : (((K - 1) * inv - 1) * p) % N = l + K := by
      simpa [show K - 1 + 1 = K by omega] using p_hi K (by omega) (by omega)
    have hp2 : ((K * inv - 1) * p) % N = l + (K + 1) := by
      simpa [show K + 1 - 1 = K by omega] using p_hi (K + 1) (by omega) le_rfl
    rw [hp1, hp2]; simpa [add_assoc] using b_last
  have chain_mod3 : ∀ k ≤ K, f (rep k) = f (rep (k % 3)) := by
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
  have h_all_rep : ∀ k ≤ K + 1, f (rep k) = f (rep 0) := by
    have h012 : f (rep 1) = f (rep 0) ∧ f (rep 2) = f (rep 0) := by
      rcases (show K % 3 = 2 ∨ K % 3 = 0 by omega) with hm | hm
      · -- `g % 3 = 0` ⇒ `K % 3 = 2`, `K - 2 ≡ 0`, `K - 1 ≡ 1` mod `3`.
        have h21 : f (rep 2) = f (rep 1) := by
          rw [← show f (rep K) = f (rep 2) by rw [chain_mod3 K le_rfl, hm]]; exact br_0
        have h10 : f (rep 1) = f (rep 0) := by
          rw [← show f (rep (K - 1)) = f (rep 1) by
              rw [chain_mod3 (K - 1) (by omega), show (K - 1) % 3 = 1 by omega],
            ← br_last, chain_mod3 (K - 2) (by omega), show (K - 2) % 3 = 0 by omega]
        exact ⟨h10, h21.trans h10⟩
      · -- `g % 3 = 1` ⇒ `K % 3 = 0`, `K - 2 ≡ 1`, `K - 1 ≡ 2` mod `3`.
        have h10 : f (rep 1) = f (rep 0) := by
          rw [← br_0, chain_mod3 K le_rfl, hm]
        have h21 : f (rep 2) = f (rep 1) := by
          rw [← show f (rep (K - 1)) = f (rep 2) by
              rw [chain_mod3 (K - 1) (by omega), show (K - 1) % 3 = 2 by omega],
            ← br_last, chain_mod3 (K - 2) (by omega), show (K - 2) % 3 = 1 by omega]
        exact ⟨h10, h21.trans h10⟩
    intro k hk
    rcases le_or_gt k K with hle' | hgt'
    · rw [chain_mod3 k hle']
      rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
      · rw [h]
      · rw [h]; exact h012.1
      · rw [h]; exact h012.2
    · rw [show k = K + 1 by omega, br_1]; exact h012.2
  have f_all : ∀ t < N, f t = f (rep 0) := fun t ht => by
    rcases lt_or_ge t (K * inv) with h1 | h1
    · set k := t / inv
      have hk : k < K := (Nat.div_lt_iff_lt_mul inv_pos).2 h1
      have hlo : k * inv ≤ t := Nat.div_mul_le_self t inv
      have hhi : t ≤ (k + 1) * inv - 1 := by
        have hlt_k : t < k * inv + inv := Nat.lt_div_mul_add (a := t) inv_pos
        rw [Nat.add_mul, one_mul]; omega
      exact (arc_k k hk t hlo hhi).trans (h_all_rep k (by omega))
    · rcases le_or_gt t (N - 1 - inv) with h2 | h2
      · exact (arc_K t h1 h2).trans (h_all_rep K (by omega))
      · exact (arc_K1 t (by omega) (by omega)).trans (h_all_rep (K + 1) le_rfl)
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
squares, for any odd `g ≥ 3` with `g % 3 ≠ 2`, `gcd(m - l, m - 1) = g`, `gcd(m - l, m + 1) = 1`,
`g * inv < m + 1`, and `l + (g - 1) < m`. -/
theorem connectedRedGenK1 {g : ℕ} (st : Steps s r) (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (hmod3 : g % 3 ≠ 2) (gM : Nat.gcd (m - l) (m - 1) = g) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hginv : g * inv < m + 1) (hK : l + (g - 1) < m) :
    (taken s r (farBlock s r l (g - 1)) (nearBlock s r l (g - 1))).Connected ∧
      (taken s r (farBlock s r l (g - 1))ᶜ (nearBlock s r l (g - 1))ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constRedGen _ hg hodd gM hK
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constRedGenK1 _ hg hodd hmod3 cop inv hinv_lt hinv hginv hK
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

/-- **A diagonal and one corner, for any odd `g ≥ 3` with `g % 3 ≠ 2`, `gcd(m - l, m - 1) = g`,
`gcd(m - l, m + 1) = 1`, `g * inv < m + 1`, and `l + (g - 1) < m`**: switching the `g - 1` adjacent
squares `(l + 1) (s - r), …, (l + g - 1) (s - r)` yields three Hamilton cycles, where
`inv * (m - l) ≡ 1 (mod m + 1)`. -/
theorem isHamiltonDecomposableInto_of_corner_red_gen_k1 {g : ℕ} [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 3 ≤ g) (hodd : g % 2 = 1) (hmod3 : g % 3 ≠ 2)
    (gM : Nat.gcd (m - l) (m - 1) = g) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hginv : g * inv < m + 1) (hK : l + (g - 1) < m) :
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
        have hinv_pos : 0 < inv := by
          by_contra h0; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
        have hinv_1 : inv = 1 := by
          by_contra hne
          have h2 : 2 ≤ inv := by omega
          have := Nat.mul_le_mul_left (m - 1) h2
          rw [← hg_eq] at this; omega
        rw [hinv_1, one_mul, hml, Nat.mod_eq_of_lt (show m - 1 < m + 1 by omega)] at hinv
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
  obtain ⟨con₁, con₂⟩ := C.connectedRedGenK1 st hg hodd hmod3 gM cop inv hinv_lt hinv hginv hK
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
