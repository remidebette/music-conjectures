module

public import MusicConjectures.Paths.FibreCornerRed

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m + 1) = 5`

Extends `FibreCorner.lean` and `FibreCornerRed.lean` by switching the three adjacent squares at
`(l + 1) (s - r)`, `(l + 2) (s - r)`, and `(l + 3) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_blue_five`**: when `gcd(m - l, m - 1) = 1`,
  `gcd(m - l, m + 1) = 5`, and `3 * d < m - 1` (where `d = min(inv, m - 1 - inv)` and
  `inv = (m - l)⁻¹ mod (m - 1)`), the edges split into three Hamilton cycles.

Since `5 ∣ m - l` and `l + 1 < m`, we automatically have `l + 4 < m`. The first (red) colour is a
rotation of `m - 1` places with four cuts; the condition `3 * d < m - 1` links all four arcs into
a single tree via the three bridges (`red_constSq3`). The second (blue) colour splits into five
residue classes mod `5` on `{0, …, m}`, merged into one cycle by the four bridges
`c4 — c1 — c3 — c2 — c0` (`blue_constSq3`). Tracking the flip parity of `u` along the four red
arcs yields `N - 1 - 3 d ≡ d - 1 (mod 2)`, contradicting that `N = m - 1` is odd (`no_sideSq3`).

The method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B}

/-! ### Switching the three squares at `(l + 1) d`, `(l + 2) d`, and `(l + 3) d` -/

/-- Where the first colour takes the step `s`, after switching `(l + 1) d`, `(l + 2) d`,
`(l + 3) d`. -/
def farSq3 (s r : B) (l : ℕ) : Set B :=
  farSq2 s r l \ {(l + 3) • (s - r), (l + 2) • (s - r) + s}

/-- Where the first colour takes the step `r`, after switching `(l + 1) d`, `(l + 2) d`,
`(l + 3) d`. -/
def nearSq3 (s r : B) (l : ℕ) : Set B :=
  nearSq2 s r l ∪ {(l + 3) • (s - r), (l + 3) • (s - r) + s}

theorem mem_farSq3_iff {l : ℕ} {x : B} :
    x ∈ farSq3 s r l ↔ x ∈ farSq2 s r l ∧ x ≠ (l + 3) • (s - r) ∧ x ≠ (l + 2) • (s - r) + s := by
  simp [farSq3]

theorem mem_nearSq3_iff {l : ℕ} {x : B} :
    x ∈ nearSq3 s r l ↔ x ∈ nearSq2 s r l ∨ x = (l + 3) • (s - r) ∨ x = (l + 3) • (s - r) + s := by
  simp [nearSq3]; tauto

namespace Corner

variable {m l : ℕ} (C : Corner s r m l)

include C

theorem mem_farSq3 (hlt3 : l + 3 < m) {j : ℕ} (hj : j < m) :
    j • (s - r) ∈ farSq3 s r l ↔ l + 3 < j := by
  rw [mem_farSq3_iff, C.mem_farSq2 hj]
  refine ⟨fun ⟨h1, h2, _⟩ => ?_, fun h1 => ⟨by omega, ?_, C.odd' (l + 2) j⟩⟩
  · by_contra h4
    exact h2 (by rw [show j = l + 3 by omega])
  · intro h2; have := C.inj hj hlt3 h2; omega

theorem mem_farSq3_odd (hlt3 : l + 3 < m) {j : ℕ} (hj : j < m) :
    j • (s - r) + s ∈ farSq3 s r l ↔ j ≠ l ∧ j ≠ l + 1 ∧ j ≠ l + 2 := by
  have hl := C.lt
  have hlt2 : l + 2 < m := by omega
  rw [mem_farSq3_iff, C.mem_farSq2_odd hj]
  refine ⟨fun ⟨⟨h1, h2⟩, _, h4⟩ => ⟨h1, h2, fun h => h4 (by rw [h])⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, (C.odd' j (l + 3)).symm, fun h4 => h3 ?_⟩⟩
  exact C.inj hj hlt2 (add_right_cancel h4)

theorem mem_nearSq3 (hlt3 : l + 3 < m) {j : ℕ} (hj : j < m) :
    j • (s - r) ∈ nearSq3 s r l ↔ 1 ≤ j ∧ j ≤ l + 3 := by
  have hlt2 : l + 2 < m := by omega
  rw [mem_nearSq3_iff, C.mem_nearSq2 hlt2 hj]
  constructor
  · rintro (h | h | h)
    · exact ⟨h.1, by omega⟩
    · have := C.inj hj hlt3 h; omega
    · exact absurd h (C.odd' (l + 3) j)
  · intro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | h3
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨h1, by omega⟩

theorem mem_nearSq3_odd (hlt3 : l + 3 < m) {j : ℕ} (hj : j < m) :
    j • (s - r) + s ∈ nearSq3 s r l ↔ j = l ∨ j = l + 1 ∨ j = l + 2 ∨ j = l + 3 := by
  have hlt2 : l + 2 < m := by omega
  rw [mem_nearSq3_iff, C.mem_nearSq2_odd hlt2 hj]
  constructor
  · rintro (h | h | h)
    · tauto
    · exact absurd h.symm (C.odd' j (l + 3))
    · have := C.inj hj hlt3 (add_right_cancel h); omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr rfl)

open Classical in
/-- Two edges of each colour at each place, after switching `(l + 1) d`, `(l + 2) d`, `(l + 3) d`. -/
theorem balanceSq3 (hlt3 : l + 3 < m) : Balanced s r (farSq3 s r l) (nearSq3 s r l) := by
  have hl := C.lt
  have hlt2 : l + 2 < m := by omega
  have h0 := C.pos
  have hbal := C.balanceSq2 hlt2
  intro x
  have h := hbal x
  have f1 : (l + 3) • (s - r) ∈ farSq2 s r l := (C.mem_farSq2 hlt3).2 (by omega)
  have f2 : (l + 2) • (s - r) + s ∈ farSq2 s r l := (C.mem_farSq2_odd hlt2).2 ⟨by omega, by omega⟩
  have n1 : (l + 3) • (s - r) ∉ nearSq2 s r l := by rw [C.mem_nearSq2 hlt2 hlt3]; omega
  have n2 : (l + 3) • (s - r) + s ∉ nearSq2 s r l := by rw [C.mem_nearSq2_odd hlt2 hlt3]; omega
  have sub1 : (l + 3) • (s - r) + s - s = (l + 3) • (s - r) := add_sub_cancel_right _ _
  have sub2 : (l + 2) • (s - r) + s + s - s = (l + 2) • (s - r) + s := add_sub_cancel_right _ _
  have sub3 : (l + 3) • (s - r) + r = (l + 2) • (s - r) + s := r_s' (l + 2)
  have sub4 : (l + 3) • (s - r) + s + r - r = (l + 3) • (s - r) + s := add_sub_cancel_right _ _
  have eq_corner : (l + 3) • (s - r) + s + r = 3 • (s - r) := by
    rw [C.add_close, show l + 3 + m - l = 3 + m by omega, add_smul, C.full, add_zero]
  have eq_other : (l + 2) • (s - r) + s + s = 3 • (s - r) := by
    rw [C.s_s (by omega), show l + 2 + 1 - l = 3 by omega]
  have dU : (if x ∈ farSq3 s r l then (1 : ℕ) else 0) +
      (if x = (l + 3) • (s - r) ∨ x = (l + 2) • (s - r) + s then 1 else 0) =
      if x ∈ farSq2 s r l then 1 else 0 := by
    rw [mem_farSq3_iff]
    by_cases h1 : x = (l + 3) • (s - r)
    · subst h1; simp [f1]
    · by_cases h2 : x = (l + 2) • (s - r) + s
      · subst h2; simp [f2]
      · simp [h1, h2]
  have dV : (if x ∈ nearSq3 s r l then (1 : ℕ) else 0) =
      (if x ∈ nearSq2 s r l then 1 else 0) +
      (if x = (l + 3) • (s - r) ∨ x = (l + 3) • (s - r) + s then 1 else 0) := by
    rw [mem_nearSq3_iff]
    by_cases h1 : x = (l + 3) • (s - r)
    · subst h1; simp [n1]
    · by_cases h2 : x = (l + 3) • (s - r) + s
      · subst h2; simp [n2]
      · simp [h1, h2]
  have dUs : (if x - s ∈ farSq3 s r l then (1 : ℕ) else 0) +
      (if x = (l + 3) • (s - r) + s ∨ x = 3 • (s - r) then 1 else 0) =
      if x - s ∈ farSq2 s r l then 1 else 0 := by
    rw [mem_farSq3_iff]
    by_cases h1 : x = (l + 3) • (s - r) + s
    · subst h1; simp [sub1, f1]
    · by_cases h2 : x = 3 • (s - r)
      · subst h2; rw [← eq_other]; simp [sub2, f2]
      · have h1' : x - s ≠ (l + 3) • (s - r) := fun e => h1 (sub_eq_iff_eq_add.1 e)
        have h2' : x - s ≠ (l + 2) • (s - r) + s := fun e => h2 (by
          rw [sub_eq_iff_eq_add.1 e, eq_other])
        simp [h1, h2, h1', h2']
  have dVr : (if x - r ∈ nearSq3 s r l then (1 : ℕ) else 0) =
      (if x - r ∈ nearSq2 s r l then 1 else 0) +
      (if x = (l + 2) • (s - r) + s ∨ x = 3 • (s - r) then 1 else 0) := by
    rw [mem_nearSq3_iff]
    by_cases h1 : x = (l + 2) • (s - r) + s
    · subst h1
      have : (l + 2) • (s - r) + s - r = (l + 3) • (s - r) := by rw [← sub3]; abel
      simp [this, n1]
    · by_cases h2 : x = 3 • (s - r)
      · subst h2; rw [← eq_corner]; simp [sub4, n2]
      · have h1' : x - r ≠ (l + 3) • (s - r) := fun e => h1 (by
          rw [sub_eq_iff_eq_add.1 e, sub3])
        have h2' : x - r ≠ (l + 3) • (s - r) + s := fun e => h2 (by
          rw [sub_eq_iff_eq_add.1 e, eq_corner])
        simp [h1, h2, h1', h2']
  have e_pos : (if x = (l + 3) • (s - r) ∨ x = (l + 3) • (s - r) + s then (1 : ℕ) else 0) +
      (if x = (l + 2) • (s - r) + s ∨ x = 3 • (s - r) then 1 else 0) =
      (if x = (l + 3) • (s - r) ∨ x = (l + 2) • (s - r) + s then 1 else 0) +
      (if x = (l + 3) • (s - r) + s ∨ x = 3 • (s - r) then 1 else 0) := by
    have ne12 : (l + 3) • (s - r) ≠ (l + 2) • (s - r) + s := C.odd' (l + 2) (l + 3)
    have ne13 : (l + 3) • (s - r) ≠ (l + 3) • (s - r) + s := C.odd' (l + 3) (l + 3)
    have ne14 : (l + 3) • (s - r) ≠ 3 • (s - r) := fun e => by
      have := C.inj hlt3 (by omega) e; omega
    have ne23 : (l + 2) • (s - r) + s ≠ (l + 3) • (s - r) + s := fun e => by
      have := C.inj hlt2 hlt3 (add_right_cancel e); omega
    have ne24 : (l + 2) • (s - r) + s ≠ 3 • (s - r) := (C.odd' (l + 2) 3).symm
    have ne34 : (l + 3) • (s - r) + s ≠ 3 • (s - r) := (C.odd' (l + 3) 3).symm
    by_cases h1 : x = (l + 3) • (s - r)
    · subst h1; simp [ne12, ne13, ne14]
    · by_cases h2 : x = (l + 2) • (s - r) + s
      · subst h2; simp [h1, ne23, ne24]
      · by_cases h3 : x = (l + 3) • (s - r) + s
        · subst h3; simp [h1, h2, ne34]
        · by_cases h4 : x = 3 • (s - r)
          · subst h4; simp [ne14.symm, ne24.symm, ne34.symm]
          · simp [h1, h2, h3]
  omega

variable {α : Type*} {F : B → α}

/-- The first colour after switching `(l + 1) d`, `(l + 2) d`, `(l + 3) d`, when
`gcd(m - l, m - 1) = 1` and `3 * d < m - 1`. -/
theorem red_constSq3 (hlt4 : l + 4 < m) (cop : Nat.Coprime (m - l) (m - 1))
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hd : 3 * min inv (m - 1 - inv) < m - 1)
    (hs : ∀ x ∈ farSq3 s r l, F (x + s) = F x) (hr : ∀ x ∈ nearSq3 s r l, F (x + r) = F x)
    (x : B) : F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have hlt2 : l + 2 < m := by omega
  have hlt3 : l + 3 < m := by omega
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  -- Bridges at the three switched squares.
  have sq1_s : F (l • (s - r) + s) = F ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r)) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inl rfl)))))))
    rwa [r_s'] at h
  have sq2_s : F ((l + 1) • (s - r) + s) = F ((l + 2) • (s - r)) := by
    have h := hr ((l + 2) • (s - r)) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inr (Or.inl rfl)))))
    rwa [r_s'] at h
  have sq3_s : F ((l + 2) • (s - r) + s) = F ((l + 3) • (s - r)) := by
    have h := hr ((l + 3) • (s - r)) (mem_nearSq3_iff.2 (Or.inr (Or.inl rfl)))
    rwa [r_s'] at h
  have sq1_r : F (1 • (s - r)) = F ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inr rfl)))))))
    rwa [C.add_close, show l + 1 + m - l = 1 + m by omega, add_smul, C.full, add_zero] at h
  have sq2_r : F (2 • (s - r)) = F ((l + 2) • (s - r) + s) := by
    have h := hr ((l + 2) • (s - r) + s) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inr (Or.inr rfl)))))
    rwa [C.add_close, show l + 2 + m - l = 2 + m by omega, add_smul, C.full, add_zero] at h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inl (mem_nearSq_iff.2 (Or.inl (Or.inr rfl)))))))
    rw [neg_add_cancel, C.neg_r] at h
    rw [h, sq1_s]
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    have hkr : k • (s - r) + r ∈ farSq3 s r l := by
      rw [mem_farSq3_iff, mem_farSq2_iff, mem_farSq_iff]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s']
      refine ⟨⟨⟨C.mem_far_r (k' + 1) |> fun h => by rwa [r_s'] at h,
        (C.odd' k' (l + 1)).symm, fun e => ?_⟩, (C.odd' k' (l + 2)).symm, fun e => ?_⟩,
        (C.odd' k' (l + 3)).symm, fun e => ?_⟩
      · have := C.inj (by omega) (by omega) (add_right_cancel e); omega
      · have := C.inj (by omega) hl (add_right_cancel e); omega
      · have := C.inj (by omega) hlt2 (add_right_cancel e); omega
    rw [← C.add_close, add_right_comm, hs _ hkr,
      hr _ ((C.mem_nearSq3 hlt3 (by omega)).2 ⟨h1, by omega⟩)]
  have high : ∀ k, l + 3 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farSq3_odd hlt3 h2).2 ⟨by omega, by omega, by omega⟩),
      hs _ ((C.mem_farSq3 hlt3 h2).2 h1)]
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
    rcases le_or_gt inv (N - inv) with hcase | hcase
    · -- Case 1: `3 * inv < N`.
      have h3 : 3 * inv < N := by rw [min_eq_left hcase] at hd; exact hd
      have t_l1 : (N - 1 + inv) % N = inv - 1 := by
        rw [show N - 1 + inv = (inv - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have t_l2 : (N - 1 + 2 * inv) % N = 2 * inv - 1 := by
        rw [show N - 1 + 2 * inv = (2 * inv - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have t_l3 : (N - 1 + 3 * inv) % N = 3 * inv - 1 := by
        rw [show N - 1 + 3 * inv = (3 * inv - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have avoid : ∀ u < N, u ≠ inv - 1 → u ≠ 2 * inv - 1 → u ≠ 3 * inv - 1 → u ≠ N - 1 →
          (u * p) % N ≠ l - 1 ∧ (u * p) % N ≠ l ∧ (u * p) % N ≠ l + 1 ∧ (u * p) % N ≠ l + 2 :=
        fun u hu h1 h2 h3' h4 =>
          ⟨fun e => h4 (inj u hu (N - 1) (by omega) (e.trans pos_l.symm)),
           fun e => h1 (inj u hu (inv - 1) (by omega) (by rw [← t_l1]; exact e.trans pos_l1.symm)),
           fun e => h2 (inj u hu (2 * inv - 1) (by omega) (by rw [← t_l2]; exact e.trans pos_l2.symm)),
           fun e => h3' (inj u hu (3 * inv - 1) (by omega) (by rw [← t_l3]; exact e.trans pos_l3.symm))⟩
      have a0 : ∀ t < inv, g t = g (inv - 1) := fun t ht =>
        (arc t (inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
          avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      have a1 : ∀ t, inv ≤ t → t < 2 * inv → g t = g (2 * inv - 1) := fun t h1 h2 =>
        (arc t (2 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
          avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      have a2 : ∀ t, 2 * inv ≤ t → t < 3 * inv → g t = g (3 * inv - 1) := fun t h1 h2 =>
        (arc t (3 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
          avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      have a3 : ∀ t, 3 * inv ≤ t → t < N → g t = g (N - 1) := fun t h1 h2 =>
        (arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
          avoid u (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      have e30 : g (N - 1) = g (inv - 1) := by
        dsimp only [g]
        rw [pos_l, show l - 1 + 1 = l by omega,
          show (inv - 1) * p % N = l by rw [← t_l1, pos_l1]]
        exact b0
      have e01 : g 0 = g (2 * inv - 1) := by
        dsimp only [g]
        rw [zero_mul, Nat.zero_mod, zero_add,
          show (2 * inv - 1) * p % N = l + 1 by rw [← t_l2, pos_l2]]
        exact b1
      have e12 : g inv = g (3 * inv - 1) := by
        dsimp only [g]
        rw [hinv, show (3 * inv - 1) * p % N = l + 2 by rw [← t_l3, pos_l3]]
        exact b2
      have h0_0 : g 0 = g (inv - 1) := a0 0 (by omega)
      have h1_1 : g inv = g (2 * inv - 1) := a1 inv le_rfl (by omega)
      intro t ht
      rw [t_l1]
      rcases lt_or_ge t inv with h | h
      · exact a0 t h
      · rcases lt_or_ge t (2 * inv) with h2 | h2
        · rw [a1 t h h2, ← e01, h0_0]
        · rcases lt_or_ge t (3 * inv) with h3' | h3'
          · rw [a2 t h2 h3', ← e12, h1_1, ← e01, h0_0]
          · rw [a3 t h3' ht, e30]
    · -- Case 2: `3 * d < N`, where `d = N - inv`.
      set d := N - inv
      have h3 : 3 * d < N := by rw [min_eq_right hcase.le] at hd; exact hd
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
          rw [← hs _ ((C.mem_farSq3_odd hlt3 hj).2 ⟨h1, h2, h3⟩), h4, even_]

/-- The second colour after switching `(l + 1) d`, `(l + 2) d`, `(l + 3) d`, when
`gcd(m - l, m + 1) = 5`. -/
theorem blue_constSq3 (hlt4 : l + 4 < m) (g5 : Nat.gcd (m - l) (m + 1) = 5)
    (hs : ∀ x ∉ farSq3 s r l, F (x + s) = F x) (hr : ∀ x ∉ nearSq3 s r l, F (x + r) = F x)
    (x : B) : F x = F ((l + 1) • (s - r)) := by
  have hlt2 : l + 2 < m := by omega
  have hlt3 : l + 3 < m := by omega
  have hl := C.lt
  have h0 := C.pos
  have dM : 5 ∣ m + 1 := g5 ▸ Nat.gcd_dvd_right (m - l) (m + 1)
  have dP : 5 ∣ m - l := g5 ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have dL : 5 ∣ l + 1 := by
    have : m + 1 = (m - l) + (l + 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 5) ((m + 1) / 5) := by
    have hmul : ((m - l) / 5).gcd ((m + 1) / 5) * 5 = 5 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, g5]
    change ((m - l) / 5).gcd ((m + 1) / 5) = 1
    omega
  set N := (m + 1) / 5 with hN
  set p := (m - l) / 5 with hp
  have hN5 : 5 * N = m + 1 := by omega
  have hp5 : 5 * p = m - l := by omega
  have hNpos : 0 < N := by omega
  have far_ : ∀ k ≤ l + 3, F (k • (s - r) + s) = F (k • (s - r)) := fun k h1 =>
    hs _ fun h2 => by have := (C.mem_farSq3 hlt3 (by omega)).1 h2; omega
  have far_ls : F (l • (s - r) + s + s) = F (l • (s - r) + s) :=
    hs _ fun h2 => ((C.mem_farSq3_odd hlt3 (by omega)).1 h2).1 rfl
  have far_l1s : F ((l + 1) • (s - r) + s + s) = F ((l + 1) • (s - r) + s) :=
    hs _ fun h2 => ((C.mem_farSq3_odd hlt3 hl).1 h2).2.1 rfl
  have far_l2s : F ((l + 2) • (s - r) + s + s) = F ((l + 2) • (s - r) + s) :=
    hs _ fun h2 => ((C.mem_farSq3_odd hlt3 hlt2).1 h2).2.2 rfl
  have near_ : ∀ k, l + 3 < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearSq3 hlt3 (by omega)]; omega
    · rw [C.mem_nearSq3 hlt3 h2]; omega
  have step : ∀ i < m + 1, i ≠ l → i ≠ l + 1 → i ≠ l + 2 → i ≠ l + 3 → i ≠ l + 4 →
      F (((i + (m - l)) % (m + 1)) • (s - r)) = F (i • (s - r)) := by
    intro i hi h1 h2 h3 h4 h5
    rcases Nat.lt_or_ge i l with h6 | h6
    · rw [← far_ i (by omega), ← hr (i • (s - r) + s) (by
        rw [C.mem_nearSq3_odd hlt3 (by omega)]; omega), C.add_close, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hnr' : i • (s - r) + r ∉ nearSq3 s r l := by
        have hnr : i • (s - r) + r ∉ near s r l := by
          rcases eq_or_lt_of_le (show i ≤ m by omega) with h7 | h7
          · rw [h7, C.full, ← zero_smul ℕ (s - r)]
            exact C.mem_near_r (by omega) (by omega)
          · exact C.mem_near_r h7 h2
        rw [mem_nearSq3_iff, mem_nearSq2_iff, mem_nearSq_iff]
        have ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rintro (((h | h | h) | h | h) | h | h)
        · exact hnr h
        · rw [hi', r_s'] at h; exact C.odd' i' (l + 1) h.symm
        · rw [hi', r_s'] at h; have := C.inj (by omega) hl (add_right_cancel h); omega
        · rw [hi', r_s'] at h; exact C.odd' i' (l + 2) h.symm
        · rw [hi', r_s'] at h; have := C.inj (by omega) hlt2 (add_right_cancel h); omega
        · rw [hi', r_s'] at h; exact C.odd' i' (l + 3) h.symm
        · rw [hi', r_s'] at h; have := C.inj (by omega) hlt3 (add_right_cancel h); omega
      rw [← near_ i (by omega) (by omega), ← hr _ hnr', C.r_r (by omega),
        show i + (m - l) = i - l - 1 + (m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  -- Helper for residue class `rem ∈ 0..4` mod 5.
  have class_const : ∀ (rem t : ℕ), rem < 5 → t < N →
      (∀ j < N, j ≠ t → 5 * j + rem ≠ l ∧ 5 * j + rem ≠ l + 1 ∧ 5 * j + rem ≠ l + 2 ∧
        5 * j + rem ≠ l + 3 ∧ 5 * j + rem ≠ l + 4) →
      ∀ j < N, F ((5 * j + rem) • (s - r)) = F ((5 * t + rem) • (s - r)) := by
    intro rem t hrem ht havoid
    exact const_of_rotation (t := t) (t' := t)
      (f := fun j => F ((5 * j + rem) • (s - r))) cop ht
      (fun j hj h1 _ => by
        obtain ⟨k1, k2, k3, k4, k5⟩ := havoid j hj h1
        have h := step (5 * j + rem) (by omega) k1 k2 k3 k4 k5
        have e : (5 * j + rem + (m - l)) % (m + 1) = 5 * ((j + p) % N) + rem := by
          have hlt := Nat.mod_lt (j + p) hNpos
          rw [show 5 * j + rem + (m - l) = 5 * (j + p) + rem by omega]
          conv_lhs => rw [← Nat.div_add_mod (j + p) N]
          rw [show 5 * (N * ((j + p) / N) + (j + p) % N) + rem =
              (5 * ((j + p) % N) + rem) + (m + 1) * ((j + p) / N) by rw [← hN5]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rwa [e] at h) rfl
  have c0 := class_const 0 ((l + 1) / 5) (by omega) (by omega) (by intro j hj h; omega)
  have c1 := class_const 1 ((l + 1) / 5) (by omega) (by omega) (by intro j hj h; omega)
  have c2 := class_const 2 ((l + 1) / 5) (by omega) (by omega) (by intro j hj h; omega)
  have c3 := class_const 3 ((l + 1) / 5) (by omega) (by omega) (by intro j hj h; omega)
  have c4 := class_const 4 ((l - 4) / 5) (by omega) (by omega) (by intro j hj h; omega)
  -- The 4 bridges connect `c4 — c1 — c3 — c2 — c0`:
  have b_l : F (l • (s - r)) = F (1 • (s - r)) := by
    rw [← far_ l (by omega), ← far_ls, C.s_s (by omega), show l + 1 - l = 1 by omega]
  have b_l1 : F ((l + 1) • (s - r)) = F (2 • (s - r)) := by
    rw [← far_ (l + 1) (by omega), ← far_l1s, C.s_s (by omega), show l + 1 + 1 - l = 2 by omega]
  have b_l2 : F ((l + 2) • (s - r)) = F (3 • (s - r)) := by
    rw [← far_ (l + 2) (by omega), ← far_l2s, C.s_s (by omega), show l + 2 + 1 - l = 3 by omega]
  have b_l3 : F ((l + 3) • (s - r)) = F ((l + 4) • (s - r)) := by
    have h1 := near_ (l + 4) (by omega) (by omega)
    rw [show l + 4 = (l + 3) + 1 by omega, r_s'] at h1
    rw [← h1, far_ (l + 3) le_rfl]
  have h2_0 : F (2 • (s - r)) = F ((l + 1) • (s - r)) := b_l1.symm
  have h3_0 : F (3 • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := c2 0 (by omega)
    simp only [mul_zero, zero_add] at h1
    rw [show 5 * ((l + 1) / 5) + 2 = l + 3 by omega] at h1
    have h2 := c3 0 (by omega)
    simp only [mul_zero, zero_add] at h2
    rw [show 5 * ((l + 1) / 5) + 3 = l + 4 by omega] at h2
    rw [h2, ← b_l3, ← h1, h2_0]
  have h1_0 : F (1 • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := c1 0 (by omega)
    simp only [mul_zero, zero_add] at h1
    rw [show 5 * ((l + 1) / 5) + 1 = l + 2 by omega] at h1
    rw [h1, b_l2, h3_0]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    have := Nat.div_add_mod k 5
    have := Nat.mod_lt k (show 0 < 5 by omega)
    rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
      h | h | h | h | h
    · have h' := c0 (k / 5) (by omega)
      rwa [show 5 * (k / 5) + 0 = k by omega, show 5 * ((l + 1) / 5) + 0 = l + 1 by omega] at h'
    · have h' := c1 (k / 5) (by omega)
      rwa [show 5 * (k / 5) + 1 = k by omega, show 5 * ((l + 1) / 5) + 1 = l + 2 by omega,
        b_l2, h3_0] at h'
    · have h' := c2 (k / 5) (by omega)
      rwa [show 5 * (k / 5) + 2 = k by omega, show 5 * ((l + 1) / 5) + 2 = l + 3 by omega,
        b_l3, ← show F (3 • (s - r)) = F ((l + 4) • (s - r)) by
          have h2 := c3 0 (by omega); simp only [mul_zero, zero_add] at h2
          rwa [show 5 * ((l + 1) / 5) + 3 = l + 4 by omega] at h2, h3_0] at h'
    · have h' := c3 (k / 5) (by omega)
      rwa [show 5 * (k / 5) + 3 = k by omega, show 5 * ((l + 1) / 5) + 3 = l + 4 by omega,
        ← b_l3, ← show F (2 • (s - r)) = F ((l + 3) • (s - r)) by
          have h2 := c2 0 (by omega); simp only [mul_zero, zero_add] at h2
          rwa [show 5 * ((l + 1) / 5) + 2 = l + 3 by omega] at h2, h2_0] at h'
    · have h' := c4 (k / 5) (by omega)
      rwa [show 5 * (k / 5) + 4 = k by omega, show 5 * ((l - 4) / 5) + 4 = l by omega,
        b_l, h1_0] at h'
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, far_ l (by omega), even_]
    · by_cases h2 : j = l + 1
      · rw [h2, far_ (l + 1) (by omega), even_]
      · by_cases h3 : j = l + 2
        · rw [h3, far_ (l + 2) (by omega), even_]
        · by_cases h4 : j = l + 3
          · rw [h4, far_ (l + 3) le_rfl, even_]
          · rw [← hr _ (by rw [C.mem_nearSq3_odd hlt3 hj]; tauto), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `(l + 1) d`, `(l + 2) d`,
`(l + 3) d`. -/
theorem connectedSq3 (st : Steps s r) (hlt4 : l + 4 < m) (cop : Nat.Coprime (m - l) (m - 1))
    (g5 : Nat.gcd (m - l) (m + 1) = 5) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1) (hd : 3 * min inv (m - 1 - inv) < m - 1) :
    (taken s r (farSq3 s r l) (nearSq3 s r l)).Connected ∧
      (taken s r (farSq3 s r l)ᶜ (nearSq3 s r l)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constSq3 hlt4 cop inv hinv_lt hinv hd (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constSq3 hlt4 g5 (fun x hx => ?_) fun x hx => ?_)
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
theorem no_sideSq3 {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0) (hlt4 : l + 4 < m)
    (cop : Nat.Coprime (m - l) (m - 1)) (inv : ℕ) (hinv_lt : inv < m - 1)
    (hinv : (inv * (m - l)) % (m - 1) = 1) (hd : 3 * min inv (m - 1 - inv) < m - 1)
    {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farSq3 (s : A ⧸ K) r l → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearSq3 (s : A ⧸ K) r l → u (z + r) = u z) : False := by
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
    have h := hr ((l + 1) • (s - r)) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inl rfl)))))))
    rwa [r_s'] at h
  have sq2_s : u ((l + 1) • (s - r) + s) = u ((l + 2) • (s - r)) := by
    have h := hr ((l + 2) • (s - r)) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inr (Or.inl rfl)))))
    rwa [r_s'] at h
  have sq3_s : u ((l + 2) • (s - r) + s) = u ((l + 3) • (s - r)) := by
    have h := hr ((l + 3) • (s - r)) (mem_nearSq3_iff.2 (Or.inr (Or.inl rfl)))
    rwa [r_s'] at h
  have sq1_r : u (1 • (s - r)) = !u ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inr rfl)))))))
    have e : (l + 1) • (s - r) + s + r = 1 • (s - r) + spot a b κ := by
      rw [← hκ, succ_nsmul, one_smul]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have sq2_r : u (2 • (s - r)) = !u ((l + 2) • (s - r) + s) := by
    have h := hr ((l + 2) • (s - r) + s) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inr (Or.inr rfl)))))
    have e : (l + 2) • (s - r) + s + r = 2 • (s - r) + spot a b κ := by
      rw [← hκ, show l + 2 = (l + 1) + 1 by omega, succ_nsmul, succ_nsmul,
        show (2 : ℕ) • (s - r) = (s - r) + (s - r) by rw [two_nsmul]]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have sq3_r : u (3 • (s - r)) = !u ((l + 3) • (s - r) + s) := by
    have h := hr ((l + 3) • (s - r) + s) (mem_nearSq3_iff.2 (Or.inr (Or.inr rfl)))
    have e : (l + 3) • (s - r) + s + r = 3 • (s - r) + spot a b κ := by
      rw [← hκ, show l + 3 = (l + 2) + 1 by omega, succ_nsmul, succ_nsmul, succ_nsmul,
        show (3 : ℕ) • (s - r) = (s - r) + (s - r) + (s - r) by
          rw [show (3 : ℕ) = 2 + 1 by omega, add_nsmul, two_nsmul, one_smul]]; abel
    rw [e, odd_] at h; have := congrArg (!·) h; simpa using this
  have zero_eq : u 0 = !u ((l + 1) • (s - r)) := by
    have h := hr (-r) (mem_nearSq3_iff.2 (Or.inl (mem_nearSq2_iff.2
      (Or.inl (mem_nearSq_iff.2 (Or.inl (Or.inr rfl)))))))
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
    rw [odd_, hs _ ((C.mem_farSq3_odd hlt3 hlt3).2 ⟨by omega, by omega, by omega⟩), h4] at h3
    have := congrArg (!·) h3; simpa using this
  have hlow_r : ∀ k, 1 ≤ k → k ≤ l →
      ((k • (s - r) + r : A) : A ⧸ K) ∈ farSq3 (s : A ⧸ K) r l := by
    intro k h1 h2
    rw [mem_farSq3_iff, mem_farSq2_iff, mem_farSq_iff]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [r_s']
    refine ⟨⟨⟨C.mem_far_r (k' + 1) |> fun h => by rwa [r_s'] at h,
      (C.odd' k' (l + 1)).symm, fun e => ?_⟩, (C.odd' k' (l + 2)).symm, fun e => ?_⟩,
      (C.odd' k' (l + 3)).symm, fun e => ?_⟩
    · change k' • ((s : A ⧸ K) - r) + s = l • ((s : A ⧸ K) - r) + s at e
      have := C.inj (by omega) (by omega) (add_right_cancel e); omega
    · change k' • ((s : A ⧸ K) - r) + s = (l + 1) • ((s : A ⧸ K) - r) + s at e
      have := C.inj (by omega) hl (add_right_cancel e); omega
    · change k' • ((s : A ⧸ K) - r) + s = (l + 2) • ((s : A ⧸ K) - r) + s at e
      have := C.inj (by omega) hlt2 (add_right_cancel e); omega
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ (hlow_r k h1 h2), hr _ ((C.mem_nearSq3 hlt3 (by omega)).2 ⟨h1, by omega⟩)]
      at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 3 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    rw [odd_, hs _ ((C.mem_farSq3_odd hlt3 h2).2 ⟨by omega, by omega, by omega⟩),
      hs _ ((C.mem_farSq3 hlt3 h2).2 h1)] at h3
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
  rcases le_or_gt inv (N - inv) with hcase | hcase
  · -- Case 1: `3 * inv < N`.
    have h3 : 3 * inv < N := by rw [min_eq_left hcase] at hd; exact hd
    have t_l1 : (N - 1 + inv) % N = inv - 1 := by
      rw [show N - 1 + inv = (inv - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have t_l2 : (N - 1 + 2 * inv) % N = 2 * inv - 1 := by
      rw [show N - 1 + 2 * inv = (2 * inv - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have t_l3 : (N - 1 + 3 * inv) % N = 3 * inv - 1 := by
      rw [show N - 1 + 3 * inv = (3 * inv - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have avoid : ∀ u < N, u ≠ inv - 1 → u ≠ 2 * inv - 1 → u ≠ 3 * inv - 1 → u ≠ N - 1 →
        (u * p) % N ≠ l - 1 ∧ (u * p) % N ≠ l ∧ (u * p) % N ≠ l + 1 ∧ (u * p) % N ≠ l + 2 :=
      fun u hu h1 h2 h3' h4 =>
        ⟨fun e => h4 (inj u hu (N - 1) (by omega) (e.trans pos_l.symm)),
         fun e => h1 (inj u hu (inv - 1) (by omega) (by rw [← t_l1]; exact e.trans pos_l1.symm)),
         fun e => h2 (inj u hu (2 * inv - 1) (by omega) (by rw [← t_l2]; exact e.trans pos_l2.symm)),
         fun e => h3' (inj u hu (3 * inv - 1) (by omega) (by rw [← t_l3]; exact e.trans pos_l3.symm))⟩
    have f0 := flip_arc 0 (inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
    have f1 := flip_arc inv (2 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
    have f2 := flip_arc (2 * inv) (3 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
    have f3 := flip_arc (3 * inv) (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show inv - 1 - 0 = inv - 1 by omega] at f0
    rw [show 2 * inv - 1 - inv = inv - 1 by omega] at f1
    rw [show 3 * inv - 1 - 2 * inv = inv - 1 by omega] at f2
    have e30 : g (N - 1) = g (inv - 1) := by
      dsimp only [g]
      rw [pos_l, show l - 1 + 1 = l by omega, show (inv - 1) * p % N = l by rw [← t_l1, pos_l1]]
      exact b0
    have e01 : g (2 * inv - 1) = (!g 0) := by
      dsimp only [g]
      rw [zero_mul, Nat.zero_mod, zero_add,
        show (2 * inv - 1) * p % N = l + 1 by rw [← t_l2, pos_l2]]
      exact b1
    have e12 : g (3 * inv - 1) = (!g inv) := by
      dsimp only [g]
      rw [hinv, show (3 * inv - 1) * p % N = l + 2 by rw [← t_l3, pos_l3]]
      exact b2
    have e23 : g (3 * inv) = g (2 * inv) := by
      dsimp only [g]
      have h2m : (2 * inv) % N = 2 * inv := Nat.mod_eq_of_lt (by omega)
      have h3m : (3 * inv) % N = 3 * inv := Nat.mod_eq_of_lt (by omega)
      rw [show (2 * inv) * p % N = 2 by rw [← h2m, pos_2],
        show (3 * inv) * p % N = 3 by rw [← h3m, pos_3]]
      exact four_eq
    have h20 : g (2 * inv) = g 0 := by
      have ha : (!g 0) = (g inv ^^ decide ((inv - 1) % 2 = 1)) := e01.symm.trans f1
      have hb : g inv = ((!g 0) ^^ decide ((inv - 1) % 2 = 1)) := by
        generalize g 0 = b0 at ha ⊢; generalize g inv = b1 at ha ⊢
        generalize decide ((inv - 1) % 2 = 1) = bc at ha ⊢
        cases b0 <;> cases b1 <;> cases bc <;> simp at ha ⊢
      have h' : (!g inv) = (g (2 * inv) ^^ decide ((inv - 1) % 2 = 1)) := e12.symm.trans f2
      rw [hb] at h'
      generalize g 0 = b0 at h' ⊢; generalize g (2 * inv) = b2 at h' ⊢
      generalize decide ((inv - 1) % 2 = 1) = bc at h' ⊢
      cases b0 <;> cases b2 <;> cases bc <;> simp at h' ⊢
    have h_eq1 : g (N - 1) = (g 0 ^^ decide ((inv - 1) % 2 = 1)) := e30.trans f0
    have h_eq2 : g (N - 1) = (g 0 ^^ decide ((N - 1 - 3 * inv) % 2 = 1)) := by
      rwa [e23, h20] at f3
    have hc := g_bool _ _ _ _ h_eq1 h_eq2
    have : (inv - 1) % 2 = (N - 1 - 3 * inv) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (inv - 1) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (N - 1 - 3 * inv) with h2 | h2 <;> simp [h1, h2] at hc ⊢
    omega
  · -- Case 2: `3 * d < N`, where `d = N - inv`.
    set d := N - inv
    have h3 : 3 * d < N := by rw [min_eq_right hcase.le] at hd; exact hd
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
  classical
  have d5 : 5 ∣ m - l := g5 ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have hlt4 : l + 4 < m := by
    have : 5 ≤ m - l := Nat.le_of_dvd (by omega) d5
    omega
  have hlt3 : l + 3 < m := by omega
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  set M := AddSubgroup.closure {s - r, a, b} with hM
  have aM : a ∈ M := AddSubgroup.subset_closure (by simp)
  have bM : b ∈ M := AddSubgroup.subset_closure (by simp)
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  have cB : Nat.card (A ⧸ K) = 2 * m := card_quotient hK (by omega)
  obtain ⟨κ, hκ, oκ⟩ : ∃ κ, l • (s - r) + s + r = spot a b κ ∧
      (label true κ ^^ label false κ) = true := by
    rcases close with h | h
    exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  obtain ⟨ω, hω, oω⟩ : ∃ ω, m • (s - r) = spot a b ω ∧
      (label true ω ^^ label false ω) = false := by
    rcases turn with h | h
    exacts [⟨0, h, by decide⟩, ⟨3, h, by decide⟩]
  have map_ : M.map (QuotientAddGroup.mk' K) = AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
    have k1 : QuotientAddGroup.mk' K a = 0 := mk0 1
    have k2 : QuotientAddGroup.mk' K b = 0 := mk0 2
    rw [hM, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair, k1, k2,
      Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
      ← AddSubgroup.zmultiples_eq_closure]
    rfl
  have index' : (AddSubgroup.zmultiples ((s : A ⧸ K) - r)).index = 2 := by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K), index]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    fin_cases v
    exacts [zero_mem _, aM, bM, add_mem aM bM]
  have order : addOrderOf ((s : A ⧸ K) - r) = m := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples ((s : A ⧸ K) - r))
    rw [Nat.card_zmultiples, index', cB] at this
    omega
  have sM : (s : A ⧸ K) ∉ AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
    intro h1
    have h2 : (r : A ⧸ K) ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
      have := sub_mem h1 (AddSubgroup.mem_zmultiples ((s : A ⧸ K) - r))
      rwa [sub_sub_cancel] at this
    have h3 : AddSubgroup.zmultiples ((s : A ⧸ K) - r) = ⊤ := by
      rw [← top_le_iff, ← closure_class hK gen, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h1, h2]
    rw [h3, AddSubgroup.index_top] at index'
    omega
  have mult : ∀ x ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r), ∃ j < m,
      x = j • ((s : A ⧸ K) - r) := fun x hx => by
    obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 hx)
    rw [Finset.mem_range, order] at hj
    exact ⟨j, hj, h1.symm⟩
  have C : Corner (s : A ⧸ K) (r : A ⧸ K) m l := by
    refine ⟨order, fun k h1 => sM ?_, fun x => ?_, ?_, pos, lt⟩
    · have := AddSubgroup.nsmul_mem_zmultiples ((s : A ⧸ K) - r) k
      rwa [← h1] at this
    · by_cases h1 : x ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r)
      · exact Or.inl (mult x h1)
      · obtain ⟨j, hj, h2⟩ := mult (x - s) (by
          rw [sub_eq_add_neg x, AddSubgroup.add_mem_iff_of_index_two index', neg_mem_iff]
          exact iff_of_false h1 sM)
        exact Or.inr ⟨j, hj, by rw [← h2, sub_add_cancel]⟩
    · exact (congrArg (fun z : A => (z : A ⧸ K)) hκ).trans (mk0 κ)
  have hz : ∀ i < m, i • ((s : A ⧸ K) - r) = 0 → i = 0 := fun i hi h =>
    C.inj hi (by omega) (by rw [h, zero_smul])
  have st : Steps (s : A ⧸ K) (r : A ⧸ K) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := C.add_close 1
      have h2 : (1 + m - l) • ((s : A ⧸ K) - r) = 0 := by rw [← h1, ← h]; abel
      rcases eq_or_lt_of_le (show 1 ≤ l by omega) with h3 | h3
      · rw [← h3] at cop; have := (Nat.coprime_self _).1 cop; omega
      · have := hz _ (by omega) h2; omega
    · have h1 := C.close
      have h2 : (l + 1) • ((s : A ⧸ K) - r) = 0 := by
        have h3 : (l + 1) • ((s : A ⧸ K) - r) + (r + r) = 0 := by
          rw [← C.close, succ_nsmul]; abel
        rwa [h, add_zero] at h3
      have := hz _ lt h2; omega
    · have := hz 1 (by omega) (by rw [one_smul, h, sub_self]); omega
    · have h1 := C.close
      rw [add_assoc, h, add_zero] at h1
      have := hz l (by omega) h1; omega
  obtain ⟨con₁, con₂⟩ := C.connectedSq3 st hlt4 cop g5 inv hinv_lt hinv hd
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn', hG, inj, -, all, -⟩ :=
    exists_wheels_of_split hK six st (n := 2 * m) (by omega) (by omega) (sup_taken st)
      (disjoint_taken st) ((C.balanceSq3 hlt3).encard st) ((C.balanceSq3 hlt3).compl.encard st)
      con₁ con₂
  refine isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) ?_ ha hb six.ne turn' hG
    inj
  by_contra hh
  obtain ⟨u, su⟩ := W.exists_side (Bool.not_eq_true _ ▸ hh)
  have link : ∀ {x y : A}, y = P x ∨ y = P.symm x → u y = u x := fun {x y} h => by
    obtain ⟨e, d⟩ := Link.exists_dir h
    exact d.side su
  exact no_sideSq3 su C even hlt4 cop inv hinv_lt hinv hd hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
