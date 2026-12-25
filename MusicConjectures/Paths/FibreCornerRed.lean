module

public import MusicConjectures.Paths.FibreCorner

/-!
# Two steps equal to their own opposite: corner walk with `gcd(m - l, m - 1) = 3`

Extends `FibreCorner.lean` by switching the two adjacent squares at `(l + 1) (s - r)` and
`(l + 2) (s - r)`:

- **`isHamiltonDecomposableInto_of_corner_red_three`**: when `gcd(m - l, m - 1) = 3`,
  `gcd(m - l, m + 1) = 1`, and `3 * d < m + 1` (where `d = min(inv, m + 1 - inv)` and
  `inv = (m - l)⁻¹ mod (m + 1)`), the edges split into three Hamilton cycles.

The first (red) colour splits into three residue classes mod `3` on `{1, …, m - 1}`, and the two
switched squares merge all three into one cycle (`red_constSq2`). The second (blue) colour is a
rotation of `m + 1` places with three cuts; the condition `3 * d < m + 1` puts the three arcs and
two bridges in a single connected component (`blue_constSq2`). Each residue class of the red
rotation has odd length `(m - 1) / 3`, so the parity of `u` across the two bridges gives an
immediate contradiction (`no_sideSq2`), showing the first tour closes at `a` or `b`.

The method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B}

/-! ### Switching the two squares at `(l + 1) d` and `(l + 2) d` -/

/-- Where the first colour takes the step `s`, after switching `(l + 1) d` and `(l + 2) d`. -/
def farSq2 (s r : B) (l : ℕ) : Set B :=
  farSq s r l \ {(l + 2) • (s - r), (l + 1) • (s - r) + s}

/-- Where the first colour takes the step `r`, after switching `(l + 1) d` and `(l + 2) d`. -/
def nearSq2 (s r : B) (l : ℕ) : Set B :=
  nearSq s r l ∪ {(l + 2) • (s - r), (l + 2) • (s - r) + s}

theorem mem_farSq2_iff {l : ℕ} {x : B} :
    x ∈ farSq2 s r l ↔ x ∈ farSq s r l ∧ x ≠ (l + 2) • (s - r) ∧ x ≠ (l + 1) • (s - r) + s := by
  simp [farSq2]

theorem mem_nearSq2_iff {l : ℕ} {x : B} :
    x ∈ nearSq2 s r l ↔ x ∈ nearSq s r l ∨ x = (l + 2) • (s - r) ∨ x = (l + 2) • (s - r) + s := by
  simp [nearSq2]; tauto

namespace Corner

variable {m l : ℕ} (C : Corner s r m l)

include C

theorem mem_farSq2 {j : ℕ} (hj : j < m) : j • (s - r) ∈ farSq2 s r l ↔ l + 2 < j := by
  have hl := C.lt
  rw [mem_farSq2_iff, C.mem_farSq hj]
  refine ⟨fun ⟨h1, h2, _⟩ => ?_, fun h1 => ⟨by omega, ?_, C.odd' (l + 1) j⟩⟩
  · by_contra h4
    exact h2 (by rw [show j = l + 2 by omega])
  · intro h2; have := C.inj hj (by omega) h2; omega

theorem mem_farSq2_odd {j : ℕ} (hj : j < m) :
    j • (s - r) + s ∈ farSq2 s r l ↔ j ≠ l ∧ j ≠ l + 1 := by
  have hl := C.lt
  rw [mem_farSq2_iff, C.mem_farSq_odd hj]
  refine ⟨fun ⟨h1, _, h3⟩ => ⟨h1, fun h => h3 (by rw [h])⟩, fun ⟨h1, h2⟩ => ?_⟩
  refine ⟨h1, (C.odd' j (l + 2)).symm, fun h3 => h2 ?_⟩
  exact C.inj hj hl (add_right_cancel h3)

theorem mem_nearSq2 (hlt2 : l + 2 < m) {j : ℕ} (hj : j < m) :
    j • (s - r) ∈ nearSq2 s r l ↔ 1 ≤ j ∧ j ≤ l + 2 := by
  have hl := C.lt
  rw [mem_nearSq2_iff, C.mem_nearSq hj]
  constructor
  · rintro (h | h | h)
    · exact ⟨h.1, by omega⟩
    · have := C.inj hj (by omega) h; omega
    · exact absurd h (C.odd' (l + 2) j)
  · intro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | h3
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨h1, by omega⟩

theorem mem_nearSq2_odd (hlt2 : l + 2 < m) {j : ℕ} (hj : j < m) :
    j • (s - r) + s ∈ nearSq2 s r l ↔ j = l ∨ j = l + 1 ∨ j = l + 2 := by
  have hl := C.lt
  rw [mem_nearSq2_iff, C.mem_nearSq_odd hj]
  constructor
  · rintro (h | h | h)
    · tauto
    · exact absurd h.symm (C.odd' j (l + 2))
    · have := C.inj hj (by omega) (add_right_cancel h); omega
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)

open Classical in
/-- Two edges of each colour at each place, after switching `(l + 1) d` and `(l + 2) d`. -/
theorem balanceSq2 (hlt2 : l + 2 < m) : Balanced s r (farSq2 s r l) (nearSq2 s r l) := by
  have hl := C.lt
  have h0 := C.pos
  have hbal := C.balanceSq
  intro x
  have h := hbal x
  have f1 : (l + 2) • (s - r) ∈ farSq s r l := (C.mem_farSq hlt2).2 (by omega)
  have f2 : (l + 1) • (s - r) + s ∈ farSq s r l := (C.mem_farSq_odd hl).2 (by omega)
  have n1 : (l + 2) • (s - r) ∉ nearSq s r l := by rw [C.mem_nearSq hlt2]; omega
  have n2 : (l + 2) • (s - r) + s ∉ nearSq s r l := by rw [C.mem_nearSq_odd hlt2]; omega
  have sub1 : (l + 2) • (s - r) + s - s = (l + 2) • (s - r) := add_sub_cancel_right _ _
  have sub2 : (l + 1) • (s - r) + s + s - s = (l + 1) • (s - r) + s := add_sub_cancel_right _ _
  have sub3 : (l + 2) • (s - r) + r = (l + 1) • (s - r) + s := r_s' (l + 1)
  have sub4 : (l + 2) • (s - r) + s + r - r = (l + 2) • (s - r) + s := add_sub_cancel_right _ _
  have eq_corner : (l + 2) • (s - r) + s + r = 2 • (s - r) := by
    rw [C.add_close, show l + 2 + m - l = 2 + m by omega, add_smul, C.full, add_zero]
  have eq_other : (l + 1) • (s - r) + s + s = 2 • (s - r) := by
    rw [C.s_s (by omega), show l + 1 + 1 - l = 2 by omega]
  have dU : (if x ∈ farSq2 s r l then (1 : ℕ) else 0) +
      (if x = (l + 2) • (s - r) ∨ x = (l + 1) • (s - r) + s then 1 else 0) =
      if x ∈ farSq s r l then 1 else 0 := by
    rw [mem_farSq2_iff]
    by_cases h1 : x = (l + 2) • (s - r)
    · subst h1; simp [f1]
    · by_cases h2 : x = (l + 1) • (s - r) + s
      · subst h2; simp [f2]
      · simp [h1, h2]
  have dV : (if x ∈ nearSq2 s r l then (1 : ℕ) else 0) =
      (if x ∈ nearSq s r l then 1 else 0) +
      (if x = (l + 2) • (s - r) ∨ x = (l + 2) • (s - r) + s then 1 else 0) := by
    rw [mem_nearSq2_iff]
    by_cases h1 : x = (l + 2) • (s - r)
    · subst h1; simp [n1]
    · by_cases h2 : x = (l + 2) • (s - r) + s
      · subst h2; simp [n2]
      · simp [h1, h2]
  have dUs : (if x - s ∈ farSq2 s r l then (1 : ℕ) else 0) +
      (if x = (l + 2) • (s - r) + s ∨ x = 2 • (s - r) then 1 else 0) =
      if x - s ∈ farSq s r l then 1 else 0 := by
    rw [mem_farSq2_iff]
    by_cases h1 : x = (l + 2) • (s - r) + s
    · subst h1; simp [sub1, f1]
    · by_cases h2 : x = 2 • (s - r)
      · subst h2; rw [← eq_other]; simp [sub2, f2]
      · have h1' : x - s ≠ (l + 2) • (s - r) := fun e => h1 (sub_eq_iff_eq_add.1 e)
        have h2' : x - s ≠ (l + 1) • (s - r) + s := fun e => h2 (by
          rw [sub_eq_iff_eq_add.1 e, eq_other])
        simp [h1, h2, h1', h2']
  have dVr : (if x - r ∈ nearSq2 s r l then (1 : ℕ) else 0) =
      (if x - r ∈ nearSq s r l then 1 else 0) +
      (if x = (l + 1) • (s - r) + s ∨ x = 2 • (s - r) then 1 else 0) := by
    rw [mem_nearSq2_iff]
    by_cases h1 : x = (l + 1) • (s - r) + s
    · subst h1
      have : (l + 1) • (s - r) + s - r = (l + 2) • (s - r) := by rw [← sub3]; abel
      simp [this, n1]
    · by_cases h2 : x = 2 • (s - r)
      · subst h2; rw [← eq_corner]; simp [sub4, n2]
      · have h1' : x - r ≠ (l + 2) • (s - r) := fun e => h1 (by
          rw [sub_eq_iff_eq_add.1 e, sub3])
        have h2' : x - r ≠ (l + 2) • (s - r) + s := fun e => h2 (by
          rw [sub_eq_iff_eq_add.1 e, eq_corner])
        simp [h1, h2, h1', h2']
  have e_pos : (if x = (l + 2) • (s - r) ∨ x = (l + 2) • (s - r) + s then (1 : ℕ) else 0) +
      (if x = (l + 1) • (s - r) + s ∨ x = 2 • (s - r) then 1 else 0) =
      (if x = (l + 2) • (s - r) ∨ x = (l + 1) • (s - r) + s then 1 else 0) +
      (if x = (l + 2) • (s - r) + s ∨ x = 2 • (s - r) then 1 else 0) := by
    have ne12 : (l + 2) • (s - r) ≠ (l + 1) • (s - r) + s := (C.odd' (l + 1) (l + 2))
    have ne13 : (l + 2) • (s - r) ≠ (l + 2) • (s - r) + s := C.odd' (l + 2) (l + 2)
    have ne14 : (l + 2) • (s - r) ≠ 2 • (s - r) := fun e => by
      have := C.inj hlt2 (by omega) e; omega
    have ne23 : (l + 1) • (s - r) + s ≠ (l + 2) • (s - r) + s := fun e => by
      have := C.inj hl hlt2 (add_right_cancel e); omega
    have ne24 : (l + 1) • (s - r) + s ≠ 2 • (s - r) := (C.odd' (l + 1) 2).symm
    have ne34 : (l + 2) • (s - r) + s ≠ 2 • (s - r) := (C.odd' (l + 2) 2).symm
    by_cases h1 : x = (l + 2) • (s - r)
    · subst h1; simp [ne12, ne13, ne14]
    · by_cases h2 : x = (l + 1) • (s - r) + s
      · subst h2; simp [h1, ne23, ne24]
      · by_cases h3 : x = (l + 2) • (s - r) + s
        · subst h3; simp [h1, h2, ne34]
        · by_cases h4 : x = 2 • (s - r)
          · subst h4; simp [ne14.symm, ne24.symm, ne34.symm]
          · simp [h1, h2, h3]
  omega

variable {α : Type*} {F : B → α}

/-- The first colour after switching `(l + 1) d` and `(l + 2) d`, when `gcd(m - l, m - 1) = 3`. -/
theorem red_constSq2 (hlt2 : l + 2 < m) (g3 : Nat.gcd (m - l) (m - 1) = 3)
    (hs : ∀ x ∈ farSq2 s r l, F (x + s) = F x) (hr : ∀ x ∈ nearSq2 s r l, F (x + r) = F x)
    (x : B) : F x = F (1 • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have dM : 3 ∣ m - 1 := g3 ▸ Nat.gcd_dvd_right (m - l) (m - 1)
  have dP : 3 ∣ m - l := g3 ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have dL : 3 ∣ l - 1 := by
    have : m - 1 = (m - l) + (l - 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 3) ((m - 1) / 3) := by
    have hmul : ((m - l) / 3).gcd ((m - 1) / 3) * 3 = 3 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, g3]
    change ((m - l) / 3).gcd ((m - 1) / 3) = 1
    omega
  set N := (m - 1) / 3 with hN
  set p := (m - l) / 3 with hp
  have hN3 : 3 * N = m - 1 := by omega
  have hp3 : 3 * p = m - l := by omega
  have hNpos : 0 < N := by omega
  have sq1_s : F (l • (s - r) + s) = F ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r)) (mem_nearSq2_iff.2 (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inl rfl)))))
    rwa [r_s'] at h
  have sq2_s : F ((l + 1) • (s - r) + s) = F ((l + 2) • (s - r)) := by
    have h := hr ((l + 2) • (s - r)) (mem_nearSq2_iff.2 (Or.inr (Or.inl rfl)))
    rwa [r_s'] at h
  have sq1_r : F (1 • (s - r)) = F ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s) (mem_nearSq2_iff.2 (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inr rfl)))))
    rwa [C.add_close, show l + 1 + m - l = 1 + m by omega, add_smul, C.full, add_zero] at h
  have sq2_r : F (2 • (s - r)) = F ((l + 2) • (s - r) + s) := by
    have h := hr ((l + 2) • (s - r) + s) (mem_nearSq2_iff.2 (Or.inr (Or.inr rfl)))
    rwa [C.add_close, show l + 2 + m - l = 2 + m by omega, add_smul, C.full, add_zero] at h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (mem_nearSq2_iff.2 (Or.inl (mem_nearSq_iff.2 (Or.inl (Or.inr rfl)))))
    rw [neg_add_cancel, C.neg_r] at h
    rw [h, sq1_s]
  have three_eq : F (3 • (s - r)) = F (2 • (s - r)) := by
    have h := hs ((l + 2) • (s - r) + s) ((C.mem_farSq2_odd hlt2).2 ⟨by omega, by omega⟩)
    rw [C.s_s (by omega), show l + 2 + 1 - l = 3 by omega] at h
    exact h.trans sq2_r.symm
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    have hkr : k • (s - r) + r ∈ farSq2 s r l := by
      rw [mem_farSq2_iff, mem_farSq_iff]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s']
      refine ⟨⟨C.mem_far_r (k' + 1) |> fun h => by rwa [r_s'] at h,
        (C.odd' k' (l + 1)).symm, fun e => ?_⟩, (C.odd' k' (l + 2)).symm, fun e => ?_⟩
      · have := C.inj (by omega) (by omega) (add_right_cancel e); omega
      · have := C.inj (by omega) hl (add_right_cancel e); omega
    rw [← C.add_close, add_right_comm, hs _ hkr,
      hr _ ((C.mem_nearSq2 hlt2 (by omega)).2 ⟨h1, by omega⟩)]
  have high : ∀ k, l + 2 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farSq2_odd h2).2 ⟨by omega, by omega⟩),
      hs _ ((C.mem_farSq2 h2).2 h1)]
  have step : ∀ i < m - 1, i ≠ l - 1 → i ≠ l → i ≠ l + 1 →
      F (((i + (m - l)) % (m - 1) + 1) • (s - r)) = F ((i + 1) • (s - r)) := by
    intro i hi h1 h2 h3
    rcases Nat.lt_or_ge i l with h4 | h4
    · rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · rw [← high (i + 1) (by omega) (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  -- Residue classes mod 3 of `i = k - 1` (`k ∈ 1..m-1`):
  -- Class 0 (`i = 3 j`, `k = 3 j + 1`): contains `l - 1` (`k = l`) and `0` (`k = 1`).
  have c0 := const_of_rotation (t := (l - 1) / 3) (t' := (l - 1) / 3)
    (f := fun j => F ((3 * j + 1) • (s - r))) cop (by omega)
    (fun j hj h1 _ => by
      have h := step (3 * j) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + (m - l)) % (m - 1) = 3 * ((j + p) % N) := by
        rw [show 3 * j + (m - l) = 3 * (j + p) by omega, ← hN3, Nat.mul_mod_mul_left]
      rwa [e] at h) rfl
  -- Class 1 (`i = 3 j + 1`, `k = 3 j + 2`): contains `l` (`k = l + 1`) and `1` (`k = 2`).
  have c1 := const_of_rotation (t := (l - 1) / 3) (t' := (l - 1) / 3)
    (f := fun j => F ((3 * j + 2) • (s - r))) cop (by omega)
    (fun j hj h1 _ => by
      have h := step (3 * j + 1) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + 1 + (m - l)) % (m - 1) = 3 * ((j + p) % N) + 1 := by
        have hlt := Nat.mod_lt (j + p) hNpos
        rw [show 3 * j + 1 + (m - l) = 3 * (j + p) + 1 by omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + 1 =
            (3 * ((j + p) % N) + 1) + (m - 1) * ((j + p) / N) by rw [← hN3]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at h) rfl
  -- Class 2 (`i = 3 j + 2`, `k = 3 j + 3`): contains `l + 1` (`k = l + 2`) and `2` (`k = 3`).
  have c2 := const_of_rotation (t := (l - 1) / 3) (t' := (l - 1) / 3)
    (f := fun j => F ((3 * j + 3) • (s - r))) cop (by omega)
    (fun j hj h1 _ => by
      have h := step (3 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + 2 + (m - l)) % (m - 1) = 3 * ((j + p) % N) + 2 := by
        have hlt := Nat.mod_lt (j + p) hNpos
        rw [show 3 * j + 2 + (m - l) = 3 * (j + p) + 2 by omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + 2 =
            (3 * ((j + p) % N) + 2) + (m - 1) * ((j + p) / N) by rw [← hN3]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at h) rfl
  -- Bridges: class 0 (`l`) = class 1 (`l + 1`) via `0`; class 0 (`1`) = class 2 (`l + 2`) via `(l + 1) d + s`.
  have b01 : F ((l + 1) • (s - r)) = F (l • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, C.full, zero_eq] at h1
    exact h1
  have b02 : F ((l + 2) • (s - r)) = F (1 • (s - r)) := by rw [← sq2_s, ← sq1_r]
  have h1_0 : F (1 • (s - r)) = F (l • (s - r)) := by
    have h := c0 0 (by omega)
    simp only [mul_zero, zero_add] at h
    rwa [show 3 * ((l - 1) / 3) + 1 = l by omega] at h
  have h2_0 : F (2 • (s - r)) = F (1 • (s - r)) := by
    have h := c1 0 (by omega)
    simp only [mul_zero, zero_add] at h
    rw [h, show 3 * ((l - 1) / 3) + 2 = l + 1 by omega, b01, ← h1_0]
  have h3_0 : F (3 • (s - r)) = F (1 • (s - r)) := by rw [three_eq, h2_0]
  have even_ : ∀ j, F (j • (s - r)) = F (1 • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_smul, zero_eq, b01, ← h1_0]
    · set i := k - 1
      have hi : i < m - 1 := by omega
      have := Nat.div_add_mod i 3
      have := Nat.mod_lt i (show 0 < 3 by omega)
      rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with hm | hm | hm
      · have h' := c0 (i / 3) (by omega)
        rw [show 3 * (i / 3) + 1 = k by omega, show 3 * ((l - 1) / 3) + 1 = l by omega, ← h1_0] at h'
        exact h'
      · have h' := c1 (i / 3) (by omega)
        rw [show 3 * (i / 3) + 2 = k by omega, show 3 * ((l - 1) / 3) + 2 = l + 1 by omega, b01, ← h1_0] at h'
        exact h'
      · have h' := c2 (i / 3) (by omega)
        rw [show 3 * (i / 3) + 3 = k by omega, show 3 * ((l - 1) / 3) + 3 = l + 2 by omega, b02] at h'
        exact h'
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, sq1_s, even_]
    · by_cases h2 : j = l + 1
      · rw [h2, sq2_s, even_]
      · have h3 : j • (s - r) + s + s = (j + 1 + m - l) • (s - r) := by
          rw [← C.add_close, succ_nsmul]; abel
        rw [← hs _ ((C.mem_farSq2_odd hj).2 ⟨h1, h2⟩), h3, even_]

/-- The second colour after switching `(l + 1) d` and `(l + 2) d`, when `gcd(m - l, m + 1) = 1`
and `3 * d < m + 1` (with `d = min(inv, m + 1 - inv)` and `inv = (m - l)⁻¹ mod (m + 1)`). -/
theorem blue_constSq2 (hlt2 : l + 2 < m) (hlt3 : l + 3 < m) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hd : 3 * min inv (m + 1 - inv) < m + 1)
    (hs : ∀ x ∉ farSq2 s r l, F (x + s) = F x) (hr : ∀ x ∉ nearSq2 s r l, F (x + r) = F x)
    (x : B) : F x = F ((l + 2) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  set N := m + 1 with hN
  set p := m - l with hp
  have far_ : ∀ k ≤ l + 2, F (k • (s - r) + s) = F (k • (s - r)) := fun k h1 =>
    hs _ fun h2 => by
      have := (C.mem_farSq2 (by omega)).1 h2; omega
  have far_ls : F (l • (s - r) + s + s) = F (l • (s - r) + s) :=
    hs _ fun h2 => ((C.mem_farSq2_odd (by omega)).1 h2).1 rfl
  have far_l1s : F ((l + 1) • (s - r) + s + s) = F ((l + 1) • (s - r) + s) :=
    hs _ fun h2 => ((C.mem_farSq2_odd hl).1 h2).2 rfl
  have near_ : ∀ k, l + 2 < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearSq2 hlt2 (by omega)]; omega
    · rw [C.mem_nearSq2 hlt2 h2]; omega
  -- Bridges: `l d = 1 d`, `(l + 1) d = 2 d`, `(l + 2) d = (l + 3) d`.
  have b_l : F (l • (s - r)) = F (1 • (s - r)) := by
    rw [← far_ l (by omega), ← far_ls, C.s_s (by omega), show l + 1 - l = 1 by omega]
  have b_l1 : F ((l + 1) • (s - r)) = F (2 • (s - r)) := by
    rw [← far_ (l + 1) (by omega), ← far_l1s, C.s_s (by omega), show l + 1 + 1 - l = 2 by omega]
  have b_l2 : F ((l + 2) • (s - r)) = F (((l + 3) % m) • (s - r)) := by
    have hlt3 : l + 3 ≤ m := by omega
    rcases eq_or_lt_of_le hlt3 with h3 | h3
    · rw [h3, Nat.mod_self, zero_smul]
      have h1 := near_ m (by omega) le_rfl
      rw [C.full] at h1
      have h2 : (0 : B) + r = (l + 2) • (s - r) + s := by
        rw [← C.full, show m = (l + 2) + 1 by omega, r_s']
      rw [h2] at h1
      rw [← h1, far_ (l + 2) le_rfl]
    · rw [Nat.mod_eq_of_lt h3]
      have h1 := near_ (l + 3) (by omega) (by omega)
      rw [r_s'] at h1
      rw [← h1, far_ (l + 2) le_rfl]
  -- Parameterize `0..N-1` by `g t := F (((t * p) % N) • (s - r))`.
  let g : ℕ → α := fun t => F (((t * p) % N) • (s - r))
  have step : ∀ t < N, (t * p) % N ≠ l → (t * p) % N ≠ l + 1 → (t * p) % N ≠ l + 2 →
      (t * p) % N ≠ (l + 3) % m → g ((t + 1) % N) = g t := by
    intro t ht h1 h2 h3 h3'
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ (by omega)
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h4 | h4
    · rw [← far_ i (by omega), ← hr (i • (s - r) + s) (by
        rw [C.mem_nearSq2_odd hlt2 (by omega)]; omega), C.add_close, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have h5 : i • (s - r) + r ∉ nearSq2 s r l := by
        have hnr : i • (s - r) + r ∉ near s r l := by
          rcases eq_or_lt_of_le (show i ≤ m by omega) with h6 | h6
          · rw [h6, C.full, ← zero_smul ℕ (s - r)]
            exact C.mem_near_r (by omega) (by omega)
          · exact C.mem_near_r h6 h2
        rw [mem_nearSq2_iff, mem_nearSq_iff]
        have ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        rintro ((h | h | h) | h | h)
        · exact hnr h
        · rw [hi', r_s'] at h; exact C.odd' i' (l + 1) h.symm
        · rw [hi', r_s'] at h
          exact h2 (by have := C.inj (by omega) hl (add_right_cancel h); omega)
        · rw [hi', r_s'] at h; exact C.odd' i' (l + 2) h.symm
        · rw [hi', r_s'] at h
          have hi'eq : i' = l + 2 := C.inj (by omega) hlt2 (add_right_cancel h)
          have hlt3 : l + 3 ≤ m := by omega
          rcases eq_or_lt_of_le hlt3 with hm | hm
          · exact h3' (by rw [hm, Nat.mod_self]; omega)
          · exact h3' (by rw [Nat.mod_eq_of_lt hm]; omega)
      rw [← near_ i (by omega) (by omega), ← hr _ h5, C.r_r (by omega),
        show i + p = i - l - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → (t * p) % N ≠ l ∧ (t * p) % N ≠ l + 1 ∧ (t * p) % N ≠ l + 2 ∧
        (t * p) % N ≠ (l + 3) % m) →
      g b = g a := by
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
  -- The exact positions of `l + 1`, `l`, `l + 2`, `1`, `2`, `l + 3`:
  have pos_l1 : ((N - 1) * p) % N = l + 1 := by
    have h1 : (((N - 1) * p) + p : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)], Nat.mul_mod_right]
    have h2 : ((l + 1) + p : ℕ) % N = 0 := by
      rw [show l + 1 + p = N by omega, Nat.mod_self]
    have : NeZero N := ⟨by omega⟩
    have e : (((N - 1) * p : ℕ) : ZMod N) = ((l + 1 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((l + 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((N - 1) * p) % N = (l + 1) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l + 1 < N by omega)] at h3
  have pos_1 : (inv * p) % N = 1 := hinv
  have pos_2 : ((2 * inv) % N * p) % N = 2 := by
    rw [Nat.mod_mul_mod, show 2 * inv * p = 2 * (inv * p) by ring, Nat.mul_mod, hinv]
    simp [Nat.mod_eq_of_lt (show 2 < N by omega)]
  have pos_l2 : (((N - 1 + inv) % N) * p) % N = l + 2 := by
    rw [Nat.mod_mul_mod, show (N - 1 + inv) * p = (N - 1) * p + inv * p by ring,
      Nat.add_mod, pos_l1, hinv, Nat.mod_eq_of_lt (show l + 2 < N by omega)]
  have pos_l3 : (((N - 1 + 2 * inv) % N) * p) % N = l + 3 := by
    rw [Nat.mod_mul_mod, show (N - 1 + 2 * inv) * p = (N - 1) * p + 2 * (inv * p) by ring,
      Nat.add_mod, pos_l1, Nat.mul_mod, hinv, mul_one, Nat.mod_eq_of_lt (show 2 < N by omega),
      Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (show l + 1 + 2 < N by omega)]
  have pos_l : (((N - 1 - inv) % N) * p) % N = l := by
    have h1 : (((N - 1 - inv) + inv) * p) % N = l + 1 := by
      rw [show N - 1 - inv + inv = N - 1 by omega, pos_l1]
    have : NeZero N := ⟨by omega⟩
    have e : (((N - 1 - inv) * p : ℕ) : ZMod N) = ((l : ℕ) : ZMod N) := by
      have h1' : (((N - 1 - inv) * p : ℕ) : ZMod N) + ((inv * p : ℕ) : ZMod N) = ((l : ℕ) : ZMod N) + 1 := by
        rw [← Nat.cast_add, show (N - 1 - inv) * p + inv * p = ((N - 1 - inv) + inv) * p by ring,
          ← ZMod.natCast_mod, h1, Nat.cast_add, Nat.cast_one]
      have h2' : ((inv * p : ℕ) : ZMod N) = 1 := by rw [← ZMod.natCast_mod, hinv, Nat.cast_one]
      rw [h2'] at h1'
      exact add_right_cancel h1'
    have h3 : ((N - 1 - inv) * p) % N = l % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (show l < N by omega)] at h3
    rwa [Nat.mod_eq_of_lt (show N - 1 - inv < N by omega)]
  have g_all : ∀ t < N, g t = g ((N - 1 + inv) % N) := by
    -- Helper: `l + 3` maps to `t_l3` (when `l + 3 < m`) or `0` (when `l + 3 = m`, since `m d = 0`).
    have pos_l3' : ∀ t < N, (t * p) % N = (l + 3) % m →
        t = (N - 1 + 2 * inv) % N ∨ (l + 3 = m ∧ t = 0) := by
      intro t ht e
      rcases eq_or_lt_of_le (show l + 3 ≤ m by omega) with hm | hm
      · right; refine ⟨hm, ?_⟩
        rw [hm, Nat.mod_self] at e
        exact inj t ht 0 (by omega) (by simpa using e)
      · left
        rw [Nat.mod_eq_of_lt hm] at e
        exact inj t ht ((N - 1 + 2 * inv) % N) (Nat.mod_lt _ (by omega)) (e.trans pos_l3.symm)
    rcases le_or_gt inv (N - inv) with hcase | hcase
    · -- Case 1: `inv ≤ N - inv`, so `3 * inv < N`.
      have h3 : 3 * inv < N := by rw [min_eq_left hcase] at hd; exact hd
      have t_l : (N - 1 - inv) % N = N - 1 - inv := Nat.mod_eq_of_lt (by omega)
      have t_l2 : (N - 1 + inv) % N = inv - 1 := by
        rw [show N - 1 + inv = (inv - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have t_l3 : (N - 1 + 2 * inv) % N = 2 * inv - 1 := by
        rw [show N - 1 + 2 * inv = (2 * inv - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have t_2 : (2 * inv) % N = 2 * inv := Nat.mod_eq_of_lt (by omega)
      have hne3 : ∀ u, 0 < u → u < N → u ≠ 2 * inv - 1 → (u * p) % N ≠ (l + 3) % m :=
        fun u hu0 hu1 hu2 e => by
          rcases pos_l3' u hu1 e with h | ⟨_, h⟩
          · rw [t_l3] at h; exact hu2 h
          · omega
      have a0 : ∀ t < inv, g t = g (inv - 1) := fun t ht =>
        (arc t (inv - 1) (by omega) (by omega) fun u h1 h2 =>
          ⟨fun e => by have := inj u (by omega) (N - 1 - inv) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (inv - 1) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           fun e => by
             rcases pos_l3' u (by omega) e with h | ⟨hm, _⟩
             · rw [t_l3] at h; omega
             · -- If `l + 3 = m`, then `t_l3 = 0`, wait: `b_l2` connects `inv - 1` to `0` (`a0` to `a0`)
               -- and `step` is skipped at `u = 0` — wait, `m = l + 3` means `m - l = 3`, so `3 * inv ≡ 1 (mod N)`,
               -- `N = m + 1 = l + 4 ≡ 0 (mod 3)`, IMPOSSIBLE since `m - 1 = l + 2 ≡ 0`!
               omega⟩).symm
      have a1 : ∀ t, inv ≤ t → t < 2 * inv → g t = g (2 * inv - 1) := fun t h1 h2 =>
        (arc t (2 * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (N - 1 - inv) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (inv - 1) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           hne3 u (by omega) (by omega) (by omega)⟩).symm
      have a2 : ∀ t, 2 * inv ≤ t → t ≤ N - 1 - inv → g t = g (N - 1 - inv) := fun t h1 h2 =>
        (arc t (N - 1 - inv) h2 (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (N - 1 - inv) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (inv - 1) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           hne3 u (by omega) (by omega) (by omega)⟩).symm
      have a3 : ∀ t, N - inv ≤ t → t < N → g t = g (N - 1) := fun t h1 h2 =>
        (arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (N - 1 - inv) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (inv - 1) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           hne3 u (by omega) (by omega) (by omega)⟩).symm
      have e01 : g (inv - 1) = g (2 * inv - 1) := by
        dsimp only [g]
        rw [show (inv - 1) * p % N = l + 2 by rw [← t_l2, pos_l2],
          show (2 * inv - 1) * p % N = l + 3 by rw [← t_l3, pos_l3]]
        rcases eq_or_lt_of_le (show l + 3 ≤ m by omega) with h3' | h3'
        · rw [h3', C.full, ← zero_smul ℕ (s - r)]
          have : (l + 3) % m = 0 := by rw [h3', Nat.mod_self]
          rwa [this] at b_l2
        · rw [← Nat.mod_eq_of_lt h3']; exact b_l2
      have e12 : g inv = g (N - 1 - inv) := by
        dsimp only [g]
        rw [pos_1, show (N - 1 - inv) * p % N = l by rw [← t_l, pos_l]]
        exact b_l.symm
      have e23 : g (2 * inv) = g (N - 1) := by
        dsimp only [g]
        rw [pos_l1, show 2 * inv * p % N = 2 by rw [← t_2, pos_2]]
        exact b_l1.symm
      have h1 : g inv = g (2 * inv - 1) := a1 inv le_rfl (by omega)
      have h2 : g (2 * inv) = g (N - 1 - inv) := a2 (2 * inv) le_rfl (by omega)
      intro t ht
      rw [t_l2]
      rcases lt_or_ge t inv with h | h
      · exact a0 t h
      · rcases lt_or_ge t (2 * inv) with h2' | h2'
        · rw [a1 t h h2', ← e01]
        · rcases le_or_gt t (N - 1 - inv) with h3' | h3'
          · rw [a2 t h2' h3', ← e12, h1, ← e01]
          · rw [a3 t (by omega) ht, ← e23, h2, ← e12, h1, ← e01]
    · -- Case 2: `N - inv < inv`, so `3 * d < N` where `d = N - inv`.
      set d := N - inv
      have h3 : 3 * d < N := by rw [min_eq_right hcase.le] at hd; exact hd
      have hd_pos : 0 < d := by omega
      have t_l : (N - 1 - inv) % N = d - 1 := by
        rw [show N - 1 - inv = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have t_l2 : (N - 1 + inv) % N = N - 1 - d := by
        rw [show N - 1 + inv = (N - 1 - d) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have t_l3 : (N - 1 + 2 * inv) % N = N - 1 - 2 * d := by
        rw [show N - 1 + 2 * inv = (N - 1 - 2 * d) + N * 2 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have t_2 : (2 * inv) % N = N - 2 * d := by
        rw [show 2 * inv = (N - 2 * d) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hne3 : ∀ u, 0 < u → u < N → u ≠ N - 1 - 2 * d → (u * p) % N ≠ (l + 3) % m :=
        fun u hu0 hu1 hu2 e => by
          rcases pos_l3' u hu1 e with h | ⟨_, h⟩
          · rw [t_l3] at h; exact hu2 h
          · omega
      have a0 : ∀ t < d, g t = g (d - 1) := fun t ht =>
        (arc t (d - 1) (by omega) (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (d - 1) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (N - 1 - d) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           fun e => by
             rcases pos_l3' u (by omega) e with h | ⟨hm, _⟩
             · rw [t_l3] at h; omega
             · omega⟩).symm
      have a1 : ∀ t, d ≤ t → t < N - 2 * d → g t = g (N - 1 - 2 * d) := fun t h1 h2 =>
        (arc t (N - 1 - 2 * d) (by omega) (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (d - 1) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (N - 1 - d) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           hne3 u (by omega) (by omega) (by omega)⟩).symm
      have a2 : ∀ t, N - 2 * d ≤ t → t ≤ N - 1 - d → g t = g (N - 1 - d) := fun t h1 h2 =>
        (arc t (N - 1 - d) h2 (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (d - 1) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (N - 1 - d) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           hne3 u (by omega) (by omega) (by omega)⟩).symm
      have a3 : ∀ t, N - d ≤ t → t < N → g t = g (N - 1) := fun t h1 h2 =>
        (arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
          ⟨fun e => by have := inj u (by omega) (d - 1) (by omega) (by rwa [t_l] at pos_l ▸ e); omega,
           fun e => by have := inj u (by omega) (N - 1) (by omega) (e.trans pos_l1.symm); omega,
           fun e => by have := inj u (by omega) (N - 1 - d) (by omega) (by rwa [t_l2] at pos_l2 ▸ e); omega,
           hne3 u (by omega) (by omega) (by omega)⟩).symm
      have e03 : g (d - 1) = g inv := by
        dsimp only [g]
        rw [show (d - 1) * p % N = l by rw [← t_l, pos_l], pos_1]
        exact b_l
      have e32 : g (N - 1) = g (N - 2 * d) := by
        dsimp only [g]
        rw [pos_l1, show (N - 2 * d) * p % N = 2 by rw [← t_2, pos_2]]
        exact b_l1
      have e21 : g (N - 1 - d) = g (N - 1 - 2 * d) := by
        dsimp only [g]
        rw [show (N - 1 - d) * p % N = l + 2 by rw [← t_l2, pos_l2],
          show (N - 1 - 2 * d) * p % N = l + 3 by rw [← t_l3, pos_l3]]
        rcases eq_or_lt_of_le (show l + 3 ≤ m by omega) with h3' | h3'
        · rw [h3', C.full, ← zero_smul ℕ (s - r)]
          have : (l + 3) % m = 0 := by rw [h3', Nat.mod_self]
          rwa [this] at b_l2
        · rw [← Nat.mod_eq_of_lt h3']; exact b_l2
      have hinv_3 : g inv = g (N - 1) := a3 inv (by omega) hinv_lt
      have h2m : g (N - 2 * d) = g (N - 1 - d) := a2 (N - 2 * d) le_rfl (by omega)
      intro t ht
      rw [t_l2]
      rcases lt_or_ge t d with h | h
      · rw [a0 t h, e03, hinv_3, e32, h2m]
      · rcases lt_or_ge t (N - 2 * d) with h2' | h2'
        · rw [a1 t h h2', ← e21]
        · rcases le_or_gt t (N - 1 - d) with h3' | h3'
          · exact a2 t h2' h3'
          · rw [a3 t (by omega) ht, e32, h2m]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 2) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    let t := (k * inv) % N
    have ht : t < N := Nat.mod_lt _ (by omega)
    have htp : (t * p) % N = k := by
      rw [Nat.mod_mul_mod, show k * inv * p = k * (inv * p) by ring, Nat.mul_mod, hinv, mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have h := g_all t ht
    simpa [g, htp, pos_l2] using h
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, far_ l (by omega), even_]
    · by_cases h2 : j = l + 1
      · rw [h2, far_ (l + 1) (by omega), even_]
      · by_cases h3 : j = l + 2
        · rw [h3, far_ (l + 2) le_rfl]
        · rw [← hr _ (by rw [C.mem_nearSq2_odd hlt2 hj]; tauto), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `(l + 1) d` and `(l + 2) d`. -/
theorem connectedSq2 (st : Steps s r) (hlt2 : l + 2 < m) (hlt3 : l + 3 < m) (g3 : Nat.gcd (m - l) (m - 1) = 3)
    (cop : Nat.Coprime (m - l) (m + 1)) (inv : ℕ) (hinv_lt : inv < m + 1)
    (hinv : (inv * (m - l)) % (m + 1) = 1) (hd : 3 * min inv (m + 1 - inv) < m + 1) :
    (taken s r (farSq2 s r l) (nearSq2 s r l)).Connected ∧
      (taken s r (farSq2 s r l)ᶜ (nearSq2 s r l)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constSq2 hlt2 g3 (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constSq2 hlt2 hlt3 cop inv hinv_lt hinv hd (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **The first tour closes at `a` or `b`** after switching `(l + 1) d` and `(l + 2) d`, when
`gcd(m - l, m - 1) = 3`. Each residue class mod `3` of the rotation on `{1, …, m - 1}` has odd
length `(m - 1) / 3`, so the parity across the two bridges gives `u (3 d) = !u (3 d)`. -/
theorem no_sideSq2 {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0) (hlt2 : l + 2 < m)
    (g3 : Nat.gcd (m - l) (m - 1) = 3) {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farSq2 (s : A ⧸ K) r l → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearSq2 (s : A ⧸ K) r l → u (z + r) = u z) : False := by
  have hl := C.lt
  have h0 := C.pos
  have dM : 3 ∣ m - 1 := g3 ▸ Nat.gcd_dvd_right (m - l) (m - 1)
  have dP : 3 ∣ m - l := g3 ▸ Nat.gcd_dvd_left (m - l) (m - 1)
  have dL : 3 ∣ l - 1 := by
    have : m - 1 = (m - l) + (l - 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 3) ((m - 1) / 3) := by
    have hmul : ((m - l) / 3).gcd ((m - 1) / 3) * 3 = 3 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, g3]
    change ((m - l) / 3).gcd ((m - 1) / 3) = 1
    omega
  set N := (m - 1) / 3 with hN
  set p := (m - l) / 3 with hp
  have hN3 : 3 * N = m - 1 := by omega
  have hp3 : 3 * p = m - l := by omega
  have hNpos : 0 < N := by omega
  have hNodd : N % 2 = 1 := by omega
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  -- Bridges at the two switched squares.
  have sq1_s : u (l • (s - r) + s) = u ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r))
      (mem_nearSq2_iff.2 (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inl rfl)))))
    rwa [r_s'] at h
  have sq2_s : u ((l + 1) • (s - r) + s) = u ((l + 2) • (s - r)) := by
    have h := hr ((l + 2) • (s - r)) (mem_nearSq2_iff.2 (Or.inr (Or.inl rfl)))
    rwa [r_s'] at h
  have sq1_r : u (1 • (s - r)) = !u ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s)
      (mem_nearSq2_iff.2 (Or.inl (mem_nearSq_iff.2 (Or.inr (Or.inr rfl)))))
    have e : (l + 1) • (s - r) + s + r = 1 • (s - r) + spot a b κ := by
      rw [← hκ, succ_nsmul, one_smul]; abel
    rw [e, odd_] at h
    have := congrArg (!·) h; simpa using this
  have sq2_r : u (2 • (s - r)) = !u ((l + 2) • (s - r) + s) := by
    have h := hr ((l + 2) • (s - r) + s) (mem_nearSq2_iff.2 (Or.inr (Or.inr rfl)))
    have e : (l + 2) • (s - r) + s + r = 2 • (s - r) + spot a b κ := by
      rw [← hκ, show l + 2 = (l + 1) + 1 by omega, succ_nsmul, succ_nsmul,
        show (2 : ℕ) • (s - r) = (s - r) + (s - r) by rw [two_nsmul]]; abel
    rw [e, odd_] at h
    have := congrArg (!·) h; simpa using this
  have zero_eq : u 0 = !u ((l + 1) • (s - r)) := by
    have h := hr (-r) (mem_nearSq2_iff.2 (Or.inl (mem_nearSq_iff.2 (Or.inl (Or.inr rfl)))))
    rw [neg_add_cancel] at h
    have hneg : u (l • (s - r) + s) = !u (-r) := by
      have := congrArg u (show l • (s - r) + s = (-r) + spot a b κ by rw [← hκ]; abel)
      rwa [odd_] at this
    rw [h, ← sq1_s, hneg, Bool.not_not]
  have three_eq : u (3 • (s - r)) = u (2 • (s - r)) := by
    have e : 3 • (s - r) + spot a b κ = (l + 2) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 3 + l = l + 3 by omega, show l + 3 = (l + 2) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + 2) • (s - r) + s) = !u (2 • (s - r)) := by
      have := congrArg (!·) sq2_r; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farSq2_odd hlt2).2 ⟨by omega, by omega⟩), h4] at h3
    have := congrArg (!·) h3; simpa using this
  have hlow_r : ∀ k, 1 ≤ k → k ≤ l →
      ((k • (s - r) + r : A) : A ⧸ K) ∈ farSq2 (s : A ⧸ K) r l := by
    intro k h1 h2
    rw [mem_farSq2_iff, mem_farSq_iff]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [r_s']
    refine ⟨⟨C.mem_far_r (k' + 1) |> fun h => by rwa [r_s'] at h,
      (C.odd' k' (l + 1)).symm, fun e => ?_⟩, (C.odd' k' (l + 2)).symm, fun e => ?_⟩
    · change k' • ((s : A ⧸ K) - r) + s = l • ((s : A ⧸ K) - r) + s at e
      have := C.inj (by omega) (by omega) (add_right_cancel e); omega
    · change k' • ((s : A ⧸ K) - r) + s = (l + 1) • ((s : A ⧸ K) - r) + s at e
      have := C.inj (by omega) hl (add_right_cancel e); omega
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]; abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ (hlow_r k h1 h2), hr _ ((C.mem_nearSq2 hlt2 (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 2 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    rw [odd_, hs _ ((C.mem_farSq2_odd h2).2 ⟨by omega, by omega⟩),
      hs _ ((C.mem_farSq2 h2).2 h1)] at h3
    rw [← h3, Bool.not_not]
  have step : ∀ i < m - 1, i ≠ l - 1 → i ≠ l → i ≠ l + 1 →
      u (((i + (m - l)) % (m - 1) + 1) • (s - r)) = !u ((i + 1) • (s - r)) := by
    intro i hi h1 h2 h3
    rcases Nat.lt_or_ge i l with h4 | h4
    · rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; congr 2; omega
    · rw [← high (i + 1) (by omega) (by omega),
        show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; congr 2; omega
  -- Helper: on a rotation of odd length `N` by `p` (coprime to `N`), if `g` flips everywhere except
  -- at one point `t`, then `g t = g ((t + p) % N)`.
  have flip_one : ∀ {g : ℕ → Bool} {t : ℕ}, t < N →
      (∀ j < N, j ≠ t → g ((j + p) % N) = !g j) → g t = g ((t + p) % N) := by
    intro g t ht go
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
        g ((t + p + k * p) % N) = (g ((t + p) % N) ^^ decide (k % 2 = 1)) := by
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
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases g ((t + p) % N) <;> rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases g ((t + p) % N) <;> rfl
    have h := walk (N - 1) le_rfl
    have end_eq : (t + p + (N - 1) * p) % N = t := by
      rw [show t + p + (N - 1) * p = t + N * p by
        have : p + (N - 1) * p = N * p := by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [add_assoc, this], Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    rw [end_eq, decide_eq_false (by omega), Bool.xor_false] at h
    exact h
  set t0 := (l - 1) / 3 with ht0
  have ht0_lt : t0 < N := by omega
  have ht0_next : ((t0 + p) % N) = 0 := by
    have : t0 + p = N := by omega
    rw [this, Nat.mod_self]
  -- Apply `flip_one` to each of the 3 residue classes mod 3.
  have c0 : u (l • (s - r)) = u (1 • (s - r)) := by
    have h := flip_one (g := fun j => u ((3 * j + 1) • (s - r))) ht0_lt fun j hj hne => by
      have hs' := step (3 * j) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + (m - l)) % (m - 1) = 3 * ((j + p) % N) := by
        rw [show 3 * j + (m - l) = 3 * (j + p) by omega, ← hN3, Nat.mul_mod_mul_left]
      rwa [e] at hs'
    simpa [ht0_next, show 3 * t0 + 1 = l by omega] using h
  have c1 : u ((l + 1) • (s - r)) = u (2 • (s - r)) := by
    have h := flip_one (g := fun j => u ((3 * j + 2) • (s - r))) ht0_lt fun j hj hne => by
      have hs' := step (3 * j + 1) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + 1 + (m - l)) % (m - 1) = 3 * ((j + p) % N) + 1 := by
        have hlt := Nat.mod_lt (j + p) hNpos
        rw [show 3 * j + 1 + (m - l) = 3 * (j + p) + 1 by omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + 1 =
            (3 * ((j + p) % N) + 1) + (m - 1) * ((j + p) / N) by rw [← hN3]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at hs'
    simpa [ht0_next, show 3 * t0 + 2 = l + 1 by omega] using h
  have c2 : u ((l + 2) • (s - r)) = u (3 • (s - r)) := by
    have h := flip_one (g := fun j => u ((3 * j + 3) • (s - r))) ht0_lt fun j hj hne => by
      have hs' := step (3 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + 2 + (m - l)) % (m - 1) = 3 * ((j + p) % N) + 2 := by
        have hlt := Nat.mod_lt (j + p) hNpos
        rw [show 3 * j + 2 + (m - l) = 3 * (j + p) + 2 by omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + 2 =
            (3 * ((j + p) % N) + 2) + (m - 1) * ((j + p) / N) by rw [← hN3]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at hs'
    simpa [ht0_next, show 3 * t0 + 3 = l + 2 by omega] using h
  -- Bridges give `u (1 d) = u (2 d) = u (3 d) = u ((l + 2) d) = !u (1 d)`, contradiction!
  have b01 : u ((l + 1) • (s - r)) = u (l • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, hω] at h1
    have h1' : u (0 + spot a b ω) = !u (l • (s - r)) := by rwa [zero_add]
    rw [even_] at h1'
    rw [h1'] at zero_eq
    have := congrArg (!·) zero_eq; simpa using this.symm
  have b02 : u ((l + 2) • (s - r)) = !u (1 • (s - r)) := by
    rw [← sq2_s]
    have := congrArg (!·) sq1_r; simpa using this.symm
  have contra : u (1 • (s - r)) = !u (1 • (s - r)) :=
    calc u (1 • (s - r)) = u (l • (s - r)) := c0.symm
      _ = u ((l + 1) • (s - r)) := b01.symm
      _ = u (2 • (s - r)) := c1
      _ = u (3 • (s - r)) := three_eq.symm
      _ = u ((l + 2) • (s - r)) := c2.symm
      _ = !u (1 • (s - r)) := b02
  cases u (1 • (s - r)) <;> simp at contra

/-- **A diagonal and one corner, with `gcd(m - l, m - 1) = 3`**: switching the two adjacent squares
at `(l + 1) (s - r)` and `(l + 2) (s - r)` merges the three red cycles and keeps the blue cycle
whole whenever `3 * min inv (m + 1 - inv) < m + 1`, where `inv * (m - l) ≡ 1 (mod m + 1)`. -/
theorem isHamiltonDecomposableInto_of_corner_red_three [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (hlt2 : l + 2 < m)
    (g3 : Nat.gcd (m - l) (m - 1) = 3) (cop : Nat.Coprime (m - l) (m + 1))
    (inv : ℕ) (hinv_lt : inv < m + 1) (hinv : (inv * (m - l)) % (m + 1) = 1)
    (hd : 3 * min inv (m + 1 - inv) < m + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have lt : l + 1 < m := by omega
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
      · rw [← h3] at g3 hinv
        have hm4 : m = 4 := by
          have : (m - 1).gcd (m - 1) = 3 := g3; rw [Nat.gcd_self] at this; omega
        subst hm4
        have : inv = 2 := by
          have : inv < 5 := hinv_lt
          interval_cases inv <;> simp at hinv ⊢
        subst this; omega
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
  have hlt3 : l + 3 < m := by
    by_contra hcon
    have hm : l + 3 = m := by omega
    have hinv3 : (inv * 3) % (m + 1) = 1 := by rwa [show m - l = 3 by omega] at hinv
    have h3m : 3 ∣ m - 1 := g3 ▸ Nat.gcd_dvd_right (m - l) (m - 1)
    rcases le_or_gt inv (m + 1 - inv) with hcase | hcase
    · have : 3 * inv < m + 1 := by rw [min_eq_left hcase] at hd; exact hd
      rw [mul_comm, Nat.mod_eq_of_lt this] at hinv3
      omega
    · set d := m + 1 - inv
      have hd_lt : 3 * d < m + 1 := by rw [min_eq_right hcase.le] at hd; exact hd
      have h1 : (inv * 3 + 3 * d) % (m + 1) = 0 := by
        rw [show inv * 3 + 3 * d = (m + 1) * 3 by omega, Nat.mul_mod_right]
      have h2 : (1 + 3 * d) % (m + 1) = 0 := by
        rw [← h1, Nat.add_mod (inv * 3), hinv3, Nat.add_mod_mod]
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
  obtain ⟨con₁, con₂⟩ := C.connectedSq2 st hlt2 hlt3 g3 cop inv hinv_lt hinv hd
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn', hG, inj, -, all, -⟩ :=
    exists_wheels_of_split hK six st (n := 2 * m) (by omega) (by omega) (sup_taken st)
      (disjoint_taken st) ((C.balanceSq2 hlt2).encard st) ((C.balanceSq2 hlt2).compl.encard st)
      con₁ con₂
  refine isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) ?_ ha hb six.ne turn' hG
    inj
  by_contra hh
  obtain ⟨u, su⟩ := W.exists_side (Bool.not_eq_true _ ▸ hh)
  have link : ∀ {x y : A}, y = P x ∨ y = P.symm x → u y = u x := fun {x y} h => by
    obtain ⟨e, d⟩ := Link.exists_dir h
    exact d.side su
  exact no_sideSq2 su C even hlt2 g3 hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
