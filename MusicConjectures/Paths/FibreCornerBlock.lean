module

public import MusicConjectures.Paths.FibreCorner

/-!
# Two steps equal to their own opposite: corner walk with arbitrary odd `gcd(m - l, m + 1) = g`

Generalizes `FibreCorner.lean` and `FibreCornerBlue5.lean` by switching `K` consecutive squares
`(l + 1) (s - r), …, (l + K) (s - r)` (`farBlock`, `nearBlock`), with `balanceBlock` proved by
induction on `K`.

- **`isHamiltonDecomposableInto_of_corner_blue_odd`**: for **any** odd `g ≥ 3`, when
  `gcd(m - l, m - 1) = 1`, `gcd(m - l, m + 1) = g`, and `(g - 2) * inv < m - 1` (where
  `inv * (m - l) ≡ 1 (mod m - 1)`), switching the `K = g - 2` consecutive squares splits the edges
  into three Hamilton cycles.

The first (red) colour breaks the rotation of `m - 1` places into `K + 1` arcs linked in the path
`a_K — a_0 — a_1 — … — a_{K-1}` (`red_constBlock`). The second (blue) colour splits into `g`
residue classes mod `g` on `{0, …, m}`; the `g - 1` bridges link all even classes in one chain,
all odd classes in another, join them at `g - 3` and `g - 2`, and attach `g - 1` to `1`
(`blue_constBlock`). Since `K` is odd, flip parity along the `K + 1` red arcs gives
`N - 1 - K * inv ≡ inv - 1 (mod 2)`, contradicting that `N = m - 1` is odd (`no_sideBlock`).

The method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B}

/-! ### Switching `K` consecutive squares `(l + 1) d, …, (l + K) d` -/

/-- Where the first colour takes the step `s`, after switching `(l + 1) d, …, (l + K) d`. -/
def farBlock (s r : B) (l K : ℕ) : Set B :=
  {x | x ∈ far s r l ∧ (∀ j, 1 ≤ j → j ≤ K → x ≠ (l + j) • (s - r)) ∧
    ∀ j, j < K → x ≠ (l + j) • (s - r) + s}

/-- Where the first colour takes the step `r`, after switching `(l + 1) d, …, (l + K) d`. -/
def nearBlock (s r : B) (l K : ℕ) : Set B :=
  {x | x ∈ near s r l ∨ (∃ j, 1 ≤ j ∧ j ≤ K ∧ x = (l + j) • (s - r)) ∨
    ∃ j, 1 ≤ j ∧ j ≤ K ∧ x = (l + j) • (s - r) + s}

theorem farBlock_zero (l : ℕ) : farBlock s r l 0 = far s r l := by
  ext x; simp [farBlock]

theorem nearBlock_zero (l : ℕ) : nearBlock s r l 0 = near s r l := by
  ext x; simp [nearBlock]

theorem mem_farBlock_succ {l K : ℕ} {x : B} :
    x ∈ farBlock s r l (K + 1) ↔
      x ∈ farBlock s r l K ∧ x ≠ (l + (K + 1)) • (s - r) ∧ x ≠ (l + K) • (s - r) + s := by
  simp only [farBlock, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun j hj1 hj2 => h2 j hj1 (by omega), fun j hj => h3 j (by omega)⟩,
      h2 (K + 1) (by omega) le_rfl, h3 K (by omega)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨h1, fun j hj1 hj2 => ?_, fun j hj => ?_⟩
    · rcases eq_or_lt_of_le hj2 with rfl | hj3
      · exact h4
      · exact h2 j hj1 (by omega)
    · rcases eq_or_lt_of_le (show j ≤ K by omega) with rfl | hj2
      · exact h5
      · exact h3 j hj2

theorem mem_nearBlock_succ {l K : ℕ} {x : B} :
    x ∈ nearBlock s r l (K + 1) ↔
      x ∈ nearBlock s r l K ∨ x = (l + (K + 1)) • (s - r) ∨ x = (l + (K + 1)) • (s - r) + s := by
  simp only [nearBlock, Set.mem_ofPred_eq]
  constructor
  · rintro (h1 | ⟨j, hj1, hj2, h3⟩ | ⟨j, hj1, hj2, h3⟩)
    · exact Or.inl (Or.inl h1)
    · rcases eq_or_lt_of_le hj2 with rfl | hj3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl (Or.inr (Or.inl ⟨j, hj1, by omega, h3⟩))
    · rcases eq_or_lt_of_le hj2 with rfl | hj3
      · exact Or.inr (Or.inr h3)
      · exact Or.inl (Or.inr (Or.inr ⟨j, hj1, by omega, h3⟩))
  · rintro ((h1 | ⟨j, hj1, hj2, h3⟩ | ⟨j, hj1, hj2, h3⟩) | h4 | h5)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, hj1, by omega, h3⟩)
    · exact Or.inr (Or.inr ⟨j, hj1, by omega, h3⟩)
    · exact Or.inr (Or.inl ⟨K + 1, by omega, le_rfl, h4⟩)
    · exact Or.inr (Or.inr ⟨K + 1, by omega, le_rfl, h5⟩)

namespace Corner

variable {m l : ℕ} (C : Corner s r m l)

include C

theorem mem_farBlock {K j : ℕ} (hj : j < m) :
    j • (s - r) ∈ farBlock s r l K ↔ l + K < j := by
  simp only [farBlock, Set.mem_ofPred_eq, C.mem_far hj]
  constructor
  · rintro ⟨h1, h2, _⟩
    by_contra h3
    exact h2 (j - l) (by omega) (by omega) (by rw [show l + (j - l) = j by omega])
  · intro h1
    refine ⟨by omega, fun k hk1 hk2 e => ?_, fun k _ e => C.odd' (l + k) j e⟩
    have := C.inj hj (by omega) e; omega

theorem mem_farBlock_odd {K j : ℕ} (hK : l + K < m) (hj : j < m) :
    j • (s - r) + s ∈ farBlock s r l K ↔ ∀ k, k < K → j ≠ l + k := by
  simp only [farBlock, Set.mem_ofPred_eq, C.mem_far_odd, true_and]
  constructor
  · rintro ⟨_, h2⟩ k hk e
    exact h2 k hk (by rw [e])
  · intro h
    refine ⟨fun k _ _ e => C.odd' j (l + k) e.symm, fun k hk e => ?_⟩
    exact h k hk (C.inj hj (by omega) (add_right_cancel e))

theorem mem_nearBlock {K j : ℕ} (hK : l + K < m) (hj : j < m) :
    j • (s - r) ∈ nearBlock s r l K ↔ 1 ≤ j ∧ j ≤ l + K := by
  simp only [nearBlock, Set.mem_ofPred_eq, C.mem_near hj]
  constructor
  · rintro (h | ⟨k, hk1, hk2, e⟩ | ⟨k, _, _, e⟩)
    · omega
    · have := C.inj hj (by omega) e; omega
    · exact absurd e (C.odd' (l + k) j)
  · intro ⟨h1, h2⟩
    rcases le_or_gt j l with h3 | h3
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr (Or.inl ⟨j - l, by omega, by omega, by rw [show l + (j - l) = j by omega]⟩)

theorem mem_nearBlock_odd {K j : ℕ} (hK : l + K < m) (hj : j < m) :
    j • (s - r) + s ∈ nearBlock s r l K ↔ l ≤ j ∧ j ≤ l + K := by
  have hl := C.lt
  simp only [nearBlock, Set.mem_ofPred_eq, C.mem_near_odd hj]
  constructor
  · rintro (rfl | ⟨k, _, _, e⟩ | ⟨k, hk1, hk2, e⟩)
    · omega
    · exact absurd e.symm (C.odd' j (l + k))
    · have := C.inj hj (by omega) (add_right_cancel e); omega
  · intro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h3
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j - l, by omega, by omega, by rw [show l + (j - l) = j by omega]⟩)

open Classical in
/-- Two edges of each colour at each place, after switching `K` consecutive squares. -/
theorem balanceBlock {K : ℕ} (hK : l + K < m) :
    Balanced s r (farBlock s r l K) (nearBlock s r l K) := by
  have h0 := C.pos
  induction K with
  | zero => rw [farBlock_zero, nearBlock_zero]; exact C.balance
  | succ K ih =>
    have hK' : l + K < m := by omega
    have hbal := ih hK'
    intro x
    have h := hbal x
    have f1 : (l + (K + 1)) • (s - r) ∈ farBlock s r l K := (C.mem_farBlock hK).2 (by omega)
    have f2 : (l + K) • (s - r) + s ∈ farBlock s r l K :=
      (C.mem_farBlock_odd hK' (by omega)).2 fun k hk => by omega
    have n1 : (l + (K + 1)) • (s - r) ∉ nearBlock s r l K := by
      rw [C.mem_nearBlock hK' hK]; omega
    have n2 : (l + (K + 1)) • (s - r) + s ∉ nearBlock s r l K := by
      rw [C.mem_nearBlock_odd hK' hK]; omega
    have sub1 : (l + (K + 1)) • (s - r) + s - s = (l + (K + 1)) • (s - r) :=
      add_sub_cancel_right _ _
    have sub2 : (l + K) • (s - r) + s + s - s = (l + K) • (s - r) + s := add_sub_cancel_right _ _
    have sub3 : (l + (K + 1)) • (s - r) + r = (l + K) • (s - r) + s := by
      rw [show l + (K + 1) = (l + K) + 1 by omega, r_s']
    have sub4 : (l + (K + 1)) • (s - r) + s + r - r = (l + (K + 1)) • (s - r) + s :=
      add_sub_cancel_right _ _
    have eq_corner : (l + (K + 1)) • (s - r) + s + r = (K + 1) • (s - r) := by
      rw [C.add_close, show l + (K + 1) + m - l = (K + 1) + m by omega, add_smul, C.full, add_zero]
    have eq_other : (l + K) • (s - r) + s + s = (K + 1) • (s - r) := by
      rw [C.s_s (by omega), show l + K + 1 - l = K + 1 by omega]
    have dU : (if x ∈ farBlock s r l (K + 1) then (1 : ℕ) else 0) +
        (if x = (l + (K + 1)) • (s - r) ∨ x = (l + K) • (s - r) + s then 1 else 0) =
        if x ∈ farBlock s r l K then 1 else 0 := by
      rw [mem_farBlock_succ]
      by_cases h1 : x = (l + (K + 1)) • (s - r)
      · subst h1; simp [f1]
      · by_cases h2 : x = (l + K) • (s - r) + s
        · subst h2; simp [f2]
        · simp [h1, h2]
    have dV : (if x ∈ nearBlock s r l (K + 1) then (1 : ℕ) else 0) =
        (if x ∈ nearBlock s r l K then 1 else 0) +
        (if x = (l + (K + 1)) • (s - r) ∨ x = (l + (K + 1)) • (s - r) + s then 1 else 0) := by
      rw [mem_nearBlock_succ]
      by_cases h1 : x = (l + (K + 1)) • (s - r)
      · subst h1; simp [n1]
      · by_cases h2 : x = (l + (K + 1)) • (s - r) + s
        · subst h2; simp [n2]
        · simp [h1, h2]
    have dUs : (if x - s ∈ farBlock s r l (K + 1) then (1 : ℕ) else 0) +
        (if x = (l + (K + 1)) • (s - r) + s ∨ x = (K + 1) • (s - r) then 1 else 0) =
        if x - s ∈ farBlock s r l K then 1 else 0 := by
      rw [mem_farBlock_succ]
      by_cases h1 : x = (l + (K + 1)) • (s - r) + s
      · subst h1; simp [sub1, f1]
      · by_cases h2 : x = (K + 1) • (s - r)
        · subst h2; rw [← eq_other]; simp [sub2, f2]
        · have h1' : x - s ≠ (l + (K + 1)) • (s - r) := fun e => h1 (sub_eq_iff_eq_add.1 e)
          have h2' : x - s ≠ (l + K) • (s - r) + s := fun e => h2 (by
            rw [sub_eq_iff_eq_add.1 e, eq_other])
          simp [h1, h2, h1', h2']
    have dVr : (if x - r ∈ nearBlock s r l (K + 1) then (1 : ℕ) else 0) =
        (if x - r ∈ nearBlock s r l K then 1 else 0) +
        (if x = (l + K) • (s - r) + s ∨ x = (K + 1) • (s - r) then 1 else 0) := by
      rw [mem_nearBlock_succ]
      by_cases h1 : x = (l + K) • (s - r) + s
      · subst h1
        have : (l + K) • (s - r) + s - r = (l + (K + 1)) • (s - r) := by rw [← sub3]; abel
        simp [this, n1]
      · by_cases h2 : x = (K + 1) • (s - r)
        · subst h2; rw [← eq_corner]; simp [sub4, n2]
        · have h1' : x - r ≠ (l + (K + 1)) • (s - r) := fun e => h1 (by
            rw [sub_eq_iff_eq_add.1 e, sub3])
          have h2' : x - r ≠ (l + (K + 1)) • (s - r) + s := fun e => h2 (by
            rw [sub_eq_iff_eq_add.1 e, eq_corner])
          simp [h1, h2, h1', h2']
    have e_pos : (if x = (l + (K + 1)) • (s - r) ∨ x = (l + (K + 1)) • (s - r) + s then (1 : ℕ) else 0) +
        (if x = (l + K) • (s - r) + s ∨ x = (K + 1) • (s - r) then 1 else 0) =
        (if x = (l + (K + 1)) • (s - r) ∨ x = (l + K) • (s - r) + s then 1 else 0) +
        (if x = (l + (K + 1)) • (s - r) + s ∨ x = (K + 1) • (s - r) then 1 else 0) := by
      have ne12 : (l + (K + 1)) • (s - r) ≠ (l + K) • (s - r) + s := C.odd' (l + K) (l + (K + 1))
      have ne13 : (l + (K + 1)) • (s - r) ≠ (l + (K + 1)) • (s - r) + s :=
        C.odd' (l + (K + 1)) (l + (K + 1))
      have ne14 : (l + (K + 1)) • (s - r) ≠ (K + 1) • (s - r) := fun e => by
        have := C.inj hK (by omega) e; omega
      have ne23 : (l + K) • (s - r) + s ≠ (l + (K + 1)) • (s - r) + s := fun e => by
        have := C.inj (by omega) hK (add_right_cancel e); omega
      have ne24 : (l + K) • (s - r) + s ≠ (K + 1) • (s - r) := (C.odd' (l + K) (K + 1)).symm
      have ne34 : (l + (K + 1)) • (s - r) + s ≠ (K + 1) • (s - r) :=
        (C.odd' (l + (K + 1)) (K + 1)).symm
      by_cases h1 : x = (l + (K + 1)) • (s - r)
      · subst h1; simp [ne12, ne13, ne14]
      · by_cases h2 : x = (l + K) • (s - r) + s
        · subst h2; simp [h1, ne23, ne24]
        · by_cases h3 : x = (l + (K + 1)) • (s - r) + s
          · subst h3; simp [h1, h2, ne34]
          · by_cases h4 : x = (K + 1) • (s - r)
            · subst h4; simp [ne14.symm, ne24.symm, ne34.symm]
            · simp [h1, h2, h3]
    omega

variable {α : Type*} {F : B → α}

/-- The first colour after switching `K` consecutive squares, when `gcd(m - l, m - 1) = 1` and
`K * inv < m - 1`. -/
theorem red_constBlock {K : ℕ} (hK : l + K < m) (hKpos : 0 < K)
    (cop : Nat.Coprime (m - l) (m - 1))
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hKinv : K * inv < m - 1)
    (hs : ∀ x ∈ farBlock s r l K, F (x + s) = F x)
    (hr : ∀ x ∈ nearBlock s r l K, F (x + r) = F x) (x : B) :
    F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
  have sq_s : ∀ j, 1 ≤ j → j ≤ K → F ((l + (j - 1)) • (s - r) + s) = F ((l + j) • (s - r)) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r)) (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
    have e : (l + j) • (s - r) + r = (l + (j - 1)) • (s - r) + s := by
      rw [show l + j = (l + (j - 1)) + 1 by omega, r_s']
    rwa [e] at h
  have sq_r : ∀ j, 1 ≤ j → j ≤ K → F (j • (s - r)) = F ((l + j) • (s - r) + s) := by
    intro j hj1 hj2
    have h := hr ((l + j) • (s - r) + s) (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    rwa [C.add_close, show l + j + m - l = j + m by omega, add_smul, C.full, add_zero] at h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (Or.inl (Or.inr rfl))
    rw [neg_add_cancel, C.neg_r] at h
    have h1 := sq_s 1 le_rfl hKpos
    simp only [Nat.sub_self, add_zero] at h1
    exact h.trans h1
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    have hkr : k • (s - r) + r ∈ farBlock s r l K := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s', C.mem_farBlock_odd hK (by omega)]
      intro j _ e; omega
    rw [← C.add_close, add_right_comm, hs _ hkr,
      hr _ ((C.mem_nearBlock hK (by omega)).2 ⟨h1, by omega⟩)]
  have high : ∀ k, l + K < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farBlock_odd hK h2).2 fun j hj => by omega),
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
  let g : ℕ → α := fun t => F (((t * p) % N + 1) • (s - r))
  have step : ∀ t < N, (∀ j, j ≤ K → (t * p) % N ≠ l - 1 + j) → g ((t + 1) % N) = g t := by
    intro t ht havoid
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ (by omega)
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le K)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (show i + p < N by omega)]
      congr 2; omega
    · have hgt : l + K < i + 1 := by
        by_contra hcon
        exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  have arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ K → (t * p) % N ≠ l - 1 + j) → g b = g a := by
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
  have pos_j : ∀ j, 1 ≤ j → j ≤ K → ((j * inv - 1) * p) % N = l - 1 + j := by
    intro j hj1 hj2
    have hlt : j * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv hj2) hKinv
    have hjpos : 0 < j * inv := Nat.mul_pos (by omega) inv_pos
    have : NeZero N := ⟨by omega⟩
    have e : (((j * inv - 1) * p : ℕ) : ZMod N) = ((l - 1 + j : ℕ) : ZMod N) := by
      have z1 : (((j * inv - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = ((j : ℕ) : ZMod N) := by
        rw [← Nat.cast_add, show (j * inv - 1) * p + p = j * (inv * p) by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hjpos]; ring,
          ← ZMod.natCast_mod, Nat.mul_mod, hinv, mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      have z2 : ((l - 1 + j : ℕ) : ZMod N) + (p : ZMod N) = ((j : ℕ) : ZMod N) := by
        rw [← Nat.cast_add, show l - 1 + j + p = j + N by omega, ← ZMod.natCast_mod,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((j * inv - 1) * p) % N = (l - 1 + j) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l - 1 + j < N by omega)] at h3
  have avoid : ∀ u < N, u ≠ N - 1 → (∀ j, 1 ≤ j → j ≤ K → u ≠ j * inv - 1) →
      ∀ j, j ≤ K → (u * p) % N ≠ l - 1 + j := by
    intro u hu hN' hjs j hj e
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hN' (inj u hu (N - 1) (by omega) (by simpa [pos_l] using e))
    · have hlt : j * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv hj) hKinv
      exact hjs j hjpos hj (inj u hu (j * inv - 1) (by omega) (e.trans (pos_j j hjpos hj).symm))
  have arc_k : ∀ k < K, ∀ t, k * inv ≤ t → t < (k + 1) * inv → g t = g ((k + 1) * inv - 1) := by
    intro k hk t h1 h2
    have hle : (k + 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
    exact (arc t ((k + 1) * inv - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) fun j hj1 hj2 e => by
        rcases le_or_gt j (k + 1) with hle' | hgt'
        · rcases eq_or_lt_of_le hle' with rfl | hlt'
          · omega
          · have : j * inv ≤ k * inv := Nat.mul_le_mul_right inv (by omega)
            have : 0 < j * inv := Nat.mul_pos (by omega) inv_pos
            omega
        · have : (k + 1) * inv + inv ≤ j * inv := by
            have := Nat.mul_le_mul_right inv (show k + 2 ≤ j by omega)
            linarith
          have : 0 < j * inv := Nat.mul_pos (by omega) inv_pos
          omega).symm
  have arc_last : ∀ t, K * inv ≤ t → t < N → g t = g (N - 1) := fun t h1 h2 =>
    (arc t (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) fun j hj1 hj2 e => by
        have hle := Nat.mul_le_mul_right inv hj2
        have hpos := Nat.mul_pos (show 0 < j by omega) inv_pos
        omega).symm
  have g_chain : ∀ k < K, g (k * inv) = g (inv - 1) := by
    intro k
    induction k with
    | zero => intro _; simpa using arc_k 0 hKpos 0 (by simp) (by omega)
    | succ k ih =>
      intro hk
      have he : g (k * inv) = g ((k + 2) * inv - 1) := by
        dsimp only [g]
        have hlt1 : k * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
        have hk_pos : (k * inv * p) % N = k := by
          rw [mul_assoc, Nat.mul_mod, hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hk_pos, pos_j (k + 2) (by omega) (by omega)]
        simpa [show l - 1 + (k + 2) + 1 = l + (k + 1) + 1 by omega] using
          bj (k + 1) (by omega) (by omega)
      have ha : g ((k + 1) * inv) = g ((k + 2) * inv - 1) :=
        arc_k (k + 1) hk ((k + 1) * inv) le_rfl (by
          have := Nat.mul_lt_mul_of_pos_right (show k + 1 < k + 2 by omega) inv_pos; exact this)
      exact ha.trans (he.symm.trans (ih (by omega)))
  have e_last : g (N - 1) = g (inv - 1) := by
    dsimp only [g]
    rw [pos_l, show l - 1 + 1 = l by omega, show inv - 1 = 1 * inv - 1 by simp,
      pos_j 1 le_rfl hKpos, show l - 1 + 1 + 1 = l + 1 by omega]
    exact b0
  have g_all : ∀ t < N, g t = g (inv - 1) := fun t ht => by
    rcases le_or_gt (K * inv) t with h | h
    · exact (arc_last t h ht).trans e_last
    · set k := t / inv
      have hk : k < K := (Nat.div_lt_iff_lt_mul inv_pos).2 h
      have h1 : k * inv ≤ t := Nat.div_mul_le_self t inv
      have h2 : t < (k + 1) * inv := by
        have := Nat.lt_div_mul_add (a := t) inv_pos
        rw [Nat.add_mul, one_mul]
        exact this
      exact (arc_k k hk t h1 h2).trans ((arc_k k hk (k * inv) le_rfl (by
        have := Nat.mul_lt_mul_of_pos_right (show k < k + 1 by omega) inv_pos; exact this)).symm.trans
        (g_chain k hk))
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
      rw [htp, show k - 1 + 1 = k by omega, show inv - 1 = 1 * inv - 1 by simp,
        pos_j 1 le_rfl hKpos, show l - 1 + 1 + 1 = l + 1 by omega] at h'
      exact h'
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases hlt : j < l + K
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

/-- The second colour after switching `K = g - 2` consecutive squares, when
`gcd(m - l, m + 1) = g` (odd, `g ≥ 3`). -/
theorem blue_constBlock {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m + 1) = g)
    (hs : ∀ x ∉ farBlock s r l (g - 2), F (x + s) = F x)
    (hr : ∀ x ∉ nearBlock s r l (g - 2), F (x + r) = F x)
    (x : B) : F x = F ((l + 1) • (s - r)) := by
  set K := g - 2 with hKdef
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have dM : g ∣ m + 1 := gM ▸ Nat.gcd_dvd_right (m - l) (m + 1)
  have hlt : l + 1 < m := C.lt
  have hpos : 0 < l := C.pos
  have hge_g : g ≤ m - l := Nat.le_of_dvd (by omega) dP
  have hK : l + K < m := by omega
  have hK1 : l + K + 1 < m := by omega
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
  have hNg : g * N = m + 1 := by rw [mul_comm, Nat.div_mul_cancel dM]
  have hpg : g * p = m - l := by rw [mul_comm, Nat.div_mul_cancel dP]
  have hNpos : 0 < N := by
    by_contra h
    have h0' : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0', mul_zero] at hNg; omega
  have far_ : ∀ k ≤ l + K, F (k • (s - r) + s) = F (k • (s - r)) := fun k hk =>
    hs _ fun h2 => by have := (C.mem_farBlock (by omega)).1 h2; omega
  have far_odd : ∀ k, l ≤ k → k < l + K → F (k • (s - r) + s + s) = F (k • (s - r) + s) :=
    fun k h1 h2 => hs _ fun h3 => (C.mem_farBlock_odd hK (by omega)).1 h3 (k - l) (by omega)
      (by omega)
  have near_ : ∀ k, l + K < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearBlock hK (by omega)]; omega
    · rw [C.mem_nearBlock hK h2]; omega
  have step : ∀ i < m + 1, (∀ j, j ≤ K + 1 → i ≠ l + j) →
      F (((i + (m - l)) % (m + 1)) • (s - r)) = F (i • (s - r)) := by
    intro i hi havoid
    rcases Nat.lt_or_ge i l with h6 | h6
    · rw [← far_ i (by omega), ← hr (i • (s - r) + s) (by
        rw [C.mem_nearBlock_odd hK (by omega)]; omega), C.add_close, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have hnr' : i • (s - r) + r ∉ nearBlock s r l K := by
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
      have hgt : l + K < i := by
        by_contra hcon; exact havoid (i - l) (by omega) (by omega)
      rw [← near_ i hgt (by omega), ← hr _ hnr', C.r_r (by omega),
        show i + (m - l) = i - l - 1 + (m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have class_const : ∀ (rem : ℕ), rem < g →
      ∀ (j₁ j₂ : ℕ), j₁ < N → j₂ < N →
      F ((g * j₁ + rem) • (s - r)) = F ((g * j₂ + rem) • (s - r)) := by
    intro rem hrem
    have ⟨t, ht, huniq⟩ : ∃ t < N, ∀ j < N, j ≠ t →
        ∀ q, q ≤ K + 1 → g * j + rem ≠ l + q := by
      rcases eq_or_lt_of_le (show rem ≤ g - 1 by omega) with rfl | hlt_r
      · refine ⟨(l + 1) / g - 1, by
          have : g ≤ l + 1 := Nat.le_of_dvd (by omega) dL
          have : l + 1 < m + 1 := by omega
          have hq : (l + 1) / g < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
          omega, fun j hj hne q hq e => ?_⟩
        have hl1 : g * ((l + 1) / g) = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
        have hq0 : q = 0 := by
          have h1 : (g * j + (g - 1)) % g = g - 1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have h2 : (l + q) % g = (g - 1 + q) % g := by
            rw [show l + q = g * ((l + 1) / g - 1) + (g - 1 + q) by
              have : g ≤ l + 1 := Nat.le_of_dvd (by omega) dL
              have : g * ((l + 1) / g - 1) + g = g * ((l + 1) / g) := by
                rw [← Nat.mul_succ, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (by omega) dL) (by omega))]
              omega, Nat.mul_add_mod]
          rw [e, h2] at h1
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · rfl
          · have : (g - 1 + q) % g = q - 1 := by
              rw [show g - 1 + q = g + (q - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
            omega
        subst hq0
        have : g * (j + 1) = g * ((l + 1) / g) := by
          rw [hl1, Nat.mul_add, mul_one]; omega
        have := Nat.eq_of_mul_eq_mul_left (by omega) this
        omega
      · refine ⟨(l + 1) / g, by
          have : l + 1 < m + 1 := by omega
          exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith), fun j hj hne q hq e => ?_⟩
        have hl1 : g * ((l + 1) / g) = l + 1 := by rw [mul_comm, Nat.div_mul_cancel dL]
        have hq_eq : q = rem + 1 := by
          have h1 : (g * j + rem) % g = rem := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have h2 : (l + q) % g = (g - 1 + q) % g := by
            rw [show l + q = g * ((l + 1) / g - 1) + (g - 1 + q) by
              have : g ≤ l + 1 := Nat.le_of_dvd (by omega) dL
              have : g * ((l + 1) / g - 1) + g = g * ((l + 1) / g) := by
                rw [← Nat.mul_succ, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (by omega) dL) (by omega))]
              omega, Nat.mul_add_mod]
          rw [e, h2] at h1
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · rw [add_zero, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [show g - 1 + q = g + (q - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at h1
            omega
        have : g * j = g * ((l + 1) / g) := by omega
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega) this)
    have hconst := const_of_rotation (t := t) (t' := t)
      (f := fun j => F ((g * j + rem) • (s - r))) cop ht
      (fun j hj h1 _ => by
        have h := step (g * j + rem) (by nlinarith) (huniq j hj h1)
        have e : (g * j + rem + (m - l)) % (m + 1) = g * ((j + p) % N) + rem := by
          have hlt' := Nat.mod_lt (j + p) hNpos
          rw [show g * j + rem + (m - l) = g * (j + p) + rem by
            rw [← hpg]; ring]
          conv_lhs => rw [← Nat.div_add_mod (j + p) N]
          rw [show g * (N * ((j + p) / N) + (j + p) % N) + rem =
              (g * ((j + p) % N) + rem) + (m + 1) * ((j + p) / N) by rw [← hNg]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
        rwa [e] at h) rfl
    intro j₁ j₂ h1 h2
    exact (hconst j₁ h1).trans (hconst j₂ h2).symm
  -- Helper: equality modulo `g` implies equal `F`.
  have mod_eq : ∀ k₁ k₂, k₁ < m + 1 → k₂ < m + 1 → k₁ % g = k₂ % g →
      F (k₁ • (s - r)) = F (k₂ • (s - r)) := by
    intro k₁ k₂ h1 h2 hmod
    have hr1 : k₁ = g * (k₁ / g) + k₁ % g := (Nat.div_add_mod k₁ g).symm
    have hr2 : k₂ = g * (k₂ / g) + k₂ % g := (Nat.div_add_mod k₂ g).symm
    have hd1 : k₁ / g < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    have hd2 : k₂ / g < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    rw [hr1, hr2, ← hmod]
    exact class_const (k₁ % g) (Nat.mod_lt _ (by omega)) _ _ hd1 hd2
  -- Bridges: `l + j ≡ j + 1 (mod g)` for `0 ≤ j < K`, and `l + K ≡ l + K + 1 (mod g)`.
  have b_step : ∀ j < K, F ((l + j) • (s - r)) = F ((j + 1) • (s - r)) := fun j hj => by
    rw [← far_ (l + j) (by omega), ← far_odd (l + j) (by omega) (by omega),
      C.s_s (by omega), show l + j + 1 - l = j + 1 by omega]
  have b_last : F ((l + K) • (s - r)) = F ((l + K + 1) • (s - r)) := by
    have h1 := near_ (l + K + 1) (by omega) (by omega)
    rw [r_s'] at h1
    rw [← h1, far_ (l + K) le_rfl]
  have hl1_mod : (l + 1) % g = 0 := Nat.mod_eq_zero_of_dvd dL
  -- Every residue class `r < g` equals `F ((l + 1) • d)`:
  have bridge_step : ∀ q, q + 3 < g →
      F ((q + 2) • (s - r)) = F (q • (s - r)) := by
    intro q hq'
    have e1 : F (q • (s - r)) = F ((l + (q + 1)) • (s - r)) :=
      mod_eq q (l + (q + 1)) (by omega) (by omega) (by
        rw [show l + (q + 1) = (l + 1) + q by omega, Nat.add_mod, hl1_mod, zero_add, Nat.mod_mod])
    have e2 : F ((l + (q + 1)) • (s - r)) = F ((q + 2) • (s - r)) :=
      b_step (q + 1) (by omega)
    exact (e1.trans e2).symm
  have even_cls : ∀ k, 2 * k < g - 1 → F ((2 * k) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact mod_eq 0 (l + 1) (by omega) (by omega) (by rw [Nat.zero_mod, hl1_mod])
    | succ k ih =>
      intro hk
      have := bridge_step (2 * k) (by omega)
      rw [show 2 * k + 2 = 2 * (k + 1) by omega] at this
      exact this.trans (ih (by omega))
  -- Bridge from even class `K - 1 = g - 3` to odd class `K = g - 2`:
  have hK_eq_even : F (K • (s - r)) = F ((l + 1) • (s - r)) := by
    have e1 : F ((K - 1) • (s - r)) = F ((l + K) • (s - r)) :=
      mod_eq (K - 1) (l + K) (by omega) (by omega) (by
        rw [show l + K = (l + 1) + (K - 1) by omega, Nat.add_mod, hl1_mod, zero_add, Nat.mod_mod])
    have e2 : F ((l + K + 1) • (s - r)) = F (K • (s - r)) :=
      mod_eq (l + K + 1) K (by omega) (by omega) (by
        rw [show l + K + 1 = (l + 1) + K by omega, Nat.add_mod, hl1_mod, zero_add, Nat.mod_mod])
    have hev : F ((K - 1) • (s - r)) = F ((l + 1) • (s - r)) := by
      have := even_cls ((K - 1) / 2) (by omega)
      rwa [show 2 * ((K - 1) / 2) = K - 1 by omega] at this
    exact e2.symm.trans (b_last.symm.trans (e1.symm.trans hev))
  have odd_cls : ∀ k, 2 * k + 1 ≤ K → F ((2 * k + 1) • (s - r)) = F ((l + 1) • (s - r)) := by
    intro k hk
    have desc : ∀ t j, (K - (2 * j + 1)) / 2 = t → 2 * j + 1 ≤ K →
        F ((2 * j + 1) • (s - r)) = F (K • (s - r)) := by
      intro t
      induction t with
      | zero =>
        intro j ht hj
        rw [show 2 * j + 1 = K by omega]
      | succ t ih =>
        intro j ht hj
        have hb := bridge_step (2 * j + 1) (by omega)
        have h' := ih (j + 1) (by omega) (by omega)
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] at h'
        exact hb.symm.trans h'
    exact (desc ((K - (2 * k + 1)) / 2) k rfl hk).trans hK_eq_even
  have h1_0 : F (1 • (s - r)) = F ((l + 1) • (s - r)) := odd_cls 0 (by omega)
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    set rem := k % g
    have hrem : rem < g := Nat.mod_lt _ (by omega)
    rw [mod_eq k rem (by omega) (by omega) (by rw [Nat.mod_eq_of_lt hrem])]
    rcases eq_or_lt_of_le (show rem ≤ g - 1 by omega) with hrem_eq | hlt_r
    · rw [hrem_eq]
      have hl_mod : F ((g - 1) • (s - r)) = F (l • (s - r)) :=
        mod_eq (g - 1) l (by omega) (by omega) (by
          rw [Nat.mod_eq_of_lt (show g - 1 < g by omega)]
          have : g ∣ l + 1 := dL
          obtain ⟨q, hq⟩ := this
          have hqpos : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | h' <;> omega
          rw [show l = g * (q - 1) + (g - 1) by
            have h1 := Nat.mul_sub_left_distrib g q 1
            rw [mul_one] at h1
            have h2 : g ≤ g * q := Nat.le_mul_of_pos_right g hqpos
            omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (show g - 1 < g by omega)])
      have hb0 : F (l • (s - r)) = F (1 • (s - r)) := by simpa using b_step 0 (by omega)
      exact hl_mod.trans (hb0.trans h1_0)
    · rcases Nat.mod_two_eq_zero_or_one rem with hpar | hpar
      · have := even_cls (rem / 2) (by omega)
        rwa [show 2 * (rem / 2) = rem by omega] at this
      · have := odd_cls (rem / 2) (by omega)
        rwa [show 2 * (rem / 2) + 1 = rem by omega] at this
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases hlt' : j ≤ l + K
    · rcases Nat.lt_or_ge j l with h1 | h1
      · rw [far_ j (by omega), even_]
      · rw [far_ j hlt', even_]
    · rw [← hr _ (by rw [C.mem_nearBlock_odd hK hj]; omega), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `K = g - 2` consecutive
squares, for any odd `g ≥ 3`. -/
theorem connectedBlock {g : ℕ} (st : Steps s r) (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (cop : Nat.Coprime (m - l) (m - 1)) (gM : Nat.gcd (m - l) (m + 1) = g)
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hKinv : (g - 2) * inv < m - 1) :
    (taken s r (farBlock s r l (g - 2)) (nearBlock s r l (g - 2))).Connected ∧
      (taken s r (farBlock s r l (g - 2))ᶜ (nearBlock s r l (g - 2))ᶜ).Connected := by
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have hge_g : g ≤ m - l := Nat.le_of_dvd (by have := C.lt; omega) dP
  have hK : l + (g - 2) < m := by omega
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constBlock hK (by omega) cop inv hinv_lt hinv hKinv
      (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constBlock hg hodd gM (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **The first tour closes at `a` or `b`** after switching `K` odd consecutive squares:
flip parity along the `K + 1` red arcs gives `N - 1 - K * inv ≡ inv - 1 (mod 2)`, contradicting
that `N = m - 1` is odd. -/
theorem no_sideBlock {K : ℕ} {G : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool}
    (su : Side a b P u) (C : Corner (s : A ⧸ G) (r : A ⧸ G) m l) (even : m % 2 = 0)
    (hK : l + K < m) (hKpos : 0 < K) (hKodd : K % 2 = 1)
    (cop : Nat.Coprime (m - l) (m - 1))
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hKinv : K * inv < m - 1) {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ G) ∈ farBlock (s : A ⧸ G) r l K → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ G) ∈ nearBlock (s : A ⧸ G) r l K → u (z + r) = u z) : False := by
  have hl := C.lt
  have h0 := C.pos
  set N := m - 1 with hN
  set p := m - l with hp
  have inv_pos : 0 < inv := by
    by_contra h; rw [show inv = 0 by omega, zero_mul, Nat.zero_mod] at hinv; omega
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
    have h1 := sq_s 1 le_rfl hKpos
    simp only [Nat.sub_self, add_zero] at h1
    rw [h, ← h1, hneg, Bool.not_not]
  have top_eq : u ((K + 1) • (s - r)) = u (K • (s - r)) := by
    have e : (K + 1) • (s - r) + spot a b κ = (l + K) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show K + 1 + l = (l + K) + 1 by omega, succ_nsmul]; abel
    have h3 := congrArg u e
    have h4 : u ((l + K) • (s - r) + s) = !u (K • (s - r)) := by
      have := congrArg (!·) (sq_r K hKpos le_rfl); simpa using this.symm
    rw [odd_, hs _ ((C.mem_farBlock_odd hK (by omega)).2 fun j hj => by omega), h4] at h3
    have := congrArg (!·) h3; simpa using this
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
    rw [odd_, hs _ ((C.mem_farBlock_odd hK h2).2 fun j hj => by omega),
      hs _ ((C.mem_farBlock h2).2 h1)] at h3
    rw [← h3, Bool.not_not]
  have b0 : u (l • (s - r)) = u ((l + 1) • (s - r)) := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, hω] at h1
    have h1' : u (0 + spot a b ω) = !u (l • (s - r)) := by rwa [zero_add]
    rw [even_] at h1'
    rw [h1'] at zero_eq; have := congrArg (!·) zero_eq; simpa using this
  have bj : ∀ j, 1 ≤ j → j < K → u ((l + j + 1) • (s - r)) = !u (j • (s - r)) := by
    intro j hj1 hj2
    have h1 := sq_r j hj1 hj2.le
    have h2 := sq_s (j + 1) (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega] at h2
    rw [show l + j + 1 = l + (j + 1) by omega, ← h2]
    have := congrArg (!·) h1; simpa using this.symm
  let g : ℕ → Bool := fun t => u (((t * p) % N + 1) • (s - r))
  have step : ∀ t < N, (∀ j, j ≤ K → (t * p) % N ≠ l - 1 + j) → g ((t + 1) % N) = !g t := by
    intro t ht havoid
    dsimp only [g]
    set i := (t * p) % N
    have hi : i < N := Nat.mod_lt _ (by omega)
    have e : ((t + 1) % N * p) % N = (i + p) % N := by
      rw [Nat.mod_mul_mod, show (t + 1) * p = t * p + p by ring, Nat.mod_add_mod]
    rw [e]
    rcases Nat.lt_or_ge i l with h5 | h5
    · have hne : i ≠ l - 1 := by simpa using havoid 0 (Nat.zero_le K)
      rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (show i + p < N by omega)]
      congr 3; omega
    · have hgt : l + K < i + 1 := by
        by_contra hcon; exact havoid (i + 1 - l) (by omega) (by omega)
      rw [← high (i + 1) hgt (by omega),
        show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 3; omega
  have flip_arc : ∀ a b, a ≤ b → b < N →
      (∀ t, a ≤ t → t < b → ∀ j, j ≤ K → (t * p) % N ≠ l - 1 + j) →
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
        rcases Nat.mod_two_eq_zero_or_one (b - a) with h1 | h1
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases g a <;> rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases g a <;> rfl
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
  have pos_j : ∀ j, 1 ≤ j → j ≤ K → ((j * inv - 1) * p) % N = l - 1 + j := by
    intro j hj1 hj2
    have hlt : j * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv hj2) hKinv
    have hjpos : 0 < j * inv := Nat.mul_pos (by omega) inv_pos
    have : NeZero N := ⟨by omega⟩
    have e : (((j * inv - 1) * p : ℕ) : ZMod N) = ((l - 1 + j : ℕ) : ZMod N) := by
      have z1 : (((j * inv - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = ((j : ℕ) : ZMod N) := by
        rw [← Nat.cast_add, show (j * inv - 1) * p + p = j * (inv * p) by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hjpos]; ring,
          ← ZMod.natCast_mod, Nat.mul_mod, hinv, mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      have z2 : ((l - 1 + j : ℕ) : ZMod N) + (p : ZMod N) = ((j : ℕ) : ZMod N) := by
        rw [← Nat.cast_add, show l - 1 + j + p = j + N by omega, ← ZMod.natCast_mod,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((j * inv - 1) * p) % N = (l - 1 + j) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l - 1 + j < N by omega)] at h3
  have avoid : ∀ u < N, u ≠ N - 1 → (∀ j, 1 ≤ j → j ≤ K → u ≠ j * inv - 1) →
      ∀ j, j ≤ K → (u * p) % N ≠ l - 1 + j := by
    intro u hu hN' hjs j hj e
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hN' (inj u hu (N - 1) (by omega) (by simpa [pos_l] using e))
    · have hlt : j * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv hj) hKinv
      exact hjs j hjpos hj (inj u hu (j * inv - 1) (by omega) (e.trans (pos_j j hjpos hj).symm))
  have arc_k : ∀ k < K, g ((k + 1) * inv - 1) = (g (k * inv) ^^ decide ((inv - 1) % 2 = 1)) := by
    intro k hk
    have hle : (k + 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
    have h := flip_arc (k * inv) ((k + 1) * inv - 1) (by
      have := Nat.mul_lt_mul_of_pos_right (show k < k + 1 by omega) inv_pos; omega) (by omega)
      fun u hu1 hu2 => avoid u (by omega) (by omega) fun j hj1 hj2 e => by
        rcases le_or_gt j (k + 1) with hle' | hgt'
        · rcases eq_or_lt_of_le hle' with rfl | hlt'
          · omega
          · have : j * inv ≤ k * inv := Nat.mul_le_mul_right inv (by omega)
            have : 0 < j * inv := Nat.mul_pos (by omega) inv_pos
            omega
        · have : (k + 1) * inv + inv ≤ j * inv := by
            have := Nat.mul_le_mul_right inv (show k + 2 ≤ j by omega)
            linarith
          have : 0 < j * inv := Nat.mul_pos (by omega) inv_pos
          omega
    have hdiff : (k + 1) * inv - 1 - k * inv = inv - 1 := by
      rw [show (k + 1) * inv = k * inv + inv by ring]; omega
    rwa [hdiff] at h
  have arc_last : g (N - 1) = (g (K * inv) ^^ decide ((N - 1 - K * inv) % 2 = 1)) :=
    flip_arc (K * inv) (N - 1) (by omega) (by omega) fun u hu1 hu2 =>
      avoid u (by omega) (by omega) fun j hj1 hj2 e => by
        have hle := Nat.mul_le_mul_right inv hj2
        have hpos := Nat.mul_pos (show 0 < j by omega) inv_pos
        omega
  -- By induction on `k < K`: `g (k * inv) = (g 0 ^^ decide (k % 2 = 1 && inv % 2 = 0))` —
  -- in particular, since `K - 1` is even, `g ((K - 1) * inv) = g 0`!
  have g_step : ∀ k, k + 1 < K →
      g ((k + 1) * inv) = ((!g (k * inv)) ^^ decide ((inv - 1) % 2 = 1)) := by
    intro k hk
    have hlt1 : k * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
    have hk_pos : (k * inv * p) % N = k := by
      rw [mul_assoc, Nat.mul_mod, hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have he : g ((k + 2) * inv - 1) = (!g (k * inv)) := by
      dsimp only [g]
      rw [hk_pos, pos_j (k + 2) (by omega) (by omega)]
      simpa [show l - 1 + (k + 2) + 1 = l + (k + 1) + 1 by omega] using
        bj (k + 1) (by omega) (by omega)
    have ha := arc_k (k + 1) hk
    rw [he] at ha
    generalize g (k * inv) = b0 at ha ⊢; generalize g ((k + 1) * inv) = b1 at ha ⊢
    generalize decide ((inv - 1) % 2 = 1) = bc at ha ⊢
    cases b0 <;> cases b1 <;> cases bc <;> simp at ha ⊢
  have g_even : ∀ j, 2 * j < K → g ((2 * j) * inv) = g 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := g_step (2 * j) (by omega)
      have h2 := g_step (2 * j + 1) (by omega)
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, h2, h1, ih (by omega)]
      cases g 0 <;> cases decide ((inv - 1) % 2 = 1) <;> rfl
  have g_K_minus_1 : g ((K - 1) * inv) = g 0 := by
    have := g_even ((K - 1) / 2) (by omega)
    rwa [show 2 * ((K - 1) / 2) = K - 1 by omega] at this
  have e_top : g (K * inv) = g ((K - 1) * inv) := by
    dsimp only [g]
    have hlt1 : (K - 1) * inv < N := lt_of_le_of_lt (Nat.mul_le_mul_right inv (by omega)) hKinv
    have hlt2 : K * inv < N := hKinv
    have h1 : ((K - 1) * inv * p) % N = K - 1 := by
      rw [mul_assoc, Nat.mul_mod, hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : (K * inv * p) % N = K := by
      rw [mul_assoc, Nat.mul_mod, hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, show K - 1 + 1 = K by omega]
    exact top_eq
  have e_last : g (N - 1) = g (inv - 1) := by
    dsimp only [g]
    rw [pos_l, show l - 1 + 1 = l by omega, show inv - 1 = 1 * inv - 1 by simp,
      pos_j 1 le_rfl hKpos, show l - 1 + 1 + 1 = l + 1 by omega]
    exact b0
  have h_eq1 : g (N - 1) = (g 0 ^^ decide ((inv - 1) % 2 = 1)) := by
    simpa [e_last] using arc_k 0 hKpos
  have h_eq2 : g (N - 1) = (g 0 ^^ decide ((N - 1 - K * inv) % 2 = 1)) := by
    rwa [e_top, g_K_minus_1] at arc_last
  rw [h_eq1] at h_eq2
  have hpar : (inv - 1) % 2 = (N - 1 - K * inv) % 2 := by
    generalize g 0 = b0 at h_eq2
    rcases Nat.mod_two_eq_zero_or_one (inv - 1) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (N - 1 - K * inv) with h2 | h2 <;>
    cases b0 <;> simp [h1, h2] at h_eq2 ⊢
  have hKinv_par : (K * inv) % 2 = inv % 2 := by
    rw [Nat.mul_mod, hKodd, one_mul, Nat.mod_mod]
  omega

/-- **A diagonal and one corner, for any odd `gcd(m - l, m + 1) = g ≥ 3`**: switching the `g - 2`
adjacent squares `(l + 1) (s - r), …, (l + g - 2) (s - r)` merges the `g` blue cycles and keeps
the red cycle whole whenever `(g - 2) * inv < m - 1`, where `inv * (m - l) ≡ 1 (mod m - 1)`. -/
theorem isHamiltonDecomposableInto_of_corner_blue_odd {g : ℕ} [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (cop : Nat.Coprime (m - l) (m - 1)) (gM : Nat.gcd (m - l) (m + 1) = g)
    (inv : ℕ) (hinv_lt : inv < m - 1) (hinv : (inv * (m - l)) % (m - 1) = 1)
    (hKinv : (g - 2) * inv < m - 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have dP : g ∣ m - l := gM ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have hge_g : g ≤ m - l := Nat.le_of_dvd (by omega) dP
  have hK : l + (g - 2) < m := by omega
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
      · rw [← h3] at cop; have := (Nat.coprime_self _).1 cop; omega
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
  obtain ⟨con₁, con₂⟩ := C.connectedBlock (st := st) hg hodd cop gM inv hinv_lt hinv hKinv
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
  exact no_sideBlock su C even hK (by omega) (by omega) cop inv hinv_lt hinv hKinv hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
