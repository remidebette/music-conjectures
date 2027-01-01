module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.SplitIfs

/-!
# Orders of `ℤ/p` whose steps are `± 1` and `± μ` in turn, for `μ` odd and `p = 2 μ m ± 1`

The brick lemma of `notes/problems/gillibert-fair-traversal.md` ("Two families with no search:
bricks"), as an order written by a formula. A **brick** is `2 μ` integers in a row, `2 μ i`, …,
`2 μ i + 2 μ - 1`, with `μ` odd, cut into the `μ` pairs `{c, c + 1}` with `c` even. The order
`brickOrder μ` goes through the pairs of a brick in turn, the pair `j = 0, …, μ - 1` starting at
`2 μ i + j` for `j` even and at `2 μ i + j + μ` for `j` odd. Inside a pair the step is `+ 1`;
from a pair to the next it is `+ μ` after an even `j` and `- μ` after an odd one; and from the
last pair of a brick, which ends at `2 μ i + μ`, the step `+ μ` leads to the first integer of the
next brick. So `brickOrder μ` is an order of all the natural numbers whose steps are `+ 1` and
`± μ` in turn, and it sends `0, …, 2 μ m - 1` to themselves.

* For `p = 2 μ m + 1` the first `p` terms are `0, …, p - 1`.
* For `p = 2 μ m - 1` the terms `p, p - 1, …, 1`, read in that direction, are `p` integers in a
  row; as `p` is odd the steps `± 1` stay at the even places.

`exists_order_of_bricks` states both in the form that `FairOrderPQLine.lean` uses for the ratios
`1`, `2`, `3`, `5` and `7`.

Ours (no source): the statement and the proof.
-/

@[expose] public section

namespace RatioOrder

/-- **The order through the bricks.** With `k = 2 μ i + r`, `r < 2 μ` and `j = r / 2`, the term
`k` is `2 μ i + j + r % 2`, moved up by `μ` when `j` is odd. -/
def brickOrder (μ k : ℕ) : ℕ :=
  k - k % (2 * μ) + k % (2 * μ) / 2 + k % (2 * μ) % 2 + if k % (2 * μ) / 2 % 2 = 1 then μ else 0

theorem brickOrder_eq (μ i : ℕ) {r : ℕ} (hr : r < 2 * μ) :
    brickOrder μ (2 * μ * i + r) = 2 * μ * i + r / 2 + r % 2 + if r / 2 % 2 = 1 then μ else 0 := by
  have h : (2 * μ * i + r) % (2 * μ) = r := by
    first
      | rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      | rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  unfold brickOrder
  rw [h]
  split_ifs <;> omega

/-- Every `k` is in a brick. -/
theorem exists_brick (μ : ℕ) (hμ : 0 < μ) (k : ℕ) : ∃ i r, r < 2 * μ ∧ k = 2 * μ * i + r :=
  ⟨k / (2 * μ), k % (2 * μ), Nat.mod_lt _ (by omega), (Nat.div_add_mod k (2 * μ)).symm⟩

/-- The step at an even place is `+ 1`. -/
theorem brickOrder_even {μ : ℕ} (hμ : 0 < μ) {k : ℕ} (hk : k % 2 = 0) :
    brickOrder μ (k + 1) = brickOrder μ k + 1 := by
  obtain ⟨i, r, hr, rfl⟩ := exists_brick μ hμ k
  have he : 2 * μ * i = 2 * (μ * i) := Nat.mul_assoc 2 μ i
  have h1 := brickOrder_eq μ i hr
  have h2 := brickOrder_eq μ i (r := r + 1) (by omega)
  rw [← Nat.add_assoc] at h2
  rw [h1, h2]
  split_ifs <;> omega

/-- The step at an odd place is `+ μ` or `- μ`. -/
theorem brickOrder_odd {μ : ℕ} (hμ : μ % 2 = 1) {k : ℕ} (hk : k % 2 = 1) :
    brickOrder μ (k + 1) = brickOrder μ k + μ ∨ brickOrder μ k = brickOrder μ (k + 1) + μ := by
  obtain ⟨i, r, hr, rfl⟩ := exists_brick μ (by omega) k
  have he : 2 * μ * i = 2 * (μ * i) := Nat.mul_assoc 2 μ i
  have h1 := brickOrder_eq μ i hr
  rcases Nat.lt_or_ge (r + 1) (2 * μ) with h | h
  · have h2 := brickOrder_eq μ i (r := r + 1) h
    rw [← Nat.add_assoc] at h2
    rw [h1, h2]
    split_ifs <;> omega
  · -- the last place of a brick: the step `+ μ` into the next brick
    have hs : 2 * μ * (i + 1) = 2 * μ * i + 2 * μ := Nat.mul_succ _ _
    have h2 := brickOrder_eq μ (i + 1) (r := 0) (by omega)
    have hk' : 2 * μ * i + r + 1 = 2 * μ * (i + 1) + 0 := by omega
    rw [hk', h1, h2]
    split_ifs <;> omega

/-- The first `m` bricks are sent to themselves. -/
theorem brickOrder_lt {μ : ℕ} (hμ : μ % 2 = 1) {k m : ℕ} (hk : k < 2 * μ * m) :
    brickOrder μ k < 2 * μ * m := by
  obtain ⟨i, r, hr, rfl⟩ := exists_brick μ (by omega) k
  have hi : i + 1 ≤ m := by
    by_contra hi
    have h1 : 2 * μ * m ≤ 2 * μ * i := Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 : 2 * μ * (i + 1) ≤ 2 * μ * m := Nat.mul_le_mul_left _ hi
  have hs : 2 * μ * (i + 1) = 2 * μ * i + 2 * μ := Nat.mul_succ _ _
  rw [brickOrder_eq μ i hr]
  split_ifs <;> omega

theorem brickOrder_pos {μ : ℕ} (hμ : 0 < μ) {k : ℕ} (hk : 0 < k) : 0 < brickOrder μ k := by
  obtain ⟨i, r, hr, rfl⟩ := exists_brick μ hμ k
  rw [brickOrder_eq μ i hr]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · split_ifs <;> omega
  · have h1 : 0 < 2 * μ * i := Nat.mul_pos (by omega) hi
    split_ifs <;> omega

/-- No integer is met twice. -/
theorem brickOrder_injective {μ : ℕ} (hμ : μ % 2 = 1) {k l : ℕ}
    (h : brickOrder μ k = brickOrder μ l) : k = l := by
  obtain ⟨i, r, hr, rfl⟩ := exists_brick μ (by omega) k
  obtain ⟨i', r', hr', rfl⟩ := exists_brick μ (by omega) l
  rw [brickOrder_eq μ i hr, brickOrder_eq μ i' hr'] at h
  have hs : 2 * μ * (i + 1) = 2 * μ * i + 2 * μ := Nat.mul_succ _ _
  have hs' : 2 * μ * (i' + 1) = 2 * μ * i' + 2 * μ := Nat.mul_succ _ _
  rcases Nat.lt_trichotomy i i' with hi | rfl | hi
  · have h1 : 2 * μ * (i + 1) ≤ 2 * μ * i' := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · have h1 : 2 * μ * (i' + 1) ≤ 2 * μ * i := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    split_ifs at h <;> omega

/-- Two integers from `0` to `p - 1` with the same residue modulo `p` are equal. -/
theorem eq_of_intCast_eq {p : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < p) (hb : 0 ≤ b) (hb' : b < p)
    (h : (a : ZMod p) = b) : a = b := by
  have h1 : a % (p : ℤ) = b % (p : ℤ) := (ZMod.intCast_eq_intCast_iff a b p).1 h
  rwa [Int.emod_eq_of_lt ha ha', Int.emod_eq_of_lt hb hb'] at h1

/-- **Bricks.** For `μ` odd and `p = 2 μ m + 1` or `p = 2 μ m - 1`, the residues modulo `p` have
an order whose steps are `± 1` and `± μ` in turn. It is given by integers. -/
theorem exists_order_of_bricks {μ m p : ℕ} (hμ : μ % 2 = 1)
    (hp : p = 2 * μ * m + 1 ∨ p + 1 = 2 * μ * m) :
    ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + μ ∨ x k = x (k + 1) + μ := by
  have hμ0 : 0 < μ := by omega
  have he : 2 * μ * m = 2 * (μ * m) := Nat.mul_assoc 2 μ m
  rcases hp with hp | hp
  · -- the `m` bricks, then `2 μ m = p - 1`
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℤ, ∀ k, x k = (brickOrder μ k : ℤ) := ⟨_, fun _ => rfl⟩
    have hlt : ∀ k < p, brickOrder μ k < p := fun k hk => by
      rcases Nat.lt_or_ge k (2 * μ * m) with h | h
      · have h1 := brickOrder_lt hμ h
        omega
      · obtain rfl : k = 2 * μ * m + 0 := by omega
        rw [brickOrder_eq μ m (r := 0) (by omega)]
        split_ifs <;> omega
    refine ⟨x, fun k hk l hl h => ?_, fun k _ hk => ?_, fun k _ hk => ?_⟩
    · simp only [hx] at h
      have h1 := hlt k hk
      have h2 := hlt l hl
      have h3 := eq_of_intCast_eq (by omega) (by omega) (by omega) (by omega) h
      exact brickOrder_injective hμ (by omega)
    · have h1 := brickOrder_even hμ0 hk
      simp only [hx]
      omega
    · have h1 := brickOrder_odd hμ hk
      simp only [hx]
      omega
  · -- the terms `p, p - 1, …, 1`, which are the integers `1, …, p`, moved down by one
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℤ, ∀ k, x k = (brickOrder μ (p - k) : ℤ) - 1 := ⟨_, fun _ => rfl⟩
    have hb : ∀ k < p, 0 < brickOrder μ (p - k) ∧ brickOrder μ (p - k) ≤ p := fun k hk => by
      have h1 := brickOrder_pos hμ0 (show 0 < p - k by omega)
      have h2 := brickOrder_lt hμ (show p - k < 2 * μ * m by omega)
      omega
    refine ⟨x, fun k hk l hl h => ?_, fun k hk' hk => ?_, fun k hk' hk => ?_⟩
    · simp only [hx] at h
      have h1 := hb k hk
      have h2 := hb l hl
      have h3 := eq_of_intCast_eq (by omega) (by omega) (by omega) (by omega) h
      have h4 : p - k = p - l := brickOrder_injective hμ (by omega)
      omega
    · have h1 := brickOrder_even hμ0 (show (p - (k + 1)) % 2 = 0 by omega)
      rw [show p - (k + 1) + 1 = p - k by omega] at h1
      simp only [hx]
      omega
    · have h1 := brickOrder_odd hμ (show (p - (k + 1)) % 2 = 1 by omega)
      rw [show p - (k + 1) + 1 = p - k by omega] at h1
      simp only [hx]
      omega

end RatioOrder
