module

public import Cui.Triple.PureBound
public import Cui.Triple.SaturatedTile

/-!
# One unsaturated prime-power coordinate

A spectral partner larger than the complementary modulus has a nontrivial
difference in the kernel. Its order gives a pure zero of the fixed spectrum.
If the spectrum cardinality is not divisible by the square of the prime,
all partners have the same order on this kernel.
-/

@[expose] public section

namespace TriplePriority

open Finset ZMod

variable {N p M a : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Uniqueness at a single prime requires no condition on repeated factors
of the cardinality away from that prime. -/
theorem unique_pure_level_at (hp : p.Prime) (hsq : ¬ p^2 ∣ B.card)
    {i j : ℕ} {u v : ZMod N} (hu : addOrderOf u = p^(i+1))
    (hv : addOrderOf v = p^(j+1)) (zu : mask B u = 0) (zv : mask B v = 0) : i = j := by
  by_contra hn
  have hd := power_dvd_card_of_zero_orders (B := B) hp {i,j} (by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact ⟨u, hu, zu⟩
    obtain rfl := mem_singleton.mp hl
    exact ⟨v, hv, zv⟩)
  rw [card_pair hn] at hd
  exact hsq hd

/-- A nonzero element in the kernel of reduction modulo M has positive
prime-power order at most p^a. -/
theorem kernel_order (hp : p.Prime) (hN : N = p^a * M)
    {x : ZMod N} (hx : x ≠ 0) (hd : M ∣ x.val) :
    ∃ i, i+1 ≤ a ∧ addOrderOf x = p^(i+1) := by
  have hker : p^a • x = 0 := by
    rw [nsmul_eq_mul]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val x]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hN.dvd.trans (Nat.mul_dvd_mul_left _ hd)
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hker)
  cases j with
  | zero =>
    have hz := addOrderOf_nsmul_eq_zero x
    rw [he, pow_zero, one_smul] at hz
    exact (hx hz).elim
  | succ i => exact ⟨i, hj, he⟩

/-- A set containing more than M points meets one residue class twice. -/
theorem kernel_collision (hM : M ∣ N) (hsize : M < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ M ∣ (x-y).val := by
  let _ : NeZero M := ⟨fun h => NeZero.ne N (zero_dvd_iff.mp (h ▸ hM))⟩
  let π := ZMod.castHom hM (ZMod M)
  by_contra hn
  have hi : Function.Injective (fun x : A => π x.val) := by
    intro x y h
    apply Subtype.ext
    by_contra hxy
    apply hn
    refine ⟨x, x.property, y, y.property, hxy, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val,
      map_sub, sub_eq_zero]
    exact h
  have hle := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, ZMod.card] at hle
  exact hsize.not_ge hle

/-- The witness is a zero of the fixed spectrum B. Its exponent controls
all nonzero differences in the kernel, for every partner of B at once. -/
theorem saturated_axis_order (hp : p.Prime) (hN : N = p^a * M)
    (hs : SpectralPair A B) (hsize : M < A.card) (hsq : ¬ p^2 ∣ B.card) :
    ∃ t, 0 < t ∧ t ≤ a ∧ (∃ z : ZMod N, addOrderOf z = p^t ∧ mask B z = 0) ∧
      ∀ A' : Finset (ZMod N), SpectralPair A' B →
        ∀ x ∈ A', ∀ y ∈ A', x ≠ y → M ∣ (x-y).val → addOrderOf (x-y) = p^t := by
  have hM : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  obtain ⟨u, hu, v, hv, huv, hd⟩ := kernel_collision hM hsize
  obtain ⟨i, hi, he⟩ := kernel_order hp hN (sub_ne_zero.mpr huv) hd
  have hz : mask B (u-v) = 0 := hs.symm.2 _ hu _ hv huv
  refine ⟨i+1, Nat.succ_pos _, hi, ⟨_, he, hz⟩, ?_⟩
  intro A' hs' x hx y hy hxy hd'
  obtain ⟨j, _, he'⟩ := kernel_order hp hN (sub_ne_zero.mpr hxy) hd'
  have hz' : mask B (x-y) = 0 := hs'.symm.2 _ hx _ hy hxy
  rw [he', unique_pure_level_at hp hsq he' he hz' hz]

/-- At cardinality pM the unique exponent determines one complement
for the entire family. The case a = 0 is vacuous. -/
theorem common_saturated (hp : p.Prime) (hN : N = p^a * M)
    (hcop : ¬ p ∣ M) : CommonAt N (p*M) := by
  intro B hB
  by_cases h : ∃ A, SpectralPair A B
  · obtain ⟨A, hs⟩ := h
    have hM : 0 < M := Nat.pos_of_ne_zero fun he => hcop (he ▸ dvd_zero p)
    have hsize : M < A.card := by
      rw [hs.1, hB]
      simpa using (Nat.mul_lt_mul_right hM).mpr hp.one_lt
    have hsq : ¬ p^2 ∣ B.card := by
      rw [hB, pow_two]
      exact fun hd => hcop (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    obtain ⟨t, ht, hta, _, hd⟩ := saturated_axis_order hp hN hs hsize hsq
    obtain ⟨T, hT⟩ := tiles_axis hp hN ht hta
    exact ⟨T, fun A' hA' hs' => hT A' hA' (hd A' hs')⟩
  · exact ⟨∅, fun A _ hs => (h ⟨A, hs⟩).elim⟩

end TriplePriority
