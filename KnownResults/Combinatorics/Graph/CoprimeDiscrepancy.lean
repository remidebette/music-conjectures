module

public import KnownResults.Combinatorics.Graph.CutFractionsNear
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Rat.Floor

/-!
# Integers prime to `k` in an interval: the exact discrepancy

* `CyclicCut.defect k n`: `n φ(k)` minus `k` times the number of `t < n` prime to `k`; it depends on `n`
  only modulo `k`.
* **`CyclicCut.hasDiscrepancy_of_defect`**: if the defect stays between `lo` and `hi` for `n < k`, every
  open interval of length `L` has at least `L φ(k) / k - D` integers prime to `k`, for
  `D ≥ (φ(k) + hi - lo) / k`. This turns the discrepancy into a check of `k` values.

**Source.** Ours; it takes the place of the bound by the number of squarefree divisors in J. Chen,
J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral Cayley graphs and
digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3), Lemma 3.5, pp. 8–9.
-/

@[expose] public section

namespace CyclicCut

/-- `n φ(k)` minus `k` times the number of `t < n` prime to `k`. -/
def defect (k n : ℕ) : ℤ := n * k.totient - k * Nat.count (Nat.Coprime k) n

theorem count_add_mul (k n i : ℕ) :
    Nat.count (Nat.Coprime k) (n + i * k) = Nat.count (Nat.Coprime k) n + i * k.totient := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : Nat.count (Nat.Coprime k) (n + i * k + k) =
        Nat.count (Nat.Coprime k) (n + i * k) + k.totient := by
      rw [Nat.count_add, Nat.count_eq_card_filter_range (fun x => k.Coprime (n + i * k + x)),
        ← Nat.filter_coprime_Ico_eq_totient k (n + i * k)]
      congr 1
      refine Finset.card_bij (fun x _ => n + i * k + x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢
        exact ⟨by omega, hx.2⟩
      · intro x _ y _ h; omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Ico] at hy
        refine ⟨y - (n + i * k), ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rw [Nat.add_sub_cancel' hy.1.1]; exact hy.2⟩
    rw [show n + (i + 1) * k = n + i * k + k by ring, h, ih]; ring

theorem defect_mod (k n : ℕ) : defect k n = defect k (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k, mul_comm k]
  unfold defect
  rw [count_add_mul]
  push_cast
  ring

/-- **The discrepancy from the defects of `0, …, k - 1`.** -/
theorem hasDiscrepancy_of_defect {k : ℕ} (hk : 0 < k) {lo hi : ℤ} {D : ℚ}
    (h : ∀ n < k, lo ≤ defect k n ∧ defect k n ≤ hi) (hD : (k.totient + hi - lo : ℚ) ≤ k * D) :
    HasDiscrepancy k D := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hall : ∀ n, lo ≤ defect k n ∧ defect k n ≤ hi := fun n => by
    rw [defect_mod]; exact h _ (Nat.mod_lt _ hk)
  have hlohi : (lo : ℚ) ≤ hi := by exact_mod_cast (hall 0).1.trans (hall 0).2
  intro α β
  rcases le_or_gt β α with hle | hlt
  · have h1 : (β - α) * (k.totient / k : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ D := by
      by_contra! h3
      have : (k : ℚ) * D < 0 := mul_neg_of_pos_of_neg hk' h3
      have : (0 : ℚ) ≤ k.totient := by positivity
      linarith
    have h3 : (0 : ℚ) ≤ ({t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard : ℚ) := by positivity
    linarith
  -- move the interval to the right by a multiple of `k`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 ≤ ⌊α⌋ + N * k := by
    refine ⟨⌊α⌋.natAbs, ?_⟩
    have : (⌊α⌋.natAbs : ℤ) ≤ ⌊α⌋.natAbs * k := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le hN
  have hαβ : ⌊α⌋ < ⌈β⌉ := by
    have : (⌊α⌋ : ℚ) < ⌈β⌉ := (Int.floor_le α).trans_lt (hlt.trans_le (Int.le_ceil β))
    exact_mod_cast this
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ⌈β⌉ = ⌊α⌋ + 1 + L := by
    obtain ⟨L, hL⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌈β⌉ - ⌊α⌋ - 1)
    exact ⟨L, by omega⟩
  -- the integers prime to `k` from `A + 1` up to `A + L`
  have hcount : Nat.count (Nat.Coprime k) (A + 1 + L) - Nat.count (Nat.Coprime k) (A + 1) ≤
      {t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard := by
    rw [Nat.count_add, Nat.add_sub_cancel_left, Nat.count_eq_card_filter_range,
      ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x : ℕ => (⌊α⌋ + 1 + x : ℤ)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨?_, ?_, ?_⟩
      · have := Int.lt_floor_add_one α
        have : (0 : ℚ) ≤ x := by positivity
        push_cast; linarith
      · exact Int.lt_ceil.1 (by omega)
      · have h1 : IsCoprime (k : ℤ) ((A + 1 + x : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hx.2
        have h2 : ((A + 1 + x : ℕ) : ℤ) = (⌊α⌋ + 1 + x) + N * k := by push_cast; omega
        rw [h2] at h1
        exact (IsCoprime.add_mul_right_right_iff.1 h1).symm
    · intro x _ y _ hxy
      simp only at hxy
      omega
    · refine (Set.finite_Ioo ⌊α⌋ ⌈β⌉).subset ?_
      rintro t ⟨h1, h2, -⟩
      exact ⟨Int.floor_lt.2 h1, Int.lt_ceil.2 h2⟩
  have h1 := (hall (A + 1 + L)).2
  have h2 := (hall (A + 1)).1
  have hmono : Nat.count (Nat.Coprime k) (A + 1) ≤ Nat.count (Nat.Coprime k) (A + 1 + L) :=
    Nat.count_monotone _ (by omega)
  set c := {t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard
  have h3 : ((L : ℤ) * k.totient : ℤ) - k * c ≤ hi - lo := by
    unfold defect at h1 h2
    have h4 : (Nat.count (Nat.Coprime k) (A + 1 + L) : ℤ) -
        Nat.count (Nat.Coprime k) (A + 1) ≤ c := by omega
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℤ) ≤ k)
    push_cast at h1 h2
    linarith
  have h4 : β - α ≤ L + 1 := by
    have h5 := Int.le_ceil β
    have h6 := Int.floor_le α
    rw [hL] at h5
    push_cast at h5
    linarith
  have h5 : ((L : ℚ) * k.totient) - k * c ≤ hi - lo := by exact_mod_cast h3
  have h6 : (β - α) * k.totient ≤ (L + 1) * k.totient :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ hk']
  linarith

end CyclicCut
