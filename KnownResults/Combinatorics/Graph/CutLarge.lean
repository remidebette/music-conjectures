module

public import KnownResults.Combinatorics.Graph.CutSelection
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Enough cuts for a large modulus, from the sum of `φ`

* `CyclicCut.le_sum_slope`: the slope of the bound of Lemma 3.5 is at least any `c` with
  `c n (n + 1) ≤ φ(1) + … + φ(n)` for the `n` concerned.
* **`CyclicCut.enough_of_ratio`**: for `r² ≤ m < (r + 1)²`, such a `c > 1/4` and a small enough sum of the
  discrepancies of `k < 2 r` give enough cuts for every `a`, up to a shift.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.5 and the proof of Proposition 3.2, pp. 8–11.
-/

@[expose] public section

namespace CyclicCut

/-- `φ(1) + … + φ(n)`. -/
def totientSum (n : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 (n + 1), k.totient

/-- Summation by parts: the slope is the mean of `(φ(1) + … + φ(n)) / (n (n + 1))` over `s ≤ n < s + q`. -/
theorem le_sum_slope {q s : ℕ} {c : ℚ} (hq : 0 < q) (hs : 0 < s)
    (hc : ∀ n, 0 < n → n < s + q → c * (n * (n + 1)) ≤ totientSum n) :
    c ≤ ∑ k ∈ Finset.Ico 1 (s + q), slope q s k := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  let F : ℕ → ℚ := fun i => ∑ k ∈ Finset.Ico 1 i, min 1 (k / s : ℚ) * (k.totient / k)
  let T : ℕ → ℚ := fun i => ∑ k ∈ Finset.Ico 1 i, (k.totient : ℚ)
  have hT : ∀ i, 0 < i → T (i + 1) = T i + i.totient := fun i hi => Finset.sum_Ico_succ_top hi _
  have hF : ∀ i, 0 < i → F (i + 1) = F i + min 1 (i / s : ℚ) * (i.totient / i) := fun i hi =>
    Finset.sum_Ico_succ_top hi _
  have hTs : ∀ n, T (n + 1) = totientSum n := fun n => by simp [T, totientSum]
  have low : ∀ i, 1 ≤ i → i ≤ s → F i = T i / s := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp [F, T]
    | succ i hi ih =>
      intro his
      have hi' : (0 : ℚ) < i := by exact_mod_cast hi
      have hle : (i / s : ℚ) ≤ 1 := by
        rw [div_le_one hs']; exact_mod_cast (by omega : i ≤ s)
      rw [hF i hi, hT i hi, ih (by omega), min_eq_right hle]
      field_simp
  have high : ∀ i, s ≤ i → i ≤ s + q → c * (i - s) ≤ F i - T i / i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [low s hs le_rfl]; simp
    | succ i hi ih =>
      intro his
      have hi0 : 0 < i := by omega
      have hi' : (0 : ℚ) < i := by exact_mod_cast hi0
      have hle : 1 ≤ (i / s : ℚ) := by rw [one_le_div hs']; exact_mod_cast hi
      have h1 := ih (by omega)
      have h2 : c ≤ T (i + 1) / (i * (i + 1)) := by
        rw [le_div_iff₀ (by positivity), hTs]; exact hc i hi0 (by omega)
      have h3 : F (i + 1) - T (i + 1) / ((i + 1 : ℕ) : ℚ) =
          (F i - T i / i) + T (i + 1) / (i * (i + 1)) := by
        rw [hF i hi0, hT i hi0, min_eq_left hle]
        push_cast
        field_simp
        ring
      rw [h3]
      push_cast
      linarith
  have h := high (s + q) (by omega) le_rfl
  have e : ∑ k ∈ Finset.Ico 1 (s + q), slope q s k =
      (F (s + q) - T (s + q) / ((s + q : ℕ) : ℚ)) / q := by
    rw [eq_div_iff hq'.ne', Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (0 : ℚ) < k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    unfold slope
    push_cast
    field_simp
  rw [e, le_div_iff₀ hq']
  push_cast at h ⊢
  linarith

/-- **Enough cuts when the sum of the discrepancies is small.** -/
theorem enough_of_ratio {m r : ℕ} {c : ℚ} (D : ℕ → ℚ) (hr : 2 ≤ r) (h1 : r * r ≤ m)
    (h2 : m < (r + 1) * (r + 1)) (hc4 : 1 / 4 ≤ c)
    (hc : ∀ n, 0 < n → n < 2 * r → c * (n * (n + 1)) ≤ totientSum n)
    (hD : ∀ k, 0 < k → k < 2 * r → HasDiscrepancy k (D k)) (hD0 : ∀ k, 0 ≤ D k)
    (hE : (r * r + 2 : ℚ) < 4 * (1 + c * (r * r) - ∑ k ∈ Finset.Ico 1 (2 * r), D k)) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  have hrm : r < m := by nlinarith
  have good : ∀ q s : ℕ, 0 < q → q ≤ r → 0 < s → s ≤ r → IsGood q s m := by
    intro q s hq hqr hs hsr
    have hslope := le_sum_slope hq hs fun n h0 hn => hc n h0 (by omega)
    refine isGood_of_le (M := r * r) D (Finset.Ico 1 (s + q))
      (fun k hk => hD k (Finset.mem_Ico.1 hk).1 (by have := Finset.mem_Ico.1 hk; omega))
      (fun k hk => (Finset.mem_Ico.1 hk).1) hq hs (hc4.trans hslope) ?_ h1
    have h3 : ∑ k ∈ Finset.Ico 1 (s + q), D k ≤ ∑ k ∈ Finset.Ico 1 (2 * r), D k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        fun k _ _ => hD0 k
    have h4 : c * (r * r) ≤ (∑ k ∈ Finset.Ico 1 (s + q), slope q s k) * (r * r) :=
      mul_le_mul_of_nonneg_right hslope (by positivity)
    push_cast
    linarith
  refine exists_shift_of_isGood (by omega) (by omega : 0 < r) (fun q hq hqr x hx => ?_) a
  have hq' : (q : ℤ) ≤ r := by exact_mod_cast hqr
  have hw : |2 * x + 3 * (q : ℤ)| ≤ 2 * r + 1 := by
    by_contra! h
    have h5 : ((2 * r + 2 : ℕ) : ℤ) * (r + 1) ≤ 2 * m :=
      (mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)).trans hx
    have h6 : (2 * r + 2) * (r + 1) ≤ 2 * m := by exact_mod_cast h5
    nlinarith
  rw [abs_le] at hw
  -- `x + q = 0` takes `s = q`; otherwise `s = |x + q|` or `s = |x + 2 q|`
  have pick : ∀ (k s : ℕ), k < 3 → 0 < s → s ≤ r →
      (x + k * q = s ∨ -x - (k + 1) * q = s) →
      ∃ k : ℕ, k < 3 ∧ ∃ s : ℕ, s < m ∧ IsGood q s m ∧ (x + k * q = s ∨ -x - (k + 1) * q = s) :=
    fun k s hk hs hsr h => ⟨k, hk, s, by omega, good q s hq hqr hs hsr, h⟩
  rcases lt_trichotomy (x + q) 0 with h | h | h
  · rcases lt_trichotomy (x + 2 * q) 0 with h' | h' | h'
    · exact pick 1 (-x - 2 * q).toNat (by omega) (by omega) (by omega) (.inr (by push_cast; omega))
    · exact pick 0 q (by omega) hq hqr (.inr (by push_cast; omega))
    · exact pick 2 (x + 2 * q).toNat (by omega) (by omega) (by omega) (.inl (by push_cast; omega))
  · exact pick 2 q (by omega) hq hqr (.inl (by push_cast; omega))
  · exact pick 1 (x + q).toNat (by omega) (by omega) (by omega) (.inl (by push_cast; omega))

end CyclicCut
