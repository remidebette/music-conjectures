module

public import KnownResults.Combinatorics.Graph.CutLarge
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A lower bound for `φ(1) + … + φ(n)`

* **`CyclicCut.le_totientSum`**: `φ(1) + … + φ(n) ≥ 0.2665 n²`. The true constant is `3 / π²`, about
  `0.304`; this one comes from counting the pairs with a common factor `2`, `3`, `5`, `7`, `11`, `13` or an
  odd number from `17` on, without correcting for pairs counted twice.

**Source.** Ours, elementary; it takes the place of the explicit estimate in J. Chen, J. Ou, Y.-L. Qin,
B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral Cayley graphs and digraphs", preprint,
[arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3), pp. 10–11.
-/

@[expose] public section

namespace CyclicCut

open Finset

/-- The pairs of `1, …, n` that are coprime are at most twice the sum of `φ`. -/
theorem card_coprime_le (n : ℕ) :
    #{p ∈ Ioc 0 n ×ˢ Ioc 0 n | p.1.Coprime p.2} ≤ 2 * totientSum n := by
  classical
  have half : #((Ioc 0 n).sigma fun y => {x ∈ Ico 1 (1 + y) | y.Coprime x}) = totientSum n := by
    rw [card_sigma, totientSum]
    refine sum_congr (by ext; simp; omega) fun y _ => ?_
    exact Nat.filter_coprime_Ico_eq_totient y 1
  have h1 : ({p ∈ Ioc 0 n ×ˢ Ioc 0 n | p.1.Coprime p.2} : Finset (ℕ × ℕ)) ⊆
      ((Ioc 0 n).sigma fun y => {x ∈ Ico 1 (1 + y) | y.Coprime x}).image (fun z => (z.1, z.2)) ∪
      ((Ioc 0 n).sigma fun y => {x ∈ Ico 1 (1 + y) | y.Coprime x}).image (fun z => (z.2, z.1)) := by
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mem_Ioc] at h
    simp only [mem_union, mem_image, mem_sigma, mem_filter, mem_Ioc, mem_Ico, Sigma.exists,
      Prod.mk.injEq]
    rcases le_total x y with hxy | hxy
    · exact .inr ⟨y, x, ⟨h.1.2, by omega, h.2.symm⟩, rfl, rfl⟩
    · exact .inl ⟨x, y, ⟨h.1.1, by omega, h.2⟩, rfl, rfl⟩
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (card_image_le.trans half.le) (card_image_le.trans half.le)

theorem card_dvd_pairs (n j : ℕ) :
    #{p ∈ Ioc 0 n ×ˢ Ioc 0 n | j ∣ p.1 ∧ j ∣ p.2} = (n / j) * (n / j) := by
  rw [filter_product, card_product, Nat.Ioc_filter_dvd_card_eq_div]

theorem sum_inv_sq_odd_le (K : ℕ) :
    ∑ i ∈ range K, 1 / ((17 + 2 * i : ℚ) ^ 2) ≤ 1 / 32 - 1 / (2 * (16 + 2 * (K : ℚ))) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ]
    have h : 1 / ((17 + 2 * K : ℚ) ^ 2) ≤
        1 / (2 * (16 + 2 * (K : ℚ))) - 1 / (2 * (16 + 2 * ((K + 1 : ℕ) : ℚ))) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- **A lower bound for the sum of `φ`.** -/
theorem le_totientSum (n : ℕ) : (0.2665 : ℚ) * n ^ 2 ≤ totientSum n := by
  classical
  let J : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let f : ℕ → Finset (ℕ × ℕ) := fun j => {p ∈ Ioc 0 n ×ˢ Ioc 0 n | j ∣ p.1 ∧ j ∣ p.2}
  have hcover : Ioc 0 n ×ˢ Ioc 0 n ⊆ {p ∈ Ioc 0 n ×ˢ Ioc 0 n | p.1.Coprime p.2} ∪
      (J.biUnion f ∪ (range n).biUnion fun i => f (17 + 2 * i)) := by
    rintro ⟨x, y⟩ h
    by_cases hc : x.Coprime y
    · exact mem_union_left _ (mem_filter.2 ⟨h, hc⟩)
    refine mem_union_right _ ?_
    obtain ⟨p, hp, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have hpn : p ≤ n := by
      have := mem_Ioc.1 (mem_product.1 h).1
      exact (Nat.le_of_dvd this.1 hx).trans this.2
    rcases Nat.lt_or_ge p 17 with h17 | h17
    · refine mem_union_left _ (mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨h, hx, hy⟩⟩)
      have h2 := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    · have hodd := hp.eq_two_or_odd
      refine mem_union_right _ (mem_biUnion.2 ⟨(p - 17) / 2, mem_range.2 (by omega), ?_⟩)
      rw [show 17 + 2 * ((p - 17) / 2) = p by omega]
      exact mem_filter.2 ⟨h, hx, hy⟩
  have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans (add_le_add (card_coprime_le n)
    ((card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le))))
  simp only [f, card_dvd_pairs, card_product, Nat.card_Ioc, Nat.sub_zero] at h1
  have h2 : (n * n : ℚ) ≤ 2 * totientSum n + (∑ j ∈ J, ((n / j : ℕ) : ℚ) * (n / j : ℕ) +
      ∑ i ∈ range n, ((n / (17 + 2 * i) : ℕ) : ℚ) * (n / (17 + 2 * i) : ℕ)) := by exact_mod_cast h1
  have h3 : ∀ j : ℕ, ((n / j : ℕ) : ℚ) * (n / j : ℕ) ≤ n ^ 2 * (1 / (j : ℚ) ^ 2) := fun j => by
    have := Nat.cast_div_le (α := ℚ) (m := n) (n := j)
    calc ((n / j : ℕ) : ℚ) * (n / j : ℕ) ≤ (n / j) * (n / j) := by gcongr
      _ = n ^ 2 * (1 / (j : ℚ) ^ 2) := by ring
  have h4 : ∑ j ∈ J, ((n / j : ℕ) : ℚ) * (n / j : ℕ) ≤ n ^ 2 * 0.43571 := by
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [J]
    norm_num
  have h5 : ∑ i ∈ range n, ((n / (17 + 2 * i) : ℕ) : ℚ) * (n / (17 + 2 * i) : ℕ) ≤
      n ^ 2 * (1 / 32) := by
    refine (sum_le_sum fun i _ => h3 (17 + 2 * i)).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sum_inv_sq_odd_le n
    have h6 : (0 : ℚ) ≤ 1 / (2 * (16 + 2 * n)) := by positivity
    push_cast
    linarith
  nlinarith

end CyclicCut
