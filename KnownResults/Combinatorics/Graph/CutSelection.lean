module

public import KnownResults.Combinatorics.Graph.CutFractionsNear
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Choosing the fraction and the shift

* `CyclicCut.IsGood q s m`: the count is large enough for every shift `a` with `q a - p m = s`, `p` prime
  to `q`.
* `CyclicCut.isGood_of_le`: a pair `(q, s)` whose bound is large enough at `M`, with slope at least `1/4`,
  is good for every `m ≥ M`.
* **`CyclicCut.exists_shift_of_isGood`**: if for each `q ≤ Q` every integer `r` with
  `|2 r + 3 q| (Q + 1) ≤ 2 m` is brought to a good pair by one of three shifts, then every `a` has a
  shift among `a`, `a + 1`, `a + 2` whose count is large enough.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.6, p. 10, with `Q = ⌊√m⌋` and Dirichlet's theorem at `a / m`. Here `Q` is free and the
theorem is used at `(a + 3/2) / m`, in the middle of the three intervals.
-/

@[expose] public section

namespace CyclicCut

/-- The number of cuts is large enough for `hasManyCuts_of_cutCount`. -/
def Enough (m a : ℕ) : Prop := m + 2 * (m % 2) < 4 * cutCount m a

/-- The count is large enough for every shift `a` with `q a - p m = s`, `p` prime to `q`. -/
def IsGood (q s m : ℕ) : Prop :=
  ∀ a p : ℕ, a < m → p.Coprime q → q * a = p * m + s → Enough m a

/-- The coefficient of `m` in the bound of `sum_le_ncard_fractions`, for one `k`. -/
def slope (q s k : ℕ) : ℚ := (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) / q

/-- **One check serves every larger `m`.** -/
theorem isGood_of_le {q s M m : ℕ} (D : ℕ → ℚ) (K : Finset ℕ)
    (hD : ∀ k ∈ K, HasDiscrepancy k (D k)) (hK : ∀ k ∈ K, 0 < k) (hq : 0 < q) (hs : 0 < s)
    (hslope : 1 / 4 ≤ ∑ k ∈ K, slope q s k)
    (hM : (M + 2 : ℚ) < 4 * (1 + (∑ k ∈ K, slope q s k) * M - ∑ k ∈ K, D k)) (hMm : M ≤ m) :
    IsGood q s m := by
  intro a p ha hpq hr
  have h1 := sum_le_ncard_fractions D K hD hK hq hs hpq hr (by omega)
  have h2 : ∑ k ∈ K, ((m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) - D k) =
      (∑ k ∈ K, slope q s k) * m - ∑ k ∈ K, D k := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by unfold slope; ring
  have h3 : ((fractions m a).ncard : ℚ) + 1 ≤ cutCount m a := by
    exact_mod_cast ncard_fractions_lt m a ha
  have h4 : (M : ℚ) ≤ m := by exact_mod_cast hMm
  have h5 : (m + 2 : ℚ) < 4 * cutCount m a := by
    rw [h2] at h1
    nlinarith
  have h6 : m + 2 < 4 * cutCount m a := by exact_mod_cast h5
  unfold Enough
  omega

theorem Enough.of_isGood {q s m : ℕ} (h : IsGood q s m) (hq : 0 < q) (hs : s < m) {a p : ℤ}
    (hpq : IsCoprime p q) (e : q * a - p * m = s) : Enough m (a % m).toNat := by
  have hm : (0 : ℤ) < m := by omega
  have hb0 := Int.emod_nonneg a hm.ne'
  have hb1 := Int.emod_lt_of_pos a hm
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hb0
  have hab := Int.emod_add_mul_ediv a m
  rw [hb] at hb1 hab ⊢
  have e' : (q : ℤ) * b - (p - q * (a / m)) * m = s := by
    linear_combination e + q * hab
  have hp0 : 0 ≤ p - q * (a / m) := by
    by_contra! hneg
    have h1 : (p - q * (a / m)) * m ≤ -1 * m := mul_le_mul_of_nonneg_right (by omega) hm.le
    have h2 : (0 : ℤ) ≤ q * b := by positivity
    omega
  obtain ⟨p', hp'⟩ := Int.eq_ofNat_of_zero_le hp0
  rw [hp'] at e'
  refine h b p' (by simpa using hb1) ?_ (by zify; linarith)
  rw [← Nat.isCoprime_iff_coprime, ← hp', sub_eq_add_neg, ← mul_neg]
  exact IsCoprime.add_mul_left_left hpq _

/-- The same for `p m - q a = s + q`, by reflection. -/
theorem Enough.of_isGood' {q s m : ℕ} (h : IsGood q s m) (hq : 0 < q) (hs : s < m) {a p : ℤ}
    (hpq : IsCoprime p q) (e : p * m - q * a = s + q) : Enough m (a % m).toNat := by
  have hm : (0 : ℤ) < m := by omega
  have h1 := Enough.of_isGood (a := -1 - a) (p := -p) h hq hs hpq.neg_left (by linear_combination e)
  have hb0 := Int.emod_nonneg a hm.ne'
  have hb1 := Int.emod_lt_of_pos a hm
  have h2 : (-1 - a) % m = m - 1 - a % m := by
    have hab := Int.emod_add_mul_ediv a m
    rw [show -1 - a = (m - 1 - a % m) + m * (-1 - a / m) by linear_combination hab,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h2] at h1
  unfold Enough at h1 ⊢
  rwa [show (m - 1 - a % m : ℤ).toNat = m - 1 - (a % m).toNat by omega,
    cutCount_reflect (by omega)] at h1

/-- **The choice of the fraction and of the shift.** -/
theorem exists_shift_of_isGood {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (H : ∀ q : ℕ, 0 < q → q ≤ Q → ∀ r : ℤ, |2 * r + 3 * q| * (Q + 1) ≤ 2 * m →
      ∃ k : ℕ, k < 3 ∧ ∃ s : ℕ, s < m ∧ IsGood q s m ∧
        (r + k * q = s ∨ -r - (k + 1) * q = s)) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  obtain ⟨x, hx, hxQ⟩ := Real.exists_rat_abs_sub_le_and_den_le ((2 * a + 3) / (2 * m) : ℝ) hQ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hbound : |2 * ((x.den : ℤ) * a - x.num * m) + 3 * (x.den : ℤ)| * (Q + 1) ≤ 2 * (m : ℤ) := by
    have h1 : ((2 * a + 3) / (2 * m) - (x : ℝ)) =
        (2 * (x.den * a - x.num * m) + 3 * x.den) / (2 * m * x.den) := by
      rw [Rat.cast_def]; field_simp; ring
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m * x.den),
      div_le_div_iff₀ (by positivity) (by positivity)] at hx
    have h2 : |(2 * (x.den * a - x.num * m) + 3 * x.den : ℝ)| * (Q + 1) ≤ 2 * m := by
      refine le_of_mul_le_mul_right ?_ hq'
      linarith
    exact_mod_cast h2
  obtain ⟨k, hk, s, hs, hg, h⟩ := H x.den x.den_pos hxQ _ hbound
  have hcop : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact x.reduced
  have hcast : (a + k) % m = (((a + k : ℕ) : ℤ) % m).toNat := by omega
  refine ⟨k, hk, ?_⟩
  rw [hcast]
  rcases h with h | h
  · exact Enough.of_isGood hg x.den_pos hs hcop (by push_cast; linear_combination h)
  · exact Enough.of_isGood' hg x.den_pos hs hcop (by push_cast; linear_combination h)

end CyclicCut
