module

public import KnownResults.Combinatorics.Graph.CutFractionsNear
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Integers prime to `k` in an interval: a bound that doubles with each prime factor

* `CyclicCut.IsTwoSided k D`: the number of integers prime to `k` in an open interval of length `L` differs
  from `L φ(k) / k` by at most `D`.
* `CyclicCut.IsTwoSided.prime_mul`: from `k` to `p k`, the bound stays if the prime `p` divides `k`, and doubles
  if not.
* **`CyclicCut.isTwoSided_card_divisors`**: the number of divisors of `k` is such a bound.

**Source.** The bound by the number of squarefree divisors is used by J. Chen, J. Ou, Y.-L. Qin, B. Xia
and K. Yuan, "Hamilton cycles in generalized dihedral Cayley graphs and digraphs", preprint,
[arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3), proof of Lemma 3.5, pp. 8–9.
-/

@[expose] public section

namespace CyclicCut

/-- The integers prime to `k` strictly between `α` and `β`. -/
def primeTo (k : ℕ) (α β : ℚ) : Set ℤ := {t | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}

theorem finite_primeTo (k : ℕ) (α β : ℚ) : (primeTo k α β).Finite := by
  refine (Set.finite_Ioo ⌊α⌋ ⌈β⌉).subset ?_
  rintro t ⟨h1, h2, -⟩
  exact ⟨Int.floor_lt.2 h1, Int.lt_ceil.2 h2⟩

/-- The number of integers prime to `k` in an open interval of length `L` is `L φ(k) / k`, up to `D`. -/
def IsTwoSided (k : ℕ) (D : ℚ) : Prop :=
  ∀ α β : ℚ, α ≤ β → |((primeTo k α β).ncard : ℚ) - (β - α) * (k.totient / k)| ≤ D

theorem IsTwoSided.hasDiscrepancy {k : ℕ} {D : ℚ} (h : IsTwoSided k D) : HasDiscrepancy k D := by
  intro α β
  rcases le_total α β with hle | hle
  · have := (abs_le.1 (h α β hle)).1
    change _ ≤ ((primeTo k α β).ncard : ℚ)
    linarith
  · have h1 : (β - α) * (k.totient / k : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ D := (abs_nonneg _).trans (h 0 0 le_rfl)
    have h3 : (0 : ℚ) ≤ ({t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard : ℚ) := by positivity
    linarith

theorem isTwoSided_one : IsTwoSided 1 1 := by
  intro α β h
  have e : primeTo 1 α β = Set.Ioo ⌊α⌋ ⌈β⌉ := by
    ext t
    simp only [primeTo, Set.mem_ofPred_eq, Set.mem_Ioo, Int.floor_lt, Int.lt_ceil, Nat.cast_one]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isCoprime_one_right⟩⟩
  have hc : (Set.Ioo ⌊α⌋ ⌈β⌉).ncard = (⌈β⌉ - ⌊α⌋ - 1).toNat := by
    rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Int.card_Ioo]
  rw [e, hc]
  have h1 := Int.floor_le α
  have h2 := Int.lt_floor_add_one α
  have h3 := Int.le_ceil β
  have h4 := Int.ceil_lt_add_one β
  simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one]
  rcases le_or_gt 0 (⌈β⌉ - ⌊α⌋ - 1) with h5 | h5
  · have h6 : (((⌈β⌉ - ⌊α⌋ - 1).toNat : ℤ) : ℚ) = ((⌈β⌉ - ⌊α⌋ - 1 : ℤ) : ℚ) := by
      rw [Int.toNat_of_nonneg h5]
    rw [Int.cast_natCast] at h6
    rw [h6, abs_le]
    push_cast
    constructor <;> linarith
  · have h6 : ((⌈β⌉ : ℤ) : ℚ) ≤ ⌊α⌋ := by exact_mod_cast (by omega : ⌈β⌉ ≤ ⌊α⌋)
    rw [Int.toNat_of_nonpos h5.le, abs_le]
    push_cast
    constructor <;> linarith

/-- **From `k` to `p k`.** -/
theorem IsTwoSided.prime_mul {k p : ℕ} {D : ℚ} (h : IsTwoSided k D) (hk : 0 < k) (hp : p.Prime) :
    IsTwoSided (p * k) (if p ∣ k then D else 2 * D) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
  intro α β hle
  split_ifs with hd
  · have h1 : primeTo (p * k) α β = primeTo k α β := by
      ext t
      simp only [primeTo, Set.mem_ofPred_eq, Nat.cast_mul]
      refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, c.of_mul_right_right⟩, fun ⟨a, b, c⟩ => ⟨a, b, ?_⟩⟩
      exact (c.of_isCoprime_of_dvd_right (by exact_mod_cast hd)).mul_right c
    have h2 : (((p * k).totient : ℕ) : ℚ) / ((p * k : ℕ) : ℚ) = k.totient / k := by
      rw [Nat.totient_mul_of_dvd hd]; push_cast; field_simp
    rw [h1, h2]
    exact h α β hle
  · -- take off the multiples of `p`
    have hcop : IsCoprime (p : ℤ) (k : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
    have h1 : primeTo k α β =
        primeTo (p * k) α β ∪ (fun u : ℤ => p * u) '' primeTo k (α / p) (β / p) := by
      ext t
      simp only [primeTo, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Nat.cast_mul]
      constructor
      · rintro ⟨a, b, c⟩
        by_cases ht : (p : ℤ) ∣ t
        · obtain ⟨u, rfl⟩ := ht
          push_cast at a b
          exact .inr ⟨u, ⟨by rwa [div_lt_iff₀' hp0], by rwa [lt_div_iff₀' hp0],
            c.of_mul_left_right⟩, rfl⟩
        · refine .inl ⟨a, b, IsCoprime.mul_right ?_ c⟩
          have hpt : Int.gcd (p : ℤ) t = 1 :=
            (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ht (Int.natCast_dvd.2 h)
          exact (Int.isCoprime_iff_gcd_eq_one.2 hpt).symm
      · rintro (⟨a, b, c⟩ | ⟨u, ⟨a, b, c⟩, rfl⟩)
        · exact ⟨a, b, c.of_mul_right_right⟩
        · push_cast
          exact ⟨by rwa [div_lt_iff₀' hp0] at a, by rwa [lt_div_iff₀' hp0] at b, hcop.mul_left c⟩
    have h2 : Disjoint (primeTo (p * k) α β)
        ((fun u : ℤ => p * u) '' primeTo k (α / p) (β / p)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨-, -, c⟩ ⟨u, -, rfl⟩
      rw [Nat.cast_mul] at c
      have := c.of_mul_left_left.of_mul_right_left
      rw [isCoprime_self] at this
      exact (Nat.prime_iff_prime_int.1 hp).not_isUnit this
    have h3 := Set.ncard_union_eq h2 (finite_primeTo _ _ _) ((finite_primeTo _ _ _).image _)
    rw [← h1, Set.ncard_image_of_injective _
      (mul_right_injective₀ (by exact_mod_cast hp.ne_zero))] at h3
    have h4 := h α β hle
    have h5 := h (α / p) (β / p) (by gcongr)
    have h6 : (((p * k).totient : ℕ) : ℚ) / ((p * k : ℕ) : ℚ) =
        k.totient / k - k.totient / k / p := by
      rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 hd), Nat.totient_prime hp]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp
    have h7 : ((primeTo k α β).ncard : ℚ) =
        (primeTo (p * k) α β).ncard + (primeTo k (α / p) (β / p)).ncard := by exact_mod_cast h3
    have h8 : (β / p - α / p) * (k.totient / k : ℚ) = (β - α) * (k.totient / k / p) := by
      field_simp
    rw [h8] at h5
    rw [h6, mul_sub]
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- **The number of divisors of `k` bounds the discrepancy.** -/
theorem isTwoSided_card_divisors (k : ℕ) (hk : 0 < k) : IsTwoSided k (k.divisors.card : ℚ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · have hp := Nat.minFac_prime (by omega : k ≠ 1)
      obtain ⟨a, ha⟩ := Nat.minFac_dvd k
      set p := k.minFac
      have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h] at ha; omega
      have hak : a < k := by rw [ha]; exact lt_mul_of_one_lt_left ha0 hp.one_lt
      intro α β hle
      have := (ih a hak ha0).prime_mul ha0 hp α β hle
      rw [← ha] at this
      refine this.trans ?_
      split_ifs with hd
      · exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' ⟨p, by rw [ha]; ring⟩)
      · rw [ha, ((Nat.Prime.coprime_iff_not_dvd hp).2 hd).card_divisors_mul,
          Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
        push_cast; rfl
    · obtain rfl : k = 1 := by omega
      simpa using isTwoSided_one

end CyclicCut
