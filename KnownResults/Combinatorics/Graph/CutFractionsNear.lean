module

public import KnownResults.Combinatorics.Graph.CutFractions
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Reduced fractions in a short interval, counted near a given fraction

The reduced fractions `x / y` strictly between `a / m` and `(a + 1) / m`, with `y < m`, are sorted by
`k = q x - p y` for a fixed reduced fraction `p / q` below `a / m`. For each `k` they are the integers of
an interval that are prime to `k`.

* `CyclicCut.HasDiscrepancy k D`: every open interval of length `L` has at least `L φ(k) / k - D`
  integers prime to `k`.
* **`CyclicCut.sum_le_ncard_fractions`**: the resulting lower bound, for any choice of the `D`.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.5, pp. 8–9, case `r < 0`. They take for `D` the number of squarefree divisors of `k`; here
it is left free, since smaller values matter for the finite check.
-/

@[expose] public section

namespace CyclicCut

/-- Every open interval of length `L` has at least `L φ(k) / k - D` integers prime to `k`. -/
def HasDiscrepancy (k : ℕ) (D : ℚ) : Prop :=
  ∀ α β : ℚ, (β - α) * (k.totient / k) - D ≤
    ({t : ℤ | α < t ∧ t < β ∧ IsCoprime t (k : ℤ)}.ncard : ℚ)

/-- The fractions with `q x - p y = k`. -/
def column (m a p q k : ℕ) : Set (ℕ × ℕ) := {z | z ∈ fractions m a ∧ q * z.2 = p * z.1 + k}

theorem le_ncard_column {m a p q s k : ℕ} {D : ℚ} (hD : HasDiscrepancy k D) (hq : 0 < q)
    (hs : 0 < s) (hk : 0 < k) (hpq : p.Coprime q) (hr : q * a = p * m + s) (hm : 0 < m) :
    (m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) - D ≤
      ((column m a p q k).ncard : ℚ) := by
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, q * u - p * v = 1 := by
    obtain ⟨b, c, h⟩ := Nat.isCoprime_iff_coprime.2 hpq
    exact ⟨c, -b, by linear_combination h⟩
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  -- the bounds on `y`, then on `t` with `y = k v + t q`
  let α : ℚ := (m * k / (s + q) - k * v) / q
  let β : ℚ := (m * min 1 (k / s : ℚ) - k * v) / q
  have hαβ : (m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) = β - α := by
    simp only [α, β]; field_simp; ring
  rw [hαβ]
  refine (hD α β).trans ?_
  norm_cast
  have key : ∀ t : ℤ, α < t → t < β → (m * k : ℤ) < (s + q) * (k * v + t * q) ∧
      (s * (k * v + t * q) : ℤ) < m * k ∧ (k * v + t * q : ℤ) < m := by
    intro t h1 h2
    simp only [α, β] at h1 h2
    rw [div_lt_iff₀ hq', sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ hq', lt_sub_iff_add_lt] at h2
    refine ⟨?_, ?_, ?_⟩
    · have : (m * k : ℚ) < (s + q) * (k * v + t * q) := by linarith
      exact_mod_cast this
    · have h3 : (t * q + k * v : ℚ) < m * (k / s) :=
        h2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hm'.le)
      rw [← mul_div_assoc, lt_div_iff₀ hs'] at h3
      have : (s * (k * v + t * q) : ℚ) < m * k := by linarith
      exact_mod_cast this
    · have h3 : (t * q + k * v : ℚ) < m * 1 :=
        h2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm'.le)
      have : (k * v + t * q : ℚ) < m := by linarith
      exact_mod_cast this
  have pos : ∀ t : ℤ, α < t → t < β → 0 < k * v + t * q ∧ 0 < k * u + t * p := by
    intro t h1 h2
    obtain ⟨h3, -, -⟩ := key t h1 h2
    have hy : (0 : ℤ) < k * v + t * q := by
      by_contra! h
      have : (0 : ℤ) ≤ m * k := by positivity
      nlinarith
    refine ⟨hy, ?_⟩
    have : (q : ℤ) * (k * u + t * p) = p * (k * v + t * q) + k := by linear_combination k * huv
    by_contra! h
    have h4 : (0 : ℤ) ≤ p * (k * v + t * q) := by positivity
    have h5 : (q : ℤ) * (k * u + t * p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    omega
  refine Set.ncard_le_ncard_of_injOn
    (fun t : ℤ => ((k * v + t * q).toNat, (k * u + t * p).toNat)) ?_ ?_
    ((finite_fractions m a).subset fun _ h => h.1)
  · rintro t ⟨h1, h2, hc⟩
    obtain ⟨h3, h4, h5⟩ := key t h1 h2
    obtain ⟨h6, h7⟩ := pos t h1 h2
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h6.le
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h7.le
    have hyx : (q : ℤ) * x = p * y + k := by rw [← hx, ← hy]; linear_combination k * huv
    have hr' : (q * a : ℤ) = p * m + s := by exact_mod_cast hr
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq
    simp only [hy, hx, Int.toNat_natCast] at h3 h4 h5 h6 ⊢
    refine ⟨⟨by exact_mod_cast h6, by exact_mod_cast h5, ?_, ?_, ?_⟩, by exact_mod_cast hyx⟩
    · obtain ⟨b, c, hbc⟩ := hc
      refine Nat.isCoprime_iff_coprime.1 ⟨b * u - c * p, c * q - b * v, ?_⟩
      have ht : t = u * y - v * x := by rw [← hx, ← hy]; linear_combination (-t) * huv
      simp only
      linear_combination hbc + c * hyx - b * ht
    · have : (q : ℤ) * (a * y) < q * (m * x) := by
        have e1 : (q : ℤ) * (a * y) = p * m * y + s * y := by linear_combination (y : ℤ) * hr'
        have e2 : (q : ℤ) * (m * x) = p * m * y + m * k := by linear_combination (m : ℤ) * hyx
        rw [e1, e2]; omega
      exact_mod_cast lt_of_mul_lt_mul_left this hqz.le
    · have : (q : ℤ) * (m * x) < q * ((a + 1) * y) := by
        have e1 : (q : ℤ) * ((a + 1) * y) = p * m * y + (s + q) * y := by
          linear_combination (y : ℤ) * hr'
        have e2 : (q : ℤ) * (m * x) = p * m * y + m * k := by linear_combination (m : ℤ) * hyx
        rw [e1, e2]; omega
      exact_mod_cast lt_of_mul_lt_mul_left this hqz.le
  · rintro t ⟨h1, h2, -⟩ t' ⟨h1', h2', -⟩ e
    have h3 := (pos t h1 h2).1
    have h3' := (pos t' h1' h2').1
    simp only [Prod.mk.injEq] at e
    have h4 : (k * v + t * q : ℤ) = k * v + t' * q := by omega
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact mul_right_cancel₀ hqz (add_left_cancel h4)

/-- **Lemma 3.5, pp. 8–9 of the preprint, with free discrepancies**: for `p / q` below `a / m`, with
`q a - p m = s`. -/
theorem sum_le_ncard_fractions {m a p q s : ℕ} (D : ℕ → ℚ) (K : Finset ℕ)
    (hD : ∀ k ∈ K, HasDiscrepancy k (D k)) (hK : ∀ k ∈ K, 0 < k) (hq : 0 < q) (hs : 0 < s)
    (hpq : p.Coprime q) (hr : q * a = p * m + s) (hm : 0 < m) :
    ∑ k ∈ K, ((m / q : ℚ) * (min 1 (k / s : ℚ) - k / (s + q)) * (k.totient / k) - D k) ≤
      ((fractions m a).ncard : ℚ) := by
  classical
  have hfin : ∀ k, (column m a p q k).Finite := fun k =>
    (finite_fractions m a).subset fun _ h => h.1
  refine (Finset.sum_le_sum fun k hk =>
    le_ncard_column (hD k hk) hq hs (hK k hk) hpq hr hm).trans ?_
  norm_cast
  calc ∑ k ∈ K, (column m a p q k).ncard = ∑ k ∈ K, (hfin k).toFinset.card :=
        Finset.sum_congr rfl fun k _ => Set.ncard_eq_toFinset_card _ (hfin k)
    _ = (K.biUnion fun k => (hfin k).toFinset).card := by
        refine (Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun z hz hz' => hij ?_).symm
        have h1 := ((hfin i).mem_toFinset.1 hz).2
        have h2 := ((hfin j).mem_toFinset.1 hz').2
        omega
    _ ≤ (finite_fractions m a).toFinset.card := by
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨k, -, h⟩ := Finset.mem_biUnion.1 hz
        exact (finite_fractions m a).mem_toFinset.2 ((hfin k).mem_toFinset.1 h).1
    _ = (fractions m a).ncard := (Set.ncard_eq_toFinset_card _ _).symm

end CyclicCut
