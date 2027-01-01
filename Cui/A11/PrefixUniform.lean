module

public import Cui.A11.PrefixShift
public import Cui.A11.Centered

/-!
# Exact first difference and weighted child sums

The mother is kept fixed. All p digits occur in the equality test,
including those with empty fibres. No positivity is needed.
-/

@[expose] public section

namespace A11.Prefix
open Classical Finset Sync

variable {K I J : Type*} [Field K] [Fintype J] {p r h t : ℕ} {a : K}
    {X : I → ℕ} {Y : J → ℕ} {x w : I} {y : J}

/-- The Fourier inversion formula for the weight of a digit, without division. -/
theorem digit_inversion (hp : 0 < p) (ha : IsPrimitiveRoot a p)
    (V : Set J) (d : J → ℕ) (f : J → K) {i : ℕ} (hi : i < p) :
    (p : K) * total {j ∈ V | d j % p = i} f =
      ∑ k ∈ range p, (a⁻¹ ^ i) ^ k * total V (fun j => (a ^ k) ^ d j * f j) := by
  unfold total
  simp only [Finset.mul_sum]
  rw [sum_comm (s := range p)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ V
  · simp only [Set.mem_ofPred_eq, hj, true_and, ite_true]
    calc
      _ = (∑ k ∈ range p, ratio a (d j) i ^ k) * f j := by
        rw [geometric_indicator ha hp, Nat.mod_eq_of_lt hi]
        split <;> simp
      _ = _ := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [ratio, mul_pow, pow_right_comm a (d j)]
        ring
  · simp [hj]

/-- All nonconstant Fourier coefficients vanish iff all digit weights agree.
The forward implication uses invertibility of p. -/
theorem digit_uniform_iff (hp : 0 < p) (hn : (p : K) ≠ 0) (ha : IsPrimitiveRoot a p)
    (V : Set J) (d : J → ℕ) (f : J → K) :
    (∀ k : ℕ, k < p → k ≠ 0 → total V (fun j => (a ^ k) ^ d j * f j) = 0) ↔
    ∀ i : ℕ, i < p → ∀ k : ℕ, k < p →
      total {j ∈ V | d j % p = i} f = total {j ∈ V | d j % p = k} f := by
  constructor
  · intro hz
    have recover (i : ℕ) (hi : i < p) :
        (p : K) * total {j ∈ V | d j % p = i} f = total V f := by
      rw [digit_inversion hp ha V d f hi, sum_eq_single 0]
      · simp
      · intro k hk hk0
        rw [hz k (mem_range.mp hk) hk0, mul_zero]
      · simp [hp]
    intro i hi k hk
    exact mul_left_cancel₀ hn ((recover i hi).trans (recover k hk).symm)
  · intro h k hk hk0
    have hmap : ∀ j ∈ (univ : Finset J), d j % p ∈ range p :=
      fun j _ => mem_range.mpr (Nat.mod_lt _ hp)
    have hw : (a ^ k) ^ p = 1 := by rw [pow_right_comm, ha.pow_eq_one, one_pow]
    have hsum : ∑ i ∈ range p, (a ^ k) ^ i = 0 := by
      have e := geom_sum_mul (a ^ k) p
      rw [hw, sub_self] at e
      exact (mul_eq_zero.mp e).resolve_right
        (sub_ne_zero.mpr (ha.pow_ne_one_of_pos_of_lt hk0 hk))
    calc
      _ = ∑ i ∈ range p, (a ^ k) ^ i * total {j ∈ V | d j % p = i} f := by
        unfold total
        rw [← sum_fiberwise_of_maps_to (g := fun j => d j % p) hmap]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_filter, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : d j % p = i
        · by_cases hv : j ∈ V <;> simp [hv, ← hj, pow_mod hw]
        · simp [hj]
      _ = (∑ i ∈ range p, (a ^ k) ^ i) * total {j ∈ V | d j % p = 0} f := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [h i (mem_range.mp hi) 0 hp]
      _ = 0 := by rw [hsum, zero_mul]

omit [Fintype J] in
/-- On one mother, the centred phase is a nonzero constant times a single
digit character. At this step the row first difference is not yet needed. -/
theorem pure_digit (an : a ≠ 0) (X : I → ℕ) (Y : J → ℕ)
    (x w : I) (y : J) (p t : ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j ∈ piece Y p t y, Sync.pure X Y x y a w j =
      c * (ratio a (X w) (X x) ^ (p ^ t)) ^ (Y j / p ^ t) := by
  let u := ratio a (X w) (X x)
  let v := a ^ (-(delta X w x * (Y y : ℤ)))
  have un : u ≠ 0 := mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ (inv_ne_zero an))
  refine ⟨v * u ^ (Y y % p ^ t), mul_ne_zero (zpow_ne_zero _ an) (pow_ne_zero _ un), ?_⟩
  intro j hj
  have he := Sync.ratio_one (X := X) (Y := Y) (x := x) (y := y) an w x j
  have h1 : Sync.pure X Y x y a x j = 1 := by simp [Sync.pure, delta]
  rw [h1, inv_one, mul_one, Nat.mul_comm (Y j) (X x)] at he
  calc
    _ = u ^ Y j * v := by rw [he]; simp only [u, v, ratio, mul_pow, ← pow_mul]
    _ = _ := by
      change u ^ Y j * v = v * u ^ (Y y % p ^ t) * (u ^ (p ^ t)) ^ (Y j / p ^ t)
      rw [mul_assoc, ← pow_mul, ← pow_add, ← (mem_piece Y p t y j).mp hj, Nat.mod_add_div, mul_comm]

/-- Hypothesis on one centred test, expressed as an ordinary digit test. -/
theorem pure_test (an : a ≠ 0) (X : I → ℕ) (Y : J → ℕ)
    (x w : I) (y : J) (p t : ℕ) (f : J → K) :
    total (piece Y p t y) (fun j => Sync.pure X Y x y a w j * f j) = 0 ↔
    total (piece Y p t y) (fun j =>
      (ratio a (X w) (X x) ^ (p ^ t)) ^ (Y j / p ^ t) * f j) = 0 := by
  obtain ⟨c, hc, h⟩ := pure_digit an X Y x w y p t
  have he : total (piece Y p t y) (fun j => Sync.pure X Y x y a w j * f j) =
      c * total (piece Y p t y) (fun j =>
        (ratio a (X w) (X x) ^ (p ^ t)) ^ (Y j / p ^ t) * f j) := by
    rw [← Sync.scale]
    apply Sync.agree
    intro j hj
    rw [h j hj, mul_assoc]
  rw [he, mul_eq_zero, or_iff_right hc]

/-- Weighted two-way test at an exact first difference. The result is over
all digits in [0,p), including those not represented on the column side. -/
theorem uniform_iff (hp : p.Prime) (hn : (p : K) ≠ 0) (ha : IsPrimitiveRoot a (p ^ r))
    (hr : h + 1 + t = r) (hlo : X w % p^h = X x % p^h)
    (hhi : X w % p^(h+1) ≠ X x % p^(h+1)) (f : J → K) :
    (∀ b : K, IsPrimitiveRoot b (p ^ r) →
      total (piece Y p t y) (fun j => Sync.pure X Y x y b w j * f j) = 0) ↔
    ∀ i : ℕ, i < p → ∀ k : ℕ, k < p →
      total {j ∈ piece Y p t y | Y j / p^t % p = i} f =
      total {j ∈ piece Y p t y | Y j / p^t % p = k} f := by
  have prime_digit {b : K} (hb : IsPrimitiveRoot b (p ^ r)) :
      IsPrimitiveRoot (ratio b (X w) (X x) ^ (p ^ t)) p := by
    have hd := ratio_first hp hb (show h < r by omega) hlo hhi
    exact hd.pow (pow_pos hp.pos _) (by rw [show r-h = t+1 by omega, pow_succ])
  constructor
  · intro hz
    apply (digit_uniform_iff hp.pos hn (prime_digit ha) (piece Y p t y)
      (fun j => Y j / p^t) f).mp
    intro k hk hk0
    have co : k.Coprime (p ^ r) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact fun hd => hk.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd)
    have hake := ha.pow_of_coprime k co
    have ht := (pure_test (hake.ne_zero (pow_pos hp.pos r).ne') X Y x w y p t f).mp
      (hz _ hake)
    rw [← ratio_pow, pow_right_comm (ratio a (X w) (X x)) k] at ht
    exact ht
  · intro huni b hb
    apply (pure_test (hb.ne_zero (pow_pos hp.pos r).ne') X Y x w y p t f).mpr
    have ht := (digit_uniform_iff hp.pos hn (prime_digit hb) (piece Y p t y)
      (fun j => Y j / p^t) f).mpr huni 1 hp.one_lt one_ne_zero
    rwa [pow_one] at ht

end A11.Prefix
