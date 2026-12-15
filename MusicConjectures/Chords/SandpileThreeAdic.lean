module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import MusicConjectures.Chords.SandpileThreePart

/-!
# Theorem H over the 3-adic integers: the factor `Q`

The 3-adic core of Theorem H (`notes/problems/sandpile-conjecture-h.md`, Steps 1–2). Over the
3-adic integers `ℤ₃`, the integer polynomial `R` of Step 1 (`Sandpile.symbol_eq_X_sq_mul`: the
Laplacian symbol `9 − b b*` of the note graph on a note clock of `3^a` notes is `X² R` up to a
unit, `X = y − 1` with `y` the step of the note clock) factors as a monic quadratic
`Q = X² + 3α X + 3β`, with `β ≡ 2 (mod 3)`, times a unit power series. `Q` is an Eisenstein
polynomial, and `ℤ₃[X]/(Q)` is the ring of integers of a ramified quadratic extension of `ℚ₃`.

## Sources

* Weierstrass preparation: L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed.,
  Springer GTM 83 (1997), Thm 7.3 p. 115; in Mathlib as
  `PowerSeries.exists_isWeierstrassFactorization`.
* R. Sharifi, *Iwasawa Theory*, lecture notes, Thm 2.2.3 p. 44 (the same theorem over `ℤ_p`).
-/

@[expose] public section

open Polynomial

namespace Sandpile

/-- The reduction modulo 3 of a 3-adic integer vanishes exactly on the multiples of 3. -/
theorem toZMod_eq_zero_iff_three_dvd (x : ℤ_[3]) :
    PadicInt.toZMod x = 0 ↔ ∃ y, x = 3 * y := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by push_cast; ring⟩

theorem mem_maximalIdeal_iff_toZMod (x : ℤ_[3]) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[3] ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]

/-- **The factor `Q` (Step 1 of Theorem H)**: an integer polynomial `R` with
`R₀ ≡ 6 (mod 9)`, `3 ∣ R₁` and `R₂ ≡ 1 (mod 3)` is, over `ℤ₃`, a monic quadratic
`X² + 3α X + 3β` with `β ≡ 2 (mod 3)` times a unit power series (Weierstrass preparation). -/
theorem exists_eisenstein_factor (R : ℤ[X]) (h0 : R.coeff 0 ≡ 6 [ZMOD 9])
    (h1 : 3 ∣ R.coeff 1) (h2 : R.coeff 2 ≡ 1 [ZMOD 3]) :
    ∃ α β γ : ℤ_[3], ∃ u : PowerSeries ℤ_[3], IsUnit u ∧ β = 2 + 3 * γ ∧
      ((R.map (Int.castRingHom ℤ_[3]) : PowerSeries ℤ_[3]) =
        ((X ^ 2 + C (3 * α) * X + C (3 * β) : ℤ_[3][X]) : PowerSeries ℤ_[3]) * u) := by
  set g : PowerSeries ℤ_[3] := (R.map (Int.castRingHom ℤ_[3]) : PowerSeries ℤ_[3]) with hg
  have hcoeff (i : ℕ) : PowerSeries.coeff i g = (R.coeff i : ℤ_[3]) := by
    rw [hg, Polynomial.coeff_coe, Polynomial.coeff_map, eq_intCast]
  obtain ⟨k0, hk0⟩ : ∃ k, R.coeff 0 = 6 + 9 * k :=
    ⟨(R.coeff 0 - 6) / 9, by have := (Int.ModEq.dvd h0.symm); omega⟩
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ : ∃ k, R.coeff 2 = 1 + 3 * k :=
    ⟨(R.coeff 2 - 1) / 3, by have := (Int.ModEq.dvd h2.symm); omega⟩
  have hz (x : ℤ) : PadicInt.toZMod ((3 * x : ℤ) : ℤ_[3]) = 0 := by
    rw [toZMod_eq_zero_iff_three_dvd]; exact ⟨x, by push_cast; ring⟩
  have hone : PadicInt.toZMod ((R.coeff 2 : ℤ) : ℤ_[3]) = 1 := by
    rw [hk2, Int.cast_add, Int.cast_one, map_add, map_one, hz k2, add_zero]
  have hres : g.map (IsLocalRing.residue ℤ_[3]) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 2) h
    rw [PowerSeries.coeff_map, hcoeff, map_zero, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_toZMod, hone] at this
    exact one_ne_zero this
  obtain ⟨f, u, H⟩ := g.exists_isWeierstrassFactorization hres
  have hmem (i : ℕ) : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[3]))
      (PowerSeries.coeff i g) = 0 ↔ PadicInt.toZMod (R.coeff i : ℤ_[3]) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, hcoeff, mem_maximalIdeal_iff_toZMod]
  have hu0 : PowerSeries.constantCoeff u ∉ IsLocalRing.maximalIdeal ℤ_[3] := fun h =>
    (IsLocalRing.mem_maximalIdeal _).mp h (H.isUnit.map PowerSeries.constantCoeff)
  have hord : (g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[3]))).order = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
    refine ⟨by rw [PowerSeries.coeff_map, Ne, hmem, hone]; exact one_ne_zero, fun i hi => ?_⟩
    rw [PowerSeries.coeff_map, hmem]
    interval_cases i
    · rw [hk0, show (6 + 9 * k0 : ℤ) = 3 * (2 + 3 * k0) by ring]; exact hz _
    · rw [hk1]; exact hz _
  have hdeg : f.natDegree = 2 := by
    have := H.isDistinguishedAt.coe_natDegree_eq_order_map g u hu0 H.eq_mul
    rw [hord] at this
    exact_mod_cast this
  have h3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
    rw [toZMod_eq_zero_iff_three_dvd]; exact ⟨1, by ring⟩
  have hcf (i : ℕ) (hi : i < 2) : ∃ y, f.coeff i = 3 * y := by
    rw [← toZMod_eq_zero_iff_three_dvd, ← mem_maximalIdeal_iff_toZMod]
    exact H.isDistinguishedAt.mem (hdeg ▸ hi)
  obtain ⟨β, hβ⟩ := hcf 0 (by norm_num)
  obtain ⟨α, hα⟩ := hcf 1 (by norm_num)
  have hf : f = X ^ 2 + C (3 * α) * X + C (3 * β) := by
    rw [H.isDistinguishedAt.monic.as_sum, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      ← hα, ← hβ, pow_zero, mul_one, pow_one]
    ring
  have hgu : g = (X ^ 2 + C (3 * α) * X + C (3 * β) : ℤ_[3][X]) * u := hf ▸ H.eq_mul
  have hc (i : ℕ) : PowerSeries.coeff i g = (if 2 ≤ i then PowerSeries.coeff (i - 2) u else 0) +
      3 * α * (if 1 ≤ i then PowerSeries.coeff (i - 1) u else 0) +
      3 * β * PowerSeries.coeff i u := by
    rw [hgu, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X, add_mul, add_mul, map_add, map_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ← pow_one (PowerSeries.X : PowerSeries ℤ_[3]), PowerSeries.coeff_X_pow_mul']
  have hc0 := hc 0
  have hc2 := hc 2
  simp only [hcoeff, le_refl, ite_true, Nat.sub_self, show ¬ (2 ≤ 0) by norm_num,
    show ¬ (1 ≤ 0) by norm_num, ite_false, show 1 ≤ 2 by norm_num, show 2 - 1 = 1 by rfl,
    zero_add, mul_zero] at hc0 hc2
  have hu0 : PadicInt.toZMod (PowerSeries.coeff 0 u) = 1 := by
    have := congrArg PadicInt.toZMod hc2
    rw [hone] at this
    simpa [map_add, map_mul, h3] using this.symm
  have hβ2 : PadicInt.toZMod β = 2 := by
    rw [hk0, show (6 + 9 * k0 : ℤ) = 3 * (2 + 3 * k0) by ring] at hc0
    push_cast at hc0
    have hc0' : (2 + 3 * k0 : ℤ_[3]) = β * PowerSeries.coeff 0 u := by
      apply mul_left_cancel₀ (show (3 : ℤ_[3]) ≠ 0 by norm_num)
      rw [hc0]; ring
    have := congrArg PadicInt.toZMod hc0'
    simp only [map_add, map_mul, h3, hu0, mul_one, zero_mul, add_zero, map_ofNat] at this
    exact this.symm
  obtain ⟨γ, hγ⟩ := (toZMod_eq_zero_iff_three_dvd (β - 2)).mp (by
    rw [map_sub, hβ2, map_ofNat, sub_self])
  exact ⟨α, β, γ, u, H.isUnit, by rw [← hγ]; ring, hgu⟩

/-! ### Step 2: the powers of `1 + π`

In a commutative ring with an element `π` such that `π² + 3aπ + 3b = 0` and `b = 2 + 3g` is a
unit (the class of `X` in `ℤ₃[X]/(Q)`), `3 = π² t` with `t ≡ 1 (mod π)`, and the geometric sum
`w(π) = 1 + (1 + π) + ⋯ + (1 + π)^(3^k − 1)` is `3^k (−2(b + aπ) + π z)`: its valuation is that
of `3^k`, and its unit part is `≡ 2` modulo `π`. -/

section StepTwo

variable {S : Type*} [CommRing S]

/-- Three geometric sums of the same length make one three times as long. -/
theorem geom_sum_three_mul (x : S) (m : ℕ) :
    ∑ i ∈ Finset.range (3 * m), x ^ i =
      (∑ i ∈ Finset.range m, x ^ i) * (1 + x ^ m + x ^ (2 * m)) := by
  rw [show 3 * m = m + (m + m) by ring, Finset.sum_range_add, Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum]
  ring

theorem geom_sum_three_pow_mul (x : S) (k : ℕ) :
    (∑ i ∈ Finset.range (3 ^ k), x ^ i) * (x - 1) = x ^ 3 ^ k - 1 :=
  geom_sum_mul x _

/-- **Step 2 of Theorem H.** -/
theorem geom_sum_one_add_three_pow (π a b c g : S) (hπ : π ^ 2 + 3 * a * π + 3 * b = 0)
    (hc : b * c = 1) (hb : b = 2 + 3 * g) (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : S, ∑ i ∈ Finset.range (3 ^ k), (1 + π) ^ i = 3 ^ k * (-2 * (b + a * π) + π * z) := by
  -- `t` with `π² t = 3`, its inverse `s`, and `t = 1 + π e`
  obtain ⟨t, ht⟩ : ∃ t : S, t = -(c ^ 2 * (b - 3 * a ^ 2 - a * π)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : S, s = -(b + a * π) := ⟨_, rfl⟩
  have hts : t * s = 1 := by
    rw [ht, hs]; linear_combination (b * c + 1) * hc - (c ^ 2 * a ^ 2) * hπ
  have h3 : π ^ 2 * t = 3 := by
    rw [ht]
    linear_combination (-(c ^ 2 * (b - 3 * a ^ 2 - a * π)) - 3 * c ^ 2 * a ^ 2) * hπ +
      3 * (b * c + 1) * hc
  obtain ⟨e, he⟩ : ∃ e : S, e = π * t * (-(1 + g) * c + a ^ 2 * c ^ 2) + c ^ 2 * a := ⟨_, rfl⟩
  have hte : t = 1 + π * e := by
    rw [he]
    linear_combination ht - (-(1 + g) * c + a ^ 2 * c ^ 2) * h3 + (1 - c) * hc - c * hb
  -- the induction: `w_(k+1)(π) = π^(2k+2) (2 t^k + π y)`
  have key (k : ℕ) : ∃ y : S, ∑ i ∈ Finset.range (3 ^ (k + 1)), (1 + π) ^ i =
      π ^ (2 * k + 2) * (2 * t ^ k + π * y) := by
    induction k with
    | zero =>
      refine ⟨e + t, ?_⟩
      norm_num [Finset.sum_range_succ]
      linear_combination (-(1 + π)) * h3 + π ^ 2 * hte
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      set ω := ∑ i ∈ Finset.range (3 ^ (k + 1)), (1 + π) ^ i with hω
      have hx : (1 + π) ^ 3 ^ (k + 1) = 1 + π * ω := by
        have := geom_sum_mul (1 + π) (3 ^ (k + 1))
        rw [← hω, add_sub_cancel_left] at this
        linear_combination -this
      refine ⟨t * y + t * π ^ (2 * k + 2) * (2 * t ^ k + π * y) ^ 2 +
        π ^ (4 * k + 3) * (2 * t ^ k + π * y) ^ 3, ?_⟩
      rw [show 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) by ring, geom_sum_three_mul, ← hω,
        show 2 * 3 ^ (k + 1) = 3 ^ (k + 1) + 3 ^ (k + 1) by ring, pow_add (1 + π), hx, hy]
      linear_combination (-(π ^ (2 * k + 2) * (2 * t ^ k + π * y) +
        π ^ (4 * k + 5) * (2 * t ^ k + π * y) ^ 2)) * h3
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨y, hy⟩ := key k'
  refine ⟨s ^ (k' + 1) * y, ?_⟩
  have hts' : t ^ (k' + 1) * s ^ (k' + 1) = 1 := by rw [← mul_pow, hts, one_pow]
  rw [hy, ← h3, mul_pow, show -2 * (b + a * π) = 2 * s by rw [hs]; ring]
  linear_combination (-(π ^ (2 * k' + 2) * (2 * t ^ k'))) * hts -
    π ^ (2 * k' + 3) * y * hts'

end StepTwo

end Sandpile
