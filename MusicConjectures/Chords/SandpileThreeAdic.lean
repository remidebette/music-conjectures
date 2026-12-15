module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdjoinRoot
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

/-! ### The ring `O = ℤ₃[X]/(Q)`

`O` is the ring of integers of a ramified quadratic extension of `ℚ₃`, with uniformizer `π`, the
class of `X`. We use only: its elements are `r₀ + r₁ π`, the reduction `O → F₃` sending `π` to
`0`, and an element whose reduction is not zero is a unit (its norm is a 3-adic unit). -/

section RingO

variable (α β : ℤ_[3])

/-- The Eisenstein quadratic `X² + 3αX + 3β` of Step 1. -/
noncomputable def eisQ : ℤ_[3][X] := X ^ 2 + C (3 * α) * X + C (3 * β)

theorem eisQ_monic : (eisQ α β).Monic := by
  unfold eisQ; monicity!

theorem eisQ_natDegree : (eisQ α β).natDegree = 2 := by
  unfold eisQ; compute_degree!

theorem root_sq_add (α β : ℤ_[3]) :
    AdjoinRoot.root (eisQ α β) ^ 2 + 3 * AdjoinRoot.of _ α * AdjoinRoot.root (eisQ α β) +
      3 * AdjoinRoot.of _ β = 0 := by
  have : AdjoinRoot.mk (eisQ α β) (X ^ 2 + C (3 * α) * X + C (3 * β)) = 0 := AdjoinRoot.mk_self
  simpa [map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using this

/-- The reduction of `O` modulo `π`, onto the field of three elements. -/
noncomputable def redO : AdjoinRoot (eisQ α β) →+* ZMod 3 :=
  AdjoinRoot.lift PadicInt.toZMod 0 (by
    simp only [eisQ, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, map_mul]
    have : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
      rw [toZMod_eq_zero_iff_three_dvd]; exact ⟨1, by ring⟩
    simp [this])

theorem redO_mk (f : ℤ_[3][X]) :
    redO α β (AdjoinRoot.mk _ f) = PadicInt.toZMod (f.coeff 0) := by
  rw [redO, AdjoinRoot.lift_mk, eval₂_at_zero]

theorem exists_coords (y : AdjoinRoot (eisQ α β)) :
    ∃ r₀ r₁ : ℤ_[3], y = AdjoinRoot.of _ r₀ + AdjoinRoot.of _ r₁ * AdjoinRoot.root _ := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  have hdeg : (p %ₘ eisQ α β).degree ≤ 1 := by
    have := degree_modByMonic_lt p (eisQ_monic α β)
    rw [degree_eq_natDegree (eisQ_monic α β).ne_zero, eisQ_natDegree] at this
    exact Order.le_of_lt_succ this
  refine ⟨(p %ₘ eisQ α β).coeff 0, (p %ₘ eisQ α β).coeff 1, ?_⟩
  rw [AdjoinRoot.mk_eq_mk.mpr (show eisQ α β ∣ p - p %ₘ eisQ α β by
    exact ⟨p /ₘ eisQ α β, by linear_combination -(modByMonic_add_div p (eisQ α β))⟩),
    eq_X_add_C_of_degree_le_one hdeg]
  simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]

theorem isUnit_of_toZMod_ne_zero {x : ℤ_[3]} (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one x) (not_lt.mp fun h => hx ?_)
  rw [PadicInt.norm_lt_one_iff_dvd] at h
  obtain ⟨y, hy⟩ := h
  exact (toZMod_eq_zero_iff_three_dvd x).mpr ⟨y, by rw [hy]; push_cast; ring⟩

/-- An element of `O` whose reduction modulo `π` is not zero is a unit. -/
theorem isUnit_of_redO_ne_zero (y : AdjoinRoot (eisQ α β)) (hy : redO α β y ≠ 0) :
    IsUnit y := by
  obtain ⟨r₀, r₁, rfl⟩ := exists_coords α β y
  set π := AdjoinRoot.root (eisQ α β)
  set N := r₀ ^ 2 - 3 * α * r₀ * r₁ + 3 * β * r₁ ^ 2
  have hr : redO α β (AdjoinRoot.of _ r₀ + AdjoinRoot.of _ r₁ * π) = PadicInt.toZMod r₀ := by
    simp [redO, π, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  have h3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
    rw [toZMod_eq_zero_iff_three_dvd]; exact ⟨1, by ring⟩
  have hN : IsUnit N := isUnit_of_toZMod_ne_zero (by
    rw [hr] at hy
    simp only [N, map_add, map_sub, map_mul, map_pow, h3, zero_mul, sub_zero, add_zero]
    exact pow_ne_zero 2 hy)
  have hmul : (AdjoinRoot.of _ r₀ + AdjoinRoot.of _ r₁ * π) *
      (AdjoinRoot.of _ (r₀ - 3 * α * r₁) - AdjoinRoot.of _ r₁ * π) =
        AdjoinRoot.of (eisQ α β) N := by
    have := root_sq_add α β
    simp only [N, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (-(AdjoinRoot.of (eisQ α β) r₁) ^ 2) * this
  exact isUnit_of_mul_isUnit_left (hmul ▸ hN.map _)

end RingO

/-! ### The notes on `3^a` notes: Step 3 of Theorem H

`T = ℤ₃[X]/(XQ, w)`, with `w = 1 + (1 + X) + ⋯ + (1 + X)^(3^a − 1)`, is
`Z/3^(a−1) × Z/3^(a+1) × Z/3^a`. In the coordinates `(m, y₀, y₁)` of `f ↦ (f(0), f(π))`
(`f(π) = y₀ + y₁π` in `O`), the ideal `(XQ, w)` is `3^a v A` with `v = (1, ρ)` the unit part of
`w`, and `A = {m ≡ y₀ (mod 3)}` the image of `ℤ₃[X]/(XQ)`; as `ρ ≡ 2 (mod π)`,
`v A = {m ≡ −y₀ (mod 3)}`, whence the three coordinates `(2m + y₀)/3`, `−(m + y₀)` and `y₁` of
`notesPsi`. -/

section NotesCore

variable (α β γ : ℤ_[3])

/-- The geometric sum `1 + (1 + X) + ⋯ + (1 + X)^(N − 1) = ((1 + X)^N − 1)/X`. -/
noncomputable def geomW (N : ℕ) : ℤ_[3][X] := ∑ i ∈ Finset.range N, (1 + X) ^ i

theorem geomW_coeff_zero (N : ℕ) : (geomW N).coeff 0 = N := by
  rw [geomW, ← lcoeff_apply, map_sum]; simp [coeff_zero_eq_eval_zero]

theorem toZMod_three : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
  rw [toZMod_eq_zero_iff_three_dvd]; exact ⟨1, by ring⟩

variable {α β γ} in
theorem toZMod_beta (hβ : β = 2 + 3 * γ) : PadicInt.toZMod β = 2 := by
  rw [hβ, map_add, map_mul, toZMod_three, zero_mul, add_zero, map_ofNat]

variable {α β γ} in
/-- `w(π) = 3^a ρ` with `ρ ≡ 2 (mod π)` (Step 2). -/
theorem mk_geomW (hβ : β = 2 + 3 * γ) (a : ℕ) (ha : 1 ≤ a) :
    ∃ ρ : AdjoinRoot (eisQ α β), redO α β ρ = 2 ∧
      AdjoinRoot.mk _ (geomW (3 ^ a)) = 3 ^ a * ρ := by
  obtain ⟨u, hu⟩ := isUnit_of_toZMod_ne_zero (show PadicInt.toZMod β ≠ 0 by
    rw [toZMod_beta hβ]; decide)
  obtain ⟨z, hz⟩ := geom_sum_one_add_three_pow (AdjoinRoot.root (eisQ α β))
    (AdjoinRoot.of _ α) (AdjoinRoot.of _ β) (AdjoinRoot.of _ (u⁻¹ : ℤ_[3]ˣ)) (AdjoinRoot.of _ γ)
    (root_sq_add α β) (by rw [← map_mul, ← hu, Units.mul_inv, map_one])
    (by rw [hβ, map_add, map_mul, map_ofNat, map_ofNat]) a ha
  refine ⟨_, ?_, by rw [← hz]; simp [geomW, map_sum, AdjoinRoot.mk_X]⟩
  simp only [map_add, map_mul, map_neg, map_ofNat, redO, AdjoinRoot.lift_of,
    AdjoinRoot.lift_root, mul_zero, add_zero, zero_mul]
  rw [show PadicInt.toZMod β = 2 from toZMod_beta hβ]
  decide

/-- The coordinates of `f(π)`: `f mod Q = y₀ + y₁ X`. -/
theorem mk_eq_coords (f : ℤ_[3][X]) :
    AdjoinRoot.mk (eisQ α β) f = AdjoinRoot.of _ ((f %ₘ eisQ α β).coeff 0) +
      AdjoinRoot.of _ ((f %ₘ eisQ α β).coeff 1) * AdjoinRoot.root _ := by
  have hdeg : (f %ₘ eisQ α β).degree ≤ 1 := by
    have := degree_modByMonic_lt f (eisQ_monic α β)
    rw [degree_eq_natDegree (eisQ_monic α β).ne_zero, eisQ_natDegree] at this
    exact Order.le_of_lt_succ this
  rw [AdjoinRoot.mk_eq_mk.mpr (show eisQ α β ∣ f - f %ₘ eisQ α β from
    ⟨f /ₘ eisQ α β, by linear_combination -(modByMonic_add_div f (eisQ α β))⟩)]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hdeg]
  simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]

/-- The coordinates are unique. -/
theorem coords_unique {c₀ c₁ d₀ d₁ : ℤ_[3]}
    (h : AdjoinRoot.of (eisQ α β) c₀ + AdjoinRoot.of _ c₁ * AdjoinRoot.root _ =
      AdjoinRoot.of _ d₀ + AdjoinRoot.of _ d₁ * AdjoinRoot.root _) : c₀ = d₀ ∧ c₁ = d₁ := by
  have h' : AdjoinRoot.mk (eisQ α β) (C (c₁ - d₁) * X + C (c₀ - d₀)) = 0 := by
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_sub]
    linear_combination h
  have h0 := eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.mp h') (by
    rw [degree_eq_natDegree (eisQ_monic α β).ne_zero, eisQ_natDegree]
    exact lt_of_le_of_lt degree_linear_le (by norm_num))
  have e1 := congrArg (fun p : ℤ_[3][X] => p.coeff 1) h0
  have e0 := congrArg (fun p : ℤ_[3][X] => p.coeff 0) h0
  simp at e0 e1
  exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e1⟩

theorem coeff_zero_eq_modByMonic (f : ℤ_[3][X]) :
    f.coeff 0 = (f %ₘ eisQ α β).coeff 0 + 3 * β * (f /ₘ eisQ α β).coeff 0 := by
  conv_lhs => rw [← modByMonic_add_div f (eisQ α β)]
  rw [coeff_add, mul_coeff_zero]
  simp [eisQ]

/-- A polynomial vanishing at `0` and at `π` is a multiple of `XQ`. -/
theorem X_mul_eisQ_dvd (hβ : β = 2 + 3 * γ) {g : ℤ_[3][X]} (h0 : g.coeff 0 = 0)
    (hπ : AdjoinRoot.mk (eisQ α β) g = 0) : X * eisQ α β ∣ g := by
  obtain ⟨k, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hπ
  have hk : k.coeff 0 = 0 := by
    rw [mul_coeff_zero] at h0
    have hQ0 : (eisQ α β).coeff 0 = 3 * β := by simp [eisQ]
    rw [hQ0] at h0
    have hβ0 : β ≠ 0 := fun h => by
      have := toZMod_beta hβ; rw [h, map_zero] at this; exact absurd this (by decide)
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hβ0)
  obtain ⟨k', rfl⟩ := X_dvd_iff.mpr hk
  exact ⟨k', by ring⟩

theorem toZModPow_eq_zero_iff (n : ℕ) (x : ℤ_[3]) :
    PadicInt.toZModPow n x = 0 ↔ ∃ k, x = 3 ^ n * k := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

/-- The three coordinates of `T = ℤ₃[X]/(XQ, w)` on `3^(e+1)` notes: `(2m + y₀)/3 = m − βd`
modulo `3^e`, `−(m + y₀) = 3βd − 2m` modulo `3^(e+2)`, and `y₁` modulo `3^(e+1)`, where `m = f(0)`,
`f = (y₀ + y₁ X) + Q·(f /ₘ Q)` and `d` is the constant term of `f /ₘ Q`. -/
noncomputable def notesPsi (e : ℕ) :
    ℤ_[3][X] →+ ZMod (3 ^ e) × ZMod (3 ^ (e + 2)) × ZMod (3 ^ (e + 1)) where
  toFun f :=
    (PadicInt.toZModPow e (f.coeff 0 - β * (f /ₘ eisQ α β).coeff 0),
     PadicInt.toZModPow (e + 2) (3 * β * (f /ₘ eisQ α β).coeff 0 - 2 * f.coeff 0),
     PadicInt.toZModPow (e + 1) ((f %ₘ eisQ α β).coeff 1))
  map_zero' := by simp
  map_add' f g := by
    simp only [add_divByMonic, add_modByMonic, coeff_add, Prod.mk_add_mk, ← map_add]
    congr 2 <;> ring_nf

variable {α β γ} in
/-- `notesPsi` vanishes on the ideal `(XQ, w)`. -/
theorem notesPsi_eq_zero (hβ : β = 2 + 3 * γ) (e : ℕ) {f : ℤ_[3][X]}
    (hf : f ∈ Ideal.span {X * eisQ α β, geomW (3 ^ (e + 1))}) : notesPsi α β e f = 0 := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hf
  rw [map_add]
  have hQ : notesPsi α β e (u * (X * eisQ α β)) = 0 := by
    have h1 : u * (X * eisQ α β) /ₘ eisQ α β = u * X := by
      rw [show u * (X * eisQ α β) = eisQ α β * (u * X) by ring,
        mul_divByMonic_cancel_left _ (eisQ_monic α β)]
    have h2 : u * (X * eisQ α β) %ₘ eisQ α β = 0 :=
      (modByMonic_eq_zero_iff_dvd (eisQ_monic α β)).mpr ⟨u * X, by ring⟩
    simp [notesPsi, h1, h2, mul_coeff_zero]
  rw [hQ, zero_add]
  obtain ⟨ρ, hρ, hW⟩ := mk_geomW hβ (e + 1) (by omega)
  obtain ⟨s₀, s₁, hs⟩ := exists_coords α β (ρ * AdjoinRoot.mk _ v)
  set f := v * geomW (3 ^ (e + 1))
  have hmk : AdjoinRoot.mk (eisQ α β) f =
      AdjoinRoot.of _ (3 ^ (e + 1) * s₀) + AdjoinRoot.of _ (3 ^ (e + 1) * s₁) *
        AdjoinRoot.root _ := by
    rw [map_mul, hW]
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination (3 : AdjoinRoot (eisQ α β)) ^ (e + 1) * hs
  obtain ⟨hy₀, hy₁⟩ := coords_unique α β ((mk_eq_coords α β f).symm.trans hmk)
  have hred : PadicInt.toZMod s₀ = 2 * PadicInt.toZMod (v.coeff 0) := by
    have := congrArg (redO α β) hs
    rw [map_mul, hρ, redO_mk] at this
    rw [this]
    simp [redO, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  have hf0 : f.coeff 0 = 3 ^ (e + 1) * v.coeff 0 := by
    rw [mul_coeff_zero, geomW_coeff_zero]; push_cast; ring
  have hd := coeff_zero_eq_modByMonic α β f
  rw [hy₀] at hd
  obtain ⟨k, hk⟩ := (toZMod_eq_zero_iff_three_dvd (v.coeff 0 + s₀)).mp (by
    rw [map_add, hred]; ring_nf; rw [show (3 : ZMod 3) = 0 from rfl, mul_zero])
  have hx1 : f.coeff 0 - β * (f /ₘ eisQ α β).coeff 0 = 3 ^ e * (2 * v.coeff 0 + s₀) := by
    apply mul_left_cancel₀ (show (3 : ℤ_[3]) ≠ 0 by norm_num)
    linear_combination hd + 2 * hf0
  simp only [notesPsi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero]
  refine ⟨(toZModPow_eq_zero_iff e _).mpr ⟨_, hx1⟩,
    (toZModPow_eq_zero_iff (e + 2) _).mpr ⟨-k, ?_⟩,
    (toZModPow_eq_zero_iff (e + 1) _).mpr ⟨s₁, hy₁⟩⟩
  linear_combination -hd - hf0 - (3 : ℤ_[3]) ^ (e + 1) * hk

variable {α β γ} in
/-- The kernel of `notesPsi` is the ideal `(XQ, w)`: an `f` killed by `notesPsi` is
`f(0) = 3^a m'`, `f(π) = 3^a y'` with `m' ≡ −y'₀ (mod 3)`, hence `w H` for the `H` with
`H(0) = m'` and `H(π) = ρ⁻¹ y'`, up to a multiple of `XQ`. -/
theorem mem_of_notesPsi_eq_zero (hβ : β = 2 + 3 * γ) (e : ℕ) {f : ℤ_[3][X]}
    (hf : notesPsi α β e f = 0) : f ∈ Ideal.span {X * eisQ α β, geomW (3 ^ (e + 1))} := by
  simp only [notesPsi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero] at hf
  obtain ⟨h1, h2, h3⟩ := hf
  obtain ⟨k₁, hk₁⟩ := (toZModPow_eq_zero_iff e _).mp h1
  obtain ⟨k₂, hk₂⟩ := (toZModPow_eq_zero_iff (e + 2) _).mp h2
  obtain ⟨k₃, hk₃⟩ := (toZModPow_eq_zero_iff (e + 1) _).mp h3
  have hd := coeff_zero_eq_modByMonic α β f
  obtain ⟨ρ, hρ, hW⟩ := mk_geomW hβ (e + 1) (by omega)
  obtain ⟨σ, hσ⟩ := (isUnit_of_redO_ne_zero α β ρ (by rw [hρ]; decide)).exists_right_inv
  set y' := AdjoinRoot.of (eisQ α β) (-k₁ - 6 * k₂) + AdjoinRoot.of _ k₃ * AdjoinRoot.root _
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (σ * y')
  have hredσ : redO α β σ = 2 := by
    have h := congrArg (redO α β) hσ
    rw [map_mul, hρ, map_one] at h
    have key : ∀ x : ZMod 3, 2 * x = 1 → x = 2 := by decide
    exact key _ h
  have hP0 : PadicInt.toZMod (P.coeff 0) = 2 * PadicInt.toZMod (-k₁ - 6 * k₂) := by
    rw [← redO_mk, hP, map_mul, hredσ]
    simp [y', redO, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  obtain ⟨c', hc'⟩ := (toZMod_eq_zero_iff_three_dvd (k₁ + 3 * k₂ - P.coeff 0)).mp (by
    rw [map_sub, hP0]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    generalize PadicInt.toZMod k₁ = x
    generalize PadicInt.toZMod k₂ = y
    revert x y
    decide)
  obtain ⟨b, hb⟩ := (isUnit_of_toZMod_ne_zero (x := β) (by
    rw [toZMod_beta hβ]; decide)).exists_right_inv
  set H := P + C (c' * b) * eisQ α β
  have hH0 : H.coeff 0 = k₁ + 3 * k₂ := by
    simp only [H, coeff_add, mul_coeff_zero, coeff_C_zero]
    have : (eisQ α β).coeff 0 = 3 * β := by simp [eisQ]
    rw [this]
    linear_combination -hc' + 3 * c' * hb
  have hmkH : AdjoinRoot.mk (eisQ α β) H = σ * y' := by
    simp [H, hP, AdjoinRoot.mk_self]
  have hg : X * eisQ α β ∣ f - H * geomW (3 ^ (e + 1)) := by
    apply X_mul_eisQ_dvd α β γ hβ
    · rw [coeff_sub, mul_coeff_zero, hH0, geomW_coeff_zero]
      push_cast
      linear_combination 3 * hk₁ + hk₂
    · rw [map_sub, map_mul, hmkH, hW, mk_eq_coords α β f, hk₃]
      have hy0 : (f %ₘ eisQ α β).coeff 0 = 3 ^ (e + 1) * (-k₁ - 6 * k₂) := by
        linear_combination -hd - 3 * hk₁ - 2 * hk₂
      rw [hy0]
      simp only [y', map_mul, map_pow, map_ofNat]
      linear_combination (-(3 : AdjoinRoot (eisQ α β)) ^ (e + 1) * y') * hσ
  obtain ⟨k, hk⟩ := hg
  exact Ideal.mem_span_pair.mpr ⟨k, H, by linear_combination -hk⟩

variable {α β γ} in
theorem notesPsi_surjective (hβ : β = 2 + 3 * γ) (e : ℕ) :
    Function.Surjective (notesPsi α β e) := by
  obtain ⟨b, hb⟩ := (isUnit_of_toZMod_ne_zero (x := β) (by
    rw [toZMod_beta hβ]; decide)).exists_right_inv
  have hlt (p : ℤ_[3][X]) (hp : p.degree ≤ 1) : p.degree < (eisQ α β).degree := by
    rw [degree_eq_natDegree (eisQ_monic α β).ne_zero, eisQ_natDegree]
    exact lt_of_le_of_lt hp (by norm_num)
  have hΨ1 : notesPsi α β e 1 = (1, -2, 0) := by
    have hd : (1 : ℤ_[3][X]) /ₘ eisQ α β = 0 :=
      (divByMonic_eq_zero_iff (eisQ_monic α β)).mpr (hlt 1 (by rw [degree_one]; norm_num))
    have hm : (1 : ℤ_[3][X]) %ₘ eisQ α β = 1 :=
      (modByMonic_eq_self_iff (eisQ_monic α β)).mpr (hlt 1 (by rw [degree_one]; norm_num))
    simp [notesPsi, hd, hm, map_ofNat, coeff_one]
  have hΨX : notesPsi α β e X = (0, 0, 1) := by
    have hd : (X : ℤ_[3][X]) /ₘ eisQ α β = 0 :=
      (divByMonic_eq_zero_iff (eisQ_monic α β)).mpr (hlt X degree_X_le)
    have hm : (X : ℤ_[3][X]) %ₘ eisQ α β = X :=
      (modByMonic_eq_self_iff (eisQ_monic α β)).mpr (hlt X degree_X_le)
    simp [notesPsi, hd, hm]
  have hΨQ : notesPsi α β e (eisQ α β * C b) = (2, -3, 0) := by
    have hd : eisQ α β * C b /ₘ eisQ α β = C b := mul_divByMonic_cancel_left _ (eisQ_monic α β)
    have hm : eisQ α β * C b %ₘ eisQ α β = 0 :=
      (modByMonic_eq_zero_iff_dvd (eisQ_monic α β)).mpr ⟨C b, rfl⟩
    have h0 : (eisQ α β * C b).coeff 0 = 3 := by
      rw [mul_coeff_zero, coeff_C_zero]; simp only [eisQ]; simp
      linear_combination 3 * hb
    simp only [notesPsi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hd, hm, h0, coeff_C_zero,
      coeff_zero]
    rw [show (3 : ℤ_[3]) - β * b = 2 by linear_combination -hb,
      show 3 * β * b - 2 * 3 = (-3 : ℤ_[3]) by linear_combination 3 * hb]
    simp [map_ofNat]
  rintro ⟨x, y, z⟩
  refine ⟨x.val • (eisQ α β * C b + eisQ α β * C b - 1 - 1 - 1) +
    y.val • (eisQ α β * C b - 1 - 1) + z.val • X, ?_⟩
  rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_sub, map_sub, map_sub, map_add,
    map_sub, map_sub, hΨ1, hΨX, hΨQ]
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, nsmul_eq_mul]
  have hx := ZMod.natCast_zmod_val x
  have hy := ZMod.natCast_zmod_val y
  have hz := ZMod.natCast_zmod_val z
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;>
    [linear_combination hx; linear_combination hy; linear_combination hz]

variable {α β γ} in
/-- **Step 3 of Theorem H**: on a note clock of `3^(e+1)` notes, the 3-part of the notes'
sandpile group, `ℤ₃[X]/(XQ, w)`, is `Z/3^e × Z/3^(e+2) × Z/3^(e+1)`: the type
`(a + 1, a, a − 1)` with `a = e + 1`. -/
noncomputable def notesCoreEquiv (hβ : β = 2 + 3 * γ) (e : ℕ) :
    (ℤ_[3][X] ⧸ (Ideal.span {X * eisQ α β, geomW (3 ^ (e + 1))}).toAddSubgroup) ≃+
      ZMod (3 ^ e) × ZMod (3 ^ (e + 2)) × ZMod (3 ^ (e + 1)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (show
      (Ideal.span {X * eisQ α β, geomW (3 ^ (e + 1))}).toAddSubgroup = (notesPsi α β e).ker by
    ext f
    rw [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker]
    exact ⟨notesPsi_eq_zero hβ e, mem_of_notesPsi_eq_zero hβ e⟩)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (notesPsi_surjective hβ e))

end NotesCore

/-! ### From the power series back to polynomials

`w = ((1 + X)^(3^a) − 1)/X` is a distinguished polynomial (monic, its other coefficients divisible
by 3, since `(1 + X)^(3^a) ≡ 1 + X^(3^a) (mod 3)`), so `ℤ₃[X]/(w) = ℤ₃⟦X⟧/(w)`; there the
factor `R` of Step 1 and the Eisenstein `Q` differ by a unit, so the ideals `(w, XR)` and
`(w, XQ)` of `ℤ₃[X]` are equal. -/

section Transfer

theorem geomW_mul_X (N : ℕ) : geomW N * X = (1 + X) ^ N - 1 := by
  have := geom_sum_mul (1 + X : ℤ_[3][X]) N
  rwa [add_sub_cancel_left] at this

theorem geomW_monic (N : ℕ) (hN : 1 ≤ N) : (geomW N).Monic := by
  have h : ((1 + X : ℤ_[3][X]) ^ N - 1).Monic := by
    refine Monic.sub_of_left ((show (1 + X : ℤ_[3][X]) = X + C 1 by simp [add_comm]) ▸
      (monic_X_add_C 1).pow N) ?_
    rw [degree_one, show (1 + X : ℤ_[3][X]) = X + C 1 by simp [add_comm], degree_pow,
      degree_X_add_C, nsmul_one]
    exact_mod_cast hN
  rw [← geomW_mul_X] at h
  rwa [Monic, leadingCoeff_mul_X] at h

theorem geomW_map_toZMod (a : ℕ) :
    (geomW (3 ^ a)).map PadicInt.toZMod = X ^ (3 ^ a - 1) := by
  have h := congrArg (Polynomial.map PadicInt.toZMod) (geomW_mul_X (3 ^ a))
  rw [Polynomial.map_mul, map_X, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, add_pow_char_pow, one_pow,
    add_sub_cancel_left, ← pow_sub_one_mul (by positivity : 3 ^ a ≠ 0)] at h
  simp only [map_X] at h
  exact mul_right_cancel₀ X_ne_zero h

theorem geomW_isDistinguishedAt (a : ℕ) :
    (geomW (3 ^ a)).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3]) := by
  have hmon := geomW_monic (3 ^ a) (Nat.one_le_pow _ _ (by norm_num))
  have hdeg : (geomW (3 ^ a)).natDegree = 3 ^ a - 1 := by
    rw [← hmon.natDegree_map PadicInt.toZMod, geomW_map_toZMod, natDegree_X_pow]
  refine ⟨⟨fun {i} hi => ?_⟩, hmon⟩
  rw [mem_maximalIdeal_iff_toZMod, ← coeff_map, geomW_map_toZMod, coeff_X_pow,
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- If a polynomial `p` is a polynomial `q` times a power series, then `p ∈ (w, q)` for a
distinguished `w`. -/
theorem mem_span_of_coe_eq_mul {w : ℤ_[3][X]}
    (hw : w.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3])) {p q : ℤ_[3][X]}
    {u : PowerSeries ℤ_[3]} (h : (p : PowerSeries ℤ_[3]) = q * u) :
    p ∈ Ideal.span {w, q} := by
  set e := hw.algEquivQuotient
  have he (r : ℤ_[3][X]) : e (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (r : PowerSeries ℤ_[3]) :=
    rfl
  obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ u))
  have hpq : Ideal.Quotient.mk (Ideal.span {w}) p = Ideal.Quotient.mk _ (q * V) := by
    apply e.injective
    rw [he p, show Ideal.Quotient.mk (Ideal.span {w}) (q * V) =
      Ideal.Quotient.mk (Ideal.span {w}) q * Ideal.Quotient.mk _ V from map_mul _ _ _, map_mul e,
      he q, hV, AlgEquiv.apply_symm_apply, ← map_mul, ← h]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hpq)
  exact Ideal.mem_span_pair.mpr ⟨k, V, by linear_combination hk⟩

/-- The ideals `(w, p)` and `(w, q)` agree when `p` and `q` differ by a unit power series. -/
theorem span_pair_eq_of_coe_eq_mul {w : ℤ_[3][X]}
    (hw : w.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3])) {p q : ℤ_[3][X]}
    {u : PowerSeries ℤ_[3]} (hu : IsUnit u) (h : (p : PowerSeries ℤ_[3]) = q * u) :
    Ideal.span {w, p} = Ideal.span {w, q} := by
  obtain ⟨v, rfl⟩ := hu
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact mem_span_of_coe_eq_mul hw h
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact mem_span_of_coe_eq_mul hw (u := ↑v⁻¹) (by rw [h, mul_assoc, Units.mul_inv, mul_one])

end Transfer

/-! ### Splitting off the free part

`R[X]/(Xp, Xq) ≅ R × R[X]/(p, q)` as groups, by `f ↦ (f(0), f/X)`: the exact sequence
`0 → R[X]/(p, q) → R[X]/(Xp, Xq) → R[X]/(X) = R → 0` of Step 3, split by the constants. -/

section SplitX

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- `f ↦ (f(0), (f − f(0))/X mod (p, q))`. -/
noncomputable def splitX (p q : R[X]) : R[X] →+ R × (R[X] ⧸ (Ideal.span {p, q}).toAddSubgroup) where
  toFun f := (f.coeff 0, QuotientAddGroup.mk (f /ₘ X))
  map_zero' := by simp
  map_add' f g := by simp [add_divByMonic]

theorem splitX_surjective (p q : R[X]) : Function.Surjective (splitX p q) := by
  rintro ⟨r, x⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨C r + X * g, ?_⟩
  have : (C r + X * g) /ₘ X = g := by
    rw [add_divByMonic, divByMonic_eq_zero_iff monic_X |>.mpr (by
      exact lt_of_le_of_lt degree_C_le (by rw [degree_X]; exact WithBot.coe_lt_coe.mpr one_pos)),
      zero_add, mul_divByMonic_cancel_left _ monic_X]
  simp [splitX, this]

omit [Nontrivial R] in
theorem splitX_ker (p q : R[X]) :
    (splitX p q).ker = (Ideal.span {X * p, X * q}).toAddSubgroup := by
  ext f
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
  have hf : f = C (f.coeff 0) + X * (f /ₘ X) := by
    conv_lhs => rw [← modByMonic_add_div f X, modByMonic_X, ← coeff_zero_eq_eval_zero]
  simp only [splitX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h1
    rw [hf, h0, map_zero, zero_add, ← hab]
    exact Ideal.mem_span_pair.mpr ⟨a, b, by ring⟩
  · intro h
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
    have hg : f /ₘ X = a * p + b * q := by
      rw [← hab, show a * (X * p) + b * (X * q) = X * (a * p + b * q) by ring,
        mul_divByMonic_cancel_left _ monic_X]
    refine ⟨?_, hg ▸ Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩⟩
    rw [← hab]; simp [mul_coeff_zero]

/-- **The free part splits off**: `R[X]/(Xp, Xq) ≃+ R × R[X]/(p, q)`. -/
noncomputable def splitXEquiv (p q : R[X]) :
    (R[X] ⧸ (Ideal.span {X * p, X * q}).toAddSubgroup) ≃+
      R × (R[X] ⧸ (Ideal.span {p, q}).toAddSubgroup) :=
  (QuotientAddGroup.quotientAddEquivOfEq (splitX_ker p q).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (splitX_surjective p q))

end SplitX

/-- **The notes on `3^(e+1)` notes, over `ℤ₃`**: for the integer polynomial `R` of Step 1,
`ℤ₃[X]/(Xw, X²R)`, which is the cokernel of the note graph's Laplacian over `ℤ₃` written in
`X = y − 1`, is `ℤ₃ × Z/3^e × Z/3^(e+2) × Z/3^(e+1)`. -/
theorem nonempty_notesThreeAdicEquiv (R : ℤ[X]) (h0 : R.coeff 0 ≡ 6 [ZMOD 9])
    (h1 : 3 ∣ R.coeff 1) (h2 : R.coeff 2 ≡ 1 [ZMOD 3]) (e : ℕ) :
    Nonempty ((ℤ_[3][X] ⧸ (Ideal.span {X * geomW (3 ^ (e + 1)),
        X * (X * R.map (Int.castRingHom ℤ_[3]))}).toAddSubgroup) ≃+
      ℤ_[3] × ZMod (3 ^ e) × ZMod (3 ^ (e + 2)) × ZMod (3 ^ (e + 1))) := by
  obtain ⟨α, β, γ, u, hu, hβ, hR⟩ := exists_eisenstein_factor R h0 h1 h2
  have hspan : Ideal.span {geomW (3 ^ (e + 1)), X * R.map (Int.castRingHom ℤ_[3])} =
      Ideal.span {X * eisQ α β, geomW (3 ^ (e + 1))} := by
    rw [Set.pair_comm (X * eisQ α β)]
    refine span_pair_eq_of_coe_eq_mul (geomW_isDistinguishedAt _) hu ?_
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X, hR, mul_assoc]
    rfl
  exact ⟨(splitXEquiv _ _).trans (AddEquiv.prodCongr (AddEquiv.refl _)
    ((QuotientAddGroup.quotientAddEquivOfEq (congrArg Submodule.toAddSubgroup hspan)).trans
      (notesCoreEquiv hβ e)))⟩

end Sandpile
