module

public import MusicConjectures.Chords.SandpileCurveRing
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import TauCeti.RingTheory.CohenMacaulay.RegularSequence
public import TauCeti.RingTheory.KrullDimension.PowerSeries
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.Tactic.LinearCombination

/-!
# H₂, row D: regular pairs in `𝔹`

`𝔹 = ℤ₃⟦u, v⟧/(uv − 6)` (`SandpileCurveRing.lean`) is a regular local ring of dimension two, so a
pair of elements of its maximal ideal `𝔪` is a regular sequence as soon as the ideal it spans is
primary to `𝔪` (torus §3 of `notes/problems/sandpile-h2-torus.md`). Here:

* `Sandpile.CurveRing.isRegularLocalRing`, `ringKrullDim_eq_two`: `ℤ₃⟦u, v⟧` is regular local of
  dimension 3 (power series over the discrete valuation ring `ℤ₃`), and `uv − 6` lies in `𝔪` but
  not in `𝔪²` (its constant term `−6` is not divisible by 9), so the quotient is regular local of
  dimension 2.
* `Sandpile.CurveRing.isWeaklyRegular_of_le_radical`: a pair in `𝔪` whose radical is `𝔪` is
  regular (a regular local ring is Cohen–Macaulay, and a system of parameters of a
  Cohen–Macaulay ring is a regular sequence).
* `Sandpile.CurveRing.le_radical_span_three`: if `x` has finite order on both branches modulo 3,
  then `(3, x)` is primary to `𝔪`: `u x` is `u^(n+1)` times a unit modulo 3.
* `Sandpile.le_radical_of_step`: the step of `notes/problems/sandpile-h2-pairs.md`, §2, keeps the
  ideals primary: if `(x₁, x₂)` and `(3, x₁)` are primary to `𝔪` and `Φ ∈ 3·(unit) + (x₁, Φx₂)`,
  then `(x₁, Φx₂)` is primary to `𝔪`. This replaces the argument of torus §3 through the points
  of the notes' curve: `Φ` kills `(x₁, x₂)` modulo `(x₁, Φx₂)`, so 3 does, and `(3, x₁)` is
  primary.

Sources (Tau Ceti, cited by declaration): `TauCeti.IsRegularLocalRing.quotient_span_singleton`
(Stacks 00NQ), `TauCeti.IsRegularLocalRing.isCohenMacaulay` (Stacks 00NQ),
`Module.IsCohenMacaulay.isRegular_of_le_radical` (Stacks 00N6),
`PowerSeries.ringKrullDim_of_isNoetherianRing`, and Tau Ceti's instance that power series over a
regular local ring are regular local. Ours otherwise.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace Sandpile

/-- **Primary ideals through a step.** Let `I = (x₁, x₂)` and `J = (x₁, Φx₂)` with
`Φ = 3ε + j₁x₁ + j₂Φx₂`, `ε` a unit. If every element of an ideal `𝔪` has a power in `I` and a
power in `(3, x₁)`, then it has a power in `J`. -/
theorem le_radical_of_step {R : Type*} [CommRing R] {𝔪 : Ideal R} {x₁ x₂ Φ ε j₁ j₂ : R}
    (hε : IsUnit ε) (hΦ : Φ = 3 * ε + j₁ * x₁ + j₂ * (Φ * x₂))
    (hI : 𝔪 ≤ (Ideal.span {x₁, x₂}).radical) (h3 : 𝔪 ≤ (Ideal.span {3, x₁}).radical) :
    𝔪 ≤ (Ideal.span {x₁, Φ * x₂}).radical := by
  intro t ht
  obtain ⟨N, hN⟩ := hI ht
  obtain ⟨K, hK⟩ := h3 ht
  rw [Ideal.mem_span_pair] at hN hK
  obtain ⟨a, b, hab⟩ := hN
  obtain ⟨c, d, hcd⟩ := hK
  obtain ⟨e, he⟩ := hε.exists_left_inv
  refine ⟨K + N, Ideal.mem_span_pair.2 ⟨d * t ^ N + c * e * (a * Φ - j₁ * t ^ N),
    c * e * (b - j₂ * t ^ N), ?_⟩⟩
  rw [pow_add, ← hcd, ← hab]
  linear_combination (c * e * (a * x₁ + b * x₂)) * hΦ + (3 * c * (a * x₁ + b * x₂)) * he

namespace CurveRing

/-- The constant term of a series in two variables. -/
noncomputable abbrev const₀ : BiSeries →+* ℤ_[3] := constantCoeff.comp constantCoeff

theorem const₀_mem_of_mem {f : BiSeries} (hf : f ∈ maximalIdeal BiSeries) :
    const₀ f ∈ Ideal.span {(3 : ℤ_[3])} := by
  have hm := PadicInt.maximalIdeal_eq_span_p (p := 3)
  rw [Nat.cast_ofNat] at hm
  rw [← hm, mem_maximalIdeal, mem_nonunits_iff]
  intro h
  rw [mem_maximalIdeal, mem_nonunits_iff] at hf
  exact hf (isUnit_iff_constantCoeff.2 (isUnit_iff_constantCoeff.2 h))

theorem uv_sub_six_notMem_sq :
    BiSeries.u * BiSeries.v - 6 ∉ maximalIdeal BiSeries ^ 2 := by
  intro h
  have hle : maximalIdeal BiSeries ≤ (Ideal.span {(3 : ℤ_[3])}).comap const₀ :=
    fun f hf => const₀_mem_of_mem hf
  have h2 : maximalIdeal BiSeries ^ 2 ≤ (Ideal.span {(9 : ℤ_[3])}).comap const₀ := by
    rw [pow_two]
    refine (Ideal.mul_mono hle hle).trans ?_
    refine (Ideal.le_comap_mul const₀).trans (Ideal.comap_mono ?_)
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  have h9 := h2 h
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h9
  obtain ⟨c, hc⟩ := h9
  have hv : const₀ (BiSeries.u * BiSeries.v - 6) = -6 := by
    simp [BiSeries.u, BiSeries.v, map_ofNat]
  rw [hv] at hc
  have h3 : (3 : ℤ_[3]) * (2 + 3 * c) = 0 := by linear_combination (-1 : ℤ_[3]) * hc
  have h3' : (2 : ℤ_[3]) + 3 * c = 0 := (mul_eq_zero.1 h3).resolve_left (by norm_num)
  have := congrArg red h3'
  rw [map_add, map_mul, map_ofNat, map_ofNat, map_zero] at this
  revert this; generalize red c = y; revert y; decide

theorem uv_sub_six_mem_maximalIdeal :
    BiSeries.u * BiSeries.v - 6 ∈ maximalIdeal BiSeries := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_constantCoeff]
  rw [show constantCoeff (constantCoeff (BiSeries.u * BiSeries.v - 6)) = (-6 : ℤ_[3]) by
    simp [BiSeries.u, BiSeries.v, map_ofNat]]
  intro h
  have := h.map red
  rw [map_neg, map_ofNat, show (-6 : ZMod 3) = 0 by decide] at this
  exact not_isUnit_zero this

/-- **`𝔹` is a regular local ring.** -/
instance isRegularLocalRing : IsRegularLocalRing CurveRing :=
  TauCeti.IsRegularLocalRing.quotient_span_singleton uv_sub_six_mem_maximalIdeal
    uv_sub_six_notMem_sq

theorem ringKrullDim_biSeries : ringKrullDim BiSeries = 3 := by
  rw [PowerSeries.ringKrullDim_of_isNoetherianRing, PowerSeries.ringKrullDim_of_isNoetherianRing,
    IsDiscreteValuationRing.ringKrullDim_eq_one]
  rfl

/-- **`𝔹` has dimension two.** -/
theorem ringKrullDim_eq_two : ringKrullDim CurveRing = 2 := by
  have hne : BiSeries.u * BiSeries.v - 6 ≠ 0 := fun h0 =>
    uv_sub_six_notMem_sq (h0 ▸ zero_mem _)
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hne) uv_sub_six_mem_maximalIdeal
  rw [ringKrullDim_biSeries] at h
  have h3 : (3 : WithBot ℕ∞) = 2 + 1 := rfl
  rw [h3] at h
  exact ENat.WithBot.add_one_cancel.1 h

/-- **Systems of parameters of `𝔹` are regular.** -/
theorem isWeaklyRegular_of_le_radical {x y : CurveRing} (hx : x ∈ maximalIdeal CurveRing)
    (hy : y ∈ maximalIdeal CurveRing)
    (h : maximalIdeal CurveRing ≤ (Ideal.span {x, y}).radical) :
    RingTheory.Sequence.IsWeaklyRegular CurveRing [x, y] := by
  refine (Module.IsCohenMacaulay.isRegular_of_le_radical
    (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := CurveRing)) (rs := [x, y]) ?_ ?_ ?_).1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption
  · rw [Module.annihilator_eq_bot.2 inferInstance, sup_bot_eq]
    convert h using 3
    ext r; simp [Set.mem_insert_iff]
  · rw [Module.supportDim_self_eq_ringKrullDim, ringKrullDim_eq_two]; rfl

/-- If `x` has finite order on both branches modulo 3, then `(3, x)` is primary to `𝔪`. -/
theorem le_radical_span_three {x : CurveRing} {n m : ℕ} {p q : (ZMod 3)⟦X⟧}
    (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ m * q) :
    maximalIdeal CurveRing ≤ (Ideal.span {3, x}).radical := by
  -- `u^(n+1)` and `v^(m+1)` lie in `(3, x)`.
  obtain ⟨P, hPU, hPV⟩ := exists_branch_eq p (C (constantCoeff p)) (by simp)
  obtain ⟨Q, hQU, hQV⟩ := exists_branch_eq (C (constantCoeff q)) q (by simp)
  have hPunit : IsUnit P := (isUnit_iff P).2 (by rw [hPU]; exact hp)
  have hQunit : IsUnit Q := (isUnit_iff Q).2 (by rw [hQU]; simpa using hq)
  obtain ⟨a, ha⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff (u ^ (n + 1) * P - u * x)).1
    ⟨by rw [map_sub, map_mul, map_mul, map_pow, branchU_u, hU, hPU]; ring,
      by rw [map_sub, map_mul, map_mul, map_pow, branchV_u]; simp⟩
  obtain ⟨b, hb⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff (v ^ (m + 1) * Q - v * x)).1
    ⟨by rw [map_sub, map_mul, map_mul, map_pow, branchU_v]; simp,
      by rw [map_sub, map_mul, map_mul, map_pow, branchV_v, hV, hQV]; ring⟩
  obtain ⟨P', hP'⟩ := hPunit.exists_left_inv
  obtain ⟨Q', hQ'⟩ := hQunit.exists_left_inv
  have hu : u ∈ (Ideal.span {3, x}).radical := ⟨n + 1, Ideal.mem_span_pair.2
    ⟨P' * a, P' * u, by linear_combination (-P') * ha + u ^ (n + 1) * hP'⟩⟩
  have hv : v ∈ (Ideal.span {3, x}).radical := ⟨m + 1, Ideal.mem_span_pair.2
    ⟨Q' * b, Q' * v, by linear_combination (-Q') * hb + v ^ (m + 1) * hQ'⟩⟩
  rw [maximalIdeal_eq, Ideal.span_le]
  intro r hr
  rcases hr with rfl | rfl
  · exact hu
  · exact hv

end CurveRing

end Sandpile
