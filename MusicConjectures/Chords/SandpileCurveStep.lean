module

public import MusicConjectures.Chords.SandpileCurveRegular
public import MusicConjectures.Chords.SandpileLinkStep

/-!
# H₂, row E1: Lemma 2 and the step for `𝔹`, in terms of orders on the branches

Lemma 2 of `notes/problems/sandpile-h2-torus.md` (§3) and Proposition 1 of
`notes/problems/sandpile-h2-pairs.md` (§2), stated for elements of
`𝔹 = ℤ₃⟦u, v⟧/(uv − 6)` through their orders on the two branches modulo 3
(`Sandpile.CurveRing.branchU`, `branchV`). The elements `g^φ − 1` and `(g^φ − 1)/z` come in
`SandpileCurvePowers.lean`; here only their orders are used.

* `Sandpile.CurveRing.exists_eq_pow_add_pow`: an element of order at least `δ ≥ 1` on both
  branches is `u^δ P + v^δ Q + 3k`, with `P`, `Q` lifting the two branch series divided by
  `X^δ`.
* `Sandpile.CurveRing.exists_pow_succ_eq`: if `x` has order exactly `n ≥ 2` on both branches,
  then `u^(n+1)` and `v^(n+1)` lie in `(x) + 3𝔪`.
* `Sandpile.CurveRing.exists_sq_eq`: **Lemma 2.** If moreover `x₂` has order at least `δ ≥ 2`
  on both branches and `2δ ≥ n + 1`, then `x₂² ∈ (x) + 3𝔪`. The normal form
  `c + uF(u) + vG(v)` of the note is not needed: `u x = u^(n+1) P + 6 v^(n−1) Q + 3 u k`.
* `Sandpile.CurveRing.colon_three_eq`: **Proposition 1** (pairs §2), the step for `𝔹`: with
  `Φ = 3 + 3x₂ + x₂²`, if `(x₁, x₂')` is primary to `𝔪`, then so is `(x₁, Φx₂')`, it is a regular
  pair, and `((x₁, Φx₂') : 3) = (x₁, x₂')`. In the application `x₂ = z x₂'` and
  `Φ x₂' = (g^(3f₂) − 1)/z`; here `x₂` and `x₂'` are unrelated.

Ours; the linkage it ends with is `KnownResults/RingTheory/Regular/LinkageTwo.lean`.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace Sandpile

namespace CurveRing

theorem u_mem : u ∈ maximalIdeal CurveRing := by
  rw [maximalIdeal_eq]; exact Ideal.subset_span (by simp)

theorem v_mem : v ∈ maximalIdeal CurveRing := by
  rw [maximalIdeal_eq]; exact Ideal.subset_span (by simp)

theorem three_mem : (3 : CurveRing) ∈ maximalIdeal CurveRing := by
  rw [three_eq]; exact Ideal.mul_mem_right _ _ u_mem

theorem six_mem : (6 : CurveRing) ∈ maximalIdeal CurveRing := by
  rw [← u_mul_v]; exact Ideal.mul_mem_right _ _ u_mem

/-- The two branches of an element have the same constant term. -/
theorem constantCoeff_branchU_eq_branchV (x : CurveRing) :
    constantCoeff (branchU x) = constantCoeff (branchV x) := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  change constantCoeff (BiSeries.branchU F) = constantCoeff (BiSeries.branchV F)
  simp [BiSeries.branchU, BiSeries.branchV]

/-- An element of positive order on the branch `v = 0` lies in `𝔪`. -/
theorem mem_maximalIdeal_of_branchU {x : CurveRing} {d : ℕ} (hd : 1 ≤ d) {r : (ZMod 3)⟦X⟧}
    (h : branchU x = X ^ d * r) : x ∈ maximalIdeal CurveRing := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, h]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp [pow_succ]

/-- An element of order at least `δ ≥ 1` on both branches is `u^δ P + v^δ Q + 3k`. -/
theorem exists_eq_pow_add_pow {x : CurveRing} {δ : ℕ} (hδ : 1 ≤ δ) {r s : (ZMod 3)⟦X⟧}
    (hU : branchU x = X ^ δ * r) (hV : branchV x = X ^ δ * s) :
    ∃ P Q k : CurveRing, branchU P = r ∧ branchV Q = s ∧
      x = u ^ δ * P + v ^ δ * Q + 3 * k := by
  obtain ⟨P, hPU, hPV⟩ := exists_branch_eq r (C (constantCoeff r)) (by simp)
  obtain ⟨Q, hQU, hQV⟩ := exists_branch_eq (C (constantCoeff s)) s (by simp)
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 1 := ⟨δ - 1, by omega⟩
  have h1 : branchU (x - (u ^ (e + 1) * P + v ^ (e + 1) * Q)) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, branchU_u, branchU_v, hU, hPU]
    simp [pow_succ]
  have h2 : branchV (x - (u ^ (e + 1) * P + v ^ (e + 1) * Q)) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, branchV_u, branchV_v, hV, hQV]
    simp [pow_succ]
  obtain ⟨k, hk⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff _).1 ⟨h1, h2⟩
  exact ⟨P, Q, k, hPU, hQV, by linear_combination hk⟩

/-- If `x` has order exactly `n ≥ 2` on both branches, `u^(n+1)` lies in `(x) + 3𝔪`. -/
theorem exists_pow_succ_eq_u {x : CurveRing} {n : ℕ} (hn : 2 ≤ n) {p q : (ZMod 3)⟦X⟧}
    (hp : constantCoeff p ≠ 0) (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) :
    ∃ a m, m ∈ maximalIdeal CurveRing ∧ u ^ (n + 1) = a * x + 3 * m := by
  obtain ⟨P, Q, k, hP, -, hx⟩ := exists_eq_pow_add_pow (by omega) hU hV
  obtain ⟨P', hP'⟩ := ((isUnit_iff P).2 (by rw [hP]; exact hp)).exists_left_inv
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  refine ⟨P' * u, -(P' * (2 * v ^ e * Q + u * k)), ?_, ?_⟩
  · refine (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.add_mem _ ?_
      (Ideal.mul_mem_right _ _ u_mem)))
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ v_mem _
      (by omega)))
  · have huv := u_mul_v
    rw [hx]
    linear_combination (-(u ^ (e + 1 + 1)) * hP') + (-(P' * v ^ e * Q)) * huv

/-- If `x` has order exactly `n ≥ 2` on both branches, `v^(n+1)` lies in `(x) + 3𝔪`. -/
theorem exists_pow_succ_eq_v {x : CurveRing} {n : ℕ} (hn : 2 ≤ n) {p q : (ZMod 3)⟦X⟧}
    (hq : constantCoeff q ≠ 0) (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) :
    ∃ a m, m ∈ maximalIdeal CurveRing ∧ v ^ (n + 1) = a * x + 3 * m := by
  obtain ⟨P, Q, k, -, hQ, hx⟩ := exists_eq_pow_add_pow (by omega) hU hV
  have hQ0 : constantCoeff (branchU Q) ≠ 0 := by
    have := constantCoeff_branchU_eq_branchV Q
    rw [this, hQ]; exact hq
  obtain ⟨Q', hQ'⟩ := ((isUnit_iff Q).2 hQ0).exists_left_inv
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  refine ⟨Q' * v, -(Q' * (2 * u ^ e * P + v * k)), ?_, ?_⟩
  · refine (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.add_mem _ ?_
      (Ideal.mul_mem_right _ _ v_mem)))
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ u_mem _
      (by omega)))
  · have huv := u_mul_v
    rw [hx]
    linear_combination (-(v ^ (e + 1 + 1)) * hQ') + (-(Q' * u ^ e * P)) * huv

/-- **Lemma 2** (torus §3, pairs §2): if `x₁` has order exactly `n ≥ 2` on both branches and
`x₂` has order at least `δ ≥ 2` on both, with `2δ ≥ n + 1`, then `x₂² ∈ (x₁) + 3𝔪`. -/
theorem exists_sq_eq {x₁ x₂ : CurveRing} {n δ : ℕ} (hn : 2 ≤ n) (hδ : 2 ≤ δ)
    (hnδ : n + 1 ≤ 2 * δ) {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0)
    (hq : constantCoeff q ≠ 0) (hU : branchU x₁ = X ^ n * p) (hV : branchV x₁ = X ^ n * q)
    (h₂U : branchU x₂ = X ^ δ * r) (h₂V : branchV x₂ = X ^ δ * s) :
    ∃ j β, β ∈ maximalIdeal CurveRing ∧ x₂ ^ 2 = j * x₁ + 3 * β := by
  obtain ⟨P, Q, k, -, -, hx⟩ := exists_eq_pow_add_pow (by omega) h₂U h₂V
  obtain ⟨a, m, hm, ha⟩ := exists_pow_succ_eq_u hn hp hU hV
  obtain ⟨b, m', hm', hb⟩ := exists_pow_succ_eq_v hn hq hU hV
  obtain ⟨f, rfl⟩ : ∃ f, δ = f + 1 := ⟨δ - 1, by omega⟩
  set w := 2 * (f + 1) - (n + 1)
  have hw : 2 * (f + 1) = w + (n + 1) := by omega
  refine ⟨u ^ w * P ^ 2 * a + v ^ w * Q ^ 2 * b,
    u ^ w * P ^ 2 * m + v ^ w * Q ^ 2 * m' + 4 * 6 ^ f * P * Q +
      2 * k * (u ^ (f + 1) * P + v ^ (f + 1) * Q) + 3 * k ^ 2, ?_, ?_⟩
  · have h6 : (6 : CurveRing) ^ f ∈ maximalIdeal CurveRing :=
      Ideal.pow_mem_of_mem _ six_mem _ (by omega)
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hm')) ?_) ?_) ?_
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h6))
    · exact Ideal.mul_mem_left _ _ (Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ u_mem _ (by omega)))
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ v_mem _ (by omega))))
    · exact Ideal.mul_mem_right _ _ three_mem
  · have huv := u_mul_v
    have h6 : (u * v) ^ (f + 1) = 6 * 6 ^ f := by rw [huv, pow_succ, mul_comm]
    rw [hx]
    have hu2 : u ^ (2 * (f + 1)) = u ^ w * u ^ (n + 1) := by rw [hw, pow_add]
    have hv2 : v ^ (2 * (f + 1)) = v ^ w * v ^ (n + 1) := by rw [hw, pow_add]
    linear_combination (u ^ w * P ^ 2) * ha + (v ^ w * Q ^ 2) * hb + (2 * P * Q) * h6 +
      P ^ 2 * hu2 + Q ^ 2 * hv2

/-- **Proposition 1** (pairs §2; torus §3 for the levels `π^a O`), **the step for `𝔹`.** Let
`x₁` have order exactly `n ≥ 2` on both branches, `x₂` order at least `δ ≥ 2` on both, with
`2δ ≥ n + 1`, and put `Φ = 3 + 3x₂ + x₂²`. If `(x₁, x₂')` is primary to `𝔪`, then
`(x₁, Φx₂')` is primary to `𝔪`, it is a regular pair, and `((x₁, Φx₂') : 3) = (x₁, x₂')`. -/
theorem colon_three_eq {x₁ x₂ x₂' : CurveRing} {n δ : ℕ} (hn : 2 ≤ n) (hδ : 2 ≤ δ)
    (hnδ : n + 1 ≤ 2 * δ) {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0)
    (hq : constantCoeff q ≠ 0) (hU : branchU x₁ = X ^ n * p) (hV : branchV x₁ = X ^ n * q)
    (h₂U : branchU x₂ = X ^ δ * r) (h₂V : branchV x₂ = X ^ δ * s)
    (hI : maximalIdeal CurveRing ≤ (Ideal.span {x₁, x₂'}).radical) :
    maximalIdeal CurveRing ≤ (Ideal.span {x₁, (3 + 3 * x₂ + x₂ ^ 2) * x₂'}).radical ∧
      RingTheory.Sequence.IsWeaklyRegular CurveRing [x₁, (3 + 3 * x₂ + x₂ ^ 2) * x₂'] ∧
      (Ideal.span {x₁, (3 + 3 * x₂ + x₂ ^ 2) * x₂'}).colon ({3} : Set CurveRing) =
        Ideal.span {x₁, x₂'} := by
  obtain ⟨j, β, hβ, hj⟩ := exists_sq_eq hn hδ hnδ hp hq hU hV h₂U h₂V
  have hx₂ : x₂ ∈ maximalIdeal CurveRing := mem_maximalIdeal_of_branchU (by omega) h₂U
  have hx₁ : x₁ ∈ maximalIdeal CurveRing := mem_maximalIdeal_of_branchU (by omega) hU
  set Φ := 3 + 3 * x₂ + x₂ ^ 2
  have hε : IsUnit (1 + x₂ + β) := by
    by_contra hne
    have h1 : 1 + x₂ + β ∈ maximalIdeal CurveRing := hne
    have : (1 : CurveRing) ∈ maximalIdeal CurveRing := by
      have := Ideal.sub_mem _ h1 (Ideal.add_mem _ hx₂ hβ)
      convert this using 1; ring
    exact (maximalIdeal.isMaximal CurveRing).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hΦ : Φ = 3 * (1 + x₂ + β) + j * x₁ + 0 * (Φ * x₂') := by
    simp only [Φ]; linear_combination hj
  have hrad := le_radical_of_step hε hΦ hI (le_radical_span_three hp hq hU hV)
  have hΦm : Φ ∈ maximalIdeal CurveRing := Ideal.add_mem _ (Ideal.add_mem _ three_mem
    (Ideal.mul_mem_left _ _ hx₂)) (Ideal.pow_mem_of_mem _ hx₂ _ (by norm_num))
  have hreg := isWeaklyRegular_of_le_radical hx₁ (Ideal.mul_mem_right _ _ hΦm) hrad
  exact ⟨hrad, hreg, colon_three_eq_of_isWeaklyRegular hreg hε hΦ⟩

end CurveRing

end Sandpile
