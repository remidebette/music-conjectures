module

public import MusicConjectures.Chords.SandpileCurveUnits
public import MusicConjectures.Chords.SandpileCurveStep

/-!
# H₂, row E1: the elements `g^φ − 1`, `(g^φ − 1)/z`, and the step for `𝔹` at a basis

The exponents are `φ = a + c(1 + ω) ∈ O = ℤ[ω]`, written as pairs `(a, c)`, and
`g^φ = g^a h^c` (`notes/problems/sandpile-h2-torus.md`, §1). With `z = h − 1`:

* `Sandpile.CurveRing.g_eq`, `mul_one_sub_u`: in `𝔹`, `g = 1 + z(u − 1)` and
  `z(1 − u) = 2u + v − 6` (item a of "The curve is rational": `g = 7 − 2u − v`).
* `Sandpile.CurveRing.xp φ`: the element `(g^φ − 1)/z` (it exists, as `g − 1` and `h − 1` are
  multiples of `z` and these form a group under products and inverses, and it is unique, as `𝔹`
  is a domain).
* `Sandpile.CurveRing.branch_xp`: for `φ ≠ 0` of `π`-adic valuation `w`, `xp φ` has order exactly
  `d_w − 1` on both branches (Lemma 1, and `z` of order one on both).
* `Sandpile.CurveRing.xp_three_mul`: `xp (3φ) = Φ · xp φ` with `Φ = 3 + 3x + x²`,
  `x = g^φ − 1 = z · xp φ`.
* `Sandpile.CurveRing.three_mem_span_xp_pi`: `3 ∈ (xp π, xp 3)`, the ideal of the level `πO`
  (torus §4″, "level one"), so this ideal is primary to `𝔪`
  (`le_radical_span_xp_pi`): the base of the chains.
* `Sandpile.CurveRing.colon_three_eq_xp`: **Proposition 1** of
  `notes/problems/sandpile-h2-pairs.md` at a basis: for `f₁` of valuation `v₂ ≥ 2` and `f₂` of
  valuation `v₁ ≥ 1` with `d_(v₂) ≤ 2d_(v₁)`, if `(xp f₁, xp f₂)` is primary to `𝔪`, then
  `(xp f₁, xp (3f₂))` is primary, a regular pair, and `((xp f₁, xp (3f₂)) : 3) = (xp f₁, xp f₂)`.

Ours.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace Sandpile

namespace CurveRing

/-- `z = h − 1`. -/
noncomputable def z : CurveRing := (hUnit : CurveRing) - 1

theorem mk_const_half_mul_two : mk (const half) * 2 = 1 := by
  rw [← map_ofNat mk 2, ← map_mul, ← map_one mk]
  congr 1
  have h := congrArg (C.comp C : ℤ_[3] →+* BiSeries) two_mul_half
  rw [map_mul, map_one, map_ofNat] at h
  rw [mul_comm]; exact h

/-- `h (1 − u) = u + v − 5`. -/
theorem h_mul_one_sub_u : (hUnit : CurveRing) * (1 - u) = u + v - 5 := by
  have hH := mk_const_half_mul_two
  have huv := u_mul_v
  have : (hUnit : CurveRing) * (1 - u) = mk hNum := by
    rw [hUnit, Units.val_mul, mul_assoc]
    simp only [IsUnit.unit_spec]
    rw [show (1 - u : CurveRing) = mk (1 - BiSeries.u) by simp, IsUnit.val_inv_mul, mul_one]
  rw [this, hNum]
  simp only [map_mul, map_sub, map_one, map_ofNat]
  linear_combination (-(mk (const half)) * 1) * huv + (v - 3) * hH

/-- `z (1 − u) = 2u + v − 6`. -/
theorem z_mul_one_sub_u : z * (1 - u) = 2 * u + v - 6 := by
  rw [z]; linear_combination h_mul_one_sub_u

/-- `g = 1 + z(u − 1)`, that is `g = 7 − 2u − v`. -/
theorem g_eq : (gUnit : CurveRing) = 1 + z * (u - 1) := by
  have hH := mk_const_half_mul_two
  have huv := u_mul_v
  have hz := z_mul_one_sub_u
  have : (gUnit : CurveRing) = mk gNum := by simp [gUnit]
  have hc : mk (const (half ^ 2)) = mk (const half) ^ 2 := by
    rw [← map_pow]; congr 1; simp only [const, map_pow]
  rw [this, gNum]
  simp only [map_mul, map_sub, map_one, map_ofNat]
  rw [hc]
  set H := mk (const half)
  linear_combination (2 * H ^ 2) * huv + ((3 - v) * (2 * H + 1)) * hH + hz

theorem branchU_z_mul : branchU z * (1 - X) = -X := by
  have h := congrArg branchU z_mul_one_sub_u
  simp only [map_mul, map_sub, map_one, map_add, map_ofNat, branchU_u, branchU_v] at h
  rw [h]
  have h2 : (2 : (ZMod 3)⟦X⟧) = -1 := by
    rw [← map_ofNat (C (R := ZMod 3)) 2, ← map_one (C (R := ZMod 3)), ← map_neg]; congr 1
  simp [h2]

theorem branchV_z : branchV z = X := by
  have h := congrArg branchV z_mul_one_sub_u
  rw [map_mul, map_sub, map_one, map_sub, map_add, map_mul, map_ofNat, map_ofNat, branchV_u,
    branchV_v] at h
  simpa using h

theorem z_ne_zero : z ≠ 0 := by
  intro h
  have := branchV_z
  rw [h, map_zero] at this
  exact X_ne_zero this.symm

/-- `g^φ = g^a h^c` for `φ = a + c(1 + ω)`. -/
noncomputable def gpow (φ : ℤ × ℤ) : CurveRingˣ := gUnit ^ φ.1 * hUnit ^ φ.2

theorem gpow_add (φ ψ : ℤ × ℤ) : gpow (φ + ψ) = gpow φ * gpow ψ := by
  simp only [gpow, Prod.fst_add, Prod.snd_add, zpow_add, mul_assoc]
  rw [mul_left_comm (gUnit ^ ψ.1)]

/-- The units `1 + z t`. -/
def zUnits : Subgroup CurveRingˣ where
  carrier := {w | ∃ t, (w : CurveRing) = 1 + z * t}
  mul_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t + z * s * t, by rw [Units.val_mul, hs, ht]; ring⟩
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro a ⟨s, hs⟩
    refine ⟨-((a⁻¹ : CurveRingˣ) : CurveRing) * s, ?_⟩
    have h := Units.inv_mul a
    rw [hs] at h
    linear_combination h

theorem mem_zUnits {w : CurveRingˣ} : w ∈ zUnits ↔ ∃ t, (w : CurveRing) = 1 + z * t := Iff.rfl

theorem gpow_mem (φ : ℤ × ℤ) : gpow φ ∈ zUnits := by
  refine Subgroup.mul_mem _ (Subgroup.zpow_mem _ (mem_zUnits.2 ⟨u - 1, g_eq⟩) _)
    (Subgroup.zpow_mem _ (mem_zUnits.2 ⟨1, by rw [z]; ring⟩) _)

/-- `(g^φ − 1)/z`. -/
noncomputable def xp (φ : ℤ × ℤ) : CurveRing := (mem_zUnits.1 (gpow_mem φ)).choose

theorem z_mul_xp (φ : ℤ × ℤ) : z * xp φ = gpow φ - 1 := by
  have := (mem_zUnits.1 (gpow_mem φ)).choose_spec
  unfold xp; linear_combination -this

theorem xp_eq_of_z_mul {φ : ℤ × ℤ} {t : CurveRing} (h : z * t = gpow φ - 1) : xp φ = t :=
  mul_left_cancel₀ z_ne_zero (by rw [z_mul_xp, h])

theorem xp_zero : xp 0 = 0 := xp_eq_of_z_mul (by simp [gpow])

theorem xp_add (φ ψ : ℤ × ℤ) : xp (φ + ψ) = xp φ + xp ψ + z * xp φ * xp ψ := by
  refine xp_eq_of_z_mul ?_
  rw [gpow_add, Units.val_mul]
  have h1 := z_mul_xp φ
  have h2 := z_mul_xp ψ
  linear_combination (1 + z * xp ψ) * h1 + (gpow φ : CurveRing) * h2

theorem xp_neg (φ : ℤ × ℤ) : xp (-φ) = -(gpow (-φ) : CurveRing) * xp φ := by
  refine xp_eq_of_z_mul ?_
  have h := z_mul_xp φ
  have h0 : (gpow (-φ) : CurveRing) * gpow φ = 1 := by
    rw [← Units.val_mul, ← gpow_add, neg_add_cancel, gpow]; simp
  linear_combination (-(gpow (-φ) : CurveRing)) * h - h0

/-- `xp (3φ) = Φ · xp φ`, `Φ = 3 + 3x + x²`, `x = g^φ − 1`. -/
theorem xp_three_mul (φ : ℤ × ℤ) :
    xp (3 • φ) = (3 + 3 * (z * xp φ) + (z * xp φ) ^ 2) * xp φ := by
  refine xp_eq_of_z_mul ?_
  have h3 : gpow (3 • φ) = gpow φ ^ 3 := by
    rw [succ_nsmul, succ_nsmul, one_nsmul, gpow_add, gpow_add, pow_three, mul_assoc]
  rw [h3, Units.val_pow_eq_pow_val, ← sub_add_cancel (gpow φ : CurveRing) 1, ← z_mul_xp φ]
  ring

/-- The order of `xp φ` on the two branches: exactly `d_w − 1`, `w` the valuation of `φ`. -/
theorem branch_xp {φ : ℤ × ℤ} (hφ : φ ≠ 0) :
    ∃ p q : (ZMod 3)⟦X⟧, constantCoeff p ≠ 0 ∧ constantCoeff q ≠ 0 ∧
      branchU (xp φ) = X ^ (branchOrder (eisensteinVal φ.1 φ.2) - 1) * p ∧
      branchV (xp φ) = X ^ (branchOrder (eisensteinVal φ.1 φ.2) - 1) * q := by
  obtain ⟨α, hα, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := exists_isOneAdd_gh φ.1 φ.2 (by rw [Prod.mk.eta]; exact hφ)
  set d := branchOrder (eisensteinVal φ.1 φ.2)
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := branchOrder_pos (eisensteinVal φ.1 φ.2); omega⟩
  have hx := z_mul_xp φ
  have hU := congrArg branchU hx
  have hV := congrArg branchV hx
  rw [map_mul, map_sub, map_one] at hU hV
  change branchU z * branchU (xp φ) = branchU (gpow φ : CurveRing) - 1 at hU
  have hgU : branchU (gpow φ : CurveRing) = 1 + C α * X ^ d + X ^ (d + 1) * r := hr
  have hgV : branchV (gpow φ : CurveRing) = 1 + C (-α) * X ^ d + X ^ (d + 1) * r' := hr'
  rw [he] at hgU hgV
  rw [hgU] at hU
  rw [hgV, branchV_z] at hV
  refine ⟨-((C α + X * r) * (1 - X)), C (-α) + X * r', ?_, ?_, ?_, ?_⟩
  · simpa using hα
  · simpa using hα
  · rw [he, Nat.add_sub_cancel]
    have hz := branchU_z_mul
    have : X * (X ^ e * -((C α + X * r) * (1 - X)) - branchU (xp φ)) = 0 := by
      linear_combination (1 - X) * hU - (branchU (xp φ)) * hz
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h X_ne_zero
    · linear_combination -h
  · rw [he, Nat.add_sub_cancel]
    have : X * (X ^ e * (C (-α) + X * r') - branchV (xp φ)) = 0 := by
      linear_combination -hV
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h X_ne_zero
    · linear_combination -h

/-- The order of `g^φ − 1` on the two branches is at least `d_w`. -/
theorem branch_gpow_sub_one {φ : ℤ × ℤ} (hφ : φ ≠ 0) :
    ∃ r s : (ZMod 3)⟦X⟧,
      branchU (z * xp φ) = X ^ branchOrder (eisensteinVal φ.1 φ.2) * r ∧
      branchV (z * xp φ) = X ^ branchOrder (eisensteinVal φ.1 φ.2) * s := by
  obtain ⟨α, -, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := exists_isOneAdd_gh φ.1 φ.2 (by rw [Prod.mk.eta]; exact hφ)
  refine ⟨C α + X * r, C (-α) + X * r', ?_, ?_⟩
  · rw [z_mul_xp, map_sub, map_one]
    change branchU (gpow φ : CurveRing) - 1 = _
    rw [show branchU (gpow φ : CurveRing) = _ from hr]; ring
  · rw [z_mul_xp, map_sub, map_one]
    change branchV (gpow φ : CurveRing) - 1 = _
    rw [show branchV (gpow φ : CurveRing) = _ from hr']; ring

/-- **Proposition 1** (pairs §2) **at a basis**: the step for `𝔹`. -/
theorem colon_three_eq_xp {f₁ f₂ : ℤ × ℤ} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hv₂ : 2 ≤ eisensteinVal f₁.1 f₁.2) (hv₁ : 1 ≤ eisensteinVal f₂.1 f₂.2)
    (hd : branchOrder (eisensteinVal f₁.1 f₁.2) ≤ 2 * branchOrder (eisensteinVal f₂.1 f₂.2))
    (hI : maximalIdeal CurveRing ≤ (Ideal.span {xp f₁, xp f₂}).radical) :
    maximalIdeal CurveRing ≤ (Ideal.span {xp f₁, xp (3 • f₂)}).radical ∧
      RingTheory.Sequence.IsWeaklyRegular CurveRing [xp f₁, xp (3 • f₂)] ∧
      (Ideal.span {xp f₁, xp (3 • f₂)}).colon ({3} : Set CurveRing) =
        Ideal.span {xp f₁, xp f₂} := by
  obtain ⟨p, q, hp, hq, hU, hV⟩ := branch_xp hf₁
  obtain ⟨r, s, h₂U, h₂V⟩ := branch_gpow_sub_one hf₂
  have hn : 3 ≤ branchOrder (eisensteinVal f₁.1 f₁.2) :=
    (branchOrder_mono hv₂).trans' (by decide)
  have hδ : 2 ≤ branchOrder (eisensteinVal f₂.1 f₂.2) :=
    (branchOrder_mono hv₁).trans' (by decide)
  rw [xp_three_mul]
  exact colon_three_eq (by omega) hδ (by omega) hp hq hU hV h₂U h₂V hI

/-- `π = 1 − ω = 2 − (1 + ω)`. -/
def piE : ℤ × ℤ := (2, -1)

/-- **`3` lies in the ideal of the level `πO`** (torus §4″, "level one"): `πO` has the basis
`π, 3`, and `3 ∈ (xp π, xp 3)`. -/
theorem three_mem_span_xp_pi : (3 : CurveRing) ∈ Ideal.span {xp piE, xp (3 • (1, 0))} := by
  have hz := z_mul_one_sub_u
  have huv := u_mul_v
  have hg := g_eq
  -- `xp 1 = u − 1` and `h · xp π = 2u − 3 + z(u − 1)²`.
  have h1 : xp (1, 0) = u - 1 := xp_eq_of_z_mul (by simp [gpow, hg])
  have hh : (hUnit : CurveRing) = 1 + z := by rw [z]; ring
  have hpi : (hUnit : CurveRing) * xp piE = 2 * u - 3 + z * (u - 1) ^ 2 := by
    refine mul_left_cancel₀ z_ne_zero ?_
    have h0' : gpow piE * hUnit = gUnit ^ 2 := by simp [gpow, piE]
    have h0 : (gpow piE : CurveRing) * hUnit = (gUnit : CurveRing) ^ 2 := by
      rw [← Units.val_mul, h0', Units.val_pow_eq_pow_val]
    rw [mul_left_comm, z_mul_xp]
    linear_combination h0 + ((gUnit : CurveRing) + 1 + z * (u - 1)) * hg - hh
  have hB : xp (3 • ((1, 0) : ℤ × ℤ)) =
      (3 + 3 * (z * (u - 1)) + (z * (u - 1)) ^ 2) * (u - 1) := by
    rw [xp_three_mul, h1]
  have hu1 : IsUnit (u - 1) := (isUnit_iff _).2 (by rw [map_sub, branchU_u, map_one]; simp)
  have hW : IsUnit ((hUnit : CurveRing) * (u - 1) ^ 2) := hUnit.isUnit.mul (hu1.pow 2)
  set K := -(z * (u - 1) * (u - 2)) - (u - 3)
  have key : 3 * ((hUnit : CurveRing) * (u - 1) ^ 2) =
      ((hUnit : CurveRing) * K) * xp piE + (u - 2) * xp (3 • ((1, 0) : ℤ × ℤ)) := by
    linear_combination (-K) * hpi + (-(u - 2)) * hB + (3 * (u - 1) ^ 2) * hh + (-u) * hz -
      huv
  obtain ⟨Wi, hWi⟩ := hW.exists_left_inv
  refine Ideal.mem_span_pair.2 ⟨Wi * ((hUnit : CurveRing) * K), Wi * (u - 2), ?_⟩
  linear_combination (-Wi) * key + 3 * hWi

theorem piE_ne_zero : piE ≠ 0 := by decide

/-- **The ideal of the level `πO` is primary to `𝔪`**: the base of the chains. -/
theorem le_radical_span_xp_pi :
    maximalIdeal CurveRing ≤ (Ideal.span {xp piE, xp (3 • ((1, 0) : ℤ × ℤ))}).radical := by
  obtain ⟨p, q, hp, hq, hU, hV⟩ := branch_xp piE_ne_zero
  refine (le_radical_span_three hp hq hU hV).trans (Ideal.radical_mono ?_)
  rw [Ideal.span_le]
  intro r hr
  rcases hr with rfl | rfl
  · exact three_mem_span_xp_pi
  · exact Ideal.subset_span (by simp)

end CurveRing

end Sandpile
