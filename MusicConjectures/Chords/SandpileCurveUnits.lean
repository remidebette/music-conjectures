module

public import MusicConjectures.Chords.SandpileBranchOrder

/-!
# H₂: `g` and `h` in `𝔹`, and Lemma 1

On the notes' curve the two generators are functions of the parameter, and in
`𝔹 = ℤ₃⟦u, v⟧/(uv − 6)` (`SandpileCurveRing.lean`) they are

    g = (4 − 2u)(1 − v/4),    h = (u − 2)(1 − v/2)/(1 − u)

(`notes/problems/sandpile-tonnetz.md`, §6, "The curve is rational", item a): each is a function
of `u` times a function of `v`. Here they are units of `𝔹` (`Sandpile.CurveRing.gUnit`,
`hUnit`), and on the two branches modulo 3

    g ↦ 1 + u,  h ↦ (1 + u)/(1 − u)    and    g ↦ 1 − v,  h ↦ 1 + v

(`Sandpile.CurveRing.branchU_gh`, `branchV_gh`: `g^a h^c` is `(1 + u)^(a+c)(1 − u)^(−c)` and
`(1 − v)^a (1 + v)^c`), as torus §2 says. With `Sandpile.exists_isOneAdd_branch` this is

* `Sandpile.CurveRing.exists_isOneAdd_gh`, **Lemma 1** of `notes/problems/sandpile-h2-torus.md`
  for integer exponents: for `e = a + c(1 + ω) ≠ 0` of `π`-adic valuation `w`, `g^a h^c − 1`
  vanishes to order exactly `d_w` on each branch, with opposite leading coefficients.

That `g` and `h` are the functions of the notes' curve (that `𝔹` is the ring of that curve near
`g = h = 1`) belongs to the graph side (`notes/problems/sandpile-h2-lean.md`, row G). Ours.
-/

@[expose] public section

open PowerSeries

namespace Sandpile

namespace CurveRing

/-- `2` is a unit of `ℤ₃`. -/
theorem isUnit_two_padic : IsUnit (2 : ℤ_[3]) := by
  by_contra h
  have : (2 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat] at this
  exact absurd this (by decide)

/-- `1/2` in `ℤ₃`. -/
noncomputable def half : ℤ_[3] := (isUnit_two_padic.unit⁻¹ : ℤ_[3]ˣ)

theorem two_mul_half : 2 * half = 1 := isUnit_two_padic.mul_val_inv

theorem red_half : red half = 2 := by
  have h := congrArg red two_mul_half
  rw [map_mul, map_ofNat, map_one] at h
  revert h; generalize red half = x; revert x; decide

/-- A constant of `ℤ₃` in `ℤ₃⟦u, v⟧`. -/
noncomputable abbrev const (x : ℤ_[3]) : BiSeries := C (C x)

/-- The numerator of `g`: `(4 − 2u)(1 − v/4)`. -/
noncomputable def gNum : BiSeries := (4 - 2 * BiSeries.u) * (1 - BiSeries.v * const (half ^ 2))

/-- The numerator of `h`: `(u − 2)(1 − v/2)`. -/
noncomputable def hNum : BiSeries := (BiSeries.u - 2) * (1 - BiSeries.v * const half)

theorem branchU_gNum : BiSeries.branchU gNum = 1 + X := by
  have h4 : (4 : (ZMod 3)⟦X⟧) = 1 := by
    rw [← map_ofNat (C (R := ZMod 3)) 4, ← map_one (C (R := ZMod 3))]; congr 1
  have h2 : (2 : (ZMod 3)⟦X⟧) = -1 := by
    rw [← map_ofNat (C (R := ZMod 3)) 2, ← map_one (C (R := ZMod 3)), ← map_neg]; congr 1
  simp [gNum, BiSeries.branchU, map_ofNat, h4, h2]

theorem branchU_hNum : BiSeries.branchU hNum = 1 + X := by
  have h2 : (2 : (ZMod 3)⟦X⟧) = -1 := by
    rw [← map_ofNat (C (R := ZMod 3)) 2, ← map_one (C (R := ZMod 3)), ← map_neg]; congr 1
  simp [hNum, BiSeries.branchU, map_ofNat, h2]; ring

theorem branchV_gNum : BiSeries.branchV gNum = 1 - X := by
  have h4 : (4 : (ZMod 3)⟦X⟧) = 1 := by
    rw [← map_ofNat (C (R := ZMod 3)) 4, ← map_one (C (R := ZMod 3))]; congr 1
  have hc : C (red (half ^ 2)) = (1 : (ZMod 3)⟦X⟧) := by
    rw [map_pow, red_half, ← map_one (C (R := ZMod 3))]; congr 1
  simp only [gNum, BiSeries.branchV, map_mul, map_sub, map_ofNat, map_one, map_X, map_C,
    RingHom.comp_apply, constantCoeff_C, constantCoeff_X, map_zero, mul_zero, sub_zero]
  rw [hc, h4]; ring

theorem branchV_hNum : BiSeries.branchV hNum = 1 + X := by
  have h2 : (2 : (ZMod 3)⟦X⟧) = -1 := by
    rw [← map_ofNat (C (R := ZMod 3)) 2, ← map_one (C (R := ZMod 3)), ← map_neg]; congr 1
  have hc : C (red half) = (-1 : (ZMod 3)⟦X⟧) := by
    rw [red_half, ← map_one (C (R := ZMod 3)), ← map_neg]; congr 1
  simp only [hNum, BiSeries.branchV, map_mul, map_sub, map_ofNat, map_one, map_X, map_C,
    RingHom.comp_apply, constantCoeff_C, constantCoeff_X, map_zero]
  rw [hc, h2]; ring

theorem isUnit_of_branchU {f : BiSeries} {s : (ZMod 3)⟦X⟧} (hf : BiSeries.branchU f = s)
    (hs : constantCoeff s ≠ 0) : IsUnit (mk f) := by
  rw [isUnit_iff, branchU_mk, hf]; exact hs

/-- **`g`** as a unit of `𝔹`. -/
noncomputable def gUnit : CurveRingˣ := (isUnit_of_branchU branchU_gNum (by simp)).unit

/-- **`h`** as a unit of `𝔹`: `hNum / (1 − u)`. -/
noncomputable def hUnit : CurveRingˣ :=
  (isUnit_of_branchU branchU_hNum (by simp)).unit *
    (isUnit_of_branchU (f := 1 - BiSeries.u) (s := 1 - X)
      (by simp [BiSeries.branchU]) (by simp)).unit⁻¹

/-- `branchU` on units. -/
noncomputable abbrev branchUUnits : CurveRingˣ →* (ZMod 3)⟦X⟧ˣ := Units.map branchU.toMonoidHom

/-- `branchV` on units. -/
noncomputable abbrev branchVUnits : CurveRingˣ →* (ZMod 3)⟦X⟧ˣ := Units.map branchV.toMonoidHom

theorem branchUUnits_g : branchUUnits gUnit = onePlusX :=
  Units.ext (by simp [gUnit, branchU_gNum])

theorem branchVUnits_g : branchVUnits gUnit = oneMinusX :=
  Units.ext (by simp [gUnit, branchV_gNum])

theorem branchUUnits_h : branchUUnits hUnit = onePlusX * oneMinusX⁻¹ := by
  rw [hUnit, map_mul, map_inv]
  congr 1
  · exact Units.ext (by simp [branchU_hNum])
  · congr 1; exact Units.ext (by simp [BiSeries.branchU])

theorem branchVUnits_h : branchVUnits hUnit = onePlusX := by
  rw [hUnit, map_mul, map_inv]
  have h1 : branchVUnits (isUnit_of_branchU (f := 1 - BiSeries.u) (s := 1 - X)
      (by simp [BiSeries.branchU]) (by simp)).unit = 1 :=
    Units.ext (by simp [BiSeries.branchV])
  rw [h1, inv_one, mul_one]
  exact Units.ext (by simp [branchV_hNum])

/-- `g^a h^c` on the branch `v = 0` is `(1 + u)^(a + c) (1 − u)^(−c)`. -/
theorem branchU_gh (a c : ℤ) : branchUUnits (gUnit ^ a * hUnit ^ c) = branchSeriesU a c := by
  rw [map_mul, map_zpow, map_zpow, branchUUnits_g, branchUUnits_h, branchSeriesU, mul_zpow,
    zpow_add, inv_zpow', mul_assoc]

/-- `g^a h^c` on the branch `u = 0` is `(1 − v)^a (1 + v)^c`. -/
theorem branchV_gh (a c : ℤ) : branchVUnits (gUnit ^ a * hUnit ^ c) = branchSeriesV a c := by
  rw [map_mul, map_zpow, map_zpow, branchVUnits_g, branchVUnits_h, branchSeriesV]

/-- **Lemma 1** (torus §2), for integer exponents: if `(a, c) ≠ (0, 0)` and `w` is the
`π`-adic valuation of `a + c(1 + ω)`, then on the two branches `g^a h^c` is
`1 + α X^(d_w) + …` and `1 − α X^(d_w) + …` with `α ≠ 0`; so `g^a h^c − 1` vanishes to order
exactly `d_w` on each branch, with opposite leading coefficients. -/
theorem exists_isOneAdd_gh (a c : ℤ) (h : (a, c) ≠ (0, 0)) :
    ∃ α : ZMod 3, α ≠ 0 ∧
      IsOneAdd (branchOrder (eisensteinVal a c)) α (branchU (gUnit ^ a * hUnit ^ c : CurveRingˣ)) ∧
      IsOneAdd (branchOrder (eisensteinVal a c)) (-α)
        (branchV (gUnit ^ a * hUnit ^ c : CurveRingˣ)) := by
  obtain ⟨α, hα, hU, hV⟩ := exists_isOneAdd_branch a c h
  refine ⟨α, hα, ?_, ?_⟩
  · have := congrArg Units.val (branchU_gh a c)
    rw [← this] at hU; exact hU
  · have := congrArg Units.val (branchV_gh a c)
    rw [← this] at hV; exact hV

end CurveRing

end Sandpile
