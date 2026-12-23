module

public import MusicConjectures.Chords.SandpileCurveRing
public import MusicConjectures.Chords.SandpileH2Types
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# H₂, Lemma 1: the orders of `g^a h^c − 1` on the two branches

Lemma 1 of `notes/problems/sandpile-h2-torus.md`, §2, on the branches themselves. Modulo 3, on
the branch `v = 0` of `𝔹` the element `g^a h^c` is `(1 + u)^(a + c) (1 − u)^(−c)`, and on the
branch `u = 0` it is `(1 − v)^a (1 + v)^c` (torus §2; `Sandpile.branchU_gh`, `branchV_gh` in
`SandpileCurveUnits.lean`). For the exponent `e = a + c(1 + ω)` of `O = ℤ[ω]`, of
`π`-adic valuation `w` (`π = 1 − ω`, so that `w` is the 3-adic valuation of the norm
`a² + ac + c²`), both series are `1 + α X^(d_w) + …` and `1 − α X^(d_w) + …` with `α ≠ 0` in
`F₃`, where `d_w` is `Sandpile.branchOrder w`.

* `Sandpile.IsOneAdd d α f`: `f = 1 + α X^d + X^(d+1) r`. It is kept by products (the `α` add),
  integer powers (`n α`), and cubing, which in characteristic 3 sends `d` to `3d`.
* `Sandpile.eisensteinVal a c`: the 3-adic valuation of `a² + ac + c²`.
* `Sandpile.exists_isOneAdd_branch`: **Lemma 1** on the branches, for `(a, c) ≠ (0, 0)`.

The proof is the note's: write `(a, c) = 3^t (a₀, c₀)`; cubing is the Frobenius map, so `t = 0`
is enough; if `a₀ ≢ c₀` (mod 3) the linear terms are `±(a₀ − c₀)`; if `a₀ ≡ c₀`, then
`(1 + u)²/(1 − u) = 1 + u² + …` and `(1 − v)(1 + v) = 1 − v²` give `±c₀` at order 2.

Ours (elementary).
-/

@[expose] public section

open PowerSeries

namespace Sandpile

local notation "F3S" => (ZMod 3)⟦X⟧

/-- `f = 1 + α X^d + X^(d+1) r` for some `r`: `f − 1` vanishes to order `d`, with coefficient
`α` there (so to order exactly `d` when `α ≠ 0`). -/
def IsOneAdd (d : ℕ) (α : ZMod 3) (f : F3S) : Prop :=
  ∃ r : F3S, f = 1 + C α * X ^ d + X ^ (d + 1) * r

namespace IsOneAdd

theorem one (d : ℕ) : IsOneAdd d 0 1 := ⟨0, by simp⟩

theorem mul {d : ℕ} (hd : 1 ≤ d) {α β : ZMod 3} {f g : F3S} (hf : IsOneAdd d α f)
    (hg : IsOneAdd d β g) : IsOneAdd d (α + β) (f * g) := by
  obtain ⟨r, rfl⟩ := hf
  obtain ⟨s, rfl⟩ := hg
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine ⟨r + s + X ^ e * (C α + X * r) * (C β + X * s), ?_⟩
  rw [map_add]; ring

theorem pow {d : ℕ} (hd : 1 ≤ d) {α : ZMod 3} {f : F3S} (hf : IsOneAdd d α f) (n : ℕ) :
    IsOneAdd d (n * α) (f ^ n) := by
  induction n with
  | zero => simpa using one d
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hd hf

theorem inv {d : ℕ} (hd : 1 ≤ d) {α : ZMod 3} {f g : F3S} (hf : IsOneAdd d α f)
    (hfg : f * g = 1) : IsOneAdd d (-α) g := by
  obtain ⟨r, rfl⟩ := hf
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set s := -((C α + X * r) * g) with hs
  have hg : g = 1 + X ^ (e + 1) * s := by
    rw [hs]; linear_combination hfg
  refine ⟨-r - X ^ e * (C α + X * r) * s, ?_⟩
  rw [map_neg]
  linear_combination (1 - X ^ (e + 1) * (C α + X * r)) * hg + X ^ (e + 1) * hs

theorem zpow {d : ℕ} (hd : 1 ≤ d) {α : ZMod 3} {f : F3Sˣ} (hf : IsOneAdd d α f) (n : ℤ) :
    IsOneAdd d (n * α) ((f ^ n : F3Sˣ) : F3S) := by
  rcases n with n | n
  · simpa using hf.pow hd n
  · have h1 := hf.pow hd (n + 1)
    rw [← Units.val_pow_eq_pow_val] at h1
    have h2 := h1.inv hd (Units.mul_inv (f ^ (n + 1)))
    rw [zpow_negSucc, Int.cast_negSucc]
    push_cast at h2 ⊢
    rwa [neg_mul]

theorem three_eq_zero' : (3 : F3S) = 0 := CurveRing.three_eq_zero

/-- **Cubing is the Frobenius map**: the order is tripled. -/
theorem cube {d : ℕ} {α : ZMod 3} {f : F3S} (hf : IsOneAdd d α f) :
    IsOneAdd (3 * d) α (f ^ 3) := by
  obtain ⟨r, rfl⟩ := hf
  have hα : α ^ 3 = α := by revert α; decide
  have hC : C α ^ 3 = C α := by rw [← map_pow, hα]
  refine ⟨X ^ 2 * r ^ 3, ?_⟩
  have h3 := three_eq_zero'
  linear_combination (C α * X ^ d + X ^ (d + 1) * r + (C α * X ^ d + X ^ (d + 1) * r) ^ 2 +
    (C α * X ^ d) ^ 2 * X ^ (d + 1) * r + C α * X ^ d * (X ^ (d + 1) * r) ^ 2) * h3 +
    X ^ (3 * d) * hC

/-- With `α ≠ 0`, the order of `f − 1` is exactly `d`. -/
theorem order_sub_one {d : ℕ} {α : ZMod 3} {f : F3S} (hf : IsOneAdd d α f) (hα : α ≠ 0) :
    (f - 1).order = d := by
  obtain ⟨r, rfl⟩ := hf
  rw [order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [coeff_X_pow_mul', hα]
  · simp [coeff_X_pow_mul', hi.ne, show ¬ d + 1 ≤ i by omega]

end IsOneAdd

/-- `1 + X` as a unit of `F₃⟦X⟧`. -/
noncomputable def onePlusX : F3Sˣ :=
  (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X : F3S)).unit

/-- `1 − X` as a unit of `F₃⟦X⟧`. -/
noncomputable def oneMinusX : F3Sˣ :=
  (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - X : F3S)).unit

@[simp] theorem val_onePlusX : (onePlusX : F3S) = 1 + X := rfl

@[simp] theorem val_oneMinusX : (oneMinusX : F3S) = 1 - X := rfl

/-- `g^a h^c` on the branch `v = 0`: `(1 + u)^(a + c) (1 − u)^(−c)`. -/
noncomputable def branchSeriesU (a c : ℤ) : F3Sˣ := onePlusX ^ (a + c) * oneMinusX ^ (-c)

/-- `g^a h^c` on the branch `u = 0`: `(1 − v)^a (1 + v)^c`. -/
noncomputable def branchSeriesV (a c : ℤ) : F3Sˣ := oneMinusX ^ a * onePlusX ^ c

/-- The `π`-adic valuation of `a + c(1 + ω)` in `ℤ[ω]`: the 3-adic valuation of its norm
`a² + ac + c²` (`π` is the only prime of `ℤ[ω]` above 3, and its norm is 3). -/
noncomputable def eisensteinVal (a c : ℤ) : ℕ := multiplicity 3 (a ^ 2 + a * c + c ^ 2).natAbs

theorem isOneAdd_onePlusX : IsOneAdd 1 1 (onePlusX : F3S) := ⟨0, by simp⟩

theorem isOneAdd_oneMinusX : IsOneAdd 1 (-1) (oneMinusX : F3S) := ⟨0, by simp [sub_eq_add_neg]⟩

/-- `(1 + X)²/(1 − X) = 1 + X² + …` in characteristic 3. -/
theorem isOneAdd_sq_div : IsOneAdd 2 1 ((onePlusX ^ 2 * oneMinusX⁻¹ : F3Sˣ) : F3S) := by
  have hQ : (oneMinusX : F3S) * ((oneMinusX⁻¹ : F3Sˣ) : F3S) = 1 := Units.mul_inv _
  refine ⟨((oneMinusX⁻¹ : F3Sˣ) : F3S), ?_⟩
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_onePlusX, map_one, one_mul]
  rw [val_oneMinusX] at hQ
  linear_combination (1 + X ^ 2 : F3S) * hQ + (X * ((oneMinusX⁻¹ : F3Sˣ) : F3S)) *
    IsOneAdd.three_eq_zero'

theorem isOneAdd_cube_plus : IsOneAdd 2 0 ((onePlusX ^ 3 : F3Sˣ) : F3S) := by
  refine ⟨1, ?_⟩
  simp only [Units.val_pow_eq_pow_val, val_onePlusX, map_zero, zero_mul, add_zero]
  linear_combination (X + X ^ 2 : F3S) * IsOneAdd.three_eq_zero'

theorem isOneAdd_cube_minus : IsOneAdd 2 0 ((oneMinusX ^ 3 : F3Sˣ) : F3S) := by
  refine ⟨-1, ?_⟩
  simp only [Units.val_pow_eq_pow_val, val_oneMinusX, map_zero, zero_mul, add_zero]
  linear_combination (-X + X ^ 2 : F3S) * IsOneAdd.three_eq_zero'

theorem isOneAdd_minus_plus : IsOneAdd 2 (-1) ((oneMinusX * onePlusX : F3Sˣ) : F3S) := by
  refine ⟨0, ?_⟩
  simp only [Units.val_mul, val_onePlusX, val_oneMinusX, map_neg, map_one]
  ring

section Valuation

private theorem norm_cast_zmod (a c : ℤ) :
    ((a ^ 2 + a * c + c ^ 2 : ℤ) : ZMod 3) = (a : ZMod 3) ^ 2 + a * c + c ^ 2 := by push_cast; ring

private theorem three_dvd_iff (n : ℤ) : (3 : ℤ) ∣ n ↔ (n : ZMod 3) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).symm

theorem eisensteinVal_of_not_dvd {a c : ℤ} (h : ¬ (3 : ℤ) ∣ a - c) : eisensteinVal a c = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  rw [← Int.ofNat_dvd_left, Nat.cast_ofNat, three_dvd_iff, norm_cast_zmod]
  rw [three_dvd_iff, Int.cast_sub, sub_eq_zero] at h
  revert h; generalize (a : ZMod 3) = x; generalize (c : ZMod 3) = y; revert x y; decide

theorem eisensteinVal_of_dvd {a c : ℤ} (h : (3 : ℤ) ∣ a - c) (hc : ¬ (3 : ℤ) ∣ c) :
    eisensteinVal a c = 1 := by
  obtain ⟨k, hk⟩ := h
  have hN : a ^ 2 + a * c + c ^ 2 = 3 * (c ^ 2 + 3 * k * c + 3 * k ^ 2) := by
    rw [show a = c + 3 * k by omega]; ring
  have hM : ¬ (3 : ℤ) ∣ c ^ 2 + 3 * k * c + 3 * k ^ 2 := by
    rw [three_dvd_iff] at hc ⊢
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [show (c : ZMod 3) ^ 2 + 3 * k * c + 3 * k ^ 2 = (c : ZMod 3) ^ 2 by
      linear_combination ((k : ZMod 3) * c + k ^ 2) * h3]
    revert hc; generalize (c : ZMod 3) = x; revert x; decide
  have hM0 : (c ^ 2 + 3 * k * c + 3 * k ^ 2).natAbs ≠ 0 := by
    intro h0; rw [Int.natAbs_eq_zero] at h0; exact hM (h0 ▸ dvd_zero 3)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold eisensteinVal
  rw [hN, Int.natAbs_mul, show Int.natAbs 3 = 3 from rfl, Nat.multiplicity_mul (by norm_num) hM0,
    Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd]
  rwa [← Int.ofNat_dvd_left]

theorem norm_ne_zero {a c : ℤ} (h : (a, c) ≠ (0, 0)) : a ^ 2 + a * c + c ^ 2 ≠ 0 := by
  intro h0
  have hc : c = 0 := by nlinarith [sq_nonneg (2 * a + c), sq_nonneg c]
  have ha : a = 0 := by subst hc; nlinarith
  exact h (by rw [ha, hc])

theorem eisensteinVal_three_mul {a c : ℤ} (h : (a, c) ≠ (0, 0)) :
    eisensteinVal (3 * a) (3 * c) = eisensteinVal a c + 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold eisensteinVal
  rw [show (3 * a) ^ 2 + 3 * a * (3 * c) + (3 * c) ^ 2 = 3 ^ 2 * (a ^ 2 + a * c + c ^ 2) by ring,
    Int.natAbs_mul, Nat.multiplicity_mul (by norm_num) (Int.natAbs_ne_zero.2 (norm_ne_zero h)),
    Int.natAbs_pow, show Int.natAbs 3 = 3 from rfl, Nat.multiplicity_prime_pow, add_comm]

end Valuation

private theorem zpow_three_mul {G : Type*} [CommGroup G] (x y : G) (p q : ℤ) :
    x ^ (3 * p) * y ^ (3 * q) = (x ^ p * y ^ q) ^ 3 := by
  rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, Nat.cast_ofNat,
    mul_comm p, mul_comm q]

/-- **Lemma 1 on the branches** (torus §2): for `(a, c) ≠ (0, 0)`, with `w` the `π`-adic
valuation of `a + c(1 + ω)`, the series of `g^a h^c` on the two branches are
`1 + α X^(d_w) + …` and `1 − α X^(d_w) + …` for some `α ≠ 0`. -/
theorem exists_isOneAdd_branch (a c : ℤ) (h : (a, c) ≠ (0, 0)) :
    ∃ α : ZMod 3, α ≠ 0 ∧
      IsOneAdd (branchOrder (eisensteinVal a c)) α (branchSeriesU a c : F3S) ∧
      IsOneAdd (branchOrder (eisensteinVal a c)) (-α) (branchSeriesV a c : F3S) := by
  induction hn : a.natAbs + c.natAbs using Nat.strong_induction_on generalizing a c with
  | _ n ih =>
  have h3 : (3 : ZMod 3) = 0 := by decide
  by_cases hdiv : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ c
  · obtain ⟨⟨a', rfl⟩, ⟨c', rfl⟩⟩ := hdiv
    have h' : (a', c') ≠ (0, 0) := fun h0 => h (by simp_all)
    have hlt : a'.natAbs + c'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_mul]
      have : 0 < a'.natAbs + c'.natAbs := by
        by_contra h0
        exact h' (by simp_all)
      rw [show Int.natAbs 3 = 3 from rfl]; omega
    obtain ⟨α, hα, hU, hV⟩ := ih _ hlt a' c' h' rfl
    refine ⟨α, hα, ?_, ?_⟩
    · rw [eisensteinVal_three_mul h', branchOrder_add_two, branchSeriesU,
        show 3 * a' + 3 * c' = 3 * (a' + c') by ring, show -(3 * c') = 3 * -c' by ring,
        zpow_three_mul, Units.val_pow_eq_pow_val]
      exact hU.cube
    · rw [eisensteinVal_three_mul h', branchOrder_add_two, branchSeriesV, zpow_three_mul,
        Units.val_pow_eq_pow_val]
      exact hV.cube
  · by_cases hac : (3 : ℤ) ∣ a - c
    · -- `a ≡ c`: order 2, coefficient `±c`.
      have hc : ¬ (3 : ℤ) ∣ c := fun hc => hdiv ⟨by have := dvd_add hac hc; simpa using this, hc⟩
      obtain ⟨k, hk⟩ := hac
      rw [eisensteinVal_of_dvd ⟨k, hk⟩ hc, show branchOrder 1 = 2 by decide]
      refine ⟨c, fun h0 => hc ((three_dvd_iff c).2 h0), ?_, ?_⟩
      · have hU : branchSeriesU a c = (onePlusX ^ 2 * oneMinusX⁻¹) ^ c * (onePlusX ^ 3) ^ k := by
          rw [branchSeriesU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
            inv_zpow', mul_right_comm, ← zpow_add, show a + c = 2 * c + 3 * k by omega]
          norm_num
        rw [hU, Units.val_mul]
        simpa using (isOneAdd_sq_div.zpow (by norm_num) c).mul (by norm_num)
          (isOneAdd_cube_plus.zpow (by norm_num) k)
      · have hV : branchSeriesV a c = (oneMinusX * onePlusX) ^ c * (oneMinusX ^ 3) ^ k := by
          rw [branchSeriesV, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_right_comm, ← zpow_add,
            show a = c + 3 * k by omega]
          norm_num
        rw [hV, Units.val_mul]
        simpa using (isOneAdd_minus_plus.zpow (by norm_num) c).mul (by norm_num)
          (isOneAdd_cube_minus.zpow (by norm_num) k)
    · -- `a ≢ c`: order 1, coefficient `±(a − c)`.
      rw [eisensteinVal_of_not_dvd hac, show branchOrder 0 = 1 by decide]
      have hne : (a : ZMod 3) ≠ c := by
        rw [three_dvd_iff, Int.cast_sub, sub_eq_zero] at hac; exact hac
      refine ⟨a + 2 * c, ?_, ?_, ?_⟩
      · revert hne; generalize (a : ZMod 3) = x; generalize (c : ZMod 3) = y; revert x y; decide
      · rw [branchSeriesU, Units.val_mul]
        have := (isOneAdd_onePlusX.zpow le_rfl (a + c)).mul le_rfl
          (isOneAdd_oneMinusX.zpow le_rfl (-c))
        convert this using 1; push_cast; ring
      · rw [branchSeriesV, Units.val_mul]
        have := (isOneAdd_oneMinusX.zpow le_rfl a).mul le_rfl (isOneAdd_onePlusX.zpow le_rfl c)
        convert this using 1; linear_combination (-(c : ZMod 3)) * h3

end Sandpile
