module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Sidon sets from the generalised Jacobian `J_{2O}(E)` of an elliptic curve

For any nonsingular affine Weierstrass curve `W` over a field `F`, the generalised Jacobian
`J_{2O}(W)` with modulus `2 · O` is the abelian group `W.Point × F` twisted by the chord-slope
`2`-cocycle:

  `(P, s) + (Q, t) = (P + Q, s + t + pointSlope W P Q)`.

Here `pointSlope W P Q` is `0` if `P = 0` or `Q = 0`, `-W.a₁` if `P = -Q` (with `P ≠ 0`), and
otherwise the slope `W.slope x₁ x₂ y₁ y₂` of the line through `P` and `Q`. (When `W.a₁ = 0`,
`-W.a₁ = 0`.)

* `WeierstrassCurve.Affine.pointSlope_cocycle`: the `2`-cocycle identity
  `pointSlope W P Q + pointSlope W (P + Q) R = pointSlope W Q R + pointSlope W P (Q + R)`,
  proved directly in `W.CoordinateRing` from `CoordinateRing.XYIdeal_mul_XYIdeal`,
  `CoordinateRing.XYIdeal'`, and the `t¹`-coefficient ratio `leadRatio` at `O`
  (no formal power series, no `IsDedekindDomain` assumption, no `W.a₁ = 0` restriction).
* `WeierstrassCurve.Affine.GenJacTwo`: the resulting `AddCommGroup` structure on `W.Point × F`,
  of order `|F| · |W.Point|`.
* `WeierstrassCurve.Affine.GenJacTwo.addEquivProd`: whenever `(|W.Point| : F) ≠ 0`,
  `GenJacTwo W ≃+ W.Point × F` splits canonically.
* `WeierstrassCurve.Affine.GenJacTwo.addOrderOf_eq_sq_of_nsmul_val_ne_zero`: non-split
  `p²`-order criterion for curves with `char(F) ∣ |W.Point|` (including ordinary curves in
  characteristic two with `W.a₁ ≠ 0`).
* `WeierstrassCurve.Affine.exists_isBabaiSosSidon_genJacTwo` and
  `WeierstrassCurve.Affine.exists_isBabaiSosSidon_point_prod_field`: over any finite field `F`,
  any half-set `H ⊆ W.Point \ {0}` embeds via `P ↦ (P, 0)` as a Babai–Sós Sidon set `S` with
  `|W.Point| - 1 ≤ 2 · |S|`.

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878) (generalised Jacobians of curves).
* `notes/problems/green31-sidon-plan.md` (the slope-cocycle description of `J_{2O}(E)`).
-/

@[expose] public section

open Polynomial Finset WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate nonZeroDivisors

namespace WeierstrassCurve.Affine

/-- The image of `Y` in the coordinate ring `W.CoordinateRing`. -/
noncomputable def mkY {F : Type*} [Field F] (W : Affine F) : W.CoordinateRing :=
  CoordinateRing.mk W (Polynomial.X : F[X][Y])

section WeightedRatio

variable {F : Type*} [Field F] (W : Affine F)

/-- The coordinates `(p, q) ∈ F[X] × F[X]` of `f = p + q Y` in `W.CoordinateRing`. -/
noncomputable def coordPair (f : W.CoordinateRing) : F[X] × F[X] :=
  ((CoordinateRing.basis W).equivFun f 0, (CoordinateRing.basis W).equivFun f 1)

lemma coordPair_eq (f : W.CoordinateRing) :
    (coordPair W f).1 • (1 : W.CoordinateRing) + (coordPair W f).2 • mkY W = f := by
  have h := (CoordinateRing.basis W).sum_equivFun f
  rw [Fin.sum_univ_succ, basis_zero, Fin.sum_univ_one, Fin.succ_zero_eq_one, basis_one] at h
  exact h

lemma coordPair_mk_basis (p q : F[X]) :
    coordPair W (p • (1 : W.CoordinateRing) + q • mkY W) = (p, q) := by
  set f := p • (1 : W.CoordinateRing) + q • mkY W
  have h : (coordPair W f).1 • (1 : W.CoordinateRing) + (coordPair W f).2 • mkY W =
      p • (1 : W.CoordinateRing) + q • mkY W := coordPair_eq W f
  have h0 : ((coordPair W f).1 - p) • (1 : W.CoordinateRing) +
      ((coordPair W f).2 - q) • mkY W = 0 := by
    rw [sub_smul, sub_smul]
    linear_combination h
  obtain ⟨h1, h2⟩ := smul_basis_eq_zero h0
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

lemma coordPair_mul (f g : W.CoordinateRing) :
    let (p₁, q₁) := coordPair W f
    let (p₂, q₂) := coordPair W g
    coordPair W (f * g) =
      (p₁ * p₂ + q₁ * q₂ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆),
       p₁ * q₂ + q₁ * p₂ - q₁ * q₂ * (C W.a₁ * X + C W.a₃)) := by
  dsimp only
  set p₁ := (coordPair W f).1
  set q₁ := (coordPair W f).2
  set p₂ := (coordPair W g).1
  set q₂ := (coordPair W g).2
  have hfg : f * g =
      (p₁ * p₂ + q₁ * q₂ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) • (1 : W.CoordinateRing) +
      (p₁ * q₂ + q₁ * p₂ - q₁ * q₂ * (C W.a₁ * X + C W.a₃)) • mkY W := by
    conv_lhs => rw [← coordPair_eq W f, ← coordPair_eq W g]
    have h1 : (p₁ • (1 : W.CoordinateRing) + q₁ • mkY W) * CoordinateRing.mk W (C p₂) =
        (p₁ * p₂) • 1 + (q₁ * p₂) • mkY W := smul_basis_mul_C p₂ p₁ q₁
    have h2 : (p₁ • (1 : W.CoordinateRing) + q₁ • mkY W) * mkY W =
        (q₁ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) • 1 +
        (p₁ - q₁ * (C W.a₁ * X + C W.a₃)) • mkY W := smul_basis_mul_Y p₁ q₁
    have h3 : ((q₁ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) • (1 : W.CoordinateRing) +
          (p₁ - q₁ * (C W.a₁ * X + C W.a₃)) • mkY W) * CoordinateRing.mk W (C q₂) =
        ((q₁ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) * q₂) • 1 +
        ((p₁ - q₁ * (C W.a₁ * X + C W.a₃)) * q₂) • mkY W := smul_basis_mul_C q₂ _ _
    simp only [add_mul, mul_add]
    have hp2 : p₂ • (1 : W.CoordinateRing) = CoordinateRing.mk W (C p₂) := by
      rw [CoordinateRing.smul, mul_one]
    have hq2 : q₂ • mkY W = mkY W * CoordinateRing.mk W (C q₂) := by
      rw [CoordinateRing.smul, mul_comm]
    rw [hp2, hq2, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, h1]
    have h2' : ((W.coordPair f).1 • (1 : W.CoordinateRing) * mkY W +
        (W.coordPair f).2 • mkY W * mkY W) =
        (p₁ • (1 : W.CoordinateRing) + q₁ • mkY W) * mkY W := by rw [← add_mul]
    rw [h2', h2, h3]
    simp only [CoordinateRing.smul, map_add, map_sub, map_mul]
    ring
  rw [hfg, coordPair_mk_basis]

/-- The weighted coefficient of `f = p + q Y` at degree `d` (`deg X = 2`, `deg Y = 3`). -/
noncomputable def wcoeff (f : W.CoordinateRing) (d : ℕ) : F :=
  if d % 2 = 0 then (coordPair W f).1.coeff (d / 2)
  else if 3 ≤ d then (coordPair W f).2.coeff ((d - 3) / 2)
  else 0

/-- The weighted degree of `f = p + q Y` (`deg X = 2`, `deg Y = 3`), returning `0` on `0`. -/
noncomputable def wdeg [DecidableEq F] (f : W.CoordinateRing) : ℕ :=
  let (p, q) := coordPair W f
  max (if p = 0 then 0 else 2 * p.natDegree) (if q = 0 then 0 else 2 * q.natDegree + 3)

lemma wcoeff_eq_zero_of_gt [DecidableEq F] {f : W.CoordinateRing} {d : ℕ} (hd : wdeg W f < d) :
    wcoeff W f d = 0 := by
  simp only [wcoeff, wdeg, max_lt_iff] at hd ⊢
  rcases hd with ⟨hp, hq⟩
  split_ifs with hev h3
  · by_cases hp0 : (coordPair W f).1 = 0
    · simp [hp0]
    · simp only [hp0, ite_false] at hp
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · by_cases hq0 : (coordPair W f).2 = 0
    · simp [hq0]
    · simp only [hq0, ite_false] at hq
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

lemma wcoeff_wdeg_ne_zero [DecidableEq F] {f : W.CoordinateRing} (hf : f ≠ 0) :
    wcoeff W f (wdeg W f) ≠ 0 := by
  set p := (coordPair W f).1
  set q := (coordPair W f).2
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by rw [← coordPair_eq W f]; change p • 1 + q • mkY W = 0; rw [h.1, h.2]; simp)
  by_cases hp0 : p = 0
  · have hq0 : q ≠ 0 := hpq.resolve_left (not_not.2 hp0)
    have hwd : wdeg W f = 2 * q.natDegree + 3 := by simp [wdeg, p, q, hp0, hq0]
    rw [hwd, wcoeff]
    have h3 : 3 ≤ 2 * q.natDegree + 3 := by omega
    simp [h3, q, hq0]
  · by_cases hq0 : q = 0
    · have hwd : wdeg W f = 2 * p.natDegree := by simp [wdeg, p, q, hp0, hq0]
      rw [hwd, wcoeff]
      simp [p, hp0]
    · by_cases hle : 2 * p.natDegree ≤ 2 * q.natDegree + 3
      · have hwd : wdeg W f = 2 * q.natDegree + 3 := by
          simp [wdeg, p, q, hp0, hq0, max_eq_right hle]
        rw [hwd, wcoeff]
        have h3 : 3 ≤ 2 * q.natDegree + 3 := by omega
        simp [h3, q, hq0]
      · have hwd : wdeg W f = 2 * p.natDegree := by
          simp [wdeg, p, q, hp0, hq0, max_eq_left (le_of_not_ge hle)]
        rw [hwd, wcoeff]
        simp [p, hp0]

/-- Key helper: `wcoeff (f * g) d` equals the weighted Cauchy product minus the `W.a₁` carry term
whenever `wdeg f + wdeg g - 1 ≤ d`. -/
private lemma wcoeff_mul_eq_sum [DecidableEq F]
    {f g : W.CoordinateRing} {d : ℕ} (hd : wdeg W f + wdeg W g - 1 ≤ d) :
    wcoeff W (f * g) d =
      (∑ a ∈ range (d + 1), wcoeff W f a * wcoeff W g (d - a)) -
        if d % 2 ≠ 0 ∧ 5 ≤ d then
          ((coordPair W f).2 * (coordPair W g).2).coeff ((d - 5) / 2) * W.a₁
        else 0 := by
  set p₁ := (coordPair W f).1; set q₁ := (coordPair W f).2
  set p₂ := (coordPair W g).1; set q₂ := (coordPair W g).2
  set d₁ := wdeg W f; set d₂ := wdeg W g
  have hmul : coordPair W (f * g) =
      (p₁ * p₂ + q₁ * q₂ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆),
       p₁ * q₂ + q₁ * p₂ - q₁ * q₂ * (C W.a₁ * X + C W.a₃)) :=
    coordPair_mul W f g
  have hq1_le : ∀ k, d₁ < 2 * k + 3 → q₁.coeff k = 0 := fun k hk => by
    by_cases h0 : q₁ = 0; · simp [h0]
    exact coeff_eq_zero_of_natDegree_lt (by
      have : 2 * q₁.natDegree + 3 ≤ d₁ := by simp [d₁, wdeg, q₁, h0]
      omega)
  have hq2_le : ∀ k, d₂ < 2 * k + 3 → q₂.coeff k = 0 := fun k hk => by
    by_cases h0 : q₂ = 0; · simp [h0]
    exact coeff_eq_zero_of_natDegree_lt (by
      have : 2 * q₂.natDegree + 3 ≤ d₂ := by simp [d₂, wdeg, q₂, h0]
      omega)
  have hq_zero : ∀ t, d₁ + d₂ < 2 * t + 6 → (q₁ * q₂).coeff t = 0 := fun t ht => by
    rw [coeff_mul]
    exact Finset.sum_eq_zero fun x hx => by
      rw [mem_antidiagonal] at hx
      by_cases h1 : d₁ < 2 * x.1 + 3
      · simp [hq1_le x.1 h1]
      · simp [hq2_le x.2 (by omega)]
  have h_even_coeff : ∀ n, d₁ + d₂ - 1 ≤ 2 * n →
      (p₁ * p₂ + q₁ * q₂ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).coeff n =
        (p₁ * p₂).coeff n + if 3 ≤ n then (q₁ * q₂).coeff (n - 3) else 0 := fun n hn => by
    rw [coeff_add]
    congr 1
    set Q := q₁ * q₂
    have hexp : Q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
        Q * X ^ 3 + (Q * C W.a₂) * X ^ 2 + (Q * C W.a₄) * X ^ 1 + Q * C W.a₆ := by ring
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow',
      coeff_mul_X_pow', coeff_mul_C]
    have hz2 : (if 2 ≤ n then Q.coeff (n - 2) * W.a₂ else 0) = 0 := by
      split_ifs with h2
      · rw [hq_zero (n - 2) (by omega), zero_mul]
      · rfl
    have hz1 : (if 1 ≤ n then Q.coeff (n - 1) * W.a₄ else 0) = 0 := by
      split_ifs with h1
      · rw [hq_zero (n - 1) (by omega), zero_mul]
      · rfl
    have hz0 : Q.coeff n * W.a₆ = 0 := by rw [hq_zero n (by omega), zero_mul]
    simp only [coeff_mul_C]
    rw [hz2, hz1, hz0, add_zero, add_zero, add_zero]
  have h_odd_coeff : ∀ n, d₁ + d₂ - 1 ≤ 2 * n + 3 →
      (p₁ * q₂ + q₁ * p₂ - q₁ * q₂ * (C W.a₁ * X + C W.a₃)).coeff n =
        (p₁ * q₂).coeff n + (q₁ * p₂).coeff n -
          if 1 ≤ n then (q₁ * q₂).coeff (n - 1) * W.a₁ else 0 := fun n hn => by
    have hexp : q₁ * q₂ * (C W.a₁ * X + C W.a₃) =
        ((q₁ * q₂) * C W.a₁) * X ^ 1 + (q₁ * q₂) * C W.a₃ := by ring
    rw [coeff_sub, coeff_add, hexp, coeff_add, coeff_mul_X_pow', coeff_mul_C, coeff_mul_C,
      hq_zero n (by omega), zero_mul, add_zero]
  have hpar_eq : ∀ a ≤ d, (d - a) % 2 = 0 ↔ (d % 2 = 0 ↔ a % 2 = 0) := by omega
  by_cases hev : d % 2 = 0
  · rw [wcoeff, ite_eq_left hev, hmul, h_even_coeff (d / 2) (by omega)]
    simp only [hev, ne_eq, not_true_eq_false, false_and, ite_false, sub_zero]
    have hsplit : ∀ a ∈ range (d + 1), wcoeff W f a * wcoeff W g (d - a) =
        (if a % 2 = 0 then p₁.coeff (a / 2) * p₂.coeff ((d - a) / 2) else 0) +
        (if a % 2 ≠ 0 ∧ 3 ≤ a ∧ 3 ≤ d - a
          then q₁.coeff ((a - 3) / 2) * q₂.coeff ((d - a - 3) / 2) else 0) := fun a ha => by
      have had : a ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ha)
      unfold wcoeff
      by_cases hae : a % 2 = 0
      · have hde : (d - a) % 2 = 0 := by omega
        simp [hae, hde, p₁, p₂]
      · have hde : ¬ (d - a) % 2 = 0 := by omega
        simp only [hae, hde, ite_false, ne_eq, not_false_eq_true, true_and, zero_add]
        split_ifs with h1 h2 h3 <;> simp_all [q₁, q₂]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter]
      refine Finset.sum_nbij' (· * 2) (· / 2) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
      · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
      · intro i _; omega
      · intro a ha; simp only [mem_filter, mem_range] at ha; omega
      · intro i hi; simp only [mem_range] at hi; dsimp only; congr 2 <;> omega
    · rw [← Finset.sum_filter]
      split_ifs with h3n
      · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_nbij' (fun i => 2 * i + 3) (fun a => (a - 3) / 2) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
        · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
        · intro i _; omega
        · intro a ha; simp only [mem_filter, mem_range] at ha; omega
        · intro i hi; simp only [mem_range] at hi; dsimp only; congr 2 <;> omega
      · symm
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [mem_filter, mem_range] at ha
        omega
  · by_cases h3d : 3 ≤ d
    · rw [wcoeff, ite_eq_right hev, ite_eq_left h3d, hmul, h_odd_coeff ((d - 3) / 2) (by omega)]
      have hcarry :
          (if 1 ≤ (d - 3) / 2 then (q₁ * q₂).coeff ((d - 3) / 2 - 1) * W.a₁ else 0) =
          (if d % 2 ≠ 0 ∧ 5 ≤ d then (q₁ * q₂).coeff ((d - 5) / 2) * W.a₁ else 0) := by
        by_cases h5 : 5 ≤ d
        · rw [ite_eq_left (by omega), ite_eq_left ⟨hev, h5⟩,
            show (d - 3) / 2 - 1 = (d - 5) / 2 by omega]
        · rw [ite_eq_right (by omega), ite_eq_right (fun h => h5 h.2)]
      rw [hcarry]
      congr 1
      have hsplit : ∀ a ∈ range (d + 1), wcoeff W f a * wcoeff W g (d - a) =
          (if a % 2 = 0 ∧ 3 ≤ d - a then p₁.coeff (a / 2) * q₂.coeff ((d - a - 3) / 2) else 0) +
          (if a % 2 ≠ 0 ∧ 3 ≤ a then q₁.coeff ((a - 3) / 2) * p₂.coeff ((d - a) / 2) else 0) :=
        fun a ha => by
          have had : a ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ha)
          unfold wcoeff
          by_cases hae : a % 2 = 0
          · have hde : ¬ (d - a) % 2 = 0 := by omega
            simp only [hae, hde, ite_true, ite_false, true_and, ne_eq, not_true_eq_false,
              false_and, add_zero]
            split_ifs <;> simp [p₁, q₂]
          · have hde : (d - a) % 2 = 0 := by omega
            simp only [hae, hde, ite_true, ite_false, false_and, zero_add, ne_eq,
              not_false_eq_true, true_and]
            split_ifs <;> simp [q₁, p₂]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter]
        refine Finset.sum_nbij' (· * 2) (· / 2) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
        · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
        · intro i _; omega
        · intro a ha; simp only [mem_filter, mem_range] at ha; omega
        · intro i hi; simp only [mem_range] at hi; dsimp only; congr 2 <;> omega
      · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun i => 2 * i + 3) (fun a => (a - 3) / 2) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
        · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
        · intro i _; omega
        · intro a ha; simp only [mem_filter, mem_range] at ha; omega
        · intro i hi; simp only [mem_range] at hi; dsimp only; congr 2 <;> omega
    · have hd1 : d = 1 := by omega
      rw [wcoeff, ite_eq_right hev, ite_eq_right h3d, ite_eq_right (by omega), sub_zero]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have : a = 0 ∨ a = 1 := by have := mem_range.1 ha; omega
      rcases this with rfl | rfl <;> simp [wcoeff, hd1]

/-- For any affine Weierstrass curve `W`, the weighted degree is additive and the top two weighted
coefficients obey the Leibniz rule with the `W.a₁` carry when both degrees are odd. -/
lemma wdeg_mul_and_top_two [DecidableEq F] {f g : W.CoordinateRing}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    wdeg W (f * g) = wdeg W f + wdeg W g ∧
    wcoeff W (f * g) (wdeg W f + wdeg W g) = wcoeff W f (wdeg W f) * wcoeff W g (wdeg W g) ∧
    (1 ≤ wdeg W f + wdeg W g →
      wcoeff W (f * g) (wdeg W f + wdeg W g - 1) =
        wcoeff W f (wdeg W f) * (if 1 ≤ wdeg W g then wcoeff W g (wdeg W g - 1) else 0) +
        (if 1 ≤ wdeg W f then wcoeff W f (wdeg W f - 1) else 0) * wcoeff W g (wdeg W g) -
        if wdeg W f % 2 ≠ 0 ∧ wdeg W g % 2 ≠ 0 then
          wcoeff W f (wdeg W f) * wcoeff W g (wdeg W g) * W.a₁
        else 0) := by
  set d₁ := wdeg W f; set d₂ := wdeg W g
  set q₁ := (coordPair W f).2; set q₂ := (coordPair W g).2
  have hq1_le : ∀ k, d₁ < 2 * k + 3 → q₁.coeff k = 0 := fun k hk => by
    by_cases h0 : q₁ = 0; · simp [h0]
    exact coeff_eq_zero_of_natDegree_lt (by
      have : 2 * q₁.natDegree + 3 ≤ d₁ := by simp [d₁, wdeg, q₁, h0]
      omega)
  have hq2_le : ∀ k, d₂ < 2 * k + 3 → q₂.coeff k = 0 := fun k hk => by
    by_cases h0 : q₂ = 0; · simp [h0]
    exact coeff_eq_zero_of_natDegree_lt (by
      have : 2 * q₂.natDegree + 3 ≤ d₂ := by simp [d₂, wdeg, q₂, h0]
      omega)
  have hq_zero : ∀ t, d₁ + d₂ < 2 * t + 6 → (q₁ * q₂).coeff t = 0 := fun t ht => by
    rw [coeff_mul]
    exact Finset.sum_eq_zero fun x hx => by
      rw [mem_antidiagonal] at hx
      by_cases h1 : d₁ < 2 * x.1 + 3
      · simp [hq1_le x.1 h1]
      · simp [hq2_le x.2 (by omega)]
  have hq_sub : ∀ d, d % 2 ≠ 0 → 5 ≤ d → d = d₁ + d₂ - 1 →
      (q₁ * q₂).coeff ((d - 5) / 2) =
        if d₁ % 2 ≠ 0 ∧ d₂ % 2 ≠ 0 then wcoeff W f d₁ * wcoeff W g d₂ else 0 := by
    intro d hodd h5 hd
    by_cases hb : d₁ % 2 ≠ 0 ∧ d₂ % 2 ≠ 0
    · have hd1_3 : 3 ≤ d₁ := by
        by_contra h; push Not at h
        have hq0 : q₁ = 0 := by
          by_contra hne
          have : 2 * q₁.natDegree + 3 ≤ d₁ := by simp [d₁, wdeg, q₁, hne]
          omega
        have := wcoeff_wdeg_ne_zero W hf
        simp [wcoeff, d₁, hb.1, show ¬ 3 ≤ d₁ by omega] at this
      have hd2_3 : 3 ≤ d₂ := by
        by_contra h; push Not at h
        have := wcoeff_wdeg_ne_zero W hg
        simp [wcoeff, d₂, hb.2, show ¬ 3 ≤ d₂ by omega] at this
      rw [ite_eq_left hb, coeff_mul, Finset.sum_eq_single ((d₁ - 3) / 2, (d₂ - 3) / 2)]
      · simp [wcoeff, d₁, d₂, hb.1, hb.2, hd1_3, hd2_3, q₁, q₂]
      · intro x hx hne
        rw [mem_antidiagonal] at hx
        by_cases h1 : x.1 ≠ (d₁ - 3) / 2
        · by_cases hgt : (d₁ - 3) / 2 < x.1
          · simp [hq1_le x.1 (by omega)]
          · simp [hq2_le x.2 (by omega)]
        · exfalso; apply hne; ext <;> omega
      · intro hnot
        exact absurd (mem_antidiagonal.2 (by omega)) hnot
    · rw [ite_eq_right hb, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [mem_antidiagonal] at hx
      have heven_one : d₁ % 2 = 0 ∨ d₂ % 2 = 0 := by
        by_contra h; push Not at h; exact hb h
      rcases heven_one with h1e | h2e
      · by_cases hgt : d₁ < 2 * x.1 + 3
        · simp [hq1_le x.1 hgt]
        · simp [hq2_le x.2 (by omega)]
      · by_cases hgt : d₂ < 2 * x.2 + 3
        · simp [hq2_le x.2 hgt]
        · simp [hq1_le x.1 (by omega)]
  have htop : wcoeff W (f * g) (d₁ + d₂) = wcoeff W f d₁ * wcoeff W g d₂ := by
    rw [wcoeff_mul_eq_sum W (by omega : d₁ + d₂ - 1 ≤ d₁ + d₂)]
    have hcarry0 : (if (d₁ + d₂) % 2 ≠ 0 ∧ 5 ≤ d₁ + d₂ then
        (q₁ * q₂).coeff ((d₁ + d₂ - 5) / 2) * W.a₁ else 0) = 0 := by
      split_ifs with h
      · rw [hq_zero ((d₁ + d₂ - 5) / 2) (by omega), zero_mul]
      · rfl
    rw [hcarry0, sub_zero, Finset.sum_eq_single d₁]
    · simp
    · intro a ha hne
      have : a ≤ d₁ + d₂ := Nat.lt_succ_iff.1 (mem_range.1 ha)
      by_cases hgt : d₁ < a
      · simp [wcoeff_eq_zero_of_gt W hgt]
      · simp [wcoeff_eq_zero_of_gt W (by omega : d₂ < d₁ + d₂ - a)]
    · intro hnot; exact absurd (mem_range.2 (by omega)) hnot
  have htop_ne : wcoeff W (f * g) (d₁ + d₂) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (wcoeff_wdeg_ne_zero W hf) (wcoeff_wdeg_ne_zero W hg)
  have hwd_eq : wdeg W (f * g) = d₁ + d₂ := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have h0 : wcoeff W (f * g) (wdeg W (f * g)) = 0 := by
        rw [wcoeff_mul_eq_sum W (by omega)]
        have hcarry0 : (if wdeg W (f * g) % 2 ≠ 0 ∧ 5 ≤ wdeg W (f * g) then
            (q₁ * q₂).coeff ((wdeg W (f * g) - 5) / 2) * W.a₁ else 0) = 0 := by
          split_ifs with h
          · rw [hq_zero ((wdeg W (f * g) - 5) / 2) (by omega), zero_mul]
          · rfl
        rw [hcarry0, sub_zero]
        refine Finset.sum_eq_zero fun a ha => ?_
        have : a ≤ wdeg W (f * g) := Nat.lt_succ_iff.1 (mem_range.1 ha)
        by_cases ha1 : d₁ < a
        · simp [wcoeff_eq_zero_of_gt W ha1]
        · simp [wcoeff_eq_zero_of_gt W (by omega : d₂ < wdeg W (f * g) - a)]
      exact wcoeff_wdeg_ne_zero W (mul_ne_zero hf hg) h0
    · by_contra hlt; push Not at hlt
      exact htop_ne (wcoeff_eq_zero_of_gt W hlt)
  refine ⟨hwd_eq, htop, fun hpos => ?_⟩
  rw [wcoeff_mul_eq_sum W le_rfl]
  have hcarry :
      (if (d₁ + d₂ - 1) % 2 ≠ 0 ∧ 5 ≤ d₁ + d₂ - 1 then
        (q₁ * q₂).coeff ((d₁ + d₂ - 1 - 5) / 2) * W.a₁ else 0) =
      if d₁ % 2 ≠ 0 ∧ d₂ % 2 ≠ 0 then
        wcoeff W f d₁ * wcoeff W g d₂ * W.a₁ else 0 := by
    by_cases hcond : (d₁ + d₂ - 1) % 2 ≠ 0 ∧ 5 ≤ d₁ + d₂ - 1
    · rw [ite_eq_left hcond, hq_sub (d₁ + d₂ - 1) hcond.1 hcond.2 rfl]
      split_ifs <;> simp
    · rw [ite_eq_right hcond]
      symm
      split_ifs with hb
      · exfalso
        have hd1_3 : 3 ≤ d₁ := by
          by_contra h; push Not at h
          have := wcoeff_wdeg_ne_zero W hf
          simp [wcoeff, d₁, hb.1, show ¬ 3 ≤ d₁ by omega] at this
        have hd2_3 : 3 ≤ d₂ := by
          by_contra h; push Not at h
          have := wcoeff_wdeg_ne_zero W hg
          simp [wcoeff, d₂, hb.2, show ¬ 3 ≤ d₂ by omega] at this
        exact hcond ⟨by omega, by omega⟩
      · rfl
  rw [hcarry]
  congr 1
  have hterm : ∀ a ∈ range (d₁ + d₂ - 1 + 1),
      wcoeff W f a * wcoeff W g (d₁ + d₂ - 1 - a) =
        (if a = d₁ ∧ 1 ≤ d₂ then wcoeff W f d₁ * wcoeff W g (d₂ - 1) else 0) +
        (if a = d₁ - 1 ∧ 1 ≤ d₁ then wcoeff W f (d₁ - 1) * wcoeff W g d₂ else 0) := by
    intro a ha
    have had : a ≤ d₁ + d₂ - 1 := Nat.lt_succ_iff.1 (mem_range.1 ha)
    by_cases h1 : a = d₁ ∧ 1 ≤ d₂
    · have h2 : ¬ (a = d₁ - 1 ∧ 1 ≤ d₁) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, add_zero, h1.1, show d₁ + d₂ - 1 - d₁ = d₂ - 1 by omega]
    · by_cases h2 : a = d₁ - 1 ∧ 1 ≤ d₁
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add, h2.1,
          show d₁ + d₂ - 1 - (d₁ - 1) = d₂ by omega]
      · simp only [h1, h2, ite_false, add_zero]
        by_cases ha1 : d₁ < a
        · simp [wcoeff_eq_zero_of_gt W ha1]
        · by_cases ha2 : a = d₁
          · exfalso; omega
          · by_cases ha3 : a = d₁ - 1
            · exfalso; omega
            · simp [wcoeff_eq_zero_of_gt W (by omega : d₂ < d₁ + d₂ - 1 - a)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h2
    · rw [Finset.sum_eq_single d₁]
      · simp [h2]
      · intro a _ hne; simp [hne]
      · intro hnot; exact absurd (mem_range.2 (by omega)) hnot
    · rw [mul_zero]; exact Finset.sum_eq_zero fun _ _ => by simp [h2]
  · split_ifs with h1
    · rw [Finset.sum_eq_single (d₁ - 1)]
      · simp [h1]
      · intro a _ hne; simp [hne]
      · intro hnot; exact absurd (mem_range.2 (by omega)) hnot
    · rw [zero_mul]; exact Finset.sum_eq_zero fun _ _ => by simp [h1]

/-- The `t¹`-to-`t⁰` coefficient ratio at `O` of `f ∈ W.CoordinateRing`:
`wcoeff f (wdeg f - 1) / wcoeff f (wdeg f) + (wdeg f / 2) * W.a₁`.
On `X - x₀` this equals `W.a₁`; on `Y - ℓ X - ν` this equals `W.a₁ - ℓ`. -/
noncomputable def leadRatio [DecidableEq F] (f : W.CoordinateRing) : F :=
  (if 1 ≤ wdeg W f then wcoeff W f (wdeg W f - 1) / wcoeff W f (wdeg W f) else 0) +
    ((wdeg W f / 2 : ℕ) : F) * W.a₁

lemma leadRatio_mul [DecidableEq F] {f g : W.CoordinateRing}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    leadRatio W (f * g) = leadRatio W f + leadRatio W g := by
  obtain ⟨hd, htop, hsub⟩ := wdeg_mul_and_top_two W hf hg
  have hlf : wcoeff W f (wdeg W f) ≠ 0 := wcoeff_wdeg_ne_zero W hf
  have hlg : wcoeff W g (wdeg W g) ≠ 0 := wcoeff_wdeg_ne_zero W hg
  simp only [leadRatio, hd]
  have hdiv : ∀ a b : ℕ, ((a + b) / 2 : ℕ) = a / 2 + b / 2 + (if a % 2 ≠ 0 ∧ b % 2 ≠ 0 then 1 else 0) :=
    fun a b => by split_ifs <;> omega
  by_cases hpos : 1 ≤ wdeg W f + wdeg W g
  · rw [ite_eq_left hpos, hsub hpos, htop, hdiv]
    split_ifs with h1 h2 hb <;> first
      | (exfalso; omega)
      | (push_cast; field_simp [hlf, hlg]; ring)
  · have hf0 : wdeg W f = 0 := by omega
    have hg0 : wdeg W g = 0 := by omega
    simp [hf0, hg0]

lemma leadRatio_one [DecidableEq F] : leadRatio W 1 = 0 := by
  have h1 : coordPair W 1 = (1, 0) := by simpa using coordPair_mk_basis W 1 0
  have hd : wdeg W 1 = 0 := by simp [wdeg, h1]
  simp [leadRatio, hd]

lemma leadRatio_of_isUnit [DecidableEq F] {u : W.CoordinateRing} (hu : IsUnit u) :
    leadRatio W u = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hd := (wdeg_mul_and_top_two W hu0 hv0).1
  rw [hv] at hd
  have h1 : coordPair W 1 = (1, 0) := by simpa using coordPair_mk_basis W 1 0
  have hd1 : wdeg W 1 = 0 := by simp [wdeg, h1]
  have hdu : wdeg W u = 0 := by omega
  simp [leadRatio, hdu]

lemma leadRatio_XClass [DecidableEq F] (x : F) : leadRatio W (XClass W x) = W.a₁ := by
  have hp : coordPair W (XClass W x) = (X - C x, 0) := by
    have : XClass W x = (X - C x) • (1 : W.CoordinateRing) + (0 : F[X]) • mkY W := by
      simp [XClass, CoordinateRing.smul]
    rw [this, coordPair_mk_basis]
  have hne : X - C x ≠ (0 : F[X]) := X_sub_C_ne_zero x
  have hd : wdeg W (XClass W x) = 2 := by simp [wdeg, hp, hne]
  simp [leadRatio, hd, wcoeff, hp]

lemma leadRatio_YClass_line [DecidableEq F] (x y ℓ : F) :
    leadRatio W (YClass W (linePolynomial x y ℓ)) = W.a₁ - ℓ := by
  have hp : coordPair W (YClass W (linePolynomial x y ℓ)) = (-linePolynomial x y ℓ, 1) := by
    have : YClass W (linePolynomial x y ℓ) =
        (-linePolynomial x y ℓ) • (1 : W.CoordinateRing) + (1 : F[X]) • mkY W := by
      simp only [YClass, CoordinateRing.smul, map_neg, map_add, map_one, one_mul, mul_one,
        sub_eq_add_neg, add_comm, mkY]
    rw [this, coordPair_mk_basis]
  have hdeg_le : (-linePolynomial x y ℓ).natDegree ≤ 1 := by
    rw [natDegree_neg, linePolynomial]
    refine (natDegree_add_le _ _).trans ?_
    refine max_le ?_ (by simp)
    refine (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have hd : wdeg W (YClass W (linePolynomial x y ℓ)) = 3 := by
    simp only [wdeg, hp, one_ne_zero, ite_false, natDegree_one, mul_zero, zero_add]
    split_ifs with h0
    · simp
    · exact max_eq_right (by omega)
  rw [leadRatio, ite_eq_left (by omega : 1 ≤ wdeg W (YClass W (linePolynomial x y ℓ))), hd]
  change wcoeff W (YClass W (linePolynomial x y ℓ)) 2 /
      wcoeff W (YClass W (linePolynomial x y ℓ)) 3 + ((3 / 2 : ℕ) : F) * W.a₁ = W.a₁ - ℓ
  rw [wcoeff, wcoeff, hp]
  simp [linePolynomial, coeff_C_mul, coeff_X]
  ring

end WeightedRatio

/-! ## The chord-slope `2`-cocycle and `GenJacTwo W` -/

section GenJac

variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F)

/-- The chord slope between two points of `W.Point`, returning `0` when either point is `0`,
`-W.a₁` when they are negatives of each other, and `W.slope x₁ x₂ y₁ y₂` otherwise. -/
noncomputable def pointSlope : W.Point → W.Point → F
  | .zero, _ => 0
  | _, .zero => 0
  | .some x₁ y₁ _, .some x₂ y₂ _ =>
      if x₁ = x₂ ∧ y₁ = W.negY x₂ y₂ then -W.a₁ else W.slope x₁ x₂ y₁ y₂

@[simp] lemma pointSlope_zero_left (P : W.Point) : pointSlope W 0 P = 0 := rfl
@[simp] lemma pointSlope_zero_right (P : W.Point) : pointSlope W P 0 = 0 := by
  cases P <;> rfl

lemma pointSlope_comm (P Q : W.Point) : pointSlope W P Q = pointSlope W Q P := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> simp only [pointSlope]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = W.negY x₂ y₂
    · have hy' : y₂ = W.negY x₁ y₁ := by rw [hy, hx, negY_negY]
      rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx.symm, hy'⟩]
    · have hyeq : y₁ = y₂ := Y_eq_of_Y_ne h₁.left h₂.left hx hy
      have hne1 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun h => hy h.2
      have hne2 : ¬(x₂ = x₁ ∧ y₂ = W.negY x₁ y₁) := fun h => by
        rw [hx, hyeq] at h; exact hy (hyeq ▸ h.2)
      rw [ite_eq_right hne1, ite_eq_right hne2, hx, hyeq]
  · have hne1 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun h => hx h.1
    have hne2 : ¬(x₂ = x₁ ∧ y₂ = W.negY x₁ y₁) := fun h => hx h.1.symm
    rw [ite_eq_right hne1, ite_eq_right hne2, slope_of_X_ne hx, slope_of_X_ne (Ne.symm hx)]
    rw [show y₁ - y₂ = -(y₂ - y₁) by ring, show x₁ - x₂ = -(x₂ - x₁) by ring, neg_div_neg_eq]

lemma pointSlope_neg_cancel {x y : F} (h : W.Nonsingular x y) :
    pointSlope W (.some x y h) (-.some x y h) = -W.a₁ := by
  change (if x = x ∧ y = W.negY x (W.negY x y) then -W.a₁ else W.slope x x y (W.negY x y)) = -W.a₁
  rw [ite_eq_left ⟨rfl, (negY_negY x y).symm⟩]

private noncomputable def ptIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => ⊤
  | .some x y _ => XYIdeal W x (C y)

private noncomputable def ptUnit : W.Point →
    (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ
  | .zero => 1
  | .some _ _ h => XYIdeal' h

omit [DecidableEq F] in
private lemma coe_ptUnit (P : W.Point) :
    ((ptUnit W P : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) =
      (ptIdeal W P : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (1 : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      ((⊤ : Ideal W.CoordinateRing) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)
    simp
  · exact XYIdeal'_eq h

private lemma add_ideal_rel (P Q : W.Point) :
    ∃ (num den : W.CoordinateRing), num ≠ 0 ∧ den ≠ 0 ∧
      leadRatio W num - leadRatio W den = -pointSlope W P Q ∧
      Ideal.span {den} * (ptIdeal W P * ptIdeal W Q) = Ideal.span {num} * ptIdeal W (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
    · simp [pointSlope, leadRatio_one]
    · change Ideal.span {1} * (⊤ * ptIdeal W Q) = Ideal.span {1} * ptIdeal W (0 + Q)
      rw [zero_add, Ideal.top_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
    · simp [pointSlope, leadRatio_one]
    · change Ideal.span {1} * (ptIdeal W (Point.some _ _ h₁) * ⊤) =
        Ideal.span {1} * ptIdeal W (Point.some _ _ h₁ + 0)
      rw [add_zero, Ideal.mul_top]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · refine ⟨XClass W x₁, 1, XClass_ne_zero x₁, one_ne_zero, ?_, ?_⟩
    · simp [pointSlope, hxy, leadRatio_XClass, leadRatio_one]
    · have hadd : (Point.some _ _ h₁) + (Point.some _ _ h₂) = 0 :=
        Point.add_of_Y_eq hxy.1 hxy.2
      rw [hadd]
      change Ideal.span {1} * (XYIdeal W x₁ (C y₁) * XYIdeal W x₂ (C y₂)) =
        Ideal.span {XClass W x₁} * ⊤
      rw [Ideal.span_singleton_one, Ideal.top_mul, Ideal.mul_top, hxy.1, hxy.2]
      exact XYIdeal_neg_mul h₂
  · set ℓ := W.slope x₁ x₂ y₁ y₂
    refine ⟨YClass W (linePolynomial x₁ y₁ ℓ), XClass W (W.addX x₁ x₂ ℓ),
      YClass_ne_zero _, XClass_ne_zero _, ?_, ?_⟩
    · simp only [leadRatio_YClass_line, leadRatio_XClass, pointSlope, ite_eq_right hxy]
      ring
    · rw [Point.add_some hxy]
      change XIdeal W (W.addX x₁ x₂ ℓ) * (XYIdeal W x₁ (C y₁) * XYIdeal W x₂ (C y₂)) =
        YIdeal W (linePolynomial x₁ y₁ ℓ) * XYIdeal W (W.addX x₁ x₂ ℓ) (C (W.addY x₁ x₂ y₁ ℓ))
      exact XYIdeal_mul_XYIdeal h₁.left h₂.left hxy

/-- **The chord-slope `2`-cocycle identity** for any affine Weierstrass curve `W` over any field
`F` (including characteristic two with `W.a₁ ≠ 0`). -/
theorem pointSlope_cocycle (P Q R : W.Point) :
    pointSlope W P Q + pointSlope W (P + Q) R =
      pointSlope W Q R + pointSlope W P (Q + R) := by
  obtain ⟨n₁, d₁, hn1, hd1, hl1, hrel1⟩ := add_ideal_rel W P Q
  obtain ⟨n₂, d₂, hn2, hd2, hl2, hrel2⟩ := add_ideal_rel W (P + Q) R
  obtain ⟨n₃, d₃, hn3, hd3, hl3, hrel3⟩ := add_ideal_rel W Q R
  obtain ⟨n₄, d₄, hn4, hd4, hl4, hrel4⟩ := add_ideal_rel W P (Q + R)
  have hLHS : Ideal.span {d₁ * d₂} * (ptIdeal W P * ptIdeal W Q * ptIdeal W R) =
      Ideal.span {n₁ * n₂} * ptIdeal W (P + Q + R) := by
    calc Ideal.span {d₁ * d₂} * (ptIdeal W P * ptIdeal W Q * ptIdeal W R)
        = Ideal.span {d₂} * ((Ideal.span {d₁} * (ptIdeal W P * ptIdeal W Q)) * ptIdeal W R) := by
            rw [← Ideal.span_singleton_mul_span_singleton]; ring
      _ = Ideal.span {d₂} * (Ideal.span {n₁} * (ptIdeal W (P + Q) * ptIdeal W R)) := by
            rw [hrel1]; ring
      _ = Ideal.span {n₁} * (Ideal.span {d₂} * (ptIdeal W (P + Q) * ptIdeal W R)) := by ring
      _ = Ideal.span {n₁ * n₂} * ptIdeal W (P + Q + R) := by
            rw [hrel2, ← Ideal.span_singleton_mul_span_singleton]; ring
  have hRHS : Ideal.span {d₃ * d₄} * (ptIdeal W P * ptIdeal W Q * ptIdeal W R) =
      Ideal.span {n₃ * n₄} * ptIdeal W (P + Q + R) := by
    rw [add_assoc]
    calc Ideal.span {d₃ * d₄} * (ptIdeal W P * ptIdeal W Q * ptIdeal W R)
        = Ideal.span {d₄} * (ptIdeal W P * (Ideal.span {d₃} * (ptIdeal W Q * ptIdeal W R))) := by
            rw [← Ideal.span_singleton_mul_span_singleton]; ring
      _ = Ideal.span {d₄} * (Ideal.span {n₃} * (ptIdeal W P * ptIdeal W (Q + R))) := by
            rw [hrel3]; ring
      _ = Ideal.span {n₃} * (Ideal.span {d₄} * (ptIdeal W P * ptIdeal W (Q + R))) := by ring
      _ = Ideal.span {n₃ * n₄} * ptIdeal W (P + (Q + R)) := by
            rw [hrel4, ← Ideal.span_singleton_mul_span_singleton]; ring
  have hcross : Ideal.span {d₁ * d₂ * (n₃ * n₄)} *
      ((ptIdeal W P * ptIdeal W Q * ptIdeal W R) * ptIdeal W (P + Q + R)) =
      Ideal.span {d₃ * d₄ * (n₁ * n₂)} *
      ((ptIdeal W P * ptIdeal W Q * ptIdeal W R) * ptIdeal W (P + Q + R)) := by
    calc Ideal.span {d₁ * d₂ * (n₃ * n₄)} *
          ((ptIdeal W P * ptIdeal W Q * ptIdeal W R) * ptIdeal W (P + Q + R))
        = (Ideal.span {d₁ * d₂} * (ptIdeal W P * ptIdeal W Q * ptIdeal W R)) *
          (Ideal.span {n₃ * n₄} * ptIdeal W (P + Q + R)) := by
            rw [← Ideal.span_singleton_mul_span_singleton]; ring
      _ = (Ideal.span {n₁ * n₂} * ptIdeal W (P + Q + R)) *
          (Ideal.span {d₃ * d₄} * (ptIdeal W P * ptIdeal W Q * ptIdeal W R)) := by
            rw [hLHS, hRHS]
      _ = Ideal.span {d₃ * d₄ * (n₁ * n₂)} *
          ((ptIdeal W P * ptIdeal W Q * ptIdeal W R) * ptIdeal W (P + Q + R)) := by
            have hsp : Ideal.span {d₃ * d₄ * (n₁ * n₂)} =
                Ideal.span {n₁ * n₂} * Ideal.span {d₃ * d₄} := by
              rw [Ideal.span_singleton_mul_span_singleton, mul_comm]
            rw [hsp]; ring
  -- Cancel the unit fractional ideal `ptUnit P * ptUnit Q * ptUnit R * ptUnit (P + Q + R)`
  have hspan : Ideal.span {d₁ * d₂ * (n₃ * n₄)} = Ideal.span {d₃ * d₄ * (n₁ * n₂)} := by
    let U : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ :=
      ptUnit W P * ptUnit W Q * ptUnit W R * ptUnit W (P + Q + R)
    have hU : (U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        (((ptIdeal W P * ptIdeal W Q * ptIdeal W R) * ptIdeal W (P + Q + R) :
          Ideal W.CoordinateRing) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
      simp only [U, Units.val_mul, coe_ptUnit, FractionalIdeal.coeIdeal_mul]
    have hcast : ((Ideal.span {d₁ * d₂ * (n₃ * n₄)} : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) * (U : _) =
        ((Ideal.span {d₃ * d₄ * (n₁ * n₂)} : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) * (U : _) := by
      rw [hU, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]
      exact congrArg (fun J : Ideal W.CoordinateRing =>
        (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) hcross
    exact FractionalIdeal.coeIdeal_inj.1 (U.isUnit.mul_right_cancel hcast)
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hspan
  have hlr := congrArg (leadRatio W) hu
  have hA0 : d₁ * d₂ * (n₃ * n₄) ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero hn3 hn4)
  rw [leadRatio_mul W hA0 u.ne_zero, leadRatio_of_isUnit W u.isUnit, add_zero,
    leadRatio_mul W (mul_ne_zero hd1 hd2) (mul_ne_zero hn3 hn4),
    leadRatio_mul W hd1 hd2, leadRatio_mul W hn3 hn4,
    leadRatio_mul W (mul_ne_zero hd3 hd4) (mul_ne_zero hn1 hn2),
    leadRatio_mul W hd3 hd4, leadRatio_mul W hn1 hn2] at hlr
  linear_combination hlr + hl1 + hl2 - hl3 - hl4

/-- The generalised Jacobian `J_{2O}(W)` of any affine Weierstrass curve `W`:
pairs `(P, s) : W.Point × F` with addition `(P, s) + (Q, t) = (P + Q, s + t + pointSlope W P Q)`. -/
@[ext]
structure GenJacTwo (W : Affine F) where
  /-- The point on the elliptic curve `W`. -/
  pt : W.Point
  /-- The additive coordinate in `F` (the `t`-coefficient mod `t²` at `O`). -/
  val : F

namespace GenJacTwo

variable {W : Affine F}

instance [DecidableEq W.Point] : DecidableEq (GenJacTwo W) :=
  fun a b => decidable_of_iff (a.pt = b.pt ∧ a.val = b.val) GenJacTwo.ext_iff.symm

instance : Zero (GenJacTwo W) := ⟨⟨0, 0⟩⟩
noncomputable instance : Add (GenJacTwo W) :=
  ⟨fun a b => ⟨a.pt + b.pt, a.val + b.val + pointSlope W a.pt b.pt⟩⟩
instance : Neg (GenJacTwo W) :=
  ⟨fun a => ⟨-a.pt, match a.pt with | .zero => -a.val | .some _ _ _ => -a.val + W.a₁⟩⟩

omit [DecidableEq F] in
@[simp] lemma pt_zero : (0 : GenJacTwo W).pt = 0 := rfl
omit [DecidableEq F] in
@[simp] lemma val_zero : (0 : GenJacTwo W).val = 0 := rfl
@[simp] lemma pt_add (a b : GenJacTwo W) : (a + b).pt = a.pt + b.pt := rfl
@[simp] lemma val_add (a b : GenJacTwo W) :
    (a + b).val = a.val + b.val + pointSlope W a.pt b.pt := rfl
omit [DecidableEq F] in
@[simp] lemma pt_neg (a : GenJacTwo W) : (-a).pt = -a.pt := rfl

noncomputable instance : AddCommGroup (GenJacTwo W) where
  add_assoc a b c := by
    ext
    · exact add_assoc _ _ _
    · simp only [val_add, pt_add]
      linear_combination pointSlope_cocycle W a.pt b.pt c.pt
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by
    ext
    · exact add_comm _ _
    · simp only [val_add, pointSlope_comm W a.pt b.pt]; ring
  neg_add_cancel a := by
    rcases a with ⟨p, v⟩
    rcases p with _ | ⟨x, y, h⟩
    · ext
      · exact neg_add_cancel _
      · change -v + v + pointSlope W 0 0 = 0; simp
    · ext
      · exact neg_add_cancel _
      · change (-v + W.a₁) + v + pointSlope W (-.some x y h) (.some x y h) = 0
        rw [pointSlope_comm, pointSlope_neg_cancel W h]
        ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `GenJacTwo W` has the same cardinality as `W.Point × F`. -/
def equivProd : GenJacTwo W ≃ W.Point × F where
  toFun a := (a.pt, a.val)
  invFun p := ⟨p.1, p.2⟩

instance [Fintype W.Point] [Fintype F] : Fintype (GenJacTwo W) :=
  Fintype.ofEquiv _ equivProd.symm

omit [DecidableEq F] in
lemma card [Fintype W.Point] [Fintype F] :
    Fintype.card (GenJacTwo W) = Fintype.card W.Point * Fintype.card F := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod]

/-- The projection homomorphism `GenJacTwo W →+ W.Point`. -/
def ptHom : GenJacTwo W →+ W.Point where
  toFun := pt
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma pt_nsmul (k : ℕ) (a : GenJacTwo W) : (k • a).pt = k • a.pt :=
  (ptHom (W := W)).map_nsmul k a

@[simp] lemma pt_sub (a b : GenJacTwo W) : (a - b).pt = a.pt - b.pt :=
  (ptHom (W := W)).map_sub a b

lemma nsmul_zero_pt (k : ℕ) (t : F) :
    k • (⟨0, t⟩ : GenJacTwo W) = ⟨0, (k : F) * t⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    ext
    · simp [succ_nsmul, ih]
    · simp [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul]

/-- **Non-split `p²`-order criterion** (anomalous curves, including ordinary curves in
characteristic two): if `char(F) = p` is prime, `P` is a `p`-torsion point of `W.Point`, and
`(p • ⟨P, 0⟩).val ≠ 0`, then `⟨P, 0⟩` has exact order `p²` in `GenJacTwo W` (so the extension
`0 → F → GenJacTwo W → W.Point → 0` does not split). -/
lemma addOrderOf_eq_sq_of_nsmul_val_ne_zero {p : ℕ} (hp : p.Prime) [CharP F p]
    {P : W.Point} (hpP : p • P = 0)
    (hval : (p • (⟨P, 0⟩ : GenJacTwo W)).val ≠ 0) :
    addOrderOf (⟨P, 0⟩ : GenJacTwo W) = p ^ 2 := by
  set x : GenJacTwo W := ⟨P, 0⟩
  have hpx_eq : p • x = ⟨0, (p • x).val⟩ := by
    ext
    · simpa [x] using hpP
    · rfl
  have hp2 : p ^ 2 • x = 0 := by
    rw [sq, mul_nsmul, hpx_eq, nsmul_zero_pt, CharP.cast_eq_zero F p, zero_mul]
    rfl
  have hdvd : addOrderOf x ∣ p ^ 2 := addOrderOf_dvd_of_nsmul_eq_zero hp2
  have hndvd : ¬ addOrderOf x ∣ p := fun h => by
    have : p • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h
    exact hval (congrArg val this)
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hk_ne : k ≠ 0 := fun h => hndvd (by rw [hk, h, pow_zero]; exact one_dvd _)
  have hk_ne1 : k ≠ 1 := fun h => hndvd (by rw [hk, h, pow_one])
  have : k = 2 := by omega
  rw [hk, this]

/-- **Splitting criterion:** whenever `|W.Point|` is nonzero in `F` (i.e., `char(F) ∤ |W.Point|`),
the generalised Jacobian `GenJacTwo W` splits canonically as the direct product `W.Point × F`. -/
noncomputable def addEquivProd [Fintype W.Point] (hcard : (Fintype.card W.Point : F) ≠ 0) :
    GenJacTwo W ≃+ W.Point × F := by
  classical
  let M : ℕ := Fintype.card W.Point
  have hMP : ∀ P : W.Point, M • P = 0 := fun P =>
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card (x := P))
  let s : W.Point → GenJacTwo W := fun P =>
    ⟨P, -(M : F)⁻¹ * (M • (⟨P, 0⟩ : GenJacTwo W)).val⟩
  have hMs : ∀ P : W.Point, M • s P = 0 := fun P => by
    have hsplit : s P = ⟨P, 0⟩ + ⟨0, -(M : F)⁻¹ * (M • (⟨P, 0⟩ : GenJacTwo W)).val⟩ := by
      ext <;> simp [s]
    have hMpt : M • (⟨P, 0⟩ : GenJacTwo W) =
        ⟨0, (M • (⟨P, 0⟩ : GenJacTwo W)).val⟩ := by
      ext
      · simpa using hMP P
      · rfl
    rw [hsplit, nsmul_add, nsmul_zero_pt, hMpt]
    ext
    · simp
    · simp only [val_add, pointSlope_zero_right, add_zero, mul_neg, ← mul_assoc]
      rw [mul_inv_cancel₀ hcard, neg_one_mul, add_neg_cancel, val_zero]
  have hs_add : ∀ P Q : W.Point, s (P + Q) = s P + s Q := fun P Q => by
    set d : GenJacTwo W := s (P + Q) - (s P + s Q)
    have hd_pt : d.pt = 0 := by simp [d, s]
    have hd_eq : d = ⟨0, d.val⟩ := by ext <;> simp [hd_pt]
    have hMd : M • d = 0 := by
      simp [d, nsmul_sub, hMs]
    rw [hd_eq, nsmul_zero_pt] at hMd
    have hmul0 : (M : F) * d.val = 0 := congrArg val hMd
    have hd_val : d.val = 0 := (mul_eq_zero.1 hmul0).resolve_left hcard
    have hd0 : d = 0 := by rw [hd_eq, hd_val]; rfl
    exact sub_eq_zero.1 hd0
  let φ : W.Point × F →+ GenJacTwo W :=
    { toFun := fun p => s p.1 + ⟨0, p.2⟩
      map_zero' := by
        have hs0 : s 0 = 0 := by
          have := hs_add 0 0
          simpa using this.symm
        ext <;> simp [hs0]
      map_add' := fun p q => by
        have h1 : s (p.1 + q.1) = s p.1 + s q.1 := hs_add p.1 q.1
        have h2 : (⟨0, p.2 + q.2⟩ : GenJacTwo W) = ⟨0, p.2⟩ + ⟨0, q.2⟩ := by
          ext <;> simp
        rw [Prod.fst_add, Prod.snd_add, h1, h2]
        abel }
  exact AddEquiv.symm
    { toFun := φ
      invFun := fun a => (a.pt, a.val - (s a.pt).val)
      left_inv := fun p => by
        ext
        · simp [φ, s]
        · simp [φ, s]
      right_inv := fun a => by
        ext
        · simp [φ, s]
        · simp [φ, s]
      map_add' := φ.map_add }

end GenJacTwo

/-! ## Half-set Sidon theorem in `GenJacTwo W` -/

private lemma exists_half_set_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :
    ∃ H ⊆ S, (∀ P ∈ H, ∀ Q ∈ H, P + Q = 0 → P = Q) ∧ #S ≤ 2 * #H := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S = ∅
    · exact ⟨∅, empty_subset _, by simp, by simp [hS]⟩
    obtain ⟨P, hP⟩ := (Finset.ne_empty_iff_nonempty).1 hS
    set S' := (S.erase P).erase (-P)
    have hlt : S' ⊂ S := (erase_subset _ _).trans_ssubset (erase_ssubset hP)
    obtain ⟨H', hH'sub, hH'inv, hH'card⟩ := ih S' hlt
    refine ⟨insert P H', insert_subset hP (hH'sub.trans ((erase_subset _ _).trans
      (erase_subset _ _))), ?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso
        have hyneg : y = -x := eq_neg_of_add_eq_zero_right hxy
        have hyS' : y ∈ S' := hH'sub hy
        rw [hyneg] at hyS'
        exact (notMem_erase _ _) hyS'
      · exfalso
        have hxneg : x = -y := eq_neg_of_add_eq_zero_left hxy
        have hxS' : x ∈ S' := hH'sub hx
        rw [hxneg] at hxS'
        exact (notMem_erase _ _) hxS'
      · exact hH'inv x hx y hy hxy
    · have hP_not : P ∉ H' := fun h => (notMem_erase P S) (erase_subset (-P) _ (hH'sub h))
      have hcard_ins : #(insert P H') = #H' + 1 := card_insert_of_notMem hP_not
      have hcard_S' : #S ≤ #S' + 2 := by
        have h1 : #(S.erase P) = #S - 1 := card_erase_of_mem hP
        have h2 : #S' ≥ #(S.erase P) - 1 := by
          by_cases hmem : -P ∈ S.erase P
          · rw [show S' = (S.erase P).erase (-P) from rfl, card_erase_of_mem hmem]
          · rw [show S' = (S.erase P).erase (-P) from rfl, erase_eq_of_notMem hmem]; omega
        have hpos : 1 ≤ #S := card_pos.2 ⟨P, hP⟩
        omega
      omega

/-- **Elliptic generalised-Jacobian Sidon set.** Over a finite field `F`, for any affine
Weierstrass curve `W`, the group `GenJacTwo W` of order `|F| · |W.Point|` contains a Babai–Sós
Sidon set `S` with `|W.Point| - 1 ≤ 2 · |S|`. -/
theorem exists_isBabaiSosSidon_genJacTwo [Fintype F] [Fintype W.Point] [DecidableEq W.Point] :
    ∃ S : Finset (GenJacTwo W), S.IsBabaiSosSidon ∧ Fintype.card W.Point - 1 ≤ 2 * #S := by
  let S_all : Finset W.Point := univ.erase 0
  obtain ⟨H, hHsub, hHneg, hHcard⟩ := exists_half_set_neg S_all
  let f : W.Point → GenJacTwo W := fun P => ⟨P, 0⟩
  have hf_inj : Function.Injective f := fun _ _ h => congrArg GenJacTwo.pt h
  refine ⟨H.image f, ?_, ?_⟩
  · simp only [Finset.IsBabaiSosSidon, forall_mem_image]
    intro P hP Q hQ R hR T hT heq
    have hsum : P + Q = R + T := congrArg GenJacTwo.pt heq
    have hℓ : pointSlope W P Q = pointSlope W R T := by
      have := congrArg GenJacTwo.val heq
      simpa [f] using this
    by_cases hPQ0 : P + Q = 0
    · have hRT0 : R + T = 0 := by rwa [← hsum]
      exact .inr (.inr ⟨congrArg f (hHneg P hP Q hQ hPQ0), congrArg f (hHneg R hR T hT hRT0)⟩)
    · have hP0 : P ≠ 0 := (mem_erase.1 (hHsub hP)).1
      have hQ0 : Q ≠ 0 := (mem_erase.1 (hHsub hQ)).1
      have hR0 : R ≠ 0 := (mem_erase.1 (hHsub hR)).1
      have hT0 : T ≠ 0 := (mem_erase.1 (hHsub hT)).1
      rcases P with _ | ⟨x₁, y₁, h₁⟩; · exact absurd rfl hP0
      rcases Q with _ | ⟨x₂, y₂, h₂⟩; · exact absurd rfl hQ0
      rcases R with _ | ⟨x₃, y₃, h₃⟩; · exact absurd rfl hR0
      rcases T with _ | ⟨x₄, y₄, h₄⟩; · exact absurd rfl hT0
      have hxy12 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun ⟨hx, hy⟩ =>
        hPQ0 (Point.add_of_Y_eq hx hy)
      have hxy34 : ¬(x₃ = x₄ ∧ y₃ = W.negY x₄ y₄) := fun ⟨hx, hy⟩ =>
        hPQ0 (hsum ▸ Point.add_of_Y_eq hx hy)
      set ℓ := W.slope x₁ x₂ y₁ y₂
      have hℓ_eq : W.slope x₃ x₄ y₃ y₄ = ℓ := by
        change pointSlope W (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) =
          pointSlope W (.some x₃ y₃ h₃) (.some x₄ y₄ h₄) at hℓ
        rw [pointSlope, pointSlope, ite_eq_right hxy12, ite_eq_right hxy34] at hℓ
        exact hℓ.symm
      set xS := W.addX x₁ x₂ ℓ
      set yS := W.addY x₁ x₂ y₁ ℓ
      have hxS : W.addX x₃ x₄ ℓ = xS := by
        have h1' := Point.add_some (h₁ := h₁) (h₂ := h₂) hxy12
        have h2' := Point.add_some (h₁ := h₃) (h₂ := h₄) hxy34
        rw [h1', h2'] at hsum
        have := congrArg (fun p : W.Point => match p with | .zero => 0 | .some x _ _ => x) hsum
        simpa [hℓ_eq, xS] using this.symm
      have hyS : W.addY x₃ x₄ y₃ ℓ = yS := by
        have h1' := Point.add_some (h₁ := h₁) (h₂ := h₂) hxy12
        have h2' := Point.add_some (h₁ := h₃) (h₂ := h₄) hxy34
        rw [h1', h2'] at hsum
        have := congrArg (fun p : W.Point => match p with | .zero => 0 | .some _ y _ => y) hsum
        simpa [hℓ_eq, yS] using this.symm
      have hline12 : linePolynomial x₁ y₁ ℓ = linePolynomial xS (W.negY xS yS) ℓ := by
        change C ℓ * (X - C x₁) + C y₁ = C ℓ * (X - C xS) + C (W.negY xS (W.addY x₁ x₂ y₁ ℓ))
        rw [addY, negY_negY, negAddY]; simp only [map_add, map_sub, map_mul]; ring
      have hline34 : linePolynomial x₃ y₃ ℓ = linePolynomial xS (W.negY xS yS) ℓ := by
        rw [← hxS, ← hyS]
        change C ℓ * (X - C x₃) + C y₃ =
          C ℓ * (X - C (W.addX x₃ x₄ ℓ)) + C (W.negY (W.addX x₃ x₄ ℓ) (W.addY x₃ x₄ y₃ ℓ))
        rw [addY, negY_negY, negAddY]; simp only [map_add, map_sub, map_mul]; ring
      have hpoly : (X - C x₁) * (X - C x₂) * (X - C xS) =
          (X - C x₃) * (X - C x₄) * (X - C xS) := by
        have hp1 := addPolynomial_slope h₁.left h₂.left hxy12
        have hp2 := addPolynomial_slope h₃.left h₄.left hxy34
        rw [hℓ_eq, hxS] at hp2
        have heq_p : W.addPolynomial x₁ y₁ ℓ = W.addPolynomial x₃ y₃ ℓ := by
          simp only [addPolynomial, hline12, hline34]
        rw [heq_p] at hp1
        exact neg_injective (hp1.symm.trans hp2)
      have hquad : (X - C x₁) * (X - C x₂) = (X - C x₃) * (X - C x₄) :=
        mul_right_cancel₀ (X_sub_C_ne_zero xS) hpoly
      have heval := congrArg (Polynomial.eval x₁) hquad
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at heval
      rcases mul_eq_zero.1 heval.symm with hx | hx
      · have hx13 : x₁ = x₃ := sub_eq_zero.1 hx
        have hy13 : y₁ = y₃ := by
          have := congrArg (Polynomial.eval x₁) (hline12.trans hline34.symm)
          simp only [linePolynomial, eval_add, eval_mul, eval_sub, eval_X, eval_C,
            sub_self, mul_zero, zero_add, hx13] at this
          exact this
        have hPeqR : Point.some _ _ h₁ = Point.some _ _ h₃ := by
          subst hx13; subst hy13; rfl
        have hQeqT : Point.some _ _ h₂ = Point.some _ _ h₄ :=
          add_left_cancel (hPeqR ▸ hsum)
        exact .inl ⟨congrArg f hPeqR, congrArg f hQeqT⟩
      · have hx14 : x₁ = x₄ := sub_eq_zero.1 hx
        have hline_x3 : linePolynomial x₃ y₃ ℓ = linePolynomial x₄ y₄ ℓ := by
          have hslope34 : y₃ - y₄ = ℓ * (x₃ - x₄) := by
            by_cases h34 : x₃ = x₄
            · have hy : y₃ ≠ W.negY x₄ y₄ := fun h => hxy34 ⟨h34, h⟩
              have := Y_eq_of_Y_ne h₃.left h₄.left h34 hy
              simp [h34, this]
            · have hℓ34 : ℓ = (y₃ - y₄) / (x₃ - x₄) := by
                rw [← hℓ_eq, slope_of_X_ne h34]
              rw [hℓ34, div_mul_cancel₀ _ (sub_ne_zero.2 h34)]
          simp only [linePolynomial]
          have : C (y₃ - y₄) = C (ℓ * (x₃ - x₄)) := congrArg C hslope34
          simp only [map_sub, map_mul] at this
          linear_combination this
        have hy14 : y₁ = y₄ := by
          have := congrArg (Polynomial.eval x₁) (hline12.trans (hline34.symm.trans hline_x3))
          simp only [linePolynomial, eval_add, eval_mul, eval_sub, eval_X, eval_C,
            sub_self, mul_zero, zero_add, hx14] at this
          exact this
        have hPeqT : Point.some _ _ h₁ = Point.some _ _ h₄ := by
          subst hx14; subst hy14; rfl
        have hQeqR : Point.some _ _ h₂ = Point.some _ _ h₃ :=
          add_left_cancel (by rw [add_comm (Point.some _ _ h₃)] at hsum; exact hPeqT ▸ hsum)
        exact .inr (.inl ⟨congrArg f hPeqT, congrArg f hQeqR⟩)
  · rw [card_image_of_injective _ hf_inj]
    have hc : #S_all = Fintype.card W.Point - 1 := by
      rw [card_erase_of_mem (mem_univ 0), card_univ]
    omega

/-- **Split elliptic-product Sidon set.** Over a finite field `F`, for any affine Weierstrass curve
`W` with `(Fintype.card W.Point : F) ≠ 0` (i.e., `char(F) ∤ |W.Point|`), the untwisted direct product
`W.Point × F` contains a Babai–Sós Sidon set `S` with `|W.Point| - 1 ≤ 2 · |S|`. -/
theorem exists_isBabaiSosSidon_point_prod_field [Fintype F] [Fintype W.Point]
    [DecidableEq W.Point] (hcard : (Fintype.card W.Point : F) ≠ 0) :
    ∃ S : Finset (W.Point × F), S.IsBabaiSosSidon ∧ Fintype.card W.Point - 1 ≤ 2 * #S := by
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_genJacTwo W
  let e := GenJacTwo.addEquivProd (W := W) hcard
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rwa [card_image_of_injective _ e.injective]

end GenJac

/-! ## Non-split ordinary curves in characteristic two: `B_M × ℤ/2^(r+1) × (ℤ/2)^(m-1)` -/

section Char2Ordinary

variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F)

/-- **Prime-to-`p` splitting of `GenJacTwo W`:** if `W.Point` decomposes as `A ⊕ B` (`Disjoint A B`
and `A ⊔ B = ⊤`) with `|B|` nonzero in `F`, then `B` splits off `GenJacTwo W` canonically. -/
noncomputable def GenJacTwo.addEquivSubgroupProd {A B : AddSubgroup W.Point}
    (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) [Fintype B] (hBcard : (Fintype.card B : F) ≠ 0) :
    GenJacTwo W ≃+ B × A.comap (GenJacTwo.ptHom (W := W)) := by
  classical
  let M : ℕ := Fintype.card B
  have hMB : ∀ b : B, M • b.1 = 0 := fun b => by
    have : M • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card (x := b))
    exact congrArg Subtype.val this
  let s : B → GenJacTwo W := fun b =>
    ⟨b.1, -(M : F)⁻¹ * (M • (⟨b.1, 0⟩ : GenJacTwo W)).val⟩
  have hMs : ∀ b : B, M • s b = 0 := fun b => by
    have hsplit : s b = ⟨b.1, 0⟩ + ⟨0, -(M : F)⁻¹ * (M • (⟨b.1, 0⟩ : GenJacTwo W)).val⟩ := by
      ext <;> simp [s]
    have hMpt : M • (⟨b.1, 0⟩ : GenJacTwo W) = ⟨0, (M • (⟨b.1, 0⟩ : GenJacTwo W)).val⟩ := by
      ext
      · simpa using hMB b
      · rfl
    rw [hsplit, nsmul_add, GenJacTwo.nsmul_zero_pt, hMpt]
    ext
    · simp
    · simp only [GenJacTwo.val_add, pointSlope_zero_right, add_zero, mul_neg, ← mul_assoc]
      rw [mul_inv_cancel₀ hBcard, neg_one_mul, add_neg_cancel, GenJacTwo.val_zero]
  have hs_add : ∀ b₁ b₂ : B, s (b₁ + b₂) = s b₁ + s b₂ := fun b₁ b₂ => by
    set d : GenJacTwo W := s (b₁ + b₂) - (s b₁ + s b₂)
    have hd_pt : d.pt = 0 := by simp [d, s]
    have hd_eq : d = ⟨0, d.val⟩ := by ext <;> simp [hd_pt]
    have hMd : M • d = 0 := by simp [d, nsmul_sub, hMs]
    rw [hd_eq, GenJacTwo.nsmul_zero_pt] at hMd
    have hd_val : d.val = 0 := (mul_eq_zero.1 (congrArg GenJacTwo.val hMd)).resolve_left hBcard
    exact sub_eq_zero.1 (show d = 0 by rw [hd_eq, hd_val]; rfl)
  let φ : B × A.comap (GenJacTwo.ptHom (W := W)) →+ GenJacTwo W :=
    { toFun := fun p => s p.1 + p.2.1
      map_zero' := by
        have hs0 : s 0 = 0 := by simpa using (hs_add 0 0).symm
        simp [hs0]
      map_add' := fun p q => by
        rw [Prod.fst_add, Prod.snd_add, hs_add, AddSubgroup.coe_add]
        abel }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun p hp => by
    have hpt : p.1.1 + p.2.1.pt = 0 := by simpa [φ, s] using congrArg GenJacTwo.pt hp
    have hb_in_A : p.1.1 ∈ A := by
      have : p.1.1 = -p.2.1.pt := eq_neg_of_add_eq_zero_left hpt
      rw [this]; exact A.neg_mem p.2.2
    have hb0 : p.1.1 = 0 := (AddSubgroup.disjoint_def.1 hdisj) hb_in_A p.1.2
    have hb_eq : p.1 = 0 := Subtype.ext hb0
    have hs0 : s 0 = 0 := by simpa using (hs_add 0 0).symm
    have hp2 : p.2.1 = 0 := by simpa [φ, hb_eq, hs0] using hp
    exact Prod.ext hb_eq (Subtype.ext hp2)
  have hsurj : Function.Surjective φ := fun x => by
    have hx : x.pt ∈ A ⊔ B := by rw [hsup]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hx
    refine ⟨(⟨b, hb⟩, ⟨x - s ⟨b, hb⟩, ?_⟩), ?_⟩
    · change (x - s ⟨b, hb⟩).pt ∈ A
      rw [GenJacTwo.pt_sub, show (s ⟨b, hb⟩).pt = b from rfl, ← hab, add_sub_cancel_right]
      exact ha
    · change s ⟨b, hb⟩ + (x - s ⟨b, hb⟩) = x
      abel
  exact (AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- For an ordinary Weierstrass curve `y² + a₁ x y = x³ + a₂ x² + a₆` (`a₁ ≠ 0`, `a₆ ≠ 0`) over a
field `F` of characteristic `2`, any square root `y₀` of `a₆` yields the **unique** point
`P₀ = (0, y₀)` of order `2` in `W.Point`. -/
lemma char2_ordinary_two_torsion [CharP F 2]
    (ha₁ : W.a₁ ≠ 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ ≠ 0)
    {y₀ : F} (hy₀ : y₀ ^ 2 = W.a₆) :
    ∃ hns : W.Nonsingular 0 y₀,
      let P₀ : W.Point := Point.some 0 y₀ hns
      P₀ ≠ 0 ∧ 2 • P₀ = 0 ∧
      (∀ P : W.Point, 2 • P = 0 → P = 0 ∨ P = P₀) ∧
      2 • (⟨P₀, 0⟩ : GenJacTwo W) = ⟨0, -W.a₁⟩ := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hnegY0 : W.negY 0 y₀ = y₀ := by
    simp only [negY, ha₃, mul_zero, sub_zero]
    linear_combination -y₀ * hchar
  have heq : W.Equation 0 y₀ :=
    (WeierstrassCurve.Affine.equation_iff 0 y₀).2 (by simp [ha₃, ha₄, hy₀])
  have hy₀_ne : y₀ ≠ 0 := fun h => ha₆ (by rw [← hy₀, h]; simp)
  have hns : W.Nonsingular 0 y₀ :=
    (WeierstrassCurve.Affine.nonsingular_iff 0 y₀).2 ⟨heq, Or.inl (by
      simp only [ha₄, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      exact mul_ne_zero ha₁ hy₀_ne)⟩
  refine ⟨hns, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · rw [two_nsmul]
    exact Point.add_of_Y_eq rfl hnegY0.symm
  · intro P h2P
    rcases P with _ | ⟨x, y, hP⟩
    · exact .inl rfl
    · right
      have hneg : Point.some x y hP = -Point.some x y hP :=
        eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])
      have hy_neg : y = W.negY x y := by
        have := congrArg (fun p : W.Point => match p with | .zero => 0 | .some _ y' _ => y') hneg
        exact this
      have ha1x : W.a₁ * x = 0 := by
        simp only [negY, ha₃, sub_zero] at hy_neg
        linear_combination hy_neg - y * hchar
      have hx0 : x = 0 := (mul_eq_zero.1 ha1x).resolve_left ha₁
      have hyeq : y ^ 2 = y₀ ^ 2 := by
        have hPe := hP.left
        rw [hx0, WeierstrassCurve.Affine.equation_iff] at hPe
        simp only [ha₃, ha₄, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 3 ≠ 0), zero_add, add_zero] at hPe
        exact hPe.trans hy₀.symm
      have hy_eq : y = y₀ := by
        have : (y - y₀) ^ 2 = 0 := by linear_combination hyeq + y₀ * (y₀ - y) * hchar
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 this)
      subst hx0; subst hy_eq; rfl
  · rw [two_nsmul]
    ext
    · exact Point.add_of_Y_eq rfl hnegY0.symm
    · simp only [GenJacTwo.val_add, zero_add]
      rw [pointSlope, ite_eq_left ⟨rfl, hnegY0.symm⟩]

/-- **General non-split `p`-Sylow decomposition of `GenJacTwo W`:** over any finite field `F`
of prime characteristic `p` and order `p ^ m`, if `|W.Point| = p ^ r * M` with `¬ p ∣ M`, `P₀` is
a generator of the `p`-torsion of `W.Point` (so `P₀ ≠ 0`, `p • P₀ = 0`, and every `p`-torsion point
is a multiple of `P₀`), and the lift `⟨P₀, 0⟩` satisfies `(p • ⟨P₀, 0⟩).val ≠ 0`, then `r ≥ 1` and
`GenJacTwo W ≃+ B_M × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)` for a subgroup `B_M ≤ W.Point` of
order `M`. -/
theorem genJacTwo_addEquiv_of_unique_p_torsion {p m r M : ℕ} (hp : p.Prime) [CharP F p]
    [Fintype F] [Fintype W.Point] [DecidableEq W.Point]
    (hFcard : Fintype.card F = p ^ m) (hcard : Fintype.card W.Point = p ^ r * M)
    (hndvd : ¬ p ∣ M) {P₀ : W.Point} (hP0_ne : P₀ ≠ 0) (hpP0 : p • P₀ = 0)
    (huniq : ∀ P : W.Point, p • P = 0 → P ∈ AddSubgroup.zmultiples P₀)
    (hlift : (p • (⟨P₀, 0⟩ : GenJacTwo W)).val ≠ 0) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      Nonempty (GenJacTwo W ≃+ B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)) := by
  classical
  have hchar : (p : F) = 0 := CharP.cast_eq_zero F p
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have hm_pos : 1 ≤ m := by
    have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [hFcard] at h2le
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h2le
    · exact hm
  have hfinrank : Module.finrank (ZMod p) F = m := by
    let b := Module.finBasis (ZMod p) F
    have h1 := Fintype.card_congr b.equivFun.toEquiv
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    exact Nat.pow_right_injective hp.one_lt (h1.symm.trans hFcard)
  -- `P₀` has exact order `p`, so `r ≥ 1`
  have hP0_ord : addOrderOf P₀ = p := by
    have hd : addOrderOf P₀ ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hpP0
    have hne1 : addOrderOf P₀ ≠ 1 := fun h => hP0_ne (by
      have := addOrderOf_nsmul_eq_zero P₀
      rw [h, one_nsmul] at this
      exact this)
    exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left hne1
  have hr_pos : 1 ≤ r := by
    have hdvd : p ∣ p ^ r * M := by
      rw [← hcard, ← hP0_ord]; exact addOrderOf_dvd_card (x := P₀)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exfalso; rw [pow_zero, one_mul] at hdvd; exact hndvd hdvd
    · exact hr
  -- Decompose `W.Point = A ⊕ B` via Bézout for `coprime (p^r) M`
  let A : AddSubgroup W.Point :=
    { carrier := {P | p ^ r • P = 0}
      zero_mem' := nsmul_zero _
      add_mem' := fun ha hb => by
        change p ^ r • (_ + _) = 0; rw [nsmul_add, ha, hb, add_zero]
      neg_mem' := fun ha => by
        change p ^ r • (-_) = 0; rw [smul_neg, ha, neg_zero] }
  let B : AddSubgroup W.Point :=
    { carrier := {P | M • P = 0}
      zero_mem' := nsmul_zero _
      add_mem' := fun ha hb => by
        change M • (_ + _) = 0; rw [nsmul_add, ha, hb, add_zero]
      neg_mem' := fun ha => by
        change M • (-_) = 0; rw [smul_neg, ha, neg_zero] }
  have hcop : Nat.Coprime (p ^ r) M :=
    (hp.coprime_iff_not_dvd.2 hndvd).pow_left r
  have hdisj : Disjoint A B := AddSubgroup.disjoint_def.2 fun {P} hA hB => by
    have hd1 : addOrderOf P ∣ p ^ r := addOrderOf_dvd_of_nsmul_eq_zero hA
    have hd2 : addOrderOf P ∣ M := addOrderOf_dvd_of_nsmul_eq_zero hB
    have h1 := Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
    have := addOrderOf_nsmul_eq_zero P
    rwa [h1, one_nsmul] at this
  have hsup : A ⊔ B = ⊤ := eq_top_iff.2 fun P _ => by
    have hbez : (p ^ r : ℤ) * Nat.gcdA (p ^ r) M + (M : ℤ) * Nat.gcdB (p ^ r) M = 1 := by
      simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (p ^ r) M).symm
    have hsum : ((M : ℤ) * Nat.gcdB (p ^ r) M) • P + ((p ^ r : ℤ) * Nat.gcdA (p ^ r) M) • P = P := by
      rw [← add_zsmul, add_comm, hbez, one_zsmul]
    have h1 : ((M : ℤ) * Nat.gcdB (p ^ r) M) • P ∈ A := by
      change (p ^ r : ℕ) • (((M : ℤ) * Nat.gcdB (p ^ r) M) • P) = 0
      rw [← natCast_zsmul, ← mul_zsmul,
        show ((p ^ r : ℕ) : ℤ) * ((M : ℤ) * Nat.gcdB (p ^ r) M) =
          (Nat.gcdB (p ^ r) M) * ((p ^ r * M : ℕ) : ℤ) by push_cast; ring,
        mul_zsmul, natCast_zsmul,
        addOrderOf_dvd_iff_nsmul_eq_zero.1 (hcard ▸ addOrderOf_dvd_card (x := P)), zsmul_zero]
    have h2 : ((p ^ r : ℤ) * Nat.gcdA (p ^ r) M) • P ∈ B := by
      change (M : ℕ) • (((p ^ r : ℤ) * Nat.gcdA (p ^ r) M) • P) = 0
      rw [← natCast_zsmul, ← mul_zsmul,
        show (M : ℤ) * ((p ^ r : ℤ) * Nat.gcdA (p ^ r) M) =
          (Nat.gcdA (p ^ r) M) * ((p ^ r * M : ℕ) : ℤ) by push_cast; ring,
        mul_zsmul, natCast_zsmul,
        addOrderOf_dvd_iff_nsmul_eq_zero.1 (hcard ▸ addOrderOf_dvd_card (x := P)), zsmul_zero]
    rw [← hsum]
    exact AddSubgroup.add_mem_sup h1 h2
  -- Show `|A| = p^r` and `|B| = M`
  have hprod_card : Fintype.card A * Fintype.card B = p ^ r * M := by
    let ψ : A × B →+ W.Point :=
      { toFun := fun q => q.1.1 + q.2.1
        map_zero' := by simp
        map_add' := fun q₁ q₂ => by simp; abel }
    have eAB : A × B ≃+ W.Point :=
      AddEquiv.ofBijective ψ
        ⟨(injective_iff_map_eq_zero ψ).2 fun q hq => by
            have h1 : q.1.1 ∈ B := by
              have : q.1.1 = -q.2.1 := eq_neg_of_add_eq_zero_left hq
              rw [this]; exact B.neg_mem q.2.2
            have h0 : q.1.1 = 0 := AddSubgroup.disjoint_def.1 hdisj q.1.2 h1
            exact Prod.ext (Subtype.ext h0) (Subtype.ext (by simpa [ψ, h0] using hq)),
          fun P => by
            have : P ∈ A ⊔ B := by rw [hsup]; trivial
            obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 this
            exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩
    rw [← Fintype.card_prod, Fintype.card_congr eAB.toEquiv, hcard]
  have hA_dvd : Fintype.card A ∣ p ^ r := by
    have hkill : ∀ a : A, p ^ r • a = 0 := fun a => Subtype.ext a.2
    have hcopA : Nat.Coprime (Fintype.card A) M := by
      refine Nat.coprime_of_dvd fun l hl hlA hlM => ?_
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card (G := A) l hlA
      have hd : l ∣ p ^ r := ha ▸ addOrderOf_dvd_of_nsmul_eq_zero (hkill a)
      have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow hd)
      exact hndvd (hlp ▸ hlM)
    exact hcopA.dvd_of_dvd_mul_right (hprod_card ▸ dvd_mul_right _ _)
  have hp_ndvd_B : ¬ p ∣ Fintype.card B := fun hpB => by
    obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card (G := B) p hpB
    exact hndvd (hb ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext b.2))
  have hA_card : Fintype.card A = p ^ r := by
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).1 hA_dvd
    have h2_le : p ^ r ≤ p ^ k := by
      have hcopB : Nat.Coprime (p ^ r) (Fintype.card B) :=
        (hp.coprime_iff_not_dvd.2 hp_ndvd_B).pow_left r
      have heq : p ^ r * M = p ^ k * Fintype.card B := hprod_card.symm.trans (by rw [hk])
      exact Nat.le_of_dvd (pow_pos hp.pos k)
        (hcopB.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
    have := Nat.le_antisymm (Nat.pow_le_pow_right hp.pos hk_le) h2_le
    rw [hk, this]
  have hB_card : Fintype.card B = M := by
    rw [hA_card] at hprod_card
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r) hprod_card
  have hB_ne : (Fintype.card B : F) ≠ 0 := by
    rw [hB_card]
    intro h0
    exact hndvd ((CharP.cast_eq_zero_iff F p M).1 h0)
  -- `A` is cyclic of order `p^r` (since `A[p] ⊆ zmultiples P₀`)
  have hP0_mem : P₀ ∈ A := by
    change p ^ r • P₀ = 0
    rw [show r = (r - 1) + 1 by omega, pow_succ', mul_nsmul, hpP0, nsmul_zero]
  have hP0_A_ord : addOrderOf (⟨P₀, hP0_mem⟩ : A) = p := by
    have hd : addOrderOf (⟨P₀, hP0_mem⟩ : A) ∣ p :=
      addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hpP0)
    have hne1 : addOrderOf (⟨P₀, hP0_mem⟩ : A) ≠ 1 := fun h => by
      have h0 : (⟨P₀, hP0_mem⟩ : A) = 0 := by
        have := addOrderOf_nsmul_eq_zero (⟨P₀, hP0_mem⟩ : A)
        rw [h, one_nsmul] at this; exact this
      exact hP0_ne (congrArg Subtype.val h0)
    exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left hne1
  have hA_cyc : ∃ Q : A, addOrderOf Q = p ^ r := by
    obtain ⟨Q, hQmax⟩ := Finset.exists_max_image (univ : Finset A) (fun a => addOrderOf a)
      ⟨0, mem_univ 0⟩
    have hQ_dvd : addOrderOf Q ∣ p ^ r := addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext Q.2)
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).1 hQ_dvd
    have hk_pos : 1 ≤ k := by
      have hp_le : p ≤ addOrderOf Q := hP0_A_ord ▸ hQmax.2 _ (mem_univ _)
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · rw [pow_zero] at hk; linarith [hp.two_le]
      · exact hkp
    have hQk_ne : p ^ (k - 1) • Q.1 ≠ 0 := fun hz => by
      have : addOrderOf Q ∣ p ^ (k - 1) := addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hz)
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) this
      rw [hk] at hle
      have := Nat.pow_lt_pow_right hp.one_lt (show k - 1 < k by omega)
      omega
    have hQk_p0 : p • (p ^ (k - 1) • Q.1) = 0 := by
      rw [← mul_nsmul, ← pow_succ, show k - 1 + 1 = k by omega, ← hk]
      exact congrArg Subtype.val (addOrderOf_nsmul_eq_zero Q)
    have hP0_in_Q : (⟨P₀, hP0_mem⟩ : A) ∈ AddSubgroup.zmultiples Q := by
      obtain ⟨c, hc⟩ := huniq _ hQk_p0
      change c • P₀ = p ^ (k - 1) • Q.1 at hc
      have hndvd_c : ¬ (p : ℤ) ∣ c := fun ⟨t, ht⟩ => hQk_ne (by
        rw [← hc, ht, mul_comm, mul_zsmul, natCast_zsmul, hpP0, zsmul_zero])
      have hcop_c : IsCoprime c (p : ℤ) :=
        ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hndvd_c).symm
      obtain ⟨u, v, huv⟩ := hcop_c
      refine ⟨u * ((p ^ (k - 1) : ℕ) : ℤ), ?_⟩
      apply Subtype.ext
      change (u * ((p ^ (k - 1) : ℕ) : ℤ)) • Q.1 = P₀
      rw [mul_zsmul, natCast_zsmul, ← hc, ← mul_zsmul]
      calc (u * c) • P₀ = (u * c + v * (p : ℤ)) • P₀ := by
              rw [add_zsmul, show (v * (p : ℤ)) • P₀ = 0 by
                rw [mul_zsmul, natCast_zsmul, hpP0, zsmul_zero], add_zero]
        _ = (1 : ℤ) • P₀ := by rw [huv]
        _ = P₀ := one_zsmul P₀
    have hgen : ∀ R : A, R ∈ AddSubgroup.zmultiples Q := by
      intro R
      have hmem_ind : ∀ j : ℕ, ∀ R : A, addOrderOf R = p ^ j → R ∈ AddSubgroup.zmultiples Q := by
        intro j
        induction j with
        | zero =>
          intro R hR
          rw [pow_zero] at hR
          have hR0 : R = 0 := by
            have := addOrderOf_nsmul_eq_zero R
            rwa [hR, one_nsmul] at this
          rw [hR0]; exact AddSubgroup.zero_mem _
        | succ j ih =>
          intro R hR
          cases j with
          | zero =>
            have hpR : p • R.1 = 0 := by
              have : p ^ 1 • R = 0 := hR ▸ addOrderOf_nsmul_eq_zero R
              simpa using congrArg Subtype.val this
            obtain ⟨c, hc⟩ := huniq R.1 hpR
            have hReq : R = c • (⟨P₀, hP0_mem⟩ : A) := Subtype.ext hc.symm
            rw [hReq]
            exact AddSubgroup.zsmul_mem _ hP0_in_Q c
          | succ j' =>
            have hpR_ord : addOrderOf (p • R) = p ^ (j' + 1) := by
              rw [addOrderOf_nsmul' R hp.ne_zero, hR,
                show p ^ (j' + 1 + 1) = p * p ^ (j' + 1) by ring,
                Nat.gcd_eq_right (dvd_mul_right p _),
                Nat.mul_div_cancel_left _ hp.pos]
            obtain ⟨n, hn⟩ := ih (p • R) hpR_ord
            by_cases hdvd_n : (p : ℤ) ∣ n
            · obtain ⟨t, rfl⟩ := hdvd_n
              have hpdiff : p • (R.1 - t • Q.1) = 0 := by
                have hn' : (p : ℤ) • (t • Q) = p • R := by
                  rw [← mul_zsmul]; exact hn
                have : p • (R - t • Q) = 0 := by
                  rw [smul_sub, show p • (t • Q) = (p : ℤ) • (t • Q) from (natCast_zsmul _ _).symm,
                    hn', sub_self]
                simpa using congrArg Subtype.val this
              obtain ⟨c, hc⟩ := huniq _ hpdiff
              have hdiff_eq : R - t • Q = c • (⟨P₀, hP0_mem⟩ : A) := Subtype.ext hc.symm
              have hReq : R = t • Q + c • (⟨P₀, hP0_mem⟩ : A) := by
                rw [← hdiff_eq]; abel
              rw [hReq]
              exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples Q) t)
                (AddSubgroup.zsmul_mem _ hP0_in_Q c)
            · exfalso
              have hpk_R : p ^ k • R = 0 := by
                have hR_le : addOrderOf R ≤ addOrderOf Q := hQmax.2 R (mem_univ R)
                have hjk : j' + 2 ≤ k := by
                  rw [hR, hk] at hR_le
                  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hR_le
                exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hR ▸ Nat.pow_dvd_pow p hjk)
              have hzero_n : n • (p ^ (k - 1) • Q.1) = 0 := by
                have h1 : (p ^ (k - 1) : ℕ) • (p • R) = 0 := by
                  rw [← mul_nsmul, ← pow_succ', show k - 1 + 1 = k by omega]; exact hpk_R
                rw [← hn] at h1
                have := congrArg Subtype.val h1
                change (p ^ (k - 1) : ℕ) • (n • Q.1) = 0 at this
                rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul] at this
                exact this
              have hQk_ord : addOrderOf (p ^ (k - 1) • Q.1) = p := by
                have hd : addOrderOf (p ^ (k - 1) • Q.1) ∣ p :=
                  addOrderOf_dvd_of_nsmul_eq_zero hQk_p0
                have hne1 : addOrderOf (p ^ (k - 1) • Q.1) ≠ 1 := fun h => hQk_ne (by
                  have := addOrderOf_nsmul_eq_zero (p ^ (k - 1) • Q.1)
                  rw [h, one_nsmul] at this; exact this)
                exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left hne1
              exact hdvd_n (hQk_ord ▸ addOrderOf_dvd_iff_zsmul_eq_zero.2 hzero_n)
      have hR_pr : (p ^ r) • R = 0 := Subtype.ext R.2
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hR_pr)
      exact hmem_ind j R hj
    have : NeZero (addOrderOf Q) := ⟨(addOrderOf_pos Q).ne'⟩
    have hsurj : Function.Surjective (fun n : ZMod (addOrderOf Q) => n.val • Q) := fun R => by
      obtain ⟨z, rfl⟩ := hgen R
      refine ⟨(z : ZMod (addOrderOf Q)), ?_⟩
      change ((z : ZMod (addOrderOf Q)).val : ℤ) • Q = z • Q
      rw [← sub_eq_zero, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg]
      apply addOrderOf_dvd_iff_zsmul_eq_zero.1
      have : ((z : ZMod (addOrderOf Q)).val : ZMod (addOrderOf Q)) = (z : ZMod (addOrderOf Q)) := by
        simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; simp [this])
    have hle : Fintype.card A ≤ addOrderOf Q := by
      calc Fintype.card A ≤ Fintype.card (ZMod (addOrderOf Q)) :=
            Fintype.card_le_of_surjective _ hsurj
        _ = addOrderOf Q := ZMod.card _
    have hge : addOrderOf Q ≤ Fintype.card A := Nat.le_of_dvd Fintype.card_pos addOrderOf_dvd_card
    exact ⟨Q, le_antisymm (hA_card ▸ hge) (hA_card ▸ hle)⟩
  obtain ⟨Q, hQ_ord⟩ := hA_cyc
  have hQ_ne : p ^ (r - 1) • Q.1 ≠ 0 := fun hz => by
    have : addOrderOf Q ∣ p ^ (r - 1) := addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hz)
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) this
    rw [hQ_ord] at hle
    have := Nat.pow_lt_pow_right hp.one_lt (show r - 1 < r by omega)
    omega
  have hQ_p0 : p • (p ^ (r - 1) • Q.1) = 0 := by
    rw [← mul_nsmul, ← pow_succ, show r - 1 + 1 = r by omega, ← hQ_ord]
    exact congrArg Subtype.val (addOrderOf_nsmul_eq_zero Q)
  obtain ⟨c_int, hc_int⟩ := huniq _ hQ_p0
  change c_int • P₀ = p ^ (r - 1) • Q.1 at hc_int
  set c : ℕ := (c_int % (p : ℤ)).toNat
  have hc_lt : c < p := by
    have h1 := Int.emod_lt_of_pos c_int (by exact_mod_cast hp.pos : (0 : ℤ) < p)
    have h2 := Int.emod_nonneg c_int (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
    omega
  have hQ_cP0 : p ^ (r - 1) • Q.1 = c • P₀ := by
    rw [← hc_int]
    have hdiv := Int.emod_add_mul_ediv c_int (p : ℤ)
    rw [← hdiv, add_zsmul, show ((p : ℤ) * (c_int / (p : ℤ))) • P₀ = 0 by
      rw [mul_comm, mul_zsmul, natCast_zsmul, hpP0, zsmul_zero], add_zero]
    have hnn : 0 ≤ c_int % (p : ℤ) := Int.emod_nonneg c_int (by exact_mod_cast hp.ne_zero)
    rw [show (c_int % (p : ℤ)) = (c : ℤ) by omega, natCast_zsmul]
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · exfalso; exact hQ_ne (by rw [hQ_cP0, h0, zero_nsmul])
    · exact hpos
  -- Lift `Q` to `x₀ = ⟨Q, 0⟩` in `G₂ := A.comap ptHom`, proving `(p^r • x₀).val ≠ 0`
  let G₂ : AddSubgroup (GenJacTwo W) := A.comap (GenJacTwo.ptHom (W := W))
  let x₀ : G₂ := ⟨⟨Q.1, 0⟩, Q.2⟩
  set v₀ : F := (p ^ r • x₀.1).val
  have hv₀_eq : v₀ = (c : F) * (p • (⟨P₀, 0⟩ : GenJacTwo W)).val := by
    let d : GenJacTwo W := p ^ (r - 1) • x₀.1 - c • (⟨P₀, 0⟩ : GenJacTwo W)
    have hd_pt : d.pt = 0 := by
      simp only [d, GenJacTwo.pt_sub, GenJacTwo.pt_nsmul, x₀, hQ_cP0, sub_self]
    have hd_eq : d = ⟨0, d.val⟩ := by ext <;> simp [hd_pt]
    have hpd : p • d = 0 := by
      rw [hd_eq, GenJacTwo.nsmul_zero_pt, hchar, zero_mul]; rfl
    have hpr : p ^ r • x₀.1 = c • (p • (⟨P₀, 0⟩ : GenJacTwo W)) := by
      have h1 : p • (p ^ (r - 1) • x₀.1) = p • (c • (⟨P₀, 0⟩ : GenJacTwo W)) :=
        sub_eq_zero.1 (by rw [← smul_sub]; exact hpd)
      rw [show r = (r - 1) + 1 by omega, pow_succ, mul_nsmul, h1]
      rw [← mul_nsmul, mul_comm, mul_nsmul]
    have hpx : p • (⟨P₀, 0⟩ : GenJacTwo W) = ⟨0, (p • (⟨P₀, 0⟩ : GenJacTwo W)).val⟩ := by
      ext
      · simpa using hpP0
      · rfl
    change (p ^ r • x₀.1).val = _
    rw [hpr, hpx, GenJacTwo.nsmul_zero_pt]
  have hv₀_ne : v₀ ≠ 0 := by
    rw [hv₀_eq]
    have hc_ne : (c : F) ≠ 0 := fun h => by
      have hd := (CharP.cast_eq_zero_iff F p c).1 h
      have := Nat.le_of_dvd hc_pos hd
      omega
    exact mul_ne_zero hc_ne hlift
  have hpr_x0 : p ^ r • x₀.1 = ⟨0, v₀⟩ := by
    ext
    · change (p ^ r • x₀.1).pt = 0
      rw [GenJacTwo.pt_nsmul]; exact Q.2
    · rfl
  have hpr1_x0 : p ^ (r + 1) • x₀.1 = 0 := by
    rw [pow_succ, mul_nsmul, hpr_x0, GenJacTwo.nsmul_zero_pt, hchar, zero_mul]
    rfl
  -- Pick a complement `V'` of `span {v₀}` inside `F` (as a `ZMod p`-vector space)
  let L₁ : Submodule (ZMod p) F := Submodule.span (ZMod p) {v₀}
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl L₁
  have hL1_dim : Module.finrank (ZMod p) L₁ = 1 := finrank_span_singleton hv₀_ne
  have hV'_dim : Module.finrank (ZMod p) V' = m - 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq L₁ V'
    rw [hV'.sup_eq_top, hV'.inf_eq_bot, finrank_top, finrank_bot, hL1_dim, hfinrank] at this
    omega
  let eV : (Fin (m - 1) → ZMod p) ≃ₗ[ZMod p] V' :=
    (Module.finBasisOfFinrankEq (ZMod p) V' hV'_dim).equivFun.symm
  -- Build the isomorphism `ZMod (p^(r+1)) × (Fin (m-1) → ZMod p) ≃+ G₂`
  let φ : ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p) →+ G₂ :=
    { toFun := fun q => q.1.val • x₀ + ⟨⟨0, (eV q.2).1⟩, A.zero_mem⟩
      map_zero' := by apply Subtype.ext; ext <;> simp
      map_add' := fun q₁ q₂ => by
        have h1 : (q₁.1 + q₂.1).val • x₀ = q₁.1.val • x₀ + q₂.1.val • x₀ := by
          rw [ZMod.val_add, ← add_nsmul]
          have hmod := Nat.div_add_mod (q₁.1.val + q₂.1.val) (p ^ (r + 1))
          have hz : p ^ (r + 1) • x₀ = 0 := Subtype.ext hpr1_x0
          conv_rhs => rw [← hmod, add_nsmul, mul_nsmul, hz, nsmul_zero, zero_add]
        have h2 : (⟨⟨0, (eV (q₁.2 + q₂.2)).1⟩, A.zero_mem⟩ : G₂) =
            ⟨⟨0, (eV q₁.2).1⟩, A.zero_mem⟩ + ⟨⟨0, (eV q₂.2).1⟩, A.zero_mem⟩ := by
          apply Subtype.ext; ext <;> simp [map_add]
        rw [Prod.fst_add, Prod.snd_add, h1, h2]
        abel }
  have hker : ∀ q, φ q = 0 → q = 0 := fun q hq => by
    have hpt : q.1.val • Q.1 = 0 := by
      have := congrArg (fun x : G₂ => x.1.pt) hq
      simpa [φ, x₀] using this
    obtain ⟨t, ht⟩ := hQ_ord ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hpt)
    have ht_lt : t < p := by
      have hlt := ZMod.val_lt q.1
      rw [ht, pow_succ] at hlt
      exact (Nat.mul_lt_mul_left (pow_pos hp.pos r)).1 hlt
    have hval0 : (t : F) * v₀ + (eV q.2).1 = 0 := by
      have hv := congrArg (fun x : G₂ => x.1.val) hq
      change (q.1.val • x₀.1 + ⟨0, (eV q.2).1⟩).val = 0 at hv
      rw [ht, mul_nsmul, hpr_x0, GenJacTwo.nsmul_zero_pt] at hv
      simpa [GenJacTwo.val_add] using hv
    have hmem_L1 : (t : F) * v₀ ∈ L₁ := by
      have : (t : F) * v₀ = (t : ZMod p) • v₀ := by
        change (t : F) * v₀ = (ZMod.castHom (dvd_refl p) F (t : ZMod p)) * v₀
        simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hmem_V' : (t : F) * v₀ ∈ V' := by
      have : (t : F) * v₀ = -(eV q.2).1 := eq_neg_of_add_eq_zero_left hval0
      rw [this]; exact V'.neg_mem (eV q.2).2
    have hbot : (t : F) * v₀ = 0 := by
      have : (t : F) * v₀ ∈ L₁ ⊓ V' := ⟨hmem_L1, hmem_V'⟩
      rwa [hV'.inf_eq_bot, Submodule.mem_bot] at this
    have ht_cast0 : (t : F) = 0 := (mul_eq_zero.1 hbot).resolve_right hv₀_ne
    have ht0 : t = 0 := by
      have hd := (CharP.cast_eq_zero_iff F p t).1 ht_cast0
      exact Nat.eq_zero_of_dvd_of_lt hd ht_lt
    have hq1 : q.1 = 0 := (ZMod.val_eq_zero _).1 (by rw [ht, ht0, mul_zero])
    have hev0 : (eV q.2).1 = 0 := by simpa [ht0] using hval0
    have hq2 : q.2 = 0 := eV.injective (Subtype.ext (hev0.trans (by simp)))
    exact Prod.ext hq1 hq2
  have hG2_card : Fintype.card G₂ = p ^ (r + 1) * p ^ (m - 1) := by
    have eG2 : G₂ ≃ A × F :=
      { toFun := fun x => (⟨x.1.pt, x.2⟩, x.1.val)
        invFun := fun q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eG2, Fintype.card_prod, hA_card, hFcard, ← pow_add, ← pow_add]
    congr 1; omega
  have hdom_card : Fintype.card (ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)) =
      Fintype.card G₂ := by
    rw [hG2_card, Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have eG2 : G₂ ≃+ ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p) :=
    (AddEquiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).2
        ⟨(injective_iff_map_eq_zero φ).2 hker, hdom_card⟩)).symm
  let eSplit := GenJacTwo.addEquivSubgroupProd W hdisj hsup hB_ne
  exact ⟨B, by rwa [Nat.card_eq_fintype_card], hr_pos,
    ⟨eSplit.trans (AddEquiv.prodCongr (AddEquiv.refl B) eG2)⟩⟩

/-- **Non-split `p`-Sylow elliptic Sidon set (all primes `p`).** Under the hypotheses of
`genJacTwo_addEquiv_of_unique_p_torsion`, the group
`B_M × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)` contains a Babai–Sós Sidon set `S` with
`p ^ r * M - 1 ≤ 2 · |S|`. -/
theorem exists_isBabaiSosSidon_of_unique_p_torsion {p m r M : ℕ} (hp : p.Prime) [CharP F p]
    [Fintype F] [Fintype W.Point] [DecidableEq W.Point]
    (hFcard : Fintype.card F = p ^ m) (hcard : Fintype.card W.Point = p ^ r * M)
    (hndvd : ¬ p ∣ M) {P₀ : W.Point} (hP0_ne : P₀ ≠ 0) (hpP0 : p • P₀ = 0)
    (huniq : ∀ P : W.Point, p • P = 0 → P ∈ AddSubgroup.zmultiples P₀)
    (hlift : (p • (⟨P₀, 0⟩ : GenJacTwo W)).val ≠ 0) :
    ∃ (B : AddSubgroup W.Point)
      (S : Finset (B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p))),
      Nat.card B = M ∧ 1 ≤ r ∧ S.IsBabaiSosSidon ∧ p ^ r * M - 1 ≤ 2 * #S := by
  obtain ⟨B, hB, hr, ⟨e⟩⟩ :=
    genJacTwo_addEquiv_of_unique_p_torsion W hp hFcard hcard hndvd hP0_ne hpP0 huniq hlift
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_genJacTwo W
  refine ⟨B, S.image e, hB, hr, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, ← hcard]
  exact hScard

/-- **Every ordinary elliptic curve `y² + a₁ x y = x³ + a₂ x² + a₆` (`a₁ ≠ 0`, `a₆ ≠ 0`) over a
finite field `𝔽_{2^m}` produces a non-split generalised Jacobian
`GenJacTwo W ≃+ B_M × ℤ/2^(r+1) × (ℤ/2)^(m-1)`** where `|W.Point| = 2 ^ r * M` (`r ≥ 1`, `M` odd)
and `|B_M| = M`. -/
theorem char2_ordinary_genJacTwo_addEquiv [CharP F 2] [Fintype F] [Fintype W.Point]
    [DecidableEq W.Point] {m r M : ℕ} (hFcard : Fintype.card F = 2 ^ m)
    (ha₁ : W.a₁ ≠ 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ ≠ 0)
    (hcard : Fintype.card W.Point = 2 ^ r * M) (hM : Odd M) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      Nonempty (GenJacTwo W ≃+ B × ZMod (2 ^ (r + 1)) × (Fin (m - 1) → ZMod 2)) := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsq_inj : Function.Injective (fun y : F => y ^ 2) := fun a b hab => by
    have : (a - b) ^ 2 = 0 := by linear_combination hab + b * (b - a) * hchar
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 this)
  obtain ⟨y₀, hy₀⟩ := (Finite.injective_iff_surjective.1 hsq_inj) W.a₆
  obtain ⟨hns, hP0_ne, h2P0, huniq, h2lift⟩ :=
    char2_ordinary_two_torsion W ha₁ ha₃ ha₄ ha₆ hy₀
  have hndvd : ¬ 2 ∣ M := fun ⟨k, hk⟩ => by obtain ⟨j, hj⟩ := hM; omega
  have huniq' : ∀ P : W.Point, 2 • P = 0 → P ∈ AddSubgroup.zmultiples (Point.some 0 y₀ hns) :=
    fun P h2P => by
      rcases huniq P h2P with rfl | rfl
      · exact AddSubgroup.zero_mem _
      · exact AddSubgroup.mem_zmultiples _
  have hlift : (2 • (⟨Point.some 0 y₀ hns, 0⟩ : GenJacTwo W)).val ≠ 0 := by
    rw [h2lift]; exact neg_ne_zero.2 ha₁
  exact genJacTwo_addEquiv_of_unique_p_torsion W Nat.prime_two hFcard hcard hndvd
    hP0_ne h2P0 huniq' hlift

/-- **Ordinary characteristic-2 elliptic Sidon set.** Over any finite field `𝔽_{2^m}`, every
ordinary Weierstrass curve `y² + a₁ x y = x³ + a₂ x² + a₆` (`a₁ ≠ 0`, `a₆ ≠ 0`) with
`|W.Point| = 2 ^ r * M` (`M` odd) yields a Babai–Sós Sidon set `S` of size `2 ^ r * M - 1 ≤ 2 · |S|`
in `B_M × ℤ/2^(r+1) × (ℤ/2)^(m-1)` (where `B_M ≤ W.Point` has odd order `M`). -/
theorem exists_isBabaiSosSidon_char2_ordinary [CharP F 2] [Fintype F] [Fintype W.Point]
    [DecidableEq W.Point] {m r M : ℕ} (hFcard : Fintype.card F = 2 ^ m)
    (ha₁ : W.a₁ ≠ 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ ≠ 0)
    (hcard : Fintype.card W.Point = 2 ^ r * M) (hM : Odd M) :
    ∃ (B : AddSubgroup W.Point)
      (S : Finset (B × ZMod (2 ^ (r + 1)) × (Fin (m - 1) → ZMod 2))),
      Nat.card B = M ∧ 1 ≤ r ∧ S.IsBabaiSosSidon ∧ 2 ^ r * M - 1 ≤ 2 * #S := by
  obtain ⟨B, hB, hr, ⟨e⟩⟩ :=
    char2_ordinary_genJacTwo_addEquiv W hFcard ha₁ ha₃ ha₄ ha₆ hcard hM
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_genJacTwo W
  refine ⟨B, S.image e, hB, hr, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, ← hcard]
  exact hScard

end Char2Ordinary

section Char3Ordinary

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

/-- Helper: in characteristic `3`, for any affine 3-torsion point `P = (x, y)` on `W`,
the tangent slope `λ = W.slope x x y y` satisfies `(λ - W.a₁) ^ 2 = W.b₂`,
`((3 • ⟨P, 0⟩ : GenJacTwo W).val) = λ - W.a₁`, and the intercept `c = y - λ * x` satisfies
`(λ - W.a₁) * c = W.a₃ * λ - W.a₄` and `x ^ 3 = c ^ 2 + W.a₃ * c - W.a₆`. -/
private theorem char3_three_torsion_invariants [CharP F 3] {x y : F} (hns : W.Nonsingular x y)
    (h3P : 3 • (Point.some x y hns : W.Point) = 0) :
    let lam := W.slope x x y y
    let c := y - lam * x
    y ≠ W.negY x y ∧
    (lam - W.a₁) ^ 2 = W.b₂ ∧
    (lam - W.a₁) * c = W.a₃ * lam - W.a₄ ∧
    x ^ 3 = c ^ 2 + W.a₃ * c - W.a₆ ∧
    (3 • (⟨Point.some x y hns, 0⟩ : GenJacTwo W)).val = lam - W.a₁ := by
  have hchar : (3 : F) = 0 := CharP.cast_eq_zero F 3
  set P : W.Point := Point.some x y hns
  have h2P_eq_neg : P + P = -P := eq_neg_of_add_eq_zero_left (by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at h3P
    exact h3P)
  have hy_ne : y ≠ W.negY x y := fun hy => by
    have h2P0 : P + P = 0 := Point.add_of_Y_eq rfl hy
    rw [h2P0] at h2P_eq_neg
    have hP0 : P = 0 := neg_eq_zero.1 h2P_eq_neg.symm
    exact absurd hP0 (by simp [P])
  have hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := fun h0 => hy_ne (by
    simp only [negY]; linear_combination h0)
  set lam := W.slope x x y y
  have hslope_def : lam =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) := by
    rw [show lam = W.slope x x y y from rfl, slope_of_Y_ne rfl (by simpa [negY] using hy_ne)]
    congr 1; simp only [negY]; ring
  set c := y - lam * x
  have hlam : lam * (2 * y + W.a₁ * x + W.a₃) = 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hslope_def, div_mul_cancel₀ _ hden]
    linear_combination x ^ 2 * hchar
  have hneg_ns : W.Nonsingular x (W.negY x y) := (nonsingular_neg x y).2 hns
  have h2P_some : P + P = Point.some (W.addX x x lam) (W.addY x x y lam)
      (W.nonsingular_add hns hns (fun ⟨_, hy'⟩ => hy_ne hy')) :=
    Point.add_self_of_Y_ne hy_ne
  have haddX_eq : W.addX x x lam = x := by
    have hneg_some : -P = Point.some x (W.negY x y) hneg_ns := rfl
    rw [h2P_some, hneg_some] at h2P_eq_neg
    exact (Point.some.inj h2P_eq_neg).1
  have hlam2 : lam ^ 2 + W.a₁ * lam - W.a₂ = 0 := by
    simp only [addX] at haddX_eq
    linear_combination haddX_eq + x * hchar
  have hsq : (lam - W.a₁) ^ 2 = W.b₂ := by
    rw [b₂]
    linear_combination hlam2 - (W.a₁ * lam + W.a₂) * hchar
  have hc_eq : (lam - W.a₁) * c = W.a₃ * lam - W.a₄ := by
    have hy_eq : y = lam * x + c := by ring
    rw [hy_eq] at hlam
    linear_combination -hlam + 2 * x * hlam2 + (lam * c) * hchar
  have hx3 : x ^ 3 = c ^ 2 + W.a₃ * c - W.a₆ := by
    have hPe := (WeierstrassCurve.Affine.equation_iff x y).1 hns.left
    have hc_eq' : (lam - W.a₁) * (y - lam * x) = W.a₃ * lam - W.a₄ := hc_eq
    change x ^ 3 = (y - lam * x) ^ 2 + W.a₃ * (y - lam * x) - W.a₆
    linear_combination -hPe + x ^ 2 * hlam2 - x * hc_eq' + (x * lam * (y - lam * x)) * hchar
  have hval : (3 • (⟨P, 0⟩ : GenJacTwo W)).val = lam - W.a₁ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul,
      GenJacTwo.val_add, GenJacTwo.val_add]
    have hps1 : pointSlope W P P = lam := by
      rw [pointSlope, ite_eq_right (fun ⟨_, hy'⟩ => hy_ne hy')]
    have hps2 : pointSlope W (P + P) P = -W.a₁ := by
      rw [h2P_eq_neg]
      have hneg_some : -P = Point.some x (W.negY x y) hneg_ns := rfl
      rw [hneg_some, pointSlope, ite_eq_left ⟨rfl, rfl⟩]
    rw [show (⟨P, 0⟩ + ⟨P, 0⟩ : GenJacTwo W).pt = P + P from rfl, hps1, hps2]
    ring
  exact ⟨hy_ne, hsq, hc_eq, hx3, hval⟩

/-- **Characteristic-3 ordinary 3-torsion and lift.** Over any field `F` of characteristic `3`,
if `W` is an ordinary Weierstrass curve (`W.b₂ ≠ 0`) and `P₀ ≠ 0` is a 3-torsion point, then
`W.Point[3] = {0, P₀, -P₀}` (cyclic of order `3`) and `((3 • ⟨P₀, 0⟩).val) ^ 2 = W.b₂ ≠ 0`. -/
theorem char3_ordinary_three_torsion [CharP F 3] (hb₂ : W.b₂ ≠ 0)
    {P₀ : W.Point} (hP0_ne : P₀ ≠ 0) (h3P0 : 3 • P₀ = 0) :
    (∀ P : W.Point, 3 • P = 0 → P ∈ AddSubgroup.zmultiples P₀) ∧
    ((3 • (⟨P₀, 0⟩ : GenJacTwo W)).val) ^ 2 = W.b₂ ∧
    (3 • (⟨P₀, 0⟩ : GenJacTwo W)).val ≠ 0 := by
  have hchar : (3 : F) = 0 := CharP.cast_eq_zero F 3
  rcases P₀ with _ | ⟨x₀, y₀, hns₀⟩
  · exact absurd rfl hP0_ne
  obtain ⟨hy₀_ne, hsq₀, hc₀, hx₀3, hval₀⟩ := char3_three_torsion_invariants W hns₀ h3P0
  set lam₀ := W.slope x₀ x₀ y₀ y₀
  have hlam₀_ne : lam₀ - W.a₁ ≠ 0 := fun h => hb₂ (by rw [← hsq₀, h]; simp)
  have hneg_slope : W.slope x₀ x₀ (W.negY x₀ y₀) (W.negY x₀ y₀) - W.a₁ = -(lam₀ - W.a₁) := by
    have hden₀ : 2 * y₀ + W.a₁ * x₀ + W.a₃ ≠ 0 := fun h0 => hy₀_ne (by
      simp only [negY]; linear_combination h0)
    have hden_neg : 2 * W.negY x₀ y₀ + W.a₁ * x₀ + W.a₃ = -(2 * y₀ + W.a₁ * x₀ + W.a₃) := by
      simp only [negY]; ring
    have hny_ne : W.negY x₀ y₀ ≠ W.negY x₀ (W.negY x₀ y₀) := by
      simp only [negY]
      intro h
      exact hy₀_ne (by simp only [negY]; linear_combination -h)
    have hs1 : lam₀ = (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) /
        (2 * y₀ + W.a₁ * x₀ + W.a₃) := by
      rw [show lam₀ = W.slope x₀ x₀ y₀ y₀ from rfl, slope_of_Y_ne rfl (by simpa [negY] using hy₀_ne)]
      congr 1; simp only [negY]; ring
    have hs2 : W.slope x₀ x₀ (W.negY x₀ y₀) (W.negY x₀ y₀) =
        (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * W.negY x₀ y₀) /
        (2 * W.negY x₀ y₀ + W.a₁ * x₀ + W.a₃) := by
      rw [slope_of_Y_ne rfl (by simpa [negY] using hny_ne)]
      congr 1; simp only [negY]; ring
    have hsum : lam₀ + W.slope x₀ x₀ (W.negY x₀ y₀) (W.negY x₀ y₀) = -W.a₁ := by
      rw [hs1, hs2, hden_neg, div_neg]
      rw [← sub_eq_add_neg, ← sub_div]
      have hnum : (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) -
          (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * W.negY x₀ y₀) =
          -W.a₁ * (2 * y₀ + W.a₁ * x₀ + W.a₃) := by
        simp only [negY]; ring
      rw [hnum, mul_div_cancel_right₀ _ hden₀]
    linear_combination hsum - W.a₁ * hchar
  have heq_of_slope : ∀ {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂),
      3 • (Point.some x₁ y₁ h₁ : W.Point) = 0 →
      3 • (Point.some x₂ y₂ h₂ : W.Point) = 0 →
      W.slope x₁ x₁ y₁ y₁ = W.slope x₂ x₂ y₂ y₂ →
      Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ h31 h32 hseq
    obtain ⟨_, hsq₁, hc₁, hx₁3, _⟩ := char3_three_torsion_invariants W h₁ h31
    obtain ⟨_, _, hc₂, hx₂3, _⟩ := char3_three_torsion_invariants W h₂ h32
    set l₁ := W.slope x₁ x₁ y₁ y₁
    set l₂ := W.slope x₂ x₂ y₂ y₂
    have hlam₁_ne : l₁ - W.a₁ ≠ 0 := fun h => hb₂ (by rw [← hsq₁, h]; simp)
    have hc_eq : y₁ - l₁ * x₁ = y₂ - l₂ * x₂ := by
      apply mul_left_cancel₀ hlam₁_ne
      calc (l₁ - W.a₁) * (y₁ - l₁ * x₁) = W.a₃ * l₁ - W.a₄ := hc₁
        _ = W.a₃ * l₂ - W.a₄ := by rw [hseq]
        _ = (l₂ - W.a₁) * (y₂ - l₂ * x₂) := hc₂.symm
        _ = (l₁ - W.a₁) * (y₂ - l₂ * x₂) := by rw [hseq]
    have hx3_eq : x₁ ^ 3 = x₂ ^ 3 := by rw [hx₁3, hc_eq, hx₂3]
    have hx_eq : x₁ = x₂ := by
      have : (x₁ - x₂) ^ 3 = 0 := by
        linear_combination hx3_eq + (x₁ * x₂ ^ 2 - x₁ ^ 2 * x₂) * hchar
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
    have hy_eq : y₁ = y₂ := by
      rw [hx_eq, hseq] at hc_eq
      linear_combination hc_eq
    subst hx_eq; subst hy_eq; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro P h3P
    rcases P with _ | ⟨x, y, hns⟩
    · exact AddSubgroup.zero_mem _
    · obtain ⟨_, hsq, _, _, _⟩ := char3_three_torsion_invariants W hns h3P
      have hdiff : (W.slope x x y y - W.a₁) ^ 2 = (lam₀ - W.a₁) ^ 2 := by rw [hsq, hsq₀]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdiff with hpos | hneg
      · have hseq : W.slope x x y y = lam₀ := by linear_combination hpos
        have hEq := heq_of_slope hns hns₀ h3P h3P0 hseq
        rw [hEq]; exact AddSubgroup.mem_zmultiples _
      · have hseq : W.slope x x y y = W.slope x₀ x₀ (W.negY x₀ y₀) (W.negY x₀ y₀) := by
          linear_combination hneg - hneg_slope
        have h3neg : 3 • (-Point.some x₀ y₀ hns₀ : W.Point) = 0 := by
          rw [smul_neg, h3P0, neg_zero]
        have hEq := heq_of_slope hns ((nonsingular_neg x₀ y₀).2 hns₀) h3P h3neg hseq
        have hEq' : Point.some x y hns = -(Point.some x₀ y₀ hns₀ : W.Point) := hEq
        rw [hEq']
        exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples _)
  · rw [hval₀, hsq₀]
  · intro hz; exact hb₂ (by rw [← hsq₀, ← hval₀, hz]; simp)

/-- **Every ordinary characteristic-3 elliptic curve (`W.b₂ ≠ 0`) over `𝔽_{3^m}` with
`3 ∣ |W.Point|` produces a non-split generalised Jacobian
`GenJacTwo W ≃+ B_M × ℤ/3^(r+1) × (ℤ/3)^(m-1)`** where `|W.Point| = 3 ^ r * M` (`1 ≤ r`,
`¬ 3 ∣ M`) and `|B_M| = M`. -/
theorem char3_ordinary_genJacTwo_addEquiv [CharP F 3] [Fintype F] [Fintype W.Point]
    [DecidableEq W.Point] {m r M : ℕ} (hFcard : Fintype.card F = 3 ^ m)
    (hb₂ : W.b₂ ≠ 0) (hcard : Fintype.card W.Point = 3 ^ r * M) (hr : 1 ≤ r)
    (hndvd : ¬ 3 ∣ M) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      Nonempty (GenJacTwo W ≃+ B × ZMod (3 ^ (r + 1)) × (Fin (m - 1) → ZMod 3)) := by
  have hdvd3 : 3 ∣ Fintype.card W.Point := by
    rw [hcard]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) M
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P₀, hP0_ord⟩ := exists_prime_addOrderOf_dvd_card (G := W.Point) 3 hdvd3
  have hP0_ne : P₀ ≠ 0 := fun h => by rw [h, addOrderOf_zero] at hP0_ord; norm_num at hP0_ord
  have h3P0 : 3 • P₀ = 0 := by rw [← hP0_ord]; exact addOrderOf_nsmul_eq_zero P₀
  obtain ⟨huniq, -, hlift⟩ := char3_ordinary_three_torsion W hb₂ hP0_ne h3P0
  exact genJacTwo_addEquiv_of_unique_p_torsion W (by decide : Nat.Prime 3) hFcard hcard hndvd
    hP0_ne h3P0 huniq hlift

/-- **Ordinary characteristic-3 elliptic Sidon set.** Over any finite field `𝔽_{3^m}`, every
ordinary Weierstrass curve (`W.b₂ ≠ 0`) with `|W.Point| = 3 ^ r * M` (`1 ≤ r`, `¬ 3 ∣ M`) yields
a Babai–Sós Sidon set `S` of size `3 ^ r * M - 1 ≤ 2 · |S|` in
`B_M × ℤ/3^(r+1) × (ℤ/3)^(m-1)` (where `B_M ≤ W.Point` has order `M`). -/
theorem exists_isBabaiSosSidon_char3_ordinary [CharP F 3] [Fintype F] [Fintype W.Point]
    [DecidableEq W.Point] {m r M : ℕ} (hFcard : Fintype.card F = 3 ^ m)
    (hb₂ : W.b₂ ≠ 0) (hcard : Fintype.card W.Point = 3 ^ r * M) (hr : 1 ≤ r)
    (hndvd : ¬ 3 ∣ M) :
    ∃ (B : AddSubgroup W.Point)
      (S : Finset (B × ZMod (3 ^ (r + 1)) × (Fin (m - 1) → ZMod 3))),
      Nat.card B = M ∧ 1 ≤ r ∧ S.IsBabaiSosSidon ∧ 3 ^ r * M - 1 ≤ 2 * #S := by
  obtain ⟨B, hB, hr', ⟨e⟩⟩ := char3_ordinary_genJacTwo_addEquiv W hFcard hb₂ hcard hr hndvd
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_genJacTwo W
  refine ⟨B, S.image e, hB, hr', hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, ← hcard]
  exact hScard

end Char3Ordinary

end WeierstrassCurve.Affine
