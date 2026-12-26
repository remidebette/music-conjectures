module

public import MusicConjectures.Chords.SidonGenusTwoCore

/-!
# Sidon sets in Jacobians of arbitrary smooth characteristic-2 genus-2 curves `y² + h(x) y = f(x)`

Thin specialisation of `SidonGenusTwoCore.lean` (`QuadraticAlgebra F[X] f b`) to `b = h` over a
field `F` of characteristic `2`. Since `2 = 0`, `y² - h(x) y = f(x)` is identical to
`y² + h(x) y = f(x)`. Supplies:

1. `isIntegrallyClosed` and `isDedekindDomain` under `h ≠ 0`, `deg h ≤ 2`, `deg f = 5`,
   `IsCoprime h (h'² f + f'²)`.
2. `exists_isBabaiSosSidon_classGroup` and `finite_and_natCard_classGroup_le` (`≤ 4 q²`).
3. Rational `2`-torsion (`orderOf_pointIdeal_eq_two`) and Klein four-group
   (`exists_klein_four_subgroup`).
4. The unconditional 2-parameter ordinary family `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`
   over every `𝔽_{2^m}` with `m` odd (`2 * |S| = |F| + 2`).

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878), Theorem 1 p. 1: the image
  of a curve of genus at least 2 in its Jacobian is a Sidon set, and a symmetric Sidon set when the
  curve is hyperelliptic.
-/

@[expose] public section

open Polynomial Finset
open scoped nonZeroDivisors

namespace SidonGenusTwoChar2Gen

noncomputable section

variable {F : Type*} [Field F]

/-- Coordinate ring `F[X][Y] / (Y² + h(X) Y - f(X))` as `QuadraticAlgebra F[X] f h`. -/
abbrev HypRing (h f : F[X]) : Type _ := SidonGenusTwoCore.HypRing f h

namespace HypRing

variable {h f : F[X]}

abbrev pointIdeal (x y : F) : Ideal (HypRing h f) :=
  SidonGenusTwoCore.HypRing.pointIdeal (f := f) (b := h) x y

private lemma poly_two_eq_zero (h2 : (2 : F) = 0) : (2 : F[X]) = 0 := by
  rw [← map_ofNat C 2, h2, map_zero]

private lemma field_add_self (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  calc x + x = (2 : F) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma isSmooth_of_isCoprime (h2 : (2 : F) = 0)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    SidonGenusTwoCore.IsSmooth f h := by
  intro x y hpt hram hder0
  have hhx : h.eval x = 0 := by linear_combination -hram + y * h2
  have hy2 : y ^ 2 = f.eval x := by rw [hhx, zero_mul, zero_add] at hpt; exact hpt
  have hsq : h.derivative.eval x ^ 2 * f.eval x + f.derivative.eval x ^ 2 = 0 := by
    rw [← hy2]
    linear_combination (f.derivative.eval x - h.derivative.eval x * y) * hder0 +
      (h.derivative.eval x * y) ^ 2 * h2
  obtain ⟨u, v, huv⟩ := hsm
  have hev := congrArg (eval x) huv
  simp only [eval_add, eval_mul, eval_pow, eval_one, hhx, hsq, mul_zero, add_zero] at hev
  exact zero_ne_one hev

lemma isDomain_of_deg (_h2 : (2 : F) = 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5) :
    IsDomain (HypRing h f) :=
  SidonGenusTwoCore.HypRing.isDomain_of_deg hh hf

/-- Key smoothness lemma in `F[X]` (`char F = 2`): if `IsCoprime h (h'² f + f'²)`, then
`d ∣ h * s` and `d² ∣ r² + h r s + f s²` force `d ∣ r` and `d ∣ s`. -/
private lemma dvd_of_dvd_mul_of_sq_dvd_norm (h2 : (2 : F) = 0)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {d r s : F[X]} (hd_ne : d ≠ 0)
    (hd_hs : d ∣ h * s)
    (hd2_n : d ^ 2 ∣ r ^ 2 + h * r * s + f * s ^ 2) :
    d ∣ r ∧ d ∣ s := by
  have hp2 := poly_two_eq_zero h2
  suffices hmain : ∀ (k : ℕ) (d r s : F[X]), d.natDegree ≤ k → d ≠ 0 →
      d ∣ h * s → d ^ 2 ∣ r ^ 2 + h * r * s + f * s ^ 2 → d ∣ r ∧ d ∣ s from
    hmain d.natDegree d r s le_rfl hd_ne hd_hs hd2_n
  intro k
  induction k with
  | zero =>
    intro d r s hle hd0 _ _
    have hu : IsUnit d := isUnit_iff_degree_eq_zero.2 (by
      rw [degree_eq_natDegree hd0]; exact_mod_cast (show d.natDegree = 0 by omega))
    exact ⟨hu.dvd, hu.dvd⟩
  | succ k ih =>
    intro d r s hle hd0 hd_hs hd2_n
    by_cases hu : IsUnit d
    · exact ⟨hu.dvd, hu.dvd⟩
    · obtain ⟨p, hpi, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra h0
        exact hpi.not_isUnit (isUnit_iff_degree_eq_zero.2 (by
          rw [degree_eq_natDegree hpi.ne_zero]; exact_mod_cast (show p.natDegree = 0 by omega)))
      by_cases hps : p ∣ s
      · have hpr2 : p ∣ r ^ 2 := by
          have hp_n : p ∣ r ^ 2 + h * r * s + f * s ^ 2 :=
            dvd_trans (dvd_trans hpd (dvd_pow_self d (by decide))) hd2_n
          have h1 : p ∣ h * r * s := dvd_mul_of_dvd_right hps _
          have h2' : p ∣ f * s ^ 2 := dvd_mul_of_dvd_right (dvd_trans hps (dvd_pow_self s (by decide))) _
          have : r ^ 2 = (r ^ 2 + h * r * s + f * s ^ 2) - h * r * s - f * s ^ 2 := by ring
          rw [this]; exact dvd_sub (dvd_sub hp_n h1) h2'
        have hpr : p ∣ r := hp_prime.dvd_of_dvd_pow hpr2
        obtain ⟨d', hd'⟩ := hpd
        obtain ⟨r', hr'⟩ := hpr
        obtain ⟨s', hs'⟩ := hps
        have hd'_ne : d' ≠ 0 := fun h0 => hd0 (by rw [hd', h0, mul_zero])
        have hd'_deg : d'.natDegree ≤ k := by
          have hm : d.natDegree = p.natDegree + d'.natDegree := by
            rw [hd', natDegree_mul hpi.ne_zero hd'_ne]
          omega
        have hd'_hs : d' ∣ h * s' := by
          rw [hd', hs', show h * (p * s') = p * (h * s') by ring] at hd_hs
          exact (mul_dvd_mul_iff_left hpi.ne_zero).1 hd_hs
        have hd'_n : d' ^ 2 ∣ r' ^ 2 + h * r' * s' + f * s' ^ 2 := by
          rw [hd', hr', hs', mul_pow,
            show (p * r') ^ 2 + h * (p * r') * (p * s') + f * (p * s') ^ 2 =
              p ^ 2 * (r' ^ 2 + h * r' * s' + f * s' ^ 2) by ring] at hd2_n
          exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hpi.ne_zero)).1 hd2_n
        obtain ⟨hrd, hsd⟩ := ih d' r' s' hd'_deg hd'_ne hd'_hs hd'_n
        exact ⟨by rw [hd', hr']; exact mul_dvd_mul_left p hrd,
               by rw [hd', hs']; exact mul_dvd_mul_left p hsd⟩
      · exfalso
        have hph : p ∣ h := (hp_prime.dvd_or_dvd (dvd_trans hpd hd_hs)).resolve_right hps
        have hp2_n : p ^ 2 ∣ r ^ 2 + h * r * s + f * s ^ 2 :=
          dvd_trans (pow_dvd_pow_of_dvd hpd 2) hd2_n
        obtain ⟨q, hq⟩ := hp2_n
        have hkill : p ∣ s * (h.derivative * r + f.derivative * s) := by
          have hlhs_d : (r ^ 2 + h * r * s + f * s ^ 2).derivative =
              s * (h.derivative * r + f.derivative * s) + h * (r * s).derivative := by
            simp only [derivative_add, derivative_mul, derivative_pow, Nat.cast_ofNat,
              Nat.add_one_sub_one, pow_one, map_ofNat]
            linear_combination (r * r.derivative + f * s * s.derivative) * hp2
          have hrhs_d : (p ^ 2 * q).derivative = p ^ 2 * q.derivative := by
            simp only [derivative_mul, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
              pow_one, map_ofNat]
            linear_combination p * p.derivative * q * hp2
          have hder' := congrArg Polynomial.derivative hq
          rw [hlhs_d, hrhs_d] at hder'
          have h1 : p ∣ p ^ 2 * q.derivative := dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _
          have h2' : p ∣ h * (r * s).derivative := dvd_mul_of_dvd_left hph _
          have : s * (h.derivative * r + f.derivative * s) =
              p ^ 2 * q.derivative - h * (r * s).derivative := by linear_combination hder'
          rw [this]; exact dvd_sub h1 h2'
        have hp_lin : p ∣ h.derivative * r + f.derivative * s :=
          (hp_prime.dvd_or_dvd hkill).resolve_left hps
        have hp_rf : p ∣ r ^ 2 + f * s ^ 2 := by
          have hp_n : p ∣ r ^ 2 + h * r * s + f * s ^ 2 := by
            rw [hq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _
          have : r ^ 2 + f * s ^ 2 = (r ^ 2 + h * r * s + f * s ^ 2) - h * r * s := by ring
          rw [this]; exact dvd_sub hp_n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hph r) s)
        have hp_sm : p ∣ (h.derivative ^ 2 * f + f.derivative ^ 2) * s ^ 2 := by
          have hcomb : (h.derivative ^ 2 * f + f.derivative ^ 2) * s ^ 2 =
              h.derivative ^ 2 * (r ^ 2 + f * s ^ 2) + (h.derivative * r + f.derivative * s) ^ 2 := by
            linear_combination -(h.derivative ^ 2 * r ^ 2 + h.derivative * r * f.derivative * s) * hp2
          rw [hcomb]
          exact dvd_add (dvd_mul_of_dvd_right hp_rf _) (dvd_trans hp_lin (dvd_pow_self _ (by decide)))
        have hp_sm' : p ∣ h.derivative ^ 2 * f + f.derivative ^ 2 :=
          (hp_prime.dvd_or_dvd hp_sm).resolve_right (fun h0 => hps (hp_prime.dvd_of_dvd_pow h0))
        obtain ⟨u, v, huv⟩ := hsm
        exact hpi.not_isUnit (isUnit_of_dvd_one (by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hph u) (dvd_mul_of_dvd_right hp_sm' v)))

/-- `HypRing h f` is integrally closed in its fraction field for every smooth characteristic-2
genus-2 curve `y² + h(x) y = f(x)`. -/
theorem isIntegrallyClosed (h2 : (2 : F) = 0) (_hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    IsIntegrallyClosed (HypRing h f) := by
  have hp2 := poly_two_eq_zero h2
  refine SidonGenusTwoCore.HypRing.isIntegrallyClosed_of_dvd hh hf ?_
  intro d r s hd_ne hd_tr hd2_n
  have hd_hs : d ∣ h * s := by
    rwa [show h * s = 2 * r + h * s by rw [hp2, zero_mul, zero_add]]
  have hd2_n' : d ^ 2 ∣ r ^ 2 + h * r * s + f * s ^ 2 := by
    have : r ^ 2 + h * r * s + f * s ^ 2 = (r ^ 2 + h * r * s - f * s ^ 2) + 2 * (f * s ^ 2) := by
      ring
    rw [this, hp2, zero_mul, add_zero]; exact hd2_n
  exact dvd_of_dvd_mul_of_sq_dvd_norm h2 hsm hd_ne hd_hs hd2_n'

/-- `HypRing h f` is a Dedekind domain for every smooth characteristic-2 genus-2 curve
`y² + h(x) y = f(x)`. -/
theorem isDedekindDomain (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    IsDedekindDomain (HypRing h f) :=
  SidonGenusTwoCore.HypRing.isDedekindDomain_of_isIntegrallyClosed hh hf
    (isIntegrallyClosed h2 hh_ne hh hf hsm)

/-- **Master Sidon theorem in `Additive (ClassGroup (HypRing h f))`.** -/
theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    ∃ S : Finset (Additive (ClassGroup (HypRing h f))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)) := by
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  obtain ⟨S, hS, hcard⟩ := SidonGenusTwoCore.HypRing.exists_isBabaiSosSidon_classGroup
    (f := f) (b := h) hh hf (isSmooth_of_isCoprime h2 hsm)
    (isIntegrallyClosed h2 hh_ne hh hf hsm)
  refine ⟨S, hS, ?_⟩
  rw [hcard]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, ?_⟩
  · linear_combination hy + h.eval x * y * h2
  · linear_combination hy - h.eval x * y * h2

/-- **Finiteness and `4 q²` order bound for `ClassGroup (HypRing h f)`.** -/
theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    Finite (ClassGroup (HypRing h f)) ∧
      Nat.card (ClassGroup (HypRing h f)) ≤ 4 * (Fintype.card F) ^ 2 :=
  SidonGenusTwoCore.HypRing.finite_and_natCard_classGroup_le
    (f := f) (b := h) hh hf (isSmooth_of_isCoprime h2 hsm)
    (isIntegrallyClosed h2 hh_ne hh hf hsm)

section TwoTorsion

/-- Every ramified Weierstrass point `x ∈ F` with `h(x) = 0` and `y² = f(x)` defines an exact
`2`-torsion class `[I_{(x, y)}] ∈ ClassGroup (HypRing h f)`. -/
theorem orderOf_pointIdeal_eq_two (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5) (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {x y : F} (hhx : h.eval x = 0) (hy : y ^ 2 = f.eval x) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    orderOf (ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x y,
      mem_nonZeroDivisors_iff_ne_zero.2
        (SidonGenusTwoCore.HypRing.pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing h f))⁰)) = 2 :=
  SidonGenusTwoCore.HypRing.orderOf_pointIdeal_eq_two (f := f) (b := h) hh hf
    (isSmooth_of_isCoprime h2 hsm) (isIntegrallyClosed h2 hh_ne hh hf hsm)
    (by rw [hhx, zero_mul, zero_add]; exact hy)
    (by rw [hhx, zero_sub]; exact neg_eq_iff_add_eq_zero.2 (field_add_self h2 y))

/-- **Non-cyclicity / `2`-rank `≥ 2`:** whenever `h` has two distinct roots `x₁ ≠ x₂` in `F`
with `y₁² = f(x₁)` and `y₂² = f(x₂)`, the classes `c₁ = [I_{(x₁, y₁)}]` and `c₂ = [I_{(x₂, y₂)}]`
form a Klein four-group `{1, c₁, c₂, c₁ c₂} ≅ (ℤ / 2)²` inside `ClassGroup (HypRing h f)`. -/
theorem exists_klein_four_subgroup (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5) (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {x₁ x₂ y₁ y₂ : F} (hne : x₁ ≠ x₂) (hh1 : h.eval x₁ = 0) (hh2 : h.eval x₂ = 0)
    (hy1 : y₁ ^ 2 = f.eval x₁) (hy2 : y₂ ^ 2 = f.eval x₂) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    let c₁ := ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x₁ y₁,
      mem_nonZeroDivisors_iff_ne_zero.2
        (SidonGenusTwoCore.HypRing.pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing h f))⁰)
    let c₂ := ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x₂ y₂,
      mem_nonZeroDivisors_iff_ne_zero.2
        (SidonGenusTwoCore.HypRing.pointIdeal_ne_zero x₂ y₂)⟩ : (Ideal (HypRing h f))⁰)
    c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 ∧ c₁ ≠ 1 ∧ c₂ ≠ 1 ∧ c₁ ≠ c₂ ∧ c₁ * c₂ ≠ 1 :=
  SidonGenusTwoCore.HypRing.exists_klein_four_subgroup (f := f) (b := h) hh hf
    (isSmooth_of_isCoprime h2 hsm) (isIntegrallyClosed h2 hh_ne hh hf hsm) hne
    (by rw [hh1, zero_mul, zero_add]; exact hy1)
    (by rw [hh2, zero_mul, zero_add]; exact hy2)
    (by rw [hh1, zero_sub]; exact neg_eq_iff_add_eq_zero.2 (field_add_self h2 y₁))
    (by rw [hh2, zero_sub]; exact neg_eq_iff_add_eq_zero.2 (field_add_self h2 y₂))

end TwoTorsion

/-! ## Unconditional 2-parameter ordinary family `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c` -/
section OrdinaryFamily

/-- Over any finite field of order `2 ^ m` with `m` odd, `z² + z = 1` has no solution. -/
lemma not_exists_artinSchreier_one_of_odd [Fintype F] (h2 : (2 : F) = 0)
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (hm : Odd m) :
    ¬ ∃ z : F, z ^ 2 + z = 1 := by
  have hchar := field_add_self h2
  rintro ⟨z, hz⟩
  have hz_ne0 : z ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, zero_add] at hz; exact zero_ne_one hz
  have hz_ne1 : z ≠ 1 := fun h1 => by
    rw [h1, one_pow, hchar 1] at hz; exact zero_ne_one hz
  have hz3 : z ^ 3 = 1 := by
    calc z ^ 3 = z * (z ^ 2 + z) - z ^ 2 := by ring
      _ = z * 1 - z ^ 2 := by rw [hz]
      _ = z + z ^ 2 - (z ^ 2 + z ^ 2) := by ring
      _ = z ^ 2 + z := by rw [hchar (z ^ 2), sub_zero, add_comm]
      _ = 1 := hz
  have hord : orderOf z = 3 := by
    have hdvd : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hz3
    have hz_unit : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, hz3⟩
    have hgt1 : 1 < orderOf z := by
      have hne1 : orderOf z ≠ 1 := fun h1 => hz_ne1 (orderOf_eq_one_iff.1 h1)
      have hpos : 0 < orderOf z := hz_unit.orderOf_pos
      omega
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hdvd with h1 | h3
    · omega
    · exact h3
  have hdvd_card : 3 ∣ Fintype.card F - 1 := by
    have : z ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one z hz_ne0
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one this
  rw [hcard] at hdvd_card
  obtain ⟨k, rfl⟩ := hm
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul]
    have h4 : (2 ^ 2) ^ k % 3 = 1 := by
      rw [show (2 ^ 2 : ℕ) = 4 by norm_num, Nat.pow_mod]; norm_num
    rw [Nat.mul_mod, h4]
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by norm_num)
  obtain ⟨q, hq⟩ := hdvd_card
  have h2q : 2 ^ (2 * k + 1) = 3 * q + 1 := Nat.eq_add_of_sub_eq hpos hq
  have hmod1 : 2 ^ (2 * k + 1) % 3 = 1 := by rw [h2q, Nat.mul_add_mod]
  omega

/-- Smoothness of `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c` in characteristic `2` whenever
`c ≠ 0`. -/
lemma isCoprime_ordinary_split (h2 : (2 : F) = 0) (a c : F) (hc : c ≠ 0) :
    let h : F[X] := X ^ 2 + X
    let f : F[X] := X ^ 5 + X ^ 3 + C a * (X ^ 4 + X ^ 2) + C c
    IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2) := by
  intro h f
  have h2p := poly_two_eq_zero h2
  have hchar : ∀ x : F[X], x + x = 0 := fun x => by
    calc x + x = (2 : F[X]) * x := by ring
      _ = 0 := by rw [h2p, zero_mul]
  have hh_deriv : h.derivative = 1 := by
    simp only [h, derivative_add, derivative_X_pow, derivative_X, Nat.cast_ofNat]
    rw [show (C (2 : F) : F[X]) = 0 by rw [h2, map_zero], zero_mul, zero_add]
  set g : F[X] := h.derivative ^ 2 * f + f.derivative ^ 2
  have hg_ev : ∀ r : F, r = 0 ∨ r = 1 → g.eval r = c := by
    intro r hr
    have h3f : (3 : F) = 1 := by calc (3 : F) = 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
    have h4f : (4 : F) = 0 := by calc (4 : F) = 2 * 2 := by norm_num
      _ = 0 := by rw [h2, zero_mul]
    have h5f : (5 : F) = 1 := by calc (5 : F) = 2 * 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_mul, zero_add]
    have hf_deriv : f.derivative = X ^ 4 + X ^ 2 := by
      simp only [f, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow, add_zero, Nat.cast_ofNat]
      rw [show (C (2 : F) : F[X]) = 0 by rw [h2, map_zero],
        show (C (3 : F) : F[X]) = 1 by rw [h3f, map_one],
        show (C (4 : F) : F[X]) = 0 by rw [h4f, map_zero],
        show (C (5 : F) : F[X]) = 1 by rw [h5f, map_one]]
      ring
    simp only [g, hh_deriv, one_pow, one_mul, hf_deriv, f, eval_add, eval_mul, eval_pow,
      eval_X, eval_C]
    rcases hr with rfl | rfl
    · simp
    · have h12 : (1 : F) + 1 = 0 := field_add_self h2 1
      calc 1 ^ 5 + 1 ^ 3 + a * (1 ^ 4 + 1 ^ 2) + c + (1 ^ 4 + 1 ^ 2) ^ 2
          = ((1 : F) + 1) + a * ((1 : F) + 1) + c + ((1 : F) + 1) ^ 2 := by ring
        _ = c := by rw [h12]; ring
  have hh_fac : h = X * (X - C 1) := by
    simp only [h, map_one]
    calc (X : F[X]) ^ 2 + X = X ^ 2 + X - (X + X) := by rw [hchar X, sub_zero]
      _ = X * (X - 1) := by ring
  have hcop_lin : ∀ r : F, g.eval r ≠ 0 → IsCoprime (X - C r : F[X]) g := fun r hgr => by
    have hq : g = (X - C r) * (g /ₘ (X - C r)) + C (g.eval r) := by
      have := Polynomial.modByMonic_add_div g (X - C r)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
      exact (add_comm _ _).trans this |>.symm
    refine ⟨-C (g.eval r)⁻¹ * (g /ₘ (X - C r)), C (g.eval r)⁻¹, ?_⟩
    set q := g /ₘ (X - C r)
    set v := g.eval r
    have hdiff : g - (X - C r) * q = C v := sub_eq_iff_eq_add'.2 hq
    calc -C v⁻¹ * q * (X - C r) + C v⁻¹ * g
        = C v⁻¹ * (g - (X - C r) * q) := by ring
      _ = C v⁻¹ * C v := by rw [hdiff]
      _ = C (v⁻¹ * v) := (map_mul C _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hgr, map_one]
  have hcop0 : IsCoprime (X - C 0 : F[X]) g :=
    hcop_lin 0 (by rw [hg_ev 0 (Or.inl rfl)]; exact hc)
  have hcop1 : IsCoprime (X - C 1 : F[X]) g :=
    hcop_lin 1 (by rw [hg_ev 1 (Or.inr rfl)]; exact hc)
  rw [hh_fac]
  exact (by simpa using hcop0 : IsCoprime (X : F[X]) g).mul_left hcop1

/-- Exact affine `x`-coordinate count for `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`:
whenever `¬ ∃ z : F, z² + z = 1`, `2 * |S| = |F| + 2`. -/
theorem card_filter_ordinary_split_eq [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hodd : ¬ ∃ z : F, z ^ 2 + z = 1) (a c : F) :
    let h : F[X] := X ^ 2 + X
    let f : F[X] := X ^ 5 + X ^ 3 + C a * (X ^ 4 + X ^ 2) + C c
    2 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
         #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)) =
      Fintype.card F + 2 := by
  classical
  intro h f
  have hchar := field_add_self h2
  have hsub_eq_add : ∀ x y : F, x - y = x + y := fun x y => by
    rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.2 (hchar y)]
  let φ : F →+ F := AddMonoidHom.mk' (fun z => z ^ 2 + z) (fun x y => by
    calc (x + y) ^ 2 + (x + y) = (x ^ 2 + x) + (y ^ 2 + y) + (x * y + x * y) := by ring
      _ = (x ^ 2 + x) + (y ^ 2 + y) := by rw [hchar (x * y), add_zero])
  have hker_card : Fintype.card φ.ker = 2 := by
    have hker_eq : (φ.ker : Set F) = ({0, 1} : Finset F) := by
      ext z
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, φ, AddMonoidHom.mk'_apply,
        coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hz
        have hfac : z * (z - 1) = 0 := by
          rw [hsub_eq_add]; calc z * (z + 1) = z ^ 2 + z := by ring
            _ = 0 := hz
        rcases mul_eq_zero.1 hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.1 h1)
      · rintro (rfl | rfl)
        · simp
        · rw [one_pow, hchar 1]
    rw [Fintype.card_of_subtype ({0, 1} : Finset F) (fun z => by
      have : z ∈ (φ.ker : Set F) ↔ z ∈ ({0, 1} : Finset F) := by rw [hker_eq]; rfl
      exact this.symm)]
    exact Finset.card_pair zero_ne_one
  have him_card : 2 * Fintype.card φ.range = Fintype.card F := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    have h2' : φ.ker.index = Fintype.card φ.range := by
      rw [AddSubgroup.index, ← Nat.card_eq_fintype_card,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
    rw [Nat.card_eq_fintype_card (α := φ.ker), hker_card, h2', Nat.card_eq_fintype_card] at h1
    exact h1
  have hflip_as : ∀ w : F, (∃ z : F, z ^ 2 + z = w) ↔ ¬ (∃ z : F, z ^ 2 + z = w + 1) := by
    intro w
    constructor
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      refine hodd ⟨z₁ + z₂, ?_⟩
      have := congrArg₂ (· + ·) hz₁ hz₂
      calc (z₁ + z₂) ^ 2 + (z₁ + z₂)
          = (z₁ ^ 2 + z₁) + (z₂ ^ 2 + z₂) + (z₁ * z₂ + z₁ * z₂) := by ring
        _ = (z₁ ^ 2 + z₁) + (z₂ ^ 2 + z₂) := by rw [hchar (z₁ * z₂), add_zero]
        _ = w + (w + 1) := this
        _ = (w + w) + 1 := by abel
        _ = 1 := by rw [hchar w, zero_add]
    · intro hnot
      by_contra hnw
      have h1_not : (1 : F) ∉ φ.range := fun ⟨z, hz⟩ => hodd ⟨z, hz⟩
      have hdisj : Disjoint (univ.filter fun u : F => u ∈ φ.range)
          (univ.filter fun u : F => u + 1 ∈ φ.range) := by
        rw [Finset.disjoint_filter]
        intro u _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
        refine h1_not ⟨z₁ + z₂, ?_⟩
        calc φ (z₁ + z₂) = φ z₁ + φ z₂ := map_add φ z₁ z₂
          _ = u + (u + 1) := by rw [hz₁, hz₂]
          _ = (u + u) + 1 := by abel
          _ = 1 := by rw [hchar u, zero_add]
      have hA : #(univ.filter fun u : F => u ∈ φ.range) = Fintype.card φ.range := by
        rw [Fintype.card_of_subtype (univ.filter fun u : F => u ∈ φ.range) (fun _ => by simp)]
      have hB : #(univ.filter fun u : F => u + 1 ∈ φ.range) = Fintype.card φ.range := by
        have hbij : #(univ.filter fun u : F => u + 1 ∈ φ.range) =
            #(univ.filter fun u : F => u ∈ φ.range) :=
          card_bij (fun u _ => u + 1)
            (fun u hu => by simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu)
            (fun _ _ _ _ he => add_right_cancel he)
            (fun u hu => ⟨u + 1, by
              simp only [mem_filter, mem_univ, true_and] at hu ⊢
              rwa [add_assoc, hchar 1, add_zero],
              by rw [add_assoc, hchar 1, add_zero]⟩)
        rw [hbij, hA]
      have huniv : (univ.filter fun u : F => u ∈ φ.range) ∪
          (univ.filter fun u : F => u + 1 ∈ φ.range) = univ :=
        eq_univ_of_card _ (by rw [card_union_of_disjoint hdisj, hA, hB]; omega)
      have hw_mem : w ∈ (univ.filter fun u : F => u ∈ φ.range) ∪
          (univ.filter fun u : F => u + 1 ∈ φ.range) := by rw [huniv]; exact mem_univ w
      rcases mem_union.1 hw_mem with hL | hR
      · exact hnw (by simpa [φ] using (mem_filter.1 hL).2)
      · exact hnot (by simpa [φ] using (mem_filter.1 hR).2)
  let P : F → Prop := fun x => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x
  have hsq_c : (c ^ (Fintype.card F / 2)) ^ 2 = c := by
    have hrc : ringChar F = 2 :=
      CharP.ringChar_of_prime_eq_zero Nat.prime_two (show ((2 : ℕ) : F) = 0 by exact_mod_cast h2)
    have heven : 2 ∣ Fintype.card F :=
      Nat.dvd_of_mod_eq_zero (FiniteField.even_card_of_char_two hrc)
    rw [← pow_mul, Nat.div_mul_cancel heven]
    exact FiniteField.pow_card c
  have hP0 : P 0 := ⟨c ^ (Fintype.card F / 2), by simp [h, f, hsq_c]⟩
  have hP1 : P 1 := by
    refine ⟨c ^ (Fintype.card F / 2), ?_⟩
    have h12 : (1 : F) + 1 = 0 := field_add_self h2 1
    simp only [h, f, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow]
    rw [h12, zero_mul, zero_add, hsq_c, mul_zero, add_zero, zero_add]
  have hh_inv : ∀ x : F, h.eval (x + 1) = h.eval x := fun x => by
    simp only [h, eval_add, eval_pow, eval_X]
    calc (x + 1) ^ 2 + (x + 1) = x ^ 2 + x + (x + x) + (1 + 1) := by ring
      _ = x ^ 2 + x := by rw [hchar x, hchar 1, add_zero, add_zero]
  have hf_shift : ∀ x : F, f.eval (x + 1) = f.eval x + h.eval x ^ 2 := fun x => by
    simp only [f, h, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination (2 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1 +
      a * (2 * x ^ 3 + 3 * x ^ 2 + 3 * x + 1)) * h2
  have hP_iff_as : ∀ x : F, h.eval x ≠ 0 →
      (P x ↔ ∃ z : F, z ^ 2 + z = f.eval x / h.eval x ^ 2) := by
    intro x hx
    have hx2 : h.eval x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y / h.eval x, ?_⟩
      field_simp [hx, hx2]
      calc y * (y + h.eval x) = y ^ 2 + h.eval x * y := by ring
        _ = f.eval x := hy
    · rintro ⟨z, hz⟩
      refine ⟨h.eval x * z, ?_⟩
      calc (h.eval x * z) ^ 2 + h.eval x * (h.eval x * z)
          = h.eval x ^ 2 * (z ^ 2 + z) := by ring
        _ = h.eval x ^ 2 * (f.eval x / h.eval x ^ 2) := by rw [hz]
        _ = f.eval x := mul_div_cancel₀ _ hx2
  have hP_flip : ∀ x : F, x ≠ 0 → x ≠ 1 → (P x ↔ ¬ P (x + 1)) := by
    intro x hx0 hx1
    have hne : h.eval x ≠ 0 := by
      simp only [h, eval_add, eval_pow, eval_X]
      intro h0
      have hfac : x * (x - 1) = 0 := by
        rw [hsub_eq_add]; calc x * (x + 1) = x ^ 2 + x := by ring
          _ = 0 := h0
      rcases mul_eq_zero.1 hfac with h' | h'
      · exact hx0 h'
      · exact hx1 (sub_eq_zero.1 h')
    have hne' : h.eval (x + 1) ≠ 0 := by rwa [hh_inv]
    rw [hP_iff_as x hne, hP_iff_as (x + 1) hne', hh_inv, hf_shift,
      show (f.eval x + h.eval x ^ 2) / h.eval x ^ 2 = f.eval x / h.eval x ^ 2 + 1 by
        rw [add_div, div_self (pow_ne_zero 2 hne)]]
    exact hflip_as (f.eval x / h.eval x ^ 2)
  let R : Finset F := (univ.erase 0).erase 1
  have hsplit : #(univ.filter P) = 2 + #(R.filter P) := by
    have h0_mem : (0 : F) ∈ univ.filter P := mem_filter.2 ⟨mem_univ _, hP0⟩
    have h1_mem : (1 : F) ∈ (univ.filter P).erase 0 :=
      mem_erase.2 ⟨one_ne_zero, mem_filter.2 ⟨mem_univ _, hP1⟩⟩
    have hR : ((univ.filter P).erase 0).erase 1 = R.filter P := by
      ext x; simp only [R, mem_erase, mem_filter, mem_univ, true_and]; tauto
    calc #(univ.filter P) = #((univ.filter P).erase 0) + 1 := (card_erase_add_one h0_mem).symm
      _ = #(((univ.filter P).erase 0).erase 1) + 1 + 1 := by rw [(card_erase_add_one h1_mem).symm]
      _ = 2 + #(R.filter P) := by rw [hR]; omega
  have hR_card : #R = Fintype.card F - 2 := by
    have h1 : (1 : F) ∈ univ.erase (0 : F) := mem_erase.2 ⟨one_ne_zero, mem_univ _⟩
    rw [show R = (univ.erase 0).erase 1 from rfl, card_erase_of_mem h1,
      card_erase_of_mem (mem_univ (0 : F)), card_univ]
    omega
  have hR_half : #(R.filter P) = #(R.filter fun x => ¬ P x) := by
    refine card_bij (fun x _ => x + 1) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, R, mem_erase, mem_univ, and_true] at hx ⊢
      refine ⟨⟨?_, ?_⟩, (hP_flip x hx.1.2 hx.1.1).1 hx.2⟩
      · intro h1; exact hx.1.2 (add_right_cancel (h1.trans (zero_add 1).symm))
      · intro h0
        have : x = 1 := by
          calc x = x + (1 + 1) := by rw [hchar 1, add_zero]
            _ = (x + 1) + 1 := (add_assoc x 1 1).symm
            _ = 1 := by rw [h0, zero_add]
        exact hx.1.1 this
    · intro _ _ _ _ he; exact add_right_cancel he
    · intro y hy
      simp only [mem_filter, R, mem_erase, mem_univ, and_true] at hy
      have hx0 : y + 1 ≠ 0 := fun h0 => hy.1.1 (by
        calc y = y + (1 + 1) := by rw [hchar 1, add_zero]
          _ = (y + 1) + 1 := (add_assoc y 1 1).symm
          _ = 1 := by rw [h0, zero_add])
      have hx1 : y + 1 ≠ 1 := fun h1 => hy.1.2 (add_right_cancel (h1.trans (zero_add 1).symm))
      refine ⟨y + 1, ?_, by rw [add_assoc, hchar 1, add_zero]⟩
      simp only [mem_filter, R, mem_erase, mem_univ, and_true]
      refine ⟨⟨hx1, hx0⟩, ?_⟩
      have hf := hP_flip (y + 1) hx0 hx1
      rw [add_assoc, hchar 1, add_zero] at hf
      exact hf.2 hy.2
  have hsum_R : #(R.filter P) + #(R.filter fun x => ¬ P x) = #R :=
    Finset.card_filter_add_card_filter_not (s := R) P
  have hF_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  convert (show 2 * #(univ.filter P) = Fintype.card F + 2 by omega)

end OrdinaryFamily

end HypRing

end

end SidonGenusTwoChar2Gen
