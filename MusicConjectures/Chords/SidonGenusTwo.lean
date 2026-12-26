module

public import MusicConjectures.Chords.SidonGenusTwoCore
public import TauCeti.FieldTheory.Finite.Nonsquare
public import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Sidon sets in the Jacobian `J(C)(𝔽_q)` of a genus-2 hyperelliptic curve (`char F ≠ 2`)

Thin specialisation of `SidonGenusTwoCore.lean` (`QuadraticAlgebra F[X] f b`) to `b = 0`.
Supplies:

1. `isIntegrallyClosed_of_squarefree` and `isDedekindDomain_of_squarefree` (using `char F ≠ 2`
   and `Squarefree f`).
2. `exists_isBabaiSosSidon_classGroup` and `finite_and_natCard_classGroup_le` (`≤ 4 q²`).
3. Two unconditional families: `X⁵ - c` (`gcd(5, q - 1) = 1`) and odd `X⁵ + a X³ + b X`
   (`q ≡ 3 (mod 4)`).
4. Rational `2`-torsion (`orderOf_pointIdeal_eq_two`) and Klein four-group
   (`exists_klein_four_subgroup`).

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878), Theorem 1 p. 1: the image
  of a curve of genus at least 2 in its Jacobian is a Sidon set, and a symmetric Sidon set when the
  curve is hyperelliptic.
-/

@[expose] public section

open Polynomial Finset
open scoped nonZeroDivisors

namespace SidonGenusTwo

noncomputable section

variable {F : Type*} [Field F]

/-- The quadratic coordinate ring `F[X][Y] / (Y² - f(X))` as `QuadraticAlgebra F[X] f 0`. -/
abbrev HypRing (f : F[X]) : Type _ := SidonGenusTwoCore.HypRing f 0

namespace HypRing

variable {f : F[X]}

abbrev pointIdeal (x y : F) : Ideal (HypRing f) :=
  SidonGenusTwoCore.HypRing.pointIdeal (f := f) (b := 0) x y

lemma isDomain_of_natDegree_five (hf : f.natDegree = 5) : IsDomain (HypRing f) :=
  SidonGenusTwoCore.HypRing.isDomain_of_deg (by simp) hf

private lemma isSmooth_of_squarefree (h2 : (2 : F) ≠ 0) (hsqf : Squarefree f) :
    SidonGenusTwoCore.IsSmooth f 0 := by
  intro x y hpt hram
  have hy0 : y = 0 := by
    have : (2 : F) * y = 0 := by simpa using hram
    exact (mul_eq_zero.1 this).resolve_left h2
  subst hy0
  have hfx : f.eval x = 0 := by simpa using hpt.symm
  simp only [derivative_zero, eval_zero, zero_mul, add_zero]
  intro hder0
  have hd1 : X - C x ∣ f := dvd_iff_isRoot.2 hfx
  obtain ⟨q, hq⟩ := hd1
  have hqx : q.eval x = 0 := by
    have := congrArg (fun p : F[X] => p.derivative.eval x) hq
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at this
    rw [← this]; exact hder0
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.2 hqx
  have hsq_dvd : (X - C x) * (X - C x) ∣ f := ⟨r, by rw [hq, hr]; ring⟩
  exact not_isUnit_X_sub_C x (hsqf (X - C x) hsq_dvd)

/-- `HypRing f` is integrally closed in its fraction field whenever `char F ≠ 2` and `f` is
squarefree of degree `5`. -/
theorem isIntegrallyClosed_of_squarefree (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    IsIntegrallyClosed (HypRing f) := by
  refine SidonGenusTwoCore.HypRing.isIntegrallyClosed_of_dvd (by simp) hf ?_
  intro d r s hd_ne hd_tr hd2_n
  have hd_r : d ∣ r := by
    have h2d : d ∣ C (2 : F) * r := by
      have : C (2 : F) * r = 2 * r + 0 * s := by simp [map_ofNat]
      rwa [this]
    have hinv : d ∣ C (2 : F)⁻¹ * (C (2 : F) * r) := dvd_mul_of_dvd_right h2d _
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at hinv
  obtain ⟨r₀, hr₀⟩ := hd_r
  have hd2_fs2 : d ^ 2 ∣ f * s ^ 2 := by
    have h1 : d ^ 2 ∣ r ^ 2 := by rw [hr₀, mul_pow]; exact dvd_mul_right _ _
    have h2' : f * s ^ 2 = r ^ 2 - (r ^ 2 + 0 * r * s - f * s ^ 2) := by ring
    rw [h2']; exact dvd_sub h1 hd2_n
  have hd_s : d ∣ s := by
    classical
    let g : F[X] := EuclideanDomain.gcd d s
    have hg_d : g ∣ d := EuclideanDomain.gcd_dvd_left d s
    have hg_s : g ∣ s := EuclideanDomain.gcd_dvd_right d s
    have hg_ne : g ≠ 0 := fun h0 => hd_ne (zero_dvd_iff.1 (h0 ▸ hg_d))
    obtain ⟨d₁, hd₁⟩ := hg_d
    obtain ⟨s₁, hs₁⟩ := hg_s
    have hcop : IsCoprime d₁ s₁ := by
      let a : F[X] := EuclideanDomain.gcdA d s
      let c : F[X] := EuclideanDomain.gcdB d s
      have hst : g = d * a + s * c := EuclideanDomain.gcd_eq_gcd_ab d s
      have : g * (d₁ * a + s₁ * c) = g * 1 := by
        calc g * (d₁ * a + s₁ * c) = (g * d₁) * a + (g * s₁) * c := by ring
          _ = d * a + s * c := by rw [← hd₁, ← hs₁]
          _ = g := hst.symm
          _ = g * 1 := (mul_one g).symm
      exact ⟨a, c, mul_left_cancel₀ hg_ne (by linear_combination this)⟩
    have hd1_sq : d₁ ^ 2 ∣ f * s₁ ^ 2 := by
      rw [hd₁, hs₁, mul_pow, mul_pow,
        show f * (g ^ 2 * s₁ ^ 2) = g ^ 2 * (f * s₁ ^ 2) by ring] at hd2_fs2
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hg_ne)).1 hd2_fs2
    have hd1_f : d₁ ^ 2 ∣ f := (hcop.pow_left.pow_right).dvd_of_dvd_mul_right hd1_sq
    obtain ⟨u, rfl⟩ := hsqf d₁ (by simpa [sq] using hd1_f)
    exact ⟨(u⁻¹ : F[X]ˣ) * s₁, by
      rw [hd₁, hs₁, mul_assoc, ← mul_assoc (u : F[X]), Units.mul_inv, one_mul]⟩
  exact ⟨⟨r₀, hr₀⟩, hd_s⟩

/-- `HypRing f` is a Dedekind domain whenever `char F ≠ 2` and `f` is squarefree of degree `5`. -/
theorem isDedekindDomain_of_squarefree (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    IsDedekindDomain (HypRing f) :=
  SidonGenusTwoCore.HypRing.isDedekindDomain_of_isIntegrallyClosed (by simp) hf
    (isIntegrallyClosed_of_squarefree h2 hf hsqf)

/-- **Master Sidon theorem in `Additive (ClassGroup (HypRing f))`:** for any finite field `F`
with `char F ≠ 2` and any squarefree `f ∈ F[X]` of degree `5`, there is an exact Babai–Sós
Sidon set of size `#{x ∈ F | IsSquare (f.eval x)}`. -/
theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    ∃ S : Finset (Additive (ClassGroup (HypRing f))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
            #(univ.filter fun x : F => IsSquare (f.eval x))) := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  obtain ⟨S, hS, hcard⟩ := SidonGenusTwoCore.HypRing.exists_isBabaiSosSidon_classGroup
    (f := f) (b := 0) (by simp) hf (isSmooth_of_squarefree h2 hsqf)
    (isIntegrallyClosed_of_squarefree h2 hf hsqf)
  refine ⟨S, hS, ?_⟩
  rw [hcard]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, eval_zero, zero_mul, zero_add]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← sq, hy]⟩, fun ⟨y, hy⟩ => ⟨y, by rw [sq, ← hy]⟩⟩

/-- **Finiteness and `4 q²` order bound for `ClassGroup (HypRing f)`.** -/
theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    Finite (ClassGroup (HypRing f)) ∧
      Nat.card (ClassGroup (HypRing f)) ≤ 4 * (Fintype.card F) ^ 2 :=
  SidonGenusTwoCore.HypRing.finite_and_natCard_classGroup_le
    (f := f) (b := 0) (by simp) hf (isSmooth_of_squarefree h2 hsqf)
    (isIntegrallyClosed_of_squarefree h2 hf hsqf)

section UnconditionalFamilies

/-- In a finite field of characteristic `≠ 2`, if `-1` is not a square then for every `y : F`,
either `y` or `-y` is a square (corollary of `TauCeti.FiniteField.isSquare_mul_of_not_isSquare`). -/
lemma isSquare_or_isSquare_neg [Fintype F] (_h2 : (2 : F) ≠ 0) (hm1 : ¬ IsSquare (-1 : F))
    {y : F} (_hy : y ≠ 0) : IsSquare y ∨ IsSquare (-y) := by
  by_contra h
  push Not at h
  have hsq : IsSquare ((-1 : F) * y) := TauCeti.FiniteField.isSquare_mul_of_not_isSquare hm1 h.1
  rw [neg_one_mul] at hsq
  exact h.2 hsq

/-- Over any finite field `F` with `char F ≠ 2` and `¬ IsSquare (-1 : F)` (i.e. `|F| ≡ 3 (mod 4)`),
every odd polynomial `f` (`f(-x) = -f(x)`) has `IsSquare (f.eval x)` for at least `(|F| + 1) / 2`
elements `x ∈ F`. -/
lemma card_filter_isSquare_of_odd_of_not_isSquare_neg_one [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hm1 : ¬ IsSquare (-1 : F)) (hodd : ∀ x : F, f.eval (-x) = -f.eval x) :
    Fintype.card F + 1 ≤
      2 * (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
           #(univ.filter fun x : F => IsSquare (f.eval x))) := by
  classical
  let ind : F → ℕ := fun x => if IsSquare (f.eval x) then 1 else 0
  have hsum : ∑ x : F, ind x = #(univ.filter fun x : F => IsSquare (f.eval x)) := by
    simp [ind, Finset.sum_boole]
  have hinv : ∑ x : F, ind (-x) = ∑ x : F, ind x :=
    Equiv.sum_comp (Equiv.neg F) ind
  have hpw : ∀ x : F, (if x = 0 then 2 else 1) ≤ ind x + ind (-x) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hf0 : f.eval 0 = 0 := by
        have := hodd 0; rw [neg_zero] at this
        have h2f : (2 : F) * f.eval 0 = 0 := by linear_combination this
        exact (mul_eq_zero.1 h2f).resolve_left h2
      simp [ind, hf0]
    · simp only [hx, ↓reduceIte, ind]
      by_cases hfx : f.eval x = 0
      · simp [hodd x, hfx]
      · rcases isSquare_or_isSquare_neg h2 hm1 hfx with hs | hs
        · rw [ite_eq_left hs]; omega
        · rw [hodd x, ite_eq_left hs]; omega
  have htot : ∑ x : F, (if x = 0 then 2 else 1) ≤ ∑ x : F, (ind x + ind (-x)) :=
    Finset.sum_le_sum fun x _ => hpw x
  have hlhs : ∑ x : F, (if x = 0 then 2 else 1) = Fintype.card F + 1 := by
    have : ∀ x : F, (if x = 0 then 2 else 1) = 1 + (if x = 0 then 1 else 0) := by
      intro x; split_ifs <;> rfl
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Finset.sum_ite_eq', ite_eq_left (mem_univ 0)]
  rw [hlhs, Finset.sum_add_distrib, hinv, hsum, ← two_mul] at htot
  refine htot.trans_eq ?_
  congr 2; ext x; simp

/-- For any field `F` with `(2 : F) ≠ 0`, `b ≠ 0`, and `a² - 4b ≠ 0`, the odd degree-5 polynomial
`X⁵ + a X³ + b X` is squarefree. -/
lemma squarefree_X_pow_five_add_odd {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0)
    (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Squarefree (X ^ 5 + C a * X ^ 3 + C b * X) := by
  let q : F[X] := X ^ 2 + C a * X + C b
  let g : F[X] := q.comp (X ^ 2)
  have hfg : X ^ 5 + C a * X ^ 3 + C b * X = X * g := by
    simp [g, q, pow_two]; ring
  have hcop_X_g : IsCoprime (X : F[X]) g :=
    ⟨-C b⁻¹ * (X ^ 3 + C a * X), C b⁻¹, by
      have hg : g = X ^ 4 + C a * X ^ 2 + C b := by simp [g, q]; ring
      rw [hg]
      have : -C b⁻¹ * (X ^ 3 + C a * X) * X + C b⁻¹ * (X ^ 4 + C a * X ^ 2 + C b) =
          C b⁻¹ * C b := by ring
      rw [this, ← map_mul, inv_mul_cancel₀ hb, map_one]⟩
  have hsqf_X : Squarefree (X : F[X]) := irreducible_X.squarefree
  have hcop_q_q' : IsCoprime q q.derivative := by
    have hq' : q.derivative = C (2 : F) * X + C a := by
      simp [q, derivative_add, derivative_mul, derivative_pow]
    refine ⟨-C (4 * (a ^ 2 - 4 * b)⁻¹), C (a ^ 2 - 4 * b)⁻¹ * (C (2 : F) * X + C a), ?_⟩
    rw [hq']
    have hlin : -C (4 * (a ^ 2 - 4 * b)⁻¹) * (X ^ 2 + C a * X + C b) +
        C (a ^ 2 - 4 * b)⁻¹ * (C (2 : F) * X + C a) * (C (2 : F) * X + C a) =
        C (a ^ 2 - 4 * b)⁻¹ * C (a ^ 2 - 4 * b) := by
      simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
    change -C (4 * (a ^ 2 - 4 * b)⁻¹) * (X ^ 2 + C a * X + C b) +
        C (a ^ 2 - 4 * b)⁻¹ * (C (2 : F) * X + C a) * (C (2 : F) * X + C a) = 1
    rw [hlin, ← map_mul, inv_mul_cancel₀ hdisc, map_one]
  have hcop_g_q' : IsCoprime g (q.derivative.comp (X ^ 2)) := by
    obtain ⟨u, v, huv⟩ := hcop_q_q'
    refine ⟨u.comp (X ^ 2), v.comp (X ^ 2), ?_⟩
    have := congrArg (fun p : F[X] => p.comp (X ^ 2)) huv
    simpa [g, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] using this
  have hcop_g_g' : IsCoprime g g.derivative := by
    have hg' : g.derivative = C (2 : F) * X * q.derivative.comp (X ^ 2) := by
      rw [show g = q.comp (X ^ 2) from rfl, derivative_comp, derivative_X_pow]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [hg']
    have h2_unit : IsCoprime g (C (2 : F)) :=
      ⟨0, C (2 : F)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ h2, map_one]⟩
    exact (h2_unit.mul_right hcop_X_g.symm).mul_right hcop_g_q'
  have hsqf_g : Squarefree g := ((Polynomial.separable_def g).2 hcop_g_g').squarefree
  rw [hfg]
  exact squarefree_mul_iff.2 ⟨hcop_X_g.isRelPrime, hsqf_X, hsqf_g⟩

/-- For any field `F` with `(5 : F) ≠ 0` and `c ≠ 0`, `X⁵ - C c` is squarefree. -/
lemma squarefree_X_pow_five_sub_C {c : F} (h5 : (5 : F) ≠ 0) (hc : c ≠ 0) :
    Squarefree (X ^ 5 - C c) := by
  have hcop : IsCoprime (X ^ 5 - C c) (X ^ 5 - C c).derivative := by
    have hd : (X ^ 5 - C c).derivative = C (5 : F) * X ^ 4 := by
      simp [derivative_sub, derivative_pow]
    rw [hd]
    refine ⟨-C c⁻¹, C (c⁻¹ * (5 : F)⁻¹) * X, ?_⟩
    have hlin : -C c⁻¹ * (X ^ 5 - C c) + C (c⁻¹ * (5 : F)⁻¹) * X * (C (5 : F) * X ^ 4) =
        C c⁻¹ * C c := by
      simp only [map_mul]
      have : C (5 : F)⁻¹ * C (5 : F) = 1 := by rw [← map_mul, inv_mul_cancel₀ h5, map_one]
      linear_combination C c⁻¹ * X ^ 5 * this
    rw [hlin, ← map_mul, inv_mul_cancel₀ hc, map_one]
  exact ((Polynomial.separable_def _).2 hcop).squarefree

/-- When `gcd(5, |F| - 1) = 1` and `char F ≠ 2`, `x ↦ x⁵ - c` is a bijection on `F`, so
`2 * #{x ∈ F | IsSquare (x⁵ - c)} = |F| + 1`. -/
lemma card_filter_isSquare_X_pow_five_sub_C [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hcop : Nat.Coprime 5 (Fintype.card F - 1)) (c : F) :
    2 * (haveI := Classical.decPred (fun x : F => IsSquare ((X ^ 5 - C c).eval x))
         #(univ.filter fun x : F => IsSquare ((X ^ 5 - C c).eval x))) =
      Fintype.card F + 1 := by
  classical
  have hbij_pow : Function.Bijective (fun x : F => x ^ 5) := by
    refine Finite.injective_iff_bijective.1 ?_
    intro x y hxy; dsimp only at hxy
    by_cases hx : x = 0
    · subst hx
      have : y ^ 5 = 0 := by simpa using hxy.symm
      exact (eq_zero_of_pow_eq_zero this).symm
    · have hy : y ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hxy; exact hx (eq_zero_of_pow_eq_zero hxy)
      have hord : (x * y⁻¹) ^ 5 = 1 := by
        rw [mul_pow, inv_pow, hxy, mul_inv_cancel₀ (pow_ne_zero 5 hy)]
      have hcard_one : (x * y⁻¹) ^ (Fintype.card F - 1) = 1 :=
        FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero hx (inv_ne_zero hy))
      have h1 : (x * y⁻¹) ^ Nat.gcd 5 (Fintype.card F - 1) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hord) (orderOf_dvd_of_pow_eq_one hcard_one)
      rw [hcop.gcd_eq_one, pow_one] at h1
      exact (mul_inv_eq_one₀ hy).1 h1
  have hbij : Function.Bijective (fun x : F => (X ^ 5 - C c).eval x) := by
    have : (fun x : F => (X ^ 5 - C c).eval x) = (fun y => y - c) ∘ (fun x : F => x ^ 5) := by
      ext x; simp
    rw [this]
    exact (Equiv.subRight c).bijective.comp hbij_pow
  let e := Equiv.ofBijective _ hbij
  have hcard_eq : #(univ.filter fun x : F => IsSquare ((X ^ 5 - C c).eval x)) =
      #(univ.filter fun y : F => IsSquare y) := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have h := e.apply_symm_apply y
      change (X ^ 5 - C c).eval (e.symm y) = y at h
      rwa [h]
  suffices hmain : 2 * #(univ.filter fun x : F => IsSquare ((X ^ 5 - C c).eval x)) =
      Fintype.card F + 1 by
    convert hmain using 2; congr 1; ext x; simp
  rw [hcard_eq]
  have hsplit : #(univ.filter fun y : F => IsSquare y) =
      1 + #(univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) := by
    have hdisj : Disjoint ({0} : Finset F) (univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) := by simp
    have hunion : (univ.filter fun y : F => IsSquare y) =
        {0} ∪ (univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      by_cases hy : y = 0 <;> simp [hy]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hhalf : 2 * #(univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) = Fintype.card F - 1 := by
    have hrc_ne : ringChar F ≠ 2 := fun heq => h2 (by
      have : CharP F 2 := heq ▸ ringChar.charP F
      exact CharP.cast_eq_zero F 2)
    have htau := TauCeti.FiniteField.two_mul_natCard_range_powMonoidHom_two (F := F) hrc_ne
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at htau
    have hcard_eq : #(univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) =
        Fintype.card (powMonoidHom 2 : Fˣ →* Fˣ).range := by
      let S : Finset F := univ.filter fun y : F => y ≠ 0 ∧ IsSquare y
      have hS : #S = Fintype.card {y : F // y ≠ 0 ∧ IsSquare y} :=
        (Fintype.card_of_subtype S (fun y => by simp [S])).symm
      rw [show #(univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) = #S from rfl, hS]
      exact Fintype.card_congr
        { toFun := fun ⟨y, hy⟩ =>
            ⟨Units.mk0 y hy.1, by
              obtain ⟨r, hr⟩ := hy.2
              have hr0 : r ≠ 0 := fun h0 => hy.1 (by rw [hr, h0, zero_mul])
              exact ⟨Units.mk0 r hr0, Units.ext (by simp [powMonoidHom_apply, sq, hr])⟩⟩
          invFun := fun ⟨u, hu⟩ =>
            ⟨u.val, u.ne_zero, by
              obtain ⟨v, hv⟩ := hu
              refine ⟨v.val, ?_⟩
              have := congrArg Units.val hv
              simpa [powMonoidHom_apply, sq] using this.symm⟩
          left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
          right_inv := fun ⟨_, _⟩ => Subtype.ext (Units.ext rfl) }
    rwa [hcard_eq]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- **Quadratic-twist dichotomy (odd characteristic):** for any finite field `F` with
`char F ≠ 2`, any nonsquare `d : F`, and any squarefree degree-`5` polynomial `f ∈ F[X]`, every
`x ∈ F` has either `f(x)` or `d * f(x)` a square, so at least one of `ClassGroup (HypRing f)` and
`ClassGroup (HypRing (C d * f))` carries a Babai–Sós Sidon set of size `≥ |F| / 2` — with no
condition on `|F|` modulo `20`. -/
theorem exists_twist_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5) (hsqf : Squarefree f)
    {d : F} (hd : ¬ IsSquare d) :
    ∃ (e : F) (_ : e = 1 ∨ e = d) (he0 : e ≠ 0),
      haveI : IsDomain (HypRing (C e * f)) :=
        isDomain_of_natDegree_five (by rw [natDegree_C_mul he0, hf])
      haveI : IsDedekindDomain (HypRing (C e * f)) :=
        isDedekindDomain_of_squarefree h2 (by rw [natDegree_C_mul he0, hf])
          (squarefree_mul_iff.2 ⟨fun _ h _ => isUnit_of_dvd_unit h
            (isUnit_C.2 (isUnit_iff_ne_zero.2 he0)),
            (isUnit_C.2 (isUnit_iff_ne_zero.2 he0)).squarefree, hsqf⟩)
      ∃ S : Finset (Additive (ClassGroup (HypRing (C e * f)))),
        S.IsBabaiSosSidon ∧ Fintype.card F ≤ 2 * #S := by
  classical
  have hd0 : d ≠ 0 := fun h0 => hd (h0 ▸ IsSquare.zero)
  have hdeg_mul : ∀ e : F, e ≠ 0 → (C e * f).natDegree = 5 := fun e he => by
    rw [natDegree_C_mul he, hf]
  have hsqf_mul : ∀ e : F, e ≠ 0 → Squarefree (C e * f) := fun e he => by
    have hu : IsUnit (C e : F[X]) := isUnit_C.2 (isUnit_iff_ne_zero.2 he)
    exact squarefree_mul_iff.2 ⟨fun _ h _ => isUnit_of_dvd_unit h hu, hu.squarefree, hsqf⟩
  let T1 := univ.filter fun x : F => IsSquare (f.eval x)
  let Td := univ.filter fun x : F => IsSquare ((C d * f).eval x)
  have hcover : T1 ∪ Td = univ := by
    ext x
    simp only [T1, Td, mem_union, mem_filter, mem_univ, true_and, eval_mul, eval_C, iff_true]
    by_cases h1 : IsSquare (f.eval x)
    · exact Or.inl h1
    · exact Or.inr (TauCeti.FiniteField.isSquare_mul_of_not_isSquare hd h1)
  have hsum : Fintype.card F ≤ #T1 + #Td := by
    calc Fintype.card F = #(univ : Finset F) := card_univ.symm
      _ = #(T1 ∪ Td) := by rw [hcover]
      _ ≤ #T1 + #Td := card_union_le T1 Td
  by_cases hge : Fintype.card F ≤ 2 * #T1
  · refine ⟨1, Or.inl rfl, one_ne_zero, ?_⟩
    have : IsDomain (HypRing (C 1 * f)) := isDomain_of_natDegree_five (hdeg_mul 1 one_ne_zero)
    have : IsDedekindDomain (HypRing (C 1 * f)) :=
      isDedekindDomain_of_squarefree h2 (hdeg_mul 1 one_ne_zero) (hsqf_mul 1 one_ne_zero)
    obtain ⟨S, hS, hcard⟩ :=
      exists_isBabaiSosSidon_classGroup h2 (hdeg_mul 1 one_ne_zero) (hsqf_mul 1 one_ne_zero)
    refine ⟨S, hS, ?_⟩
    rw [hcard]
    have heq : (by
        letI := Classical.decPred (fun x : F => IsSquare ((C 1 * f).eval x))
        exact #(univ.filter fun x : F => IsSquare ((C 1 * f).eval x))) = #T1 := by
      congr 1; ext x; simp [T1]
    rw [heq]; exact hge
  · refine ⟨d, Or.inr rfl, hd0, ?_⟩
    have : IsDomain (HypRing (C d * f)) := isDomain_of_natDegree_five (hdeg_mul d hd0)
    have : IsDedekindDomain (HypRing (C d * f)) :=
      isDedekindDomain_of_squarefree h2 (hdeg_mul d hd0) (hsqf_mul d hd0)
    obtain ⟨S, hS, hcard⟩ :=
      exists_isBabaiSosSidon_classGroup h2 (hdeg_mul d hd0) (hsqf_mul d hd0)
    refine ⟨S, hS, ?_⟩
    rw [hcard]
    have heq : (by
        letI := Classical.decPred (fun x : F => IsSquare ((C d * f).eval x))
        exact #(univ.filter fun x : F => IsSquare ((C d * f).eval x))) = #Td := by
      congr 1; ext x; simp [Td]
    rw [heq]; omega

/-- Unconditional quadratic-twist corollary for every odd finite field `F` (no restriction on
`|F|` modulo `20`) and every squarefree degree-`5` polynomial `f ∈ F[X]`. -/
theorem exists_quadratic_twist_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    ∃ (e : F) (he0 : e ≠ 0),
      haveI : IsDomain (HypRing (C e * f)) :=
        isDomain_of_natDegree_five (by rw [natDegree_C_mul he0, hf])
      haveI : IsDedekindDomain (HypRing (C e * f)) :=
        isDedekindDomain_of_squarefree h2 (by rw [natDegree_C_mul he0, hf])
          (squarefree_mul_iff.2 ⟨fun _ h _ => isUnit_of_dvd_unit h
            (isUnit_C.2 (isUnit_iff_ne_zero.2 he0)),
            (isUnit_C.2 (isUnit_iff_ne_zero.2 he0)).squarefree, hsqf⟩)
      ∃ S : Finset (Additive (ClassGroup (HypRing (C e * f)))),
        S.IsBabaiSosSidon ∧ Fintype.card F ≤ 2 * #S := by
  have hrc_ne : ringChar F ≠ 2 := fun heq => h2 (by
    have : CharP F 2 := heq ▸ ringChar.charP F
    exact CharP.cast_eq_zero F 2)
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hrc_ne
  obtain ⟨e, -, he0, hres⟩ := exists_twist_isBabaiSosSidon_classGroup h2 hf hsqf hd
  exact ⟨e, he0, hres⟩

end UnconditionalFamilies

section TwoTorsion

/-- Every rational Weierstrass point `r ∈ F` (`f(r) = 0`) defines a non-principal ideal class
`[I_{(r, 0)}]` of exact order `2` in `ClassGroup (HypRing f)`. -/
theorem orderOf_pointIdeal_eq_two (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) {r : F} (hr : f.eval r = 0) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    orderOf (ClassGroup.mk0 (⟨pointIdeal (f := f) r 0,
      mem_nonZeroDivisors_iff_ne_zero.2
        (SidonGenusTwoCore.HypRing.pointIdeal_ne_zero r 0)⟩ : (Ideal (HypRing f))⁰)) = 2 :=
  SidonGenusTwoCore.HypRing.orderOf_pointIdeal_eq_two (f := f) (b := 0) (by simp) hf
    (isSmooth_of_squarefree h2 hsqf) (isIntegrallyClosed_of_squarefree h2 hf hsqf)
    (by simp [hr]) (by simp)

/-- **Non-cyclicity / `2`-rank `≥ 2`:** any two distinct rational roots `r₁ ≠ r₂` of `f` give a
Klein four-group `{1, c₁, c₂, c₁ c₂} ≅ (ℤ / 2)²` inside `ClassGroup (HypRing f)`. -/
theorem exists_klein_four_subgroup (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) {r₁ r₂ : F} (hne : r₁ ≠ r₂)
    (hr1 : f.eval r₁ = 0) (hr2 : f.eval r₂ = 0) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    let c₁ := ClassGroup.mk0 (⟨pointIdeal (f := f) r₁ 0,
      mem_nonZeroDivisors_iff_ne_zero.2
        (SidonGenusTwoCore.HypRing.pointIdeal_ne_zero r₁ 0)⟩ : (Ideal (HypRing f))⁰)
    let c₂ := ClassGroup.mk0 (⟨pointIdeal (f := f) r₂ 0,
      mem_nonZeroDivisors_iff_ne_zero.2
        (SidonGenusTwoCore.HypRing.pointIdeal_ne_zero r₂ 0)⟩ : (Ideal (HypRing f))⁰)
    c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 ∧ c₁ ≠ 1 ∧ c₂ ≠ 1 ∧ c₁ ≠ c₂ ∧ c₁ * c₂ ≠ 1 :=
  SidonGenusTwoCore.HypRing.exists_klein_four_subgroup (f := f) (b := 0) (by simp) hf
    (isSmooth_of_squarefree h2 hsqf) (isIntegrallyClosed_of_squarefree h2 hf hsqf)
    hne (by simp [hr1]) (by simp [hr2]) (by simp) (by simp)

end TwoTorsion

end HypRing

end

end SidonGenusTwo
