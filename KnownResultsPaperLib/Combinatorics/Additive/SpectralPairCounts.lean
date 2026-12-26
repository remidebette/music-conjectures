module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSize
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# What the numbers of pairs of a spectral rhythm satisfy

Let `A` be a rhythm on `n` pulses, with a spectrum `B`. For a divisor `g` of `n`, `pairsGcd A g`
counts the ordered pairs of `A` whose difference has order `n / g`; `pairsDvd A e` counts those
that agree modulo `e`; `power A d` is the sum of `|A(ζ)|²` over the roots of unity `ζ` of order
`d`.

* `sum_power`: over the divisors `d` of `e`, the `power A d` add up to `e` times `pairsDvd A e`.
  With `power_nonneg` these are Delsarte's inequalities, on the cycle.
* `power_ge_totient`: if `Φ_d` does not divide the mask of `A`, then `φ(d) ≤ power A d`, by AM-GM
  on the integer norm of `A(ζ)` in the `d`-th cyclotomic field.
* `pairsGcd_eq_zero`: a difference of order `d` in `B` needs `Φ_d` in the mask of `A`, and then
  `power A d = 0` (`power_eq_zero`).
* `pairsDvd_le`: the classes modulo the cofactor of a prime are small.
* `card_class_modEq`: let `p` be a prime that does not divide `s`. If for each `d > 1` dividing `s`
  some `Φ_{p^i d}` divides the mask of `A`, the classes of `A` modulo `s` have the same number of
  points modulo `p`, because `Φ_{p^i d}` is a power of `Φ_d` modulo `p` and `X ^ s - 1` is
  square-free there. `exists_order_not_mem_of_odd` (`SpectralOddSize.lean`) is the case `p = 2`
  with an odd size. When `p` divides the size, many pairs agree modulo `s` (`le_pairsDvd_add`).
* `exists_isTiling_of_pairsGcd_eq_zero`: if the pairs of `A` avoid the orders of a standard set of
  the right size, `A` tiles.

A. Uyar uses the reduction modulo a prime in *Fuglede's conjecture on cyclic groups of orders p^n m
and p^n q^a m*, preprint, doi:10.5281/zenodo.25109611, §5.2 p. 9. No source is known to us for this
use of it. The file `SpectralTwoHundredSeventy.lean` applies all this to 15 onsets on 270 pulses.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Counts

variable {n : ℕ} [NeZero n]

/-- The number of ordered pairs of `A` whose difference has greatest common divisor `g` with `n`,
so order `n / g`. -/
def pairsGcd (A : Finset (ZMod n)) (g : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x => Nat.gcd (x.1 - x.2).val n = g).card

/-- The number of ordered pairs of `A` that agree modulo `e`. -/
def pairsDvd (A : Finset (ZMod n)) (e : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x => e ∣ (x.1 - x.2).val).card

/-- The sum of `|A(ζ)|²` over the roots of unity `ζ` of order `d`. -/
noncomputable def power (A : Finset (ZMod n)) (d : ℕ) : ℝ :=
  ∑ ξ : ZMod n with n / Nat.gcd ξ.val n = d, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ)))

theorem power_nonneg (A : Finset (ZMod n)) (d : ℕ) : 0 ≤ power A d :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem power_eq_zero {A : Finset (ZMod n)} {d : ℕ} (h : cyclotomic d ℤ ∣ setMaskPoly A) :
    power A d = 0 :=
  Finset.sum_eq_zero fun ξ hξ => by
    rw [Complex.normSq_eq_zero, sum_stdAddChar_neg_eq_zero_iff, (Finset.mem_filter.1 hξ).2]
    exact h

private theorem stdAddChar_injective {n : ℕ} [NeZero n] :
    Function.Injective (stdAddChar (N := n)) := by
  intro a b hab
  have h0 : (stdAddChar (a - b) : ℂ) = 1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hab,
      mul_inv_cancel₀ (by
        intro hzero
        have : (stdAddChar b : ℂ) * stdAddChar (-b) = 1 := by
          rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
        simp [hzero] at this)]
  have h2 : ∑ x : ZMod n, (stdAddChar (x * (a - b)) : ℂ) = (n : ℂ) := by
    have : ∀ x : ZMod n, (stdAddChar (x * (a - b)) : ℂ) = 1 := fun x => by
      rw [show x * (a - b) = x.val • (a - b) by simp [nsmul_eq_mul],
        AddChar.map_nsmul_eq_pow, h0, one_pow]
    simp [this]
  have h3 := AddChar.sum_mulShift (a - b) (ZMod.isPrimitive_stdAddChar n)
  rw [h2] at h3
  split_ifs at h3 with heq
  · exact sub_eq_zero.1 heq
  · exact absurd h3 (by simpa using (Nat.cast_ne_zero (R := ℂ)).2 (NeZero.ne n))

private theorem card_filter_order_eq {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Finset.univ.filter fun ξ : ZMod n => n / Nat.gcd ξ.val n = d).card = d.totient := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨q, hq⟩ := hd
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; exact NeZero.ne n hq
  symm
  rw [← ZMod.card_units_eq_totient d]
  refine Finset.card_bij (fun (u : (ZMod d)ˣ) _ => (((u : ZMod d).val * q : ℕ) : ZMod n)) ?_ ?_ ?_
  · intro u _
    have hlt : (u : ZMod d).val * q < n := by
      rw [hq]; exact Nat.mul_lt_mul_of_pos_right (u : ZMod d).val_lt hq0
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hlt, hq, Nat.gcd_mul_right,
      (ZMod.val_coe_unit_coprime u).gcd_eq_one, one_mul, Nat.mul_div_cancel _ hq0]
  · intro u₁ _ u₂ _ heq
    have hlt₁ : (u₁ : ZMod d).val * q < n := by
      rw [hq]; exact Nat.mul_lt_mul_of_pos_right (u₁ : ZMod d).val_lt hq0
    have hlt₂ : (u₂ : ZMod d).val * q < n := by
      rw [hq]; exact Nat.mul_lt_mul_of_pos_right (u₂ : ZMod d).val_lt hq0
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Units.ext (ZMod.val_injective d (Nat.eq_of_mul_eq_mul_right hq0 hval))
  · intro ξ hξ
    have hord : n / Nat.gcd ξ.val n = d := (Finset.mem_filter.1 hξ).2
    have hg : Nat.gcd ξ.val n = q := by
      have h1 : d * Nat.gcd ξ.val n = n := by
        rw [← hord, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      exact Nat.eq_of_mul_eq_mul_left hd0 (h1.trans hq)
    have hqdvd : q ∣ ξ.val := hg ▸ Nat.gcd_dvd_left _ _
    set k := ξ.val / q
    have hk_mul : k * q = ξ.val := Nat.div_mul_cancel hqdvd
    have hk_lt : k < d := by
      rw [← Nat.mul_lt_mul_right hq0, hk_mul, ← hq]
      exact ξ.val_lt
    have hk_cop : Nat.Coprime k d := by
      have h1 : Nat.gcd (k * q) (d * q) = q := by rw [hk_mul, ← hq, hg]
      rw [Nat.gcd_mul_right] at h1
      exact Nat.eq_of_mul_eq_mul_right hq0 (h1.trans (one_mul q).symm)
    refine ⟨ZMod.unitOfCoprime k hk_cop, Finset.mem_univ _, ?_⟩
    simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hk_lt, hk_mul]

set_option maxHeartbeats 600000 in
/-- If `Φ_d` does not divide the mask of `A`, the sum of `|A(ζ)|²` over the roots of unity `ζ` of
order `d` is at least `φ(d)`, by AM-GM on the integer norm of `A(ζ)` in the `d`-th cyclotomic
field. -/
theorem power_ge_totient {A : Finset (ZMod n)} {d : ℕ} (hd : d ∣ n)
    (h : ¬ cyclotomic d ℤ ∣ setMaskPoly A) : (d.totient : ℝ) ≤ power A d := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have : NeZero d := ⟨hd0.ne'⟩
  have : NeZero (d : ℚ) := ⟨Nat.cast_ne_zero.2 hd0.ne'⟩
  have : Fact (0 < d) := ⟨hd0⟩
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  let ζ : CyclotomicField d ℚ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  let x : CyclotomicField d ℚ := Polynomial.aeval ζ (setMaskPoly A)
  -- `x` is integral over `ℤ` because `ζ` is a root of the monic `X ^ d - 1`
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨X ^ d - 1, monic_X_pow_sub_C _ hd0.ne', by simp [hζ.pow_eq_one]⟩
  have hx_int : IsIntegral ℤ x := by
    have : x = ∑ a ∈ A, ζ ^ a.val := by
      simp [x, setMaskPoly_def]
    rw [this]
    exact IsIntegral.sum _ fun a _ => hζ_int.pow a.val
  have hmin : minpoly ℚ ζ = cyclotomic d ℚ := by
    have hroot : Polynomial.aeval ζ (cyclotomic d ℚ) = 0 := by
      have := hζ.isRoot_cyclotomic hd0
      rw [IsRoot.def] at this
      simpa [aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
    exact (minpoly.eq_of_irreducible_of_monic (cyclotomic.irreducible_rat hd0)
      hroot (cyclotomic.monic d ℚ)).symm
  -- `x ≠ 0` because `Φ_d` does not divide `setMaskPoly A`
  have hx0 : x ≠ 0 := by
    intro hx
    have hdvdQ : cyclotomic d ℚ ∣ (setMaskPoly A).map (Int.castRingHom ℚ) := by
      rw [← hmin]
      refine minpoly.dvd ℚ ζ ?_
      rw [aeval_def, eval₂_map]
      have hhom : (algebraMap ℚ (CyclotomicField d ℚ)).comp (Int.castRingHom ℚ) =
          algebraMap ℤ (CyclotomicField d ℚ) := RingHom.ext_int _ _
      rw [hhom]
      exact hx
    have hdvdZ : cyclotomic d ℤ ∣ setMaskPoly A := by
      have hprim := (cyclotomic.monic d ℤ).isPrimitive
      exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ) hprim).2
        (by simpa [map_cyclotomic_int] using hdvdQ)
    exact h hdvdZ
  -- `Algebra.norm ℚ x` is a nonzero integer, so its square is at least 1
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hnorm_int
  have hnorm_ne : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have hz_ne : z ≠ 0 := fun h0 => hnorm_ne (by rw [← hz, h0, map_zero])
  have hnorm_sq : (1 : ℝ) ≤ (Algebra.norm ℚ x : ℝ) ^ 2 := by
    have hq : (1 : ℤ) ≤ z ^ 2 := by nlinarith [sq_pos_of_ne_zero hz_ne]
    have hcast : (Algebra.norm ℚ x : ℝ) = (z : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) hz
      simpa using this.symm
    rw [hcast]
    exact_mod_cast hq
  -- Rewrite `Algebra.norm ℚ x` as the product over complex embeddings `CyclotomicField d ℚ →ₐ[ℚ] ℂ`
  have hprod_eq : (Algebra.norm ℚ x : ℝ) ^ 2 =
      ∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x) := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    have h2 : ((Algebra.norm ℚ x : ℝ) : ℂ) =
        ∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, σ x := by
      simpa using h1
    calc (Algebra.norm ℚ x : ℝ) ^ 2
        = Complex.normSq ((Algebra.norm ℚ x : ℝ) : ℂ) := by
            rw [Complex.normSq_ofReal, sq]
      _ = Complex.normSq (∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, σ x) := by rw [h2]
      _ = ∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x) := map_prod Complex.normSq _ _
  -- Bijection from `S = {ξ : ZMod n | n / gcd ξ.val n = d}` to embeddings `CyclotomicField d ℚ →ₐ[ℚ] ℂ`
  let S : Finset (ZMod n) := Finset.univ.filter fun ξ : ZMod n => n / Nat.gcd ξ.val n = d
  let pb : PowerBasis ℚ (CyclotomicField d ℚ) := hζ.powerBasis ℚ
  have hpb_gen : pb.gen = ζ := hζ.powerBasis_gen ℚ
  have hcard_emb : Fintype.card (CyclotomicField d ℚ →ₐ[ℚ] ℂ) = d.totient := by
    rw [AlgHom.card ℚ (CyclotomicField d ℚ) ℂ,
      IsCyclotomicExtension.finrank (CyclotomicField d ℚ) (cyclotomic.irreducible_rat hd0)]
  have hξ_prim : ∀ ξ ∈ S, IsPrimitiveRoot (stdAddChar (-ξ) : ℂ) d := by
    intro ξ hξ
    have hord : n / Nat.gcd ξ.val n = d := (Finset.mem_filter.1 hξ).2
    rw [IsPrimitiveRoot.iff_def]
    have hpow_one : ∀ m : ℕ, (stdAddChar (-ξ) : ℂ) ^ m = 1 ↔ d ∣ m := by
      intro m
      rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_zero_eq_one (stdAddChar (N := n)),
        stdAddChar_injective.eq_iff, nsmul_eq_mul, mul_neg, neg_eq_zero]
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hg : Nat.gcd ξ.val n ∣ n := Nat.gcd_dvd_right _ _
      have hg0 : 0 < Nat.gcd ξ.val n := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
      have hdiv : n = d * Nat.gcd ξ.val n := by
        rw [← hord, Nat.div_mul_cancel hg]
      have hcop : Nat.Coprime d (ξ.val / Nat.gcd ξ.val n) := by
        rw [← hord]
        exact (Nat.coprime_div_gcd_div_gcd hg0).symm
      have hx_eq : ξ.val = (ξ.val / Nat.gcd ξ.val n) * Nat.gcd ξ.val n :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      constructor
      · intro hdvd
        have h0 : d * Nat.gcd ξ.val n ∣ m * ((ξ.val / Nat.gcd ξ.val n) * Nat.gcd ξ.val n) := by
          rw [← hdiv, ← hx_eq]; exact hdvd
        rw [← mul_assoc] at h0
        exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hg0).1 h0)
      · intro hdvd
        have h0 : d * Nat.gcd ξ.val n ∣ m * (ξ.val / Nat.gcd ξ.val n) * Nat.gcd ξ.val n :=
          (Nat.mul_dvd_mul_iff_right hg0).2 (dvd_mul_of_dvd_left hdvd _)
        rw [← hdiv, mul_assoc, ← hx_eq] at h0
        exact h0
    exact ⟨(hpow_one d).2 dvd_rfl, fun l hl => (hpow_one l).1 hl⟩
  let toEmb : S → (CyclotomicField d ℚ →ₐ[ℚ] ℂ) := fun ξ =>
    pb.lift (stdAddChar (-ξ.1) : ℂ) (by
      rw [hpb_gen, hmin]
      have := (hξ_prim ξ.1 ξ.2).isRoot_cyclotomic hd0
      rw [IsRoot.def] at this
      simpa [aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this)
  have htoEmb_inj : Function.Injective toEmb := by
    intro ξ₁ ξ₂ heq
    apply Subtype.ext
    have h1 : (stdAddChar (-ξ₁.1) : ℂ) = stdAddChar (-ξ₂.1) := by
      have := congrArg (fun σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ => σ pb.gen) heq
      simpa [toEmb, pb.lift_gen] using this
    exact neg_injective (stdAddChar_injective h1)
  have htoEmb_bij : Function.Bijective toEmb :=
    (Fintype.bijective_iff_injective_and_card toEmb).2
      ⟨htoEmb_inj, by rw [Fintype.card_coe, card_filter_order_eq hd, hcard_emb]⟩
  have heval : ∀ ξ : S, toEmb ξ x = ∑ a ∈ A, stdAddChar (-(a * ξ.1)) := by
    intro ξ
    have hgen : toEmb ξ ζ = (stdAddChar (-ξ.1) : ℂ) := by
      simpa [toEmb, hpb_gen] using pb.lift_gen _ _
    have hx_eq : toEmb ξ x = ∑ a ∈ A, (toEmb ξ ζ) ^ a.val := by
      simp [x, setMaskPoly_def]
    rw [hx_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hgen, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm, neg_mul,
      ZMod.natCast_zmod_val, mul_comm]
  have hsum_S : ∑ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x) = power A d := by
    rw [← Equiv.sum_comp (Equiv.ofBijective toEmb htoEmb_bij), power, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp [Equiv.ofBijective_apply, heval ξ]
  have hphi_pos : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.2 hd0
  have hamgm : (∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x) ^ ((d.totient : ℝ)⁻¹)) ≤
      ∑ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, (d.totient : ℝ)⁻¹ * Complex.normSq (σ x) :=
    Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (CyclotomicField d ℚ →ₐ[ℚ] ℂ))
      (fun _ => (d.totient : ℝ)⁻¹)
      (fun σ => Complex.normSq (σ x))
      (fun _ _ => by positivity)
      (by simp [hcard_emb, hphi_pos.ne'])
      (fun σ _ => Complex.normSq_nonneg _)
  have h1 : (1 : ℝ) ≤ ∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x) ^ ((d.totient : ℝ)⁻¹) := by
    have hprod_rpow : (∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x)) ^ ((d.totient : ℝ)⁻¹) =
        ∏ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, Complex.normSq (σ x) ^ ((d.totient : ℝ)⁻¹) := by
      refine Finset.induction_on (Finset.univ : Finset (CyclotomicField d ℚ →ₐ[ℚ] ℂ)) ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (Complex.normSq_nonneg _)
            (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _), ih]
    rw [← hprod_rpow, ← hprod_eq]
    exact Real.one_le_rpow hnorm_sq (by positivity)
  have h2 : ∑ σ : CyclotomicField d ℚ →ₐ[ℚ] ℂ, (d.totient : ℝ)⁻¹ * Complex.normSq (σ x) =
      (d.totient : ℝ)⁻¹ * power A d := by
    rw [← Finset.mul_sum, hsum_S]
  have h3 : (1 : ℝ) ≤ (d.totient : ℝ)⁻¹ * power A d := h1.trans (hamgm.trans_eq h2)
  exact (le_inv_mul_iff₀ hphi_pos).1 h3 |>.trans_eq' (mul_one _)

theorem pairsDvd_eq_sum {e : ℕ} (he : e ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A e = ∑ g ∈ n.divisors with e ∣ g, pairsGcd A g := by
  classical
  unfold pairsDvd pairsGcd
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Nat.gcd (x.1 - x.2).val n)
    (t := n.divisors.filter (e ∣ ·))]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact ((Finset.mem_filter.1 hg).2.trans h.symm.dvd).trans (Nat.gcd_dvd_left _ _)
  · intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨Nat.gcd_dvd_right _ _, NeZero.ne n⟩, Nat.dvd_gcd hx' he⟩)

theorem pairsGcd_self (A : Finset (ZMod n)) : pairsGcd A n = A.card := by
  classical
  unfold pairsGcd
  rw [← Finset.card_image_of_injective A (f := fun a => (a, a)) fun a b h => congrArg Prod.fst h]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩
    have h1 : n ∣ (a - b).val := h.symm.dvd.trans (Nat.gcd_dvd_left _ _)
    have h2 := (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _))
    exact ⟨a, ha, rfl, sub_eq_zero.1 h2⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨⟨hc, hc⟩, by simp⟩

omit [NeZero n] in
theorem pairsDvd_one (A : Finset (ZMod n)) : pairsDvd A 1 = A.card ^ 2 := by
  simp [pairsDvd, sq]

/-- **Parseval on a subgroup.** -/
theorem sum_power {e : ℕ} (he : e ∣ n) (A : Finset (ZMod n)) :
    ∑ d ∈ e.divisors, power A d = e * pairsDvd A e := by
  classical
  obtain ⟨l, hl⟩ := he
  have hn := NeZero.pos n
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hl; lia
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hl; lia
  have : NeZero e := ⟨he0.ne'⟩
  have hen : e ∣ n := ⟨l, hl⟩
  have hnl : n = l * e := hl.trans (mul_comm _ _)
  -- the frequencies of order dividing `e` are the multiples of `l`
  have hmem : ∀ ξ : ZMod n, n / Nat.gcd ξ.val n ∈ e.divisors ↔ l ∣ ξ.val := by
    intro ξ
    have hg0 : 0 < Nat.gcd ξ.val n := Nat.gcd_pos_of_pos_right _ hn
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right ξ.val n
    have hq : n / Nat.gcd ξ.val n = c := Nat.div_eq_of_eq_mul_right hg0 hc
    rw [hq, Nat.mem_divisors, and_iff_left he0.ne']
    constructor
    · rintro ⟨k, rfl⟩
      refine Dvd.dvd.trans ⟨k, ?_⟩ (Nat.gcd_dvd_left ξ.val n)
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at he0
      refine Nat.eq_of_mul_eq_mul_right hc0 ?_
      rw [← hc, hnl]; ring
    · intro h
      obtain ⟨k, hk⟩ := Nat.dvd_gcd h (Dvd.intro_left e hl.symm)
      refine ⟨k, Nat.eq_of_mul_eq_mul_left hl0 ?_⟩
      rw [← hnl, hc, hk]; ring
  have h1 : ∑ d ∈ e.divisors, power A d =
      ∑ ξ : ZMod n with l ∣ ξ.val, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) := by
    unfold power
    rw [Finset.sum_fiberwise_eq_sum_filter]
    exact Finset.sum_congr (Finset.filter_congr fun ξ _ => hmem ξ) fun _ _ => rfl
  -- the multiples of `l`, by their quotients
  have h2 : ∀ x : ZMod n, ∑ ξ : ZMod n with l ∣ ξ.val, (stdAddChar (x * ξ) : ℂ) =
      if e ∣ x.val then (e : ℂ) else 0 := by
    intro x
    have h3 : ∑ ξ : ZMod n with l ∣ ξ.val, (stdAddChar (x * ξ) : ℂ) =
        ∑ t : ZMod e, stdAddChar (t * ZMod.castHom hen (ZMod e) x) := by
      refine Finset.sum_bij' (fun ξ _ => ((ξ.val / l : ℕ) : ZMod e))
        (fun t _ => ((l * t.val : ℕ) : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro t _
        have h4 : l * t.val < n := by
          rw [hnl]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hl0
        rw [Finset.mem_filter, ZMod.val_natCast_of_lt h4]
        exact ⟨Finset.mem_univ _, dvd_mul_right _ _⟩
      · intro ξ hξ
        have h5 := (Finset.mem_filter.1 hξ).2
        have h6 : ξ.val / l < e := Nat.div_lt_of_lt_mul (hnl ▸ ξ.val_lt)
        rw [ZMod.val_natCast_of_lt h6, Nat.mul_div_cancel' h5, ZMod.natCast_zmod_val]
      · intro t _
        have h4 : l * t.val < n := by
          rw [hnl]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hl0
        rw [ZMod.val_natCast_of_lt h4, Nat.mul_div_cancel_left _ hl0, ZMod.natCast_zmod_val]
      · intro ξ hξ
        have h5 := (Finset.mem_filter.1 hξ).2
        conv_lhs => rw [eq_intCast_mul_of_dvd h5]
        rw [stdAddChar_mul_mul hnl hen, mul_comm]
        norm_cast
    rw [h3, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar e), ZMod.card]
    have h7 : ZMod.castHom hen (ZMod e) x = 0 ↔ e ∣ x.val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    simp only [h7]
    push_cast
    rfl
  rw [h1, ← Complex.ofReal_inj, Complex.ofReal_sum]
  have h8 : ∀ ξ : ZMod n, ((Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) : ℝ) : ℂ) =
      ∑ x ∈ A ×ˢ A, stdAddChar ((x.1 - x.2) * ξ) := by
    intro ξ
    rw [← Complex.mul_conj, map_sum, mul_comm, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h8]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pairsDvd]
  push_cast
  ring

/-- A pair of a spectrum gives a divisor of the mask. -/
theorem pairsGcd_eq_zero {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) {g : ℕ}
    (hg : g ≠ n) (hd : ¬ cyclotomic (n / g) ℤ ∣ setMaskPoly A) : pairsGcd B g = 0 := by
  unfold pairsGcd
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx h1
  obtain ⟨hb, hb'⟩ := Finset.mem_product.1 hx
  refine hd (h1 ▸ cyclotomic_dvd_of_isSpectralPair h hb hb' fun h2 => hg ?_)
  rw [← h1, h2, sub_self, ZMod.val_zero, Nat.gcd_zero_left]

end Counts

section Classes

variable {n : ℕ} [NeZero n]

/-- The pairs that agree modulo `s` are counted by the classes modulo `s`. -/
theorem pairsDvd_eq_sum_sq {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A s = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card ^ 2 := by
  classical
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs (NeZero.pos n)
  unfold pairsDvd
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x.1.val % s) (t := Finset.range s)
    fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hs0))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, dvd_val_sub_iff hs]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩
    exact ⟨⟨ha, h2⟩, hb, h1 ▸ h2⟩
  · rintro ⟨⟨ha, h1⟩, hb, h2⟩
    exact ⟨⟨⟨ha, hb⟩, h1.trans h2.symm⟩, h1⟩

theorem card_eq_sum_class_of_dvd {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    A.card = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_range.2
    (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hs (NeZero.pos n))))

/-- **Reduction modulo a prime.** Let `s` divide `n`, `p` a prime that does not divide `s`. If for
every `d > 1` dividing `s` some `Φ_{p^i d}` divides the mask of `A`, the classes of `A` modulo `s`
have the same number of points modulo `p`. -/
theorem card_class_modEq {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)}
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) :
    ∃ c : ZMod p, ∀ y < s, (((A.filter fun a => a.val % s = y).card : ℕ) : ZMod p) = c := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs (NeZero.pos n)
  have hdvd : ∀ d ∈ s.divisors.erase 1,
      cyclotomic d (ZMod p) ∣ (setMaskPoly A).map (Int.castRingHom (ZMod p)) := by
    intro d hd
    obtain ⟨i, hi⟩ := h d hd
    have h2 := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hi
    rw [map_cyclotomic] at h2
    refine Dvd.dvd.trans ?_ h2
    have hpd : ¬ p ∣ d := fun h3 => hps (h3.trans
      (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)))
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [pow_zero, one_mul]
    · rw [cyclotomic_mul_prime_pow_eq (ZMod p) hpd h0]
      exact dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hp.one_lt (by lia)))
  have hsq : Squarefree (X ^ s - 1 : (ZMod p)[X]) := by
    refine (X_pow_sub_one_separable_iff.2 ?_).squarefree
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hgeom : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]) ∣
      (setMaskPoly A).map (Int.castRingHom (ZMod p)) := by
    rw [← prod_cyclotomic_eq_geom_sum hs0]
    refine Finset.prod_dvd_of_isRelPrime ?_ hdvd
    intro d hd d' hd' hdd
    rw [← prod_cyclotomic_eq_X_pow_sub_one hs0] at hsq
    have hdm := Finset.mem_of_mem_erase hd
    have hdm' := Finset.mem_erase.2 ⟨hdd.symm, Finset.mem_of_mem_erase hd'⟩
    rw [← Finset.mul_prod_erase _ _ hdm, ← Finset.mul_prod_erase _ _ hdm', ← mul_assoc] at hsq
    exact (squarefree_mul_iff.1 (hsq.squarefree_of_dvd (dvd_mul_right _ _))).1
  set P : (ZMod p)[X] := ∑ a ∈ A, X ^ (a.val % s) with hP
  have hPd : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]) ∣ P := by
    have h1 : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]) ∣
        (setMaskPoly A).map (Int.castRingHom (ZMod p)) - P := by
      rw [setMaskPoly_def, Polynomial.map_sum, hP, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun b _ => ?_
      rw [Polynomial.map_pow, map_X]
      have h2 : (X : (ZMod p)[X]) ^ s - 1 ∣ X ^ b.val - X ^ (b.val % s) := by
        conv_rhs => rw [← Nat.mod_add_div b.val s, Nat.add_mul_mod_self_left, Nat.mod_mod, pow_add,
          pow_mul]
        have h3 : (X : (ZMod p)[X]) ^ s - 1 ∣ (X ^ s) ^ (b.val / s) - 1 := by
          simpa using sub_dvd_pow_sub_pow (X ^ s : (ZMod p)[X]) 1 (b.val / s)
        rw [show (X : (ZMod p)[X]) ^ (b.val % s) * (X ^ s) ^ (b.val / s) - X ^ (b.val % s) =
          X ^ (b.val % s) * ((X ^ s) ^ (b.val / s) - 1) by ring]
        exact h3.mul_left _
      refine Dvd.dvd.trans ⟨X - 1, ?_⟩ h2
      rw [geom_sum_mul]
    exact (dvd_sub_right hgeom).1 h1
  have hcoeff : ∀ i, P.coeff i = ((A.filter fun a => a.val % s = i).card : ZMod p) := by
    intro i
    rw [hP, finsetSum_coeff]
    simp only [coeff_X_pow, eq_comm (a := i)]
    rw [Finset.sum_boole]
  obtain ⟨c, hc⟩ := hPd
  have hmon : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).Monic := monic_geom_sum_X hs0.ne'
  have hgc : ∀ i < s, (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).coeff i = 1 := by
    intro i hi
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨0, fun y _ => by rw [← hcoeff, hc, mul_zero, coeff_zero]⟩
  have hdegP : P.natDegree ≤ s - 1 := by
    refine (natDegree_sum_le_of_forall_le _ _ fun a _ => ?_)
    rw [natDegree_X_pow]
    have := Nat.mod_lt a.val hs0
    lia
  have hdegG : s - 1 ≤ (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).natDegree :=
    le_natDegree_of_ne_zero (by rw [hgc _ (by lia)]; exact one_ne_zero)
  have hcdeg : c.natDegree = 0 := by
    have := hmon.natDegree_mul' hc0
    rw [← hc] at this
    lia
  refine ⟨c.coeff 0, fun y hy => ?_⟩
  rw [← hcoeff, hc, eq_C_of_natDegree_eq_zero hcdeg, coeff_mul_C, hgc y hy, one_mul, coeff_C_zero]

/-- The same when `p` divides the size: the classes have a multiple of `p` points, so many pairs
agree modulo `s`. The bound is sharp when the classes have `α` or `α + p` points. -/
theorem le_pairsDvd_add {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)} (hpA : p ∣ A.card)
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) {α : ℕ}
    (hα : p ∣ α) : (2 * α + p) * A.card ≤ pairsDvd A s + s * (α * (α + p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  have h1 := congrArg (Nat.cast (R := ZMod p)) (card_eq_sum_class_of_dvd hs A)
  rw [Nat.cast_sum, Finset.sum_congr rfl fun y hy => hc y (Finset.mem_range.1 hy),
    (ZMod.natCast_eq_zero_iff _ _).2 hpA, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have hc0 : c = 0 := (mul_eq_zero.1 h1.symm).resolve_left fun h2 =>
    hps ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have h3 : s * (α * (α + p)) = ∑ _y ∈ Finset.range s, α * (α + p) := by simp
  rw [pairsDvd_eq_sum_sq hs, card_eq_sum_class_of_dvd hs A, Finset.mul_sum, h3,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  have h2 := hc y (Finset.mem_range.1 hy)
  rw [hc0, ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨u, hu⟩ := h2
  obtain ⟨w, rfl⟩ := hα
  rw [hu]
  rcases Nat.lt_or_ge w u with h4 | h4
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h4
    nlinarith [Nat.zero_le (p * p * (t * (t + 1)))]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h4
    nlinarith [Nat.zero_le (p * p * (t * (t + 1)))]

/-- The classes modulo the cofactor of a prime are small. -/
theorem pairsDvd_le {p k r : ℕ} [NeZero (p ^ k * r)] (hp : p.Prime) (hr : 0 < r)
    (hpr : p.Coprime r) {A B : Finset (ZMod (p ^ k * r))} (h : ZMod.IsSpectralPair A B) {v : ℕ}
    (hv : ¬ p ^ (v + 1) ∣ A.card) : pairsDvd B r ≤ p ^ v * A.card := by
  rw [pairsDvd_eq_sum_sq (dvd_mul_left r _), h.card_eq,
    card_eq_sum_class_of_dvd (dvd_mul_left r (p ^ k)) B, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sq]
  refine Nat.mul_le_mul_right _ ((card_class_le hp hr hpr h y).trans
    (Nat.pow_le_pow_right hp.pos ?_))
  by_contra h1
  exact hv ((pow_dvd_pow p (by lia)).trans (pow_card_levels_dvd hp (dvd_mul_right _ r) A))

/-- **Standard complements.** If no difference of `A` has the greatest common divisor of a
difference of the standard set of `S`, and the sizes multiply to `n`, then `A` tiles. -/
theorem exists_isTiling_of_pairsGcd_eq_zero {A : Finset (ZMod n)} (hA : A.Nonempty) {S : Finset ℕ}
    (hS : S ⊆ n.divisors.filter IsPrimePow) (hcard : A.card * ∏ s ∈ S, s.minFac = n)
    (h : ∀ g ∈ n.divisors.erase n, (∀ p ∈ n.primeFactors, ∀ v, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g →
      p ^ (v + 1) ∣ n → p ^ (v + 1) ∈ S) → pairsGcd A g = 0) : ∃ C, IsTiling A C := by
  classical
  have hself : ∀ X : Finset (ZMod n), X.Nonempty → n ∈ divSet X := by
    rintro X ⟨x, hx⟩
    exact mem_divSet_iff.2 ⟨x, hx, x, hx, by rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left]⟩
  have hc := card_spectrumStandardSet hS
  refine ⟨spectrumStandardSet n S,
    isTiling_iff_card_mul_and_divSet_inter.2 ⟨by rw [hc, hcard], ?_⟩⟩
  refine Finset.Subset.antisymm (fun g hg => ?_) (Finset.singleton_subset_iff.2
    (Finset.mem_inter.2 ⟨hself _ hA, hself _ (Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => by
      rw [← hc, h0, mul_zero] at hcard; exact NeZero.ne n hcard.symm))⟩))
  rw [Finset.mem_singleton]
  by_contra hne
  obtain ⟨hgA, hgC⟩ := Finset.mem_inter.1 hg
  obtain ⟨hgn, hall⟩ := mem_divSet_spectrumStandardSet_iff.1 hgC
  have hg0 : g ≠ 0 := fun h0 => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ hgn))
  have h0 := h g (Finset.mem_erase.2 ⟨hne, Nat.mem_divisors.2 ⟨hgn, NeZero.ne n⟩⟩)
    fun p hp v h1 h2 h3 => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [hpp.pow_dvd_iff_le_factorization hg0] at h1 h2
      rw [hpp.pow_dvd_iff_le_factorization (NeZero.ne n)] at h3
      have h4 : v = g.factorization p := by lia
      rcases hall p hp with h5 | h5
      · lia
      · rwa [h4]
  obtain ⟨x, hx, x', hx', hxx⟩ := mem_divSet_iff.1 hgA
  rw [pairsGcd, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mk_mem_product hx hx') hxx

end Classes

end TilingCanons
