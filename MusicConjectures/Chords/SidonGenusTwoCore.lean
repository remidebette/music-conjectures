module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Polynomial.Quotient
public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary

/-!
# Unified genus-2 hyperelliptic coordinate ring via `QuadraticAlgebra F[X] f b`

Characteristic-free core shared by `SidonGenusTwo.lean` (`b = 0`, odd characteristic) and
`SidonGenusTwoChar2Gen.lean` (`b = h`, characteristic `2`, with `SidonGenusTwoChar2.lean` as
its `h = 1` specialisation).

The coordinate ring of a genus-2 curve `C : y² - b(x) y = f(x)` with `deg f = 5` and `deg b ≤ 2`
is directly Mathlib's `QuadraticAlgebra F[X] f b` (`ω² = f + b ω`), reusing Mathlib's `CommRing`,
`Algebra F[X]`, `Module.Finite F[X]`, `star`, `StarRing`, `starAlgEquiv`, `norm`, `trace`,
`algebraMap_norm_eq_mul_star`, `algebraMap_trace_eq_add_star`, `isUnit_iff_norm_isUnit`, and
`QuadraticAlgebra.isIntegral_of_trace_mem_range_of_norm_mem_range`.

Because `deg(b r s) ≤ 2 + deg r + deg s < max(2 deg r, 5 + 2 deg s)` whenever `s ≠ 0`, the norm
`N(r + s ω) = r² + b r s - f s²` obeys the same strict parity law in **every** characteristic:

1. **Integrality & Dedekind domain (`isDomain_of_deg`, `isIntegrallyClosed_of_dvd`,
   `isDedekindDomain_of_isIntegrallyClosed`).**
2. **Mumford ideals & smoothness (`pointIdeal_mul_conj`)** under the unified smoothness predicate
   `IsSmooth f b`.
3. **Exact Babai–Sós Sidon set (`exists_isBabaiSosSidon_classGroup`)** of size
   `#{x ∈ F | ∃ y : F, y² = b(x) y + f(x)}`.
4. **Cantor reduction & `4 q²` order bound (`exists_reduced_mumford_rep`,
   `finite_and_natCard_classGroup_le`).**
5. **Rational `2`-torsion & Klein four-group (`orderOf_pointIdeal_eq_two`,
   `exists_klein_four_subgroup`).**

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878), Theorem 1 p. 1: the image
  of a curve of genus at least 2 in its Jacobian is a Sidon set, and a symmetric Sidon set when the
  curve is hyperelliptic.
* A. J. Menezes, Y.-H. Wu, R. J. Zuccherato, *An elementary introduction to hyperelliptic curves*
  (1996), [text](https://cpsc.ucalgary.ca/~rscheidl/pims/handouts/MenezesWuZuccherato.pdf), for a
  curve `v² + h(u) v = f(u)` in any characteristic (here `h = -b`): Theorem 42 p. 18 (the
  representation of a semi-reduced divisor by a pair of polynomials, due to Mumford), Theorem 47
  p. 20 (each class has a unique reduced divisor), Algorithm 2 p. 25 and Theorem 51 p. 26 (the
  reduction step, due to Cantor and, for `h ≠ 0`, Koblitz), Corollary 55 p. 30
  (`(√q - 1) ^ (2 g) ≤ #J ≤ (√q + 1) ^ (2 g)`). The bound `4 q²` proved here is a count of reduced
  pairs; for `q ≥ 7` it also follows from that corollary.
* S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge Univ. Press (2012), chapter
  10 in the author's version 2.0,
  [text](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch10.pdf): Lemma 10.3.5 p. 213, and
  p. 214 for the ideal `(u(x), y - v(x))` of the affine coordinate ring that stands for the
  divisor.
* D. G. Cantor, *Computing in the Jacobian of a hyperelliptic curve*, Math. Comp. 48 (1987),
  95–101, for `v² = f(u)` in characteristic not 2: the pairs `(a, b)` with `deg b < deg a` and
  `a ∣ b² - f`, reduced when `deg a ≤ g` (pp. 96–97), and the reduction step `a' = (f - b²) / a`,
  `b' ≡ -b mod a'` (p. 99).
* D. Mumford, *Tata Lectures on Theta II*, Birkhäuser (1984), chapter IIIa §1, Proposition 1.2
  p. 3.19, for `s² = f(t)` over the complex numbers: the divisors of `ν` points correspond to the
  triples `(U, V, W)` with `f - V² = U W`, and the ideal `(U(t), s - V(t))` defines the divisor.
-/

@[expose] public section

open Polynomial Finset
open scoped nonZeroDivisors

namespace SidonGenusTwoCore

noncomputable section

variable {F : Type*} [Field F]

/-- Unified coordinate ring `F[X][ω] / (ω² - b(X) ω - f(X))` as Mathlib's `QuadraticAlgebra`. -/
abbrev HypRing (f b : F[X]) : Type _ := QuadraticAlgebra F[X] f b

/-- Unified affine smoothness predicate for `y² = b(x) y + f(x)`: at every ramified point
(`2 y - b(x) = 0`), the partial derivative `f'(x) + b'(x) y` is nonzero. -/
def IsSmooth (f b : F[X]) : Prop :=
  ∀ x y : F, y ^ 2 = b.eval x * y + f.eval x → 2 * y - b.eval x = 0 →
    f.derivative.eval x + b.derivative.eval x * y ≠ 0

namespace HypRing

variable {f b : F[X]}

/-- Canonical embedding `F[X] →+* HypRing f b` (equal to `algebraMap F[X] (HypRing f b)`). -/
abbrev ofPoly (f b : F[X]) : F[X] →+* HypRing f b := algebraMap F[X] (HypRing f b)

/-- The canonical curve generator `ω` satisfying `ω² = f + b ω`. -/
abbrev Y (f b : F[X]) : HypRing f b := QuadraticAlgebra.omega

/-- Conjugation as a ring homomorphism `HypRing f b →+* HypRing f b`. -/
abbrev starHom (f b : F[X]) : HypRing f b →+* HypRing f b :=
  (QuadraticAlgebra.starAlgEquiv (R := F[X]) (a := f) (b := b)).toRingHom

lemma ofPoly_injective : Function.Injective (ofPoly f b) :=
  fun _ _ h => congrArg QuadraticAlgebra.re h

@[simp] lemma norm_mk (r s : F[X]) :
    (⟨r, s⟩ : HypRing f b).norm = r * r + b * r * s - f * s * s := rfl

lemma norm_eq (z : HypRing f b) :
    z.norm = z.re ^ 2 + b * z.re * z.im - f * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- **Universal strict parity law for `deg f = 5`, `deg b ≤ 2` (any characteristic):**
for every nonzero `z ∈ HypRing f b`, `norm z ≠ 0`; if `z.im = 0` then `deg (norm z) = 2 deg z.re`;
if `z.im ≠ 0` then `deg (norm z) ≥ 5` and `deg (norm z)` is odd. -/
lemma norm_ne_zero_and_deg (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    {z : HypRing f b} (hz : z ≠ 0) :
    z.norm ≠ 0 ∧
      (z.im = 0 → z.norm.natDegree = 2 * z.re.natDegree) ∧
      (z.im ≠ 0 → 5 ≤ z.norm.natDegree) := by
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  by_cases him : z.im = 0
  · have hre : z.re ≠ 0 := fun h0 => hz (QuadraticAlgebra.ext h0 him)
    have hn : z.norm = z.re * z.re := by simp [QuadraticAlgebra.norm_def, him]
    have hdeg : z.norm.natDegree = 2 * z.re.natDegree := by
      rw [hn, natDegree_mul hre hre]; omega
    exact ⟨by rw [hn]; exact mul_ne_zero hre hre, fun _ => hdeg, fun h => absurd him h⟩
  · have hfim_ne : -(f * z.im ^ 2) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero hf0 (pow_ne_zero 2 him))
    have hfim_deg : (-(f * z.im ^ 2)).natDegree = 5 + 2 * z.im.natDegree := by
      rw [natDegree_neg, natDegree_mul hf0 (pow_ne_zero 2 him), hf, natDegree_pow]
    have hn : z.norm = z.re ^ 2 + b * z.re * z.im + -(f * z.im ^ 2) := by
      rw [norm_eq]; ring
    by_cases hre : z.re = 0
    · have hn0 : z.norm = -(f * z.im ^ 2) := by rw [hn, hre]; ring
      refine ⟨by rw [hn0]; exact hfim_ne, fun h => absurd h him, ?_⟩
      intro _; rw [hn0, hfim_deg]; omega
    · have hre2_deg : (z.re ^ 2).natDegree = 2 * z.re.natDegree := by rw [natDegree_pow]
      have hmid_le : (b * z.re * z.im).natDegree ≤ 2 + z.re.natDegree + z.im.natDegree :=
        (natDegree_mul_le).trans (Nat.add_le_add_right
          ((natDegree_mul_le).trans (Nat.add_le_add_right hb _)) _)
      by_cases hcmp : z.re.natDegree ≤ z.im.natDegree + 2
      · have hrest_lt : (z.re ^ 2 + b * z.re * z.im).natDegree < (-(f * z.im ^ 2)).natDegree := by
          rw [hfim_deg]
          have h1 : (z.re ^ 2).natDegree < 5 + 2 * z.im.natDegree := by omega
          have h2 : (b * z.re * z.im).natDegree < 5 + 2 * z.im.natDegree := by omega
          exact (natDegree_add_le (z.re ^ 2) (b * z.re * z.im)).trans_lt (max_lt h1 h2)
        have hdeg : z.norm.natDegree = 5 + 2 * z.im.natDegree := by
          rw [hn, natDegree_add_eq_right_of_natDegree_lt hrest_lt, hfim_deg]
        exact ⟨fun h0 => by rw [h0, natDegree_zero] at hdeg; omega,
          fun h => absurd h him, fun _ => by rw [hdeg]; omega⟩
      · have hrest_lt : (b * z.re * z.im + -(f * z.im ^ 2)).natDegree < (z.re ^ 2).natDegree := by
          rw [hre2_deg]
          have h1 : (b * z.re * z.im).natDegree < 2 * z.re.natDegree := by omega
          have h2 : (-(f * z.im ^ 2)).natDegree < 2 * z.re.natDegree := by omega
          exact (natDegree_add_le (b * z.re * z.im) (-(f * z.im ^ 2))).trans_lt (max_lt h1 h2)
        have hdeg : z.norm.natDegree = 2 * z.re.natDegree := by
          rw [hn, add_assoc, natDegree_add_eq_left_of_natDegree_lt hrest_lt, hre2_deg]
        exact ⟨fun h0 => by rw [h0, natDegree_zero] at hdeg; omega,
          fun h => absurd h him, fun _ => by rw [hdeg]; omega⟩

lemma norm_eq_zero_iff (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) {z : HypRing f b} :
    z.norm = 0 ↔ z = 0 :=
  ⟨fun h0 => by_contra fun hz => (norm_ne_zero_and_deg hb hf hz).1 h0,
   fun h => by rw [h, QuadraticAlgebra.norm_zero]⟩

lemma isDomain_of_deg (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) :
    IsDomain (HypRing f b) := by
  have : NoZeroDivisors (HypRing f b) :=
    ⟨fun {x y} hxy => by
      have hnm : x.norm * y.norm = 0 := by rw [← map_mul, hxy, QuadraticAlgebra.norm_zero]
      exact (mul_eq_zero.1 hnm).imp (norm_eq_zero_iff hb hf).1 (norm_eq_zero_iff hb hf).1⟩
  exact NoZeroDivisors.to_isDomain _

lemma isUnit_iff_const (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) {z : HypRing f b} :
    IsUnit z ↔ z.im = 0 ∧ z.re.natDegree = 0 ∧ z.re ≠ 0 := by
  constructor
  · intro hu
    have hnu : IsUnit z.norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.1 hu
    have hdeg0 : z.norm.natDegree = 0 := natDegree_eq_zero_of_isUnit hnu
    have hz_ne : z ≠ 0 := hu.ne_zero
    have him : z.im = 0 := by
      by_contra h; have := (norm_ne_zero_and_deg hb hf hz_ne).2.2 h; omega
    have hre_deg : z.re.natDegree = 0 := by
      have := (norm_ne_zero_and_deg hb hf hz_ne).2.1 him; omega
    exact ⟨him, hre_deg, fun h0 => hz_ne (QuadraticAlgebra.ext h0 him)⟩
  · rintro ⟨him, hdeg, hne⟩
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    have hre : z.re = C (z.re.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hre_u : IsUnit z.re := by
      rw [hre]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 => hne (by rw [hre, h0, map_zero]))
    have hn : z.norm = z.re * z.re := by simp [QuadraticAlgebra.norm_def, him]
    rw [hn]; exact hre_u.mul hre_u

lemma algebra_isIntegral : Algebra.IsIntegral F[X] (HypRing f b) :=
  ⟨fun z => QuadraticAlgebra.isIntegral_of_trace_mem_range_of_norm_mem_range
    ⟨z.trace, rfl⟩ ⟨z.norm, rfl⟩⟩

/-- Unified integral closure criterion: `HypRing f b` is integrally closed in its fraction field
whenever `d ∣ 2 r + b s` and `d² ∣ r² + b r s - f s²` force `d ∣ r` and `d ∣ s`. -/
theorem isIntegrallyClosed_of_dvd (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hdvd : ∀ (d r s : F[X]), d ≠ 0 → d ∣ 2 * r + b * s →
      d ^ 2 ∣ r ^ 2 + b * r * s - f * s ^ 2 → d ∣ r ∧ d ∣ s) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    IsIntegrallyClosed (HypRing f b) := by
  classical
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : Algebra.IsIntegral F[X] (HypRing f b) := algebra_isIntegral
  refine (isIntegrallyClosed_iff (FractionRing (HypRing f b))).2 ?_
  intro z hz
  let ι : HypRing f b →+* FractionRing (HypRing f b) :=
    algebraMap (HypRing f b) (FractionRing (HypRing f b))
  have hinj_ι : Function.Injective ι := IsFractionRing.injective (HypRing f b) _
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (HypRing f b)) z
  have hy_ne : (y : HypRing f b) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 y.2
  set d : F[X] := (y : HypRing f b).norm
  have hd_ne : d ≠ 0 := mt (norm_eq_zero_iff hb hf).1 hy_ne
  set w : HypRing f b := x * star (y : HypRing f b)
  have hzw : z * ι (ofPoly f b d) = ι w := by
    have hd_eq : ofPoly f b d = (y : HypRing f b) * star (y : HypRing f b) :=
      QuadraticAlgebra.algebraMap_norm_eq_mul_star (y : HypRing f b)
    rw [hd_eq, map_mul, ← mul_assoc, hxy, ← map_mul]
  have hz_int : IsIntegral F[X] z := isIntegral_trans (R := F[X]) _ hz
  have hstar_nzd : nonZeroDivisors (HypRing f b) ≤
      Submonoid.comap (starHom f b).toMonoidHom (nonZeroDivisors (HypRing f b)) :=
    fun _ hr => QuadraticAlgebra.star_mem_nonZeroDivisors hr
  let σ : FractionRing (HypRing f b) →+* FractionRing (HypRing f b) :=
    IsLocalization.map (FractionRing (HypRing f b)) (starHom f b) hstar_nzd
  have hσ_map : ∀ r : HypRing f b, σ (ι r) = ι (star r) := fun r =>
    IsLocalization.map_eq hstar_nzd r
  have hσ_poly : ∀ q : F[X], σ (ι (ofPoly f b q)) = ι (ofPoly f b q) := fun q => by
    rw [hσ_map]; congr 1
    exact (QuadraticAlgebra.starAlgEquiv (R := F[X]) (a := f) (b := b)).commutes q
  obtain ⟨p, hpm, hpz⟩ := hz_int
  have hσz_int : IsIntegral F[X] (σ z) := by
    refine ⟨p, hpm, ?_⟩
    have hcomm : σ.comp (algebraMap F[X] (FractionRing (HypRing f b))) =
        algebraMap F[X] (FractionRing (HypRing f b)) :=
      RingHom.ext fun q => hσ_poly q
    calc eval₂ (algebraMap F[X] (FractionRing (HypRing f b))) (σ z) p
        = eval₂ (σ.comp (algebraMap F[X] (FractionRing (HypRing f b)))) (σ z) p := by rw [hcomm]
      _ = σ (eval₂ (algebraMap F[X] (FractionRing (HypRing f b))) z p) := (hom_eval₂ p _ σ z).symm
      _ = 0 := by rw [hpz, map_zero]
  have hz_int' : IsIntegral F[X] z := ⟨p, hpm, hpz⟩
  let j : F[X] →+* FractionRing (HypRing f b) := ι.comp (ofPoly f b)
  let κ : FractionRing F[X] →+* FractionRing (HypRing f b) :=
    IsLocalization.lift (M := nonZeroDivisors F[X]) (g := j) (fun q => by
      have hne : j q ≠ 0 := fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.1 q.2 (ofPoly_injective (hinj_ι (by simpa [j] using h0)))
      exact isUnit_iff_ne_zero.2 hne)
  have hκ_poly : ∀ q : F[X], κ (algebraMap F[X] (FractionRing F[X]) q) = ι (ofPoly f b q) :=
    fun q => IsLocalization.lift_eq _ q
  have hκ_int : ∀ {s : FractionRing F[X]}, IsIntegral F[X] (κ s) →
      ∃ q : F[X], κ s = ι (ofPoly f b q) := by
    intro s hs
    obtain ⟨q, hqm, hq0⟩ := hs
    have hs_int : IsIntegral F[X] s := ⟨q, hqm, κ.injective (by
      rw [map_zero]
      have hcomm : κ.comp (algebraMap F[X] (FractionRing F[X])) =
          algebraMap F[X] (FractionRing (HypRing f b)) :=
        RingHom.ext fun r => hκ_poly r
      rw [hom_eval₂, hcomm]; exact hq0)⟩
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing F[X])).1 inferInstance hs_int
    exact ⟨r, by rw [← hr, hκ_poly]⟩
  have hd_ι_ne : ι (ofPoly f b d) ≠ 0 := fun h0 =>
    hd_ne (ofPoly_injective (hinj_ι (by simpa using h0)))
  have hσ_z : σ z * ι (ofPoly f b d) = ι (star w) := by
    have := congrArg σ hzw
    simpa [map_mul, hσ_poly, hσ_map] using this
  have hdK_ne : algebraMap F[X] (FractionRing F[X]) d ≠ 0 := fun h0 =>
    hd_ne (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa using h0))
  have hd2K_ne : algebraMap F[X] (FractionRing F[X]) (d ^ 2) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero 2 hdK_ne
  -- 1. `d ∣ trace w` from `z + σ z = trace w / d`.
  let sSum : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) w.trace * (algebraMap F[X] (FractionRing F[X]) d)⁻¹
  have hsum_eq : z + σ z = κ sSum := by
    apply mul_right_cancel₀ hd_ι_ne
    rw [add_mul, hzw, hσ_z, ← map_add, ← hκ_poly d, ← map_mul]
    have hs : sSum * algebraMap F[X] (FractionRing F[X]) d =
        algebraMap F[X] (FractionRing F[X]) w.trace := by
      dsimp only [sSum]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
    rw [hs, hκ_poly, ← QuadraticAlgebra.algebraMap_trace_eq_add_star w]
  have hd_tr : d ∣ 2 * w.re + b * w.im := by
    have hsi : IsIntegral F[X] (κ sSum) := by rw [← hsum_eq]; exact IsIntegral.add hz_int' hσz_int
    obtain ⟨r, hr⟩ := hκ_int hsi
    have hmul : ι (ofPoly f b w.trace) = ι (ofPoly f b (r * d)) := by
      calc ι (ofPoly f b w.trace)
          = κ (algebraMap F[X] (FractionRing F[X]) w.trace) := (hκ_poly _).symm
        _ = κ (sSum * algebraMap F[X] (FractionRing F[X]) d) := by
              congr 1; dsimp only [sSum]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
        _ = κ sSum * κ (algebraMap F[X] (FractionRing F[X]) d) := map_mul κ _ _
        _ = ι (ofPoly f b r) * ι (ofPoly f b d) := by rw [hr, hκ_poly]
        _ = ι (ofPoly f b (r * d)) := by rw [← map_mul, ← map_mul]
    exact ⟨r, by
      have := ofPoly_injective (hinj_ι hmul)
      rw [QuadraticAlgebra.trace_def] at this; linear_combination this⟩
  -- 2. `d² ∣ norm w` from `z * σ z = norm w / d²`.
  let sProd : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) w.norm * (algebraMap F[X] (FractionRing F[X]) (d ^ 2))⁻¹
  have hprod_eq : z * σ z = κ sProd := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd_ι_ne)
    calc z * σ z * (ι (ofPoly f b d)) ^ 2
        = (z * ι (ofPoly f b d)) * (σ z * ι (ofPoly f b d)) := by ring
      _ = ι (w * star w) := by rw [hzw, hσ_z, ← map_mul]
      _ = ι (ofPoly f b w.norm) := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star w]
      _ = κ sProd * (ι (ofPoly f b d)) ^ 2 := by
        rw [← map_pow, ← map_pow, ← hκ_poly (d ^ 2), ← map_mul]
        have hs : sProd * algebraMap F[X] (FractionRing F[X]) (d ^ 2) =
            algebraMap F[X] (FractionRing F[X]) w.norm := by
          dsimp only [sProd]; rw [mul_assoc, inv_mul_cancel₀ hd2K_ne, mul_one]
        rw [hs, hκ_poly]
  have hd2_n : d ^ 2 ∣ w.re ^ 2 + b * w.re * w.im - f * w.im ^ 2 := by
    have hpi : IsIntegral F[X] (κ sProd) := by rw [← hprod_eq]; exact IsIntegral.mul hz_int' hσz_int
    obtain ⟨r, hr⟩ := hκ_int hpi
    have hmul : ι (ofPoly f b w.norm) = ι (ofPoly f b (r * d ^ 2)) := by
      calc ι (ofPoly f b w.norm)
          = κ (algebraMap F[X] (FractionRing F[X]) w.norm) := (hκ_poly _).symm
        _ = κ (sProd * algebraMap F[X] (FractionRing F[X]) (d ^ 2)) := by
              congr 1; dsimp only [sProd]; rw [mul_assoc, inv_mul_cancel₀ hd2K_ne, mul_one]
        _ = κ sProd * κ (algebraMap F[X] (FractionRing F[X]) (d ^ 2)) := map_mul κ _ _
        _ = ι (ofPoly f b r) * ι (ofPoly f b (d ^ 2)) := by rw [hr, hκ_poly]
        _ = ι (ofPoly f b (r * d ^ 2)) := by rw [← map_mul, ← map_mul]
    exact ⟨r, by
      have := ofPoly_injective (hinj_ι hmul)
      rw [norm_eq] at this; linear_combination this⟩
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hdvd d w.re w.im hd_ne hd_tr hd2_n
  refine ⟨⟨a₀, b₀⟩, ?_⟩
  apply mul_right_cancel₀ hd_ι_ne
  rw [hzw, ← map_mul]
  congr 1
  exact QuadraticAlgebra.ext (by simp [ha₀, mul_comm]) (by simp [hb₀, mul_comm])

theorem isDedekindDomain_of_isIntegrallyClosed (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b)) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    IsDedekindDomain (HypRing f b) := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsIntegrallyClosed (HypRing f b) := hic
  have : Algebra.IsIntegral F[X] (HypRing f b) := algebra_isIntegral
  have : IsNoetherianRing (HypRing f b) := Algebra.FiniteType.isNoetherianRing F[X] _
  have : Ring.DimensionLEOne (HypRing f b) := Ring.DimensionLEOne.of_isIntegral F[X] _
  exact { }

/-! ## Mumford ideals and conjugation -/

/-- Mumford ideal `(u, ω - v)` in `HypRing f b`. -/
def mumfordIdeal (u v : F[X]) : Ideal (HypRing f b) :=
  Ideal.span {⟨u, 0⟩, ⟨-v, 1⟩}

/-- Ideal `I_{(x, y)} = (X - x, ω - y)` attached to an affine point `(x, y)` on
`y² = b(x) y + f(x)`. -/
def pointIdeal (x y : F) : Ideal (HypRing f b) :=
  mumfordIdeal (X - C x) (C y)

lemma mumfordIdeal_ne_zero {u v : F[X]} (hu : u ≠ 0) :
    (mumfordIdeal u v : Ideal (HypRing f b)) ≠ 0 := by
  intro h0
  have hmem : (⟨u, 0⟩ : HypRing f b) ∈ (mumfordIdeal u v : Ideal (HypRing f b)) :=
    Ideal.subset_span (by simp)
  rw [h0] at hmem; change (⟨u, 0⟩ : HypRing f b) ∈ (⊥ : Ideal (HypRing f b)) at hmem
  rw [Ideal.mem_bot] at hmem; exact hu (congrArg QuadraticAlgebra.re hmem)

lemma pointIdeal_ne_zero (x y : F) : (pointIdeal x y : Ideal (HypRing f b)) ≠ 0 :=
  mumfordIdeal_ne_zero (X_sub_C_ne_zero x)

lemma mumfordIdeal_eq_of_dvd_sub {u v v' : F[X]} (hd : u ∣ v - v') :
    (mumfordIdeal u v : Ideal (HypRing f b)) = mumfordIdeal u v' := by
  obtain ⟨q, hq⟩ := hd
  refine le_antisymm ?_ ?_
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨-v, 1⟩ : HypRing f b) = ⟨-v', 1⟩ + ⟨-q, 0⟩ * ⟨u, 0⟩ :=
        QuadraticAlgebra.ext (by simp; linear_combination -hq) (by simp)
      rw [this]; exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨-v', 1⟩ : HypRing f b) = ⟨-v, 1⟩ + ⟨q, 0⟩ * ⟨u, 0⟩ :=
        QuadraticAlgebra.ext (by simp; linear_combination hq) (by simp)
      rw [this]; exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

lemma mumfordIdeal_map_star (p q : F[X]) :
    (mumfordIdeal p q : Ideal (HypRing f b)).map (starHom f b) = mumfordIdeal p (b - q) := by
  have hneg : starHom f b ⟨-q, 1⟩ = -(⟨-(b - q), 1⟩ : HypRing f b) :=
    QuadraticAlgebra.ext (by simp [starHom]; ring) (by simp [starHom])
  have hfix : starHom f b ⟨p, 0⟩ = ⟨p, 0⟩ :=
    QuadraticAlgebra.ext (by simp [starHom]) (by simp [starHom])
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · change starHom f b ⟨p, 0⟩ ∈ mumfordIdeal p (b - q)
      rw [hfix]; exact Ideal.subset_span (by simp)
    · change starHom f b ⟨-q, 1⟩ ∈ mumfordIdeal p (b - q)
      rw [hneg]; exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · have hm : starHom f b ⟨p, 0⟩ ∈ (mumfordIdeal p q).map (starHom f b) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      rwa [hfix] at hm
    · have hm : starHom f b ⟨-q, 1⟩ ∈ (mumfordIdeal p q).map (starHom f b) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      rw [hneg] at hm
      simpa using Submodule.neg_mem _ hm

lemma pointIdeal_map_star (x y : F) :
    (pointIdeal x y : Ideal (HypRing f b)).map (starHom f b) =
      pointIdeal x (b.eval x - y) := by
  rw [pointIdeal, pointIdeal, mumfordIdeal_map_star]
  refine mumfordIdeal_eq_of_dvd_sub ?_
  rw [show b - C y - C (b.eval x - y) = b - C (b.eval x) by simp [map_sub],
    dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]

/-- **`I_{(x, y)} * I_{(x, b(x) - y)} = (X - x)`** for every affine point `(x, y)` on a smooth
genus-2 curve `y² = b(x) y + f(x)` (any characteristic, covering both ordinary and ramified
`2`-torsion points). -/
lemma pointIdeal_mul_conj (hsm : IsSmooth f b) {x y : F}
    (hpt : y ^ 2 = b.eval x * y + f.eval x) :
    (pointIdeal x y : Ideal (HypRing f b)) * pointIdeal x (b.eval x - y) =
      Ideal.span {⟨X - C x, 0⟩} := by
  have hEq : (pointIdeal x (b.eval x - y) : Ideal (HypRing f b)) =
      mumfordIdeal (X - C x) (b - C y) :=
    mumfordIdeal_eq_of_dvd_sub (by
      rw [show C (b.eval x - y) - (b - C y) = -(b - C (b.eval x)) by simp [map_sub],
        dvd_neg, dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self])
  have hmem_v : (⟨-(b - C y), 1⟩ : HypRing f b) ∈ pointIdeal x (b.eval x - y) := by
    rw [hEq]; exact Ideal.subset_span (by simp)
  have hdvd : X - C x ∣ f + b * C y - C y ^ 2 := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_C]
    linear_combination -hpt
  obtain ⟨q, hq⟩ := hdvd
  have hrel : (⟨-C y, 1⟩ : HypRing f b) * ⟨-(b - C y), 1⟩ = ⟨X - C x, 0⟩ * ⟨q, 0⟩ :=
    QuadraticAlgebra.ext (by simp; linear_combination hq) (by simp; ring)
  refine le_antisymm ?_ ?_
  · rw [pointIdeal, hEq, mumfordIdeal, mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z hz
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with ⟨a, rfl | rfl, c, rfl | rfl, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨X - C x, 0⟩, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨-(b - C y), 1⟩, QuadraticAlgebra.ext (by simp) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨-C y, 1⟩, QuadraticAlgebra.ext (by simp [mul_comm]) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨q, 0⟩, hrel⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (⟨-C y, 1⟩ : HypRing f b) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have hX1 : (⟨X - C x, 0⟩ : HypRing f b) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have hX2 : (⟨X - C x, 0⟩ : HypRing f b) ∈ pointIdeal x (b.eval x - y) :=
      Ideal.subset_span (by simp)
    by_cases hram : 2 * y - b.eval x = 0
    · have hqx : q.eval x ≠ 0 := by
        have hder := congrArg (fun p : F[X] => p.derivative.eval x) hq
        simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C,
          derivative_X, eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self,
          mul_zero, zero_mul, add_zero] at hder
        have : f.derivative.eval x + b.derivative.eval x * y = q.eval x := by
          simpa using hder
        rw [← this]; exact hsm x y hpt hram
      obtain ⟨s, t, hst⟩ :=
        (irreducible_X_sub_C x).coprime_iff_not_dvd.2 (fun hd => hqx (dvd_iff_isRoot.1 hd))
      have hXsq : (⟨X - C x, 0⟩ * ⟨X - C x, 0⟩ : HypRing f b) ∈
          pointIdeal x y * pointIdeal x (b.eval x - y) := Ideal.mul_mem_mul hX1 hX2
      have hXq : (⟨X - C x, 0⟩ * ⟨q, 0⟩ : HypRing f b) ∈
          pointIdeal x y * pointIdeal x (b.eval x - y) := by
        rw [← hrel]; exact Ideal.mul_mem_mul h1 hmem_v
      have hsum := Ideal.add_mem _ (Ideal.mul_mem_left _ ⟨s, 0⟩ hXsq)
        (Ideal.mul_mem_left _ ⟨t, 0⟩ hXq)
      have heq : (⟨s, 0⟩ : HypRing f b) * (⟨X - C x, 0⟩ * ⟨X - C x, 0⟩) +
          ⟨t, 0⟩ * (⟨X - C x, 0⟩ * ⟨q, 0⟩) = ⟨X - C x, 0⟩ :=
        QuadraticAlgebra.ext (by
          simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero, zero_mul]
          calc s * ((X - C x) * (X - C x)) + t * ((X - C x) * q)
              = (X - C x) * (s * (X - C x) + t * q) := by ring
            _ = (X - C x) * 1 := by rw [hst]
            _ = X - C x := mul_one _) (by simp)
      rwa [heq] at hsum
    · have h2' : (⟨-C (b.eval x - y), 1⟩ : HypRing f b) ∈ pointIdeal x (b.eval x - y) :=
        Ideal.subset_span (by simp)
      have hm1 := Ideal.mul_mem_mul hX1 h2'
      have hm2 := Ideal.mul_mem_mul h1 hX2
      have hsub := Ideal.mul_mem_left _ (⟨C (2 * y - b.eval x)⁻¹, 0⟩ : HypRing f b)
        (Ideal.sub_mem _ hm1 hm2)
      have heq : (⟨C (2 * y - b.eval x)⁻¹, 0⟩ : HypRing f b) *
          (⟨X - C x, 0⟩ * ⟨-C (b.eval x - y), 1⟩ - ⟨-C y, 1⟩ * ⟨X - C x, 0⟩) = ⟨X - C x, 0⟩ :=
        QuadraticAlgebra.ext (by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, mul_zero, zero_mul, add_zero,
            map_sub]
          have hlin : C (2 * y - b.eval x)⁻¹ *
              ((X - C x) * -(C (b.eval x) - C y) - -C y * (X - C x)) =
              (X - C x) * (C (2 * y - b.eval x)⁻¹ * C (2 * y - b.eval x)) := by
            simp only [map_sub, map_mul, map_ofNat]; ring
          rw [hlin, ← map_mul, inv_mul_cancel₀ hram, map_one, mul_one]) (by simp)
      rwa [heq] at hsub

/-! ## Shared norm-degree helper for class-group non-principality and Sidon proofs -/

private lemma eq_sq_mul_const_of_mul_star_eq (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    {K : Ideal (HypRing f b)} {w : HypRing f b} {P : F[X]}
    (hK : K = Ideal.span {w})
    (hP_deg : P.natDegree < 5) (hP_ne : P ≠ 0)
    (hlhs : K * K.map (starHom f b) = Ideal.span {⟨P, 0⟩}) :
    ∃ c : F, c ≠ 0 ∧ w.im = 0 ∧ w.re ^ 2 = P * C c := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have hKconj : K.map (starHom f b) = Ideal.span {star w} := by
    rw [hK, Ideal.map_span, Set.image_singleton]; rfl
  have hrhs : K * K.map (starHom f b) = Ideal.span {⟨w.norm, 0⟩} := by
    rw [hKconj, hK, Ideal.span_mul_span, Set.singleton_mul_singleton]
    have hws : w * star w = (⟨w.norm, 0⟩ : HypRing f b) :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star w).symm
    rw [hws]
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hrhs.symm.trans hlhs)).symm
  have hu_const := (isUnit_iff_const hb hf).1 u.isUnit
  have hu_eq : u.val.re = C (u.val.re.coeff 0) := eq_C_of_natDegree_eq_zero hu_const.2.1
  have hc_ne : u.val.re.coeff 0 ≠ 0 := fun h0 => hu_const.2.2 (by rw [hu_eq, h0, map_zero])
  have hnorm_eq : w.norm = P * C (u.val.re.coeff 0) := by
    have := congrArg QuadraticAlgebra.re hu.symm
    rw [QuadraticAlgebra.re_mul, hu_const.1, mul_zero, add_zero, hu_eq] at this
    exact this
  have hnorm_deg : w.norm.natDegree = P.natDegree := by
    rw [hnorm_eq, natDegree_mul hP_ne (C_ne_zero.2 hc_ne), natDegree_C, add_zero]
  have hw_ne : w ≠ 0 := fun h0 => by
    have : P * C (u.val.re.coeff 0) = 0 := by rw [← hnorm_eq, h0, QuadraticAlgebra.norm_zero]
    exact mul_ne_zero hP_ne (C_ne_zero.2 hc_ne) this
  have hwim0 : w.im = 0 := by
    by_contra him; have := (norm_ne_zero_and_deg hb hf hw_ne).2.2 him; omega
  have hsq : w.re ^ 2 = P * C (u.val.re.coeff 0) := by
    rw [← hnorm_eq, QuadraticAlgebra.norm_def, hwim0]; ring
  exact ⟨u.val.re.coeff 0, hc_ne, hwim0, hsq⟩

private lemma rootMult_even_of_sq_eq {a P : F[X]} {c : F} (hc : c ≠ 0) (hP_ne : P ≠ 0)
    (hsq : a ^ 2 = P * C c) (r : F) : Even (P.rootMultiplicity r) := by
  have ha_ne : a ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero hP_ne (C_ne_zero.2 hc) hsq.symm
  have hm := congrArg (rootMultiplicity r) hsq
  have hrc : ¬ (C c : F[X]).IsRoot r := by simp [IsRoot, hc]
  rw [show a ^ 2 = a * a from sq a, rootMultiplicity_mul (mul_ne_zero ha_ne ha_ne),
    rootMultiplicity_mul (mul_ne_zero hP_ne (C_ne_zero.2 hc)),
    rootMultiplicity_eq_zero hrc, add_zero] at hm
  exact ⟨a.rootMultiplicity r, hm.symm⟩

private lemma rootMult_X_sub_C_ite [DecidableEq F] (a r : F) :
    (X - C a).rootMultiplicity r = if a = r then 1 else 0 := by
  by_cases har : a = r
  · subst har; simp [rootMultiplicity_X_sub_C_self]
  · rw [ite_eq_right har, rootMultiplicity_eq_zero]
    simp [IsRoot, sub_eq_zero, Ne.symm har]

/-! ## Master Sidon theorem in `Additive (ClassGroup (HypRing f b))` -/

/-- **Master Sidon theorem (characteristic-free):** for any finite field `F` and any smooth
genus-2 curve `y² = b(x) y + f(x)` (`deg b ≤ 2`, `deg f = 5`) whose coordinate ring is integrally
closed, choosing one point `(x, y)` per `x ∈ F` with `∃ y, y² = b(x) y + f(x)` yields an exact
Babai–Sós Sidon set in `Additive (ClassGroup (HypRing f b))` of size
`#{x ∈ F | ∃ y : F, y² = b(x) y + f(x)}`. -/
theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F]
    (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) (hsm : IsSmooth f b)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b)) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    ∃ S : Finset (Additive (ClassGroup (HypRing f b))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 = b.eval x * y + f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 = b.eval x * y + f.eval x)) := by
  classical
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  set T := univ.filter fun x : F => ∃ y : F, y ^ 2 = b.eval x * y + f.eval x
  let yOf : T → F := fun x => (mem_filter.1 x.2).2.choose
  have hyOf : ∀ x : T, (yOf x) ^ 2 = b.eval x.1 * yOf x + f.eval x.1 := fun x =>
    (mem_filter.1 x.2).2.choose_spec
  let I : T → (Ideal (HypRing f b))⁰ := fun x =>
    ⟨pointIdeal x.1 (yOf x), mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (yOf x))⟩
  let J : T → (Ideal (HypRing f b))⁰ := fun x =>
    ⟨pointIdeal x.1 (b.eval x.1 - yOf x),
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (b.eval x.1 - yOf x))⟩
  have hIJ : ∀ x : T, (I x : Ideal (HypRing f b)) * (J x : Ideal (HypRing f b)) =
      Ideal.span {⟨X - C x.1, 0⟩} := fun x => pointIdeal_mul_conj hsm (hyOf x)
  have hmk_inv : ∀ x : T, ClassGroup.mk0 (J x) = (ClassGroup.mk0 (I x))⁻¹ := fun x => by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨X - C x.1, 0⟩, hIJ x⟩
  have hstar_I : ∀ x : T,
      (I x : Ideal (HypRing f b)).map (starHom f b) = (J x : Ideal (HypRing f b)) :=
    fun x => pointIdeal_map_star x.1 (yOf x)
  have hstar_J : ∀ x : T,
      (J x : Ideal (HypRing f b)).map (starHom f b) = (I x : Ideal (HypRing f b)) := fun x => by
    have := pointIdeal_map_star (f := f) (b := b) x.1 (b.eval x.1 - yOf x)
    rwa [sub_sub_cancel] at this
  let emb : T → Additive (ClassGroup (HypRing f b)) := fun x => Additive.ofMul (ClassGroup.mk0 (I x))
  have hpair_eq : ∀ {x₁ x₂ x₃ x₄ : T},
      emb x₁ + emb x₂ = emb x₃ + emb x₄ →
      (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₁ = x₂ ∧ x₃ = x₄) := by
    intro x₁ x₂ x₃ x₄ heq
    have hprod : ClassGroup.mk0 (I x₁ * I x₂ * J x₃ * J x₄) = 1 := by
      have hm : ClassGroup.mk0 (I x₁) * ClassGroup.mk0 (I x₂) =
          ClassGroup.mk0 (I x₃) * ClassGroup.mk0 (I x₄) := heq
      simp only [map_mul, hmk_inv]
      rw [hm, mul_assoc (ClassGroup.mk0 (I x₃)), mul_comm (ClassGroup.mk0 (I x₄)),
        mul_inv_cancel_left, mul_inv_cancel]
    obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 hprod).principal
    let K : Ideal (HypRing f b) := (I x₁ * I x₂ * J x₃ * J x₄ : (Ideal (HypRing f b))⁰)
    set P : F[X] := (X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1)
    have hP_deg : P.natDegree = 4 := by simp [P, natDegree_mul, X_sub_C_ne_zero]
    have h12 : (X - C x₁.1) * (X - C x₂.1) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    have h123 : (X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) ≠ 0 := mul_ne_zero h12 (X_sub_C_ne_zero _)
    have hP_ne : P ≠ 0 := mul_ne_zero h123 (X_sub_C_ne_zero _)
    have hlhs : K * K.map (starHom f b) = Ideal.span {⟨P, 0⟩} := by
      have hKm : K.map (starHom f b) =
          (J x₁ : Ideal (HypRing f b)) * (J x₂ : Ideal (HypRing f b)) *
          (I x₃ : Ideal (HypRing f b)) * (I x₄ : Ideal (HypRing f b)) := by
        simp only [K, Submonoid.coe_mul, Ideal.map_mul, hstar_I, hstar_J]
      rw [hKm]
      calc ((I x₁ : Ideal (HypRing f b)) * (I x₂ : Ideal (HypRing f b)) *
              (J x₃ : Ideal (HypRing f b)) * (J x₄ : Ideal (HypRing f b))) *
            ((J x₁ : Ideal (HypRing f b)) * (J x₂ : Ideal (HypRing f b)) *
              (I x₃ : Ideal (HypRing f b)) * (I x₄ : Ideal (HypRing f b)))
          = ((I x₁ : Ideal (HypRing f b)) * (J x₁ : Ideal (HypRing f b))) *
            ((I x₂ : Ideal (HypRing f b)) * (J x₂ : Ideal (HypRing f b))) *
            ((I x₃ : Ideal (HypRing f b)) * (J x₃ : Ideal (HypRing f b))) *
            ((I x₄ : Ideal (HypRing f b)) * (J x₄ : Ideal (HypRing f b))) := by ring
        _ = Ideal.span {⟨X - C x₁.1, 0⟩} * Ideal.span {⟨X - C x₂.1, 0⟩} *
            Ideal.span {⟨X - C x₃.1, 0⟩} * Ideal.span {⟨X - C x₄.1, 0⟩} := by
              rw [hIJ, hIJ, hIJ, hIJ]
        _ = Ideal.span {⟨P, 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact QuadraticAlgebra.ext (by simp [P]) (by simp)
    obtain ⟨c, hc, -, hsq⟩ := eq_sq_mul_const_of_mul_star_eq hb hf hw (by omega) hP_ne hlhs
    have heven := rootMult_even_of_sq_eq hc hP_ne hsq
    have hmult : ∀ r : F, P.rootMultiplicity r =
        (if x₁.1 = r then 1 else 0) + (if x₂.1 = r then 1 else 0) +
        (if x₃.1 = r then 1 else 0) + (if x₄.1 = r then 1 else 0) := fun r => by
      calc P.rootMultiplicity r
          = ((X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1)).rootMultiplicity r +
            (X - C x₄.1).rootMultiplicity r := rootMultiplicity_mul hP_ne
        _ = ((X - C x₁.1) * (X - C x₂.1)).rootMultiplicity r +
            (X - C x₃.1).rootMultiplicity r + (X - C x₄.1).rootMultiplicity r := by
              rw [rootMultiplicity_mul h123]
        _ = (X - C x₁.1).rootMultiplicity r + (X - C x₂.1).rootMultiplicity r +
            (X - C x₃.1).rootMultiplicity r + (X - C x₄.1).rootMultiplicity r := by
              rw [rootMultiplicity_mul h12]
        _ = _ := by simp only [rootMult_X_sub_C_ite]
    obtain ⟨k1, hk1⟩ := (hmult x₁.1 ▸ heven x₁.1)
    obtain ⟨k2, hk2⟩ := (hmult x₂.1 ▸ heven x₂.1)
    obtain ⟨k3, hk3⟩ := (hmult x₃.1 ▸ heven x₃.1)
    obtain ⟨k4, hk4⟩ := (hmult x₄.1 ▸ heven x₄.1)
    by_cases e12 : x₁.1 = x₂.1
    · by_cases e34 : x₃.1 = x₄.1
      · right; right; exact ⟨Subtype.ext e12, Subtype.ext e34⟩
      · exfalso
        by_cases e13 : x₁.1 = x₃.1
        · have e41 : x₁.1 ≠ x₄.1 := fun e => e34 (by rw [← e13, e])
          have e42 : x₂.1 ≠ x₄.1 := by rwa [← e12]
          simp [e41, e42, e34] at hk4; omega
        · have e32 : x₂.1 ≠ x₃.1 := by rwa [← e12]
          have e34' : x₄.1 ≠ x₃.1 := Ne.symm e34
          simp [e13, e32, e34'] at hk3; omega
    · by_cases e13 : x₁.1 = x₃.1
      · by_cases e24 : x₂.1 = x₄.1
        · left; exact ⟨Subtype.ext e13, Subtype.ext e24⟩
        · exfalso
          by_cases e14 : x₁.1 = x₄.1
          · have e21 : x₂.1 ≠ x₁.1 := Ne.symm e12
            simp [e21, e13.symm, e14.symm] at hk1; omega
          · have e32 : x₃.1 ≠ x₂.1 := fun e => e12 (by rw [e13, e])
            have e42 : x₄.1 ≠ x₂.1 := Ne.symm e24
            simp [e12, e32, e42] at hk2; omega
      · by_cases e14 : x₁.1 = x₄.1
        · by_cases e23 : x₂.1 = x₃.1
          · right; left; exact ⟨Subtype.ext e14, Subtype.ext e23⟩
          · exfalso
            have e42 : x₄.1 ≠ x₂.1 := fun e => e12 (by rw [e14, e])
            have e32 : x₃.1 ≠ x₂.1 := Ne.symm e23
            simp [e12, e32, e42] at hk2; omega
        · exfalso
          have e21 : x₂.1 ≠ x₁.1 := Ne.symm e12
          have e31 : x₃.1 ≠ x₁.1 := Ne.symm e13
          have e41 : x₄.1 ≠ x₁.1 := Ne.symm e14
          simp [e21, e31, e41] at hk1; omega
  have hinj : Function.Injective emb := by
    intro x₁ x₂ heq
    have hprod : ClassGroup.mk0 (I x₁ * J x₂) = 1 := by
      have hm : ClassGroup.mk0 (I x₁) = ClassGroup.mk0 (I x₂) := heq
      simp only [map_mul, hmk_inv, hm, mul_inv_cancel]
    obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 hprod).principal
    let K : Ideal (HypRing f b) := (I x₁ * J x₂ : (Ideal (HypRing f b))⁰)
    set P : F[X] := (X - C x₁.1) * (X - C x₂.1)
    have hP_deg : P.natDegree = 2 := by simp [P, natDegree_mul, X_sub_C_ne_zero]
    have hP_ne : P ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    have hlhs : K * K.map (starHom f b) = Ideal.span {⟨P, 0⟩} := by
      have hKm : K.map (starHom f b) = (J x₁ : Ideal (HypRing f b)) * (I x₂ : Ideal (HypRing f b)) := by
        simp only [K, Submonoid.coe_mul, Ideal.map_mul, hstar_I, hstar_J]
      rw [hKm]
      calc ((I x₁ : Ideal (HypRing f b)) * (J x₂ : Ideal (HypRing f b))) *
            ((J x₁ : Ideal (HypRing f b)) * (I x₂ : Ideal (HypRing f b)))
          = ((I x₁ : Ideal (HypRing f b)) * (J x₁ : Ideal (HypRing f b))) *
            ((I x₂ : Ideal (HypRing f b)) * (J x₂ : Ideal (HypRing f b))) := by ring
        _ = Ideal.span {⟨X - C x₁.1, 0⟩} * Ideal.span {⟨X - C x₂.1, 0⟩} := by rw [hIJ, hIJ]
        _ = Ideal.span {⟨P, 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact QuadraticAlgebra.ext (by simp [P]) (by simp)
    obtain ⟨c, hc, -, hsq⟩ := eq_sq_mul_const_of_mul_star_eq hb hf hw (by omega) hP_ne hlhs
    obtain ⟨k, hk⟩ := rootMult_even_of_sq_eq hc hP_ne hsq x₁.1
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun e => hne (Subtype.ext e)
    rw [rootMultiplicity_mul hP_ne, rootMult_X_sub_C_ite, rootMult_X_sub_C_ite] at hk
    simp [hne'.symm] at hk; omega
  let S : Finset (Additive (ClassGroup (HypRing f b))) := (univ : Finset T).image emb
  refine ⟨S, ?_, ?_⟩
  · intro a ha a' ha' c hc d hd hsum
    obtain ⟨x₁, -, rfl⟩ := mem_image.1 ha
    obtain ⟨x₂, -, rfl⟩ := mem_image.1 ha'
    obtain ⟨x₃, -, rfl⟩ := mem_image.1 hc
    obtain ⟨x₄, -, rfl⟩ := mem_image.1 hd
    rcases hpair_eq hsum with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; exact ⟨congrArg emb e1, congrArg emb e2⟩
    · right; left; exact ⟨congrArg emb e1, congrArg emb e2⟩
    · right; right; exact ⟨congrArg emb e1, congrArg emb e2⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
    exact congrArg Finset.card (by ext x; simp [T])

/-! ## Cantor reduction and the `4 q²` order bound -/

/-- Unified Cantor reduction identity: if `f + b v - v² = u w` and `Associated w w₀`, then
`⟨-v, 1⟩ * mumfordIdeal u (b - v) = ⟨u, 0⟩ * mumfordIdeal w₀ v`. -/
lemma span_mul_mumfordIdeal_eq {u v w w₀ : F[X]} (hw : f + b * v - v ^ 2 = u * w)
    (hassoc : Associated w w₀) :
    Ideal.span {(⟨-v, 1⟩ : HypRing f b)} * mumfordIdeal u (b - v) =
      Ideal.span {(⟨u, 0⟩ : HypRing f b)} * mumfordIdeal w₀ v := by
  have hrel : (⟨-v, 1⟩ : HypRing f b) * ⟨-(b - v), 1⟩ = ⟨u, 0⟩ * ⟨w, 0⟩ :=
    QuadraticAlgebra.ext (by simp; linear_combination hw) (by simp; ring)
  have hspan_w : Ideal.span {(⟨w, 0⟩ : HypRing f b)} = Ideal.span {⟨w₀, 0⟩} := by
    obtain ⟨e, he⟩ := hassoc
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨⟨(e⁻¹ : F[X]ˣ).val, 0⟩, QuadraticAlgebra.ext ?_ (by simp)⟩
      simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
      calc w = w * (e.val * (e⁻¹ : F[X]ˣ).val) := by rw [Units.mul_inv, mul_one]
        _ = (w * e.val) * (e⁻¹ : F[X]ˣ).val := by ring
        _ = w₀ * (e⁻¹ : F[X]ˣ).val := by rw [he]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨⟨e.val, 0⟩, QuadraticAlgebra.ext (by simp [he]) (by simp)⟩
  have h1 : Ideal.span {(⟨-v, 1⟩ : HypRing f b)} * mumfordIdeal u (b - v) =
      Ideal.span {⟨u, 0⟩ * ⟨-v, 1⟩, ⟨u, 0⟩ * ⟨w, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, c, rfl | rfl, rfl⟩
      · left; exact QuadraticAlgebra.ext (by simp [mul_comm]) (by simp)
      · right; exact hrel
    · rintro (rfl | rfl)
      · exact ⟨⟨-v, 1⟩, rfl, ⟨u, 0⟩, Or.inl rfl, QuadraticAlgebra.ext (by simp [mul_comm]) (by simp)⟩
      · exact ⟨⟨-v, 1⟩, rfl, ⟨-(b - v), 1⟩, Or.inr rfl, hrel⟩
  have h2 : Ideal.span {(⟨u, 0⟩ : HypRing f b)} * mumfordIdeal w₀ v =
      Ideal.span {⟨u, 0⟩ * ⟨-v, 1⟩, ⟨u, 0⟩ * ⟨w₀, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, c, rfl | rfl, rfl⟩
      · right; rfl
      · left; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨u, 0⟩, rfl, ⟨-v, 1⟩, Or.inr rfl, rfl⟩
      · exact ⟨⟨u, 0⟩, rfl, ⟨w₀, 0⟩, Or.inl rfl, rfl⟩
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w, 0⟩ : HypRing f b) ∈ Ideal.span {⟨w₀, 0⟩} := by
        rw [← hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      rw [show (⟨u, 0⟩ : HypRing f b) * ⟨w, 0⟩ = r * (⟨u, 0⟩ * ⟨w₀, 0⟩) by rw [hr]; ring]
      exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w₀, 0⟩ : HypRing f b) ∈ Ideal.span {⟨w, 0⟩} := by
        rw [hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      rw [show (⟨u, 0⟩ : HypRing f b) * ⟨w₀, 0⟩ = r * (⟨u, 0⟩ * ⟨w, 0⟩) by rw [hr]; ring]
      exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))

lemma exists_mumford_rep (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b)) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    ∀ (I : (Ideal (HypRing f b))⁰),
      ∃ (u v : F[X]) (hu : u.Monic),
        v %ₘ u = v ∧ u ∣ f + b * v - v ^ 2 ∧
        ClassGroup.mk0 I =
          ClassGroup.mk0 ⟨mumfordIdeal u v,
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  intro I
  have hIne : (I : Ideal (HypRing f b)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 I.2
  let J₁ : Ideal F[X] :=
    { carrier := {q : F[X] | ∃ r : F[X], (⟨r, q⟩ : HypRing f b) ∈ (I : Ideal (HypRing f b))}
      add_mem' := fun ⟨r₁, h1⟩ ⟨r₂, h2⟩ => ⟨r₁ + r₂, Ideal.add_mem _ h1 h2⟩
      zero_mem' := ⟨0, Ideal.zero_mem _⟩
      smul_mem' := fun c _ ⟨r, hr⟩ =>
        ⟨c * r, by
          have := Ideal.mul_mem_left _ (⟨c, 0⟩ : HypRing f b) hr
          convert this using 1; exact QuadraticAlgebra.ext (by simp) (by simp)⟩ }
  have hJ1_ne : J₁ ≠ 0 := by
    intro h0
    have hex : ∃ z : HypRing f b, z ∈ (I : Ideal (HypRing f b)) ∧ z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hIne (le_antisymm (fun z hz => by
        change z ∈ (⊥ : Ideal (HypRing f b))
        rw [Ideal.mem_bot]; exact hall z hz) bot_le)
    obtain ⟨z, hzI, hz0⟩ := hex
    by_cases him : z.im = 0
    · have hre : z.re ≠ 0 := fun e => hz0 (QuadraticAlgebra.ext e him)
      have hYz : (⟨0, 1⟩ : HypRing f b) * z ∈ (I : Ideal (HypRing f b)) :=
        Ideal.mul_mem_left _ _ hzI
      have hmem : z.re ∈ J₁ := ⟨f * z.im, by
        convert hYz using 1; exact QuadraticAlgebra.ext (by simp) (by simp [him])⟩
      rw [h0] at hmem; change z.re ∈ (⊥ : Ideal F[X]) at hmem
      rw [Ideal.mem_bot] at hmem; exact hre hmem
    · have hmem : z.im ∈ J₁ := ⟨z.re, hzI⟩
      rw [h0] at hmem; change z.im ∈ (⊥ : Ideal F[X]) at hmem
      rw [Ideal.mem_bot] at hmem; exact him hmem
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J₁
  have hg_span : J₁ = Ideal.span {g} := hg
  have hg_ne : g ≠ 0 := fun h0 => hJ1_ne (by rw [hg_span, h0, Ideal.span_singleton_zero]; rfl)
  have hg_dvd_im : ∀ z ∈ (I : Ideal (HypRing f b)), g ∣ z.im := fun z hz =>
    Ideal.mem_span_singleton.1 (by rw [← hg_span]; exact ⟨z.re, hz⟩)
  have hg_dvd_re : ∀ z ∈ (I : Ideal (HypRing f b)), g ∣ z.re := fun z hz => by
    have hYz : (⟨0, 1⟩ : HypRing f b) * z ∈ (I : Ideal (HypRing f b)) := Ideal.mul_mem_left _ _ hz
    have hmem : z.re + b * z.im ∈ J₁ := ⟨f * z.im, by
      convert hYz using 1; exact QuadraticAlgebra.ext (by simp) (by simp)⟩
    have h1 : g ∣ z.re + b * z.im := Ideal.mem_span_singleton.1 (by rw [← hg_span]; exact hmem)
    have h2 : g ∣ b * z.im := dvd_mul_of_dvd_right (hg_dvd_im z hz) b
    simpa using dvd_sub h1 h2
  let I' : Ideal (HypRing f b) :=
    { carrier := {z : HypRing f b | (⟨g, 0⟩ : HypRing f b) * z ∈ (I : Ideal (HypRing f b))}
      add_mem' := fun {x y} h1 h2 => by
        change (⟨g, 0⟩ : HypRing f b) * (x + y) ∈ (I : Ideal (HypRing f b))
        rw [mul_add]; exact Ideal.add_mem _ h1 h2
      zero_mem' := by
        change (⟨g, 0⟩ : HypRing f b) * 0 ∈ (I : Ideal (HypRing f b))
        rw [mul_zero]; exact Ideal.zero_mem _
      smul_mem' := fun r z hz => by
        change (⟨g, 0⟩ : HypRing f b) * (r * z) ∈ (I : Ideal (HypRing f b))
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ r hz }
  have hI_eq : (I : Ideal (HypRing f b)) = Ideal.span {⟨g, 0⟩} * I' := by
    refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨a₀, ha₀⟩ := hg_dvd_re z hz
      obtain ⟨b₀, hb₀⟩ := hg_dvd_im z hz
      have hmul : (⟨g, 0⟩ : HypRing f b) * ⟨a₀, b₀⟩ = z :=
        QuadraticAlgebra.ext (by simp [ha₀]) (by simp [hb₀])
      have hmem : (⟨a₀, b₀⟩ : HypRing f b) ∈ I' := by
        change (⟨g, 0⟩ : HypRing f b) * ⟨a₀, b₀⟩ ∈ (I : Ideal (HypRing f b)); rwa [hmul]
      rw [← hmul]; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
      rw [show (⟨g, 0⟩ : HypRing f b) * r * y = r * ((⟨g, 0⟩ : HypRing f b) * y) by ring]
      exact Ideal.mul_mem_left _ r hy
  have hI'_ne : I' ≠ 0 := fun h0 => hIne (by rw [hI_eq, h0, mul_zero])
  have hclass_eq : ClassGroup.mk0 I =
      ClassGroup.mk0 ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := by
    let gI : (Ideal (HypRing f b))⁰ :=
      ⟨Ideal.span {⟨g, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
        have hm : (⟨g, 0⟩ : HypRing f b) ∈ Ideal.span {(⟨g, 0⟩ : HypRing f b)} :=
          Ideal.subset_span rfl
        rw [h0] at hm; change (⟨g, 0⟩ : HypRing f b) ∈ (⊥ : Ideal (HypRing f b)) at hm
        rw [Ideal.mem_bot] at hm; exact hg_ne (congrArg QuadraticAlgebra.re hm)⟩
    have hmul : I = gI * ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := Subtype.ext hI_eq
    have hg1 : ClassGroup.mk0 gI = 1 := (ClassGroup.mk0_eq_one_iff gI.2).2 ⟨⟨g, 0⟩, rfl⟩
    rw [hmul, map_mul, hg1, one_mul]
  obtain ⟨a₀, ha₀⟩ : g ∈ J₁ := hg ▸ Ideal.subset_span rfl
  obtain ⟨v₀, hv₀⟩ := hg_dvd_re ⟨a₀, g⟩ ha₀
  have hgen_v0 : (⟨-(-v₀), 1⟩ : HypRing f b) ∈ I' := by
    change (⟨g, 0⟩ : HypRing f b) * ⟨-(-v₀), 1⟩ ∈ (I : Ideal (HypRing f b))
    have : (⟨g, 0⟩ : HypRing f b) * ⟨-(-v₀), 1⟩ = ⟨a₀, g⟩ :=
      QuadraticAlgebra.ext (by
        simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero, neg_neg]
        exact hv₀.symm) (by simp)
    rwa [this]
  let J₀ : Ideal F[X] :=
    { carrier := {a : F[X] | (⟨a, 0⟩ : HypRing f b) ∈ I'}
      add_mem' := fun {x y} h1 h2 => by
        change (⟨x + y, 0⟩ : HypRing f b) ∈ I'
        have := Ideal.add_mem I' h1 h2
        convert this using 1; exact QuadraticAlgebra.ext rfl (add_zero 0).symm
      zero_mem' := show (⟨0, 0⟩ : HypRing f b) ∈ I' from Ideal.zero_mem I'
      smul_mem' := fun r a ha => by
        change (⟨r * a, 0⟩ : HypRing f b) ∈ I'
        have := Ideal.mul_mem_left I' (⟨r, 0⟩ : HypRing f b) ha
        convert this using 1; exact QuadraticAlgebra.ext (by simp) (by simp) }
  have hJ0_ne : J₀ ≠ 0 := by
    intro h0
    have hnorm : (⟨v₀, 1⟩ : HypRing f b).norm ∈ J₀ := by
      show (⟨(⟨v₀, 1⟩ : HypRing f b).norm, 0⟩ : HypRing f b) ∈ I'
      have hws : (⟨(⟨v₀, 1⟩ : HypRing f b).norm, 0⟩ : HypRing f b) =
          star (⟨v₀, 1⟩ : HypRing f b) * ⟨v₀, 1⟩ := by
        rw [mul_comm]; exact QuadraticAlgebra.algebraMap_norm_eq_mul_star _
      rw [hws]
      exact Ideal.mul_mem_left _ _ (by simpa using hgen_v0)
    rw [h0] at hnorm; change (⟨v₀, 1⟩ : HypRing f b).norm ∈ (⊥ : Ideal F[X]) at hnorm
    rw [Ideal.mem_bot] at hnorm
    have hne : (⟨v₀, 1⟩ : HypRing f b) ≠ 0 := fun hz => one_ne_zero (congrArg QuadraticAlgebra.im hz)
    exact (norm_ne_zero_and_deg hb hf hne).1 hnorm
  obtain ⟨u₀, hu₀⟩ := IsPrincipalIdealRing.principal J₀
  have hu0_ne : u₀ ≠ 0 := fun h0 => hJ0_ne (by rw [hu₀, h0]; simp)
  let u : F[X] := u₀ * C u₀.leadingCoeff⁻¹
  have hum : u.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hu0_ne)]
  have hu_span : J₀ = Ideal.span {u} := by
    rw [hu₀, Ideal.span_singleton_eq_span_singleton]
    exact ⟨Units.map C.toMonoidHom
      (Units.mk0 u₀.leadingCoeff⁻¹ (inv_ne_zero (leadingCoeff_ne_zero.2 hu0_ne))), rfl⟩
  let v : F[X] := (-v₀) %ₘ u
  have hv_mod : v %ₘ u = v := by
    by_cases h1 : u.natDegree = 0
    · simp [v, eq_one_of_monic_natDegree_zero hum h1]
    · exact (modByMonic_eq_self_iff hum).2 (degree_modByMonic_lt (-v₀) hum)
  have hI'_eq : I' = mumfordIdeal u v := by
    have hu_mem : (⟨u, 0⟩ : HypRing f b) ∈ I' := by
      have hm : u ∈ Ideal.span {u} := Ideal.subset_span rfl
      rw [← hu_span] at hm; exact hm
    have hv_mem : (⟨-v, 1⟩ : HypRing f b) ∈ I' := by
      have hdiv := modByMonic_add_div (-v₀) u
      have : (⟨-v, 1⟩ : HypRing f b) = ⟨-(-v₀), 1⟩ + ⟨(-v₀) /ₘ u, 0⟩ * ⟨u, 0⟩ :=
        QuadraticAlgebra.ext (by
          simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
          change -((-v₀) %ₘ u) = -(-v₀) + ((-v₀) /ₘ u) * u
          linear_combination -hdiv) (by simp)
      rw [this]; exact Ideal.add_mem _ hgen_v0 (Ideal.mul_mem_left _ _ hu_mem)
    refine le_antisymm ?_ ?_
    · rintro ⟨a, c⟩ hac
      have hsub : (⟨a + c * v, 0⟩ : HypRing f b) ∈ I' := by
        have := Ideal.sub_mem _ hac (Ideal.mul_mem_left _ (⟨c, 0⟩ : HypRing f b) hv_mem)
        convert this using 1; exact QuadraticAlgebra.ext (by simp) (by simp)
      have hm : a + c * v ∈ Ideal.span {u} := by rw [← hu_span]; exact hsub
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hm
      have : (⟨a, c⟩ : HypRing f b) = ⟨q, 0⟩ * ⟨u, 0⟩ + ⟨c, 0⟩ * ⟨-v, 1⟩ :=
        QuadraticAlgebra.ext (by simp; linear_combination hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [mumfordIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hu_mem
      · exact hv_mem
  have hdvd_fv : u ∣ f + b * v - v ^ 2 := by
    have hv_mem : (⟨-v, 1⟩ : HypRing f b) ∈ I' := by rw [hI'_eq]; exact Ideal.subset_span (by simp)
    have hmul : (⟨-(b - v), 1⟩ : HypRing f b) * ⟨-v, 1⟩ = ⟨f + b * v - v ^ 2, 0⟩ :=
      QuadraticAlgebra.ext (by simp [sq]; ring) (by simp; ring)
    have : f + b * v - v ^ 2 ∈ J₀ := by
      show (⟨f + b * v - v ^ 2, 0⟩ : HypRing f b) ∈ I'
      rw [← hmul]; exact Ideal.mul_mem_left _ _ hv_mem
    exact Ideal.mem_span_singleton.1 (hu_span ▸ this)
  refine ⟨u, v, hum, hv_mod, hdvd_fv, ?_⟩
  rw [hclass_eq]; congr 1; exact Subtype.ext hI'_eq

/-- **Unified Cantor reduction:** every ideal class in `ClassGroup (HypRing f b)` has a reduced
Mumford representative `(u, v)` with `u` monic, `u.natDegree ≤ 2`, `v %ₘ u = v`, and
`u ∣ f + b v - v²`. -/
theorem exists_reduced_mumford_rep (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b)) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    ∀ (c : ClassGroup (HypRing f b)),
      ∃ (u v : F[X]) (hu : u.Monic),
        u.natDegree ≤ 2 ∧ v %ₘ u = v ∧ u ∣ f + b * v - v ^ 2 ∧
        c = ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hred : ∀ (d : ℕ) (u v : F[X]) (hu : u.Monic),
      u.natDegree ≤ d → v %ₘ u = v → u ∣ f + b * v - v ^ 2 →
      ∃ (u' v' : F[X]) (hu' : u'.Monic),
        u'.natDegree ≤ 2 ∧ v' %ₘ u' = v' ∧ u' ∣ f + b * v' - v' ^ 2 ∧
        ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) (b := b) hu.ne_zero)⟩ =
        ClassGroup.mk0 ⟨mumfordIdeal u' v',
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) (b := b) hu'.ne_zero)⟩ := by
    intro d
    induction d with
    | zero =>
      intro u v hu hle hvm hdvd; exact ⟨u, v, hu, by omega, hvm, hdvd, rfl⟩
    | succ d ih =>
      intro u v hu hle hvm hdvd
      by_cases h2le : u.natDegree ≤ 2
      · exact ⟨u, v, hu, h2le, hvm, hdvd, rfl⟩
      · have hdeg3 : 3 ≤ u.natDegree := by omega
        obtain ⟨w, hw⟩ := hdvd
        have hfv_ne : f + b * v - v ^ 2 ≠ 0 := by
          intro h0
          have hnorm0 : (⟨-v, 1⟩ : HypRing f b).norm = 0 := by
            rw [norm_eq]; dsimp only; linear_combination -h0
          exact (norm_ne_zero_and_deg hb hf
            (fun hz => one_ne_zero (congrArg QuadraticAlgebra.im hz))).1 hnorm0
        have hw_ne : w ≠ 0 := fun h0 => hfv_ne (by rw [hw, h0, mul_zero])
        have hv_lt : v.natDegree < u.natDegree := by
          have hdl := degree_modByMonic_lt v hu
          rw [hvm] at hdl
          by_cases hv0 : v = 0
          · rw [hv0, natDegree_zero]; omega
          · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hdl
            exact_mod_cast hdl
        have hfv_deg_le : (f + b * v - v ^ 2).natDegree < 2 * u.natDegree := by
          have hbv : (b * v).natDegree ≤ 2 + v.natDegree :=
            natDegree_mul_le.trans (Nat.add_le_add_right hb _)
          have hv2 : (v ^ 2).natDegree = 2 * v.natDegree := natDegree_pow v 2
          have hfbv : (f + b * v).natDegree < 2 * u.natDegree :=
            (natDegree_add_le f (b * v)).trans_lt (max_lt (by omega) (by omega))
          have hv2lt : (v ^ 2).natDegree < 2 * u.natDegree := by omega
          exact (natDegree_sub_le (f + b * v) (v ^ 2)).trans_lt (max_lt hfbv hv2lt)
        have hw_lt : w.natDegree < u.natDegree := by
          have hm : (f + b * v - v ^ 2).natDegree = u.natDegree + w.natDegree := by
            rw [hw, natDegree_mul hu.ne_zero hw_ne]
          omega
        let w₀ : F[X] := w * C w.leadingCoeff⁻¹
        have hw0m : w₀.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hw_ne)]
        have hassoc : Associated w w₀ :=
          ⟨Units.map C.toMonoidHom
            (Units.mk0 w.leadingCoeff⁻¹ (inv_ne_zero (leadingCoeff_ne_zero.2 hw_ne))), rfl⟩
        have hw0_deg : w₀.natDegree = w.natDegree := by
          rw [natDegree_mul hw_ne (C_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hw_ne))),
            natDegree_C, add_zero]
        have hrel := span_mul_mumfordIdeal_eq (f := f) (b := b) (u := u) (v := b - v)
          (w := w) (w₀ := w₀) (by linear_combination hw) hassoc
        have hbb : b - (b - v) = v := sub_sub_cancel b v
        rw [hbb] at hrel
        have hmk_eq :
            ClassGroup.mk0 ⟨mumfordIdeal u v,
              mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) (b := b) hu.ne_zero)⟩ =
            ClassGroup.mk0 ⟨mumfordIdeal w₀ (b - v),
              mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) (b := b) hw0m.ne_zero)⟩ := by
          let aI : (Ideal (HypRing f b))⁰ :=
            ⟨Ideal.span {⟨-(b - v), 1⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨-(b - v), 1⟩ : HypRing f b) ∈ Ideal.span {(⟨-(b - v), 1⟩ : HypRing f b)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨-(b - v), 1⟩ : HypRing f b) ∈ (⊥ : Ideal (HypRing f b)) at hm
              rw [Ideal.mem_bot] at hm; exact one_ne_zero (congrArg QuadraticAlgebra.im hm)⟩
          let uI : (Ideal (HypRing f b))⁰ :=
            ⟨Ideal.span {⟨u, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨u, 0⟩ : HypRing f b) ∈ Ideal.span {(⟨u, 0⟩ : HypRing f b)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨u, 0⟩ : HypRing f b) ∈ (⊥ : Ideal (HypRing f b)) at hm
              rw [Ideal.mem_bot] at hm; exact hu.ne_zero (congrArg QuadraticAlgebra.re hm)⟩
          have hsub : aI * ⟨mumfordIdeal u v,
              mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ =
              uI * ⟨mumfordIdeal w₀ (b - v),
              mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hw0m.ne_zero)⟩ :=
            Subtype.ext hrel
          have ha1 : ClassGroup.mk0 aI = 1 := (ClassGroup.mk0_eq_one_iff aI.2).2 ⟨⟨-(b - v), 1⟩, rfl⟩
          have hu1 : ClassGroup.mk0 uI = 1 := (ClassGroup.mk0_eq_one_iff uI.2).2 ⟨⟨u, 0⟩, rfl⟩
          have := congrArg ClassGroup.mk0 hsub
          simpa only [map_mul, ha1, hu1, one_mul] using this
        let v' : F[X] := (b - v) %ₘ w₀
        have hv'_mod : v' %ₘ w₀ = v' := by
          by_cases h0 : w₀.natDegree = 0
          · simp [v', eq_one_of_monic_natDegree_zero hw0m h0]
          · exact (modByMonic_eq_self_iff hw0m).2 (degree_modByMonic_lt (b - v) hw0m)
        have hsub_dvd : w₀ ∣ (b - v) - v' := ⟨(b - v) /ₘ w₀, by
          have := modByMonic_add_div (b - v) w₀; linear_combination -this⟩
        have hideal_eq : (mumfordIdeal w₀ (b - v) : Ideal (HypRing f b)) = mumfordIdeal w₀ v' :=
          mumfordIdeal_eq_of_dvd_sub hsub_dvd
        have hv'_dvd : w₀ ∣ f + b * v' - v' ^ 2 := by
          have h1 : w₀ ∣ f + b * (b - v) - (b - v) ^ 2 := by
            obtain ⟨e, he⟩ := hassoc
            refine ⟨u * (e⁻¹ : F[X]ˣ).val, ?_⟩
            have hww : w = w₀ * (e⁻¹ : F[X]ˣ).val := by
              rw [← he, mul_assoc, Units.mul_inv, mul_one]
            calc f + b * (b - v) - (b - v) ^ 2 = f + b * v - v ^ 2 := by ring
              _ = u * w := hw
              _ = w₀ * (u * (e⁻¹ : F[X]ˣ).val) := by rw [hww]; ring
          obtain ⟨q, hq⟩ := hsub_dvd
          have hdiff : (f + b * v' - v' ^ 2) - (f + b * (b - v) - (b - v) ^ 2) =
              w₀ * (q * (v' - v)) := by linear_combination hq * (v' - v)
          have h2 := dvd_add h1 (⟨q * (v' - v), hdiff⟩ : w₀ ∣ _)
          have : (f + b * (b - v) - (b - v) ^ 2) +
              ((f + b * v' - v' ^ 2) - (f + b * (b - v) - (b - v) ^ 2)) =
              f + b * v' - v' ^ 2 := by ring
          rwa [this] at h2
        obtain ⟨u', v'', hu'', hle'', hvm'', hdvd'', hmk''⟩ :=
          ih w₀ v' hw0m (by omega) hv'_mod hv'_dvd
        refine ⟨u', v'', hu'', hle'', hvm'', hdvd'', ?_⟩
        rw [hmk_eq]
        convert hmk'' using 2
        exact Subtype.ext hideal_eq
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨u, v, hu, hvm, hdvd, hmk⟩ := exists_mumford_rep hb hf hic I
  obtain ⟨u', v', hu', hle', hvm', hdvd', hmk'⟩ := hred u.natDegree u v hu le_rfl hvm hdvd
  exact ⟨u', v', hu', hle', hvm', hdvd', hmk.trans hmk'⟩

/-! ## Elementary finiteness and `|ClassGroup (HypRing f b)| ≤ 4 q²` bound -/

section ClassGroupBound

private lemma card_quad_eq_le_two [Fintype F] [DecidableEq F] (c d : F) :
    #{y : F | y ^ 2 = c * y + d} ≤ 2 := by
  let p : F[X] := X ^ 2 - C c * X - C d
  have hp_ne : p ≠ 0 := fun h0 => by
    have := congrArg (fun r : F[X] => r.coeff 2) h0
    simp [p, coeff_X_pow] at this
  have hsub : (univ.filter fun y : F => y ^ 2 = c * y + d) ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot]
    simp only [p, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    linear_combination (mem_filter.1 hy).2
  calc #{y : F | y ^ 2 = c * y + d}
      ≤ p.roots.toFinset.card := card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 2 := (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))

private lemma monic_deg2_cases {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    Irreducible u ∨ ∃ r₁ r₂ : F, u = (X - C r₁) * (X - C r₂) := by
  by_cases hirr : Irreducible u
  · left; exact hirr
  · right
    have hnu : ¬ IsUnit u := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
    have hfact : ∃ a c : F[X], u = a * c ∧ ¬ IsUnit a ∧ ¬ IsUnit c := by
      by_contra hall; push Not at hall
      exact hirr ⟨hnu, fun a c hac => by
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · exact Or.inr (hall a c hac ha)⟩
    obtain ⟨a, c, hab, ha, hc⟩ := hfact
    have ha0 : a ≠ 0 := fun h => hu.ne_zero (by rw [hab, h, zero_mul])
    have hc0 : c ≠ 0 := fun h => hu.ne_zero (by rw [hab, h, mul_zero])
    have had_pos : 1 ≤ a.natDegree := by
      by_contra h0
      have hC := eq_C_of_natDegree_eq_zero (show a.natDegree = 0 by omega)
      exact ha (by rw [hC]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun e => ha0 (by rw [hC, e, map_zero])))
    have hcd_pos : 1 ≤ c.natDegree := by
      by_contra h0
      have hC := eq_C_of_natDegree_eq_zero (show c.natDegree = 0 by omega)
      exact hc (by rw [hC]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun e => hc0 (by rw [hC, e, map_zero])))
    have hsum : a.natDegree + c.natDegree = 2 := by rw [← natDegree_mul ha0 hc0, ← hab, hd]
    have had1 : a.natDegree = 1 := by omega
    have hcd1 : c.natDegree = 1 := by omega
    have hlc : a.leadingCoeff * c.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hu.leadingCoeff]
    have hlin : ∀ (p : F[X]), p ≠ 0 → p.natDegree = 1 →
        p = C p.leadingCoeff * (X - C (-p.coeff 0 / p.leadingCoeff)) := by
      intro p hp0 hpd
      have hne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
      ext n; match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
          div_eq_mul_inv, neg_mul, neg_neg]
        rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      | 1 => simp [leadingCoeff, hpd]
      | n + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [coeff_C_mul, coeff_X]
    refine ⟨-a.coeff 0 / a.leadingCoeff, -c.coeff 0 / c.leadingCoeff, ?_⟩
    conv_lhs => rw [hab, hlin a ha0 had1, hlin c hc0 hcd1]
    calc C a.leadingCoeff * (X - C (-a.coeff 0 / a.leadingCoeff)) *
          (C c.leadingCoeff * (X - C (-c.coeff 0 / c.leadingCoeff)))
        = C (a.leadingCoeff * c.leadingCoeff) *
          ((X - C (-a.coeff 0 / a.leadingCoeff)) * (X - C (-c.coeff 0 / c.leadingCoeff))) := by
            rw [map_mul]; ring
      _ = _ := by rw [hlc, map_one, one_mul]

private def monicQuad (p : F × F) : F[X] := X ^ 2 + C p.1 * X + C p.2

private lemma monicQuad_natDegree (p : F × F) : (monicQuad p).natDegree = 2 := by
  have hlt : (C p.1 * X + C p.2).natDegree < (X ^ 2 : F[X]).natDegree := by
    have h1 : (C p.1 * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (C p.2).natDegree ≤ 0 := by simp
    have := (natDegree_add_le _ _).trans (max_le h1 (h2.trans (by decide)))
    simp only [natDegree_X_pow]; omega
  rw [monicQuad, add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma monicQuad_injective : Function.Injective (monicQuad (F := F)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ e
  have hc1 := congrArg (fun q : F[X] => q.coeff 1) e
  have hc0 := congrArg (fun q : F[X] => q.coeff 0) e
  simp [monicQuad, coeff_X_pow] at hc1 hc0
  exact Prod.ext hc1 hc0

private lemma monicQuad_surj {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    monicQuad (u.coeff 1, u.coeff 0) = u := by
  ext n; match n with
  | 0 => simp [monicQuad]
  | 1 => simp [monicQuad, coeff_X_pow]
  | 2 =>
    have hlc : u.coeff 2 = 1 := by have := hu.leadingCoeff; rwa [leadingCoeff, hd] at this
    simp [monicQuad, coeff_X_pow, hlc]
  | n + 3 =>
    have hz : u.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [monicQuad, coeff_X_pow, coeff_C_succ, hz]

private def reducedRepSet [Fintype F] [DecidableEq F] (f b : F[X]) : Finset (F[X] × F[X]) := by
  classical
  let eF := Fintype.equivFin F
  let R0 : Finset (F[X] × F[X]) := {(1, 0)}
  let R1 : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = b.eval p.1 * p.2 + f.eval p.1).image
      (fun p => (X - C p.1, C p.2))
  let R2s : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 = b.eval t.1 * t.2.2.1 + f.eval t.1 ∧
      t.2.2.2 ^ 2 = b.eval t.2.1 * t.2.2.2 + f.eval t.2.1).image
      (fun t => ((X - C t.1) * (X - C t.2.1),
        C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
        C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1)))
  let R2d : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = b.eval p.1 * p.2 + f.eval p.1).image
      (fun p => ((X - C p.1) ^ 2,
        C p.2 + C ((f.derivative.eval p.1 + b.derivative.eval p.1 * p.2) *
          (2 * p.2 - b.eval p.1)⁻¹) * (X - C p.1)))
  let irred2 : Finset F[X] :=
    ((univ : Finset (F × F)).image monicQuad).filter fun u => Irreducible u
  let linPolys : Finset F[X] :=
    (univ : Finset (F × F)).image fun p => C p.1 * X + C p.2
  let R2i : Finset (F[X] × F[X]) :=
    (irred2 ×ˢ linPolys).filter fun p => p.1 ∣ f + b * p.2 - p.2 ^ 2
  exact R0 ∪ R1 ∪ R2s ∪ R2d ∪ R2i

private lemma card_reducedRepSet_le [Fintype F] [DecidableEq F] (f b : F[X]) :
    #(reducedRepSet f b) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let eF := Fintype.equivFin F
  let S1 : Finset (F × F) :=
    (univ : Finset (F × F)).filter fun p => p.2 ^ 2 = b.eval p.1 * p.2 + f.eval p.1
  have hS1_le : #S1 ≤ 2 * q := by
    have hsum : #S1 = ∑ x : F, #(univ.filter fun y : F => y ^ 2 = b.eval x * y + f.eval x) := by
      simp_rw [S1, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    calc ∑ x : F, #(univ.filter fun y : F => y ^ 2 = b.eval x * y + f.eval x)
        ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => card_quad_eq_le_two _ _
      _ = 2 * q := by simp [q, mul_comm]
  let S2s : Finset (F × F × F × F) :=
    (univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 = b.eval t.1 * t.2.2.1 + f.eval t.1 ∧
      t.2.2.2 ^ 2 = b.eval t.2.1 * t.2.2.2 + f.eval t.2.1
  have hS2s_le : #S2s ≤ 2 * q * (q - 1) := by
    let pairs := (univ : Finset (F × F)).filter fun p => eF p.1 < eF p.2
    have hpairs : 2 * #pairs = q * (q - 1) := by
      let pairs' := (univ : Finset (F × F)).filter fun p => eF p.2 < eF p.1
      have hcard_eq : #pairs' = #pairs :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simpa [pairs, pairs'] using hp)
          (fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
          (fun p hp => ⟨(p.2, p.1), by simpa [pairs, pairs'] using hp, rfl⟩)
      have hdisj : Disjoint pairs pairs' :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 => lt_asymm h1 h2
      have hunion : pairs ∪ pairs' = univ.offDiag := by
        ext ⟨a, c⟩
        simp only [pairs, pairs', mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
        exact ⟨fun h => h.elim (fun hlt heq => by subst heq; exact lt_irrefl _ hlt)
            (fun hlt heq => by subst heq; exact lt_irrefl _ hlt),
          fun hne => lt_or_gt_of_ne (fun e => hne (eF.injective e))⟩
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.offDiag_card, Finset.card_univ, hcard_eq, ← two_mul] at htot
      have hqmul : q * q - q = q * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      change q * q - q = 2 * #pairs at htot
      omega
    have hsum : #S2s = ∑ p ∈ pairs,
        #(univ.filter fun y : F => y ^ 2 = b.eval p.1 * y + f.eval p.1) *
        #(univ.filter fun y : F => y ^ 2 = b.eval p.2 * y + f.eval p.2) := by
      simp_rw [S2s, Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hab : eF a < eF c
      · simp only [hab, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h1 : y2 ^ 2 = b.eval a * y2 + f.eval a
        · by_cases h2 : y1 ^ 2 = b.eval c * y1 + f.eval c <;> simp [h1, h2]
        · simp [h1]
      · simp [hab]
    rw [hsum]
    calc ∑ p ∈ pairs,
          #(univ.filter fun y : F => y ^ 2 = b.eval p.1 * y + f.eval p.1) *
          #(univ.filter fun y : F => y ^ 2 = b.eval p.2 * y + f.eval p.2)
        ≤ ∑ _p ∈ pairs, 4 := Finset.sum_le_sum fun _ _ =>
            Nat.mul_le_mul (card_quad_eq_le_two _ _) (card_quad_eq_le_two _ _)
      _ = 2 * (2 * #pairs) := by simp; ring
      _ = 2 * q * (q - 1) := by rw [hpairs]; ring
  let irred2 : Finset F[X] :=
    ((univ : Finset (F × F)).image monicQuad).filter fun u => Irreducible u
  let linPolys : Finset F[X] :=
    (univ : Finset (F × F)).image fun p => C p.1 * X + C p.2
  have hirred2_le : 2 * #irred2 ≤ q * (q - 1) := by
    let split2 : Finset F[X] :=
      ((univ : Finset (F × F)).filter fun p => eF p.1 ≤ eF p.2).image
        (fun p => (X - C p.1) * (X - C p.2))
    have hsplit_card : #split2 = #((univ : Finset (F × F)).filter fun p => eF p.1 ≤ eF p.2) := by
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hp₁ hp₂
      have hroot : ∀ r : F, ((X - C p₁.1) * (X - C p₁.2)).IsRoot r ↔
          ((X - C p₂.1) * (X - C p₂.2)).IsRoot r := fun r => by rw [heq]
      have hm1 : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 := by
        simpa [IsRoot, mul_eq_zero, sub_eq_zero] using (hroot p₁.1).1 (by simp [IsRoot])
      have hm2 : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 := by
        simpa [IsRoot, mul_eq_zero, sub_eq_zero] using (hroot p₁.2).1 (by simp [IsRoot])
      have hn1 : p₂.1 = p₁.1 ∨ p₂.1 = p₁.2 := by
        simpa [IsRoot, mul_eq_zero, sub_eq_zero] using (hroot p₂.1).2 (by simp [IsRoot])
      have hn2 : p₂.2 = p₁.1 ∨ p₂.2 = p₁.2 := by
        simpa [IsRoot, mul_eq_zero, sub_eq_zero] using (hroot p₂.2).2 (by simp [IsRoot])
      rcases hm1 with h1 | h1
      · rcases hn2 with h2 | h2
        · exact Prod.ext h1 (by
            rcases hm2 with hm2 | hm2
            · rw [hm2, eF.injective (show eF p₂.2 = eF p₂.1 by rw [h2, h1])]
            · exact hm2)
        · exact Prod.ext h1 h2.symm
      · rcases hn1 with h2 | h2
        · have h12 : p₂.1 = p₂.2 := eF.injective (le_antisymm hp₂ (by
            have : eF p₁.1 = eF p₂.2 := congrArg eF h1
            have : eF p₂.1 = eF p₁.1 := congrArg eF h2
            omega))
          refine Prod.ext (h1.trans h12.symm) ?_
          rcases hm2 with hm2 | hm2
          · exact hm2.trans h12
          · exact hm2
        · have h12 : p₁.1 = p₁.2 := eF.injective (le_antisymm hp₁ (by
            have : eF p₂.1 = eF p₁.2 := congrArg eF h2
            have : eF p₁.1 = eF p₂.2 := congrArg eF h1
            omega))
          have h21 : p₂.1 = p₂.2 := by rw [h2, ← h12, h1]
          exact Prod.ext (by rw [h1, ← h21]) (by rw [← h12, h1])
    have hsplit_ge : 2 * #split2 = q * (q + 1) := by
      rw [hsplit_card]
      let leP := (univ : Finset (F × F)).filter fun p => eF p.1 ≤ eF p.2
      let gtP := (univ : Finset (F × F)).filter fun p => eF p.2 < eF p.1
      have hdisj : Disjoint leP gtP :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 => not_lt_of_ge h1 h2
      have hunion : leP ∪ gtP = univ := by
        ext p; simp only [leP, gtP, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact le_or_gt _ _
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_prod] at htot
      have hlt_eq : #gtP = #(leP.filter fun p => p.1 ≠ p.2) :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by
            simp only [gtP, leP, mem_filter, mem_univ, true_and] at hp ⊢
            exact ⟨le_of_lt hp, fun e => by rw [e] at hp; exact lt_irrefl _ hp⟩)
          (fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
          (fun p hp => by
            simp only [gtP, leP, mem_filter, mem_univ, true_and] at hp ⊢
            exact ⟨(p.2, p.1), lt_of_le_of_ne hp.1 (fun e => hp.2 (eF.injective e)), rfl⟩)
      have hdiag : #(leP.filter fun p => p.1 = p.2) = q :=
        Finset.card_bij (fun p _ => p.1)
          (fun _ _ => mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ e => by
            simp only [leP, mem_filter, mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext e (hp₁.2.symm.trans (e.trans hp₂.2)))
          (fun a _ => ⟨(a, a), by simp [leP], rfl⟩)
      have hsum_le := Finset.card_filter_add_card_filter_not (s := leP) (p := fun p => p.1 = p.2)
      rw [hdiag, ← hlt_eq] at hsum_le
      have htot' : #leP + #gtP = q * q := htot.symm
      have hq1 : q * (q + 1) = q * q + q := by ring
      have h2le : 2 * #split2 = 2 * #leP := by rw [hsplit_card]
      change q + #gtP = #leP at hsum_le
      omega
    have hdisj_i : Disjoint irred2 split2 := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hirr := (mem_filter.1 hu1).2
      obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_image.1 hu2
      exact (hirr.isUnit_or_isUnit rfl).elim (not_isUnit_X_sub_C a) (not_isUnit_X_sub_C c)
    have hsub_i : irred2 ∪ split2 ⊆ (univ : Finset (F × F)).image monicQuad := by
      intro u hu
      rcases mem_union.1 hu with h1 | h2
      · exact (mem_filter.1 h1).1
      · obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_image.1 h2
        have hm : ((X - C a) * (X - C c)).Monic := (monic_X_sub_C a).mul (monic_X_sub_C c)
        have hd : ((X - C a) * (X - C c)).natDegree = 2 := by
          rw [natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero c),
            natDegree_X_sub_C, natDegree_X_sub_C]
        exact mem_image.2 ⟨_, mem_univ _, monicQuad_surj hm hd⟩
    have hle_sum : #irred2 + #split2 ≤ q * q :=
      calc #irred2 + #split2 = #(irred2 ∪ split2) := (Finset.card_union_of_disjoint hdisj_i).symm
        _ ≤ #((univ : Finset (F × F)).image monicQuad) := card_le_card hsub_i
        _ = q * q := by rw [card_image_of_injective _ monicQuad_injective, card_univ, Fintype.card_prod]
    have hqsub : q * (q - 1) + q * (q + 1) = 2 * (q * q) := by
      have h1 : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h2 : q * (q + 1) = q * q + q := by ring
      have hqle : q ≤ q * q := Nat.le_mul_self q
      omega
    omega
  let R2i : Finset (F[X] × F[X]) :=
    (irred2 ×ˢ linPolys).filter fun p => p.1 ∣ f + b * p.2 - p.2 ^ 2
  have hS2i_le : #R2i ≤ q * (q - 1) := by
    have hsum : #R2i = ∑ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + b * v - v ^ 2) := by
      simp_rw [R2i, Finset.card_filter, Finset.sum_product]
    have hfiber : ∀ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + b * v - v ^ 2) ≤ 2 := by
      intro u hu
      have hirr : Irreducible u := (mem_filter.1 hu).2
      have hdeg2 : u.natDegree = 2 := by
        obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hu).1
        exact monicQuad_natDegree p
      let : Fact (Irreducible u) := ⟨hirr⟩
      let K := AdjoinRoot u
      let φ : F[X] →+* K := AdjoinRoot.mk u
      have hker : ∀ p : F[X], u ∣ p ↔ φ p = 0 := fun _ => AdjoinRoot.mk_eq_zero.symm
      let pK : K[X] := X ^ 2 - C (φ b) * X - C (φ f)
      have hpK_ne : pK ≠ 0 := fun h0 => by
        have := congrArg (fun r : K[X] => r.coeff 2) h0
        simp [pK, coeff_X_pow] at this
      have hinj_lin : Set.InjOn φ (linPolys.filter fun v => u ∣ f + b * v - v ^ 2) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have hd : u ∣ v₁ - v₂ := (hker _).2 (by rw [map_sub, heq, sub_self])
        have hv1_deg : v₁.natDegree ≤ 1 := by
          obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_image.1 (mem_filter.1 hv₁).1
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
            (by simp))
        have hv2_deg : v₂.natDegree ≤ 1 := by
          obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_image.1 (mem_filter.1 hv₂).1
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
            (by simp))
        by_contra hne
        have hlo := natDegree_le_of_dvd hd (sub_ne_zero.2 hne)
        have hhi := (natDegree_sub_le v₁ v₂).trans (max_le hv1_deg hv2_deg)
        omega
      have hsub_r : (linPolys.filter fun v => u ∣ f + b * v - v ^ 2).image φ ⊆ pK.roots.toFinset := by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
        have h0 : φ (f + b * v - v ^ 2) = 0 := (hker _).1 (mem_filter.1 hv).2
        rw [Multiset.mem_toFinset, mem_roots hpK_ne, IsRoot]
        simp only [pK, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
        simp only [map_sub, map_add, map_mul, map_pow] at h0
        linear_combination -h0
      calc #(linPolys.filter fun v => u ∣ f + b * v - v ^ 2)
          = #((linPolys.filter fun v => u ∣ f + b * v - v ^ 2).image φ) :=
            (card_image_of_injOn hinj_lin).symm
        _ ≤ pK.roots.toFinset.card := card_le_card hsub_r
        _ ≤ pK.roots.card := Multiset.toFinset_card_le _
        _ ≤ pK.natDegree := card_roots' pK
        _ ≤ 2 := (natDegree_sub_le _ _).trans (max_le
            ((natDegree_sub_le _ _).trans (max_le (by simp)
              ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    rw [hsum]
    calc ∑ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + b * v - v ^ 2)
        ≤ ∑ _u ∈ irred2, 2 := Finset.sum_le_sum hfiber
      _ = 2 * #irred2 := by simp [mul_comm]
      _ ≤ q * (q - 1) := hirred2_le
  dsimp only [reducedRepSet]
  have h1 : #({((1 : F[X]), (0 : F[X]))} : Finset (F[X] × F[X])) ≤ 1 := by simp
  have h2 : #(S1.image (fun p => (X - C p.1, C p.2))) ≤ 2 * q := card_image_le.trans hS1_le
  have h3 : #(S2s.image (fun t => ((X - C t.1) * (X - C t.2.1),
      C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
      C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1)))) ≤ 2 * q * (q - 1) :=
    card_image_le.trans hS2s_le
  have h4 : #(S1.image (fun p => ((X - C p.1) ^ 2,
      C p.2 + C ((f.derivative.eval p.1 + b.derivative.eval p.1 * p.2) *
        (2 * p.2 - b.eval p.1)⁻¹) * (X - C p.1)))) ≤ 2 * q :=
    card_image_le.trans hS1_le
  have htot :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)) h4)) hS2i_le)
  have hbound : 1 + 2 * q + 2 * q * (q - 1) + 2 * q + q * (q - 1) ≤ 4 * q ^ 2 := by
    have hmul : q * (q - 1) = q ^ 2 - q := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
    have hqle : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    have hq4 : 4 ≤ q ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
    zify [hqle, show 1 ≤ q by omega] at hmul ⊢
    nlinarith
  exact htot.trans hbound

private lemma mem_reducedRepSet [Fintype F] [DecidableEq F] (hsm : IsSmooth f b)
    {u v : F[X]} (hu : u.Monic) (hle : u.natDegree ≤ 2) (hvm : v %ₘ u = v)
    (hdvd : u ∣ f + b * v - v ^ 2) :
    (u, v) ∈ reducedRepSet f b := by
  classical
  have hv_lt : v = 0 ∨ v.natDegree < u.natDegree := by
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · right
      have hdl := degree_modByMonic_lt v hu
      rw [hvm, degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hdl
      exact_mod_cast hdl
  dsimp only [reducedRepSet]
  have hcases : u.natDegree = 0 ∨ u.natDegree = 1 ∨ u.natDegree = 2 := by omega
  rcases hcases with h0 | h1 | h2d
  · have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hu h0
    have hv0 : v = 0 := by rcases hv_lt with h | h; exact h; omega
    simp [hu1, hv0]
  · have hu_eq : u = X - C (-u.coeff 0) := by
      ext n; match n with
      | 0 => simp
      | 1 =>
        have hlc : u.coeff 1 = 1 := by have := hu.leadingCoeff; rwa [leadingCoeff, h1] at this
        simp [hlc]
      | n + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [coeff_X]
    have hv_deg : v.natDegree = 0 := by
      rcases hv_lt with h | h
      · subst h; simp
      · omega
    have hv_eq : v = C (v.coeff 0) := eq_C_of_natDegree_eq_zero hv_deg
    have hpt : (v.coeff 0) ^ 2 = b.eval (-u.coeff 0) * v.coeff 0 + f.eval (-u.coeff 0) := by
      rw [hu_eq, hv_eq, dvd_iff_isRoot, IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_C] at hdvd
      linear_combination -hdvd
    have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter
        fun p => p.2 ^ 2 = b.eval p.1 * p.2 + f.eval p.1).image (fun p => (X - C p.1, C p.2)) :=
      mem_image.2 ⟨(-u.coeff 0, v.coeff 0), by simp [hpt], Prod.ext hu_eq.symm hv_eq.symm⟩
    simp only [mem_union]; left; left; left; right; exact hmem
  · have hv_le1 : v.natDegree ≤ 1 := by
      rcases hv_lt with h | h
      · subst h; simp
      · omega
    have hv_lin : v = C (v.coeff 1) * X + C (v.coeff 0) := by
      ext n; match n with
      | 0 => simp
      | 1 => simp
      | n + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rcases monic_deg2_cases hu h2d with hirr | ⟨r₁, r₂, hr⟩
    · have hmem : (u, v) ∈ (((univ.image monicQuad).filter fun u => Irreducible u) ×ˢ
          ((univ : Finset (F × F)).image fun p => C p.1 * X + C p.2)).filter
          fun p => p.1 ∣ f + b * p.2 - p.2 ^ 2 := by
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨?_, hirr⟩, ?_⟩, hdvd⟩
        · exact mem_image.2 ⟨(u.coeff 1, u.coeff 0), mem_univ _, monicQuad_surj hu h2d⟩
        · exact mem_image.2 ⟨(v.coeff 1, v.coeff 0), mem_univ _, hv_lin.symm⟩
      simp only [mem_union]; right; exact hmem
    · by_cases heq : r₁ = r₂
      · subst heq; rw [← sq] at hr
        set y := v.eval r₁
        have hpt : y ^ 2 = b.eval r₁ * y + f.eval r₁ := by
          have hd1 : X - C r₁ ∣ f + b * v - v ^ 2 :=
            dvd_trans (dvd_pow_self _ two_ne_zero) (hr ▸ hdvd)
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_add, eval_mul, eval_pow] at hd1
          linear_combination -hd1
        have hder : (f + b * v - v ^ 2).derivative.eval r₁ = 0 := by
          obtain ⟨w, hw⟩ := hr ▸ hdvd
          have hd1 : X - C r₁ ∣ (f + b * v - v ^ 2).derivative := by
            rw [hw, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
            exact ⟨C 2 * w + (X - C r₁) * w.derivative, by simp [map_ofNat]; ring⟩
          exact dvd_iff_isRoot.1 hd1
        have hv_der : v.derivative.eval r₁ = v.coeff 1 := by
          conv_lhs => rw [hv_lin]
          rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_X, mul_one, derivative_C, add_zero, eval_C]
        simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
          eval_sub, eval_add, eval_mul, eval_C, Nat.cast_ofNat,
          show (2 - 1 : ℕ) = 1 by decide, pow_one, hv_der] at hder
        have hram_ne : 2 * y - b.eval r₁ ≠ 0 := fun h0 => by
          apply hsm r₁ y hpt h0
          change f.derivative.eval r₁ + b.derivative.eval r₁ * v.eval r₁ = 0
          linear_combination hder + v.coeff 1 * h0
        have hslope : v.coeff 1 =
            (f.derivative.eval r₁ + b.derivative.eval r₁ * y) * (2 * y - b.eval r₁)⁻¹ := by
          have hmul : v.coeff 1 * (2 * y - b.eval r₁) =
              f.derivative.eval r₁ + b.derivative.eval r₁ * y := by
            change v.coeff 1 * (2 * v.eval r₁ - b.eval r₁) =
              f.derivative.eval r₁ + b.derivative.eval r₁ * v.eval r₁
            linear_combination -hder
          rw [← hmul, mul_assoc, mul_inv_cancel₀ hram_ne, mul_one]
        have hv_eq : v = C y + C ((f.derivative.eval r₁ + b.derivative.eval r₁ * y) *
            (2 * y - b.eval r₁)⁻¹) * (X - C r₁) := by
          rw [← hslope]
          have hy : y = v.coeff 1 * r₁ + v.coeff 0 := by
            change v.eval r₁ = _; rw [hv_lin]; simp
          conv_lhs => rw [hv_lin]
          rw [hy]; simp only [map_add, map_mul]; ring
        have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter
            fun p => p.2 ^ 2 = b.eval p.1 * p.2 + f.eval p.1).image
            (fun p => ((X - C p.1) ^ 2,
              C p.2 + C ((f.derivative.eval p.1 + b.derivative.eval p.1 * p.2) *
                (2 * p.2 - b.eval p.1)⁻¹) * (X - C p.1))) :=
          mem_image.2 ⟨(r₁, y), by simp [hpt], Prod.ext hr.symm hv_eq.symm⟩
        simp only [mem_union]; left; right; exact hmem
      · let eF := Fintype.equivFin F
        have hord : ∃ a c : F, eF a < eF c ∧ u = (X - C a) * (X - C c) := by
          rcases lt_or_gt_of_ne (fun h => heq (eF.injective h)) with h | h
          · exact ⟨r₁, r₂, h, hr⟩
          · exact ⟨r₂, r₁, h, by rw [hr, mul_comm]⟩
        obtain ⟨a, c, hac, hu_eq⟩ := hord
        have hne : a ≠ c := fun h => by rw [h] at hac; exact lt_irrefl _ hac
        set ya := v.eval a
        set yc := v.eval c
        have hya : ya ^ 2 = b.eval a * ya + f.eval a := by
          have hd1 : X - C a ∣ f + b * v - v ^ 2 := dvd_trans (dvd_mul_right _ _) (hu_eq ▸ hdvd)
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_add, eval_mul, eval_pow] at hd1
          linear_combination -hd1
        have hyc : yc ^ 2 = b.eval c * yc + f.eval c := by
          have hd1 : X - C c ∣ f + b * v - v ^ 2 := dvd_trans (dvd_mul_left _ _) (hu_eq ▸ hdvd)
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_add, eval_mul, eval_pow] at hd1
          linear_combination -hd1
        have hv_lag : v = C (ya * (a - c)⁻¹) * (X - C c) + C (yc * (c - a)⁻¹) * (X - C a) := by
          let L : F[X] := C (ya * (a - c)⁻¹) * (X - C c) + C (yc * (c - a)⁻¹) * (X - C a)
          have hsub_deg : (v - L).natDegree ≤ 1 := by
            refine (natDegree_sub_le _ _).trans (max_le hv_le1 ?_)
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
            · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
          have ha_eval : (v - L).eval a = 0 := by
            simp [L, ya, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hne)]
          have hc_eval : (v - L).eval c = 0 := by
            simp [L, yc, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hne.symm)]
          have hzero : v - L = 0 := by
            by_contra hnz
            have hcop : IsCoprime (X - C a) (X - C c) :=
              ⟨C (c - a)⁻¹, -C (c - a)⁻¹, by
                rw [show C (c - a)⁻¹ * (X - C a) + -C (c - a)⁻¹ * (X - C c) =
                  C (c - a)⁻¹ * C (c - a) by simp only [map_sub]; ring,
                  ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hne.symm), map_one]⟩
            have hlo : 2 ≤ (v - L).natDegree := by
              have hdeg2 : ((X - C a) * (X - C c)).natDegree = 2 := by
                rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
                  natDegree_X_sub_C, natDegree_X_sub_C]
              rw [← hdeg2]
              exact natDegree_le_of_dvd
                (hcop.mul_dvd (dvd_iff_isRoot.2 ha_eval) (dvd_iff_isRoot.2 hc_eval)) hnz
            omega
          exact sub_eq_zero.1 hzero
        have hmem : (u, v) ∈ ((univ : Finset (F × F × F × F)).filter fun t =>
            eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 = b.eval t.1 * t.2.2.1 + f.eval t.1 ∧
            t.2.2.2 ^ 2 = b.eval t.2.1 * t.2.2.2 + f.eval t.2.1).image
            (fun t => ((X - C t.1) * (X - C t.2.1),
              C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
              C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1))) :=
          mem_image.2 ⟨(a, c, ya, yc), by simp [hac, hya, hyc], Prod.ext hu_eq.symm hv_lag.symm⟩
        simp only [mem_union]; left; left; right; exact hmem

/-- **Unified finiteness and `4 q²` order bound for `ClassGroup (HypRing f b)`.** -/
theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F]
    (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) (hsm : IsSmooth f b)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b)) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    Finite (ClassGroup (HypRing f b)) ∧
      Nat.card (ClassGroup (HypRing f b)) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  let φ : reducedRepSet f b → ClassGroup (HypRing f b) := fun p =>
    if h : p.1.1 ≠ 0 then
      ClassGroup.mk0 ⟨mumfordIdeal p.1.1 p.1.2,
        mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero h)⟩
    else 1
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨u, v, hu, hle, hvm, hdvd, rfl⟩ := exists_reduced_mumford_rep hb hf hic c
    refine ⟨⟨(u, v), mem_reducedRepSet hsm hu hle hvm hdvd⟩, ?_⟩
    simp only [φ, dite_eq_left hu.ne_zero]
  have hfin : Finite (ClassGroup (HypRing f b)) := Finite.of_surjective φ hsurj
  have hle : Nat.card (ClassGroup (HypRing f b)) ≤ 4 * (Fintype.card F) ^ 2 :=
    calc Nat.card (ClassGroup (HypRing f b))
        ≤ Nat.card (reducedRepSet f b) := Nat.card_le_card_of_surjective φ hsurj
      _ = #(reducedRepSet f b) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ 4 * (Fintype.card F) ^ 2 := card_reducedRepSet_le f b
  exact ⟨hfin, hle⟩

end ClassGroupBound

/-! ## Rational `2`-torsion and Klein four-group -/

section TwoTorsion

lemma pointIdeal_not_principal (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) (hsm : IsSmooth f b)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b))
    {x y : F} (hpt : y ^ 2 = b.eval x * y + f.eval x) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x y,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing f b))⁰) ≠ 1 := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  intro h1
  obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
  let K : Ideal (HypRing f b) := pointIdeal x y
  have hlhs : K * K.map (starHom f b) = Ideal.span {⟨X - C x, 0⟩} := by
    rw [pointIdeal_map_star]; exact pointIdeal_mul_conj hsm hpt
  obtain ⟨c, hc, -, hsq⟩ :=
    eq_sq_mul_const_of_mul_star_eq hb hf hw (by simp) (X_sub_C_ne_zero x) hlhs
  obtain ⟨k, hk⟩ := rootMult_even_of_sq_eq hc (X_sub_C_ne_zero x) hsq x
  rw [rootMultiplicity_X_sub_C_self] at hk; omega

theorem orderOf_pointIdeal_eq_two (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5) (hsm : IsSmooth f b)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b))
    {x y : F} (hpt : y ^ 2 = b.eval x * y + f.eval x) (hram : b.eval x - y = y) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    orderOf (ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x y,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing f b))⁰)) = 2 := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  let c := ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x y,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing f b))⁰)
  have hne : c ≠ 1 := pointIdeal_not_principal hb hf hsm hic hpt
  have hsq : c ^ 2 = 1 := by
    rw [sq, ← map_mul, ClassGroup.mk0_eq_one_iff]
    refine ⟨⟨X - C x, 0⟩, ?_⟩
    have := pointIdeal_mul_conj hsm hpt
    rwa [hram] at this
  have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf c ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.1 h1)
  have hpos : 0 < orderOf c := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  change orderOf c = 2
  omega

theorem exists_klein_four_subgroup (hb : b.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsSmooth f b)
    (hic : haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf; IsIntegrallyClosed (HypRing f b))
    {x₁ x₂ y₁ y₂ : F} (hne : x₁ ≠ x₂)
    (hpt1 : y₁ ^ 2 = b.eval x₁ * y₁ + f.eval x₁) (hpt2 : y₂ ^ 2 = b.eval x₂ * y₂ + f.eval x₂)
    (hram1 : b.eval x₁ - y₁ = y₁) (hram2 : b.eval x₂ - y₂ = y₂) :
    haveI : IsDomain (HypRing f b) := isDomain_of_deg hb hf
    haveI : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
    let c₁ := ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x₁ y₁,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing f b))⁰)
    let c₂ := ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x₂ y₂,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₂ y₂)⟩ : (Ideal (HypRing f b))⁰)
    c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 ∧ c₁ ≠ 1 ∧ c₂ ≠ 1 ∧ c₁ ≠ c₂ ∧ c₁ * c₂ ≠ 1 := by
  have : IsDomain (HypRing f b) := isDomain_of_deg hb hf
  have : IsDedekindDomain (HypRing f b) := isDedekindDomain_of_isIntegrallyClosed hb hf hic
  let c₁ := ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x₁ y₁,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing f b))⁰)
  let c₂ := ClassGroup.mk0 (⟨pointIdeal (f := f) (b := b) x₂ y₂,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₂ y₂)⟩ : (Ideal (HypRing f b))⁰)
  have hord1 := orderOf_pointIdeal_eq_two hb hf hsm hic hpt1 hram1
  have hord2 := orderOf_pointIdeal_eq_two hb hf hsm hic hpt2 hram2
  have hc1_sq : c₁ ^ 2 = 1 := by rw [← hord1]; exact pow_orderOf_eq_one c₁
  have hc2_sq : c₂ ^ 2 = 1 := by rw [← hord2]; exact pow_orderOf_eq_one c₂
  have hc1_ne : c₁ ≠ 1 := fun h1 => by rw [orderOf_eq_one_iff.2 h1] at hord1; omega
  have hc2_ne : c₂ ≠ 1 := fun h1 => by rw [orderOf_eq_one_iff.2 h1] at hord2; omega
  have hprod_ne : c₁ * c₂ ≠ 1 := by
    classical
    intro h1
    rw [show c₁ * c₂ = ClassGroup.mk0 ((⟨pointIdeal (f := f) (b := b) x₁ y₁,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing f b))⁰) *
      ⟨pointIdeal (f := f) (b := b) x₂ y₂,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₂ y₂)⟩) from (map_mul _ _ _).symm] at h1
    obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
    let K : Ideal (HypRing f b) := pointIdeal x₁ y₁ * pointIdeal x₂ y₂
    set P : F[X] := (X - C x₁) * (X - C x₂)
    have hP_deg : P.natDegree = 2 := by simp [P, natDegree_mul, X_sub_C_ne_zero]
    have hP_ne : P ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    have hlhs : K * K.map (starHom f b) = Ideal.span {⟨P, 0⟩} := by
      have hKconj : K.map (starHom f b) = pointIdeal x₁ y₁ * pointIdeal x₂ y₂ := by
        simp only [K, Ideal.map_mul, pointIdeal_map_star, hram1, hram2]
      rw [hKconj]
      calc (pointIdeal x₁ y₁ * pointIdeal x₂ y₂) * (pointIdeal x₁ y₁ * pointIdeal x₂ y₂)
          = (pointIdeal x₁ y₁ * pointIdeal x₁ y₁) * (pointIdeal x₂ y₂ * pointIdeal x₂ y₂) := by ring
        _ = Ideal.span {⟨X - C x₁, 0⟩} * Ideal.span {⟨X - C x₂, 0⟩} := by
              have e1 := pointIdeal_mul_conj hsm hpt1; rw [hram1] at e1
              have e2 := pointIdeal_mul_conj hsm hpt2; rw [hram2] at e2
              rw [e1, e2]
        _ = Ideal.span {⟨P, 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact QuadraticAlgebra.ext (by simp [P]) (by simp)
    obtain ⟨c, hc, -, hsq⟩ := eq_sq_mul_const_of_mul_star_eq hb hf hw (by omega) hP_ne hlhs
    obtain ⟨k, hk⟩ := rootMult_even_of_sq_eq hc hP_ne hsq x₁
    rw [rootMultiplicity_mul hP_ne, rootMult_X_sub_C_ite, rootMult_X_sub_C_ite] at hk
    simp [hne.symm] at hk; omega
  have hc12_ne : c₁ ≠ c₂ := fun e => hprod_ne (by rw [e, ← sq, hc2_sq])
  exact ⟨hc1_sq, hc2_sq, hc1_ne, hc2_ne, hc12_ne, hprod_ne⟩

end TwoTorsion

end HypRing

end

end SidonGenusTwoCore
