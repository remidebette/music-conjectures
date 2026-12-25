module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary

/-!
# Sidon sets in the Jacobian `J(C)(𝔽_q)` of a genus-2 hyperelliptic curve

For any field `F` of characteristic `≠ 2` and any monic squarefree polynomial `f ∈ F[X]` of degree
`5`, the affine coordinate ring of the genus-2 curve `C : y² = f(x)` is
`HypRing f = F[X][Y] / (Y² - f(X))`, realised concretely as pairs `⟨a, b⟩` representing `a + b Y`.

Because `deg f = 5` is odd, the norm `N(a + b Y) = a² - f b²` satisfies a strict parity law:
`2 deg a ≠ 5 + 2 deg b`, so no cancellation ever occurs between `a²` and `f b²`. This makes every
step completely elementary:

1. **Integrality & Dedekind domain (`isDedekindDomain_of_squarefree`):**
   `HypRing f` is integrally closed in its fraction field (trace uses `char F ≠ 2`; norm uses
   `Squarefree f`), so `IsIntegralClosure.isDedekindDomain` gives `IsDedekindDomain (HypRing f)`
   and hence an abelian group `ClassGroup (HypRing f) ≅ J(C)(F)`.
2. **Mumford ideals (`mumfordIdeal`, `pointIdeal_mul_conj`):**
   For each `P = (x, y)` with `y² = f(x)`, `pointIdeal x y = (X - x, Y - y)` satisfies
   `pointIdeal x y * pointIdeal x (-y) = (X - x)`, so `[I_{(x, -y)}] = [I_{(x, y)}]⁻¹`.
3. **Sidon set from a half-set of `C_aff(F)` (`exists_isBabaiSosSidon_classGroup`):**
   If `[I₁][I₂] = [I₃][I₄]` in `ClassGroup (HypRing f)`, then `I₁ I₂ I_{ι P₃} I_{ι P₄} = (w)` for
   some `w = ⟨a, b⟩`. Multiplying by its conjugate gives
   `a² - f b² = c (X - x₁)(X - x₂)(X - x₃)(X - x₄)` with `c ∈ Fˣ`. The parity law forces `b = 0`,
   so `a² = c (X - x₁)(X - x₂)(X - x₃)(X - x₄)` in `F[X]`, forcing `{x₁, x₂, x₃, x₄}` to split
   into two equal pairs. Choosing one point per `x`-coordinate therefore gives an exact Babai–Sós
   Sidon set `S ⊆ Additive (ClassGroup (HypRing f))` of size `#{x ∈ F | IsSquare (f.eval x)}`.
-/

@[expose] public section

open Polynomial Finset
open scoped nonZeroDivisors

namespace SidonGenusTwo

noncomputable section

section HypRingDef

variable {F : Type*} [Field F]

/-- The quadratic coordinate ring `F[X][Y] / (Y² - f(X))` represented as `⟨a, b⟩ = a + b Y`. -/
@[ext]
structure HypRing (f : F[X]) where
  a : F[X]
  b : F[X]

namespace HypRing

variable {f : F[X]}

private lemma hext {x y : HypRing f} (ha : x.a = y.a) (hb : x.b = y.b) : x = y :=
  HypRing.ext ha hb

instance : CommRing (HypRing f) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a + f * x.b * y.b, x.a * y.b + x.b * y.a⟩
  natCast n := ⟨(n : F[X]), 0⟩
  intCast n := ⟨(n : F[X]), 0⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  add_assoc x y z := HypRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := HypRing.ext (zero_add _) (zero_add _)
  add_zero x := HypRing.ext (add_zero _) (add_zero _)
  add_comm x y := HypRing.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := HypRing.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := HypRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := HypRing.ext
    (show (x.a * y.a + f * x.b * y.b) * z.a + f * (x.a * y.b + x.b * y.a) * z.b =
          x.a * (y.a * z.a + f * y.b * z.b) + f * x.b * (y.a * z.b + y.b * z.a) by ring)
    (show (x.a * y.a + f * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
          x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + f * y.b * z.b) by ring)
  one_mul x := HypRing.ext
    (show 1 * x.a + f * 0 * x.b = x.a by ring)
    (show 1 * x.b + 0 * x.a = x.b by ring)
  mul_one x := HypRing.ext
    (show x.a * 1 + f * x.b * 0 = x.a by ring)
    (show x.a * 0 + x.b * 1 = x.b by ring)
  left_distrib x y z := HypRing.ext
    (show x.a * (y.a + z.a) + f * x.b * (y.b + z.b) =
          (x.a * y.a + f * x.b * y.b) + (x.a * z.a + f * x.b * z.b) by ring)
    (show x.a * (y.b + z.b) + x.b * (y.a + z.a) =
          (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a) by ring)
  right_distrib x y z := HypRing.ext
    (show (x.a + y.a) * z.a + f * (x.b + y.b) * z.b =
          (x.a * z.a + f * x.b * z.b) + (y.a * z.a + f * y.b * z.b) by ring)
    (show (x.a + y.a) * z.b + (x.b + y.b) * z.a =
          (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a) by ring)
  zero_mul x := HypRing.ext
    (show 0 * x.a + f * 0 * x.b = 0 by ring)
    (show 0 * x.b + 0 * x.a = 0 by ring)
  mul_zero x := HypRing.ext
    (show x.a * 0 + f * x.b * 0 = 0 by ring)
    (show x.a * 0 + x.b * 0 = 0 by ring)
  mul_comm x y := HypRing.ext
    (show x.a * y.a + f * x.b * y.b = y.a * x.a + f * y.b * x.b by ring)
    (show x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a by ring)
  natCast_zero := HypRing.ext Nat.cast_zero rfl
  natCast_succ n := HypRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := HypRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := HypRing.ext (Int.cast_negSucc n) neg_zero.symm
  nsmul_zero x := HypRing.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := HypRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := HypRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := HypRing.ext
    (show ((n.succ : ℕ) : ℤ) • x.a = (n : ℤ) • x.a + x.a by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (show ((n.succ : ℕ) : ℤ) • x.b = (n : ℤ) • x.b + x.b by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := HypRing.ext
    (show Int.negSucc n • x.a = -(((n.succ : ℕ) : ℤ) • x.a) by
      rw [negSucc_zsmul, natCast_zsmul])
    (show Int.negSucc n • x.b = -(((n.succ : ℕ) : ℤ) • x.b) by
      rw [negSucc_zsmul, natCast_zsmul])

@[simp] lemma zero_a : (0 : HypRing f).a = 0 := rfl
@[simp] lemma zero_b : (0 : HypRing f).b = 0 := rfl
@[simp] lemma one_a : (1 : HypRing f).a = 1 := rfl
@[simp] lemma one_b : (1 : HypRing f).b = 0 := rfl
@[simp] lemma add_a (x y : HypRing f) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : HypRing f) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : HypRing f) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : HypRing f) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : HypRing f) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : HypRing f) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : HypRing f) : (x * y).a = x.a * y.a + f * x.b * y.b := rfl
@[simp] lemma mul_b (x y : HypRing f) : (x * y).b = x.a * y.b + x.b * y.a := rfl

/-- The generator `Y = ⟨0, 1⟩` with `Y² = f`. -/
def Y (f : F[X]) : HypRing f := ⟨0, 1⟩

/-- Conjugation `a + b Y ↦ a - b Y`. -/
def conj (x : HypRing f) : HypRing f := ⟨x.a, -x.b⟩

@[simp] lemma conj_a (x : HypRing f) : x.conj.a = x.a := rfl
@[simp] lemma conj_b (x : HypRing f) : x.conj.b = -x.b := rfl
@[simp] lemma conj_conj (x : HypRing f) : x.conj.conj = x := HypRing.ext rfl (neg_neg _)

def conjHom (f : F[X]) : HypRing f →+* HypRing f where
  toFun := conj
  map_one' := HypRing.ext rfl neg_zero
  map_mul' x y := HypRing.ext (by simp) (by simp; ring)
  map_zero' := HypRing.ext rfl neg_zero
  map_add' x y := HypRing.ext rfl (by simp; ring)

/-- Norm `N(a + b Y) = a² - f b² ∈ F[X]`. -/
def norm (x : HypRing f) : F[X] := x.a ^ 2 - f * x.b ^ 2

lemma mul_conj (x : HypRing f) : x * x.conj = ⟨x.norm, 0⟩ :=
  HypRing.ext (by simp [norm]; ring) (by simp; ring)

lemma norm_mul (x y : HypRing f) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_a, mul_b]; ring

lemma norm_one : (1 : HypRing f).norm = 1 := by simp [norm]
lemma norm_zero : (0 : HypRing f).norm = 0 := by simp [norm]
lemma norm_conj (x : HypRing f) : x.conj.norm = x.norm := by simp [norm]

/-- Canonical algebra map `F[X] →+* HypRing f`. -/
def ofPoly (f : F[X]) : F[X] →+* HypRing f where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := HypRing.ext (by simp) (by simp)
  map_zero' := rfl
  map_add' p q := HypRing.ext rfl (add_zero 0).symm

@[simp] lemma ofPoly_a (p : F[X]) : (ofPoly f p).a = p := rfl
@[simp] lemma ofPoly_b (p : F[X]) : (ofPoly f p).b = 0 := rfl

instance : Algebra F[X] (HypRing f) := (ofPoly f).toAlgebra

lemma ofPoly_injective : Function.Injective (ofPoly f) := fun _ _ h => congrArg HypRing.a h

/-- **Parity law for odd-degree `f`:** if `f.natDegree = 5` and `x ≠ 0`, then `x.norm ≠ 0` and
`2 deg(x.a) ≤ deg(x.norm)` (if `x.a ≠ 0`), `5 + 2 deg(x.b) ≤ deg(x.norm)` (if `x.b ≠ 0`). -/
lemma norm_ne_zero_and_deg (hf : f.natDegree = 5) (hf0 : f ≠ 0) {x : HypRing f} (hx : x ≠ 0) :
    x.norm ≠ 0 ∧
      (x.a ≠ 0 → 2 * x.a.natDegree ≤ x.norm.natDegree) ∧
      (x.b ≠ 0 → 5 + 2 * x.b.natDegree ≤ x.norm.natDegree) := by
  by_cases hb : x.b = 0
  · have ha : x.a ≠ 0 := fun h0 => hx (by ext <;> simp [h0, hb])
    have hn : x.norm = x.a ^ 2 := by simp [norm, hb]
    have hd : x.norm.natDegree = 2 * x.a.natDegree := by rw [hn, natDegree_pow]
    exact ⟨by rw [hn]; exact pow_ne_zero 2 ha, fun _ => hd.ge, fun h => absurd hb h⟩
  · by_cases ha : x.a = 0
    · have hn : x.norm = -(f * x.b ^ 2) := by simp [norm, ha]
      have hd : x.norm.natDegree = 5 + 2 * x.b.natDegree := by
        rw [hn, natDegree_neg, natDegree_mul hf0 (pow_ne_zero 2 hb), hf, natDegree_pow]
      exact ⟨by rw [hn]; exact neg_ne_zero.2 (mul_ne_zero hf0 (pow_ne_zero 2 hb)),
        fun h => absurd ha h, fun _ => hd.ge⟩
    · have hda : (x.a ^ 2).natDegree = 2 * x.a.natDegree := natDegree_pow _ _
      have hdb : (f * x.b ^ 2).natDegree = 5 + 2 * x.b.natDegree := by
        rw [natDegree_mul hf0 (pow_ne_zero 2 hb), hf, natDegree_pow]
      have hne_deg : (x.a ^ 2).natDegree ≠ (f * x.b ^ 2).natDegree := by omega
      have hn_ne : x.norm ≠ 0 := fun h0 => hne_deg (congrArg natDegree (sub_eq_zero.1 h0))
      have hndeg : x.norm.natDegree = max (2 * x.a.natDegree) (5 + 2 * x.b.natDegree) := by
        rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · rw [norm, natDegree_sub_eq_right_of_natDegree_lt hlt, hdb]; omega
        · rw [norm, natDegree_sub_eq_left_of_natDegree_lt hgt, hda]; omega
      exact ⟨hn_ne, fun _ => by rw [hndeg]; exact le_max_left _ _,
        fun _ => by rw [hndeg]; exact le_max_right _ _⟩

lemma norm_eq_zero_iff (hf : f.natDegree = 5) (hf0 : f ≠ 0) {x : HypRing f} :
    x.norm = 0 ↔ x = 0 :=
  ⟨fun h0 => by by_contra hx; exact (norm_ne_zero_and_deg hf hf0 hx).1 h0,
   fun h => by rw [h, norm_zero]⟩

lemma isDomain_of_natDegree_five (hf : f.natDegree = 5) : IsDomain (HypRing f) := by
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have : Nontrivial (HypRing f) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg HypRing.a h)⟩⟩
  have : NoZeroDivisors (HypRing f) :=
    ⟨fun {x y} hxy => by
      have hn : x.norm * y.norm = 0 := by rw [← norm_mul, hxy, norm_zero]
      rcases mul_eq_zero.1 hn with hx | hy
      · left; exact (norm_eq_zero_iff hf hf0).1 hx
      · right; exact (norm_eq_zero_iff hf hf0).1 hy⟩
  exact NoZeroDivisors.to_isDomain (HypRing f)

/-- Every unit of `HypRing f` is a nonzero constant `⟨c, 0⟩` (`c ∈ Fˣ`). -/
lemma isUnit_iff_const (hf : f.natDegree = 5) (hf0 : f ≠ 0) {x : HypRing f} :
    IsUnit x ↔ x.b = 0 ∧ x.a.natDegree = 0 ∧ x.a ≠ 0 := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : u.val.norm * u.inv.norm = 1 := by rw [← norm_mul, u.val_inv, norm_one]
    have hdeg0 : u.val.norm.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.2 ⟨u.inv.norm, hmul⟩)
    have hne : u.val ≠ 0 := u.ne_zero
    have hdeg := norm_ne_zero_and_deg hf hf0 hne
    have hb0 : u.val.b = 0 := by by_contra hb; have := hdeg.2.2 hb; omega
    have ha0 : u.val.a ≠ 0 := fun h => hne (hext h hb0)
    have hadeg : u.val.a.natDegree = 0 := by have := hdeg.2.1 ha0; omega
    exact ⟨hb0, hadeg, ha0⟩
  · rintro ⟨hb, hdeg, ha0⟩
    have hC : x.a = C (x.a.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hc0 : x.a.coeff 0 ≠ 0 := fun h => ha0 (by rw [hC, h, map_zero])
    refine isUnit_iff_exists_inv.2 ⟨⟨C (x.a.coeff 0)⁻¹, 0⟩, hext ?_ ?_⟩
    · rw [mul_a, hb, mul_zero, add_zero, one_a]
      conv_lhs => rw [hC]
      rw [← map_mul, coeff_C_zero, mul_inv_cancel₀ hc0, map_one]
    · rw [mul_b, hb, zero_mul, mul_zero, add_zero, one_b]

/-- `HypRing f` is integral over `F[X]` (every `r = a + b Y` satisfies `T² - 2 a T + N(r) = 0`). -/
lemma algebra_isIntegral : Algebra.IsIntegral F[X] (HypRing f) := by
  refine ⟨fun r => ⟨X ^ 2 - C (2 * r.a) * X + C r.norm, by monicity!, ?_⟩⟩
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [sq]
  exact HypRing.ext
    (by simp only [add_a, sub_a, mul_a, zero_a]; change (r.a * r.a + f * r.b * r.b) - (2 * r.a * r.a + f * 0 * r.b) + r.norm = 0; simp [norm]; ring)
    (by simp only [add_b, sub_b, mul_b, zero_b]; change (r.a * r.b + r.b * r.a) - (2 * r.a * r.b + 0 * r.a) + 0 = 0; ring)

/-- `HypRing f` is integrally closed in its fraction field whenever `char F ≠ 2` and `f` is
squarefree of degree `5`. -/
theorem isIntegrallyClosed_of_squarefree (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    IsIntegrallyClosed (HypRing f) := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have : Algebra.IsIntegral F[X] (HypRing f) := algebra_isIntegral
  refine (isIntegrallyClosed_iff (FractionRing (HypRing f))).2 ?_
  intro z hz
  let ι : HypRing f →+* FractionRing (HypRing f) := algebraMap (HypRing f) (FractionRing (HypRing f))
  have hinj_ι : Function.Injective ι := IsFractionRing.injective (HypRing f) (FractionRing (HypRing f))
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (HypRing f)) z
  have hy_ne : (y : HypRing f) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 y.2
  set d : F[X] := (y : HypRing f).norm
  have hd_ne : d ≠ 0 := mt (norm_eq_zero_iff hf hf0).1 hy_ne
  set w : HypRing f := x * (y : HypRing f).conj
  have hzw : z * ι (ofPoly f d) = ι w := by
    have hd_eq : ofPoly f d = (y : HypRing f) * (y : HypRing f).conj :=
      ((y : HypRing f).mul_conj).symm
    rw [hd_eq, map_mul, ← mul_assoc, hxy, ← map_mul]
  have hz_int : IsIntegral F[X] z := isIntegral_trans (R := F[X]) _ hz
  -- Extend `conjHom` to `FractionRing (HypRing f)` fixing `F[X]`.
  have hconj_nzd : nonZeroDivisors (HypRing f) ≤
      Submonoid.comap (conjHom f).toMonoidHom (nonZeroDivisors (HypRing f)) := by
    intro r hr
    change (conjHom f r) ∈ nonZeroDivisors (HypRing f)
    rw [mem_nonZeroDivisors_iff_ne_zero] at hr ⊢
    intro h0
    have := congrArg conj h0
    simp only [conjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, conj_conj] at this
    exact hr (this.trans (HypRing.ext rfl neg_zero))
  let σ : FractionRing (HypRing f) →+* FractionRing (HypRing f) :=
    IsLocalization.map (FractionRing (HypRing f)) (conjHom f) hconj_nzd
  have hσ_map : ∀ r : HypRing f, σ (ι r) = ι r.conj := fun r =>
    IsLocalization.map_eq hconj_nzd r
  have hσ_poly : ∀ q : F[X], σ (ι (ofPoly f q)) = ι (ofPoly f q) := fun q => by
    rw [hσ_map]; congr 1; exact hext rfl neg_zero
  have ⟨p, hpm, hpz⟩ := hz_int
  have hσz_int : IsIntegral F[X] (σ z) := by
    refine ⟨p, hpm, ?_⟩
    have hcomm : σ.comp (algebraMap F[X] (FractionRing (HypRing f))) =
        algebraMap F[X] (FractionRing (HypRing f)) :=
      RingHom.ext fun q => hσ_poly q
    calc eval₂ (algebraMap F[X] (FractionRing (HypRing f))) (σ z) p
        = eval₂ (σ.comp (algebraMap F[X] (FractionRing (HypRing f)))) (σ z) p := by rw [hcomm]
      _ = σ (eval₂ (algebraMap F[X] (FractionRing (HypRing f))) z p) := (hom_eval₂ p _ σ z).symm
      _ = 0 := by rw [hpz, map_zero]
  -- Embed `FractionRing F[X]` into `FractionRing (HypRing f)`.
  let j : F[X] →+* FractionRing (HypRing f) := ι.comp (ofPoly f)
  let κ : FractionRing F[X] →+* FractionRing (HypRing f) :=
    IsLocalization.lift (M := nonZeroDivisors F[X]) (g := j) (fun q => by
      have hne : j q ≠ 0 := fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.1 q.2 (ofPoly_injective (hinj_ι (by simpa [j] using h0)))
      exact isUnit_iff_ne_zero.2 hne)
  have hκ_poly : ∀ q : F[X], κ (algebraMap F[X] (FractionRing F[X]) q) = ι (ofPoly f q) := fun q =>
    IsLocalization.lift_eq _ q
  have hκ_int : ∀ {s : FractionRing F[X]}, IsIntegral F[X] (κ s) → ∃ q : F[X], κ s = ι (ofPoly f q) := by
    intro s hs
    obtain ⟨q, hqm, hq0⟩ := hs
    have hs_int : IsIntegral F[X] s := ⟨q, hqm, κ.injective (by
      rw [map_zero]
      have hcomm : κ.comp (algebraMap F[X] (FractionRing F[X])) =
          algebraMap F[X] (FractionRing (HypRing f)) :=
        RingHom.ext fun r => hκ_poly r
      rw [hom_eval₂, hcomm]; exact hq0)⟩
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing F[X])).1 inferInstance hs_int
    exact ⟨r, by rw [← hr, hκ_poly]⟩
  have hd_ι_ne : ι (ofPoly f d) ≠ 0 := fun h0 => hd_ne (ofPoly_injective (hinj_ι (by simpa using h0)))
  have hσ_z : σ z * ι (ofPoly f d) = ι w.conj := by
    have := congrArg σ hzw
    simpa [map_mul, hσ_poly, hσ_map] using this
  have hdK_ne : algebraMap F[X] (FractionRing F[X]) d ≠ 0 := fun h0 =>
    hd_ne (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa using h0))
  have hd2K_ne : algebraMap F[X] (FractionRing F[X]) (d ^ 2) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero 2 hdK_ne
  -- 1. `d ∣ w.a` from `z + σ z = 2 w.a / d`
  let sSum : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) (2 * w.a) * (algebraMap F[X] (FractionRing F[X]) d)⁻¹
  have hsum_eq : z + σ z = κ sSum := by
    apply mul_right_cancel₀ hd_ι_ne
    rw [add_mul, hzw, hσ_z, ← map_add, ← hκ_poly d, ← map_mul]
    have hs : sSum * algebraMap F[X] (FractionRing F[X]) d =
        algebraMap F[X] (FractionRing F[X]) (2 * w.a) := by
      dsimp only [sSum]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
    rw [hs, hκ_poly]
    congr 1; exact hext (by simp [conj]; ring) (by simp [conj])
  have hdwa : d ∣ w.a := by
    have hsi : IsIntegral F[X] (κ sSum) := by
      rw [← hsum_eq]; exact IsIntegral.add hz_int hσz_int
    obtain ⟨r, hr⟩ := hκ_int hsi
    have hmul : ι (ofPoly f (2 * w.a)) = ι (ofPoly f (r * d)) := by
      have h1 : ι (ofPoly f (r * d)) = κ sSum * ι (ofPoly f d) := by
        rw [map_mul, map_mul, ← hr]
      rw [h1, ← hκ_poly d, ← map_mul]
      have hs : sSum * algebraMap F[X] (FractionRing F[X]) d =
          algebraMap F[X] (FractionRing F[X]) (2 * w.a) := by
        dsimp only [sSum]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
      rw [hs, hκ_poly]
    have h2wa : 2 * w.a = r * d := ofPoly_injective (hinj_ι hmul)
    have h2dvd : d ∣ C (2 : F) * w.a := ⟨r, by rw [map_ofNat, h2wa, mul_comm]⟩
    have h2inv : d ∣ C (2 : F)⁻¹ * (C (2 : F) * w.a) := dvd_mul_of_dvd_right h2dvd _
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at h2inv
  -- 2. `d ^ 2 ∣ w.norm` from `z * σ z = w.norm / d ^ 2`
  let sProd : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) w.norm * (algebraMap F[X] (FractionRing F[X]) (d ^ 2))⁻¹
  have hprod_eq : z * σ z = κ sProd := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd_ι_ne)
    calc z * σ z * (ι (ofPoly f d)) ^ 2
        = (z * ι (ofPoly f d)) * (σ z * ι (ofPoly f d)) := by ring
      _ = ι (w * w.conj) := by rw [hzw, hσ_z, ← map_mul]
      _ = ι (ofPoly f w.norm) := by rw [w.mul_conj]; rfl
      _ = κ sProd * (ι (ofPoly f d)) ^ 2 := by
        rw [← map_pow, ← map_pow, ← hκ_poly (d ^ 2), ← map_mul]
        have hs : sProd * algebraMap F[X] (FractionRing F[X]) (d ^ 2) =
            algebraMap F[X] (FractionRing F[X]) w.norm := by
          dsimp only [sProd]; rw [mul_assoc, inv_mul_cancel₀ hd2K_ne, mul_one]
        rw [hs, hκ_poly]
  have hd2_norm : d ^ 2 ∣ w.norm := by
    have hpi : IsIntegral F[X] (κ sProd) := by
      rw [← hprod_eq]; exact IsIntegral.mul hz_int hσz_int
    obtain ⟨r, hr⟩ := hκ_int hpi
    have hmul : ι (ofPoly f w.norm) = ι (ofPoly f (r * d ^ 2)) := by
      rw [map_mul, map_mul, ← hr, ← hκ_poly (d ^ 2), ← map_mul]
      have hs : sProd * algebraMap F[X] (FractionRing F[X]) (d ^ 2) =
          algebraMap F[X] (FractionRing F[X]) w.norm := by
        dsimp only [sProd]; rw [mul_assoc, inv_mul_cancel₀ hd2K_ne, mul_one]
      rw [hs, hκ_poly]
    exact ⟨r, by rw [mul_comm]; exact ofPoly_injective (hinj_ι hmul)⟩
  -- 3. `d ∣ w.b` from `d ^ 2 ∣ f * w.b ^ 2` and `Squarefree f`
  obtain ⟨a₀, ha₀⟩ := hdwa
  have hd2_fb2 : d ^ 2 ∣ f * w.b ^ 2 := by
    have : f * w.b ^ 2 = w.a ^ 2 - w.norm := by simp [norm]
    rw [this]
    refine dvd_sub ?_ hd2_norm
    rw [ha₀, mul_pow]; exact dvd_mul_right _ _
  have hdwb : d ∣ w.b := by
    let g : F[X] := EuclideanDomain.gcd d w.b
    have hg_d : g ∣ d := EuclideanDomain.gcd_dvd_left d w.b
    have hg_b : g ∣ w.b := EuclideanDomain.gcd_dvd_right d w.b
    have hg_ne : g ≠ 0 := fun h0 => hd_ne (zero_dvd_iff.1 (h0 ▸ hg_d))
    obtain ⟨d₁, hd₁⟩ := hg_d
    obtain ⟨b₁, hb₁⟩ := hg_b
    have hcop : IsCoprime d₁ b₁ := by
      let s : F[X] := EuclideanDomain.gcdA d w.b
      let t : F[X] := EuclideanDomain.gcdB d w.b
      have hst : g = d * s + w.b * t := EuclideanDomain.gcd_eq_gcd_ab d w.b
      have : g * (d₁ * s + b₁ * t) = g * 1 := by
        calc g * (d₁ * s + b₁ * t) = (g * d₁) * s + (g * b₁) * t := by ring
          _ = d * s + w.b * t := by rw [← hd₁, ← hb₁]
          _ = g := hst.symm
          _ = g * 1 := (mul_one g).symm
      exact ⟨s, t, mul_left_cancel₀ hg_ne (by linear_combination this)⟩
    have hd1_sq : d₁ ^ 2 ∣ f * b₁ ^ 2 := by
      rw [hd₁, hb₁, mul_pow, mul_pow,
        show f * (g ^ 2 * b₁ ^ 2) = g ^ 2 * (f * b₁ ^ 2) by ring] at hd2_fb2
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hg_ne)).1 hd2_fb2
    have hd1_f : d₁ ^ 2 ∣ f := (hcop.pow_left.pow_right).dvd_of_dvd_mul_right hd1_sq
    obtain ⟨u, rfl⟩ := hsqf d₁ (by simpa [sq] using hd1_f)
    exact ⟨(u⁻¹ : F[X]ˣ) * b₁, by
      rw [hd₁, hb₁]; simp [mul_assoc, mul_left_comm, mul_comm]⟩
  obtain ⟨b₀, hb₀⟩ := hdwb
  refine ⟨⟨a₀, b₀⟩, ?_⟩
  apply mul_right_cancel₀ hd_ι_ne
  rw [hzw, ← map_mul]
  congr 1
  exact hext (by simp [ha₀, mul_comm]) (by simp [hb₀, mul_comm])

/-- `HypRing f` is a Dedekind domain whenever `char F ≠ 2` and `f` is squarefree of degree `5`. -/
theorem isDedekindDomain_of_squarefree (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    IsDedekindDomain (HypRing f) := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsIntegrallyClosed (HypRing f) := isIntegrallyClosed_of_squarefree h2 hf hsqf
  have : Algebra.IsIntegral F[X] (HypRing f) := algebra_isIntegral
  have : Module.Finite F[X] (HypRing f) := by
    refine ⟨⟨{1, Y f}, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have : (⟨a, b⟩ : HypRing f) = a • (1 : HypRing f) + b • Y f := by
      change (⟨a, b⟩ : HypRing f) = ofPoly f a * 1 + ofPoly f b * Y f
      exact hext (by simp [Y]) (by simp [Y])
    rw [this]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have : IsNoetherianRing (HypRing f) :=
    Algebra.FiniteType.isNoetherianRing F[X] (HypRing f)
  have : Ring.DimensionLEOne (HypRing f) :=
    Ring.DimensionLEOne.of_isIntegral F[X] (HypRing f)
  exact { }

/-- Mumford ideal `(u, Y - v)` in `HypRing f`. -/
def mumfordIdeal (u v : F[X]) : Ideal (HypRing f) :=
  Ideal.span {⟨u, 0⟩, ⟨-v, 1⟩}

/-- Ideal `I_{(x, y)} = (X - x, Y - y)` attached to an affine point `(x, y)` on `y² = f(x)`. -/
def pointIdeal (x y : F) : Ideal (HypRing f) :=
  mumfordIdeal (X - C x) (C y)

lemma pointIdeal_ne_zero (x y : F) : (pointIdeal x y : Ideal (HypRing f)) ≠ 0 := by
  intro h0
  have hmem : (⟨X - C x, 0⟩ : HypRing f) ∈ (pointIdeal x y : Ideal (HypRing f)) :=
    Ideal.subset_span (by simp)
  rw [h0] at hmem
  change (⟨X - C x, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hmem
  rw [Ideal.mem_bot] at hmem
  exact X_sub_C_ne_zero x (congrArg HypRing.a hmem)

/-- Conjugation maps `pointIdeal x y` to `pointIdeal x (-y)`. -/
lemma pointIdeal_map_conjHom (x y : F) :
    (pointIdeal x y : Ideal (HypRing f)).map (conjHom f) = pointIdeal x (-y) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, pointIdeal, mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · change conjHom f ⟨X - C x, 0⟩ ∈ pointIdeal x (-y)
      have : conjHom f ⟨X - C x, 0⟩ = ⟨X - C x, 0⟩ := hext rfl neg_zero
      rw [this]; exact Ideal.subset_span (by simp)
    · change conjHom f ⟨-C y, 1⟩ ∈ pointIdeal x (-y)
      have : conjHom f ⟨-C y, 1⟩ = -(⟨-C (-y), 1⟩ : HypRing f) :=
        hext (by simp [conjHom]) (by simp [conjHom])
      rw [this]; exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · rw [pointIdeal, mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · have hm : conjHom f ⟨X - C x, 0⟩ ∈ (pointIdeal x y).map (conjHom f) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      have : conjHom f ⟨X - C x, 0⟩ = ⟨X - C x, 0⟩ := hext rfl neg_zero
      rwa [this] at hm
    · have hm : conjHom f ⟨-C y, 1⟩ ∈ (pointIdeal x y).map (conjHom f) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      have hneg : -(conjHom f ⟨-C y, 1⟩) = (⟨-C (-y), 1⟩ : HypRing f) :=
        hext (by simp [conjHom]) (by simp [conjHom])
      rw [← hneg]; exact Submodule.neg_mem _ hm

/-- **`I_{(x, y)} * I_{(x, -y)} = (X - x)`** for any affine point `(x, y)` on `y² = f(x)`
(when `char F ≠ 2` and `f` is squarefree). -/
lemma pointIdeal_mul_conj (h2 : (2 : F) ≠ 0) (hsqf : Squarefree f) {x y : F}
    (hpt : y ^ 2 = f.eval x) :
    (pointIdeal x y : Ideal (HypRing f)) * pointIdeal x (-y) =
      Ideal.span {⟨X - C x, 0⟩} := by
  have hdvd : X - C x ∣ f - C (y ^ 2) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, hpt, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hrel : (⟨-C y, 1⟩ : HypRing f) * ⟨C y, 1⟩ = ⟨X - C x, 0⟩ * ⟨q, 0⟩ :=
    hext (by
      simp only [mul_a, mul_one, mul_zero, add_zero]
      have : f - C y ^ 2 = (X - C x) * q := by rwa [← map_pow]
      linear_combination this) (by simp)
  refine le_antisymm ?_ ?_
  · rw [pointIdeal, pointIdeal, mumfordIdeal, mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z hz
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨X - C x, 0⟩, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨C y, 1⟩, hext (by simp) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨-C y, 1⟩, hext (by simp [mul_comm]) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨q, 0⟩, by simpa [map_neg, neg_neg] using hrel⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (⟨-C y, 1⟩ : HypRing f) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have h2' : (⟨C y, 1⟩ : HypRing f) ∈ pointIdeal x (-y) := by
      have : (⟨-C (-y), 1⟩ : HypRing f) ∈ pointIdeal x (-y) := Ideal.subset_span (by simp)
      simpa [map_neg] using this
    have hX1 : (⟨X - C x, 0⟩ : HypRing f) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have hX2 : (⟨X - C x, 0⟩ : HypRing f) ∈ pointIdeal x (-y) := Ideal.subset_span (by simp)
    by_cases hy : y = 0
    · subst hy
      simp only [neg_zero, map_zero, neg_zero] at h1 h2' hX2 ⊢
      have hqx : q.eval x ≠ 0 := by
        intro h0
        have hX2f : (X - C x) ^ 2 ∣ f := by
          obtain ⟨r, hr⟩ := dvd_iff_isRoot.2 h0
          refine ⟨r, ?_⟩
          have hf_eq : f = (X - C x) * q := by simpa using hq
          rw [hf_eq, hr]; ring
        exact not_isUnit_X_sub_C x (hsqf (X - C x) (by simpa [sq] using hX2f))
      obtain ⟨s, t, hst⟩ :=
        ((irreducible_X_sub_C x).coprime_iff_not_dvd.2 (fun hd => hqx (dvd_iff_isRoot.1 hd)))
      have hrel0 : (⟨0, 1⟩ : HypRing f) * ⟨0, 1⟩ = ⟨X - C x, 0⟩ * ⟨q, 0⟩ := by
        simpa using hrel
      have hXsq : (⟨X - C x, 0⟩ * ⟨X - C x, 0⟩ : HypRing f) ∈
          pointIdeal x 0 * pointIdeal x 0 := Ideal.mul_mem_mul hX1 hX2
      have hXq : (⟨X - C x, 0⟩ * ⟨q, 0⟩ : HypRing f) ∈
          pointIdeal x 0 * pointIdeal x 0 := by
        rw [← hrel0]; exact Ideal.mul_mem_mul h1 h2'
      have hsum := Ideal.add_mem _ (Ideal.mul_mem_left _ ⟨s, 0⟩ hXsq)
        (Ideal.mul_mem_left _ ⟨t, 0⟩ hXq)
      have heq : (⟨s, 0⟩ : HypRing f) * (⟨X - C x, 0⟩ * ⟨X - C x, 0⟩) +
          ⟨t, 0⟩ * (⟨X - C x, 0⟩ * ⟨q, 0⟩) = ⟨X - C x, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_a, mul_a, mul_a]
          simp only [mul_zero, add_zero, zero_mul]
          calc s * ((X - C x) * (X - C x)) + t * ((X - C x) * q)
              = (X - C x) * (s * (X - C x) + t * q) := by ring
            _ = (X - C x) * 1 := by rw [hst]
            _ = X - C x := mul_one _) (by simp)
      rwa [heq] at hsum
    · have h2y : (2 * y : F) ≠ 0 := mul_ne_zero h2 hy
      have hm1 : (⟨X - C x, 0⟩ * ⟨C y, 1⟩ : HypRing f) ∈ pointIdeal x y * pointIdeal x (-y) :=
        Ideal.mul_mem_mul hX1 h2'
      have hm2 : (⟨-C y, 1⟩ * ⟨X - C x, 0⟩ : HypRing f) ∈ pointIdeal x y * pointIdeal x (-y) :=
        Ideal.mul_mem_mul h1 hX2
      have hsub := Ideal.mul_mem_left _ (⟨C (2 * y)⁻¹, 0⟩ : HypRing f) (Ideal.sub_mem _ hm1 hm2)
      have heq : (⟨C (2 * y)⁻¹, 0⟩ : HypRing f) *
          (⟨X - C x, 0⟩ * ⟨C y, 1⟩ - ⟨-C y, 1⟩ * ⟨X - C x, 0⟩) = ⟨X - C x, 0⟩ :=
        hext (by
          rw [mul_a, sub_a, mul_a, mul_a]
          simp only [mul_zero, add_zero, zero_mul]
          calc C (2 * y)⁻¹ * ((X - C x) * C y - -C y * (X - C x))
              = (X - C x) * (C (2 * y)⁻¹ * C (2 * y)) := by rw [map_mul, map_ofNat]; ring
            _ = (X - C x) * 1 := by rw [← map_mul, inv_mul_cancel₀ h2y, map_one]
            _ = X - C x := mul_one _) (by simp)
      rwa [heq] at hsub

/-- **Master Sidon theorem in `Additive (ClassGroup (HypRing f))`:** for any finite field `F`
with `char F ≠ 2` and any monic squarefree `f ∈ F[X]` of degree `5`, choosing one point
`(x, y)` on `y² = f(x)` for each `x ∈ F` where `f(x)` is a square gives an exact Babai–Sós
Sidon set in `Additive (ClassGroup (HypRing f))` of size `#{x ∈ F | IsSquare (f.eval x)}`. -/
theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    ∃ S : Finset (Additive (ClassGroup (HypRing f))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
            #(univ.filter fun x : F => IsSquare (f.eval x))) := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  set T := univ.filter fun x : F => IsSquare (f.eval x)
  let yOf : T → F := fun x => (mem_filter.1 x.2).2.choose
  have hyOf : ∀ x : T, (yOf x) ^ 2 = f.eval x.1 := fun x => by
    have h := (mem_filter.1 x.2).2.choose_spec
    rw [sq]; exact h.symm
  let I : T → (Ideal (HypRing f))⁰ := fun x =>
    ⟨pointIdeal x.1 (yOf x), mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (yOf x))⟩
  let J : T → (Ideal (HypRing f))⁰ := fun x =>
    ⟨pointIdeal x.1 (-(yOf x)), mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (-(yOf x)))⟩
  have hIJ : ∀ x : T, (I x : Ideal (HypRing f)) * (J x : Ideal (HypRing f)) =
      Ideal.span {⟨X - C x.1, 0⟩} := fun x =>
    pointIdeal_mul_conj h2 hsqf (hyOf x)
  have hmk_inv : ∀ x : T, ClassGroup.mk0 (J x) = (ClassGroup.mk0 (I x))⁻¹ := fun x => by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨X - C x.1, 0⟩, hIJ x⟩
  let emb : T → Additive (ClassGroup (HypRing f)) := fun x => Additive.ofMul (ClassGroup.mk0 (I x))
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
    have hprin : ((I x₁ * I x₂ * J x₃ * J x₄ : (Ideal (HypRing f))⁰) : Ideal (HypRing f)).IsPrincipal :=
      (ClassGroup.mk0_eq_one_iff _).1 hprod
    obtain ⟨w, hw⟩ := hprin.principal
    let K : Ideal (HypRing f) := (I x₁ * I x₂ * J x₃ * J x₄ : (Ideal (HypRing f))⁰)
    have hK_eq : K = Ideal.span {w} := hw
    have hconj_I : ∀ x : T, (I x : Ideal (HypRing f)).map (conjHom f) = (J x : Ideal (HypRing f)) :=
      fun x => pointIdeal_map_conjHom x.1 (yOf x)
    have hconj_J : ∀ x : T, (J x : Ideal (HypRing f)).map (conjHom f) = (I x : Ideal (HypRing f)) :=
      fun x => by simpa [neg_neg] using pointIdeal_map_conjHom x.1 (-(yOf x))
    have hKconj : K.map (conjHom f) = Ideal.span {w.conj} := by
      rw [hK_eq, Ideal.map_span, Set.image_singleton]; rfl
    have hmulK : K * K.map (conjHom f) = Ideal.span {⟨w.norm, 0⟩} := by
      rw [hKconj, hK_eq, Ideal.span_mul_span, Set.singleton_mul_singleton, w.mul_conj]
    have hmulK_lhs : K * K.map (conjHom f) =
        Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1), 0⟩} := by
      have hKm : K.map (conjHom f) =
          (J x₁ : Ideal (HypRing f)) * (J x₂ : Ideal (HypRing f)) *
          (I x₃ : Ideal (HypRing f)) * (I x₄ : Ideal (HypRing f)) := by
        simp only [K, Submonoid.coe_mul, Ideal.map_mul, hconj_I, hconj_J]
      rw [hKm]
      calc ((I x₁ : Ideal (HypRing f)) * (I x₂ : Ideal (HypRing f)) *
              (J x₃ : Ideal (HypRing f)) * (J x₄ : Ideal (HypRing f))) *
            ((J x₁ : Ideal (HypRing f)) * (J x₂ : Ideal (HypRing f)) *
              (I x₃ : Ideal (HypRing f)) * (I x₄ : Ideal (HypRing f)))
          = ((I x₁ : Ideal (HypRing f)) * (J x₁ : Ideal (HypRing f))) *
            ((I x₂ : Ideal (HypRing f)) * (J x₂ : Ideal (HypRing f))) *
            ((I x₃ : Ideal (HypRing f)) * (J x₃ : Ideal (HypRing f))) *
            ((I x₄ : Ideal (HypRing f)) * (J x₄ : Ideal (HypRing f))) := by ring
        _ = Ideal.span {⟨X - C x₁.1, 0⟩} * Ideal.span {⟨X - C x₂.1, 0⟩} *
            Ideal.span {⟨X - C x₃.1, 0⟩} * Ideal.span {⟨X - C x₄.1, 0⟩} := by
              rw [hIJ, hIJ, hIJ, hIJ]
        _ = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1), 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact hext (by simp) (by simp)
    set P : F[X] := (X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1)
    have hspan_eq : Ideal.span {(⟨w.norm, 0⟩ : HypRing f)} = Ideal.span {⟨P, 0⟩} := by
      rw [← hmulK, hmulK_lhs]
    have hassoc : Associated (⟨w.norm, 0⟩ : HypRing f) ⟨P, 0⟩ :=
      Ideal.span_singleton_eq_span_singleton.1 hspan_eq
    obtain ⟨u, hu⟩ := hassoc.symm
    have hu_const := (isUnit_iff_const hf hf0).1 u.isUnit
    have hP_deg : P.natDegree = 4 := by
      simp [P, natDegree_mul, X_sub_C_ne_zero]
    have hnorm_eq : w.norm = P * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this
      exact this
    have hnorm_deg : w.norm.natDegree = 4 := by
      rw [hnorm_eq, natDegree_mul (by
        intro h0; rw [h0, natDegree_zero] at hP_deg; omega) hu_const.2.2,
        hP_deg, hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
    have hwb0 : w.b = 0 := by
      by_contra hb
      have := (norm_ne_zero_and_deg hf hf0 hw_ne).2.2 hb
      omega
    have hsq_eq : w.a ^ 2 = P * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    -- Every root `x ∈ F` has even multiplicity in `w.a ^ 2 = P * u.val.a`!
    have heven : ∀ r : F, Even (P.rootMultiplicity r) := fun r => by
      have hwa_ne : w.a ≠ 0 := fun h0 => by
        rw [h0, zero_pow two_ne_zero] at hsq_eq
        have := congrArg natDegree hsq_eq
        have hPr : (P * u.val.a).natDegree = 4 := by
          rw [← hnorm_eq, hnorm_deg]
        rw [natDegree_zero] at this; omega
      have hP_ne : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; omega
      have hm := congrArg (rootMultiplicity r) hsq_eq
      have hroot_u : ¬ u.val.a.IsRoot r := by
        rw [IsRoot, show u.val.a = C (u.val.a.coeff 0) from
          eq_C_of_natDegree_eq_zero hu_const.2.1, eval_C]
        intro h0; exact hu_const.2.2 (by rw [eq_C_of_natDegree_eq_zero hu_const.2.1, h0, map_zero])
      rw [rootMultiplicity_mul (mul_ne_zero hP_ne hu_const.2.2),
        rootMultiplicity_eq_zero hroot_u, add_zero,
        show w.a ^ 2 = w.a * w.a from sq w.a,
        rootMultiplicity_mul (mul_ne_zero hwa_ne hwa_ne)] at hm
      exact ⟨w.a.rootMultiplicity r, hm.symm⟩
    have hmult : ∀ r : F, P.rootMultiplicity r =
        (if x₁.1 = r then 1 else 0) + (if x₂.1 = r then 1 else 0) +
        (if x₃.1 = r then 1 else 0) + (if x₄.1 = r then 1 else 0) := fun r => by
      have hlin : ∀ a : F, (X - C a).rootMultiplicity r = if a = r then 1 else 0 := fun a => by
        by_cases har : a = r
        · subst har; simp [rootMultiplicity_X_sub_C_self]
        · rw [ite_eq_right har, rootMultiplicity_eq_zero]
          simp [IsRoot, sub_eq_zero, Ne.symm har]
      have h12 : (X - C x₁.1) * (X - C x₂.1) ≠ 0 :=
        mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      have h123 : (X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) ≠ 0 :=
        mul_ne_zero h12 (X_sub_C_ne_zero _)
      have hPne : P ≠ 0 := mul_ne_zero h123 (X_sub_C_ne_zero _)
      calc P.rootMultiplicity r
          = ((X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1)).rootMultiplicity r +
            (X - C x₄.1).rootMultiplicity r := rootMultiplicity_mul hPne
        _ = ((X - C x₁.1) * (X - C x₂.1)).rootMultiplicity r +
            (X - C x₃.1).rootMultiplicity r + (X - C x₄.1).rootMultiplicity r := by
              rw [rootMultiplicity_mul h123]
        _ = (X - C x₁.1).rootMultiplicity r + (X - C x₂.1).rootMultiplicity r +
            (X - C x₃.1).rootMultiplicity r + (X - C x₄.1).rootMultiplicity r := by
              rw [rootMultiplicity_mul h12]
        _ = _ := by rw [hlin, hlin, hlin, hlin]
    have h1 := heven x₁.1; rw [hmult] at h1
    have h2' := heven x₂.1; rw [hmult] at h2'
    have h3 := heven x₃.1; rw [hmult] at h3
    have h4 := heven x₄.1; rw [hmult] at h4
    rcases h1 with ⟨k1, hk1⟩
    rcases h2' with ⟨k2, hk2⟩
    rcases h3 with ⟨k3, hk3⟩
    rcases h4 with ⟨k4, hk4⟩
    by_cases e12 : x₁.1 = x₂.1
    · by_cases e34 : x₃.1 = x₄.1
      · right; right; exact ⟨Subtype.ext e12, Subtype.ext e34⟩
      · exfalso
        by_cases e13 : x₁.1 = x₃.1
        · have e41 : x₁.1 ≠ x₄.1 := fun h => e34 (by rw [← e13, h])
          have e42 : x₂.1 ≠ x₄.1 := by rwa [← e12]
          have e43 : x₃.1 ≠ x₄.1 := e34
          simp [e41, e42, e43] at hk4; omega
        · have e32 : x₂.1 ≠ x₃.1 := by rwa [← e12]
          have e34' : x₄.1 ≠ x₃.1 := Ne.symm e34
          simp [e13, e32, e34'] at hk3; omega
    · by_cases e13 : x₁.1 = x₃.1
      · by_cases e24 : x₂.1 = x₄.1
        · left; exact ⟨Subtype.ext e13, Subtype.ext e24⟩
        · exfalso
          by_cases e14 : x₁.1 = x₄.1
          · have e41 : x₄.1 = x₁.1 := e14.symm
            have e31 : x₃.1 = x₁.1 := e13.symm
            have e21 : x₂.1 ≠ x₁.1 := Ne.symm e12
            simp [e21, e31, e41] at hk1; omega
          · have e32 : x₃.1 ≠ x₂.1 := fun h => e12 (by rw [e13, h])
            have e42 : x₄.1 ≠ x₂.1 := Ne.symm e24
            have e12' : x₁.1 ≠ x₂.1 := e12
            simp [e12', e32, e42] at hk2; omega
      · by_cases e14 : x₁.1 = x₄.1
        · by_cases e23 : x₂.1 = x₃.1
          · right; left; exact ⟨Subtype.ext e14, Subtype.ext e23⟩
          · exfalso
            have e42 : x₄.1 ≠ x₂.1 := fun h => e12 (by rw [e14, h])
            have e32 : x₃.1 ≠ x₂.1 := Ne.symm e23
            have e12' : x₁.1 ≠ x₂.1 := e12
            simp [e12', e32, e42] at hk2; omega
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
    let K : Ideal (HypRing f) := (I x₁ * J x₂ : (Ideal (HypRing f))⁰)
    have hconj_I : ∀ x : T, (I x : Ideal (HypRing f)).map (conjHom f) = (J x : Ideal (HypRing f)) :=
      fun x => pointIdeal_map_conjHom x.1 (yOf x)
    have hconj_J : ∀ x : T, (J x : Ideal (HypRing f)).map (conjHom f) = (I x : Ideal (HypRing f)) :=
      fun x => by simpa [neg_neg] using pointIdeal_map_conjHom x.1 (-(yOf x))
    have hKconj : K.map (conjHom f) = Ideal.span {w.conj} := by
      rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
    have hmulK : K * K.map (conjHom f) = Ideal.span {⟨w.norm, 0⟩} := by
      rw [hKconj, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
        w.mul_conj]
    have hmulK_lhs : K * K.map (conjHom f) = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1), 0⟩} := by
      have hKm : K.map (conjHom f) = (J x₁ : Ideal (HypRing f)) * (I x₂ : Ideal (HypRing f)) := by
        simp only [K, Submonoid.coe_mul, Ideal.map_mul, hconj_I, hconj_J]
      rw [hKm]
      calc ((I x₁ : Ideal (HypRing f)) * (J x₂ : Ideal (HypRing f))) *
            ((J x₁ : Ideal (HypRing f)) * (I x₂ : Ideal (HypRing f)))
          = ((I x₁ : Ideal (HypRing f)) * (J x₁ : Ideal (HypRing f))) *
            ((I x₂ : Ideal (HypRing f)) * (J x₂ : Ideal (HypRing f))) := by ring
        _ = Ideal.span {⟨X - C x₁.1, 0⟩} * Ideal.span {⟨X - C x₂.1, 0⟩} := by rw [hIJ, hIJ]
        _ = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1), 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact hext (by simp) (by simp)
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmulK.symm.trans hmulK_lhs)).symm
    have hu_const := (isUnit_iff_const hf hf0).1 u.isUnit
    have hP_deg : ((X - C x₁.1) * (X - C x₂.1)).natDegree = 2 := by
      simp [natDegree_mul, X_sub_C_ne_zero]
    have hnorm_eq : w.norm = (X - C x₁.1) * (X - C x₂.1) * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this
      exact this
    have hnorm_deg : w.norm.natDegree = 2 := by
      rw [hnorm_eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hu_const.2.2,
        hP_deg, hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
    have hwb0 : w.b = 0 := by
      by_contra hb; have := (norm_ne_zero_and_deg hf hf0 hw_ne).2.2 hb; omega
    have hsq_eq : w.a ^ 2 = (X - C x₁.1) * (X - C x₂.1) * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
    have hwa_ne : w.a ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hsq_eq
      have := congrArg natDegree hsq_eq
      rw [natDegree_zero, ← hnorm_eq, hnorm_deg] at this; omega
    have hm := congrArg (rootMultiplicity x₁.1) hsq_eq
    have hroot2 : ¬ (X - C x₂.1).IsRoot x₁.1 := by
      simp only [IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero]; exact hne'
    have hroot_u : ¬ u.val.a.IsRoot x₁.1 := by
      rw [IsRoot, show u.val.a = C (u.val.a.coeff 0) from eq_C_of_natDegree_eq_zero hu_const.2.1,
        eval_C]
      intro h0; exact hu_const.2.2 (by rw [eq_C_of_natDegree_eq_zero hu_const.2.1, h0, map_zero])
    have hmul1 : ((X - C x₁.1) * (X - C x₂.1) * u.val.a).rootMultiplicity x₁.1 = 1 := by
      rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
            hu_const.2.2),
        rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        rootMultiplicity_X_sub_C_self,
        rootMultiplicity_eq_zero hroot2,
        rootMultiplicity_eq_zero hroot_u]
    have hmul2 : (w.a ^ 2).rootMultiplicity x₁.1 = 2 * w.a.rootMultiplicity x₁.1 := by
      rw [sq, rootMultiplicity_mul (mul_ne_zero hwa_ne hwa_ne), two_mul]
    rw [hmul1, hmul2] at hm
    omega
  let S : Finset (Additive (ClassGroup (HypRing f))) := (univ : Finset T).image emb
  refine ⟨S, ?_, ?_⟩
  · intro a ha b hb c hc d hd hsum
    obtain ⟨x₁, -, rfl⟩ := mem_image.1 ha
    obtain ⟨x₂, -, rfl⟩ := mem_image.1 hb
    obtain ⟨x₃, -, rfl⟩ := mem_image.1 hc
    obtain ⟨x₄, -, rfl⟩ := mem_image.1 hd
    rcases hpair_eq hsum with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; exact ⟨congrArg emb e1, congrArg emb e2⟩
    · right; left; exact ⟨congrArg emb e1, congrArg emb e2⟩
    · right; right; exact ⟨congrArg emb e1, congrArg emb e2⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
    exact congrArg Finset.card (by ext x; simp [T])

end HypRing

end HypRingDef

end

end SidonGenusTwo
