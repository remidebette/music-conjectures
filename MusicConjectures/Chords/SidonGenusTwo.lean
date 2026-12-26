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

/-! ## Mumford representation, Cantor reduction, and the `4 q²` order bound -/

lemma mumfordIdeal_ne_zero {u v : F[X]} (hu : u ≠ 0) :
    (mumfordIdeal u v : Ideal (HypRing f)) ≠ 0 := by
  intro h0
  have hmem : (⟨u, 0⟩ : HypRing f) ∈ (mumfordIdeal u v : Ideal (HypRing f)) :=
    Ideal.subset_span (by simp)
  rw [h0] at hmem
  change (⟨u, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hmem
  rw [Ideal.mem_bot] at hmem
  exact hu (congrArg HypRing.a hmem)

/-- `mumfordIdeal u v = mumfordIdeal u v'` whenever `u ∣ v - v'`. -/
lemma mumfordIdeal_eq_of_dvd_sub {u v v' : F[X]} (hd : u ∣ v - v') :
    (mumfordIdeal u v : Ideal (HypRing f)) = mumfordIdeal u v' := by
  obtain ⟨q, hq⟩ := hd
  refine le_antisymm ?_ ?_
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨-v, 1⟩ : HypRing f) = ⟨-v', 1⟩ + ⟨-q, 0⟩ * ⟨u, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_zero, add_zero]
          linear_combination -hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨-v', 1⟩ : HypRing f) = ⟨-v, 1⟩ + ⟨q, 0⟩ * ⟨u, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_zero, add_zero]
          linear_combination hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- If `u ∣ f - v ^ 2`, then `mumfordIdeal u v * mumfordIdeal u (-v) = Ideal.span {⟨u, 0⟩}`
(wait: up to primitivity, here we only need the class identity `[mumfordIdeal u (-v)] = [mumfordIdeal w₀ v]`!).
More precisely, if `u ≠ 0` and `f - v ^ 2 = u * w` with `w₀` associate to `w`, then
`(⟨-v, 1⟩) * mumfordIdeal u (-v) = (⟨u, 0⟩) * mumfordIdeal w₀ v`. -/
lemma span_mul_mumfordIdeal_eq {u v w w₀ : F[X]} (hw : f - v ^ 2 = u * w)
    (hassoc : Associated w w₀) :
    Ideal.span {(⟨-v, 1⟩ : HypRing f)} * mumfordIdeal u (-v) =
      Ideal.span {(⟨u, 0⟩ : HypRing f)} * mumfordIdeal w₀ v := by
  have hrel : (⟨-v, 1⟩ : HypRing f) * ⟨v, 1⟩ = ⟨u, 0⟩ * ⟨w, 0⟩ :=
    hext (by rw [mul_a, mul_a]; simp only [mul_one, mul_zero, add_zero]; linear_combination hw)
      (by simp)
  have hspan_w : Ideal.span {(⟨w, 0⟩ : HypRing f)} = Ideal.span {⟨w₀, 0⟩} := by
    obtain ⟨e, he⟩ := hassoc
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨⟨(e⁻¹ : F[X]ˣ).val, 0⟩, hext ?_ (by simp)⟩
      rw [mul_a, mul_zero, add_zero]
      calc w = w * (e.val * (e⁻¹ : F[X]ˣ).val) := by rw [Units.mul_inv, mul_one]
        _ = (w * e.val) * (e⁻¹ : F[X]ˣ).val := by ring
        _ = w₀ * (e⁻¹ : F[X]ˣ).val := by rw [he]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨⟨e.val, 0⟩, hext (by rw [mul_a, mul_zero, add_zero]; exact he.symm) (by simp)⟩
  have h1 : Ideal.span {(⟨-v, 1⟩ : HypRing f)} * mumfordIdeal u (-v) =
      Ideal.span {⟨u, 0⟩ * ⟨-v, 1⟩, ⟨u, 0⟩ * ⟨w, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
      · left; exact hext (by simp [mul_comm]) (by simp)
      · right; simpa [neg_neg] using hrel
    · rintro (rfl | rfl)
      · exact ⟨⟨-v, 1⟩, rfl, ⟨u, 0⟩, Or.inl rfl, by rw [mul_comm]⟩
      · exact ⟨⟨-v, 1⟩, rfl, ⟨-(-v), 1⟩, Or.inr rfl, by
          have : (-(-v) : F[X]) = v := neg_neg v
          rw [this, hrel]⟩
  have h2 : Ideal.span {(⟨u, 0⟩ : HypRing f)} * mumfordIdeal w₀ v =
      Ideal.span {⟨u, 0⟩ * ⟨w₀, 0⟩, ⟨u, 0⟩ * ⟨-v, 1⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨u, 0⟩, rfl, ⟨w₀, 0⟩, Or.inl rfl, rfl⟩
      · exact ⟨⟨u, 0⟩, rfl, ⟨-v, 1⟩, Or.inr rfl, rfl⟩
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w, 0⟩ : HypRing f) ∈ Ideal.span {⟨w₀, 0⟩} := by
        rw [← hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      have hz : (⟨u, 0⟩ : HypRing f) * ⟨w, 0⟩ = r * (⟨u, 0⟩ * ⟨w₀, 0⟩) := by
        rw [hr]; ring
      rw [hz]; exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · have hm : (⟨w₀, 0⟩ : HypRing f) ∈ Ideal.span {⟨w, 0⟩} := by
        rw [hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      have hz : (⟨u, 0⟩ : HypRing f) * ⟨w₀, 0⟩ = r * (⟨u, 0⟩ * ⟨w, 0⟩) := by
        rw [hr]; ring
      rw [hz]; exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)

/-- Every nonzero ideal `I` of `HypRing f` is class-equivalent to a Mumford ideal
`mumfordIdeal u v` with `u` monic, `u ∣ f - v ^ 2`, and `(v %ₘ u) = v`. -/
lemma exists_mumford_rep (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    ∀ (I : (Ideal (HypRing f))⁰),
      ∃ (u v : F[X]) (hu : u.Monic),
        v %ₘ u = v ∧ u ∣ f - v ^ 2 ∧
        ClassGroup.mk0 I =
          ClassGroup.mk0 ⟨mumfordIdeal u v,
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  intro I
  have hIne : (I : Ideal (HypRing f)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 I.2
  -- Extract `J₁ = {b ∈ F[X] | ∃ a, ⟨a, b⟩ ∈ I}`.
  let J₁ : Ideal F[X] :=
    { carrier := {b : F[X] | ∃ a : F[X], (⟨a, b⟩ : HypRing f) ∈ (I : Ideal (HypRing f))}
      add_mem' := fun ⟨a₁, h1⟩ ⟨a₂, h2'⟩ => ⟨a₁ + a₂, Ideal.add_mem _ h1 h2'⟩
      zero_mem' := ⟨0, Ideal.zero_mem _⟩
      smul_mem' := fun r _ ⟨a, ha⟩ =>
        ⟨r * a, by
          have := Ideal.mul_mem_left _ (⟨r, 0⟩ : HypRing f) ha
          convert this using 1; exact hext (by simp) (by simp)⟩ }
  have hJ1_ne : J₁ ≠ 0 := by
    intro h0
    have hex : ∃ z : HypRing f, z ∈ (I : Ideal (HypRing f)) ∧ z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hIne (le_antisymm (fun z hz => by
        change z ∈ (⊥ : Ideal (HypRing f))
        rw [Ideal.mem_bot]; exact hall z hz) bot_le)
    obtain ⟨z, hzI, hz0⟩ := hex
    by_cases hb : z.b = 0
    · have ha : z.a ≠ 0 := fun h => hz0 (hext h hb)
      have hYz : (⟨0, 1⟩ : HypRing f) * z ∈ (I : Ideal (HypRing f)) :=
        Ideal.mul_mem_left _ _ hzI
      have hmem : z.a ∈ J₁ := ⟨f * z.b, by
        convert hYz using 1; exact hext (by simp) (by simp)⟩
      rw [h0] at hmem; change z.a ∈ (⊥ : Ideal F[X]) at hmem
      rw [Ideal.mem_bot] at hmem; exact ha hmem
    · have hmem : z.b ∈ J₁ := ⟨z.a, hzI⟩
      rw [h0] at hmem; change z.b ∈ (⊥ : Ideal F[X]) at hmem
      rw [Ideal.mem_bot] at hmem; exact hb hmem
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J₁
  have hg_span : J₁ = Ideal.span {g} := hg
  have hg_ne : g ≠ 0 := fun h0 => hJ1_ne (by rw [hg_span, h0, Ideal.span_singleton_zero]; rfl)
  have hg_dvd_b : ∀ z ∈ (I : Ideal (HypRing f)), g ∣ z.b := fun z hz => by
    have hm : z.b ∈ Ideal.span {g} := by rw [← hg_span]; exact ⟨z.a, hz⟩
    exact Ideal.mem_span_singleton.1 hm
  have hg_dvd_a : ∀ z ∈ (I : Ideal (HypRing f)), g ∣ z.a := fun z hz => by
    have hYz : (⟨0, 1⟩ : HypRing f) * z ∈ (I : Ideal (HypRing f)) := Ideal.mul_mem_left _ _ hz
    have hmem : z.a ∈ J₁ := ⟨f * z.b, by
      convert hYz using 1; exact hext (by simp) (by simp)⟩
    have hm : z.a ∈ Ideal.span {g} := by rw [← hg_span]; exact hmem
    exact Ideal.mem_span_singleton.1 hm
  -- Divide `I` by `⟨g, 0⟩` to get `I'` with `1 ∈ J₁(I')`.
  let I' : Ideal (HypRing f) :=
    { carrier := {z : HypRing f | (⟨g, 0⟩ : HypRing f) * z ∈ (I : Ideal (HypRing f))}
      add_mem' := fun {x y} h1 h2' => by
        change (⟨g, 0⟩ : HypRing f) * (x + y) ∈ (I : Ideal (HypRing f))
        rw [mul_add]; exact Ideal.add_mem _ h1 h2'
      zero_mem' := by
        change (⟨g, 0⟩ : HypRing f) * 0 ∈ (I : Ideal (HypRing f))
        rw [mul_zero]; exact Ideal.zero_mem _
      smul_mem' := fun r z hz => by
        change (⟨g, 0⟩ : HypRing f) * (r * z) ∈ (I : Ideal (HypRing f))
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ r hz }
  have hI_eq : (I : Ideal (HypRing f)) = Ideal.span {⟨g, 0⟩} * I' := by
    refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨a₀, ha₀⟩ := hg_dvd_a z hz
      obtain ⟨b₀, hb₀⟩ := hg_dvd_b z hz
      have hmul : (⟨g, 0⟩ : HypRing f) * ⟨a₀, b₀⟩ = z :=
        hext (by simp [ha₀]) (by simp [hb₀])
      have hmem : (⟨a₀, b₀⟩ : HypRing f) ∈ I' := by
        change (⟨g, 0⟩ : HypRing f) * ⟨a₀, b₀⟩ ∈ (I : Ideal (HypRing f)); rwa [hmul]
      rw [← hmul]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
      rw [show (⟨g, 0⟩ : HypRing f) * r * y = r * ((⟨g, 0⟩ : HypRing f) * y) by ring]
      exact Ideal.mul_mem_left _ r hy
  have hI'_ne : I' ≠ 0 := by
    intro h0; exact hIne (by rw [hI_eq, h0, mul_zero])
  have hclass_eq : ClassGroup.mk0 I =
      ClassGroup.mk0 ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := by
    let gI : (Ideal (HypRing f))⁰ :=
      ⟨Ideal.span {⟨g, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
        have hm : (⟨g, 0⟩ : HypRing f) ∈ (Ideal.span {(⟨g, 0⟩ : HypRing f)}) :=
          Ideal.subset_span rfl
        rw [h0] at hm; change (⟨g, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hm
        rw [Ideal.mem_bot] at hm; exact hg_ne (congrArg HypRing.a hm)⟩
    have hmul : I = gI * ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := Subtype.ext hI_eq
    have hg1 : ClassGroup.mk0 gI = 1 :=
      (ClassGroup.mk0_eq_one_iff gI.2).2 ⟨⟨g, 0⟩, rfl⟩
    rw [hmul, map_mul, hg1, one_mul]
  -- Pick `v₀` with `⟨-v₀, 1⟩ ∈ I'`.
  obtain ⟨a₀, ha₀⟩ : g ∈ J₁ := hg ▸ Ideal.subset_span rfl
  obtain ⟨v₀, hv₀⟩ := hg_dvd_a ⟨a₀, g⟩ ha₀
  have hgen_v0 : (⟨-(-v₀), 1⟩ : HypRing f) ∈ I' := by
    change (⟨g, 0⟩ : HypRing f) * ⟨-(-v₀), 1⟩ ∈ (I : Ideal (HypRing f))
    have : (⟨g, 0⟩ : HypRing f) * ⟨-(-v₀), 1⟩ = ⟨a₀, g⟩ :=
      hext (by rw [mul_a, neg_neg, mul_zero, zero_mul, add_zero]; exact hv₀.symm) (by simp)
    rwa [this]
  -- Extract the monic generator `u` of `J₀(I') = {a ∈ F[X] | ⟨a, 0⟩ ∈ I'}`.
  let J₀ : Ideal F[X] :=
    { carrier := {a : F[X] | (⟨a, 0⟩ : HypRing f) ∈ I'}
      add_mem' := fun {x y} h1 h2' => by
        change (⟨x + y, 0⟩ : HypRing f) ∈ I'
        have := Ideal.add_mem I' h1 h2'
        convert this using 1; exact hext rfl (add_zero 0).symm
      zero_mem' := show (⟨0, 0⟩ : HypRing f) ∈ I' from Ideal.zero_mem I'
      smul_mem' := fun r a ha => by
        change (⟨r * a, 0⟩ : HypRing f) ∈ I'
        have := Ideal.mul_mem_left I' (⟨r, 0⟩ : HypRing f) ha
        convert this using 1; exact hext (by simp) (by simp) }
  have hJ0_ne : J₀ ≠ 0 := by
    intro h0
    have hnorm : (⟨-(-v₀), 1⟩ : HypRing f).norm ∈ J₀ := by
      show (⟨(⟨-(-v₀), 1⟩ : HypRing f).norm, 0⟩ : HypRing f) ∈ I'
      rw [← (⟨-(-v₀), 1⟩ : HypRing f).mul_conj, mul_comm]
      exact Ideal.mul_mem_left _ _ hgen_v0
    rw [h0] at hnorm; change (⟨-(-v₀), 1⟩ : HypRing f).norm ∈ (⊥ : Ideal F[X]) at hnorm
    rw [Ideal.mem_bot] at hnorm
    have hne : (⟨-(-v₀), 1⟩ : HypRing f) ≠ 0 := fun hz =>
      one_ne_zero (congrArg HypRing.b hz)
    exact (norm_ne_zero_and_deg hf hf0 hne).1 hnorm
  obtain ⟨u₀, hu₀⟩ := IsPrincipalIdealRing.principal J₀
  have hu0_ne : u₀ ≠ 0 := fun h0 => hJ0_ne (by rw [hu₀, h0]; simp)
  let u : F[X] := u₀ * C u₀.leadingCoeff⁻¹
  have hum : u.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hu0_ne)]
  have hu_span : J₀ = Ideal.span {u} := by
    rw [hu₀, Ideal.span_singleton_eq_span_singleton]
    refine ⟨Units.map C.toMonoidHom
      (Units.mk0 u₀.leadingCoeff⁻¹ (inv_ne_zero (leadingCoeff_ne_zero.2 hu0_ne))), rfl⟩
  let v : F[X] := (-v₀) %ₘ u
  have hv_mod : v %ₘ u = v := by
    by_cases h1 : u.natDegree = 0
    · have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hum h1
      simp [v, hu1]
    · exact modByMonic_eq_self_iff hum |>.2 (degree_modByMonic_lt (-v₀) hum)
  have hI'_eq : I' = mumfordIdeal u v := by
    have hu_mem : (⟨u, 0⟩ : HypRing f) ∈ I' := by
      have hm : u ∈ Ideal.span {u} := Ideal.subset_span rfl
      rw [← hu_span] at hm; exact hm
    have hv_mem : (⟨-v, 1⟩ : HypRing f) ∈ I' := by
      have hdiv := modByMonic_add_div (-v₀) u
      have : (⟨-v, 1⟩ : HypRing f) = ⟨-(-v₀), 1⟩ + ⟨(-v₀) /ₘ u, 0⟩ * ⟨u, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_zero, add_zero]
          change -((-v₀) %ₘ u) = -(-v₀) + ((-v₀) /ₘ u) * u
          linear_combination -hdiv) (by simp)
      rw [this]; exact Ideal.add_mem _ hgen_v0 (Ideal.mul_mem_left _ _ hu_mem)
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hsub : (⟨a + b * v, 0⟩ : HypRing f) ∈ I' := by
        have := Ideal.sub_mem _ hab (Ideal.mul_mem_left _ (⟨b, 0⟩ : HypRing f) hv_mem)
        convert this using 1; exact hext (by simp) (by simp)
      have hm : a + b * v ∈ Ideal.span {u} := by rw [← hu_span]; exact hsub
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hm
      have : (⟨a, b⟩ : HypRing f) = ⟨q, 0⟩ * ⟨u, 0⟩ + ⟨b, 0⟩ * ⟨-v, 1⟩ :=
        hext (by simp; linear_combination hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [mumfordIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hu_mem
      · exact hv_mem
  have hdvd_fv : u ∣ f - v ^ 2 := by
    have hv_mem : (⟨-v, 1⟩ : HypRing f) ∈ I' := by rw [hI'_eq]; exact Ideal.subset_span (by simp)
    have hmul : (⟨-v, 1⟩ : HypRing f) * ⟨v, 1⟩ = ⟨f - v ^ 2, 0⟩ :=
      hext (by simp [sq]; ring) (by simp)
    have : f - v ^ 2 ∈ J₀ := by
      show (⟨f - v ^ 2, 0⟩ : HypRing f) ∈ I'
      rw [← hmul, mul_comm]; exact Ideal.mul_mem_left _ _ hv_mem
    exact Ideal.mem_span_singleton.1 (hu_span ▸ this)
  refine ⟨u, v, hum, hv_mod, hdvd_fv, ?_⟩
  rw [hclass_eq]
  congr 1; exact Subtype.ext hI'_eq

/-- **Cantor reduction:** every ideal class in `ClassGroup (HypRing f)` is represented by a
reduced Mumford ideal `mumfordIdeal u v` with `u` monic, `u.natDegree ≤ 2`, `v %ₘ u = v`, and
`u ∣ f - v ^ 2`. -/
theorem exists_reduced_mumford_rep (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    ∀ (c : ClassGroup (HypRing f)),
      ∃ (u v : F[X]) (hu : u.Monic),
        u.natDegree ≤ 2 ∧ v %ₘ u = v ∧ u ∣ f - v ^ 2 ∧
        c = ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hred : ∀ (d : ℕ) (u v : F[X]) (hu : u.Monic),
      u.natDegree ≤ d → v %ₘ u = v → u ∣ f - v ^ 2 →
      ∃ (u' v' : F[X]) (hu' : u'.Monic),
        u'.natDegree ≤ 2 ∧ v' %ₘ u' = v' ∧ u' ∣ f - v' ^ 2 ∧
        ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) hu.ne_zero)⟩ =
        ClassGroup.mk0 ⟨mumfordIdeal u' v',
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) hu'.ne_zero)⟩ := by
    intro d
    induction d with
    | zero =>
      intro u v hu hle hvm hdvd
      exact ⟨u, v, hu, by omega, hvm, hdvd, rfl⟩
    | succ d ih =>
      intro u v hu hle hvm hdvd
      by_cases h2le : u.natDegree ≤ 2
      · exact ⟨u, v, hu, h2le, hvm, hdvd, rfl⟩
      · have h3le : 3 ≤ u.natDegree := by omega
        obtain ⟨w, hw⟩ := hdvd
        have hfv_ne : f - v ^ 2 ≠ 0 := by
          intro h0
          have := (norm_ne_zero_and_deg hf hf0 (show (⟨-v, 1⟩ : HypRing f) ≠ 0 from
            fun hz => one_ne_zero (congrArg HypRing.b hz))).1
          exact this (by
            have hn : (⟨-v, 1⟩ : HypRing f).norm = -(f - v ^ 2) := by simp [norm]
            rw [hn, h0, neg_zero])
        have hw_ne : w ≠ 0 := fun h0 => hfv_ne (by rw [hw, h0, mul_zero])
        have hv_lt : v.natDegree < u.natDegree := by
          have hlt := degree_modByMonic_lt (-(-v)) hu
          rw [neg_neg, hvm] at hlt
          by_cases hv0 : v = 0
          · rw [hv0, natDegree_zero]; omega
          · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hlt
            exact_mod_cast hlt
        have hfv_deg : (f - v ^ 2).natDegree ≤ max 5 (2 * (u.natDegree - 1)) := by
          refine (natDegree_sub_le _ _).trans (max_le (by rw [hf]; exact le_max_left _ _) ?_)
          rw [natDegree_pow]; exact le_trans (by omega) (le_max_right _ _)
        have hw_lt : w.natDegree < u.natDegree := by
          have hm : (f - v ^ 2).natDegree = u.natDegree + w.natDegree := by
            rw [hw, natDegree_mul hu.ne_zero hw_ne]
          omega
        let w₀ : F[X] := w * C w.leadingCoeff⁻¹
        have hw0m : w₀.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hw_ne)]
        have hw0_deg : w₀.natDegree = w.natDegree := by
          rw [natDegree_mul hw_ne (C_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hw_ne))),
            natDegree_C, add_zero]
        have hassoc : Associated w w₀ :=
          ⟨Units.map C.toMonoidHom
            (Units.mk0 w.leadingCoeff⁻¹ (inv_ne_zero (leadingCoeff_ne_zero.2 hw_ne))), rfl⟩
        -- Class identity: `[mumfordIdeal u (-v)] = [mumfordIdeal w₀ v]` hence `[mumfordIdeal u v] = [mumfordIdeal w₀ (-v)]`!
        let Iuv : (Ideal (HypRing f))⁰ :=
          ⟨mumfordIdeal u v, mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩
        let Iunv : (Ideal (HypRing f))⁰ :=
          ⟨mumfordIdeal u (-v), mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩
        let Iw0v : (Ideal (HypRing f))⁰ :=
          ⟨mumfordIdeal w₀ v, mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hw0m.ne_zero)⟩
        let Iw0nv : (Ideal (HypRing f))⁰ :=
          ⟨mumfordIdeal w₀ (-v), mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hw0m.ne_zero)⟩
        have hconj_m : ∀ (p q : F[X]),
            (mumfordIdeal p q : Ideal (HypRing f)).map (conjHom f) = mumfordIdeal p (-q) := by
          intro p q
          refine le_antisymm ?_ ?_
          · rw [Ideal.map_le_iff_le_comap, mumfordIdeal, Ideal.span_le]
            rintro z (rfl | rfl)
            · have : conjHom f ⟨p, 0⟩ = ⟨p, 0⟩ := hext rfl neg_zero
              change conjHom f ⟨p, 0⟩ ∈ mumfordIdeal p (-q); rw [this]; exact Ideal.subset_span (by simp)
            · have : conjHom f ⟨-q, 1⟩ = -(⟨-(-q), 1⟩ : HypRing f) :=
                hext (by simp [conjHom]) (by simp [conjHom])
              change conjHom f ⟨-q, 1⟩ ∈ mumfordIdeal p (-q); rw [this]
              exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
          · rw [mumfordIdeal, Ideal.span_le]
            rintro z (rfl | rfl)
            · have hm : conjHom f ⟨p, 0⟩ ∈ (mumfordIdeal p q).map (conjHom f) :=
                Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
              have : conjHom f ⟨p, 0⟩ = ⟨p, 0⟩ := hext rfl neg_zero
              rwa [this] at hm
            · have hm : conjHom f ⟨-q, 1⟩ ∈ (mumfordIdeal p q).map (conjHom f) :=
                Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
              have hneg : -(conjHom f ⟨-q, 1⟩) = (⟨-(-q), 1⟩ : HypRing f) :=
                hext (by simp [conjHom]) (by simp [conjHom])
              rw [← hneg]; exact Submodule.neg_mem _ hm
        have hconj_eq : ClassGroup.mk0 Iuv = ClassGroup.mk0 Iw0nv := by
          have hid := span_mul_mumfordIdeal_eq hw hassoc
          have hid' : Ideal.span {(⟨v, 1⟩ : HypRing f)} * mumfordIdeal u v =
              Ideal.span {(⟨u, 0⟩ : HypRing f)} * mumfordIdeal w₀ (-v) := by
            have := congrArg (Ideal.map (conjHom f)) hid
            simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hconj_m, neg_neg] at this
            have hc1 : (conjHom f ⟨-v, 1⟩ : HypRing f) = -(⟨v, 1⟩ : HypRing f) :=
              hext (by simp [conjHom]) (by simp [conjHom])
            have hc2 : (conjHom f ⟨u, 0⟩ : HypRing f) = ⟨u, 0⟩ := hext rfl neg_zero
            rw [hc1, hc2, Ideal.span_singleton_neg] at this
            exact this
          let pv : (Ideal (HypRing f))⁰ :=
            ⟨Ideal.span {⟨v, 1⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨v, 1⟩ : HypRing f) ∈ Ideal.span {(⟨v, 1⟩ : HypRing f)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨v, 1⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hm
              rw [Ideal.mem_bot] at hm; exact one_ne_zero (congrArg HypRing.b hm)⟩
          let pu : (Ideal (HypRing f))⁰ :=
            ⟨Ideal.span {⟨u, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨u, 0⟩ : HypRing f) ∈ Ideal.span {(⟨u, 0⟩ : HypRing f)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨u, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hm
              rw [Ideal.mem_bot] at hm; exact hu.ne_zero (congrArg HypRing.a hm)⟩
          have hsub : pv * Iuv = pu * Iw0nv := Subtype.ext hid'
          have hmk := congrArg ClassGroup.mk0 hsub
          have hpv1 : ClassGroup.mk0 pv = 1 := (ClassGroup.mk0_eq_one_iff pv.2).2 ⟨⟨v, 1⟩, rfl⟩
          have hpu1 : ClassGroup.mk0 pu = 1 := (ClassGroup.mk0_eq_one_iff pu.2).2 ⟨⟨u, 0⟩, rfl⟩
          rw [map_mul, map_mul, hpv1, hpu1, one_mul, one_mul] at hmk
          exact hmk
        let v' : F[X] := (-v) %ₘ w₀
        have hv'_mod : v' %ₘ w₀ = v' := by
          by_cases h1 : w₀.natDegree = 0
          · have hw1 : w₀ = 1 := eq_one_of_monic_natDegree_zero hw0m h1
            simp [v', hw1]
          · exact (modByMonic_eq_self_iff hw0m).2 (degree_modByMonic_lt (-v) hw0m)
        have hsub_v : w₀ ∣ (-v) - v' := by
          have hdiv := modByMonic_add_div (-v) w₀
          exact ⟨(-v) /ₘ w₀, by linear_combination hdiv.symm⟩
        have hIw_eq : (mumfordIdeal w₀ (-v) : Ideal (HypRing f)) = mumfordIdeal w₀ v' :=
          mumfordIdeal_eq_of_dvd_sub hsub_v
        have hw0_dvd : w₀ ∣ f - v' ^ 2 := by
          have h1 : w₀ ∣ f - (-v) ^ 2 := by
            rw [neg_sq]
            have hw_d : w ∣ f - v ^ 2 := ⟨u, by rw [hw, mul_comm]⟩
            exact dvd_trans hassoc.symm.dvd hw_d
          have h2' : w₀ ∣ (-v) ^ 2 - v' ^ 2 := by
            rw [sq_sub_sq]; exact dvd_mul_of_dvd_right hsub_v _
          have : f - v' ^ 2 = (f - (-v) ^ 2) + ((-v) ^ 2 - v' ^ 2) := by ring
          rw [this]; exact dvd_add h1 h2'
        have hres := ih w₀ v' hw0m (by omega) hv'_mod hw0_dvd
        have hIw_sub : Iw0nv =
            ⟨mumfordIdeal w₀ v',
              mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (f := f) hw0m.ne_zero)⟩ :=
          Subtype.ext hIw_eq
        rw [hconj_eq, hIw_sub]
        exact hres
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨u, v, hu, hvm, hdvd, hce⟩ := exists_mumford_rep h2 hf hsqf I
  obtain ⟨u', v', hu', hle, hv'm, hdvd', hce'⟩ := hred u.natDegree u v hu le_rfl hvm hdvd
  exact ⟨u', v', hu', hle, hv'm, hdvd', hce.trans hce'⟩

/-! ## Elementary finiteness and `|ClassGroup (HypRing f)| ≤ 4 q²` bound -/

section ClassGroupBound

/-- In any integral domain, `y ^ 2 = c` has at most `2` solutions. -/
private lemma card_sq_eq_le_two {K : Type*} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K]
    (c : K) : #{y : K | y ^ 2 = c} ≤ 2 := by
  set S := univ.filter fun y : K => y ^ 2 = c
  rcases S.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · simp [h0]
  have hy0_eq : y₀ ^ 2 = c := (mem_filter.1 hy₀).2
  have hsub : S ⊆ {y₀, -y₀} := fun y hy => by
    have hsq : y ^ 2 = y₀ ^ 2 := ((mem_filter.1 hy).2).trans hy0_eq.symm
    have : (y - y₀) * (y + y₀) = 0 := by linear_combination hsq
    simp only [mem_insert, mem_singleton]
    rcases mul_eq_zero.1 this with h1 | h2'
    · left; exact sub_eq_zero.1 h1
    · right; exact eq_neg_of_add_eq_zero_left h2'
  exact (card_le_card hsub).trans (card_le_two)

/-- In a field with `(2 : F) ≠ 0`, `|F| ≥ 3`. -/
private lemma three_le_card_of_two_ne_zero [Fintype F] (h2 : (2 : F) ≠ 0) :
    3 ≤ Fintype.card F := by
  classical
  have hsub : ({0, 1, 2} : Finset F) ⊆ univ := subset_univ _
  have hc : #({0, 1, 2} : Finset F) = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]
      exact fun h12 => one_ne_zero (by linear_combination -h12)
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨zero_ne_one, ?_⟩
      intro h02; exact h2 h02.symm
  have := card_le_card hsub
  rw [card_univ, hc] at this; exact this

/-- A monic polynomial `u` of degree `2` over a field `F` either splits into two linear factors
`(X - r₁)(X - r₂)` (with `r₁ = r₂` or `r₁ ≠ r₂`) or is irreducible. -/
private lemma monic_deg2_cases {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    Irreducible u ∨ ∃ r₁ r₂ : F, u = (X - C r₁) * (X - C r₂) := by
  by_cases hirr : Irreducible u
  · left; exact hirr
  · right
    have hnu : ¬ IsUnit u := fun h => by
      have := natDegree_eq_zero_of_isUnit h; omega
    have hfact : ∃ a b : F[X], u = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra hall
      push Not at hall
      refine hirr ⟨hnu, fun a b hab => ?_⟩
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · exact Or.inr (hall a b hab ha)
    obtain ⟨a, b, hab, ha, hb⟩ := hfact
    have ha0 : a ≠ 0 := fun h => hu.ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hu.ne_zero (by rw [hab, h, mul_zero])
    have had_pos : 1 ≤ a.natDegree := by
      by_contra h0
      have : a.natDegree = 0 := by omega
      have hC := eq_C_of_natDegree_eq_zero this
      exact ha (by rw [hC]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc => ha0 (by rw [hC, hc, map_zero])))
    have hbd_pos : 1 ≤ b.natDegree := by
      by_contra h0
      have : b.natDegree = 0 := by omega
      have hC := eq_C_of_natDegree_eq_zero this
      exact hb (by rw [hC]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc => hb0 (by rw [hC, hc, map_zero])))
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hd]
    have had1 : a.natDegree = 1 := by omega
    have hbd1 : b.natDegree = 1 := by omega
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hu.leadingCoeff]
    have ha_lin : a = C a.leadingCoeff * (X - C (-a.coeff 0 / a.leadingCoeff)) := by
      have ha_ne : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 ha0
      ext n
      match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
          div_eq_mul_inv, neg_mul, neg_neg]
        rw [mul_left_comm, mul_inv_cancel₀ ha_ne, mul_one]
      | 1 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, mul_one]
        rw [leadingCoeff, had1]
      | n + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
        simp [coeff_C_mul, coeff_X]
    have hb_lin : b = C b.leadingCoeff * (X - C (-b.coeff 0 / b.leadingCoeff)) := by
      have hb_ne : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hb0
      ext n
      match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
          div_eq_mul_inv, neg_mul, neg_neg]
        rw [mul_left_comm, mul_inv_cancel₀ hb_ne, mul_one]
      | 1 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, mul_one]
        rw [leadingCoeff, hbd1]
      | n + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n + 2)]
        simp [coeff_C_mul, coeff_X]
    refine ⟨-a.coeff 0 / a.leadingCoeff, -b.coeff 0 / b.leadingCoeff, ?_⟩
    conv_lhs => rw [hab, ha_lin, hb_lin]
    calc C a.leadingCoeff * (X - C (-a.coeff 0 / a.leadingCoeff)) *
          (C b.leadingCoeff * (X - C (-b.coeff 0 / b.leadingCoeff)))
        = C (a.leadingCoeff * b.leadingCoeff) *
          ((X - C (-a.coeff 0 / a.leadingCoeff)) * (X - C (-b.coeff 0 / b.leadingCoeff))) := by
            rw [map_mul]; ring
      _ = (X - C (-a.coeff 0 / a.leadingCoeff)) * (X - C (-b.coeff 0 / b.leadingCoeff)) := by
            rw [hlc, map_one, one_mul]

/-- Cardinality of the set of monic quadratic polynomials over `F` is `q²`. -/
private def monicQuad [Fintype F] (p : F × F) : F[X] :=
  X ^ 2 + C p.1 * X + C p.2

private lemma monicQuad_monic [Fintype F] (p : F × F) : (monicQuad p).Monic := by
  dsimp only [monicQuad]; monicity!

private lemma monicQuad_natDegree [Fintype F] (p : F × F) : (monicQuad p).natDegree = 2 := by
  dsimp only [monicQuad]
  have h1 : (C p.1 * X + C p.2 : F[X]).natDegree < 2 := by
    refine (natDegree_add_le _ _).trans_lt ?_
    rw [max_lt_iff]
    exact ⟨(natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; norm_num),
      by rw [natDegree_C]; norm_num⟩
  have h2 : (X ^ 2 : F[X]).natDegree = 2 := natDegree_X_pow 2
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by omega), h2]

private lemma monicQuad_injective [Fintype F] : Function.Injective (monicQuad (F := F)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 := congrArg (fun p : F[X] => p.coeff 0) h
  have h1 := congrArg (fun p : F[X] => p.coeff 1) h
  simp only [monicQuad, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h0 h1
  exact Prod.ext (by simpa using h1) (by simpa using h0)

private lemma exists_monicQuad_eq [Fintype F] {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    ∃ p : F × F, monicQuad p = u := by
  refine ⟨(u.coeff 1, u.coeff 0), ?_⟩
  ext n
  match n with
  | 0 => simp [monicQuad]
  | 1 => simp [monicQuad]
  | 2 =>
    have h2u : u.coeff 2 = 1 := by
      have : u.leadingCoeff = u.coeff 2 := by rw [leadingCoeff, hd]
      rw [← this, hu.leadingCoeff]
    simp [monicQuad, h2u]
  | n + 3 =>
    rw [coeff_eq_zero_of_natDegree_lt (by rw [monicQuad_natDegree]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)]

/-- The finite set of reduced Mumford pairs `(u, v)` with `u.Monic`, `u.natDegree ≤ 2`,
`v %ₘ u = v`, and `u ∣ f - v ^ 2`, represented inside `(F[X] × F[X])` as four explicit pieces. -/
private def reducedRepSet [Fintype F] [DecidableEq F] (f : F[X]) : Finset (F[X] × F[X]) := by
  classical
  let R0 : Finset (F[X] × F[X]) := {(1, 0)}
  let R1 : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = f.eval p.1).image
      fun p => (X - C p.1, C p.2)
  let eF := Fintype.equivFin F
  let R2s : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 = f.eval t.1 ∧ t.2.2.2 ^ 2 = f.eval t.2.1).image
      fun t => ((X - C t.1) * (X - C t.2.1),
        C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
        C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1))
  let R2d : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = f.eval p.1 ∧ p.2 ≠ 0).image
      fun p => ((X - C p.1) ^ 2,
        C p.2 + C (f.derivative.eval p.1 * (2 * p.2)⁻¹) * (X - C p.1))
  let irredQ : Finset (F × F) := univ.filter fun p => Irreducible (monicQuad p)
  let R2i : Finset (F[X] × F[X]) :=
    (irredQ ×ˢ (univ : Finset (F × F))).filter (fun q =>
      monicQuad q.1 ∣ f - (C q.2.1 * X + C q.2.2) ^ 2)
    |>.image fun q => (monicQuad q.1, C q.2.1 * X + C q.2.2)
  exact R0 ∪ R1 ∪ R2s ∪ R2d ∪ R2i

/-- Cardinality bound `#(reducedRepSet f) ≤ 4 * |F| ^ 2` when `(2 : F) ≠ 0`. -/
private lemma card_reducedRepSet_le [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) (f : F[X]) :
    #(reducedRepSet f) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq3 : 3 ≤ q := three_le_card_of_two_ne_zero h2
  let R0 : Finset (F[X] × F[X]) := {(1, 0)}
  let R1 : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = f.eval p.1).image
      fun p => (X - C p.1, C p.2)
  let eF := Fintype.equivFin F
  let S2s : Finset (F × F × F × F) :=
    (univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 = f.eval t.1 ∧ t.2.2.2 ^ 2 = f.eval t.2.1
  let R2s : Finset (F[X] × F[X]) := S2s.image fun t =>
    ((X - C t.1) * (X - C t.2.1),
      C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
      C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1))
  let R2d : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = f.eval p.1 ∧ p.2 ≠ 0).image
      fun p => ((X - C p.1) ^ 2,
        C p.2 + C (f.derivative.eval p.1 * (2 * p.2)⁻¹) * (X - C p.1))
  let irredQ : Finset (F × F) := univ.filter fun p => Irreducible (monicQuad p)
  let S2i : Finset ((F × F) × (F × F)) :=
    (irredQ ×ˢ (univ : Finset (F × F))).filter fun q =>
      monicQuad q.1 ∣ f - (C q.2.1 * X + C q.2.2) ^ 2
  let R2i : Finset (F[X] × F[X]) := S2i.image fun q => (monicQuad q.1, C q.2.1 * X + C q.2.2)
  have hdef : reducedRepSet f = R0 ∪ R1 ∪ R2s ∪ R2d ∪ R2i := rfl
  -- Bound each piece.
  have hR0 : #R0 ≤ 1 := by simp [R0]
  have hpair_sq : #(univ.filter fun p : F × F => p.2 ^ 2 = f.eval p.1) ≤ 2 * q := by
    have : (univ.filter fun p : F × F => p.2 ^ 2 = f.eval p.1) =
        (univ : Finset F).biUnion fun x =>
          (univ.filter fun y : F => y ^ 2 = f.eval x).image (fun y => (x, y)) := by
      ext ⟨x, y⟩; simp
    rw [this]
    calc #((univ : Finset F).biUnion fun x =>
            (univ.filter fun y : F => y ^ 2 = f.eval x).image (fun y => (x, y)))
        ≤ ∑ x : F, #((univ.filter fun y : F => y ^ 2 = f.eval x).image (fun y => (x, y))) :=
          card_biUnion_le
      _ ≤ ∑ _x : F, 2 := sum_le_sum fun x _ => (card_image_le).trans (card_sq_eq_le_two _)
      _ = 2 * q := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hR1 : #R1 ≤ 2 * q := card_image_le.trans hpair_sq
  have hR2d : #R2d ≤ 2 * q := by
    refine card_image_le.trans ((card_le_card ?_).trans hpair_sq)
    intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hR2s : #R2s ≤ 2 * (q * (q - 1)) := by
    let pairs : Finset (F × F) := univ.filter fun r : F × F => eF r.1 < eF r.2
    have hS2s_eq : S2s = pairs.biUnion fun r =>
        ((univ.filter fun y : F => y ^ 2 = f.eval r.1) ×ˢ
         (univ.filter fun y : F => y ^ 2 = f.eval r.2)).image
        (fun y => (r.1, r.2, y.1, y.2)) := by
      ext ⟨r₁, r₂, y₁, y₂⟩; simp [S2s, pairs]
    have hpairs : 2 * #pairs = q * (q - 1) := by
      let pairs' : Finset (F × F) := univ.filter fun r : F × F => eF r.2 < eF r.1
      have hcard_eq : #pairs' = #pairs :=
        card_bij (fun r _ => (r.2, r.1))
          (fun r hr => by simp only [pairs, pairs', mem_filter, mem_univ, true_and] at hr ⊢; exact hr)
          (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun r hr => ⟨(r.2, r.1), by
            simp only [pairs, pairs', mem_filter, mem_univ, true_and] at hr ⊢; exact hr, rfl⟩)
      have hdisj : Disjoint pairs pairs' := by
        rw [Finset.disjoint_left]
        intro r h1 h2'
        simp only [pairs, pairs', mem_filter, mem_univ, true_and] at h1 h2'
        exact lt_asymm h1 h2'
      have hunion : pairs ∪ pairs' = univ.offDiag := by
        ext ⟨r₁, r₂⟩
        simp only [mem_union, pairs, pairs', mem_filter, mem_univ, true_and, mem_offDiag]
        exact ⟨fun h h0 => by subst h0; rcases h with h | h <;> exact lt_irrefl _ h,
          fun h => lt_or_gt_of_ne (fun he => h (eF.injective he))⟩
      have htot : #pairs + #pairs' = #(univ.offDiag : Finset (F × F)) := by
        rw [← card_union_of_disjoint hdisj, hunion]
      rw [hcard_eq, offDiag_card, card_univ, show Fintype.card F = q from rfl] at htot
      have : q * q - q = q * (q - 1) := by rw [Nat.mul_sub, mul_one]
      omega
    have hS2s_le : #S2s ≤ 4 * #pairs := by
      rw [hS2s_eq]
      calc #(pairs.biUnion _) ≤ ∑ r ∈ pairs,
            #(((univ.filter fun y : F => y ^ 2 = f.eval r.1) ×ˢ
               (univ.filter fun y : F => y ^ 2 = f.eval r.2)).image
              (fun y => (r.1, r.2, y.1, y.2))) := card_biUnion_le
        _ ≤ ∑ _r ∈ pairs, 4 := sum_le_sum fun r _ => by
            refine card_image_le.trans ?_
            rw [card_product]
            exact Nat.mul_le_mul (card_sq_eq_le_two _) (card_sq_eq_le_two _)
        _ = 4 * #pairs := by rw [sum_const, smul_eq_mul, mul_comm]
    have hR2s_le1 : #R2s ≤ #S2s := card_image_le
    have hR2s_le2 : 4 * #pairs = 2 * (q * (q - 1)) := by
      calc 4 * #pairs = 2 * (2 * #pairs) := by ring
        _ = 2 * (q * (q - 1)) := by rw [hpairs]
    exact hR2s_le1.trans (hS2s_le.trans_eq hR2s_le2)
  have hirred_le : 2 * #irredQ ≤ q * (q - 1) := by
    let redQ : Finset (F × F) := univ.filter fun p => ¬ Irreducible (monicQuad p)
    have htot : #irredQ + #redQ = q * q := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (F × F)))
        (p := fun p => Irreducible (monicQuad p))
      rw [card_univ, Fintype.card_prod] at this; exact this
    -- Count reducible monic quadratics from below: distinct pairs `(r₁, r₂)` with `eF r₁ < eF r₂`
    -- plus squares `(r, r)` inject into `redQ`.
    let ltPairs : Finset (F × F) := univ.filter fun r : F × F => eF r.1 ≤ eF r.2
    have hmul_to_red : ∀ r : F × F, ∃ p : F × F, monicQuad p = (X - C r.1) * (X - C r.2) :=
      fun r => exists_monicQuad_eq ((monic_X_sub_C r.1).mul (monic_X_sub_C r.2))
        (by rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
              natDegree_X_sub_C, natDegree_X_sub_C])
    let φ : F × F → F × F := fun r => (-(r.1 + r.2), r.1 * r.2)
    have hφ_eq : ∀ r : F × F, monicQuad (φ r) = (X - C r.1) * (X - C r.2) := fun r => by
      dsimp only [monicQuad, φ]
      simp only [map_neg, map_add, map_mul]; ring
    have hφ_mem : ∀ r ∈ ltPairs, φ r ∈ redQ := fun r _ => by
      simp only [redQ, mem_filter, mem_univ, true_and]
      intro hirr
      rw [hφ_eq] at hirr
      rcases hirr.isUnit_or_isUnit rfl with h1 | h2'
      · exact not_isUnit_X_sub_C r.1 h1
      · exact not_isUnit_X_sub_C r.2 h2'
    have hφ_inj : Set.InjOn φ (ltPairs : Set (F × F)) := fun r₁ h1 r₂ h2' heq => by
      simp only [mem_coe, ltPairs, mem_filter, mem_univ, true_and] at h1 h2'
      have hpoly : (X - C r₁.1) * (X - C r₁.2) = (X - C r₂.1) * (X - C r₂.2) := by
        rw [← hφ_eq, heq, hφ_eq]
      have hroot1 : ((X - C r₂.1) * (X - C r₂.2)).eval r₁.1 = 0 := by rw [← hpoly]; simp
      have hroot2 : ((X - C r₂.1) * (X - C r₂.2)).eval r₁.2 = 0 := by rw [← hpoly]; simp
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hroot1 hroot2
      rcases hroot1 with a1 | a2 <;> rcases hroot2 with b1 | b2
      · have hle1 : eF r₁.2 ≤ eF r₁.1 := by rw [a1, b1]
        have heq12 : r₁.1 = r₁.2 := eF.injective (le_antisymm h1 hle1)
        have : r₂.2 = r₂.1 := by
          have hs : r₁.1 + r₁.2 = r₂.1 + r₂.2 := by
            have := congrArg Prod.fst heq; dsimp only [φ] at this; exact neg_injective this
          rw [← heq12, a1] at hs
          linear_combination -hs
        exact Prod.ext a1 (by rw [← heq12, a1, this])
      · exact Prod.ext a1 b2
      · have heq1 : eF r₂.2 ≤ eF r₂.1 := by rw [← a2, ← b1]; exact h1
        have hr2 : r₂.1 = r₂.2 := eF.injective (le_antisymm h2' heq1)
        exact Prod.ext (a2.trans hr2.symm) (b1.trans hr2)
      · have hle1 : eF r₁.2 ≤ eF r₁.1 := by rw [a2, b2]
        have heq12 : r₁.1 = r₁.2 := eF.injective (le_antisymm h1 hle1)
        have : r₂.1 = r₂.2 := by
          have hs : r₁.1 + r₁.2 = r₂.1 + r₂.2 := by
            have := congrArg Prod.fst heq; dsimp only [φ] at this; exact neg_injective this
          rw [← heq12, a2] at hs
          linear_combination -hs
        exact Prod.ext (by rw [a2, this]) (by rw [← heq12, a2])
    have hlt_le_red : #ltPairs ≤ #redQ := card_le_card_of_injOn φ hφ_mem hφ_inj
    have hlt_card : 2 * #ltPairs = q * (q + 1) := by
      let gtPairs : Finset (F × F) := univ.filter fun r : F × F => eF r.2 < eF r.1
      have hdisj : Disjoint ltPairs gtPairs := by
        rw [Finset.disjoint_left]; intro r h1 h2'
        simp only [ltPairs, gtPairs, mem_filter, mem_univ, true_and] at h1 h2'
        exact not_lt_of_ge h1 h2'
      have hunion : ltPairs ∪ gtPairs = univ := by
        ext r; simp [ltPairs, gtPairs, le_or_gt]
      have htot' : #ltPairs + #gtPairs = q * q := by
        rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_prod]
      let diag : Finset (F × F) := univ.filter fun r : F × F => r.1 = r.2
      have hdiag : #diag = q :=
        card_bij (fun r _ => r.1) (fun _ _ => mem_univ _)
          (fun r₁ h1 r₂ h2' h => by
            simp only [diag, mem_filter, mem_univ, true_and] at h1 h2'
            exact Prod.ext h (h1.symm.trans (h.trans h2')))
          (fun x _ => ⟨(x, x), by simp [diag], rfl⟩)
      have hlt_eq : #ltPairs = #gtPairs + #diag := by
        let strictLt : Finset (F × F) := univ.filter fun r : F × F => eF r.1 < eF r.2
        have hsd : Disjoint strictLt diag := by
          rw [Finset.disjoint_left]; intro r h1 h2'
          simp only [strictLt, diag, mem_filter, mem_univ, true_and] at h1 h2'
          rw [h2'] at h1; exact lt_irrefl _ h1
        have hsu : strictLt ∪ diag = ltPairs := by
          ext r; simp only [mem_union, strictLt, diag, ltPairs, mem_filter, mem_univ, true_and]
          constructor
          · rintro (h | h)
            · exact h.le
            · exact le_of_eq (congrArg eF h)
          · intro h; rcases lt_or_eq_of_le h with h' | h'
            · left; exact h'
            · right; exact eF.injective h'
        have hsgt : #strictLt = #gtPairs :=
          card_bij (fun r _ => (r.2, r.1))
            (fun r hr => by simp only [strictLt, gtPairs, mem_filter, mem_univ, true_and] at hr ⊢; exact hr)
            (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            (fun r hr => ⟨(r.2, r.1), by
              simp only [strictLt, gtPairs, mem_filter, mem_univ, true_and] at hr ⊢; exact hr, rfl⟩)
        rw [← hsu, card_union_of_disjoint hsd, hsgt]
      rw [hdiag] at hlt_eq
      have : q * (q + 1) = q * q + q := by ring
      omega
    have : q * (q - 1) = q * q - q := by rw [Nat.mul_sub, mul_one]
    have : q * (q + 1) = q * q + q := by ring
    omega
  have hR2i : #R2i ≤ q * (q - 1) := by
    have hS2i_eq : S2i = irredQ.biUnion fun p =>
        ((univ : Finset (F × F)).filter fun r =>
          monicQuad p ∣ f - (C r.1 * X + C r.2) ^ 2).image (fun r => (p, r)) := by
      ext ⟨p, r⟩; simp [S2i]
    have hper_irred : ∀ p ∈ irredQ,
        #((univ : Finset (F × F)).filter fun r =>
          monicQuad p ∣ f - (C r.1 * X + C r.2) ^ 2) ≤ 2 := by
      intro p hp
      have hirr : Irreducible (monicQuad p) := (mem_filter.1 hp).2
      have : Fact (Irreducible (monicQuad p)) := ⟨hirr⟩
      let Q := F[X] ⧸ Ideal.span {monicQuad p}
      let : Field Q := Ideal.Quotient.field (Ideal.span {monicQuad p})
      set T := (univ : Finset (F × F)).filter fun r =>
        monicQuad p ∣ f - (C r.1 * X + C r.2) ^ 2
      rcases T.eq_empty_or_nonempty with h0 | ⟨r₀, hr₀⟩
      · simp [h0]
      have hr0_d : monicQuad p ∣ f - (C r₀.1 * X + C r₀.2) ^ 2 := (mem_filter.1 hr₀).2
      let mk : F[X] →+* Q := Ideal.Quotient.mk _
      have hmk_eq : ∀ r : F × F, r ∈ T →
          mk (C r.1 * X + C r.2) = mk (C r₀.1 * X + C r₀.2) ∨
          mk (C r.1 * X + C r.2) = -mk (C r₀.1 * X + C r₀.2) := by
        intro r hr
        have hrd : monicQuad p ∣ f - (C r.1 * X + C r.2) ^ 2 := (mem_filter.1 hr).2
        have hdiff : monicQuad p ∣ (C r.1 * X + C r.2) ^ 2 - (C r₀.1 * X + C r₀.2) ^ 2 := by
          have : (C r.1 * X + C r.2) ^ 2 - (C r₀.1 * X + C r₀.2) ^ 2 =
              (f - (C r₀.1 * X + C r₀.2) ^ 2) - (f - (C r.1 * X + C r.2) ^ 2) := by ring
          rw [this]; exact dvd_sub hr0_d hrd
        have hz : mk ((C r.1 * X + C r.2) ^ 2 - (C r₀.1 * X + C r₀.2) ^ 2) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hdiff)
        rw [map_sub, map_pow, map_pow, sub_eq_zero] at hz
        have hfac : (mk (C r.1 * X + C r.2) - mk (C r₀.1 * X + C r₀.2)) *
            (mk (C r.1 * X + C r.2) + mk (C r₀.1 * X + C r₀.2)) = 0 := by
          linear_combination hz
        rcases mul_eq_zero.1 hfac with h1 | h2'
        · left; exact sub_eq_zero.1 h1
        · right; exact eq_neg_of_add_eq_zero_left h2'
      have hlin_inj : ∀ r₁ r₂ : F × F,
          mk (C r₁.1 * X + C r₁.2) = mk (C r₂.1 * X + C r₂.2) → r₁ = r₂ := by
        intro r₁ r₂ heq
        have hd : monicQuad p ∣ (C r₁.1 * X + C r₁.2) - (C r₂.1 * X + C r₂.2) :=
          Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 heq)
        by_contra hne
        have hsub_ne : (C r₁.1 * X + C r₁.2) - (C r₂.1 * X + C r₂.2) ≠ 0 := by
          intro h0
          have hc0 := congrArg (fun g : F[X] => g.coeff 0) (sub_eq_zero.1 h0)
          have hc1 := congrArg (fun g : F[X] => g.coeff 1) (sub_eq_zero.1 h0)
          simp at hc0 hc1
          exact hne (Prod.ext hc1 hc0)
        have hlo : 2 ≤ ((C r₁.1 * X + C r₁.2) - (C r₂.1 * X + C r₂.2)).natDegree := by
          rw [← monicQuad_natDegree p]; exact natDegree_le_of_dvd hd hsub_ne
        have hhi : ((C r₁.1 * X + C r₁.2) - (C r₂.1 * X + C r₂.2)).natDegree ≤ 1 := by
          have hlin : ∀ r : F × F, (C r.1 * X + C r.2 : F[X]).natDegree ≤ 1 := fun r =>
            (natDegree_add_le _ _).trans (max_le
              ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]))
              (by rw [natDegree_C]; omega))
          exact (natDegree_sub_le _ _).trans (max_le (hlin r₁) (hlin r₂))
        omega
      have hsub : T ⊆ {r₀, (-r₀.1, -r₀.2)} := by
        intro r hr
        simp only [mem_insert, mem_singleton]
        rcases hmk_eq r hr with h1 | h2'
        · left; exact hlin_inj r r₀ h1
        · right
          refine hlin_inj r (-r₀.1, -r₀.2) ?_
          rw [h2']; simp only [map_neg, map_add, map_mul]; ring
      exact (card_le_card hsub).trans card_le_two
    have hS2i_le : #S2i ≤ 2 * #irredQ := by
      rw [hS2i_eq]
      calc #(irredQ.biUnion _) ≤ ∑ p ∈ irredQ,
            #(((univ : Finset (F × F)).filter fun r =>
              monicQuad p ∣ f - (C r.1 * X + C r.2) ^ 2).image (fun r => (p, r))) := card_biUnion_le
        _ ≤ ∑ _p ∈ irredQ, 2 := sum_le_sum fun p hp => card_image_le.trans (hper_irred p hp)
        _ = 2 * #irredQ := by rw [sum_const, smul_eq_mul, mul_comm]
    exact card_image_le.trans (hS2i_le.trans hirred_le)
  -- Sum all five pieces: `1 + 2q + 2q(q-1) + 2q + q(q-1) = 3q^2 + q + 1 ≤ 4q^2` (for `q ≥ 3`).
  rw [hdef]
  have hsum : #(R0 ∪ R1 ∪ R2s ∪ R2d ∪ R2i) ≤ #R0 + #R1 + #R2s + #R2d + #R2i := by
    have h1 := card_union_le (R0 ∪ R1 ∪ R2s ∪ R2d) R2i
    have h2' := card_union_le (R0 ∪ R1 ∪ R2s) R2d
    have h3 := card_union_le (R0 ∪ R1) R2s
    have h4 := card_union_le R0 R1
    omega
  have htot : #R0 + #R1 + #R2s + #R2d + #R2i ≤ 1 + 2 * q + 2 * (q * (q - 1)) + 2 * q + q * (q - 1) := by
    omega
  have halg : 1 + 2 * q + 2 * (q * (q - 1)) + 2 * q + q * (q - 1) ≤ 4 * q ^ 2 := by
    have hmul : q * (q - 1) = q ^ 2 - q := by rw [sq, Nat.mul_sub, mul_one]
    have hqle : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    zify [hqle] at hmul ⊢
    nlinarith
  exact hsum.trans (htot.trans halg)

/-- **Every reduced Mumford pair `(u, v)` lies in `reducedRepSet f`.** -/
private lemma mem_reducedRepSet [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (hsqf : Squarefree f) {u v : F[X]} (hu : u.Monic) (hle : u.natDegree ≤ 2)
    (hvm : v %ₘ u = v) (hdvd : u ∣ f - v ^ 2) :
    (u, v) ∈ reducedRepSet f := by
  classical
  have hv_lt : u.natDegree = 0 ∨ v.natDegree < u.natDegree := by
    by_cases h0 : u.natDegree = 0
    · left; exact h0
    · right
      have hlt := degree_modByMonic_lt v hu
      rw [hvm] at hlt
      by_cases hv0 : v = 0
      · rw [hv0, natDegree_zero]; omega
      · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hlt
        exact_mod_cast hlt
  have hdeg0 : u.natDegree = 0 ∨ u.natDegree = 1 ∨ u.natDegree = 2 := by omega
  unfold reducedRepSet
  rcases hdeg0 with h0 | h1 | h2d
  · -- Degree 0: `(1, 0) ∈ R0`
    have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hu h0
    have hv0 : v = 0 := by rw [← hvm, hu1, modByMonic_one]
    subst hu1 hv0; simp
  · -- Degree 1: `(X - C r, C y) ∈ R1`
    have hu_eq : u = X - C (-u.coeff 0) := by
      ext n; match n with
      | 0 => simp
      | 1 =>
        have h1u : u.coeff 1 = 1 := by
          have : u.leadingCoeff = u.coeff 1 := by rw [leadingCoeff, h1]
          rw [← this, hu.leadingCoeff]
        simp [h1u]
      | n + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [coeff_X]
    have hv_deg : v.natDegree = 0 := by rcases hv_lt with h | h <;> omega
    have hv_eq : v = C (v.coeff 0) := eq_C_of_natDegree_eq_zero hv_deg
    have hpt : (v.coeff 0) ^ 2 = f.eval (-u.coeff 0) := by
      rw [hu_eq, hv_eq, dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_C, sub_eq_zero] at hdvd
      exact hdvd.symm
    have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 = f.eval p.1).image
        (fun p => (X - C p.1, C p.2)) :=
      mem_image.2 ⟨(-u.coeff 0, v.coeff 0), by simp [hpt], Prod.ext hu_eq.symm hv_eq.symm⟩
    simp only [mem_union]; left; left; left; right; exact hmem
  · -- Degree 2: split into `R2i`, `R2s`, `R2d`!
    have hv_le1 : v.natDegree ≤ 1 := by rcases hv_lt with h | h <;> omega
    have hv_lin : v = C (v.coeff 1) * X + C (v.coeff 0) := by
      ext n; match n with
      | 0 => simp
      | 1 => simp
      | n + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rcases monic_deg2_cases hu h2d with hirr | ⟨r₁, r₂, hr⟩
    · -- Irreducible quadratic: `(u, v) ∈ R2i`
      obtain ⟨p, hp⟩ := exists_monicQuad_eq hu h2d
      have hmem : (u, v) ∈ (((univ.filter fun p : F × F => Irreducible (monicQuad p)) ×ˢ
          (univ : Finset (F × F))).filter fun q =>
            monicQuad q.1 ∣ f - (C q.2.1 * X + C q.2.2) ^ 2).image
          (fun q => (monicQuad q.1, C q.2.1 * X + C q.2.2)) :=
        mem_image.2 ⟨(p, (v.coeff 1, v.coeff 0)), by
          simp only [mem_filter, mem_product, mem_univ, true_and, and_true]
          exact ⟨by rwa [hp], by rwa [hp, ← hv_lin]⟩, Prod.ext hp hv_lin.symm⟩
      simp only [mem_union]; right; exact hmem
    · by_cases heq : r₁ = r₂
      · -- Double root `u = (X - C r₁) ^ 2`: `(u, v) ∈ R2d`
        subst heq
        rw [← sq] at hr
        set y := v.eval r₁
        have hpt : y ^ 2 = f.eval r₁ := by
          have hd1 : X - C r₁ ∣ f - v ^ 2 :=
            dvd_trans (dvd_pow_self _ two_ne_zero) (hr ▸ hdvd)
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, sub_eq_zero] at hd1
          exact hd1.symm
        have hy_ne : y ≠ 0 := by
          intro h0
          have hv_d : X - C r₁ ∣ v := dvd_iff_isRoot.2 h0
          have hv2_d : (X - C r₁) ^ 2 ∣ v ^ 2 := pow_dvd_pow_of_dvd hv_d 2
          have hf_d : (X - C r₁) ^ 2 ∣ f := by
            have : f = (f - v ^ 2) + v ^ 2 := by ring
            rw [this]; exact dvd_add (hr ▸ hdvd) hv2_d
          exact not_isUnit_X_sub_C r₁ (hsqf (X - C r₁) (by simpa [sq] using hf_d))
        have hslope : v.coeff 1 = f.derivative.eval r₁ * (2 * y)⁻¹ := by
          have hder : X - C r₁ ∣ (f - v ^ 2).derivative := by
            obtain ⟨w, hw⟩ := hr ▸ hdvd
            have := congrArg Polynomial.derivative hw
            rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one] at this
            rw [this]
            exact ⟨C 2 * w + (X - C r₁) * w.derivative, by simp [map_ofNat]; ring⟩
          have hev : (f - v ^ 2).derivative.eval r₁ = 0 := dvd_iff_isRoot.1 hder
          simp only [derivative_sub, derivative_pow, eval_sub, eval_mul,
            eval_C, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one] at hev
          have hv_der : v.derivative.eval r₁ = v.coeff 1 := by
            conv_lhs => rw [hv_lin]
            rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
              derivative_X, mul_one, derivative_C, add_zero, eval_C]
          rw [hv_der] at hev
          have h2y : (2 * y : F) ≠ 0 := mul_ne_zero h2 hy_ne
          have hmul : v.coeff 1 * (2 * y) = f.derivative.eval r₁ := by
            change v.coeff 1 * (2 * v.eval r₁) = f.derivative.eval r₁
            linear_combination -hev
          rw [← hmul, mul_assoc, mul_inv_cancel₀ h2y, mul_one]
        have hv_eq : v = C y + C (f.derivative.eval r₁ * (2 * y)⁻¹) * (X - C r₁) := by
          rw [← hslope]
          have : y = v.coeff 1 * r₁ + v.coeff 0 := by
            change v.eval r₁ = _; rw [hv_lin]; simp
          conv_lhs => rw [hv_lin]
          rw [this]; simp only [map_add, map_mul]; ring
        have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter fun p =>
            p.2 ^ 2 = f.eval p.1 ∧ p.2 ≠ 0).image
            (fun p => ((X - C p.1) ^ 2,
              C p.2 + C (f.derivative.eval p.1 * (2 * p.2)⁻¹) * (X - C p.1))) :=
          mem_image.2 ⟨(r₁, y), by simp [hpt, hy_ne], Prod.ext hr.symm hv_eq.symm⟩
        simp only [mem_union]; left; right; exact hmem
      · -- Distinct roots `u = (X - r₁)(X - r₂)`: order by `eF` so `(u, v) ∈ R2s`!
        let eF := Fintype.equivFin F
        have hord : ∃ a b : F, eF a < eF b ∧ u = (X - C a) * (X - C b) := by
          rcases lt_or_gt_of_ne (fun h => heq (eF.injective h)) with h | h
          · exact ⟨r₁, r₂, h, hr⟩
          · exact ⟨r₂, r₁, h, by rw [hr, mul_comm]⟩
        obtain ⟨a, b, hab, hu_eq⟩ := hord
        have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
        set ya := v.eval a
        set yb := v.eval b
        have hya : ya ^ 2 = f.eval a := by
          have hd1 : X - C a ∣ f - v ^ 2 :=
            dvd_trans (dvd_mul_right _ _) (hu_eq ▸ hdvd)
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, sub_eq_zero] at hd1
          exact hd1.symm
        have hyb : yb ^ 2 = f.eval b := by
          have hd1 : X - C b ∣ f - v ^ 2 :=
            dvd_trans (dvd_mul_left _ _) (hu_eq ▸ hdvd)
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, sub_eq_zero] at hd1
          exact hd1.symm
        have hv_lag : v = C (ya * (a - b)⁻¹) * (X - C b) + C (yb * (b - a)⁻¹) * (X - C a) := by
          let L : F[X] := C (ya * (a - b)⁻¹) * (X - C b) + C (yb * (b - a)⁻¹) * (X - C a)
          have hsub_deg : (v - L).natDegree ≤ 1 := by
            refine (natDegree_sub_le _ _).trans (max_le hv_le1 ?_)
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
            · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
          have ha_eval : (v - L).eval a = 0 := by
            simp [L, ya, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hne)]
          have hb_eval : (v - L).eval b = 0 := by
            simp [L, yb, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hne.symm)]
          have hzero : v - L = 0 := by
            by_contra hnz
            have hd_a : X - C a ∣ v - L := dvd_iff_isRoot.2 ha_eval
            have hd_b : X - C b ∣ v - L := dvd_iff_isRoot.2 hb_eval
            have hcop : IsCoprime (X - C a) (X - C b) :=
              ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
                rw [show C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
                  C (b - a)⁻¹ * C (b - a) by simp only [map_sub]; ring,
                  ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hne.symm), map_one]⟩
            have hlo : 2 ≤ (v - L).natDegree := by
              have hdeg2 : ((X - C a) * (X - C b)).natDegree = 2 := by
                rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
                  natDegree_X_sub_C, natDegree_X_sub_C]
              rw [← hdeg2]; exact natDegree_le_of_dvd (hcop.mul_dvd hd_a hd_b) hnz
            omega
          exact sub_eq_zero.1 hzero
        have hmem : (u, v) ∈ ((univ : Finset (F × F × F × F)).filter fun t =>
            eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 = f.eval t.1 ∧ t.2.2.2 ^ 2 = f.eval t.2.1).image
            (fun t => ((X - C t.1) * (X - C t.2.1),
              C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
              C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1))) :=
          mem_image.2 ⟨(a, b, ya, yb), by simp [hab, hya, hyb], Prod.ext hu_eq.symm hv_lag.symm⟩
        simp only [mem_union]; left; left; right; exact hmem

/-- **Finiteness and `4 q²` order bound for `ClassGroup (HypRing f)`:** for every finite field
`F` with `char F ≠ 2` and every monic squarefree `f ∈ F[X]` of degree `5`,
`ClassGroup (HypRing f)` is finite of cardinality `≤ 4 * |F| ^ 2`. -/
theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5) (hsqf : Squarefree f) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    Finite (ClassGroup (HypRing f)) ∧ Nat.card (ClassGroup (HypRing f)) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  let φ : reducedRepSet f → ClassGroup (HypRing f) := fun p =>
    if h : p.1.1 ≠ 0 then
      ClassGroup.mk0 ⟨mumfordIdeal p.1.1 p.1.2,
        mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero h)⟩
    else 1
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨u, v, hu, hle, hvm, hdvd, rfl⟩ := exists_reduced_mumford_rep h2 hf hsqf c
    refine ⟨⟨(u, v), mem_reducedRepSet h2 hsqf hu hle hvm hdvd⟩, ?_⟩
    simp only [φ, dite_eq_left hu.ne_zero]
  have hfin : Finite (ClassGroup (HypRing f)) := Finite.of_surjective φ hsurj
  have hle : Nat.card (ClassGroup (HypRing f)) ≤ 4 * (Fintype.card F) ^ 2 :=
    calc Nat.card (ClassGroup (HypRing f))
        ≤ Nat.card (reducedRepSet f) := Nat.card_le_card_of_surjective φ hsurj
      _ = #(reducedRepSet f) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ 4 * (Fintype.card F) ^ 2 := card_reducedRepSet_le h2 f
  exact ⟨hfin, hle⟩

end ClassGroupBound

section UnconditionalFamilies

/-- In a finite field of characteristic `≠ 2`, if `-1` is not a square then for every `y ≠ 0`,
either `y` or `-y` is a square. -/
lemma isSquare_or_isSquare_neg [Fintype F] (h2 : (2 : F) ≠ 0) (hm1 : ¬ IsSquare (-1 : F))
    {y : F} (hy : y ≠ 0) : IsSquare y ∨ IsSquare (-y) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2'⟩ := h
  have hrc_ne : ringChar F ≠ 2 := fun heq => h2 (by
    have : CharP F 2 := heq ▸ ringChar.charP F
    exact CharP.cast_eq_zero F 2)
  have hcard_odd : Odd (Fintype.card F) := by
    rcases Nat.even_or_odd (Fintype.card F) with hev | hodd
    · exfalso
      obtain ⟨n, hprime, hn⟩ := FiniteField.card F (ringChar F)
      have hd2 : 2 ∣ (ringChar F) ^ (n : ℕ) := by rw [← hn]; exact even_iff_two_dvd.1 hev
      have h2eq : 2 = ringChar F :=
        (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).1
          (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd2)
      exact hrc_ne h2eq.symm
    · exact hodd
  have hsq_half : ∀ z : F, z ≠ 0 →
      z ^ (Fintype.card F / 2) = 1 ∨ z ^ (Fintype.card F / 2) = -1 := by
    intro z hz
    have hdiv_eq : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
      obtain ⟨k, hk⟩ := hcard_odd; omega
    have hcard_even : Even (Fintype.card F - 1) := by
      obtain ⟨k, hk⟩ := hcard_odd; exact ⟨k, by omega⟩
    have hsq1 : (z ^ (Fintype.card F / 2)) ^ 2 = 1 := by
      rw [hdiv_eq, ← pow_mul, mul_comm, Nat.mul_div_cancel' (even_iff_two_dvd.1 hcard_even)]
      exact FiniteField.pow_card_sub_one_eq_one z hz
    exact sq_eq_one_iff.1 hsq1
  have hchar : ∀ z : F, z ≠ 0 → ¬ IsSquare z → z ^ (Fintype.card F / 2) = -1 := by
    intro z hz hns
    rcases hsq_half z hz with hpos | hneg
    · exfalso; exact hns ((FiniteField.isSquare_iff hrc_ne hz).2 hpos)
    · exact hneg
  have heq : (-y) ^ (Fintype.card F / 2) = (-1) ^ (Fintype.card F / 2) *
      y ^ (Fintype.card F / 2) := by
    rw [← mul_pow, neg_one_mul]
  rw [hchar (-y) (neg_ne_zero.2 hy) h2', hchar (-1) (neg_ne_zero.2 one_ne_zero) hm1,
    hchar y hy h1] at heq
  apply h2
  linear_combination -heq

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
  congr 2
  ext x; simp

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
  have hsqf_X : Squarefree (X : F[X]) := (irreducible_X).squarefree
  have hcop_q_q' : IsCoprime q q.derivative := by
    have hq' : q.derivative = C (2 : F) * X + C a := by
      simp [q, derivative_add, derivative_mul, derivative_pow]
    refine ⟨-C (4 * (a ^ 2 - 4 * b)⁻¹), C ((a ^ 2 - 4 * b)⁻¹) * (C (2 : F) * X + C a), ?_⟩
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
    intro x y hxy
    dsimp only at hxy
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
      exact mul_inv_eq_one₀ hy |>.1 h1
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
    convert hmain using 2
    congr 1; ext x; simp
  rw [hcard_eq]
  -- Standard count: `|{y : F | IsSquare y}| = (|F| + 1) / 2` in char `≠ 2`.
  have hsplit : #(univ.filter fun y : F => IsSquare y) =
      1 + #(univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) := by
    have hdisj : Disjoint ({0} : Finset F) (univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) := by
      simp
    have hunion : (univ.filter fun y : F => IsSquare y) =
        {0} ∪ (univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      by_cases hy : y = 0 <;> simp [hy]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hhalf : 2 * #(univ.filter fun y : F => y ≠ 0 ∧ IsSquare y) = Fintype.card F - 1 := by
    have hsq_eq : ∀ y : F, (univ.filter fun x : F => x ≠ 0 ∧ x ^ 2 = y).card =
        if y ≠ 0 ∧ IsSquare y then 2 else 0 := by
      intro y
      by_cases h : y ≠ 0 ∧ IsSquare y
      · rw [ite_eq_left h]
        obtain ⟨hy, r, hr⟩ := h
        have hr0 : r ≠ 0 := fun h0 => hy (by rw [hr, h0, zero_mul])
        have hne : r ≠ -r := fun heq => by
          have : (2 : F) * r = 0 := by linear_combination heq
          exact (mul_eq_zero.1 this).elim h2 hr0
        have hset : (univ.filter fun x : F => x ≠ 0 ∧ x ^ 2 = y) = {r, -r} := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hr, ← sq]
          constructor
          · rintro ⟨-, hsq⟩; exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
          · rintro (rfl | rfl)
            · exact ⟨hr0, rfl⟩
            · exact ⟨neg_ne_zero.2 hr0, neg_sq r⟩
        rw [hset, Finset.card_pair hne]
      · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨hx0, hsq⟩
        exact h ⟨by rw [← hsq]; exact pow_ne_zero 2 hx0, x, by rw [← hsq, sq]⟩
    have hsum : ∑ y : F, (univ.filter fun x : F => x ≠ 0 ∧ x ^ 2 = y).card =
        Fintype.card F - 1 := by
      have h1 : ∑ y : F, (univ.filter fun x : F => x ≠ 0 ∧ x ^ 2 = y).card =
          #(univ.filter fun x : F => x ≠ 0) := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ≠ 0 <;> simp [hx]
      rw [h1]
      have : (univ.filter fun x : F => x ≠ 0) = univ.erase 0 := by ext x; simp
      rw [this, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ]
    simp_rw [hsq_eq] at hsum
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
      mul_comm] at hsum
    exact hsum
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

end UnconditionalFamilies

section TwoTorsion

/-- Every rational Weierstrass point `r ∈ F` (`f(r) = 0`) defines a non-principal ideal class
`[I_{(r, 0)}]` of exact order `2` in `ClassGroup (HypRing f)` (`char F ≠ 2`, `f` squarefree of
degree `5`). -/
theorem orderOf_pointIdeal_eq_two (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) {r : F} (hr : f.eval r = 0) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    orderOf (ClassGroup.mk0 (⟨pointIdeal (f := f) r 0,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r 0)⟩ : (Ideal (HypRing f))⁰)) = 2 := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  let c := ClassGroup.mk0 (⟨pointIdeal (f := f) r 0,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r 0)⟩ : (Ideal (HypRing f))⁰)
  have hsq : c ^ 2 = 1 := by
    rw [sq, ← map_mul, ClassGroup.mk0_eq_one_iff]
    refine ⟨⟨X - C r, 0⟩, ?_⟩
    have := pointIdeal_mul_conj h2 hsqf (x := r) (y := 0) (by simp [hr])
    rwa [neg_zero] at this
  have hne : c ≠ 1 := by
    intro h1
    obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
    let K : Ideal (HypRing f) := pointIdeal r 0
    have hKconj : K.map (conjHom f) = pointIdeal r 0 := by
      simpa [neg_zero] using pointIdeal_map_conjHom (f := f) r 0
    have hmul_lhs : K * K.map (conjHom f) = Ideal.span {⟨X - C r, 0⟩} := by
      rw [hKconj]
      simpa [neg_zero] using pointIdeal_mul_conj h2 hsqf (x := r) (y := 0) (by simp [hr])
    have hmul_rhs : K * K.map (conjHom f) = Ideal.span {⟨w.norm, 0⟩} := by
      have hKc : K.map (conjHom f) = Ideal.span {w.conj} := by
        rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
      rw [hKc, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
        w.mul_conj]
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmul_rhs.symm.trans hmul_lhs)).symm
    have hu_const := (isUnit_iff_const hf hf0).1 u.isUnit
    have hnorm_eq : w.norm = (X - C r) * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this; exact this
    have hnorm_deg : w.norm.natDegree = 1 := by
      rw [hnorm_eq, natDegree_mul (X_sub_C_ne_zero r) hu_const.2.2,
        natDegree_X_sub_C, hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
    have hwb0 : w.b = 0 := by
      by_contra hb; have := (norm_ne_zero_and_deg hf hf0 hw_ne).2.2 hb; omega
    have hsq_eq : w.a ^ 2 = (X - C r) * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    have hwa_ne : w.a ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hsq_eq
      have := congrArg natDegree hsq_eq
      rw [natDegree_zero, ← hnorm_eq, hnorm_deg] at this; omega
    have hm := congrArg (rootMultiplicity r) hsq_eq
    have hroot_u : ¬ u.val.a.IsRoot r := by
      rw [IsRoot, show u.val.a = C (u.val.a.coeff 0) from eq_C_of_natDegree_eq_zero hu_const.2.1,
        eval_C]
      intro h0; exact hu_const.2.2 (by rw [eq_C_of_natDegree_eq_zero hu_const.2.1, h0, map_zero])
    rw [show w.a ^ 2 = w.a * w.a from sq w.a, rootMultiplicity_mul (mul_ne_zero hwa_ne hwa_ne),
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero r) hu_const.2.2),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hroot_u] at hm
    omega
  have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf c ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.1 h1)
  have hpos : 0 < orderOf c := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  change orderOf c = 2
  omega

/-- **Non-cyclicity / `2`-rank `≥ 2`:** any two distinct rational roots `r₁ ≠ r₂` of `f` give a
Klein four-group `{1, c₁, c₂, c₁ c₂} ≅ (ℤ / 2)²` inside `ClassGroup (HypRing f)`. -/
theorem exists_klein_four_subgroup (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f) {r₁ r₂ : F} (hne : r₁ ≠ r₂)
    (hr1 : f.eval r₁ = 0) (hr2 : f.eval r₂ = 0) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
    let c₁ := ClassGroup.mk0 (⟨pointIdeal (f := f) r₁ 0,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r₁ 0)⟩ : (Ideal (HypRing f))⁰)
    let c₂ := ClassGroup.mk0 (⟨pointIdeal (f := f) r₂ 0,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r₂ 0)⟩ : (Ideal (HypRing f))⁰)
    c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 ∧ c₁ ≠ 1 ∧ c₂ ≠ 1 ∧ c₁ ≠ c₂ ∧ c₁ * c₂ ≠ 1 := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain_of_squarefree h2 hf hsqf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  let c₁ := ClassGroup.mk0 (⟨pointIdeal (f := f) r₁ 0,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r₁ 0)⟩ : (Ideal (HypRing f))⁰)
  let c₂ := ClassGroup.mk0 (⟨pointIdeal (f := f) r₂ 0,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r₂ 0)⟩ : (Ideal (HypRing f))⁰)
  have hord1 : orderOf c₁ = 2 := orderOf_pointIdeal_eq_two h2 hf hsqf hr1
  have hord2 : orderOf c₂ = 2 := orderOf_pointIdeal_eq_two h2 hf hsqf hr2
  have hc1_sq : c₁ ^ 2 = 1 := by rw [← hord1]; exact pow_orderOf_eq_one c₁
  have hc2_sq : c₂ ^ 2 = 1 := by rw [← hord2]; exact pow_orderOf_eq_one c₂
  have hc1_ne : c₁ ≠ 1 := fun h1 => by rw [orderOf_eq_one_iff.2 h1] at hord1; omega
  have hc2_ne : c₂ ≠ 1 := fun h1 => by rw [orderOf_eq_one_iff.2 h1] at hord2; omega
  have hprod_ne : c₁ * c₂ ≠ 1 := by
    intro h1
    rw [show c₁ * c₂ = ClassGroup.mk0 ((⟨pointIdeal (f := f) r₁ 0,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r₁ 0)⟩ : (Ideal (HypRing f))⁰) *
      ⟨pointIdeal (f := f) r₂ 0,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero r₂ 0)⟩) from (map_mul _ _ _).symm] at h1
    obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
    let K : Ideal (HypRing f) := pointIdeal r₁ 0 * pointIdeal r₂ 0
    have hKconj : K.map (conjHom f) = pointIdeal r₁ 0 * pointIdeal r₂ 0 := by
      simp only [K, Ideal.map_mul, pointIdeal_map_conjHom, neg_zero]
    have hmul_lhs : K * K.map (conjHom f) = Ideal.span {⟨(X - C r₁) * (X - C r₂), 0⟩} := by
      rw [hKconj]
      calc (pointIdeal r₁ 0 * pointIdeal r₂ 0) * (pointIdeal r₁ 0 * pointIdeal r₂ 0)
          = (pointIdeal r₁ 0 * pointIdeal r₁ 0) * (pointIdeal r₂ 0 * pointIdeal r₂ 0) := by ring
        _ = Ideal.span {⟨X - C r₁, 0⟩} * Ideal.span {⟨X - C r₂, 0⟩} := by
              have e1 : (pointIdeal r₁ 0 : Ideal (HypRing f)) * pointIdeal r₁ 0 =
                  Ideal.span {⟨X - C r₁, 0⟩} := by
                simpa [neg_zero] using pointIdeal_mul_conj h2 hsqf (x := r₁) (y := 0) (by simp [hr1])
              have e2 : (pointIdeal r₂ 0 : Ideal (HypRing f)) * pointIdeal r₂ 0 =
                  Ideal.span {⟨X - C r₂, 0⟩} := by
                simpa [neg_zero] using pointIdeal_mul_conj h2 hsqf (x := r₂) (y := 0) (by simp [hr2])
              rw [e1, e2]
        _ = Ideal.span {⟨(X - C r₁) * (X - C r₂), 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact hext (by simp) (by simp)
    have hmul_rhs : K * K.map (conjHom f) = Ideal.span {⟨w.norm, 0⟩} := by
      have hKc : K.map (conjHom f) = Ideal.span {w.conj} := by
        rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
      rw [hKc, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
        w.mul_conj]
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmul_rhs.symm.trans hmul_lhs)).symm
    have hu_const := (isUnit_iff_const hf hf0).1 u.isUnit
    have hnorm_eq : w.norm = (X - C r₁) * (X - C r₂) * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this; exact this
    have hnorm_deg : w.norm.natDegree = 2 := by
      rw [hnorm_eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hu_const.2.2,
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C,
        hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
    have hwb0 : w.b = 0 := by
      by_contra hb; have := (norm_ne_zero_and_deg hf hf0 hw_ne).2.2 hb; omega
    have hsq_eq : w.a ^ 2 = (X - C r₁) * (X - C r₂) * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    have hwa_ne : w.a ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hsq_eq
      have := congrArg natDegree hsq_eq
      rw [natDegree_zero, ← hnorm_eq, hnorm_deg] at this; omega
    have hm := congrArg (rootMultiplicity r₁) hsq_eq
    have hroot2 : ¬ (X - C r₂).IsRoot r₁ := by
      simp only [IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero]; exact hne
    have hroot_u : ¬ u.val.a.IsRoot r₁ := by
      rw [IsRoot, show u.val.a = C (u.val.a.coeff 0) from eq_C_of_natDegree_eq_zero hu_const.2.1,
        eval_C]
      intro h0; exact hu_const.2.2 (by rw [eq_C_of_natDegree_eq_zero hu_const.2.1, h0, map_zero])
    rw [show w.a ^ 2 = w.a * w.a from sq w.a, rootMultiplicity_mul (mul_ne_zero hwa_ne hwa_ne),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
        hu_const.2.2),
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hroot2,
      rootMultiplicity_eq_zero hroot_u] at hm
    omega
  have hc12_ne : c₁ ≠ c₂ := fun e => hprod_ne (by rw [e, ← sq, hc2_sq])
  exact ⟨hc1_sq, hc2_sq, hc1_ne, hc2_ne, hc12_ne, hprod_ne⟩

end TwoTorsion

end HypRing

end HypRingDef

end

end SidonGenusTwo
