module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Polynomial.Quotient
public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary

/-!
# Sidon sets in the Jacobian `J(C)(𝔽_{2^m})` of a characteristic-2 genus-2 curve

For any field `F` of characteristic `2` and **any** polynomial `f ∈ F[X]` of degree `5`
(no squarefree hypothesis needed!), the affine coordinate ring of the smooth genus-2 curve
`C : y² + y = f(x)` is `HypRing f = F[X][Y] / (Y² + Y - f(X))`, realised concretely as pairs
`⟨a, b⟩` representing `a + b Y` with `Y² = Y + f`.

Because `deg f = 5` is odd and `deg(ab) < max(2 deg a, 5 + 2 deg b)` whenever `b ≠ 0`, the norm
`N(a + b Y) = a² + a b + f b²` satisfies the exact same parity law as in odd characteristic:
no cancellation ever occurs between `a²`, `a b`, and `f b²`. Moreover, the curve is automatically
smooth at every affine point (`∂/∂y (y² + y - f(x)) = 1`), so:

1. **Integrality & Dedekind domain (`isIntegrallyClosed`, `isDedekindDomain`):**
   For `z = r + s Y` integral over `F[X]`, `Tr(z) = z + σ z = s ∈ F[X]`, and then
   `r = z + s Y ∈ F[X]` — no division by `2` and no `Squarefree f` needed.
2. **Mumford ideals (`mumfordIdeal`, `pointIdeal_mul_conj`):**
   For every affine point `(x, y)` with `y² + y = f(x)`, `pointIdeal x y = (X - x, Y + y)`
   satisfies `pointIdeal x y * pointIdeal x (y + 1) = (X - x)`.
3. **Sidon set (`exists_isBabaiSosSidon_classGroup`):**
   Choosing one point `(x, y)` per `x ∈ F` with `∃ y, y² + y = f(x)` produces an exact Babai–Sós
   Sidon set `S ⊆ Additive (ClassGroup (HypRing f))` of size `#{x ∈ F | ∃ y, y² + y = f(x)}`.
4. **Cantor reduction & `4 q²` order bound (`exists_reduced_mumford_rep`,
   `finite_and_natCard_classGroup_le`):**
   Every ideal class has a reduced Mumford representative `(u, v)` with `u` monic, `deg u ≤ 2`,
   `v %ₘ u = v`, and `u ∣ f + v² + v`, giving `Finite (ClassGroup (HypRing f))` and
   `Nat.card (ClassGroup (HypRing f)) ≤ 3 q² + q + 1 ≤ 4 q²`.
5. **Unconditional half-field family (`card_filter_artinSchreier_X_pow_five_add_C`):**
   When `gcd(5, |F| - 1) = 1` (i.e., `𝔽_{2^m}` with `4 ∤ m`), `x ↦ x⁵ + c` is bijective and
   `y ↦ y² + y` is `2`-to-`1`, so `2 * |S| = |F|` for every `c ∈ F`.
-/

@[expose] public section

open Polynomial Finset
open scoped nonZeroDivisors

namespace SidonGenusTwoChar2

noncomputable section

section HypRingDef

variable {F : Type*} [Field F]

/-- The characteristic-2 hyperelliptic coordinate ring `F[X][Y] / (Y² + Y - f(X))`,
represented as `⟨a, b⟩ = a + b Y` with `Y² = Y + f`. -/
@[ext]
structure HypRing (f : F[X]) where
  a : F[X]
  b : F[X]

namespace HypRing

variable {f : F[X]}

lemma hext {x y : HypRing f} (ha : x.a = y.a) (hb : x.b = y.b) : x = y :=
  HypRing.ext ha hb

instance : CommRing (HypRing f) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a + f * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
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
    (show (x.a * y.a + f * x.b * y.b) * z.a + f * (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.a + f * y.b * z.b) + f * x.b * (y.a * z.b + y.b * z.a + y.b * z.b) by ring)
    (show (x.a * y.a + f * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a + x.b * y.b) * z.a +
          (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.b + y.b * z.a + y.b * z.b) + x.b * (y.a * z.a + f * y.b * z.b) +
          x.b * (y.a * z.b + y.b * z.a + y.b * z.b) by ring)
  one_mul x := HypRing.ext
    (show 1 * x.a + f * 0 * x.b = x.a by ring)
    (show 1 * x.b + 0 * x.a + 0 * x.b = x.b by ring)
  mul_one x := HypRing.ext
    (show x.a * 1 + f * x.b * 0 = x.a by ring)
    (show x.a * 0 + x.b * 1 + x.b * 0 = x.b by ring)
  left_distrib x y z := HypRing.ext
    (show x.a * (y.a + z.a) + f * x.b * (y.b + z.b) =
          (x.a * y.a + f * x.b * y.b) + (x.a * z.a + f * x.b * z.b) by ring)
    (show x.a * (y.b + z.b) + x.b * (y.a + z.a) + x.b * (y.b + z.b) =
          (x.a * y.b + x.b * y.a + x.b * y.b) + (x.a * z.b + x.b * z.a + x.b * z.b) by ring)
  right_distrib x y z := HypRing.ext
    (show (x.a + y.a) * z.a + f * (x.b + y.b) * z.b =
          (x.a * z.a + f * x.b * z.b) + (y.a * z.a + f * y.b * z.b) by ring)
    (show (x.a + y.a) * z.b + (x.b + y.b) * z.a + (x.b + y.b) * z.b =
          (x.a * z.b + x.b * z.a + x.b * z.b) + (y.a * z.b + y.b * z.a + y.b * z.b) by ring)
  zero_mul x := HypRing.ext
    (show 0 * x.a + f * 0 * x.b = 0 by ring)
    (show 0 * x.b + 0 * x.a + 0 * x.b = 0 by ring)
  mul_zero x := HypRing.ext
    (show x.a * 0 + f * x.b * 0 = 0 by ring)
    (show x.a * 0 + x.b * 0 + x.b * 0 = 0 by ring)
  mul_comm x y := HypRing.ext
    (show x.a * y.a + f * x.b * y.b = y.a * x.a + f * y.b * x.b by ring)
    (show x.a * y.b + x.b * y.a + x.b * y.b = y.a * x.b + y.b * x.a + y.b * x.b by ring)
  natCast_zero := HypRing.ext (Nat.cast_zero) rfl
  natCast_succ n := HypRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := HypRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := HypRing.ext (Int.cast_negSucc n) neg_zero.symm
  nsmul_zero x := HypRing.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := HypRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := HypRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := HypRing.ext (SubNegMonoid.zsmul_succ' n x.a) (SubNegMonoid.zsmul_succ' n x.b)
  zsmul_neg' n x := HypRing.ext (SubNegMonoid.zsmul_neg' n x.a) (SubNegMonoid.zsmul_neg' n x.b)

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
@[simp] lemma mul_b (x y : HypRing f) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private lemma poly_two_eq_zero (h2 : (2 : F) = 0) : (2 : F[X]) = 0 := by
  have : (2 : F[X]) = C (2 : F) := (map_ofNat C 2).symm
  rw [this, h2, map_zero]

private lemma poly_add_self (h2 : (2 : F) = 0) (p : F[X]) : p + p = 0 := by
  rw [← two_mul, poly_two_eq_zero h2, zero_mul]

private lemma poly_neg_eq (h2 : (2 : F) = 0) (p : F[X]) : -p = p :=
  eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -poly_add_self h2 p)

private lemma poly_sub_eq_add (h2 : (2 : F) = 0) (p q : F[X]) : p - q = p + q := by
  rw [sub_eq_add_neg, poly_neg_eq h2]

private lemma field_add_self (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

private lemma field_neg_eq (h2 : (2 : F) = 0) (x : F) : -x = x :=
  eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -field_add_self h2 x)

private lemma field_sub_eq_add (h2 : (2 : F) = 0) (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, field_neg_eq h2]

/-- The generator `Y = ⟨0, 1⟩`. -/
def Y (f : F[X]) : HypRing f := ⟨0, 1⟩

/-- The hyperelliptic involution `σ(a + b Y) = (a + b) + b Y` (`Y ↦ Y + 1`). -/
def conj (x : HypRing f) : HypRing f := ⟨x.a + x.b, x.b⟩

/-- The hyperelliptic involution as a ring homomorphism (in characteristic `2`). -/
def conjHom (f : F[X]) (h2 : (2 : F) = 0) : HypRing f →+* HypRing f where
  toFun := conj
  map_one' := hext (add_zero 1) rfl
  map_mul' x y := hext
    (by
      change (x.a * y.a + f * x.b * y.b) + (x.a * y.b + x.b * y.a + x.b * y.b) =
        (x.a + x.b) * (y.a + y.b) + f * x.b * y.b
      ring)
    (by
      change x.a * y.b + x.b * y.a + x.b * y.b =
        (x.a + x.b) * y.b + x.b * (y.a + y.b) + x.b * y.b
      have h := poly_two_eq_zero h2
      linear_combination -(x.b * y.b) * h)
  map_zero' := hext (add_zero 0) rfl
  map_add' x y := hext (by simp [conj]; ring) rfl

@[simp] lemma conj_conj (h2 : (2 : F) = 0) (x : HypRing f) : x.conj.conj = x :=
  hext (by
    change x.a + x.b + x.b = x.a
    rw [add_assoc, poly_add_self h2, add_zero]) rfl

/-- The norm `N(a + b Y) = a² + a b + f b² ∈ F[X]`. -/
def norm (x : HypRing f) : F[X] := x.a ^ 2 + x.a * x.b + f * x.b ^ 2

@[simp] lemma norm_zero : (0 : HypRing f).norm = 0 := by simp [norm]

@[simp] lemma norm_one : (1 : HypRing f).norm = 1 := by simp [norm]

/-- The canonical embedding `F[X] →+* HypRing f`. -/
def ofPoly (f : F[X]) : F[X] →+* HypRing f where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := hext (by simp) (by simp)
  map_zero' := rfl
  map_add' p q := hext rfl (add_zero 0).symm

instance : Algebra F[X] (HypRing f) := (ofPoly f).toAlgebra

@[simp] lemma ofPoly_a (p : F[X]) : (ofPoly f p).a = p := rfl
@[simp] lemma ofPoly_b (p : F[X]) : (ofPoly f p).b = 0 := rfl

lemma ofPoly_injective : Function.Injective (ofPoly f) := fun _ _ h => congrArg HypRing.a h

lemma mul_conj (h2 : (2 : F) = 0) (x : HypRing f) : x * x.conj = ⟨x.norm, 0⟩ :=
  hext (by simp [conj, norm]; ring) (by
    have h := poly_two_eq_zero h2
    simp only [mul_b, conj]
    linear_combination (x.a * x.b + x.b ^ 2) * h)

lemma add_conj (h2 : (2 : F) = 0) (x : HypRing f) : x + x.conj = ⟨x.b, 0⟩ :=
  hext (by
    have h := poly_two_eq_zero h2
    simp only [add_a, conj]
    linear_combination x.a * h)
    (by
      have h := poly_two_eq_zero h2
      simp only [add_b, conj]
      linear_combination x.b * h)

lemma norm_mul (h2 : (2 : F) = 0) (x y : HypRing f) : (x * y).norm = x.norm * y.norm := by
  have h1 : (⟨(x * y).norm, 0⟩ : HypRing f) = (x * y) * (x * y).conj := ((x * y).mul_conj h2).symm
  have h2' : (x * y).conj = x.conj * y.conj := (conjHom f h2).map_mul x y
  rw [h2', show (x * y) * (x.conj * y.conj) = (x * x.conj) * (y * y.conj) by ring,
    x.mul_conj h2, y.mul_conj h2] at h1
  simpa using congrArg HypRing.a h1

/-- **Degree parity law for `HypRing f` (`deg f = 5`):**
`N(a + b Y) = a² + a b + f b²` never cancels its leading term because `2 deg a ≠ 5 + 2 deg b`
and `deg(a b) < max(2 deg a, 5 + 2 deg b)` whenever `b ≠ 0`. -/
lemma norm_ne_zero_and_deg (hf : f.natDegree = 5) (hf0 : f ≠ 0) {x : HypRing f} (hx : x ≠ 0) :
    x.norm ≠ 0 ∧
    (x.b = 0 → x.norm.natDegree = 2 * x.a.natDegree) ∧
    (x.b ≠ 0 → 5 ≤ x.norm.natDegree ∧
      (x.a ≠ 0 → x.norm.natDegree = max (2 * x.a.natDegree) (5 + 2 * x.b.natDegree))) := by
  by_cases hb : x.b = 0
  · have ha : x.a ≠ 0 := fun h => hx (hext h hb)
    have hn : x.norm = x.a ^ 2 := by simp [norm, hb]
    refine ⟨by rw [hn]; exact pow_ne_zero 2 ha, fun _ => by rw [hn, natDegree_pow],
      fun h => absurd hb h⟩
  · have hfb_ne : f * x.b ^ 2 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero 2 hb)
    have hfb_deg : (f * x.b ^ 2).natDegree = 5 + 2 * x.b.natDegree := by
      rw [natDegree_mul hf0 (pow_ne_zero 2 hb), hf, natDegree_pow]
    by_cases ha : x.a = 0
    · have hn : x.norm = f * x.b ^ 2 := by simp [norm, ha]
      refine ⟨by rw [hn]; exact hfb_ne, fun h => absurd h hb,
        fun _ => ⟨by rw [hn, hfb_deg]; omega, fun h => absurd ha h⟩⟩
    · have ha2_ne : x.a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have ha2_deg : (x.a ^ 2).natDegree = 2 * x.a.natDegree := natDegree_pow x.a 2
      have hab_deg : (x.a * x.b).natDegree = x.a.natDegree + x.b.natDegree :=
        natDegree_mul ha hb
      by_cases hgt : 5 + 2 * x.b.natDegree < 2 * x.a.natDegree
      · have hrest_lt : (x.a * x.b + f * x.b ^ 2).natDegree < (x.a ^ 2).natDegree := by
          have h1 : (x.a * x.b + f * x.b ^ 2).natDegree ≤
              max (x.a * x.b).natDegree (f * x.b ^ 2).natDegree := natDegree_add_le _ _
          omega
        have hn : x.norm = x.a ^ 2 + (x.a * x.b + f * x.b ^ 2) := by simp [norm, add_assoc]
        have hdeg : x.norm.natDegree = 2 * x.a.natDegree := by
          rw [hn, natDegree_add_eq_left_of_natDegree_lt hrest_lt, ha2_deg]
        have hne : x.norm ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
        exact ⟨hne, fun h => absurd h hb, fun _ => ⟨by omega, fun _ => by omega⟩⟩
      · have hlt : 2 * x.a.natDegree < 5 + 2 * x.b.natDegree := by omega
        have hrest_lt : (x.a ^ 2 + x.a * x.b).natDegree < (f * x.b ^ 2).natDegree := by
          have h1 : (x.a ^ 2 + x.a * x.b).natDegree ≤
              max (x.a ^ 2).natDegree (x.a * x.b).natDegree := natDegree_add_le _ _
          omega
        have hn : x.norm = f * x.b ^ 2 + (x.a ^ 2 + x.a * x.b) := by simp [norm]; ring
        have hdeg : x.norm.natDegree = 5 + 2 * x.b.natDegree := by
          rw [hn, natDegree_add_eq_left_of_natDegree_lt hrest_lt, hfb_deg]
        have hne : x.norm ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
        exact ⟨hne, fun h => absurd h hb, fun _ => ⟨by omega, fun _ => by omega⟩⟩

lemma norm_eq_zero_iff (hf : f.natDegree = 5) (hf0 : f ≠ 0) {x : HypRing f} :
    x.norm = 0 ↔ x = 0 :=
  ⟨fun h0 => by_contra fun hx => (norm_ne_zero_and_deg hf hf0 hx).1 h0,
   fun h => by rw [h, norm_zero]⟩

/-- `HypRing f` is an integral domain whenever `char F = 2` and `f.natDegree = 5`. -/
lemma isDomain_of_natDegree_five (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    IsDomain (HypRing f) := by
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have : Nontrivial (HypRing f) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg HypRing.a h)⟩⟩
  have : NoZeroDivisors (HypRing f) :=
    ⟨fun {x y} hxy => by
      have hnm : x.norm * y.norm = 0 := by rw [← norm_mul h2, hxy, norm_zero]
      exact (mul_eq_zero.1 hnm).imp (norm_eq_zero_iff hf hf0).1 (norm_eq_zero_iff hf hf0).1⟩
  exact NoZeroDivisors.to_isDomain _

/-- The only units of `HypRing f` are the nonzero constants `Fˣ`. -/
lemma isUnit_iff_const (h2 : (2 : F) = 0) (hf : f.natDegree = 5) (hf0 : f ≠ 0)
    {x : HypRing f} :
    IsUnit x ↔ x.b = 0 ∧ x.a.natDegree = 0 ∧ x.a ≠ 0 := by
  have : Nontrivial (HypRing f) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg HypRing.a h)⟩⟩
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u.val.norm) * (u.inv.norm) = 1 := by
      rw [← norm_mul h2, u.val_inv, norm_one]
    have hdeg0 : u.val.norm.natDegree = 0 := by
      have hn1 : u.val.norm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      have hn2 : u.inv.norm ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
      have hd := congrArg natDegree hmul
      rw [natDegree_mul hn1 hn2, natDegree_one] at hd; omega
    have hu_ne : u.val ≠ 0 := u.ne_zero
    have hb : u.val.b = 0 := by
      by_contra hbnz
      have := (norm_ne_zero_and_deg hf hf0 hu_ne).2.2 hbnz
      omega
    have ha_deg : u.val.a.natDegree = 0 := by
      have := (norm_ne_zero_and_deg hf hf0 hu_ne).2.1 hb
      omega
    have ha_ne : u.val.a ≠ 0 := fun h0 => hu_ne (hext h0 hb)
    exact ⟨hb, ha_deg, ha_ne⟩
  · rintro ⟨hb, hdeg, hne⟩
    have hc : x.a = C (x.a.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hcne : x.a.coeff 0 ≠ 0 := fun h0 => hne (by rw [hc, h0, map_zero])
    refine ⟨⟨x, ⟨C (x.a.coeff 0)⁻¹, 0⟩, ?_, ?_⟩, rfl⟩
    · refine hext ?_ ?_
      · rw [mul_a, hb, mul_zero, add_zero]
        conv_lhs => arg 1; rw [hc]
        rw [← map_mul, mul_inv_cancel₀ hcne, map_one, one_a]
      · rw [mul_b, hb, one_b]; ring
    · refine hext ?_ ?_
      · rw [mul_a, hb, mul_zero, add_zero]
        conv_lhs => arg 2; rw [hc]
        rw [← map_mul, inv_mul_cancel₀ hcne, map_one, one_a]
      · rw [mul_b, hb, one_b]; ring

/-- `HypRing f` is integral over `F[X]` (every `r = a + b Y` satisfies `T² + b T + N(r) = 0`
in characteristic `2`). -/
lemma algebra_isIntegral (h2 : (2 : F) = 0) : Algebra.IsIntegral F[X] (HypRing f) := by
  refine ⟨fun r => ⟨X ^ 2 + C r.b * X + C r.norm, by monicity!, ?_⟩⟩
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [sq]
  have h := poly_two_eq_zero h2
  exact HypRing.ext
    (by
      change (r.a * r.a + f * r.b * r.b) + (r.b * r.a + f * 0 * r.b) + r.norm = 0
      simp only [norm]
      linear_combination (r.a ^ 2 + r.a * r.b + f * r.b ^ 2) * h)
    (by
      change (r.a * r.b + r.b * r.a + r.b * r.b) + (r.b * r.b + 0 * r.a + 0 * r.b) + 0 = 0
      linear_combination (r.a * r.b + r.b ^ 2) * h)

/-- `HypRing f` is integrally closed in its fraction field for **every** `f` of degree `5`
over a field of characteristic `2` (no `Squarefree` hypothesis needed!). -/
theorem isIntegrallyClosed (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
    IsIntegrallyClosed (HypRing f) := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have : Algebra.IsIntegral F[X] (HypRing f) := algebra_isIntegral h2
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
      ((y : HypRing f).mul_conj h2).symm
    rw [hd_eq, map_mul, ← mul_assoc, hxy, ← map_mul]
  have hz_int : IsIntegral F[X] z := isIntegral_trans (R := F[X]) _ hz
  -- Extend `conjHom` to `FractionRing (HypRing f)` fixing `F[X]`.
  have hconj_nzd : nonZeroDivisors (HypRing f) ≤
      Submonoid.comap (conjHom f h2).toMonoidHom (nonZeroDivisors (HypRing f)) := by
    intro r hr
    change (conjHom f h2 r) ∈ nonZeroDivisors (HypRing f)
    rw [mem_nonZeroDivisors_iff_ne_zero] at hr ⊢
    intro h0
    have := congrArg conj h0
    change conj (conj r) = conj 0 at this
    rw [conj_conj h2] at this
    exact hr (this.trans (HypRing.ext (add_zero 0) rfl))
  let σ : FractionRing (HypRing f) →+* FractionRing (HypRing f) :=
    IsLocalization.map (FractionRing (HypRing f)) (conjHom f h2) hconj_nzd
  have hσ_map : ∀ r : HypRing f, σ (ι r) = ι r.conj := fun r =>
    IsLocalization.map_eq hconj_nzd r
  have hσ_poly : ∀ q : F[X], σ (ι (ofPoly f q)) = ι (ofPoly f q) := fun q => by
    rw [hσ_map]; congr 1; exact hext (add_zero q) rfl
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
  have hd_ι_ne : ι (ofPoly f d) ≠ 0 := fun h0 =>
    hd_ne (ofPoly_injective (hinj_ι (by simpa using h0)))
  have hσ_z : σ z * ι (ofPoly f d) = ι w.conj := by
    have := congrArg σ hzw
    simpa [map_mul, hσ_poly, hσ_map] using this
  have hdK_ne : algebraMap F[X] (FractionRing F[X]) d ≠ 0 := fun h0 =>
    hd_ne (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa using h0))
  -- 1. `d ∣ w.b` directly from `z + σ z = w.b / d` (no division by 2!).
  let sB : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) w.b * (algebraMap F[X] (FractionRing F[X]) d)⁻¹
  have hsum_eq : z + σ z = κ sB := by
    apply mul_right_cancel₀ hd_ι_ne
    rw [add_mul, hzw, hσ_z, ← map_add, ← hκ_poly d, ← map_mul]
    have hs : sB * algebraMap F[X] (FractionRing F[X]) d =
        algebraMap F[X] (FractionRing F[X]) w.b := by
      dsimp only [sB]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
    rw [hs, hκ_poly, w.add_conj h2]
    rfl
  have hdwb : d ∣ w.b := by
    have hsi : IsIntegral F[X] (κ sB) := by
      rw [← hsum_eq]; exact IsIntegral.add hz_int hσz_int
    obtain ⟨b₀, hb₀⟩ := hκ_int hsi
    have hmul : ι (ofPoly f w.b) = ι (ofPoly f (b₀ * d)) := by
      rw [map_mul, map_mul, ← hb₀, ← hκ_poly d, ← map_mul]
      have hs : sB * algebraMap F[X] (FractionRing F[X]) d =
          algebraMap F[X] (FractionRing F[X]) w.b := by
        dsimp only [sB]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
      rw [hs, hκ_poly]
    exact ⟨b₀, by rw [mul_comm]; exact ofPoly_injective (hinj_ι hmul)⟩
  obtain ⟨b₀, hb₀⟩ := hdwb
  -- 2. `d ∣ w.a` directly from `z - b₀ * Y = w.a / d` being integral over `F[X]`!
  let sA : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) w.a * (algebraMap F[X] (FractionRing F[X]) d)⁻¹
  have hA_eq : z - ι (⟨0, b₀⟩ : HypRing f) = κ sA := by
    apply mul_right_cancel₀ hd_ι_ne
    rw [sub_mul, hzw, ← map_mul, ← map_sub, ← hκ_poly d, ← map_mul]
    have hs : sA * algebraMap F[X] (FractionRing F[X]) d =
        algebraMap F[X] (FractionRing F[X]) w.a := by
      dsimp only [sA]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
    rw [hs, hκ_poly]
    congr 1; exact hext (by simp) (by simp [hb₀, mul_comm])
  have hY_int : IsIntegral F[X] (ι (⟨0, b₀⟩ : HypRing f)) :=
    (algebra_isIntegral h2).isIntegral (⟨0, b₀⟩ : HypRing f) |>.map
      (IsScalarTower.toAlgHom F[X] (HypRing f) (FractionRing (HypRing f)))
  have hdwa : d ∣ w.a := by
    have hai : IsIntegral F[X] (κ sA) := by
      rw [← hA_eq]; exact IsIntegral.sub hz_int hY_int
    obtain ⟨a₀, ha₀⟩ := hκ_int hai
    have hmul : ι (ofPoly f w.a) = ι (ofPoly f (a₀ * d)) := by
      rw [map_mul, map_mul, ← ha₀, ← hκ_poly d, ← map_mul]
      have hs : sA * algebraMap F[X] (FractionRing F[X]) d =
          algebraMap F[X] (FractionRing F[X]) w.a := by
        dsimp only [sA]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
      rw [hs, hκ_poly]
    exact ⟨a₀, by rw [mul_comm]; exact ofPoly_injective (hinj_ι hmul)⟩
  obtain ⟨a₀, ha₀⟩ := hdwa
  refine ⟨⟨a₀, b₀⟩, ?_⟩
  apply mul_right_cancel₀ hd_ι_ne
  rw [hzw, ← map_mul]
  congr 1
  exact hext (by simp [ha₀, mul_comm]) (by simp [hb₀, mul_comm])

/-- `HypRing f` is a Dedekind domain for **every** `f ∈ F[X]` of degree `5` (`char F = 2`). -/
theorem isDedekindDomain (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
    IsDedekindDomain (HypRing f) := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
  have : IsIntegrallyClosed (HypRing f) := isIntegrallyClosed h2 hf
  have : Algebra.IsIntegral F[X] (HypRing f) := algebra_isIntegral h2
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

/-- Mumford ideal `(u, Y + v)` in `HypRing f` (`char F = 2`). -/
def mumfordIdeal (u v : F[X]) : Ideal (HypRing f) :=
  Ideal.span {⟨u, 0⟩, ⟨v, 1⟩}

/-- Ideal `I_{(x, y)} = (X - x, Y + y)` attached to an affine point `(x, y)` on `y² + y = f(x)`. -/
def pointIdeal (x y : F) : Ideal (HypRing f) :=
  mumfordIdeal (X - C x) (C y)

lemma mumfordIdeal_ne_zero {u v : F[X]} (hu : u ≠ 0) :
    (mumfordIdeal u v : Ideal (HypRing f)) ≠ 0 := by
  intro h0
  have hmem : (⟨u, 0⟩ : HypRing f) ∈ (mumfordIdeal u v : Ideal (HypRing f)) :=
    Ideal.subset_span (by simp)
  rw [h0] at hmem
  change (⟨u, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hmem
  rw [Ideal.mem_bot] at hmem
  exact hu (congrArg HypRing.a hmem)

lemma pointIdeal_ne_zero (x y : F) : (pointIdeal x y : Ideal (HypRing f)) ≠ 0 :=
  mumfordIdeal_ne_zero (X_sub_C_ne_zero x)

/-- Conjugation maps `mumfordIdeal p q` to `mumfordIdeal p (q + 1)` in characteristic `2`. -/
lemma mumfordIdeal_map_conjHom (h2 : (2 : F) = 0) (p q : F[X]) :
    (mumfordIdeal p q : Ideal (HypRing f)).map (conjHom f h2) = mumfordIdeal p (q + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · have : conjHom f h2 ⟨p, 0⟩ = ⟨p, 0⟩ := hext (add_zero p) rfl
      change conjHom f h2 ⟨p, 0⟩ ∈ mumfordIdeal p (q + 1)
      rw [this]; exact Ideal.subset_span (by simp)
    · have : conjHom f h2 ⟨q, 1⟩ = ⟨q + 1, 1⟩ := rfl
      change conjHom f h2 ⟨q, 1⟩ ∈ mumfordIdeal p (q + 1)
      rw [this]; exact Ideal.subset_span (by simp)
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · have hm : conjHom f h2 ⟨p, 0⟩ ∈ (mumfordIdeal p q).map (conjHom f h2) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      have : conjHom f h2 ⟨p, 0⟩ = ⟨p, 0⟩ := hext (add_zero p) rfl
      rwa [this] at hm
    · have hm : conjHom f h2 ⟨q, 1⟩ ∈ (mumfordIdeal p q).map (conjHom f h2) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      exact hm

lemma pointIdeal_map_conjHom (h2 : (2 : F) = 0) (x y : F) :
    (pointIdeal x y : Ideal (HypRing f)).map (conjHom f h2) = pointIdeal x (y + 1) := by
  simpa [pointIdeal, map_add, map_one] using mumfordIdeal_map_conjHom (f := f) h2 (X - C x) (C y)

/-- **`I_{(x, y)} * I_{(x, y + 1)} = (X - x)`** for every affine point `(x, y)` on
`y² + y = f(x)` (no `Squarefree` hypothesis needed!). -/
lemma pointIdeal_mul_conj (h2 : (2 : F) = 0) {x y : F} (hpt : y ^ 2 + y = f.eval x) :
    (pointIdeal x y : Ideal (HypRing f)) * pointIdeal x (y + 1) =
      Ideal.span {⟨X - C x, 0⟩} := by
  have hdvd : X - C x ∣ f + C (y ^ 2 + y) := by
    rw [dvd_iff_isRoot, IsRoot, eval_add, eval_C, ← hpt, field_add_self h2]
  obtain ⟨q, hq⟩ := hdvd
  have hrel : (⟨C y, 1⟩ : HypRing f) * ⟨C (y + 1), 1⟩ = ⟨X - C x, 0⟩ * ⟨q, 0⟩ := by
    have hp2 := poly_two_eq_zero h2
    refine hext ?_ ?_
    · simp only [mul_a, mul_one, mul_zero, add_zero, map_add, map_one]
      have : f + C y ^ 2 + C y = (X - C x) * q := by
        simpa [map_add, map_pow, add_assoc] using hq
      linear_combination this
    · simp only [mul_b, mul_one, mul_zero, add_zero, map_add, map_one]
      linear_combination (C y + 1) * hp2
  refine le_antisymm ?_ ?_
  · rw [pointIdeal, pointIdeal, mumfordIdeal, mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z hz
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨X - C x, 0⟩, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨C (y + 1), 1⟩, hext (by simp) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨C y, 1⟩, hext (by simp [mul_comm]) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨q, 0⟩, hrel⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (⟨C y, 1⟩ : HypRing f) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have h2' : (⟨C (y + 1), 1⟩ : HypRing f) ∈ pointIdeal x (y + 1) := Ideal.subset_span (by simp)
    have hX1 : (⟨X - C x, 0⟩ : HypRing f) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have hX2 : (⟨X - C x, 0⟩ : HypRing f) ∈ pointIdeal x (y + 1) := Ideal.subset_span (by simp)
    have hm1 : (⟨X - C x, 0⟩ * ⟨C (y + 1), 1⟩ : HypRing f) ∈
        pointIdeal x y * pointIdeal x (y + 1) := Ideal.mul_mem_mul hX1 h2'
    have hm2 : (⟨C y, 1⟩ * ⟨X - C x, 0⟩ : HypRing f) ∈
        pointIdeal x y * pointIdeal x (y + 1) := Ideal.mul_mem_mul h1 hX2
    have hadd := Ideal.add_mem _ hm1 hm2
    have hp2 := poly_two_eq_zero h2
    have heq : (⟨X - C x, 0⟩ * ⟨C (y + 1), 1⟩ : HypRing f) + ⟨C y, 1⟩ * ⟨X - C x, 0⟩ =
        ⟨X - C x, 0⟩ :=
      hext (by
        simp only [add_a, mul_a, mul_zero, zero_mul, add_zero, map_add, map_one]
        linear_combination (X - C x) * C y * hp2)
        (by
        simp only [add_b, mul_b, mul_zero, zero_mul, add_zero, map_add, map_one]
        linear_combination (X - C x) * hp2)
    rwa [heq] at hadd

/-- **Master Sidon theorem in `Additive (ClassGroup (HypRing f))` (`char F = 2`):**
for any finite field `F` of characteristic `2` and any `f ∈ F[X]` of degree `5`, choosing one
point `(x, y)` on `y² + y = f(x)` per `x ∈ F` with `∃ y, y² + y = f(x)` gives an exact Babai–Sós
Sidon set in `Additive (ClassGroup (HypRing f))` of size `#{x ∈ F | ∃ y : F, y² + y = f(x)}`. -/
theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
    ∃ S : Finset (Additive (ClassGroup (HypRing f))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)) := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  set T := univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x
  let yOf : T → F := fun x => (mem_filter.1 x.2).2.choose
  have hyOf : ∀ x : T, (yOf x) ^ 2 + yOf x = f.eval x.1 := fun x =>
    (mem_filter.1 x.2).2.choose_spec
  let I : T → (Ideal (HypRing f))⁰ := fun x =>
    ⟨pointIdeal x.1 (yOf x), mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (yOf x))⟩
  let J : T → (Ideal (HypRing f))⁰ := fun x =>
    ⟨pointIdeal x.1 (yOf x + 1),
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (yOf x + 1))⟩
  have hIJ : ∀ x : T, (I x : Ideal (HypRing f)) * (J x : Ideal (HypRing f)) =
      Ideal.span {⟨X - C x.1, 0⟩} := fun x =>
    pointIdeal_mul_conj h2 (hyOf x)
  have hmk_inv : ∀ x : T, ClassGroup.mk0 (J x) = (ClassGroup.mk0 (I x))⁻¹ := fun x => by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨X - C x.1, 0⟩, hIJ x⟩
  let emb : T → Additive (ClassGroup (HypRing f)) := fun x => Additive.ofMul (ClassGroup.mk0 (I x))
  have hconj_I : ∀ x : T,
      (I x : Ideal (HypRing f)).map (conjHom f h2) = (J x : Ideal (HypRing f)) :=
    fun x => pointIdeal_map_conjHom h2 x.1 (yOf x)
  have hconj_J : ∀ x : T,
      (J x : Ideal (HypRing f)).map (conjHom f h2) = (I x : Ideal (HypRing f)) := fun x => by
    have := pointIdeal_map_conjHom (f := f) h2 x.1 (yOf x + 1)
    have h1 : yOf x + 1 + 1 = yOf x := by rw [add_assoc, show (1 + 1 : F) = 2 by ring, h2, add_zero]
    rwa [h1] at this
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
    let K : Ideal (HypRing f) := (I x₁ * I x₂ * J x₃ * J x₄ : (Ideal (HypRing f))⁰)
    have hK_eq : K = Ideal.span {w} := hw
    have hKconj : K.map (conjHom f h2) = Ideal.span {w.conj} := by
      rw [hK_eq, Ideal.map_span, Set.image_singleton]; rfl
    have hmulK : K * K.map (conjHom f h2) = Ideal.span {⟨w.norm, 0⟩} := by
      rw [hKconj, hK_eq, Ideal.span_mul_span, Set.singleton_mul_singleton, w.mul_conj h2]
    have hmulK_lhs : K * K.map (conjHom f h2) =
        Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1), 0⟩} := by
      have hKm : K.map (conjHom f h2) =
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
    have hassoc : Associated (⟨w.norm, 0⟩ : HypRing f) ⟨P, 0⟩ :=
      Ideal.span_singleton_eq_span_singleton.1 (hmulK.symm.trans hmulK_lhs)
    obtain ⟨u, hu⟩ := hassoc.symm
    have hu_const := (isUnit_iff_const h2 hf hf0).1 u.isUnit
    have hP_deg : P.natDegree = 4 := by simp [P, natDegree_mul, X_sub_C_ne_zero]
    have hnorm_eq : w.norm = P * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this
      exact this
    have hnorm_deg : w.norm.natDegree = 4 := by
      rw [hnorm_eq, natDegree_mul (fun h0 => by rw [h0, natDegree_zero] at hP_deg; omega)
        hu_const.2.2, hP_deg, hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
    have hwb0 : w.b = 0 := by
      by_contra hb; have := (norm_ne_zero_and_deg hf hf0 hw_ne).2.2 hb; omega
    have hsq_eq : w.a ^ 2 = P * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    have heven : ∀ r : F, Even (P.rootMultiplicity r) := fun r => by
      have hwa_ne : w.a ≠ 0 := fun h0 => by
        rw [h0, zero_pow two_ne_zero] at hsq_eq
        have := congrArg natDegree hsq_eq
        have hPr : (P * u.val.a).natDegree = 4 := by rw [← hnorm_eq, hnorm_deg]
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
          · have e32 : x₃.1 ≠ x₂.1 := fun h => e12 (by rw [e13, h])
            have e42 : x₄.1 ≠ x₂.1 := Ne.symm e24
            simp [e12, e32, e42] at hk2; omega
      · by_cases e14 : x₁.1 = x₄.1
        · by_cases e23 : x₂.1 = x₃.1
          · right; left; exact ⟨Subtype.ext e14, Subtype.ext e23⟩
          · exfalso
            have e42 : x₄.1 ≠ x₂.1 := fun h => e12 (by rw [e14, h])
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
    let K : Ideal (HypRing f) := (I x₁ * J x₂ : (Ideal (HypRing f))⁰)
    have hKconj : K.map (conjHom f h2) = Ideal.span {w.conj} := by
      rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
    have hmulK : K * K.map (conjHom f h2) = Ideal.span {⟨w.norm, 0⟩} := by
      rw [hKconj, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
        w.mul_conj h2]
    have hmulK_lhs : K * K.map (conjHom f h2) = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1), 0⟩} := by
      have hKm : K.map (conjHom f h2) = (J x₁ : Ideal (HypRing f)) * (I x₂ : Ideal (HypRing f)) := by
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
    have hu_const := (isUnit_iff_const h2 hf hf0).1 u.isUnit
    have hP_deg : ((X - C x₁.1) * (X - C x₂.1)).natDegree = 2 := by
      simp [natDegree_mul, X_sub_C_ne_zero]
    have hnorm_eq : w.norm = (X - C x₁.1) * (X - C x₂.1) * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this
      exact this
    have hnorm_deg : w.norm.natDegree = 2 := by
      rw [hnorm_eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hu_const.2.2,
        hP_deg, hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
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

/-- `mumfordIdeal u v = mumfordIdeal u v'` whenever `u ∣ v - v'`. -/
lemma mumfordIdeal_eq_of_dvd_sub {u v v' : F[X]} (hd : u ∣ v - v') :
    (mumfordIdeal u v : Ideal (HypRing f)) = mumfordIdeal u v' := by
  obtain ⟨q, hq⟩ := hd
  refine le_antisymm ?_ ?_
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨v, 1⟩ : HypRing f) = ⟨v', 1⟩ + ⟨q, 0⟩ * ⟨u, 0⟩ :=
        hext (by rw [add_a, mul_a, mul_zero, add_zero]; linear_combination hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨v', 1⟩ : HypRing f) = ⟨v, 1⟩ + ⟨-q, 0⟩ * ⟨u, 0⟩ :=
        hext (by rw [add_a, mul_a, mul_zero, add_zero]; linear_combination -hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- Cantor reduction identity in characteristic `2`: if `f + v² + v = u * w` and `w₀` is
associate to `w`, then
`(⟨v + 1, 1⟩) * mumfordIdeal u v = (⟨u, 0⟩) * mumfordIdeal w₀ (v + 1)`. -/
lemma span_mul_mumfordIdeal_eq (h2 : (2 : F) = 0) {u v w w₀ : F[X]}
    (hw : f + v ^ 2 + v = u * w) (hassoc : Associated w w₀) :
    Ideal.span {(⟨v + 1, 1⟩ : HypRing f)} * mumfordIdeal u v =
      Ideal.span {(⟨u, 0⟩ : HypRing f)} * mumfordIdeal w₀ (v + 1) := by
  have hp2 := poly_two_eq_zero h2
  have hrel : (⟨v + 1, 1⟩ : HypRing f) * ⟨v, 1⟩ = ⟨u, 0⟩ * ⟨w, 0⟩ :=
    hext (by simp only [mul_a, mul_one, mul_zero, add_zero]; linear_combination hw)
      (by simp only [mul_b, mul_one, mul_zero, add_zero]; linear_combination (v + 1) * hp2)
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
  have h1 : Ideal.span {(⟨v + 1, 1⟩ : HypRing f)} * mumfordIdeal u v =
      Ideal.span {⟨u, 0⟩ * ⟨v + 1, 1⟩, ⟨u, 0⟩ * ⟨w, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
      · left; exact hext (by simp [mul_comm]) (by simp)
      · right; exact hrel
    · rintro (rfl | rfl)
      · exact ⟨⟨v + 1, 1⟩, rfl, ⟨u, 0⟩, Or.inl rfl, hext (by simp [mul_comm]) (by simp)⟩
      · exact ⟨⟨v + 1, 1⟩, rfl, ⟨v, 1⟩, Or.inr rfl, hrel⟩
  have h2' : Ideal.span {(⟨u, 0⟩ : HypRing f)} * mumfordIdeal w₀ (v + 1) =
      Ideal.span {⟨u, 0⟩ * ⟨v + 1, 1⟩, ⟨u, 0⟩ * ⟨w₀, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
      · right; rfl
      · left; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨u, 0⟩, rfl, ⟨v + 1, 1⟩, Or.inr rfl, rfl⟩
      · exact ⟨⟨u, 0⟩, rfl, ⟨w₀, 0⟩, Or.inl rfl, rfl⟩
  rw [h1, h2']
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w, 0⟩ : HypRing f) ∈ Ideal.span {⟨w₀, 0⟩} := by
        rw [← hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      have hz : (⟨u, 0⟩ : HypRing f) * ⟨w, 0⟩ = r * (⟨u, 0⟩ * ⟨w₀, 0⟩) := by rw [hr]; ring
      rw [hz]; exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w₀, 0⟩ : HypRing f) ∈ Ideal.span {⟨w, 0⟩} := by
        rw [hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      have hz : (⟨u, 0⟩ : HypRing f) * ⟨w₀, 0⟩ = r * (⟨u, 0⟩ * ⟨w, 0⟩) := by rw [hr]; ring
      rw [hz]; exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))

/-- Every nonzero ideal `I` of `HypRing f` (`char F = 2`, `deg f = 5`) is class-equivalent to a
Mumford ideal `mumfordIdeal u v` with `u` monic, `v %ₘ u = v`, and `u ∣ f + v² + v`. -/
lemma exists_mumford_rep (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
    ∀ (I : (Ideal (HypRing f))⁰),
      ∃ (u v : F[X]) (hu : u.Monic),
        v %ₘ u = v ∧ u ∣ f + v ^ 2 + v ∧
        ClassGroup.mk0 I =
          ClassGroup.mk0 ⟨mumfordIdeal u v,
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hp2 := poly_two_eq_zero h2
  intro I
  have hIne : (I : Ideal (HypRing f)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 I.2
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
        convert hYz using 1; exact hext (by simp) (by simp [hb])⟩
      rw [h0] at hmem; change z.a ∈ (⊥ : Ideal F[X]) at hmem
      rw [Ideal.mem_bot] at hmem; exact ha hmem
    · have hmem : z.b ∈ J₁ := ⟨z.a, hzI⟩
      rw [h0] at hmem; change z.b ∈ (⊥ : Ideal F[X]) at hmem
      rw [Ideal.mem_bot] at hmem; exact hb hmem
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J₁
  have hg_span : J₁ = Ideal.span {g} := hg
  have hg_ne : g ≠ 0 := fun h0 => hJ1_ne (by rw [hg_span, h0, Ideal.span_singleton_zero]; rfl)
  have hg_dvd_b : ∀ z ∈ (I : Ideal (HypRing f)), g ∣ z.b := fun z hz =>
    Ideal.mem_span_singleton.1 (by rw [← hg_span]; exact ⟨z.a, hz⟩)
  have hg_dvd_a : ∀ z ∈ (I : Ideal (HypRing f)), g ∣ z.a := fun z hz => by
    have hYz : (⟨0, 1⟩ : HypRing f) * z ∈ (I : Ideal (HypRing f)) := Ideal.mul_mem_left _ _ hz
    have hmem : z.a + z.b ∈ J₁ := ⟨f * z.b, by
      convert hYz using 1; exact hext (by simp) (by simp)⟩
    have h1 : g ∣ z.a + z.b := Ideal.mem_span_singleton.1 (by rw [← hg_span]; exact hmem)
    have h2' : g ∣ z.b := hg_dvd_b z hz
    simpa using dvd_sub h1 h2'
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
      have hmul : (⟨g, 0⟩ : HypRing f) * ⟨a₀, b₀⟩ = z := hext (by simp [ha₀]) (by simp [hb₀])
      have hmem : (⟨a₀, b₀⟩ : HypRing f) ∈ I' := by
        change (⟨g, 0⟩ : HypRing f) * ⟨a₀, b₀⟩ ∈ (I : Ideal (HypRing f)); rwa [hmul]
      rw [← hmul]; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
      rw [show (⟨g, 0⟩ : HypRing f) * r * y = r * ((⟨g, 0⟩ : HypRing f) * y) by ring]
      exact Ideal.mul_mem_left _ r hy
  have hI'_ne : I' ≠ 0 := fun h0 => hIne (by rw [hI_eq, h0, mul_zero])
  have hclass_eq : ClassGroup.mk0 I =
      ClassGroup.mk0 ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := by
    let gI : (Ideal (HypRing f))⁰ :=
      ⟨Ideal.span {⟨g, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
        have hm : (⟨g, 0⟩ : HypRing f) ∈ Ideal.span {(⟨g, 0⟩ : HypRing f)} := Ideal.subset_span rfl
        rw [h0] at hm; change (⟨g, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hm
        rw [Ideal.mem_bot] at hm; exact hg_ne (congrArg HypRing.a hm)⟩
    have hmul : I = gI * ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := Subtype.ext hI_eq
    have hg1 : ClassGroup.mk0 gI = 1 := (ClassGroup.mk0_eq_one_iff gI.2).2 ⟨⟨g, 0⟩, rfl⟩
    rw [hmul, map_mul, hg1, one_mul]
  obtain ⟨a₀, ha₀⟩ : g ∈ J₁ := hg ▸ Ideal.subset_span rfl
  obtain ⟨v₀, hv₀⟩ := hg_dvd_a ⟨a₀, g⟩ ha₀
  have hgen_v0 : (⟨v₀, 1⟩ : HypRing f) ∈ I' := by
    change (⟨g, 0⟩ : HypRing f) * ⟨v₀, 1⟩ ∈ (I : Ideal (HypRing f))
    have : (⟨g, 0⟩ : HypRing f) * ⟨v₀, 1⟩ = ⟨a₀, g⟩ :=
      hext (by rw [mul_a, mul_zero, zero_mul, add_zero]; exact hv₀.symm) (by simp)
    rwa [this]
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
    have hnorm : (⟨v₀, 1⟩ : HypRing f).norm ∈ J₀ := by
      show (⟨(⟨v₀, 1⟩ : HypRing f).norm, 0⟩ : HypRing f) ∈ I'
      rw [← (⟨v₀, 1⟩ : HypRing f).mul_conj h2, mul_comm]
      exact Ideal.mul_mem_left _ _ hgen_v0
    rw [h0] at hnorm; change (⟨v₀, 1⟩ : HypRing f).norm ∈ (⊥ : Ideal F[X]) at hnorm
    rw [Ideal.mem_bot] at hnorm
    have hne : (⟨v₀, 1⟩ : HypRing f) ≠ 0 := fun hz => one_ne_zero (congrArg HypRing.b hz)
    exact (norm_ne_zero_and_deg hf hf0 hne).1 hnorm
  obtain ⟨u₀, hu₀⟩ := IsPrincipalIdealRing.principal J₀
  have hu0_ne : u₀ ≠ 0 := fun h0 => hJ0_ne (by rw [hu₀, h0]; simp)
  let u : F[X] := u₀ * C u₀.leadingCoeff⁻¹
  have hum : u.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hu0_ne)]
  have hu_span : J₀ = Ideal.span {u} := by
    rw [hu₀, Ideal.span_singleton_eq_span_singleton]
    exact ⟨Units.map C.toMonoidHom
      (Units.mk0 u₀.leadingCoeff⁻¹ (inv_ne_zero (leadingCoeff_ne_zero.2 hu0_ne))), rfl⟩
  let v : F[X] := v₀ %ₘ u
  have hv_mod : v %ₘ u = v := by
    by_cases h1 : u.natDegree = 0
    · simp [v, eq_one_of_monic_natDegree_zero hum h1]
    · exact (modByMonic_eq_self_iff hum).2 (degree_modByMonic_lt v₀ hum)
  have hI'_eq : I' = mumfordIdeal u v := by
    have hu_mem : (⟨u, 0⟩ : HypRing f) ∈ I' := by
      have hm : u ∈ Ideal.span {u} := Ideal.subset_span rfl
      rw [← hu_span] at hm; exact hm
    have hv_mem : (⟨v, 1⟩ : HypRing f) ∈ I' := by
      have hdiv := modByMonic_add_div v₀ u
      have : (⟨v, 1⟩ : HypRing f) = ⟨v₀, 1⟩ + ⟨-(v₀ /ₘ u), 0⟩ * ⟨u, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_zero, add_zero]
          change v₀ %ₘ u = v₀ + -(v₀ /ₘ u) * u
          linear_combination hdiv) (by simp)
      rw [this]; exact Ideal.add_mem _ hgen_v0 (Ideal.mul_mem_left _ _ hu_mem)
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hsub : (⟨a - b * v, 0⟩ : HypRing f) ∈ I' := by
        have := Ideal.sub_mem _ hab (Ideal.mul_mem_left _ (⟨b, 0⟩ : HypRing f) hv_mem)
        convert this using 1; exact hext (by simp) (by simp)
      have hm : a - b * v ∈ Ideal.span {u} := by rw [← hu_span]; exact hsub
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hm
      have : (⟨a, b⟩ : HypRing f) = ⟨q, 0⟩ * ⟨u, 0⟩ + ⟨b, 0⟩ * ⟨v, 1⟩ :=
        hext (by simp; linear_combination hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [mumfordIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hu_mem
      · exact hv_mem
  have hdvd_fv : u ∣ f + v ^ 2 + v := by
    have hv_mem : (⟨v, 1⟩ : HypRing f) ∈ I' := by rw [hI'_eq]; exact Ideal.subset_span (by simp)
    have hmul : (⟨v, 1⟩ : HypRing f) * ⟨v + 1, 1⟩ = ⟨f + v ^ 2 + v, 0⟩ :=
      hext (by simp [sq]; ring) (by simp only [mul_b, mul_one]; linear_combination (v + 1) * hp2)
    have : f + v ^ 2 + v ∈ J₀ := by
      show (⟨f + v ^ 2 + v, 0⟩ : HypRing f) ∈ I'
      rw [← hmul, mul_comm]; exact Ideal.mul_mem_left _ _ hv_mem
    exact Ideal.mem_span_singleton.1 (hu_span ▸ this)
  refine ⟨u, v, hum, hv_mod, hdvd_fv, ?_⟩
  rw [hclass_eq]
  congr 1; exact Subtype.ext hI'_eq

/-- **Cantor reduction in characteristic `2`:** every ideal class in `ClassGroup (HypRing f)`
is represented by a reduced Mumford ideal `mumfordIdeal u v` with `u` monic, `u.natDegree ≤ 2`,
`v %ₘ u = v`, and `u ∣ f + v² + v`. -/
theorem exists_reduced_mumford_rep (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
    ∀ (c : ClassGroup (HypRing f)),
      ∃ (u v : F[X]) (hu : u.Monic),
        u.natDegree ≤ 2 ∧ v %ₘ u = v ∧ u ∣ f + v ^ 2 + v ∧
        c = ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hp2 := poly_two_eq_zero h2
  have hred : ∀ (d : ℕ) (u v : F[X]) (hu : u.Monic),
      u.natDegree ≤ d → v %ₘ u = v → u ∣ f + v ^ 2 + v →
      ∃ (u' v' : F[X]) (hu' : u'.Monic),
        u'.natDegree ≤ 2 ∧ v' %ₘ u' = v' ∧ u' ∣ f + v' ^ 2 + v' ∧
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
        have hfv_ne : f + v ^ 2 + v ≠ 0 := by
          intro h0
          have := (norm_ne_zero_and_deg hf hf0 (show (⟨v, 1⟩ : HypRing f) ≠ 0 from
            fun hz => one_ne_zero (congrArg HypRing.b hz))).1
          exact this (by
            have hn : (⟨v, 1⟩ : HypRing f).norm = f + v ^ 2 + v := by simp [norm]; ring
            rw [hn, h0])
        have hw_ne : w ≠ 0 := fun h0 => hfv_ne (by rw [hw, h0, mul_zero])
        have hv_lt : v.natDegree < u.natDegree := by
          have hlt := degree_modByMonic_lt v hu
          rw [hvm] at hlt
          by_cases hv0 : v = 0
          · rw [hv0, natDegree_zero]; omega
          · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hlt
            exact_mod_cast hlt
        have hfv_deg : (f + v ^ 2 + v).natDegree ≤ max 5 (2 * (u.natDegree - 1)) := by
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_add_le _ _).trans (max_le (by rw [hf]; exact le_max_left _ _) ?_)
            rw [natDegree_pow]; exact le_trans (by omega) (le_max_right _ _)
          · exact le_trans (by omega) (le_max_right _ _)
        have hw_lt : w.natDegree < u.natDegree := by
          have hm : (f + v ^ 2 + v).natDegree = u.natDegree + w.natDegree := by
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
        -- `(⟨v + 1, 1⟩) * mumfordIdeal u v = (⟨u, 0⟩) * mumfordIdeal w₀ (v + 1)`
        -- gives `[mumfordIdeal u v] = [mumfordIdeal w₀ (v + 1)]`!
        let Iuv : (Ideal (HypRing f))⁰ :=
          ⟨mumfordIdeal u v, mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩
        let Iw0 : (Ideal (HypRing f))⁰ :=
          ⟨mumfordIdeal w₀ (v + 1),
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hw0m.ne_zero)⟩
        have hstep_eq : ClassGroup.mk0 Iuv = ClassGroup.mk0 Iw0 := by
          let vI : (Ideal (HypRing f))⁰ :=
            ⟨Ideal.span {⟨v + 1, 1⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨v + 1, 1⟩ : HypRing f) ∈ Ideal.span {(⟨v + 1, 1⟩ : HypRing f)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨v + 1, 1⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hm
              rw [Ideal.mem_bot] at hm; exact one_ne_zero (congrArg HypRing.b hm)⟩
          let uI : (Ideal (HypRing f))⁰ :=
            ⟨Ideal.span {⟨u, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨u, 0⟩ : HypRing f) ∈ Ideal.span {(⟨u, 0⟩ : HypRing f)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨u, 0⟩ : HypRing f) ∈ (⊥ : Ideal (HypRing f)) at hm
              rw [Ideal.mem_bot] at hm; exact hu.ne_zero (congrArg HypRing.a hm)⟩
          have hv1 : ClassGroup.mk0 vI = 1 := (ClassGroup.mk0_eq_one_iff vI.2).2 ⟨⟨v + 1, 1⟩, rfl⟩
          have hu1 : ClassGroup.mk0 uI = 1 := (ClassGroup.mk0_eq_one_iff uI.2).2 ⟨⟨u, 0⟩, rfl⟩
          have hmul : vI * Iuv = uI * Iw0 :=
            Subtype.ext (span_mul_mumfordIdeal_eq h2 hw hassoc)
          have h := congrArg ClassGroup.mk0 hmul
          simpa only [map_mul, hv1, hu1, one_mul] using h
        let v' : F[X] := (v + 1) %ₘ w₀
        have hv'_mod : v' %ₘ w₀ = v' := by
          by_cases h1 : w₀.natDegree = 0
          · simp [v', eq_one_of_monic_natDegree_zero hw0m h1]
          · exact (modByMonic_eq_self_iff hw0m).2 (degree_modByMonic_lt (v + 1) hw0m)
        have hsub_dvd : w₀ ∣ (v + 1) - v' :=
          ⟨(v + 1) /ₘ w₀, by
            have := modByMonic_add_div (v + 1) w₀
            linear_combination -this⟩
        have hIw_eq : (mumfordIdeal w₀ (v + 1) : Ideal (HypRing f)) = mumfordIdeal w₀ v' :=
          mumfordIdeal_eq_of_dvd_sub hsub_dvd
        have hdvd' : w₀ ∣ f + v' ^ 2 + v' := by
          obtain ⟨q, hq⟩ := hsub_dvd
          have h1 : w₀ ∣ f + (v + 1) ^ 2 + (v + 1) := by
            have heq : f + (v + 1) ^ 2 + (v + 1) = f + v ^ 2 + v := by
              linear_combination (v + 1) * hp2
            rw [heq, hw]
            obtain ⟨e, he⟩ := hassoc
            refine ⟨u * (e⁻¹ : F[X]ˣ).val, ?_⟩
            calc u * w = u * (w * (e.val * (e⁻¹ : F[X]ˣ).val)) := by rw [Units.mul_inv, mul_one]
              _ = (w * e.val) * (u * (e⁻¹ : F[X]ˣ).val) := by ring
              _ = w₀ * (u * (e⁻¹ : F[X]ˣ).val) := by rw [he]
          have h2' : w₀ ∣ ((v + 1) ^ 2 + (v + 1)) - (v' ^ 2 + v') := by
            refine ⟨q * (v + 1 + v' + 1), ?_⟩
            linear_combination (v + 1 + v' + 1) * hq
          have : f + v' ^ 2 + v' = (f + (v + 1) ^ 2 + (v + 1)) - (((v + 1) ^ 2 + (v + 1)) - (v' ^ 2 + v')) := by ring
          rw [this]; exact dvd_sub h1 h2'
        obtain ⟨u', v'', hu', hle', hvm', hdvd'', hfin⟩ :=
          ih w₀ v' hw0m (by omega) hv'_mod hdvd'
        refine ⟨u', v'', hu', hle', hvm', hdvd'', ?_⟩
        rw [hstep_eq]
        have heq_sub : Iw0 = ⟨mumfordIdeal w₀ v',
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hw0m.ne_zero)⟩ :=
          Subtype.ext hIw_eq
        rw [heq_sub, hfin]
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨u, v, hu, hvm, hdvd, hcl⟩ := exists_mumford_rep h2 hf I
  obtain ⟨u', v', hu', hle', hvm', hdvd', hcl'⟩ := hred u.natDegree u v hu le_rfl hvm hdvd
  exact ⟨u', v', hu', hle', hvm', hdvd', hcl.trans hcl'⟩

section ClassGroupBound

/-- In any field `K`, the equation `y² + y = c` has at most `2` solutions. -/
private lemma card_artinSchreier_eq_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (c : K) :
    #(univ.filter fun y : K => y ^ 2 + y = c) ≤ 2 := by
  let p : K[X] := X ^ 2 + X - C c
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : K[X] => q.coeff 2) h0
    simp [p, coeff_X_pow, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)] at hc
  have hsub : (univ.filter fun y : K => y ^ 2 + y = c) ⊆ p.roots.toFinset := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot]
    simp [p, hy]
  calc #(univ.filter fun y : K => y ^ 2 + y = c)
      ≤ p.roots.toFinset.card := card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 2 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))

/-- Every monic polynomial of degree `2` over a field is either irreducible or a product of two
monic linear factors. -/
private lemma monic_deg2_cases {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    Irreducible u ∨ ∃ r₁ r₂ : F, u = (X - C r₁) * (X - C r₂) := by
  by_cases hred : Irreducible u
  · exact Or.inl hred
  · right
    have hnu : ¬ IsUnit u := fun h => by
      have := natDegree_eq_zero_of_isUnit h; omega
    have hsp : ∃ a b : F[X], u = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra h
      push Not at h
      exact hred ⟨hnu, fun a b hab => by
        by_contra hnot
        push Not at hnot
        exact hnot.2 (h a b hab hnot.1)⟩
    obtain ⟨a, b, hab, hna, hnb⟩ := hsp
    have ha0 : a ≠ 0 := fun h0 => hu.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hu.ne_zero (by rw [hab, h0, mul_zero])
    have hda : 1 ≤ a.natDegree := by
      by_contra h; exact hna (isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree ha0]; exact_mod_cast (show a.natDegree = 0 by omega)))
    have hdb : 1 ≤ b.natDegree := by
      by_contra h; exact hnb (isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree hb0]; exact_mod_cast (show b.natDegree = 0 by omega)))
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hd]
    have hda1 : a.natDegree = 1 := by omega
    have hdb1 : b.natDegree = 1 := by omega
    let r₁ : F := -(a.coeff 0 * a.leadingCoeff⁻¹)
    let r₂ : F := -(b.coeff 0 * b.leadingCoeff⁻¹)
    have ha_eq : a = C a.leadingCoeff * (X - C r₁) := by
      ext n
      match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, r₁, neg_neg]
        rw [mul_comm (a.coeff 0), ← mul_assoc, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 ha0), one_mul]
      | 1 => simp [r₁, coeff_X_one, leadingCoeff, hda1]
      | n + 2 =>
        have h1 : a.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, coeff_X_of_ne_one (by omega : n + 2 ≠ 1),
          coeff_C_succ]
    have hb_eq : b = C b.leadingCoeff * (X - C r₂) := by
      ext n
      match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, r₂, neg_neg]
        rw [mul_comm (b.coeff 0), ← mul_assoc, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hb0), one_mul]
      | 1 => simp [r₂, coeff_X_one, leadingCoeff, hdb1]
      | n + 2 =>
        have h1 : b.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, coeff_X_of_ne_one (by omega : n + 2 ≠ 1),
          coeff_C_succ]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      have := hu.leadingCoeff
      rwa [hab, leadingCoeff_mul] at this
    refine ⟨r₁, r₂, ?_⟩
    rw [hab, ha_eq, hb_eq]
    calc C a.leadingCoeff * (X - C r₁) * (C b.leadingCoeff * (X - C r₂))
        = C (a.leadingCoeff * b.leadingCoeff) * ((X - C r₁) * (X - C r₂)) := by
            rw [map_mul]; ring
      _ = (X - C r₁) * (X - C r₂) := by rw [hlc, map_one, one_mul]

/-- The monic quadratic `X² + c₁ X + c₀`. -/
private def monicQuad (p : F × F) : F[X] := X ^ 2 + C p.1 * X + C p.2

private lemma monicQuad_monic (p : F × F) : (monicQuad p).Monic := by
  have hlt : (C p.1 * X + C p.2).natDegree < (X ^ 2 : F[X]).natDegree := by
    have h1 : (C p.1 * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    have h2' : (C p.2).natDegree ≤ 0 := by simp
    have := (natDegree_add_le _ _).trans (max_le h1 (h2'.trans (by decide)))
    simp only [natDegree_X_pow]; omega
  rw [Monic, monicQuad, leadingCoeff, add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt,
    natDegree_X_pow, coeff_add, coeff_X_pow_self,
    coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_X_pow] using hlt), add_zero]

private lemma monicQuad_natDegree (p : F × F) : (monicQuad p).natDegree = 2 := by
  have hlt : (C p.1 * X + C p.2).natDegree < (X ^ 2 : F[X]).natDegree := by
    have h1 : (C p.1 * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    have h2' : (C p.2).natDegree ≤ 0 := by simp
    have := (natDegree_add_le _ _).trans (max_le h1 (h2'.trans (by decide)))
    simp only [natDegree_X_pow]; omega
  rw [monicQuad, add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma monicQuad_injective : Function.Injective (monicQuad (F := F)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hc1 := congrArg (fun q : F[X] => q.coeff 1) h
  have hc0 := congrArg (fun q : F[X] => q.coeff 0) h
  simp [monicQuad, coeff_X_pow] at hc1 hc0
  exact Prod.ext hc1 hc0

private lemma monicQuad_surj {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    monicQuad (u.coeff 1, u.coeff 0) = u := by
  ext n
  match n with
  | 0 => simp [monicQuad]
  | 1 => simp [monicQuad, coeff_X_pow]
  | 2 =>
    have hlc : u.coeff 2 = 1 := by
      have := hu.leadingCoeff; rwa [leadingCoeff, hd] at this
    simp [monicQuad, coeff_X_pow, hlc]
  | n + 3 =>
    have hz : u.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [monicQuad, coeff_X_pow, coeff_C_succ, hz]

/-- Finite explicit superset of all reduced Mumford pairs `(u, v)` for `y² + y = f(x)`
(`char F = 2`, `deg f = 5`). -/
private def reducedRepSet [Fintype F] [DecidableEq F] (f : F[X]) : Finset (F[X] × F[X]) := by
  classical
  let eF := Fintype.equivFin F
  let R0 : Finset (F[X] × F[X]) := {(1, 0)}
  let R1 : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + p.2 = f.eval p.1).image
      (fun p => (X - C p.1, C p.2))
  let R2s : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 + t.2.2.1 = f.eval t.1 ∧
      t.2.2.2 ^ 2 + t.2.2.2 = f.eval t.2.1).image
      (fun t => ((X - C t.1) * (X - C t.2.1),
        C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
        C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1)))
  let R2d : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + p.2 = f.eval p.1).image
      (fun p => ((X - C p.1) ^ 2, C p.2 + C (f.derivative.eval p.1) * (X - C p.1)))
  let irred2 : Finset F[X] :=
    ((univ : Finset (F × F)).image monicQuad).filter fun u => Irreducible u
  let linPolys : Finset F[X] :=
    (univ : Finset (F × F)).image fun p => C p.1 * X + C p.2
  let R2i : Finset (F[X] × F[X]) :=
    (irred2 ×ˢ linPolys).filter fun p => p.1 ∣ f + p.2 ^ 2 + p.2
  exact R0 ∪ R1 ∪ R2s ∪ R2d ∪ R2i

private lemma card_reducedRepSet_le [Fintype F] [DecidableEq F] (f : F[X]) :
    #(reducedRepSet f) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let eF := Fintype.equivFin F
  let S1 : Finset (F × F) := (univ : Finset (F × F)).filter fun p => p.2 ^ 2 + p.2 = f.eval p.1
  have hS1_le : #S1 ≤ 2 * q := by
    have hsum : #S1 = ∑ x : F, #(univ.filter fun y : F => y ^ 2 + y = f.eval x) := by
      simp_rw [S1, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    calc ∑ x : F, #(univ.filter fun y : F => y ^ 2 + y = f.eval x)
        ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => card_artinSchreier_eq_le_two _
      _ = 2 * q := by simp [q, mul_comm]
  let S2s : Finset (F × F × F × F) :=
    (univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 + t.2.2.1 = f.eval t.1 ∧
      t.2.2.2 ^ 2 + t.2.2.2 = f.eval t.2.1
  have hS2s_le : #S2s ≤ 2 * q * (q - 1) := by
    let pairs := (univ : Finset (F × F)).filter fun p => eF p.1 < eF p.2
    have hpairs : 2 * #pairs = q * (q - 1) := by
      let pairs' := (univ : Finset (F × F)).filter fun p => eF p.2 < eF p.1
      have hcard_eq : #pairs' = #pairs :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simpa [pairs, pairs'] using hp)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), by simpa [pairs, pairs'] using hp, rfl⟩)
      have hdisj : Disjoint pairs pairs' :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 => lt_asymm h1 h2
      have hunion : pairs ∪ pairs' = univ.offDiag := by
        ext ⟨a, b⟩
        simp only [pairs, pairs', mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
        exact ⟨fun h => h.elim (fun hlt heq => by subst heq; exact lt_irrefl _ hlt)
            (fun hlt heq => by subst heq; exact lt_irrefl _ hlt),
          fun hne => lt_or_gt_of_ne (fun h => hne (eF.injective h))⟩
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.offDiag_card, Finset.card_univ, hcard_eq, ← two_mul] at htot
      have hqmul : q * q - q = q * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      change q * q - q = 2 * #pairs at htot
      omega
    have hsum : #S2s = ∑ p ∈ pairs,
        #(univ.filter fun y : F => y ^ 2 + y = f.eval p.1) *
        #(univ.filter fun y : F => y ^ 2 + y = f.eval p.2) := by
      simp_rw [S2s, Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : eF a < eF b
      · simp only [hab, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h1 : y2 ^ 2 + y2 = f.eval a
        · by_cases h2' : y1 ^ 2 + y1 = f.eval b
          · simp [h1, h2']
          · simp [h1, h2']
        · simp [h1]
      · simp [hab]
    rw [hsum]
    calc ∑ p ∈ pairs,
          #(univ.filter fun y : F => y ^ 2 + y = f.eval p.1) *
          #(univ.filter fun y : F => y ^ 2 + y = f.eval p.2)
        ≤ ∑ _p ∈ pairs, 4 := Finset.sum_le_sum fun p _ =>
            Nat.mul_le_mul (card_artinSchreier_eq_le_two _) (card_artinSchreier_eq_le_two _)
      _ = 4 * #pairs := by simp [mul_comm]
      _ = 2 * (2 * #pairs) := by ring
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
        have := (hroot p₁.1).1 (by simp [IsRoot])
        simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at this
        exact this
      have hm2 : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 := by
        have := (hroot p₁.2).1 (by simp [IsRoot])
        simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at this
        exact this
      have hn1 : p₂.1 = p₁.1 ∨ p₂.1 = p₁.2 := by
        have := (hroot p₂.1).2 (by simp [IsRoot])
        simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at this
        exact this
      have hn2 : p₂.2 = p₁.1 ∨ p₂.2 = p₁.2 := by
        have := (hroot p₂.2).2 (by simp [IsRoot])
        simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at this
        exact this
      rcases hm1 with h1 | h1
      · rcases hn2 with h2' | h2'
        · exact Prod.ext h1 (by
            rcases hm2 with hm2 | hm2
            · have he : eF p₂.2 = eF p₂.1 := by rw [h2', h1]
              rw [hm2, eF.injective he]
            · exact hm2)
        · exact Prod.ext h1 h2'.symm
      · rcases hn1 with h2' | h2'
        · exact Prod.ext (by
            have : eF p₁.1 = eF p₂.2 := congrArg eF h1
            have : eF p₂.1 = eF p₁.1 := congrArg eF h2'
            have : eF p₂.1 = eF p₂.2 := le_antisymm hp₂ (by omega)
            rw [h1, (eF.injective this).symm]) (by
            rcases hm2 with hm2 | hm2
            · have : eF p₁.1 = eF p₂.2 := congrArg eF h1
              have : eF p₁.2 = eF p₂.1 := congrArg eF hm2
              have : eF p₂.1 = eF p₂.2 := le_antisymm hp₂ (by omega)
              rw [hm2, this |> eF.injective]
            · exact hm2)
        · have he1 : eF p₁.1 = eF p₁.2 := le_antisymm hp₁ (by
            have : eF p₂.1 = eF p₁.2 := congrArg eF h2'
            have : eF p₁.1 = eF p₂.2 := congrArg eF h1
            omega)
          have h12 : p₁.1 = p₁.2 := eF.injective he1
          have h21 : p₂.1 = p₂.2 := by rw [h2', ← h12, h1]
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
            exact ⟨le_of_lt hp, fun h => by rw [h] at hp; exact lt_irrefl _ hp⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => by
            simp only [gtP, leP, mem_filter, mem_univ, true_and] at hp ⊢
            exact ⟨(p.2, p.1), lt_of_le_of_ne hp.1 (fun h => hp.2 (eF.injective h)), rfl⟩)
      have hdiag : #(leP.filter fun p => p.1 = p.2) = q := by
        refine Finset.card_bij (fun p _ => p.1)
          (fun _ _ => mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => by
            simp only [leP, mem_filter, mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2)))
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
      obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hu2
      exact (hirr.isUnit_or_isUnit rfl).elim (not_isUnit_X_sub_C a) (not_isUnit_X_sub_C b)
    have hsub_i : irred2 ∪ split2 ⊆ (univ : Finset (F × F)).image monicQuad := by
      intro u hu
      rcases mem_union.1 hu with h1 | h2'
      · exact (mem_filter.1 h1).1
      · obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 h2'
        have hm : ((X - C a) * (X - C b)).Monic := (monic_X_sub_C a).mul (monic_X_sub_C b)
        have hd : ((X - C a) * (X - C b)).natDegree = 2 := by
          rw [natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),
            natDegree_X_sub_C, natDegree_X_sub_C]
        exact mem_image.2 ⟨_, mem_univ _, monicQuad_surj hm hd⟩
    have hcard_all : #((univ : Finset (F × F)).image monicQuad) = q * q := by
      rw [card_image_of_injective _ monicQuad_injective, card_univ, Fintype.card_prod]
    have hle_sum : #irred2 + #split2 ≤ q * q := by
      calc #irred2 + #split2 = #(irred2 ∪ split2) := (Finset.card_union_of_disjoint hdisj_i).symm
        _ ≤ #((univ : Finset (F × F)).image monicQuad) := card_le_card hsub_i
        _ = q * q := hcard_all
    have hqsub : q * (q - 1) + q * (q + 1) = 2 * (q * q) := by
      have h1 : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h2' : q * (q + 1) = q * q + q := by ring
      have hqle : q ≤ q * q := Nat.le_mul_self q
      omega
    omega
  let R2i : Finset (F[X] × F[X]) :=
    (irred2 ×ˢ linPolys).filter fun p => p.1 ∣ f + p.2 ^ 2 + p.2
  have hS2i_le : #R2i ≤ q * (q - 1) := by
    have hsum : #R2i = ∑ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + v ^ 2 + v) := by
      simp_rw [R2i, Finset.card_filter, Finset.sum_product]
    have hfiber : ∀ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + v ^ 2 + v) ≤ 2 := by
      intro u hu
      have hirr : Irreducible u := (mem_filter.1 hu).2
      have hdeg2 : u.natDegree = 2 := by
        obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hu).1
        exact monicQuad_natDegree p
      have hu_m : u.Monic := by
        obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hu).1
        exact monicQuad_monic p
      let : Fact (Irreducible u) := ⟨hirr⟩
      let K := AdjoinRoot u
      let φ : F[X] →+* K := AdjoinRoot.mk u
      have hker : ∀ p : F[X], u ∣ p ↔ φ p = 0 := fun p => by
        rw [AdjoinRoot.mk_eq_zero]
      let pK : K[X] := X ^ 2 + X + C (φ f)
      have hpK_ne : pK ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : K[X] => r.coeff 2) h0
        simp [pK, coeff_X_pow, coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)] at hc
      have hinj_lin : Set.InjOn φ (linPolys.filter fun v => u ∣ f + v ^ 2 + v) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have hd : u ∣ v₁ - v₂ := (hker _).2 (by rw [map_sub, heq, sub_self])
        have hv1_deg : v₁.natDegree ≤ 1 := by
          obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 (mem_filter.1 hv₁).1
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
            (by simp))
        have hv2_deg : v₂.natDegree ≤ 1 := by
          obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 (mem_filter.1 hv₂).1
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
            (by simp))
        by_contra hne
        have hlo := natDegree_le_of_dvd hd (sub_ne_zero.2 hne)
        have hhi := (natDegree_sub_le v₁ v₂).trans (max_le hv1_deg hv2_deg)
        omega
      have hsub_r : (linPolys.filter fun v => u ∣ f + v ^ 2 + v).image φ ⊆ pK.roots.toFinset := by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
        have hdvd := (mem_filter.1 hv).2
        have h0 : φ (f + v ^ 2 + v) = 0 := (hker _).1 hdvd
        rw [Multiset.mem_toFinset, mem_roots hpK_ne, IsRoot]
        simp only [pK, eval_add, eval_pow, eval_X, eval_C]
        simpa [map_add, map_pow, add_comm, add_left_comm, add_assoc] using h0
      calc #(linPolys.filter fun v => u ∣ f + v ^ 2 + v)
          = #((linPolys.filter fun v => u ∣ f + v ^ 2 + v).image φ) :=
            (card_image_of_injOn hinj_lin).symm
        _ ≤ pK.roots.toFinset.card := card_le_card hsub_r
        _ ≤ pK.roots.card := Multiset.toFinset_card_le _
        _ ≤ pK.natDegree := card_roots' pK
        _ ≤ 2 := (natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
    rw [hsum]
    calc ∑ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + v ^ 2 + v)
        ≤ ∑ _u ∈ irred2, 2 := Finset.sum_le_sum hfiber
      _ = 2 * #irred2 := by simp [mul_comm]
      _ ≤ q * (q - 1) := hirred2_le
  dsimp only [reducedRepSet]
  have h1 : #({((1 : F[X]), (0 : F[X]))} : Finset (F[X] × F[X])) ≤ 1 := by simp
  have h2' : #(S1.image (fun p => (X - C p.1, C p.2))) ≤ 2 * q := card_image_le.trans hS1_le
  have h3 : #(S2s.image (fun t => ((X - C t.1) * (X - C t.2.1),
      C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
      C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1)))) ≤ 2 * q * (q - 1) :=
    card_image_le.trans hS2s_le
  have h4 : #(S1.image (fun p => ((X - C p.1) ^ 2,
      C p.2 + C (f.derivative.eval p.1) * (X - C p.1)))) ≤ 2 * q :=
    card_image_le.trans hS1_le
  have hu_le : ∀ a b : Finset (F[X] × F[X]), #(a ∪ b) ≤ #a + #b := fun a b => card_union_le a b
  have htot : 1 + 2 * q + 2 * q * (q - 1) + 2 * q + q * (q - 1) ≤ 4 * q ^ 2 := by
    have hmul : 2 * q * (q - 1) + q * (q - 1) = 3 * q * (q - 1) := by ring
    have hmul2 : 3 * q * (q - 1) = 3 * q ^ 2 - 3 * q := by
      have := Nat.mul_sub_left_distrib (3 * q) q 1
      simpa [sq, mul_assoc] using this
    have hq_sq : q + 1 ≤ q ^ 2 := by
      have : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq2
      nlinarith
    have hq_le : 3 * q ≤ 3 * q ^ 2 := by nlinarith
    omega
  let R1 := S1.image (fun p => (X - C p.1, C p.2))
  let R2s := S2s.image (fun t => ((X - C t.1) * (X - C t.2.1),
      C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
      C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1)))
  let R2d := S1.image (fun p => ((X - C p.1) ^ 2,
      C p.2 + C (f.derivative.eval p.1) * (X - C p.1)))
  calc #({((1 : F[X]), (0 : F[X]))} ∪ R1 ∪ R2s ∪ R2d ∪ R2i)
      ≤ #({((1 : F[X]), (0 : F[X]))} ∪ R1 ∪ R2s ∪ R2d) + #R2i := hu_le _ _
    _ ≤ (#({((1 : F[X]), (0 : F[X]))} ∪ R1 ∪ R2s) + #R2d) + #R2i :=
        Nat.add_le_add_right (hu_le _ R2d) _
    _ ≤ ((#({((1 : F[X]), (0 : F[X]))} ∪ R1) + #R2s) + #R2d) + #R2i :=
        Nat.add_le_add_right (Nat.add_le_add_right (hu_le _ R2s) _) _
    _ ≤ ((#({((1 : F[X]), (0 : F[X]))}) + #R1) + #R2s) + #R2d + #R2i :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hu_le _ R1) _) _) _
    _ ≤ 1 + 2 * q + 2 * q * (q - 1) + 2 * q + q * (q - 1) := by
        have h2R : #R1 ≤ 2 * q := h2'
        have h3R : #R2s ≤ 2 * q * (q - 1) := h3
        have h4R : #R2d ≤ 2 * q := h4
        omega
    _ ≤ 4 * q ^ 2 := htot

private lemma mem_reducedRepSet [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    {u v : F[X]} (hu : u.Monic) (hle : u.natDegree ≤ 2) (hvm : v %ₘ u = v)
    (hdvd : u ∣ f + v ^ 2 + v) :
    (u, v) ∈ reducedRepSet f := by
  classical
  have hv_lt : u.natDegree = 0 ∨ v.natDegree < u.natDegree := by
    by_cases h0 : u.natDegree = 0
    · exact Or.inl h0
    · right
      have hlt := degree_modByMonic_lt v hu
      rw [hvm] at hlt
      by_cases hv0 : v = 0
      · rw [hv0, natDegree_zero]; omega
      · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hlt
        exact_mod_cast hlt
  have hdeg_cases : u.natDegree = 0 ∨ u.natDegree = 1 ∨ u.natDegree = 2 := by omega
  rcases hdeg_cases with hd0 | hd1 | hd2
  · have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hu hd0
    have hv0 : v = 0 := by rw [← hvm, hu1, modByMonic_one]
    simp [reducedRepSet, hu1, hv0]
  · -- Degree 1: `u = X - C r`, `v = C y`, `y² + y = f(r)`.
    let r : F := -u.coeff 0
    have hr : u = X - C r := by
      ext n
      match n with
      | 0 => simp [r]
      | 1 =>
        have hlc : u.coeff 1 = 1 := by have := hu.leadingCoeff; rwa [leadingCoeff, hd1] at this
        simp [coeff_X_one, hlc]
      | n + 2 =>
        simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n + 2),
          coeff_X_of_ne_one (by omega : n + 2 ≠ 1), coeff_C_succ]
    have hv0_deg : v.natDegree = 0 := by rcases hv_lt with h | h <;> omega
    let y : F := v.coeff 0
    have hy : v = C y := eq_C_of_natDegree_eq_zero hv0_deg
    have hpt : y ^ 2 + y = f.eval r := by
      have hroot : (f + v ^ 2 + v).eval r = 0 := dvd_iff_isRoot.1 (hr ▸ hdvd)
      simp only [eval_add, eval_pow, hy, eval_C] at hroot
      linear_combination hroot - f.eval r * h2
    have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + p.2 = f.eval p.1).image
        (fun p => (X - C p.1, C p.2)) :=
      mem_image.2 ⟨(r, y), by simp [hpt], Prod.ext hr.symm hy.symm⟩
    simp only [reducedRepSet, mem_union]; left; left; left; right; exact hmem
  · -- Degree 2.
    have hv_le1 : v.natDegree ≤ 1 := by rcases hv_lt with h | h <;> omega
    have hv_lin : v = C (v.coeff 1) * X + C (v.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        simp [coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < n + 2), coeff_C_succ]
    rcases monic_deg2_cases hu hd2 with hirr | ⟨r₁, r₂, hr⟩
    · -- Irreducible degree 2.
      have hmem : (u, v) ∈ ((((univ : Finset (F × F)).image monicQuad).filter Irreducible) ×ˢ
          ((univ : Finset (F × F)).image fun p => C p.1 * X + C p.2)).filter
          (fun p => p.1 ∣ f + p.2 ^ 2 + p.2) := by
        refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hdvd⟩
        · exact mem_filter.2 ⟨mem_image.2 ⟨(u.coeff 1, u.coeff 0), mem_univ _,
            monicQuad_surj hu hd2⟩, hirr⟩
        · exact mem_image.2 ⟨(v.coeff 1, v.coeff 0), mem_univ _, hv_lin.symm⟩
      simp only [reducedRepSet, mem_union]; right; exact hmem
    · by_cases heq : r₁ = r₂
      · -- Double root `u = (X - r₁)²`: differentiating `f + v² + v = u w` in char 2 gives `v' = f'(r₁)`!
        subst heq
        rw [← sq] at hr
        set y := v.eval r₁
        have hpt : y ^ 2 + y = f.eval r₁ := by
          have hd1 : X - C r₁ ∣ f + v ^ 2 + v :=
            dvd_trans (dvd_pow_self _ (by decide)) (hr ▸ hdvd)
          have h0 : (f + v ^ 2 + v).eval r₁ = 0 := dvd_iff_isRoot.1 hd1
          simp only [eval_add, eval_pow] at h0
          linear_combination h0 - f.eval r₁ * h2
        have hslope : v.coeff 1 = f.derivative.eval r₁ := by
          obtain ⟨w, hw⟩ := hdvd
          rw [hr] at hw
          have hder := congrArg (fun p : F[X] => p.derivative.eval r₁) hw
          have hv_der : v.derivative.eval r₁ = v.coeff 1 := by
            conv_lhs => rw [hv_lin]
            simp [derivative_add, derivative_mul, derivative_C, derivative_X]
          simp only [derivative_add, derivative_mul, derivative_pow, eval_add, eval_mul,
            eval_pow, eval_sub, eval_X, eval_C, sub_self, Nat.cast_ofNat, hv_der] at hder
          have hsum0 : f.derivative.eval r₁ + v.coeff 1 = 0 := by
            linear_combination hder - (v.eval r₁ * v.coeff 1) * h2
          linear_combination hsum0 - f.derivative.eval r₁ * h2
        have hv_eq : v = C y + C (f.derivative.eval r₁) * (X - C r₁) := by
          rw [← hslope]
          have : y = v.coeff 1 * r₁ + v.coeff 0 := by
            change v.eval r₁ = _; rw [hv_lin]; simp
          conv_lhs => rw [hv_lin]
          rw [this]; simp only [map_add, map_mul]; ring
        have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + p.2 = f.eval p.1).image
            (fun p => ((X - C p.1) ^ 2, C p.2 + C (f.derivative.eval p.1) * (X - C p.1))) :=
          mem_image.2 ⟨(r₁, y), by simp [hpt], Prod.ext hr.symm hv_eq.symm⟩
        simp only [reducedRepSet, mem_union]; left; right; exact hmem
      · -- Distinct roots `u = (X - r₁)(X - r₂)`: Lagrange interpolation.
        let eF := Fintype.equivFin F
        have hord : ∃ a b : F, eF a < eF b ∧ u = (X - C a) * (X - C b) := by
          rcases lt_or_gt_of_ne (fun h => heq (eF.injective h)) with h | h
          · exact ⟨r₁, r₂, h, hr⟩
          · exact ⟨r₂, r₁, h, by rw [hr, mul_comm]⟩
        obtain ⟨a, b, hab, hu_eq⟩ := hord
        have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
        set ya := v.eval a
        set yb := v.eval b
        have hya : ya ^ 2 + ya = f.eval a := by
          have hd1 : X - C a ∣ f + v ^ 2 + v :=
            dvd_trans (dvd_mul_right _ _) (hu_eq ▸ hdvd)
          have h0 : (f + v ^ 2 + v).eval a = 0 := dvd_iff_isRoot.1 hd1
          simp only [eval_add, eval_pow] at h0
          linear_combination h0 - f.eval a * h2
        have hyb : yb ^ 2 + yb = f.eval b := by
          have hd1 : X - C b ∣ f + v ^ 2 + v :=
            dvd_trans (dvd_mul_left _ _) (hu_eq ▸ hdvd)
          have h0 : (f + v ^ 2 + v).eval b = 0 := dvd_iff_isRoot.1 hd1
          simp only [eval_add, eval_pow] at h0
          linear_combination h0 - f.eval b * h2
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
            eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 + t.2.2.1 = f.eval t.1 ∧
            t.2.2.2 ^ 2 + t.2.2.2 = f.eval t.2.1).image
            (fun t => ((X - C t.1) * (X - C t.2.1),
              C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
              C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1))) :=
          mem_image.2 ⟨(a, b, ya, yb), by simp [hab, hya, hyb], Prod.ext hu_eq.symm hv_lag.symm⟩
        simp only [reducedRepSet, mem_union]; left; left; right; exact hmem

/-- **Finiteness and `4 q²` order bound for `ClassGroup (HypRing f)` (`char F = 2`):**
for every finite field `F` of characteristic `2` and every `f ∈ F[X]` of degree `5`
(no squarefree hypothesis needed!), `ClassGroup (HypRing f)` is finite of cardinality
`≤ 4 * |F| ^ 2`. -/
theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
    Finite (ClassGroup (HypRing f)) ∧ Nat.card (ClassGroup (HypRing f)) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  have : IsDomain (HypRing f) := isDomain_of_natDegree_five h2 hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
  let φ : reducedRepSet f → ClassGroup (HypRing f) := fun p =>
    if h : p.1.1 ≠ 0 then
      ClassGroup.mk0 ⟨mumfordIdeal p.1.1 p.1.2,
        mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero h)⟩
    else 1
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨u, v, hu, hle, hvm, hdvd, rfl⟩ := exists_reduced_mumford_rep h2 hf c
    refine ⟨⟨(u, v), mem_reducedRepSet h2 hu hle hvm hdvd⟩, ?_⟩
    simp only [φ, dite_eq_left hu.ne_zero]
  have hfin : Finite (ClassGroup (HypRing f)) := Finite.of_surjective φ hsurj
  have hle : Nat.card (ClassGroup (HypRing f)) ≤ 4 * (Fintype.card F) ^ 2 :=
    calc Nat.card (ClassGroup (HypRing f))
        ≤ Nat.card (reducedRepSet f) := Nat.card_le_card_of_surjective φ hsurj
      _ = #(reducedRepSet f) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ 4 * (Fintype.card F) ^ 2 := card_reducedRepSet_le f
  exact ⟨hfin, hle⟩

end ClassGroupBound

section UnconditionalFamilies

/-- Over any finite field `F` of characteristic `2` with `gcd(5, |F| - 1) = 1` (i.e., `𝔽_{2^m}`
with `4 ∤ m`), `x ↦ x⁵ + c` is a bijection and `y ↦ y² + y` is `2`-to-`1` onto its image, so
`2 * #{x ∈ F | ∃ y, y² + y = x⁵ + c} = |F|` for every `c ∈ F`. -/
lemma card_filter_artinSchreier_X_pow_five_add_C [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) (hcop : Nat.Coprime 5 (Fintype.card F - 1)) (c : F) :
    2 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x)
         #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x)) =
      Fintype.card F := by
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
      exact (mul_inv_eq_one₀ hy).1 h1
  have hbij : Function.Bijective (fun x : F => (X ^ 5 + C c).eval x) := by
    have : (fun x : F => (X ^ 5 + C c).eval x) = (fun y => y + c) ∘ (fun x : F => x ^ 5) := by
      ext x; simp
    rw [this]
    exact (Equiv.addRight c).bijective.comp hbij_pow
  let e := Equiv.ofBijective _ hbij
  have hcard_eq : #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x) =
      #(univ.filter fun z : F => ∃ y : F, y ^ 2 + y = z) := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have h := e.apply_symm_apply z
      change (X ^ 5 + C c).eval (e.symm z) = z at h
      rwa [h]
  suffices hmain : 2 * #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x) =
      Fintype.card F by
    convert hmain using 2
    congr 1; ext x; simp
  rw [hcard_eq]
  have hfib : ∀ z : F, #(univ.filter fun y : F => y ^ 2 + y = z) =
      if (∃ y : F, y ^ 2 + y = z) then 2 else 0 := by
    intro z
    by_cases h : ∃ y : F, y ^ 2 + y = z
    · rw [ite_eq_left h]
      obtain ⟨r, hr⟩ := h
      have hne : r ≠ r + 1 := fun heq => one_ne_zero (by linear_combination -heq)
      have hset : (univ.filter fun y : F => y ^ 2 + y = z) = {r, r + 1} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hy
          have hfac : (y - r) * (y - (r + 1)) = 0 := by
            linear_combination hy - hr - (y * r + y - r ^ 2 - r) * h2
          rcases mul_eq_zero.1 hfac with h1 | h2'
          · exact Or.inl (sub_eq_zero.1 h1)
          · exact Or.inr (sub_eq_zero.1 h2')
        · rintro (rfl | rfl)
          · exact hr
          · linear_combination hr + (r + 1) * h2
      rw [hset, Finset.card_pair hne]
    · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy; exact h ⟨y, hy⟩
  have hsum : ∑ z : F, #(univ.filter fun y : F => y ^ 2 + y = z) = Fintype.card F := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  simp_rw [hfib] at hsum
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    mul_comm] at hsum
  exact hsum

end UnconditionalFamilies

end HypRing

end HypRingDef

end

end SidonGenusTwoChar2

