module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Polynomial.Quotient
public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary

/-!
# Sidon sets in Jacobians of arbitrary smooth characteristic-2 genus-2 curves `y² + h(x) y = f(x)`

Generalises `SidonGenusTwoChar2.lean` (`h = 1`, supersingular) to **every** smooth genus-2
hyperelliptic curve `C : y² + h(x) y = f(x)` over a field `F` of characteristic `2`, where:

* `f.natDegree = 5`,
* `h ≠ 0` and `h.natDegree ≤ 2`,
* `IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)` (exact smoothness condition at the
  Weierstrass points `h(x) = 0`, requiring no `Squarefree h` hypothesis!).

This covers all three characteristic-2 genus-2 families — including ordinary curves with
nontrivial `2`-torsion (`h = X` of `2`-rank `1`, `h = X(X + 1)` of `2`-rank `2`, and irreducible
degree-2 `h`).

Because `deg(h a b) ≤ 2 + deg a + deg b < max(2 deg a, 5 + 2 deg b)` whenever `b ≠ 0`, the norm
`N(a + b Y) = a² + h a b + f b²` satisfies the same strict parity law as in `h = 1`:

1. **Integrality & Dedekind domain (`isIntegrallyClosed`, `isDedekindDomain`):**
   Strong induction on `deg d` in `dvd_of_dvd_mul_of_sq_dvd_norm` using `IsCoprime h (h'² f + f'²)`
   (differentiating `r² + h r s + f s²` in characteristic `2` kills `r²` and `s²`!).
2. **Mumford ideals (`pointIdeal_mul_conj`):**
   For every affine point `(x, y)` on `y² + h(x) y = f(x)`,
   `pointIdeal x y * pointIdeal x (y + h(x)) = (X - x)` — uniformly covering both ordinary points
   (`h(x) ≠ 0`) and ramified `2`-torsion points (`h(x) = 0`, where `y ≠ f'(x) / h'(x)` or
   `f'(x) ≠ 0`).
3. **Sidon set (`exists_isBabaiSosSidon_classGroup`):**
   Choosing one point `(x, y)` per `x ∈ F` with `∃ y, y² + h(x) y = f(x)` gives an exact Babai–Sós
   Sidon set `S ⊆ Additive (ClassGroup (HypRing h f))` of size
   `#{x ∈ F | ∃ y : F, y² + h(x) y = f(x)}`.
4. **Cantor reduction & `4 q²` order bound (`exists_reduced_mumford_rep`,
   `finite_and_natCard_classGroup_le`):**
   Every ideal class has a reduced Mumford representative `(u, v)` with `u` monic, `deg u ≤ 2`,
   `v %ₘ u = v`, and `u ∣ f + v² + h v`, yielding `Finite (ClassGroup (HypRing h f))` and
   `Nat.card (ClassGroup (HypRing h f)) ≤ 3 q² + q + 1 ≤ 4 q²`.
-/

@[expose] public section

open Polynomial Finset
open scoped nonZeroDivisors

namespace SidonGenusTwoChar2Gen

noncomputable section

section HypRingDef

variable {F : Type*} [Field F]

/-- Coordinate ring `F[X][Y] / (Y² + h(X) Y - f(X))` represented as `⟨a, b⟩ = a + b Y` with
`Y² = h Y + f`. -/
@[ext]
structure HypRing (h f : F[X]) where
  a : F[X]
  b : F[X]

namespace HypRing

variable {h f : F[X]}

lemma hext {x y : HypRing h f} (ha : x.a = y.a) (hb : x.b = y.b) : x = y :=
  HypRing.ext ha hb

instance : CommRing (HypRing h f) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := ⟨-x.a, -x.b⟩
  sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a + f * x.b * y.b, x.a * y.b + x.b * y.a + h * x.b * y.b⟩
  natCast n := ⟨(n : F[X]), 0⟩
  intCast n := ⟨(n : F[X]), 0⟩
  nsmul n x := ⟨n • x.a, n • x.b⟩
  zsmul n x := ⟨n • x.a, n • x.b⟩
  add_assoc x y z := HypRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := HypRing.ext (zero_add _) (zero_add _)
  add_zero x := HypRing.ext (add_zero _) (add_zero _)
  add_comm x y := HypRing.ext (add_comm _ _ ) (add_comm _ _)
  neg_add_cancel x := HypRing.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := HypRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := HypRing.ext
    (show (x.a * y.a + f * x.b * y.b) * z.a + f * (x.a * y.b + x.b * y.a + h * x.b * y.b) * z.b =
          x.a * (y.a * z.a + f * y.b * z.b) + f * x.b * (y.a * z.b + y.b * z.a + h * y.b * z.b) by ring)
    (show (x.a * y.a + f * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a + h * x.b * y.b) * z.a +
          h * (x.a * y.b + x.b * y.a + h * x.b * y.b) * z.b =
          x.a * (y.a * z.b + y.b * z.a + h * y.b * z.b) + x.b * (y.a * z.a + f * y.b * z.b) +
          h * x.b * (y.a * z.b + y.b * z.a + h * y.b * z.b) by ring)
  one_mul x := HypRing.ext
    (show 1 * x.a + f * 0 * x.b = x.a by ring)
    (show 1 * x.b + 0 * x.a + h * 0 * x.b = x.b by ring)
  mul_one x := HypRing.ext
    (show x.a * 1 + f * x.b * 0 = x.a by ring)
    (show x.a * 0 + x.b * 1 + h * x.b * 0 = x.b by ring)
  left_distrib x y z := HypRing.ext
    (show x.a * (y.a + z.a) + f * x.b * (y.b + z.b) =
          (x.a * y.a + f * x.b * y.b) + (x.a * z.a + f * x.b * z.b) by ring)
    (show x.a * (y.b + z.b) + x.b * (y.a + z.a) + h * x.b * (y.b + z.b) =
          (x.a * y.b + x.b * y.a + h * x.b * y.b) + (x.a * z.b + x.b * z.a + h * x.b * z.b) by ring)
  right_distrib x y z := HypRing.ext
    (show (x.a + y.a) * z.a + f * (x.b + y.b) * z.b =
          (x.a * z.a + f * x.b * z.b) + (y.a * z.a + f * y.b * z.b) by ring)
    (show (x.a + y.a) * z.b + (x.b + y.b) * z.a + h * (x.b + y.b) * z.b =
          (x.a * z.b + x.b * z.a + h * x.b * z.b) + (y.a * z.b + y.b * z.a + h * y.b * z.b) by ring)
  zero_mul x := HypRing.ext
    (show 0 * x.a + f * 0 * x.b = 0 by ring)
    (show 0 * x.b + 0 * x.a + h * 0 * x.b = 0 by ring)
  mul_zero x := HypRing.ext
    (show x.a * 0 + f * x.b * 0 = 0 by ring)
    (show x.a * 0 + x.b * 0 + h * x.b * 0 = 0 by ring)
  mul_comm x y := HypRing.ext
    (show x.a * y.a + f * x.b * y.b = y.a * x.a + f * y.b * x.b by ring)
    (show x.a * y.b + x.b * y.a + h * x.b * y.b = y.a * x.b + y.b * x.a + h * y.b * x.b by ring)
  natCast_zero := HypRing.ext (Nat.cast_zero) rfl
  natCast_succ n := HypRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := HypRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := HypRing.ext (Int.cast_negSucc n) neg_zero.symm
  nsmul_zero x := HypRing.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := HypRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := HypRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := HypRing.ext (SubNegMonoid.zsmul_succ' n x.a) (SubNegMonoid.zsmul_succ' n x.b)
  zsmul_neg' n x := HypRing.ext (SubNegMonoid.zsmul_neg' n x.a) (SubNegMonoid.zsmul_neg' n x.b)

@[simp] lemma zero_a : (0 : HypRing h f).a = 0 := rfl
@[simp] lemma zero_b : (0 : HypRing h f).b = 0 := rfl
@[simp] lemma one_a : (1 : HypRing h f).a = 1 := rfl
@[simp] lemma one_b : (1 : HypRing h f).b = 0 := rfl
@[simp] lemma add_a (x y : HypRing h f) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : HypRing h f) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : HypRing h f) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : HypRing h f) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : HypRing h f) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : HypRing h f) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : HypRing h f) : (x * y).a = x.a * y.a + f * x.b * y.b := rfl
@[simp] lemma mul_b (x y : HypRing h f) : (x * y).b = x.a * y.b + x.b * y.a + h * x.b * y.b := rfl

private lemma poly_two_eq_zero (h2 : (2 : F) = 0) : (2 : F[X]) = 0 := by
  have : (2 : F[X]) = C (2 : F) := (map_ofNat C 2).symm
  rw [this, h2, map_zero]

private lemma poly_add_self (h2 : (2 : F) = 0) (p : F[X]) : p + p = 0 := by
  rw [← two_mul, poly_two_eq_zero h2, zero_mul]

private lemma field_add_self (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

/-- The generator `Y = ⟨0, 1⟩`. -/
def Y (h f : F[X]) : HypRing h f := ⟨0, 1⟩

/-- The hyperelliptic involution `σ(a + b Y) = (a + h b) + b Y` (`Y ↦ Y + h`). -/
def conj (x : HypRing h f) : HypRing h f := ⟨x.a + h * x.b, x.b⟩

/-- The hyperelliptic involution as a ring homomorphism in characteristic `2`. -/
def conjHom (h f : F[X]) (h2 : (2 : F) = 0) : HypRing h f →+* HypRing h f where
  toFun := conj
  map_one' := hext (by simp [conj]) rfl
  map_mul' x y := hext
    (by
      change (x.a * y.a + f * x.b * y.b) + h * (x.a * y.b + x.b * y.a + h * x.b * y.b) =
        (x.a + h * x.b) * (y.a + h * y.b) + f * x.b * y.b
      ring)
    (by
      change x.a * y.b + x.b * y.a + h * x.b * y.b =
        (x.a + h * x.b) * y.b + x.b * (y.a + h * y.b) + h * x.b * y.b
      linear_combination -(h * x.b * y.b) * poly_two_eq_zero h2)
  map_zero' := hext (by simp [conj]) rfl
  map_add' x y := hext (by simp [conj]; ring) rfl

@[simp] lemma conj_conj (h2 : (2 : F) = 0) (x : HypRing h f) : x.conj.conj = x :=
  hext (by
    change x.a + h * x.b + h * x.b = x.a
    rw [add_assoc, poly_add_self h2, add_zero]) rfl

/-- The norm `N(a + b Y) = a² + h a b + f b² ∈ F[X]`. -/
def norm (x : HypRing h f) : F[X] := x.a ^ 2 + h * x.a * x.b + f * x.b ^ 2

@[simp] lemma norm_zero : (0 : HypRing h f).norm = 0 := by simp [norm]

@[simp] lemma norm_one : (1 : HypRing h f).norm = 1 := by simp [norm]

/-- The canonical embedding `F[X] →+* HypRing h f`. -/
def ofPoly (h f : F[X]) : F[X] →+* HypRing h f where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := hext (by simp) (by simp)
  map_zero' := rfl
  map_add' p q := hext rfl (add_zero 0).symm

instance : Algebra F[X] (HypRing h f) := (ofPoly h f).toAlgebra

@[simp] lemma ofPoly_a (p : F[X]) : (ofPoly h f p).a = p := rfl
@[simp] lemma ofPoly_b (p : F[X]) : (ofPoly h f p).b = 0 := rfl

lemma ofPoly_injective : Function.Injective (ofPoly h f) := fun _ _ e => congrArg HypRing.a e

lemma mul_conj (h2 : (2 : F) = 0) (x : HypRing h f) : x * x.conj = ⟨x.norm, 0⟩ :=
  hext (by simp [conj, norm]; ring) (by
    simp only [mul_b, conj]
    linear_combination (x.a * x.b + h * x.b ^ 2) * poly_two_eq_zero h2)

lemma add_conj (h2 : (2 : F) = 0) (x : HypRing h f) : x + x.conj = ⟨h * x.b, 0⟩ :=
  hext (by simp only [add_a, conj]; linear_combination x.a * poly_two_eq_zero h2)
    (by simp only [add_b, conj]; linear_combination x.b * poly_two_eq_zero h2)

lemma norm_mul (h2 : (2 : F) = 0) (x y : HypRing h f) : (x * y).norm = x.norm * y.norm := by
  have h1 : (⟨(x * y).norm, 0⟩ : HypRing h f) = (x * y) * (x * y).conj := ((x * y).mul_conj h2).symm
  have h2' : (x * y).conj = x.conj * y.conj := (conjHom h f h2).map_mul x y
  rw [h2', show (x * y) * (x.conj * y.conj) = (x * x.conj) * (y * y.conj) by ring,
    x.mul_conj h2, y.mul_conj h2] at h1
  simpa using congrArg HypRing.a h1

/-- **Degree parity law for `y² + h(x) y = f(x)` (`deg h ≤ 2`, `deg f = 5`):**
`deg(h a b) ≤ 2 + deg a + deg b < max(2 deg a, 5 + 2 deg b)` whenever `b ≠ 0`. -/
lemma norm_ne_zero_and_deg (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5) (hf0 : f ≠ 0)
    {x : HypRing h f} (hx : x ≠ 0) :
    x.norm ≠ 0 ∧
    (x.b = 0 → x.norm.natDegree = 2 * x.a.natDegree) ∧
    (x.b ≠ 0 → 5 ≤ x.norm.natDegree ∧
      (x.a ≠ 0 → x.norm.natDegree = max (2 * x.a.natDegree) (5 + 2 * x.b.natDegree))) := by
  by_cases hb : x.b = 0
  · have ha : x.a ≠ 0 := fun e => hx (hext e hb)
    have hn : x.norm = x.a ^ 2 := by simp [norm, hb]
    refine ⟨by rw [hn]; exact pow_ne_zero 2 ha, fun _ => by rw [hn, natDegree_pow],
      fun e => absurd hb e⟩
  · have hfb_ne : f * x.b ^ 2 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero 2 hb)
    have hfb_deg : (f * x.b ^ 2).natDegree = 5 + 2 * x.b.natDegree := by
      rw [natDegree_mul hf0 (pow_ne_zero 2 hb), hf, natDegree_pow]
    by_cases ha : x.a = 0
    · have hn : x.norm = f * x.b ^ 2 := by simp [norm, ha]
      refine ⟨by rw [hn]; exact hfb_ne, fun e => absurd e hb,
        fun _ => ⟨by rw [hn, hfb_deg]; omega, fun e => absurd ha e⟩⟩
    · have ha2_deg : (x.a ^ 2).natDegree = 2 * x.a.natDegree := natDegree_pow x.a 2
      have hhab_deg : (h * x.a * x.b).natDegree ≤ 2 + x.a.natDegree + x.b.natDegree := by
        calc (h * x.a * x.b).natDegree
            ≤ (h * x.a).natDegree + x.b.natDegree := natDegree_mul_le
          _ ≤ (h.natDegree + x.a.natDegree) + x.b.natDegree := Nat.add_le_add_right natDegree_mul_le _
          _ ≤ 2 + x.a.natDegree + x.b.natDegree := by omega
      by_cases hgt : 5 + 2 * x.b.natDegree < 2 * x.a.natDegree
      · have hrest_lt : (h * x.a * x.b + f * x.b ^ 2).natDegree < (x.a ^ 2).natDegree := by
          have h1 : (h * x.a * x.b + f * x.b ^ 2).natDegree ≤
              max (h * x.a * x.b).natDegree (f * x.b ^ 2).natDegree := natDegree_add_le _ _
          omega
        have hn : x.norm = x.a ^ 2 + (h * x.a * x.b + f * x.b ^ 2) := by simp [norm, add_assoc]
        have hdeg : x.norm.natDegree = 2 * x.a.natDegree := by
          rw [hn, natDegree_add_eq_left_of_natDegree_lt hrest_lt, ha2_deg]
        exact ⟨fun h0 => by rw [h0, natDegree_zero] at hdeg; omega,
          fun e => absurd e hb, fun _ => ⟨by omega, fun _ => by omega⟩⟩
      · have hrest_lt : (x.a ^ 2 + h * x.a * x.b).natDegree < (f * x.b ^ 2).natDegree := by
          have h1 : (x.a ^ 2 + h * x.a * x.b).natDegree ≤
              max (x.a ^ 2).natDegree (h * x.a * x.b).natDegree := natDegree_add_le _ _
          omega
        have hn : x.norm = f * x.b ^ 2 + (x.a ^ 2 + h * x.a * x.b) := by simp [norm]; ring
        have hdeg : x.norm.natDegree = 5 + 2 * x.b.natDegree := by
          rw [hn, natDegree_add_eq_left_of_natDegree_lt hrest_lt, hfb_deg]
        exact ⟨fun h0 => by rw [h0, natDegree_zero] at hdeg; omega,
          fun e => absurd e hb, fun _ => ⟨by omega, fun _ => by omega⟩⟩

lemma norm_eq_zero_iff (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5) (hf0 : f ≠ 0)
    {x : HypRing h f} : x.norm = 0 ↔ x = 0 :=
  ⟨fun h0 => by_contra fun hx => (norm_ne_zero_and_deg hh hf hf0 hx).1 h0,
   fun e => by rw [e, norm_zero]⟩

lemma isDomain_of_deg (h2 : (2 : F) = 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5) :
    IsDomain (HypRing h f) := by
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have : Nontrivial (HypRing h f) := ⟨⟨0, 1, fun e => zero_ne_one (congrArg HypRing.a e)⟩⟩
  have : NoZeroDivisors (HypRing h f) :=
    ⟨fun {x y} hxy => by
      have hnm : x.norm * y.norm = 0 := by rw [← norm_mul h2, hxy, norm_zero]
      exact (mul_eq_zero.1 hnm).imp (norm_eq_zero_iff hh hf hf0).1 (norm_eq_zero_iff hh hf hf0).1⟩
  exact NoZeroDivisors.to_isDomain _

lemma isUnit_iff_const (h2 : (2 : F) = 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hf0 : f ≠ 0) {x : HypRing h f} :
    IsUnit x ↔ x.b = 0 ∧ x.a.natDegree = 0 ∧ x.a ≠ 0 := by
  have : Nontrivial (HypRing h f) := ⟨⟨0, 1, fun e => zero_ne_one (congrArg HypRing.a e)⟩⟩
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : u.val.norm * u.inv.norm = 1 := by rw [← norm_mul h2, u.val_inv, norm_one]
    have hdeg0 : u.val.norm.natDegree = 0 := by
      have hn1 : u.val.norm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      have hn2 : u.inv.norm ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
      have hd := congrArg natDegree hmul
      rw [natDegree_mul hn1 hn2, natDegree_one] at hd; omega
    have hu_ne : u.val ≠ 0 := u.ne_zero
    have hb : u.val.b = 0 := by
      by_contra hbnz; have := (norm_ne_zero_and_deg hh hf hf0 hu_ne).2.2 hbnz; omega
    have ha_deg : u.val.a.natDegree = 0 := by
      have := (norm_ne_zero_and_deg hh hf hf0 hu_ne).2.1 hb; omega
    exact ⟨hb, ha_deg, fun h0 => hu_ne (hext h0 hb)⟩
  · rintro ⟨hb, hdeg, hne⟩
    have hc : x.a = C (x.a.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hcne : x.a.coeff 0 ≠ 0 := fun h0 => hne (by rw [hc, h0, map_zero])
    refine ⟨⟨x, ⟨C (x.a.coeff 0)⁻¹, 0⟩, ?_, ?_⟩, rfl⟩
    · refine hext ?_ (by rw [mul_b, hb, one_b]; ring)
      rw [mul_a, hb, mul_zero, add_zero]
      conv_lhs => arg 1; rw [hc]
      rw [← map_mul, mul_inv_cancel₀ hcne, map_one, one_a]
    · refine hext ?_ (by rw [mul_b, hb, one_b]; ring)
      rw [mul_a, hb, mul_zero, add_zero]
      conv_lhs => arg 2; rw [hc]
      rw [← map_mul, inv_mul_cancel₀ hcne, map_one, one_a]

lemma algebra_isIntegral (h2 : (2 : F) = 0) : Algebra.IsIntegral F[X] (HypRing h f) := by
  refine ⟨fun r => ⟨X ^ 2 + C (h * r.b) * X + C r.norm, by monicity!, ?_⟩⟩
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [sq]
  have hp2 := poly_two_eq_zero h2
  exact HypRing.ext
    (by
      change (r.a * r.a + f * r.b * r.b) + (h * r.b * r.a + f * 0 * r.b) + r.norm = 0
      simp only [norm]
      linear_combination (r.a ^ 2 + h * r.a * r.b + f * r.b ^ 2) * hp2)
    (by
      change (r.a * r.b + r.b * r.a + h * r.b * r.b) +
        (h * r.b * r.b + 0 * r.a + h * 0 * r.b) + 0 = 0
      linear_combination (r.a * r.b + h * r.b ^ 2) * hp2)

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
      · -- Subcase 1: `p ∣ s` implies `p ∣ r`; divide all three by `p` and induct.
        have hpr2 : p ∣ r ^ 2 := by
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
      · -- Subcase 2: `¬ p ∣ s` forces `p ∣ h` and `p ∣ h'² f + f'²`, contradicting `hsm`!
        exfalso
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
theorem isIntegrallyClosed (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    IsIntegrallyClosed (HypRing h f) := by
  classical
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have : Algebra.IsIntegral F[X] (HypRing h f) := algebra_isIntegral h2
  refine (isIntegrallyClosed_iff (FractionRing (HypRing h f))).2 ?_
  intro z hz
  let ι : HypRing h f →+* FractionRing (HypRing h f) :=
    algebraMap (HypRing h f) (FractionRing (HypRing h f))
  have hinj_ι : Function.Injective ι := IsFractionRing.injective (HypRing h f) _
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (HypRing h f)) z
  have hy_ne : (y : HypRing h f) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 y.2
  set d : F[X] := (y : HypRing h f).norm
  have hd_ne : d ≠ 0 := mt (norm_eq_zero_iff hh hf hf0).1 hy_ne
  set w : HypRing h f := x * (y : HypRing h f).conj
  have hzw : z * ι (ofPoly h f d) = ι w := by
    have hd_eq : ofPoly h f d = (y : HypRing h f) * (y : HypRing h f).conj :=
      ((y : HypRing h f).mul_conj h2).symm
    rw [hd_eq, map_mul, ← mul_assoc, hxy, ← map_mul]
  have hz_int : IsIntegral F[X] z := isIntegral_trans (R := F[X]) _ hz
  have hconj_nzd : nonZeroDivisors (HypRing h f) ≤
      Submonoid.comap (conjHom h f h2).toMonoidHom (nonZeroDivisors (HypRing h f)) := by
    intro r hr
    change conjHom h f h2 r ∈ nonZeroDivisors (HypRing h f)
    rw [mem_nonZeroDivisors_iff_ne_zero] at hr ⊢
    intro h0
    have := congrArg conj h0
    change conj (conj r) = conj 0 at this
    rw [conj_conj h2] at this
    exact hr (this.trans (HypRing.ext (by simp [conj]) rfl))
  let σ : FractionRing (HypRing h f) →+* FractionRing (HypRing h f) :=
    IsLocalization.map (FractionRing (HypRing h f)) (conjHom h f h2) hconj_nzd
  have hσ_map : ∀ r : HypRing h f, σ (ι r) = ι r.conj := fun r =>
    IsLocalization.map_eq hconj_nzd r
  have hσ_poly : ∀ q : F[X], σ (ι (ofPoly h f q)) = ι (ofPoly h f q) := fun q => by
    rw [hσ_map]; congr 1; exact hext (by simp [conj]) rfl
  have ⟨p, hpm, hpz⟩ := hz_int
  have hσz_int : IsIntegral F[X] (σ z) := by
    refine ⟨p, hpm, ?_⟩
    have hcomm : σ.comp (algebraMap F[X] (FractionRing (HypRing h f))) =
        algebraMap F[X] (FractionRing (HypRing h f)) :=
      RingHom.ext fun q => hσ_poly q
    calc eval₂ (algebraMap F[X] (FractionRing (HypRing h f))) (σ z) p
        = eval₂ (σ.comp (algebraMap F[X] (FractionRing (HypRing h f)))) (σ z) p := by rw [hcomm]
      _ = σ (eval₂ (algebraMap F[X] (FractionRing (HypRing h f))) z p) := (hom_eval₂ p _ σ z).symm
      _ = 0 := by rw [hpz, map_zero]
  let j : F[X] →+* FractionRing (HypRing h f) := ι.comp (ofPoly h f)
  let κ : FractionRing F[X] →+* FractionRing (HypRing h f) :=
    IsLocalization.lift (M := nonZeroDivisors F[X]) (g := j) (fun q => by
      have hne : j q ≠ 0 := fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.1 q.2 (ofPoly_injective (hinj_ι (by simpa [j] using h0)))
      exact isUnit_iff_ne_zero.2 hne)
  have hκ_poly : ∀ q : F[X], κ (algebraMap F[X] (FractionRing F[X]) q) = ι (ofPoly h f q) :=
    fun q => IsLocalization.lift_eq _ q
  have hκ_int : ∀ {s : FractionRing F[X]}, IsIntegral F[X] (κ s) →
      ∃ q : F[X], κ s = ι (ofPoly h f q) := by
    intro s hs
    obtain ⟨q, hqm, hq0⟩ := hs
    have hs_int : IsIntegral F[X] s := ⟨q, hqm, κ.injective (by
      rw [map_zero]
      have hcomm : κ.comp (algebraMap F[X] (FractionRing F[X])) =
          algebraMap F[X] (FractionRing (HypRing h f)) :=
        RingHom.ext fun r => hκ_poly r
      rw [hom_eval₂, hcomm]; exact hq0)⟩
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing F[X])).1 inferInstance hs_int
    exact ⟨r, by rw [← hr, hκ_poly]⟩
  have hd_ι_ne : ι (ofPoly h f d) ≠ 0 := fun h0 =>
    hd_ne (ofPoly_injective (hinj_ι (by simpa using h0)))
  have hσ_z : σ z * ι (ofPoly h f d) = ι w.conj := by
    have := congrArg σ hzw
    simpa [map_mul, hσ_poly, hσ_map] using this
  have hdK_ne : algebraMap F[X] (FractionRing F[X]) d ≠ 0 := fun h0 =>
    hd_ne (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa using h0))
  have hd2K_ne : algebraMap F[X] (FractionRing F[X]) (d ^ 2) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero 2 hdK_ne
  -- 1. `d ∣ h * w.b` from `z + σ z = h * w.b / d`.
  let sSum : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) (h * w.b) * (algebraMap F[X] (FractionRing F[X]) d)⁻¹
  have hsum_eq : z + σ z = κ sSum := by
    apply mul_right_cancel₀ hd_ι_ne
    rw [add_mul, hzw, hσ_z, ← map_add, ← hκ_poly d, ← map_mul]
    have hs : sSum * algebraMap F[X] (FractionRing F[X]) d =
        algebraMap F[X] (FractionRing F[X]) (h * w.b) := by
      dsimp only [sSum]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
    rw [hs, hκ_poly, w.add_conj h2]; rfl
  have hd_hb : d ∣ h * w.b := by
    have hsi : IsIntegral F[X] (κ sSum) := by rw [← hsum_eq]; exact IsIntegral.add hz_int hσz_int
    obtain ⟨r, hr⟩ := hκ_int hsi
    have hmul : ι (ofPoly h f (h * w.b)) = ι (ofPoly h f (r * d)) := by
      conv_rhs => rw [map_mul, map_mul, ← hr, ← hκ_poly d, ← map_mul]
      have hs : sSum * algebraMap F[X] (FractionRing F[X]) d =
          algebraMap F[X] (FractionRing F[X]) (h * w.b) := by
        dsimp only [sSum]; rw [mul_assoc, inv_mul_cancel₀ hdK_ne, mul_one]
      rw [hs, hκ_poly]
    exact ⟨r, by have := ofPoly_injective (hinj_ι hmul); linear_combination this⟩
  -- 2. `d ^ 2 ∣ w.norm` from `z * σ z = w.norm / d ^ 2`.
  let sProd : FractionRing F[X] :=
    algebraMap F[X] (FractionRing F[X]) w.norm * (algebraMap F[X] (FractionRing F[X]) (d ^ 2))⁻¹
  have hprod_eq : z * σ z = κ sProd := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd_ι_ne)
    calc z * σ z * (ι (ofPoly h f d)) ^ 2
        = (z * ι (ofPoly h f d)) * (σ z * ι (ofPoly h f d)) := by ring
      _ = ι (w * w.conj) := by rw [hzw, hσ_z, ← map_mul]
      _ = ι (ofPoly h f w.norm) := by rw [w.mul_conj h2]; rfl
      _ = κ sProd * (ι (ofPoly h f d)) ^ 2 := by
        rw [← map_pow, ← map_pow, ← hκ_poly (d ^ 2), ← map_mul]
        have hs : sProd * algebraMap F[X] (FractionRing F[X]) (d ^ 2) =
            algebraMap F[X] (FractionRing F[X]) w.norm := by
          dsimp only [sProd]; rw [mul_assoc, inv_mul_cancel₀ hd2K_ne, mul_one]
        rw [hs, hκ_poly]
  have hd2_n : d ^ 2 ∣ w.a ^ 2 + h * w.a * w.b + f * w.b ^ 2 := by
    have hpi : IsIntegral F[X] (κ sProd) := by rw [← hprod_eq]; exact IsIntegral.mul hz_int hσz_int
    obtain ⟨r, hr⟩ := hκ_int hpi
    have hmul : ι (ofPoly h f w.norm) = ι (ofPoly h f (r * d ^ 2)) := by
      conv_rhs => rw [map_mul, map_mul, ← hr, ← hκ_poly (d ^ 2), ← map_mul]
      have hs : sProd * algebraMap F[X] (FractionRing F[X]) (d ^ 2) =
          algebraMap F[X] (FractionRing F[X]) w.norm := by
        dsimp only [sProd]; rw [mul_assoc, inv_mul_cancel₀ hd2K_ne, mul_one]
      rw [hs, hκ_poly]
    exact ⟨r, by have := ofPoly_injective (hinj_ι hmul); simp only [norm] at this; linear_combination this⟩
  have _ := hh_ne
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := dvd_of_dvd_mul_of_sq_dvd_norm h2 hsm hd_ne hd_hb hd2_n
  refine ⟨⟨a₀, b₀⟩, ?_⟩
  apply mul_right_cancel₀ hd_ι_ne
  rw [hzw, ← map_mul]
  congr 1
  exact hext (by simp [ha₀, mul_comm]) (by simp [hb₀, mul_comm])

/-- `HypRing h f` is a Dedekind domain for every smooth characteristic-2 genus-2 curve
`y² + h(x) y = f(x)`. -/
theorem isDedekindDomain (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    IsDedekindDomain (HypRing h f) := by
  classical
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsIntegrallyClosed (HypRing h f) := isIntegrallyClosed h2 hh_ne hh hf hsm
  have : Algebra.IsIntegral F[X] (HypRing h f) := algebra_isIntegral h2
  have : Module.Finite F[X] (HypRing h f) := by
    refine ⟨⟨{1, Y h f}, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have : (⟨a, b⟩ : HypRing h f) = a • (1 : HypRing h f) + b • Y h f := by
      change (⟨a, b⟩ : HypRing h f) = ofPoly h f a * 1 + ofPoly h f b * Y h f
      exact hext (by simp [Y]) (by simp [Y])
    rw [this]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have : IsNoetherianRing (HypRing h f) := Algebra.FiniteType.isNoetherianRing F[X] _
  have : Ring.DimensionLEOne (HypRing h f) := Ring.DimensionLEOne.of_isIntegral F[X] _
  exact { }

/-- Mumford ideal `(u, Y + v)` in `HypRing h f`. -/
def mumfordIdeal (u v : F[X]) : Ideal (HypRing h f) :=
  Ideal.span {⟨u, 0⟩, ⟨v, 1⟩}

/-- Ideal `I_{(x, y)} = (X - x, Y + y)` attached to an affine point `(x, y)` on
`y² + h(x) y = f(x)`. -/
def pointIdeal (x y : F) : Ideal (HypRing h f) :=
  mumfordIdeal (X - C x) (C y)

lemma mumfordIdeal_ne_zero {u v : F[X]} (hu : u ≠ 0) :
    (mumfordIdeal u v : Ideal (HypRing h f)) ≠ 0 := by
  intro h0
  have hmem : (⟨u, 0⟩ : HypRing h f) ∈ (mumfordIdeal u v : Ideal (HypRing h f)) :=
    Ideal.subset_span (by simp)
  rw [h0] at hmem; change (⟨u, 0⟩ : HypRing h f) ∈ (⊥ : Ideal (HypRing h f)) at hmem
  rw [Ideal.mem_bot] at hmem; exact hu (congrArg HypRing.a hmem)

lemma pointIdeal_ne_zero (x y : F) : (pointIdeal x y : Ideal (HypRing h f)) ≠ 0 :=
  mumfordIdeal_ne_zero (X_sub_C_ne_zero x)

lemma mumfordIdeal_eq_of_dvd_sub {u v v' : F[X]} (hd : u ∣ v - v') :
    (mumfordIdeal u v : Ideal (HypRing h f)) = mumfordIdeal u v' := by
  obtain ⟨q, hq⟩ := hd
  refine le_antisymm ?_ ?_
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨v, 1⟩ : HypRing h f) = ⟨v', 1⟩ + ⟨q, 0⟩ * ⟨u, 0⟩ :=
        hext (by rw [add_a, mul_a, mul_zero, add_zero]; linear_combination hq) (by simp)
      rw [this]; exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : (⟨v', 1⟩ : HypRing h f) = ⟨v, 1⟩ + ⟨-q, 0⟩ * ⟨u, 0⟩ :=
        hext (by rw [add_a, mul_a, mul_zero, add_zero]; linear_combination -hq) (by simp)
      rw [this]; exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

lemma mumfordIdeal_map_conjHom (h2 : (2 : F) = 0) (p q : F[X]) :
    (mumfordIdeal p q : Ideal (HypRing h f)).map (conjHom h f h2) = mumfordIdeal p (q + h) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · have : conjHom h f h2 ⟨p, 0⟩ = ⟨p, 0⟩ := hext (by simp [conjHom, conj]) rfl
      change conjHom h f h2 ⟨p, 0⟩ ∈ mumfordIdeal p (q + h)
      rw [this]; exact Ideal.subset_span (by simp)
    · have : conjHom h f h2 ⟨q, 1⟩ = ⟨q + h, 1⟩ := hext (by simp [conjHom, conj]) rfl
      change conjHom h f h2 ⟨q, 1⟩ ∈ mumfordIdeal p (q + h)
      rw [this]; exact Ideal.subset_span (by simp)
  · rw [mumfordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · have hm : conjHom h f h2 ⟨p, 0⟩ ∈ (mumfordIdeal p q).map (conjHom h f h2) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      have : conjHom h f h2 ⟨p, 0⟩ = ⟨p, 0⟩ := hext (by simp [conjHom, conj]) rfl
      rwa [this] at hm
    · have hm : conjHom h f h2 ⟨q, 1⟩ ∈ (mumfordIdeal p q).map (conjHom h f h2) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
      have : conjHom h f h2 ⟨q, 1⟩ = ⟨q + h, 1⟩ := hext (by simp [conjHom, conj]) rfl
      rwa [this] at hm

lemma pointIdeal_map_conjHom (h2 : (2 : F) = 0) (x y : F) :
    (pointIdeal x y : Ideal (HypRing h f)).map (conjHom h f h2) =
      pointIdeal x (y + h.eval x) := by
  rw [pointIdeal, pointIdeal, mumfordIdeal_map_conjHom]
  refine mumfordIdeal_eq_of_dvd_sub ?_
  rw [show C y + h - C (y + h.eval x) = h - C (h.eval x) by simp [map_add],
    dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]

/-- **`I_{(x, y)} * I_{(x, y + h(x))} = (X - x)`** for every affine point `(x, y)` on a smooth
characteristic-2 genus-2 curve `y² + h(x) y = f(x)` (covering both `h(x) ≠ 0` and ramified
`2`-torsion points `h(x) = 0`). -/
lemma pointIdeal_mul_conj (h2 : (2 : F) = 0)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {x y : F} (hpt : y ^ 2 + h.eval x * y = f.eval x) :
    (pointIdeal x y : Ideal (HypRing h f)) * pointIdeal x (y + h.eval x) =
      Ideal.span {⟨X - C x, 0⟩} := by
  have hp2 := poly_two_eq_zero h2
  have hmem_v : (⟨C y + h, 1⟩ : HypRing h f) ∈ pointIdeal x (y + h.eval x) := by
    have heq := mumfordIdeal_eq_of_dvd_sub (f := f) (h := h) (u := X - C x)
      (v := C y + h) (v' := C (y + h.eval x)) (by
        rw [show C y + h - C (y + h.eval x) = h - C (h.eval x) by simp [map_add],
          dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self])
    change _ ∈ mumfordIdeal (X - C x) (C (y + h.eval x))
    rw [← heq]; exact Ideal.subset_span (by simp)
  have hdvd : X - C x ∣ f + C y ^ 2 + h * C y := by
    rw [dvd_iff_isRoot, IsRoot, eval_add, eval_add, eval_pow, eval_mul, eval_C, ← hpt]
    linear_combination (y ^ 2 + h.eval x * y) * h2
  obtain ⟨q, hq⟩ := hdvd
  have hrel : (⟨C y, 1⟩ : HypRing h f) * ⟨C y + h, 1⟩ = ⟨X - C x, 0⟩ * ⟨q, 0⟩ :=
    hext (by simp only [mul_a, mul_one, mul_zero, add_zero]; linear_combination hq)
      (by simp only [mul_b, mul_one, mul_zero, add_zero]; linear_combination (C y + h) * hp2)
  refine le_antisymm ?_ ?_
  · have hEq : (pointIdeal x (y + h.eval x) : Ideal (HypRing h f)) =
        mumfordIdeal (X - C x) (C y + h) :=
      mumfordIdeal_eq_of_dvd_sub (by
        rw [show C (y + h.eval x) - (C y + h) = -(h - C (h.eval x)) by simp [map_add],
          dvd_neg, dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self])
    rw [pointIdeal, hEq, mumfordIdeal, mumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z hz
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨X - C x, 0⟩, rfl⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨C y + h, 1⟩, hext (by simp) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨C y, 1⟩, hext (by simp [mul_comm]) (by simp)⟩
    · exact Ideal.mem_span_singleton.2 ⟨⟨q, 0⟩, hrel⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (⟨C y, 1⟩ : HypRing h f) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have hX1 : (⟨X - C x, 0⟩ : HypRing h f) ∈ pointIdeal x y := Ideal.subset_span (by simp)
    have hX2 : (⟨X - C x, 0⟩ : HypRing h f) ∈ pointIdeal x (y + h.eval x) :=
      Ideal.subset_span (by simp)
    by_cases hhx : h.eval x = 0
    · -- Ramified 2-torsion point `h(x) = 0`: `q.eval x ≠ 0` (else `h'(x)² f(x) + f'(x)² = 0`)!
      have hqx : q.eval x ≠ 0 := by
        intro hq0
        have hder := congrArg (fun p : F[X] => p.derivative.eval x) hq
        simp only [derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_X,
          derivative_sub, eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_self,
          Nat.cast_ofNat, mul_zero, zero_mul, add_zero, hq0] at hder
        have hf0 : f.derivative.eval x + h.derivative.eval x * y = 0 := hder
        have hsq : h.derivative.eval x ^ 2 * f.eval x + f.derivative.eval x ^ 2 = 0 := by
          have hy2 : y ^ 2 = f.eval x := by rw [hhx, zero_mul, add_zero] at hpt; exact hpt
          rw [← hy2]
          linear_combination (h.derivative.eval x * y - f.derivative.eval x) * hf0 +
            f.derivative.eval x ^ 2 * h2
        obtain ⟨u, v, huv⟩ := hsm
        have hev := congrArg (eval x) huv
        simp only [eval_add, eval_mul, eval_pow, eval_one, hhx, hsq, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      obtain ⟨s, t, hst⟩ :=
        (irreducible_X_sub_C x).coprime_iff_not_dvd.2 (fun hd => hqx (dvd_iff_isRoot.1 hd))
      have hXsq : (⟨X - C x, 0⟩ * ⟨X - C x, 0⟩ : HypRing h f) ∈
          pointIdeal x y * pointIdeal x (y + h.eval x) := Ideal.mul_mem_mul hX1 hX2
      have hXq : (⟨X - C x, 0⟩ * ⟨q, 0⟩ : HypRing h f) ∈
          pointIdeal x y * pointIdeal x (y + h.eval x) := by
        rw [← hrel]; exact Ideal.mul_mem_mul h1 hmem_v
      have hsum := Ideal.add_mem _ (Ideal.mul_mem_left _ ⟨s, 0⟩ hXsq)
        (Ideal.mul_mem_left _ ⟨t, 0⟩ hXq)
      have heq : (⟨s, 0⟩ : HypRing h f) * (⟨X - C x, 0⟩ * ⟨X - C x, 0⟩) +
          ⟨t, 0⟩ * (⟨X - C x, 0⟩ * ⟨q, 0⟩) = ⟨X - C x, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_a, mul_a, mul_a]
          simp only [mul_zero, add_zero, zero_mul]
          calc s * ((X - C x) * (X - C x)) + t * ((X - C x) * q)
              = (X - C x) * (s * (X - C x) + t * q) := by ring
            _ = (X - C x) * 1 := by rw [hst]
            _ = X - C x := mul_one _) (by simp)
      rwa [heq] at hsum
    · -- Ordinary point `h(x) ≠ 0`: `(X - x) * (Y + y + h(x)) + (Y + y) * (X - x) = h(x) * (X - x)`.
      have h2' : (⟨C (y + h.eval x), 1⟩ : HypRing h f) ∈ pointIdeal x (y + h.eval x) :=
        Ideal.subset_span (by simp)
      have hm1 := Ideal.mul_mem_mul hX1 h2'
      have hm2 := Ideal.mul_mem_mul h1 hX2
      have hadd := Ideal.mul_mem_left _ (⟨C (h.eval x)⁻¹, 0⟩ : HypRing h f) (Ideal.add_mem _ hm1 hm2)
      have heq : (⟨C (h.eval x)⁻¹, 0⟩ : HypRing h f) *
          (⟨X - C x, 0⟩ * ⟨C (y + h.eval x), 1⟩ + ⟨C y, 1⟩ * ⟨X - C x, 0⟩) = ⟨X - C x, 0⟩ :=
        hext (by
          simp only [mul_a, add_a, mul_zero, zero_mul, add_zero, map_add]
          have : C (h.eval x)⁻¹ * ((X - C x) * (C y + C (h.eval x)) + C y * (X - C x)) =
              (X - C x) * (C (h.eval x)⁻¹ * C (h.eval x)) := by
            linear_combination C (h.eval x)⁻¹ * (X - C x) * C y * hp2
          rw [this, ← map_mul, inv_mul_cancel₀ hhx, map_one, mul_one])
          (by
          simp only [mul_b, add_b, mul_zero, zero_mul, add_zero]
          linear_combination C (h.eval x)⁻¹ * (X - C x) * hp2)
      rwa [heq] at hadd

/-- **Master Sidon theorem in `Additive (ClassGroup (HypRing h f))`:** for any finite field `F`
of characteristic `2` and any smooth genus-2 curve `y² + h(x) y = f(x)` (`h ≠ 0`, `deg h ≤ 2`,
`deg f = 5`, `IsCoprime h (h'² f + f'²)`), choosing one point `(x, y)` per `x ∈ F` with
`∃ y, y² + h(x) y = f(x)` yields an exact Babai–Sós Sidon set of size
`#{x ∈ F | ∃ y : F, y² + h(x) y = f(x)}`. -/
theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    ∃ S : Finset (Additive (ClassGroup (HypRing h f))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)) := by
  classical
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  set T := univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x
  let yOf : T → F := fun x => (mem_filter.1 x.2).2.choose
  have hyOf : ∀ x : T, (yOf x) ^ 2 + h.eval x.1 * yOf x = f.eval x.1 := fun x =>
    (mem_filter.1 x.2).2.choose_spec
  let I : T → (Ideal (HypRing h f))⁰ := fun x =>
    ⟨pointIdeal x.1 (yOf x), mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (yOf x))⟩
  let J : T → (Ideal (HypRing h f))⁰ := fun x =>
    ⟨pointIdeal x.1 (yOf x + h.eval x.1),
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x.1 (yOf x + h.eval x.1))⟩
  have hIJ : ∀ x : T, (I x : Ideal (HypRing h f)) * (J x : Ideal (HypRing h f)) =
      Ideal.span {⟨X - C x.1, 0⟩} := fun x =>
    pointIdeal_mul_conj h2 hsm (hyOf x)
  have hmk_inv : ∀ x : T, ClassGroup.mk0 (J x) = (ClassGroup.mk0 (I x))⁻¹ := fun x => by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨X - C x.1, 0⟩, hIJ x⟩
  let emb : T → Additive (ClassGroup (HypRing h f)) := fun x => Additive.ofMul (ClassGroup.mk0 (I x))
  have hconj_I : ∀ x : T,
      (I x : Ideal (HypRing h f)).map (conjHom h f h2) = (J x : Ideal (HypRing h f)) :=
    fun x => pointIdeal_map_conjHom h2 x.1 (yOf x)
  have hconj_J : ∀ x : T,
      (J x : Ideal (HypRing h f)).map (conjHom h f h2) = (I x : Ideal (HypRing h f)) := fun x => by
    have := pointIdeal_map_conjHom (h := h) (f := f) h2 x.1 (yOf x + h.eval x.1)
    have h1 : yOf x + h.eval x.1 + h.eval x.1 = yOf x := by
      rw [add_assoc, field_add_self h2, add_zero]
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
    let K : Ideal (HypRing h f) := (I x₁ * I x₂ * J x₃ * J x₄ : (Ideal (HypRing h f))⁰)
    have hK_eq : K = Ideal.span {w} := hw
    have hKconj : K.map (conjHom h f h2) = Ideal.span {w.conj} := by
      rw [hK_eq, Ideal.map_span, Set.image_singleton]; rfl
    have hmulK : K * K.map (conjHom h f h2) = Ideal.span {⟨w.norm, 0⟩} := by
      rw [hKconj, hK_eq, Ideal.span_mul_span, Set.singleton_mul_singleton, w.mul_conj h2]
    have hmulK_lhs : K * K.map (conjHom h f h2) =
        Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1), 0⟩} := by
      have hKm : K.map (conjHom h f h2) =
          (J x₁ : Ideal (HypRing h f)) * (J x₂ : Ideal (HypRing h f)) *
          (I x₃ : Ideal (HypRing h f)) * (I x₄ : Ideal (HypRing h f)) := by
        simp only [K, Submonoid.coe_mul, Ideal.map_mul, hconj_I, hconj_J]
      rw [hKm]
      calc ((I x₁ : Ideal (HypRing h f)) * (I x₂ : Ideal (HypRing h f)) *
              (J x₃ : Ideal (HypRing h f)) * (J x₄ : Ideal (HypRing h f))) *
            ((J x₁ : Ideal (HypRing h f)) * (J x₂ : Ideal (HypRing h f)) *
              (I x₃ : Ideal (HypRing h f)) * (I x₄ : Ideal (HypRing h f)))
          = ((I x₁ : Ideal (HypRing h f)) * (J x₁ : Ideal (HypRing h f))) *
            ((I x₂ : Ideal (HypRing h f)) * (J x₂ : Ideal (HypRing h f))) *
            ((I x₃ : Ideal (HypRing h f)) * (J x₃ : Ideal (HypRing h f))) *
            ((I x₄ : Ideal (HypRing h f)) * (J x₄ : Ideal (HypRing h f))) := by ring
        _ = Ideal.span {⟨X - C x₁.1, 0⟩} * Ideal.span {⟨X - C x₂.1, 0⟩} *
            Ideal.span {⟨X - C x₃.1, 0⟩} * Ideal.span {⟨X - C x₄.1, 0⟩} := by
              rw [hIJ, hIJ, hIJ, hIJ]
        _ = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1), 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact hext (by simp) (by simp)
    set P : F[X] := (X - C x₁.1) * (X - C x₂.1) * (X - C x₃.1) * (X - C x₄.1)
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmulK.symm.trans hmulK_lhs)).symm
    have hu_const := (isUnit_iff_const h2 hh hf hf0).1 u.isUnit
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
      by_contra hb; have := (norm_ne_zero_and_deg hh hf hf0 hw_ne).2.2 hb; omega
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
    let K : Ideal (HypRing h f) := (I x₁ * J x₂ : (Ideal (HypRing h f))⁰)
    have hKconj : K.map (conjHom h f h2) = Ideal.span {w.conj} := by
      rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
    have hmulK : K * K.map (conjHom h f h2) = Ideal.span {⟨w.norm, 0⟩} := by
      rw [hKconj, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
        w.mul_conj h2]
    have hmulK_lhs : K * K.map (conjHom h f h2) = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1), 0⟩} := by
      have hKm : K.map (conjHom h f h2) = (J x₁ : Ideal (HypRing h f)) * (I x₂ : Ideal (HypRing h f)) := by
        simp only [K, Submonoid.coe_mul, Ideal.map_mul, hconj_I, hconj_J]
      rw [hKm]
      calc ((I x₁ : Ideal (HypRing h f)) * (J x₂ : Ideal (HypRing h f))) *
            ((J x₁ : Ideal (HypRing h f)) * (I x₂ : Ideal (HypRing h f)))
          = ((I x₁ : Ideal (HypRing h f)) * (J x₁ : Ideal (HypRing h f))) *
            ((I x₂ : Ideal (HypRing h f)) * (J x₂ : Ideal (HypRing h f))) := by ring
        _ = Ideal.span {⟨X - C x₁.1, 0⟩} * Ideal.span {⟨X - C x₂.1, 0⟩} := by rw [hIJ, hIJ]
        _ = Ideal.span {⟨(X - C x₁.1) * (X - C x₂.1), 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact hext (by simp) (by simp)
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmulK.symm.trans hmulK_lhs)).symm
    have hu_const := (isUnit_iff_const h2 hh hf hf0).1 u.isUnit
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
      by_contra hb; have := (norm_ne_zero_and_deg hh hf hf0 hw_ne).2.2 hb; omega
    have hsq_eq : w.a ^ 2 = (X - C x₁.1) * (X - C x₂.1) * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun e => hne (Subtype.ext e)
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
  let S : Finset (Additive (ClassGroup (HypRing h f))) := (univ : Finset T).image emb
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

/-! ## Cantor reduction and the `4 q²` order bound -/

/-- Cantor reduction identity for `y² + h(x) y = f(x)` (`char F = 2`):
if `f + v² + h v = u * w` and `w₀` is associate to `w`, then
`(⟨v + h, 1⟩) * mumfordIdeal u v = (⟨u, 0⟩) * mumfordIdeal w₀ (v + h)`. -/
lemma span_mul_mumfordIdeal_eq (h2 : (2 : F) = 0) {u v w w₀ : F[X]}
    (hw : f + v ^ 2 + h * v = u * w) (hassoc : Associated w w₀) :
    Ideal.span {(⟨v + h, 1⟩ : HypRing h f)} * mumfordIdeal u v =
      Ideal.span {(⟨u, 0⟩ : HypRing h f)} * mumfordIdeal w₀ (v + h) := by
  have hp2 := poly_two_eq_zero h2
  have hrel : (⟨v + h, 1⟩ : HypRing h f) * ⟨v, 1⟩ = ⟨u, 0⟩ * ⟨w, 0⟩ :=
    hext (by simp only [mul_a, mul_one, mul_zero, add_zero]; linear_combination hw)
      (by simp only [mul_b, mul_one, mul_zero, add_zero]; linear_combination (v + h) * hp2)
  have hspan_w : Ideal.span {(⟨w, 0⟩ : HypRing h f)} = Ideal.span {⟨w₀, 0⟩} := by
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
  have h1 : Ideal.span {(⟨v + h, 1⟩ : HypRing h f)} * mumfordIdeal u v =
      Ideal.span {⟨u, 0⟩ * ⟨v + h, 1⟩, ⟨u, 0⟩ * ⟨w, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
      · left; exact hext (by simp [mul_comm]) (by simp)
      · right; exact hrel
    · rintro (rfl | rfl)
      · exact ⟨⟨v + h, 1⟩, rfl, ⟨u, 0⟩, Or.inl rfl, hext (by simp [mul_comm]) (by simp)⟩
      · exact ⟨⟨v + h, 1⟩, rfl, ⟨v, 1⟩, Or.inr rfl, hrel⟩
  have h2' : Ideal.span {(⟨u, 0⟩ : HypRing h f)} * mumfordIdeal w₀ (v + h) =
      Ideal.span {⟨u, 0⟩ * ⟨v + h, 1⟩, ⟨u, 0⟩ * ⟨w₀, 0⟩} := by
    rw [mumfordIdeal, Ideal.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
      · right; rfl
      · left; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨u, 0⟩, rfl, ⟨v + h, 1⟩, Or.inr rfl, rfl⟩
      · exact ⟨⟨u, 0⟩, rfl, ⟨w₀, 0⟩, Or.inl rfl, rfl⟩
  rw [h1, h2']
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w, 0⟩ : HypRing h f) ∈ Ideal.span {⟨w₀, 0⟩} := by
        rw [← hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      rw [show (⟨u, 0⟩ : HypRing h f) * ⟨w, 0⟩ = r * (⟨u, 0⟩ * ⟨w₀, 0⟩) by rw [hr]; ring]
      exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have hm : (⟨w₀, 0⟩ : HypRing h f) ∈ Ideal.span {⟨w, 0⟩} := by
        rw [hspan_w]; exact Ideal.subset_span rfl
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hm
      rw [show (⟨u, 0⟩ : HypRing h f) * ⟨w₀, 0⟩ = r * (⟨u, 0⟩ * ⟨w, 0⟩) by rw [hr]; ring]
      exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))

lemma exists_mumford_rep (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    ∀ (I : (Ideal (HypRing h f))⁰),
      ∃ (u v : F[X]) (hu : u.Monic),
        v %ₘ u = v ∧ u ∣ f + v ^ 2 + h * v ∧
        ClassGroup.mk0 I =
          ClassGroup.mk0 ⟨mumfordIdeal u v,
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hp2 := poly_two_eq_zero h2
  intro I
  have hIne : (I : Ideal (HypRing h f)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 I.2
  let J₁ : Ideal F[X] :=
    { carrier := {b : F[X] | ∃ a : F[X], (⟨a, b⟩ : HypRing h f) ∈ (I : Ideal (HypRing h f))}
      add_mem' := fun ⟨a₁, h1⟩ ⟨a₂, h2'⟩ => ⟨a₁ + a₂, Ideal.add_mem _ h1 h2'⟩
      zero_mem' := ⟨0, Ideal.zero_mem _⟩
      smul_mem' := fun r _ ⟨a, ha⟩ =>
        ⟨r * a, by
          have := Ideal.mul_mem_left _ (⟨r, 0⟩ : HypRing h f) ha
          convert this using 1; exact hext (by simp) (by simp)⟩ }
  have hJ1_ne : J₁ ≠ 0 := by
    intro h0
    have hex : ∃ z : HypRing h f, z ∈ (I : Ideal (HypRing h f)) ∧ z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hIne (le_antisymm (fun z hz => by
        change z ∈ (⊥ : Ideal (HypRing h f))
        rw [Ideal.mem_bot]; exact hall z hz) bot_le)
    obtain ⟨z, hzI, hz0⟩ := hex
    by_cases hb : z.b = 0
    · have ha : z.a ≠ 0 := fun e => hz0 (hext e hb)
      have hYz : (⟨0, 1⟩ : HypRing h f) * z ∈ (I : Ideal (HypRing h f)) :=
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
  have hg_dvd_b : ∀ z ∈ (I : Ideal (HypRing h f)), g ∣ z.b := fun z hz =>
    Ideal.mem_span_singleton.1 (by rw [← hg_span]; exact ⟨z.a, hz⟩)
  have hg_dvd_a : ∀ z ∈ (I : Ideal (HypRing h f)), g ∣ z.a := fun z hz => by
    have hYz : (⟨0, 1⟩ : HypRing h f) * z ∈ (I : Ideal (HypRing h f)) := Ideal.mul_mem_left _ _ hz
    have hmem : z.a + h * z.b ∈ J₁ := ⟨f * z.b, by
      convert hYz using 1; exact hext (by simp) (by simp)⟩
    have h1 : g ∣ z.a + h * z.b := Ideal.mem_span_singleton.1 (by rw [← hg_span]; exact hmem)
    have h2' : g ∣ h * z.b := dvd_mul_of_dvd_right (hg_dvd_b z hz) h
    simpa using dvd_sub h1 h2'
  let I' : Ideal (HypRing h f) :=
    { carrier := {z : HypRing h f | (⟨g, 0⟩ : HypRing h f) * z ∈ (I : Ideal (HypRing h f))}
      add_mem' := fun {x y} h1 h2' => by
        change (⟨g, 0⟩ : HypRing h f) * (x + y) ∈ (I : Ideal (HypRing h f))
        rw [mul_add]; exact Ideal.add_mem _ h1 h2'
      zero_mem' := by
        change (⟨g, 0⟩ : HypRing h f) * 0 ∈ (I : Ideal (HypRing h f))
        rw [mul_zero]; exact Ideal.zero_mem _
      smul_mem' := fun r z hz => by
        change (⟨g, 0⟩ : HypRing h f) * (r * z) ∈ (I : Ideal (HypRing h f))
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ r hz }
  have hI_eq : (I : Ideal (HypRing h f)) = Ideal.span {⟨g, 0⟩} * I' := by
    refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨a₀, ha₀⟩ := hg_dvd_a z hz
      obtain ⟨b₀, hb₀⟩ := hg_dvd_b z hz
      have hmul : (⟨g, 0⟩ : HypRing h f) * ⟨a₀, b₀⟩ = z := hext (by simp [ha₀]) (by simp [hb₀])
      have hmem : (⟨a₀, b₀⟩ : HypRing h f) ∈ I' := by
        change (⟨g, 0⟩ : HypRing h f) * ⟨a₀, b₀⟩ ∈ (I : Ideal (HypRing h f)); rwa [hmul]
      rw [← hmul]; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
      rw [show (⟨g, 0⟩ : HypRing h f) * r * y = r * ((⟨g, 0⟩ : HypRing h f) * y) by ring]
      exact Ideal.mul_mem_left _ r hy
  have hI'_ne : I' ≠ 0 := fun h0 => hIne (by rw [hI_eq, h0, mul_zero])
  have hclass_eq : ClassGroup.mk0 I =
      ClassGroup.mk0 ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := by
    let gI : (Ideal (HypRing h f))⁰ :=
      ⟨Ideal.span {⟨g, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
        have hm : (⟨g, 0⟩ : HypRing h f) ∈ Ideal.span {(⟨g, 0⟩ : HypRing h f)} :=
          Ideal.subset_span rfl
        rw [h0] at hm; change (⟨g, 0⟩ : HypRing h f) ∈ (⊥ : Ideal (HypRing h f)) at hm
        rw [Ideal.mem_bot] at hm; exact hg_ne (congrArg HypRing.a hm)⟩
    have hmul : I = gI * ⟨I', mem_nonZeroDivisors_iff_ne_zero.2 hI'_ne⟩ := Subtype.ext hI_eq
    have hg1 : ClassGroup.mk0 gI = 1 := (ClassGroup.mk0_eq_one_iff gI.2).2 ⟨⟨g, 0⟩, rfl⟩
    rw [hmul, map_mul, hg1, one_mul]
  obtain ⟨a₀, ha₀⟩ : g ∈ J₁ := hg ▸ Ideal.subset_span rfl
  obtain ⟨v₀, hv₀⟩ := hg_dvd_a ⟨a₀, g⟩ ha₀
  have hgen_v0 : (⟨v₀, 1⟩ : HypRing h f) ∈ I' := by
    change (⟨g, 0⟩ : HypRing h f) * ⟨v₀, 1⟩ ∈ (I : Ideal (HypRing h f))
    have : (⟨g, 0⟩ : HypRing h f) * ⟨v₀, 1⟩ = ⟨a₀, g⟩ :=
      hext (by rw [mul_a, mul_zero, zero_mul, add_zero]; exact hv₀.symm) (by simp)
    rwa [this]
  let J₀ : Ideal F[X] :=
    { carrier := {a : F[X] | (⟨a, 0⟩ : HypRing h f) ∈ I'}
      add_mem' := fun {x y} h1 h2' => by
        change (⟨x + y, 0⟩ : HypRing h f) ∈ I'
        have := Ideal.add_mem I' h1 h2'
        convert this using 1; exact hext rfl (add_zero 0).symm
      zero_mem' := show (⟨0, 0⟩ : HypRing h f) ∈ I' from Ideal.zero_mem I'
      smul_mem' := fun r a ha => by
        change (⟨r * a, 0⟩ : HypRing h f) ∈ I'
        have := Ideal.mul_mem_left I' (⟨r, 0⟩ : HypRing h f) ha
        convert this using 1; exact hext (by simp) (by simp) }
  have hJ0_ne : J₀ ≠ 0 := by
    intro h0
    have hnorm : (⟨v₀, 1⟩ : HypRing h f).norm ∈ J₀ := by
      show (⟨(⟨v₀, 1⟩ : HypRing h f).norm, 0⟩ : HypRing h f) ∈ I'
      rw [← (⟨v₀, 1⟩ : HypRing h f).mul_conj h2, mul_comm]
      exact Ideal.mul_mem_left _ _ hgen_v0
    rw [h0] at hnorm; change (⟨v₀, 1⟩ : HypRing h f).norm ∈ (⊥ : Ideal F[X]) at hnorm
    rw [Ideal.mem_bot] at hnorm
    have hne : (⟨v₀, 1⟩ : HypRing h f) ≠ 0 := fun hz => one_ne_zero (congrArg HypRing.b hz)
    exact (norm_ne_zero_and_deg hh hf hf0 hne).1 hnorm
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
    have hu_mem : (⟨u, 0⟩ : HypRing h f) ∈ I' := by
      have hm : u ∈ Ideal.span {u} := Ideal.subset_span rfl
      rw [← hu_span] at hm; exact hm
    have hv_mem : (⟨v, 1⟩ : HypRing h f) ∈ I' := by
      have hdiv := modByMonic_add_div v₀ u
      have : (⟨v, 1⟩ : HypRing h f) = ⟨v₀, 1⟩ + ⟨-(v₀ /ₘ u), 0⟩ * ⟨u, 0⟩ :=
        hext (by
          rw [add_a, mul_a, mul_zero, add_zero]
          change v₀ %ₘ u = v₀ + -(v₀ /ₘ u) * u
          linear_combination hdiv) (by simp)
      rw [this]; exact Ideal.add_mem _ hgen_v0 (Ideal.mul_mem_left _ _ hu_mem)
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hsub : (⟨a - b * v, 0⟩ : HypRing h f) ∈ I' := by
        have := Ideal.sub_mem _ hab (Ideal.mul_mem_left _ (⟨b, 0⟩ : HypRing h f) hv_mem)
        convert this using 1; exact hext (by simp) (by simp)
      have hm : a - b * v ∈ Ideal.span {u} := by rw [← hu_span]; exact hsub
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hm
      have : (⟨a, b⟩ : HypRing h f) = ⟨q, 0⟩ * ⟨u, 0⟩ + ⟨b, 0⟩ * ⟨v, 1⟩ :=
        hext (by simp; linear_combination hq) (by simp)
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [mumfordIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hu_mem
      · exact hv_mem
  have hdvd_fv : u ∣ f + v ^ 2 + h * v := by
    have hv_mem : (⟨v, 1⟩ : HypRing h f) ∈ I' := by rw [hI'_eq]; exact Ideal.subset_span (by simp)
    have hmul : (⟨v, 1⟩ : HypRing h f) * ⟨v + h, 1⟩ = ⟨f + v ^ 2 + h * v, 0⟩ :=
      hext (by simp [sq]; ring) (by simp only [mul_b, mul_one]; linear_combination (v + h) * hp2)
    have : f + v ^ 2 + h * v ∈ J₀ := by
      show (⟨f + v ^ 2 + h * v, 0⟩ : HypRing h f) ∈ I'
      rw [← hmul, mul_comm]; exact Ideal.mul_mem_left _ _ hv_mem
    exact Ideal.mem_span_singleton.1 (hu_span ▸ this)
  refine ⟨u, v, hum, hv_mod, hdvd_fv, ?_⟩
  rw [hclass_eq]; congr 1; exact Subtype.ext hI'_eq

/-- **Cantor reduction for `y² + h(x) y = f(x)` (`char F = 2`):** every ideal class in
`ClassGroup (HypRing h f)` has a reduced Mumford representative `(u, v)` with `u` monic,
`u.natDegree ≤ 2`, `v %ₘ u = v`, and `u ∣ f + v² + h v`. -/
theorem exists_reduced_mumford_rep (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    ∀ (c : ClassGroup (HypRing h f)),
      ∃ (u v : F[X]) (hu : u.Monic),
        u.natDegree ≤ 2 ∧ v %ₘ u = v ∧ u ∣ f + v ^ 2 + h * v ∧
        c = ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩ := by
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hp2 := poly_two_eq_zero h2
  have hred : ∀ (d : ℕ) (u v : F[X]) (hu : u.Monic),
      u.natDegree ≤ d → v %ₘ u = v → u ∣ f + v ^ 2 + h * v →
      ∃ (u' v' : F[X]) (hu' : u'.Monic),
        u'.natDegree ≤ 2 ∧ v' %ₘ u' = v' ∧ u' ∣ f + v' ^ 2 + h * v' ∧
        ClassGroup.mk0 ⟨mumfordIdeal u v,
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (h := h) (f := f) hu.ne_zero)⟩ =
        ClassGroup.mk0 ⟨mumfordIdeal u' v',
          mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero (h := h) (f := f) hu'.ne_zero)⟩ := by
    intro d
    induction d with
    | zero =>
      intro u v hu hle hvm hdvd; exact ⟨u, v, hu, by omega, hvm, hdvd, rfl⟩
    | succ d ih =>
      intro u v hu hle hvm hdvd
      by_cases h2le : u.natDegree ≤ 2
      · exact ⟨u, v, hu, h2le, hvm, hdvd, rfl⟩
      · have h3le : 3 ≤ u.natDegree := by omega
        obtain ⟨w, hw⟩ := hdvd
        have hfv_ne : f + v ^ 2 + h * v ≠ 0 := by
          intro h0
          have := (norm_ne_zero_and_deg hh hf hf0 (show (⟨v, 1⟩ : HypRing h f) ≠ 0 from
            fun hz => one_ne_zero (congrArg HypRing.b hz))).1
          exact this (by
            have hn : (⟨v, 1⟩ : HypRing h f).norm = f + v ^ 2 + h * v := by simp [norm]; ring
            rw [hn, h0])
        have hw_ne : w ≠ 0 := fun h0 => hfv_ne (by rw [hw, h0, mul_zero])
        have hv_lt : v.natDegree < u.natDegree := by
          have hlt := degree_modByMonic_lt v hu
          rw [hvm] at hlt
          by_cases hv0 : v = 0
          · rw [hv0, natDegree_zero]; omega
          · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu.ne_zero] at hlt
            exact_mod_cast hlt
        have hfv_deg : (f + v ^ 2 + h * v).natDegree ≤ max 5 (2 * (u.natDegree - 1)) := by
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_add_le _ _).trans (max_le (by rw [hf]; exact le_max_left _ _) ?_)
            rw [natDegree_pow]; exact le_trans (by omega) (le_max_right _ _)
          · have hhv : (h * v).natDegree ≤ h.natDegree + v.natDegree := natDegree_mul_le
            exact le_trans (by omega) (le_max_right _ _)
        have hw_lt : w.natDegree < u.natDegree := by
          have hm : (f + v ^ 2 + h * v).natDegree = u.natDegree + w.natDegree := by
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
        let Iuv : (Ideal (HypRing h f))⁰ :=
          ⟨mumfordIdeal u v, mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hu.ne_zero)⟩
        let Iw0 : (Ideal (HypRing h f))⁰ :=
          ⟨mumfordIdeal w₀ (v + h),
            mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hw0m.ne_zero)⟩
        have hstep_eq : ClassGroup.mk0 Iuv = ClassGroup.mk0 Iw0 := by
          let vI : (Ideal (HypRing h f))⁰ :=
            ⟨Ideal.span {⟨v + h, 1⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨v + h, 1⟩ : HypRing h f) ∈ Ideal.span {(⟨v + h, 1⟩ : HypRing h f)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨v + h, 1⟩ : HypRing h f) ∈ (⊥ : Ideal (HypRing h f)) at hm
              rw [Ideal.mem_bot] at hm; exact one_ne_zero (congrArg HypRing.b hm)⟩
          let uI : (Ideal (HypRing h f))⁰ :=
            ⟨Ideal.span {⟨u, 0⟩}, mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => by
              have hm : (⟨u, 0⟩ : HypRing h f) ∈ Ideal.span {(⟨u, 0⟩ : HypRing h f)} :=
                Ideal.subset_span rfl
              rw [h0] at hm; change (⟨u, 0⟩ : HypRing h f) ∈ (⊥ : Ideal (HypRing h f)) at hm
              rw [Ideal.mem_bot] at hm; exact hu.ne_zero (congrArg HypRing.a hm)⟩
          have hv1 : ClassGroup.mk0 vI = 1 := (ClassGroup.mk0_eq_one_iff vI.2).2 ⟨⟨v + h, 1⟩, rfl⟩
          have hu1 : ClassGroup.mk0 uI = 1 := (ClassGroup.mk0_eq_one_iff uI.2).2 ⟨⟨u, 0⟩, rfl⟩
          have hmul : vI * Iuv = uI * Iw0 :=
            Subtype.ext (span_mul_mumfordIdeal_eq h2 hw hassoc)
          simpa only [map_mul, hv1, hu1, one_mul] using congrArg ClassGroup.mk0 hmul
        let v' : F[X] := (v + h) %ₘ w₀
        have hv'_mod : v' %ₘ w₀ = v' := by
          by_cases h1 : w₀.natDegree = 0
          · simp [v', eq_one_of_monic_natDegree_zero hw0m h1]
          · exact (modByMonic_eq_self_iff hw0m).2 (degree_modByMonic_lt (v + h) hw0m)
        have hsub_dvd : w₀ ∣ (v + h) - v' :=
          ⟨(v + h) /ₘ w₀, by linear_combination -modByMonic_add_div (v + h) w₀⟩
        have hIw_eq : (mumfordIdeal w₀ (v + h) : Ideal (HypRing h f)) = mumfordIdeal w₀ v' :=
          mumfordIdeal_eq_of_dvd_sub hsub_dvd
        have hdvd' : w₀ ∣ f + v' ^ 2 + h * v' := by
          obtain ⟨q, hq⟩ := hsub_dvd
          have h1 : w₀ ∣ f + (v + h) ^ 2 + h * (v + h) := by
            have heq : f + (v + h) ^ 2 + h * (v + h) = f + v ^ 2 + h * v := by
              linear_combination (h * v + h ^ 2) * hp2
            rw [heq, hw]
            obtain ⟨e, he⟩ := hassoc
            refine ⟨u * (e⁻¹ : F[X]ˣ).val, ?_⟩
            calc u * w = u * (w * (e.val * (e⁻¹ : F[X]ˣ).val)) := by rw [Units.mul_inv, mul_one]
              _ = (w * e.val) * (u * (e⁻¹ : F[X]ˣ).val) := by ring
              _ = w₀ * (u * (e⁻¹ : F[X]ˣ).val) := by rw [he]
          have h2' : w₀ ∣ ((v + h) ^ 2 + h * (v + h)) - (v' ^ 2 + h * v') := by
            refine ⟨q * (v + h + v' + h), ?_⟩
            linear_combination (v + h + v' + h) * hq
          have : f + v' ^ 2 + h * v' =
              (f + (v + h) ^ 2 + h * (v + h)) - (((v + h) ^ 2 + h * (v + h)) - (v' ^ 2 + h * v')) := by ring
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
  obtain ⟨u, v, hu, hvm, hdvd, hcl⟩ := exists_mumford_rep h2 hh_ne hh hf hsm I
  obtain ⟨u', v', hu', hle', hvm', hdvd', hcl'⟩ := hred u.natDegree u v hu le_rfl hvm hdvd
  exact ⟨u', v', hu', hle', hvm', hdvd', hcl.trans hcl'⟩

section ClassGroupBound

/-- In any field `K`, the quadratic `y² + a y = b` has at most `2` solutions. -/
private lemma card_quad_eq_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b : K) :
    #(univ.filter fun y : K => y ^ 2 + a * y = b) ≤ 2 := by
  let p : K[X] := X ^ 2 + C a * X - C b
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : K[X] => q.coeff 2) h0
    simp [p, coeff_X_pow] at hc
  have hsub : (univ.filter fun y : K => y ^ 2 + a * y = b) ⊆ p.roots.toFinset := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot]
    simp [p, hy]
  calc #(univ.filter fun y : K => y ^ 2 + a * y = b)
      ≤ p.roots.toFinset.card := card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 2 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_add_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans (by simp)))

private lemma monic_deg2_cases {u : F[X]} (hu : u.Monic) (hd : u.natDegree = 2) :
    Irreducible u ∨ ∃ r₁ r₂ : F, u = (X - C r₁) * (X - C r₂) := by
  by_cases hred : Irreducible u
  · exact Or.inl hred
  · right
    have hnu : ¬ IsUnit u := fun e => by have := natDegree_eq_zero_of_isUnit e; omega
    have hsp : ∃ a b : F[X], u = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra hh'; push Not at hh'
      exact hred ⟨hnu, fun a b hab => by
        by_contra hnot; push Not at hnot; exact hnot.2 (hh' a b hab hnot.1)⟩
    obtain ⟨a, b, hab, hna, hnb⟩ := hsp
    have ha0 : a ≠ 0 := fun h0 => hu.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hu.ne_zero (by rw [hab, h0, mul_zero])
    have hda : 1 ≤ a.natDegree := by
      by_contra e; exact hna (isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree ha0]; exact_mod_cast (show a.natDegree = 0 by omega)))
    have hdb : 1 ≤ b.natDegree := by
      by_contra e; exact hnb (isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree hb0]; exact_mod_cast (show b.natDegree = 0 by omega)))
    have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hd]
    have hda1 : a.natDegree = 1 := by omega
    have hdb1 : b.natDegree = 1 := by omega
    let r₁ : F := -(a.coeff 0 * a.leadingCoeff⁻¹)
    let r₂ : F := -(b.coeff 0 * b.leadingCoeff⁻¹)
    have ha_eq : a = C a.leadingCoeff * (X - C r₁) := by
      ext n; match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, r₁, neg_neg]
        rw [mul_comm (a.coeff 0), ← mul_assoc, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 ha0), one_mul]
      | 1 => simp [r₁, coeff_X_one, leadingCoeff, hda1]
      | n + 2 =>
        have h1 : a.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, coeff_X_of_ne_one (by omega : n + 2 ≠ 1), coeff_C_succ]
    have hb_eq : b = C b.leadingCoeff * (X - C r₂) := by
      ext n; match n with
      | 0 =>
        simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, r₂, neg_neg]
        rw [mul_comm (b.coeff 0), ← mul_assoc, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hb0), one_mul]
      | 1 => simp [r₂, coeff_X_one, leadingCoeff, hdb1]
      | n + 2 =>
        have h1 : b.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, coeff_X_of_ne_one (by omega : n + 2 ≠ 1), coeff_C_succ]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      have := hu.leadingCoeff; rwa [hab, leadingCoeff_mul] at this
    refine ⟨r₁, r₂, ?_⟩
    rw [hab, ha_eq, hb_eq]
    calc C a.leadingCoeff * (X - C r₁) * (C b.leadingCoeff * (X - C r₂))
        = C (a.leadingCoeff * b.leadingCoeff) * ((X - C r₁) * (X - C r₂)) := by rw [map_mul]; ring
      _ = (X - C r₁) * (X - C r₂) := by rw [hlc, map_one, one_mul]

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

private def reducedRepSet [Fintype F] [DecidableEq F] (h f : F[X]) : Finset (F[X] × F[X]) := by
  classical
  let eF := Fintype.equivFin F
  let R0 : Finset (F[X] × F[X]) := {(1, 0)}
  let R1 : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + h.eval p.1 * p.2 = f.eval p.1).image
      (fun p => (X - C p.1, C p.2))
  let R2s : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 + h.eval t.1 * t.2.2.1 = f.eval t.1 ∧
      t.2.2.2 ^ 2 + h.eval t.2.1 * t.2.2.2 = f.eval t.2.1).image
      (fun t => ((X - C t.1) * (X - C t.2.1),
        C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
        C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1)))
  let R2d : Finset (F[X] × F[X]) :=
    ((univ : Finset (F × F)).filter fun p => p.2 ^ 2 + h.eval p.1 * p.2 = f.eval p.1).image
      (fun p => ((X - C p.1) ^ 2,
        C p.2 + C ((f.derivative.eval p.1 + h.derivative.eval p.1 * p.2) * (h.eval p.1)⁻¹) *
          (X - C p.1)))
  let irred2 : Finset F[X] :=
    ((univ : Finset (F × F)).image monicQuad).filter fun u => Irreducible u
  let linPolys : Finset F[X] :=
    (univ : Finset (F × F)).image fun p => C p.1 * X + C p.2
  let R2i : Finset (F[X] × F[X]) :=
    (irred2 ×ˢ linPolys).filter fun p => p.1 ∣ f + p.2 ^ 2 + h * p.2
  exact R0 ∪ R1 ∪ R2s ∪ R2d ∪ R2i

private lemma card_reducedRepSet_le [Fintype F] [DecidableEq F] (h f : F[X]) :
    #(reducedRepSet h f) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let eF := Fintype.equivFin F
  let S1 : Finset (F × F) :=
    (univ : Finset (F × F)).filter fun p => p.2 ^ 2 + h.eval p.1 * p.2 = f.eval p.1
  have hS1_le : #S1 ≤ 2 * q := by
    have hsum : #S1 = ∑ x : F, #(univ.filter fun y : F => y ^ 2 + h.eval x * y = f.eval x) := by
      simp_rw [S1, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    calc ∑ x : F, #(univ.filter fun y : F => y ^ 2 + h.eval x * y = f.eval x)
        ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => card_quad_eq_le_two _ _
      _ = 2 * q := by simp [q, mul_comm]
  let S2s : Finset (F × F × F × F) :=
    (univ : Finset (F × F × F × F)).filter fun t =>
      eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 + h.eval t.1 * t.2.2.1 = f.eval t.1 ∧
      t.2.2.2 ^ 2 + h.eval t.2.1 * t.2.2.2 = f.eval t.2.1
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
        ext ⟨a, b⟩
        simp only [pairs, pairs', mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
        exact ⟨fun hh' => hh'.elim (fun hlt heq => by subst heq; exact lt_irrefl _ hlt)
            (fun hlt heq => by subst heq; exact lt_irrefl _ hlt),
          fun hne => lt_or_gt_of_ne (fun e => hne (eF.injective e))⟩
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.offDiag_card, Finset.card_univ, hcard_eq, ← two_mul] at htot
      have hqmul : q * q - q = q * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      change q * q - q = 2 * #pairs at htot
      omega
    have hsum : #S2s = ∑ p ∈ pairs,
        #(univ.filter fun y : F => y ^ 2 + h.eval p.1 * y = f.eval p.1) *
        #(univ.filter fun y : F => y ^ 2 + h.eval p.2 * y = f.eval p.2) := by
      simp_rw [S2s, Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : eF a < eF b
      · simp only [hab, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h1 : y2 ^ 2 + h.eval a * y2 = f.eval a
        · by_cases h2' : y1 ^ 2 + h.eval b * y1 = f.eval b
          · simp [h1, h2']
          · simp [h1, h2']
        · simp [h1]
      · simp [hab]
    rw [hsum]
    calc ∑ p ∈ pairs,
          #(univ.filter fun y : F => y ^ 2 + h.eval p.1 * y = f.eval p.1) *
          #(univ.filter fun y : F => y ^ 2 + h.eval p.2 * y = f.eval p.2)
        ≤ ∑ _p ∈ pairs, 4 := Finset.sum_le_sum fun p _ =>
            Nat.mul_le_mul (card_quad_eq_le_two _ _) (card_quad_eq_le_two _ _)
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
    (irred2 ×ˢ linPolys).filter fun p => p.1 ∣ f + p.2 ^ 2 + h * p.2
  have hS2i_le : #R2i ≤ q * (q - 1) := by
    have hsum : #R2i = ∑ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + v ^ 2 + h * v) := by
      simp_rw [R2i, Finset.card_filter, Finset.sum_product]
    have hfiber : ∀ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + v ^ 2 + h * v) ≤ 2 := by
      intro u hu
      have hirr : Irreducible u := (mem_filter.1 hu).2
      have hdeg2 : u.natDegree = 2 := by
        obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hu).1
        exact monicQuad_natDegree p
      let : Fact (Irreducible u) := ⟨hirr⟩
      let K := AdjoinRoot u
      let φ : F[X] →+* K := AdjoinRoot.mk u
      have hker : ∀ p : F[X], u ∣ p ↔ φ p = 0 := fun _ => AdjoinRoot.mk_eq_zero.symm
      let pK : K[X] := X ^ 2 + C (φ h) * X + C (φ f)
      have hpK_ne : pK ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : K[X] => r.coeff 2) h0
        simp [pK, coeff_X_pow] at hc
      have hinj_lin : Set.InjOn φ (linPolys.filter fun v => u ∣ f + v ^ 2 + h * v) := by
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
      have hsub_r : (linPolys.filter fun v => u ∣ f + v ^ 2 + h * v).image φ ⊆ pK.roots.toFinset := by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
        have h0 : φ (f + v ^ 2 + h * v) = 0 := (hker _).1 (mem_filter.1 hv).2
        rw [Multiset.mem_toFinset, mem_roots hpK_ne, IsRoot]
        simp only [pK, eval_add, eval_mul, eval_pow, eval_X, eval_C]
        simpa [map_add, map_mul, map_pow, add_comm, add_left_comm, add_assoc] using h0
      calc #(linPolys.filter fun v => u ∣ f + v ^ 2 + h * v)
          = #((linPolys.filter fun v => u ∣ f + v ^ 2 + h * v).image φ) :=
            (card_image_of_injOn hinj_lin).symm
        _ ≤ pK.roots.toFinset.card := card_le_card hsub_r
        _ ≤ pK.roots.card := Multiset.toFinset_card_le _
        _ ≤ pK.natDegree := card_roots' pK
        _ ≤ 2 := (natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le (by simp)
              ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    rw [hsum]
    calc ∑ u ∈ irred2, #(linPolys.filter fun v => u ∣ f + v ^ 2 + h * v)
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
      C p.2 + C ((f.derivative.eval p.1 + h.derivative.eval p.1 * p.2) * (h.eval p.1)⁻¹) *
        (X - C p.1)))) ≤ 2 * q :=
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
      C p.2 + C ((f.derivative.eval p.1 + h.derivative.eval p.1 * p.2) * (h.eval p.1)⁻¹) *
        (X - C p.1)))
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
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {u v : F[X]} (hu : u.Monic) (hle : u.natDegree ≤ 2) (hvm : v %ₘ u = v)
    (hdvd : u ∣ f + v ^ 2 + h * v) :
    (u, v) ∈ reducedRepSet h f := by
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
  · let r : F := -u.coeff 0
    have hr : u = X - C r := by
      ext n; match n with
      | 0 => simp [r]
      | 1 =>
        have hlc : u.coeff 1 = 1 := by have := hu.leadingCoeff; rwa [leadingCoeff, hd1] at this
        simp [coeff_X_one, hlc]
      | n + 2 =>
        simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n + 2),
          coeff_X_of_ne_one (by omega : n + 2 ≠ 1), coeff_C_succ]
    have hv0_deg : v.natDegree = 0 := by rcases hv_lt with h0 | hlt <;> omega
    let y : F := v.coeff 0
    have hy : v = C y := eq_C_of_natDegree_eq_zero hv0_deg
    have hpt : y ^ 2 + h.eval r * y = f.eval r := by
      have hroot : (f + v ^ 2 + h * v).eval r = 0 := dvd_iff_isRoot.1 (hr ▸ hdvd)
      simp only [eval_add, eval_mul, eval_pow, hy, eval_C] at hroot
      linear_combination hroot - f.eval r * h2
    have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter
        fun p => p.2 ^ 2 + h.eval p.1 * p.2 = f.eval p.1).image (fun p => (X - C p.1, C p.2)) :=
      mem_image.2 ⟨(r, y), by simp [hpt], Prod.ext hr.symm hy.symm⟩
    simp only [reducedRepSet, mem_union]; left; left; left; right; exact hmem
  · have hv_le1 : v.natDegree ≤ 1 := by rcases hv_lt with h0 | hlt <;> omega
    have hv_lin : v = C (v.coeff 1) * X + C (v.coeff 0) := by
      ext n; match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        simp [coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < n + 2), coeff_C_succ]
    rcases monic_deg2_cases hu hd2 with hirr | ⟨r₁, r₂, hr⟩
    · have hmem : (u, v) ∈ ((((univ : Finset (F × F)).image monicQuad).filter Irreducible) ×ˢ
          ((univ : Finset (F × F)).image fun p => C p.1 * X + C p.2)).filter
          (fun p => p.1 ∣ f + p.2 ^ 2 + h * p.2) := by
        refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hdvd⟩
        · exact mem_filter.2 ⟨mem_image.2 ⟨(u.coeff 1, u.coeff 0), mem_univ _,
            monicQuad_surj hu hd2⟩, hirr⟩
        · exact mem_image.2 ⟨(v.coeff 1, v.coeff 0), mem_univ _, hv_lin.symm⟩
      simp only [reducedRepSet, mem_union]; right; exact hmem
    · by_cases heq : r₁ = r₂
      · -- Double root `u = (X - r₁)²`: smoothness rules out `h(r₁) = 0`, and for `h(r₁) ≠ 0`
        -- differentiating gives `v.coeff 1 = (f'(r₁) + h'(r₁) y) * h(r₁)⁻¹`!
        subst heq; rw [← sq] at hr
        set y := v.eval r₁
        have hpt : y ^ 2 + h.eval r₁ * y = f.eval r₁ := by
          have hd1 : X - C r₁ ∣ f + v ^ 2 + h * v :=
            dvd_trans (dvd_pow_self _ (by decide)) (hr ▸ hdvd)
          have h0 : (f + v ^ 2 + h * v).eval r₁ = 0 := dvd_iff_isRoot.1 hd1
          simp only [eval_add, eval_mul, eval_pow] at h0
          linear_combination h0 - f.eval r₁ * h2
        obtain ⟨w, hw⟩ := hdvd
        rw [hr] at hw
        have hder := congrArg (fun p : F[X] => p.derivative.eval r₁) hw
        have hv_der : v.derivative.eval r₁ = v.coeff 1 := by
          conv_lhs => rw [hv_lin]
          simp [derivative_add, derivative_mul, derivative_C, derivative_X]
        simp only [derivative_add, derivative_mul, derivative_pow, eval_add, eval_mul,
          eval_pow, eval_sub, eval_X, eval_C, sub_self, Nat.cast_ofNat, hv_der] at hder
        have hlin_der : f.derivative.eval r₁ + h.derivative.eval r₁ * y +
            h.eval r₁ * v.coeff 1 = 0 := by
          linear_combination hder - (y * v.coeff 1) * h2
        have hh_ne : h.eval r₁ ≠ 0 := by
          intro hh0
          rw [hh0, zero_mul, add_zero] at hlin_der
          have hy2 : y ^ 2 = f.eval r₁ := by rw [hh0, zero_mul, add_zero] at hpt; exact hpt
          have hsq : h.derivative.eval r₁ ^ 2 * f.eval r₁ + f.derivative.eval r₁ ^ 2 = 0 := by
            rw [← hy2]
            linear_combination (h.derivative.eval r₁ * y - f.derivative.eval r₁) * hlin_der +
              f.derivative.eval r₁ ^ 2 * h2
          obtain ⟨a, b, hab⟩ := hsm
          have hev := congrArg (eval r₁) hab
          simp only [eval_add, eval_mul, eval_pow, eval_one, hh0, hsq, mul_zero, add_zero] at hev
          exact zero_ne_one hev
        have hslope : v.coeff 1 = (f.derivative.eval r₁ + h.derivative.eval r₁ * y) *
            (h.eval r₁)⁻¹ := by
          have hmul : h.eval r₁ * v.coeff 1 = f.derivative.eval r₁ + h.derivative.eval r₁ * y := by
            linear_combination hlin_der - (f.derivative.eval r₁ + h.derivative.eval r₁ * y) * h2
          rw [← hmul, mul_comm (h.eval r₁), mul_assoc, mul_inv_cancel₀ hh_ne, mul_one]
        have hv_eq : v = C y + C ((f.derivative.eval r₁ + h.derivative.eval r₁ * y) *
            (h.eval r₁)⁻¹) * (X - C r₁) := by
          rw [← hslope]
          have : y = v.coeff 1 * r₁ + v.coeff 0 := by change v.eval r₁ = _; rw [hv_lin]; simp
          conv_lhs => rw [hv_lin]
          rw [this]; simp only [map_add, map_mul]; ring
        have hmem : (u, v) ∈ ((univ : Finset (F × F)).filter
            fun p => p.2 ^ 2 + h.eval p.1 * p.2 = f.eval p.1).image
            (fun p => ((X - C p.1) ^ 2,
              C p.2 + C ((f.derivative.eval p.1 + h.derivative.eval p.1 * p.2) * (h.eval p.1)⁻¹) *
                (X - C p.1))) :=
          mem_image.2 ⟨(r₁, y), by simp [hpt], Prod.ext hr.symm hv_eq.symm⟩
        simp only [reducedRepSet, mem_union]; left; right; exact hmem
      · let eF := Fintype.equivFin F
        have hord : ∃ a b : F, eF a < eF b ∧ u = (X - C a) * (X - C b) := by
          rcases lt_or_gt_of_ne (fun e => heq (eF.injective e)) with hlt | hgt
          · exact ⟨r₁, r₂, hlt, hr⟩
          · exact ⟨r₂, r₁, hgt, by rw [hr, mul_comm]⟩
        obtain ⟨a, b, hab, hu_eq⟩ := hord
        have hne : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
        set ya := v.eval a
        set yb := v.eval b
        have hya : ya ^ 2 + h.eval a * ya = f.eval a := by
          have hd1 : X - C a ∣ f + v ^ 2 + h * v := dvd_trans (dvd_mul_right _ _) (hu_eq ▸ hdvd)
          have h0 : (f + v ^ 2 + h * v).eval a = 0 := dvd_iff_isRoot.1 hd1
          simp only [eval_add, eval_mul, eval_pow] at h0
          linear_combination h0 - f.eval a * h2
        have hyb : yb ^ 2 + h.eval b * yb = f.eval b := by
          have hd1 : X - C b ∣ f + v ^ 2 + h * v := dvd_trans (dvd_mul_left _ _) (hu_eq ▸ hdvd)
          have h0 : (f + v ^ 2 + h * v).eval b = 0 := dvd_iff_isRoot.1 hd1
          simp only [eval_add, eval_mul, eval_pow] at h0
          linear_combination h0 - f.eval b * h2
        have hv_lag : v = C (ya * (a - b)⁻¹) * (X - C b) + C (yb * (b - a)⁻¹) * (X - C a) := by
          let L : F[X] := C (ya * (a - b)⁻¹) * (X - C b) + C (yb * (b - a)⁻¹) * (X - C a)
          have hsub_deg : (v - L).natDegree ≤ 1 := by
            refine (natDegree_sub_le _ _).trans (max_le hv_le1 ?_)
            exact (natDegree_add_le _ _).trans (max_le
              ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C]))
              ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])))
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
            eF t.1 < eF t.2.1 ∧ t.2.2.1 ^ 2 + h.eval t.1 * t.2.2.1 = f.eval t.1 ∧
            t.2.2.2 ^ 2 + h.eval t.2.1 * t.2.2.2 = f.eval t.2.1).image
            (fun t => ((X - C t.1) * (X - C t.2.1),
              C (t.2.2.1 * (t.1 - t.2.1)⁻¹) * (X - C t.2.1) +
              C (t.2.2.2 * (t.2.1 - t.1)⁻¹) * (X - C t.1))) :=
          mem_image.2 ⟨(a, b, ya, yb), by simp [hab, hya, hyb], Prod.ext hu_eq.symm hv_lag.symm⟩
        simp only [reducedRepSet, mem_union]; left; left; right; exact hmem

/-- **Finiteness and `4 q²` order bound for `ClassGroup (HypRing h f)` (`char F = 2`).** -/
theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2)) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    Finite (ClassGroup (HypRing h f)) ∧
      Nat.card (ClassGroup (HypRing h f)) ≤ 4 * (Fintype.card F) ^ 2 := by
  classical
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  let φ : reducedRepSet h f → ClassGroup (HypRing h f) := fun p =>
    if hz : p.1.1 ≠ 0 then
      ClassGroup.mk0 ⟨mumfordIdeal p.1.1 p.1.2,
        mem_nonZeroDivisors_iff_ne_zero.2 (mumfordIdeal_ne_zero hz)⟩
    else 1
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨u, v, hu, hle, hvm, hdvd, rfl⟩ := exists_reduced_mumford_rep h2 hh_ne hh hf hsm c
    refine ⟨⟨(u, v), mem_reducedRepSet h2 hsm hu hle hvm hdvd⟩, ?_⟩
    simp only [φ, dite_eq_left hu.ne_zero]
  have hfin : Finite (ClassGroup (HypRing h f)) := Finite.of_surjective φ hsurj
  have hle : Nat.card (ClassGroup (HypRing h f)) ≤ 4 * (Fintype.card F) ^ 2 :=
    calc Nat.card (ClassGroup (HypRing h f))
        ≤ Nat.card (reducedRepSet h f) := Nat.card_le_card_of_surjective φ hsurj
      _ = #(reducedRepSet h f) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ 4 * (Fintype.card F) ^ 2 := card_reducedRepSet_le h f
  exact ⟨hfin, hle⟩

end ClassGroupBound

section TwoTorsion

/-- Helper: `I_{(x₁, y₁)} * I_{(x₂, y₂)}` is non-principal whenever `x₁ ≠ x₂` (and also
`I_{(x, y)}` is non-principal), because `deg(N(w)) ∈ {2, 4} < 5` forces `w.b = 0` and a
single linear factor `(X - x₁)` cannot have even multiplicity. -/
private lemma pointIdeal_not_principal (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5) (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {x y : F} (hpt : y ^ 2 + h.eval x * y = f.eval x) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x y,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing h f))⁰) ≠ 1 := by
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  intro h1
  obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
  let K : Ideal (HypRing h f) := pointIdeal x y
  have hKconj : K.map (conjHom h f h2) = pointIdeal x (y + h.eval x) :=
    pointIdeal_map_conjHom h2 x y
  have hmul_lhs : K * K.map (conjHom h f h2) = Ideal.span {⟨X - C x, 0⟩} := by
    rw [hKconj]; exact pointIdeal_mul_conj h2 hsm hpt
  have hmul_rhs : K * K.map (conjHom h f h2) = Ideal.span {⟨w.norm, 0⟩} := by
    have hKc : K.map (conjHom h f h2) = Ideal.span {w.conj} := by
      rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
    rw [hKc, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
      w.mul_conj h2]
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmul_rhs.symm.trans hmul_lhs)).symm
  have hu_const := (isUnit_iff_const h2 hh hf hf0).1 u.isUnit
  have hnorm_eq : w.norm = (X - C x) * u.val.a := by
    have := congrArg HypRing.a hu.symm
    rw [mul_a, hu_const.1, mul_zero, add_zero] at this; exact this
  have hnorm_deg : w.norm.natDegree = 1 := by
    rw [hnorm_eq, natDegree_mul (X_sub_C_ne_zero x) hu_const.2.2,
      natDegree_X_sub_C, hu_const.2.1, add_zero]
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
  have hwb0 : w.b = 0 := by
    by_contra hb; have := (norm_ne_zero_and_deg hh hf hf0 hw_ne).2.2 hb; omega
  have hsq_eq : w.a ^ 2 = (X - C x) * u.val.a := by
    have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
    rwa [← this]
  have hwa_ne : w.a ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hsq_eq
    have := congrArg natDegree hsq_eq
    rw [natDegree_zero, ← hnorm_eq, hnorm_deg] at this; omega
  have hm := congrArg (rootMultiplicity x) hsq_eq
  have hroot_u : ¬ u.val.a.IsRoot x := by
    rw [IsRoot, show u.val.a = C (u.val.a.coeff 0) from eq_C_of_natDegree_eq_zero hu_const.2.1,
      eval_C]
    intro h0; exact hu_const.2.2 (by rw [eq_C_of_natDegree_eq_zero hu_const.2.1, h0, map_zero])
  rw [show w.a ^ 2 = w.a * w.a from sq w.a, rootMultiplicity_mul (mul_ne_zero hwa_ne hwa_ne),
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero x) hu_const.2.2),
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hroot_u] at hm
  omega

/-- Every ramified Weierstrass point `x ∈ F` with `h(x) = 0` and `y² = f(x)` defines an exact
`2`-torsion class `[I_{(x, y)}] ∈ ClassGroup (HypRing h f)`. -/
theorem orderOf_pointIdeal_eq_two (h2 : (2 : F) = 0) (hh_ne : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hf : f.natDegree = 5) (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    {x y : F} (hhx : h.eval x = 0) (hy : y ^ 2 = f.eval x) :
    haveI : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
    haveI : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
    orderOf (ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x y,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing h f))⁰)) = 2 := by
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  have hpt : y ^ 2 + h.eval x * y = f.eval x := by rw [hhx, zero_mul, add_zero]; exact hy
  let c := ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x y,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x y)⟩ : (Ideal (HypRing h f))⁰)
  have hne : c ≠ 1 := pointIdeal_not_principal h2 hh_ne hh hf hsm hpt
  have hsq : c ^ 2 = 1 := by
    rw [sq, ← map_mul, ClassGroup.mk0_eq_one_iff]
    refine ⟨⟨X - C x, 0⟩, ?_⟩
    have := pointIdeal_mul_conj h2 hsm hpt
    rwa [hhx, add_zero] at this
  have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf c ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.1 h1)
  have hpos : 0 < orderOf c := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  change orderOf c = 2
  omega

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
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing h f))⁰)
    let c₂ := ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x₂ y₂,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₂ y₂)⟩ : (Ideal (HypRing h f))⁰)
    c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 ∧ c₁ ≠ 1 ∧ c₂ ≠ 1 ∧ c₁ ≠ c₂ ∧ c₁ * c₂ ≠ 1 := by
  have : IsDomain (HypRing h f) := isDomain_of_deg h2 hh hf
  have : IsDedekindDomain (HypRing h f) := isDedekindDomain h2 hh_ne hh hf hsm
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf; omega
  have hpt1 : y₁ ^ 2 + h.eval x₁ * y₁ = f.eval x₁ := by rw [hh1, zero_mul, add_zero]; exact hy1
  have hpt2 : y₂ ^ 2 + h.eval x₂ * y₂ = f.eval x₂ := by rw [hh2, zero_mul, add_zero]; exact hy2
  let c₁ := ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x₁ y₁,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing h f))⁰)
  let c₂ := ClassGroup.mk0 (⟨pointIdeal (h := h) (f := f) x₂ y₂,
    mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₂ y₂)⟩ : (Ideal (HypRing h f))⁰)
  have hc1_sq : c₁ ^ 2 = 1 := by
    rw [sq, ← map_mul, ClassGroup.mk0_eq_one_iff]
    refine ⟨⟨X - C x₁, 0⟩, ?_⟩; have := pointIdeal_mul_conj h2 hsm hpt1; rwa [hh1, add_zero] at this
  have hc2_sq : c₂ ^ 2 = 1 := by
    rw [sq, ← map_mul, ClassGroup.mk0_eq_one_iff]
    refine ⟨⟨X - C x₂, 0⟩, ?_⟩; have := pointIdeal_mul_conj h2 hsm hpt2; rwa [hh2, add_zero] at this
  have hc1_ne : c₁ ≠ 1 := pointIdeal_not_principal h2 hh_ne hh hf hsm hpt1
  have hc2_ne : c₂ ≠ 1 := pointIdeal_not_principal h2 hh_ne hh hf hsm hpt2
  have hprod_ne : c₁ * c₂ ≠ 1 := by
    intro h1
    rw [show c₁ * c₂ = ClassGroup.mk0 ((⟨pointIdeal (h := h) (f := f) x₁ y₁,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₁ y₁)⟩ : (Ideal (HypRing h f))⁰) *
      ⟨pointIdeal (h := h) (f := f) x₂ y₂,
      mem_nonZeroDivisors_iff_ne_zero.2 (pointIdeal_ne_zero x₂ y₂)⟩) from (map_mul _ _ _).symm] at h1
    obtain ⟨w, hw⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
    let K : Ideal (HypRing h f) := pointIdeal x₁ y₁ * pointIdeal x₂ y₂
    have hKconj : K.map (conjHom h f h2) = pointIdeal x₁ y₁ * pointIdeal x₂ y₂ := by
      simp only [K, Ideal.map_mul, pointIdeal_map_conjHom, hh1, hh2, add_zero]
    have hmul_lhs : K * K.map (conjHom h f h2) = Ideal.span {⟨(X - C x₁) * (X - C x₂), 0⟩} := by
      rw [hKconj]
      calc (pointIdeal x₁ y₁ * pointIdeal x₂ y₂) * (pointIdeal x₁ y₁ * pointIdeal x₂ y₂)
          = (pointIdeal x₁ y₁ * pointIdeal x₁ y₁) * (pointIdeal x₂ y₂ * pointIdeal x₂ y₂) := by ring
        _ = Ideal.span {⟨X - C x₁, 0⟩} * Ideal.span {⟨X - C x₂, 0⟩} := by
              have e1 := pointIdeal_mul_conj h2 hsm hpt1; rw [hh1, add_zero] at e1
              have e2 := pointIdeal_mul_conj h2 hsm hpt2; rw [hh2, add_zero] at e2
              rw [e1, e2]
        _ = Ideal.span {⟨(X - C x₁) * (X - C x₂), 0⟩} := by
              simp only [Ideal.span_mul_span, Set.singleton_mul_singleton]
              congr 1; congr 1; exact hext (by simp) (by simp)
    have hmul_rhs : K * K.map (conjHom h f h2) = Ideal.span {⟨w.norm, 0⟩} := by
      have hKc : K.map (conjHom h f h2) = Ideal.span {w.conj} := by
        rw [show K = Ideal.span {w} from hw, Ideal.map_span, Set.image_singleton]; rfl
      rw [hKc, show K = Ideal.span {w} from hw, Ideal.span_mul_span, Set.singleton_mul_singleton,
        w.mul_conj h2]
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 (hmul_rhs.symm.trans hmul_lhs)).symm
    have hu_const := (isUnit_iff_const h2 hh hf hf0).1 u.isUnit
    have hnorm_eq : w.norm = (X - C x₁) * (X - C x₂) * u.val.a := by
      have := congrArg HypRing.a hu.symm
      rw [mul_a, hu_const.1, mul_zero, add_zero] at this; exact this
    have hnorm_deg : w.norm.natDegree = 2 := by
      rw [hnorm_eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hu_const.2.2,
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C,
        hu_const.2.1, add_zero]
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero, natDegree_zero] at hnorm_deg; omega
    have hwb0 : w.b = 0 := by
      by_contra hb; have := (norm_ne_zero_and_deg hh hf hf0 hw_ne).2.2 hb; omega
    have hsq_eq : w.a ^ 2 = (X - C x₁) * (X - C x₂) * u.val.a := by
      have : w.norm = w.a ^ 2 := by simp [norm, hwb0]
      rwa [← this]
    have hwa_ne : w.a ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hsq_eq
      have := congrArg natDegree hsq_eq
      rw [natDegree_zero, ← hnorm_eq, hnorm_deg] at this; omega
    have hm := congrArg (rootMultiplicity x₁) hsq_eq
    have hroot2 : ¬ (X - C x₂).IsRoot x₁ := by
      simp only [IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero]; exact hne
    have hroot_u : ¬ u.val.a.IsRoot x₁ := by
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

/-! ## Unconditional 2-parameter ordinary family `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`

Over every finite field `F = 𝔽_{2^m}` with `m` odd (equivalently `¬ ∃ z : F, z² + z = 1`),
every `a ∈ F`, and every `c ∈ F \ {0}`, the curve `C : y² + (x² + x) y = x⁵ + x³ + a(x⁴ + x²) + c`
is smooth (with two rational `2`-torsion points at `x = 0, 1` generating a Klein four-group in
`J(C)(F)` via `exists_klein_four_subgroup`), and the involution `x ↦ x + 1` flips the
Artin–Schreier coset of `f(x) / h(x)²`, giving the exact count `2 * |S| = |F| + 2` with no Weil
bound needed. -/
section OrdinaryFamily

variable {F : Type*} [Field F]

/-- Over any finite field of order `2 ^ m` with `m` odd, `z² + z = 1` has no solution (since any
root has multiplicative order `3`, contradicting `2 ^ m ≡ 2 (mod 3)`). -/
lemma not_exists_artinSchreier_one_of_odd [Fintype F] (h2 : (2 : F) = 0)
    {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (hm : Odd m) :
    ¬ ∃ z : F, z ^ 2 + z = 1 := by
  have hchar : ∀ x : F, x + x = 0 := fun x => by
    calc x + x = (2 : F) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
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
  have hmod1 : 2 ^ (2 * k + 1) % 3 = 1 := by
    rw [h2q, Nat.mul_add_mod]
  omega

/-- Smoothness of `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c` in characteristic `2` whenever
`c ≠ 0`: the discriminant polynomial `h'² f + f'²` evaluates to `c` at both roots `0, 1` of
`h = X² + X`. -/
lemma isCoprime_ordinary_split (h2 : (2 : F) = 0) (a c : F) (hc : c ≠ 0) :
    let h : F[X] := X ^ 2 + X
    let f : F[X] := X ^ 5 + X ^ 3 + C a * (X ^ 4 + X ^ 2) + C c
    IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2) := by
  intro h f
  have h2p : (2 : F[X]) = 0 := by rw [← map_ofNat C 2, h2, map_zero]
  have hchar : ∀ x : F[X], x + x = 0 := fun x => by
    calc x + x = (2 : F[X]) * x := by ring
      _ = 0 := by rw [h2p, zero_mul]
  have hh_deriv : h.derivative = 1 := by
    simp only [h, derivative_add, derivative_X_pow, derivative_X, Nat.cast_ofNat]
    rw [show (C (2 : F) : F[X]) = 0 by rw [h2, map_zero], zero_mul, zero_add]
  set g : F[X] := h.derivative ^ 2 * f + f.derivative ^ 2
  have hg_ev : ∀ r : F, r = 0 ∨ r = 1 → g.eval r = c := by
    intro r hr
    have h3f : (3 : F) = 1 := by
      calc (3 : F) = 2 + 1 := by norm_num
        _ = 1 := by rw [h2, zero_add]
    have h4f : (4 : F) = 0 := by
      calc (4 : F) = 2 * 2 := by norm_num
        _ = 0 := by rw [h2, zero_mul]
    have h5f : (5 : F) = 1 := by
      calc (5 : F) = 2 * 2 + 1 := by norm_num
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
    · have h12 : (1 : F) + 1 = 0 := by
        calc (1 : F) + 1 = (2 : F) := by ring
          _ = 0 := h2
      calc 1 ^ 5 + 1 ^ 3 + a * (1 ^ 4 + 1 ^ 2) + c + (1 ^ 4 + 1 ^ 2) ^ 2
          = ((1 : F) + 1) + a * ((1 : F) + 1) + c + ((1 : F) + 1) ^ 2 := by ring
        _ = c := by rw [h12]; ring
  -- `h = X * (X - 1)` in char 2, and `g` is coprime to both `X` and `X - 1`
  have hh_fac : h = X * (X - C 1) := by
    simp only [h, map_one]
    have hX := hchar (X : F[X])
    calc (X : F[X]) ^ 2 + X = X ^ 2 + X - (X + X) := by rw [hX, sub_zero]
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

/-- Exact affine `x`-coordinate count for the 2-parameter ordinary characteristic-2 genus-2 family
`y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`: whenever `¬ ∃ z : F, z² + z = 1` (i.e., `𝔽_{2^m}`
with `m` odd), `2 * |S| = |F| + 2`. -/
theorem card_filter_ordinary_split_eq [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hodd : ¬ ∃ z : F, z ^ 2 + z = 1) (a c : F) :
    let h : F[X] := X ^ 2 + X
    let f : F[X] := X ^ 5 + X ^ 3 + C a * (X ^ 4 + X ^ 2) + C c
    2 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
         #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)) =
      Fintype.card F + 2 := by
  classical
  intro h f
  have hchar : ∀ x : F, x + x = 0 := fun x => by
    calc x + x = (2 : F) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hsub_eq_add : ∀ x y : F, x - y = x + y := fun x y => by
    have : -y = y := neg_eq_iff_add_eq_zero.2 (hchar y)
    rw [sub_eq_add_neg, this]
  -- Artin-Schreier additive map φ(z) = z² + z has kernel {0, 1}, hence 2 * |im φ| = |F|.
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
  -- Since 1 ∉ im(φ), every w ∈ F satisfies w ∈ im(φ) ↔ w + 1 ∉ im(φ).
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
      have hcard_disj : #((univ.filter fun u : F => u ∈ φ.range) ∪
          (univ.filter fun u : F => u + 1 ∈ φ.range)) ≤ Fintype.card F := card_le_univ _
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
            (fun u₁ _ u₂ _ he => add_right_cancel he)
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
  have hP0 : P 0 := by
    refine ⟨c ^ (Fintype.card F / 2), ?_⟩
    simp [h, f, hsq_c]
  have hP1 : P 1 := by
    refine ⟨c ^ (Fintype.card F / 2), ?_⟩
    have h12 : (1 : F) + 1 = 0 := by
      calc (1 : F) + 1 = (2 : F) := by ring
        _ = 0 := h2
    simp only [h, f, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow]
    rw [h12, zero_mul, zero_add, hsq_c, mul_zero, add_zero, zero_add]
  have hh_inv : ∀ x : F, h.eval (x + 1) = h.eval x := fun x => by
    simp only [h, eval_add, eval_pow, eval_X]
    calc (x + 1) ^ 2 + (x + 1)
        = x ^ 2 + x + (x + x) + (1 + 1) := by ring
      _ = x ^ 2 + x := by
          rw [hchar x, add_zero, show (1 : F) + 1 = 0 by rw [show (1 : F) + 1 = 2 by ring, h2],
            add_zero]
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
      _ = #(((univ.filter P).erase 0).erase 1) + 1 + 1 := by
          rw [(card_erase_add_one h1_mem).symm]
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
          calc x = x + (1 + 1) := by rw [show (1 : F) + 1 = 0 by rw [show (1 : F) + 1 = 2 by ring, h2], add_zero]
            _ = (x + 1) + 1 := (add_assoc x 1 1).symm
            _ = 1 := by rw [h0, zero_add]
        exact hx.1.1 this
    · intro x₁ _ x₂ _ he; exact add_right_cancel he
    · intro y hy
      simp only [mem_filter, R, mem_erase, mem_univ, and_true] at hy
      have hx0 : y + 1 ≠ 0 := fun h0 => hy.1.1 (by
        calc y = y + (1 + 1) := by rw [show (1 : F) + 1 = 0 by rw [show (1 : F) + 1 = 2 by ring, h2], add_zero]
          _ = (y + 1) + 1 := (add_assoc y 1 1).symm
          _ = 1 := by rw [h0, zero_add])
      have hx1 : y + 1 ≠ 1 := fun h1 => hy.1.2 (add_right_cancel (h1.trans (zero_add 1).symm))
      refine ⟨y + 1, ?_, by rw [add_assoc, show (1 : F) + 1 = 0 by rw [show (1 : F) + 1 = 2 by ring, h2], add_zero]⟩
      simp only [mem_filter, R, mem_erase, mem_univ, and_true]
      refine ⟨⟨hx1, hx0⟩, ?_⟩
      have hf := hP_flip (y + 1) hx0 hx1
      rw [add_assoc, show (1 : F) + 1 = 0 by rw [show (1 : F) + 1 = 2 by ring, h2], add_zero] at hf
      exact hf.2 hy.2
  have hsum_R : #(R.filter P) + #(R.filter fun x => ¬ P x) = #R :=
    Finset.card_filter_add_card_filter_not (s := R) P
  have hF_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  convert (show 2 * #(univ.filter P) = Fintype.card F + 2 by omega)

end OrdinaryFamily

end HypRing

end HypRingDef

end

end SidonGenusTwoChar2Gen
