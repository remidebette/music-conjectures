module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Exact square-root Sidon sets in `(ℤ/4)^r × (ℤ/2)^(2(m-r))` from symmetric `𝔽₂`-bilinear cocycles

For any `ZMod 2`-vector space `V` and any symmetric `ZMod 2`-bilinear map
`f : V →ₗ[ZMod 2] V →ₗ[ZMod 2] V`, the pairs `(a, u) : V × V` with the twisted addition

  `(a, u) + (b, v) = (a + b, u + v + f a b)`

form an abelian group `TwistedProd f` of order `|V| ^ 2` satisfying `4 • x = 0` and
`2 • (a, u) = (0, f a a)`. When `dim V = m` and `im(a ↦ f a a)` has dimension `r`, this group has
the shape `(ℤ/4)^r × (ℤ/2)^(2(m-r))`.

* `TwistedProd.isBabaiSosSidon_graph_iff`: the graph `S = {(a, 0) : a ∈ V}` of size `|V| = √|G|`
  is a Babai–Sós Sidon set in `TwistedProd f` if and only if
  `∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v → f u v ≠ 0`.
  (The extreme cases are `r = m`, e.g., `f u v = u v` giving `W₂(𝔽_{2^m}) ≅ (ℤ/4)^m`, and
  `r = 0`, e.g., `f u v = u v² + u² v` giving `𝔽_{2^m} × 𝔽_{2^m} ≅ (ℤ/2)^(2m)`.)
* `TwistedProd.norm_eq_one_of_twistedMix_eq_zero`: for the mixed-exponent family
  `f(u, v) = (u v + u^h v^h) + α (u v² + u² v)` on a field `F` of characteristic `2` with
  `|F| = h ^ 2` (`h = 2 ^ g`), `f u u = (u + u^h) ^ 2` lies in the subfield of size `h` (so
  `G ≅ (ℤ/4)^g × (ℤ/2)^(2g)`), and any off-diagonal zero `f u (u + s) = 0` (`u ≠ 0, u ≠ s`)
  forces `(1 + α * s) ^ (h + 1) = 1` (at most `h` bad differences `s` out of `h ^ 2 - 1`).
* `TwistedProd.exists_isBabaiSosSidon_pi_zmod_four_two_prod_two_four`: an explicit exact
  `16 = √256` Babai–Sós Sidon set in `(ℤ/4)² × (ℤ/2)⁴`, built from `F₁₆ = 𝔽₂[t] / (t⁴ + t + 1)`
  with `f(u, v) = L(u) L(v) + u A(v) + A(u) v`, `L(x) = x + x⁴`, `A(x) = 13 x² + 12 x⁴ + 3 x⁸`
  (where `SidonWittSections` found no quadratic monomial section for `q = 4`).

## Sources

* Y. Zhou, *`(2ⁿ, 2ⁿ, 2ⁿ, 1)`-relative difference sets and their representations*, J. Combin. Des.
  21 (2013), 563–584, [arXiv:1203.4008](https://arxiv.org/abs/1203.4008) (the `r = m` case).
* `notes/problems/green31-sidon-plan.md` (the `(ℤ/4)^a × (ℤ/2)^(2a)` mixing testbed).
-/

@[expose] public section

open Finset

/-- The abelian group on `V × V` defined by a symmetric `ZMod 2`-bilinear `2`-cocycle
`f : V →ₗ[ZMod 2] V →ₗ[ZMod 2] V`: `(a, u) + (b, v) = (a + b, u + v + f a b)`. -/
@[ext]
structure TwistedProd {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] V →ₗ[ZMod 2] V) where
  /-- First coordinate in `V`. -/
  fst : V
  /-- Second coordinate in `V` (the carry). -/
  snd : V

namespace TwistedProd

section General

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  {f : V →ₗ[ZMod 2] V →ₗ[ZMod 2] V}

private lemma two_nsmul_eq_zero (x : V) : 2 • x = 0 := by
  rw [show (2 : ℕ) • x = ((2 : ℕ) : ZMod 2) • x from (Nat.cast_smul_eq_nsmul (ZMod 2) 2 x).symm,
    (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_smul]

private lemma add_self_eq_zero (x : V) : x + x = 0 := by
  rw [← two_nsmul]; exact two_nsmul_eq_zero x

private lemma neg_eq_self (x : V) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_eq_zero x)).symm

instance [DecidableEq V] : DecidableEq (TwistedProd f) :=
  fun a b => decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd) TwistedProd.ext_iff.symm

instance : Zero (TwistedProd f) := ⟨⟨0, 0⟩⟩
instance : Add (TwistedProd f) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd + f a.fst b.fst⟩⟩
instance : Neg (TwistedProd f) := ⟨fun a => ⟨a.fst, a.snd + f a.fst a.fst⟩⟩

@[simp] lemma fst_zero : (0 : TwistedProd f).fst = 0 := rfl
@[simp] lemma snd_zero : (0 : TwistedProd f).snd = 0 := rfl
@[simp] lemma fst_add (a b : TwistedProd f) : (a + b).fst = a.fst + b.fst := rfl
@[simp] lemma snd_add (a b : TwistedProd f) :
    (a + b).snd = a.snd + b.snd + f a.fst b.fst := rfl
@[simp] lemma fst_neg (a : TwistedProd f) : (-a).fst = a.fst := rfl
@[simp] lemma snd_neg (a : TwistedProd f) : (-a).snd = a.snd + f a.fst a.fst := rfl

/-- When `f` is symmetric, `TwistedProd f` is an abelian group of exponent dividing `4`. -/
@[instance_reducible]
def addCommGroup (hsym : ∀ u v : V, f u v = f v u) : AddCommGroup (TwistedProd f) where
  add_assoc a b c := by
    ext
    · exact add_assoc _ _ _
    · simp only [snd_add, fst_add, map_add, LinearMap.add_apply]
      abel
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by
    ext
    · exact add_comm _ _
    · simp only [snd_add, hsym a.fst b.fst]
      abel
  neg_add_cancel a := by
    ext
    · exact add_self_eq_zero _
    · simp only [snd_add, fst_neg, snd_neg]
      calc a.snd + f a.fst a.fst + a.snd + f a.fst a.fst
          = (a.snd + a.snd) + (f a.fst a.fst + f a.fst a.fst) := by abel
        _ = 0 := by rw [add_self_eq_zero, add_self_eq_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `TwistedProd f` has cardinality `|V| ^ 2`. -/
def equivProd : TwistedProd f ≃ V × V where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩

instance [Fintype V] : Fintype (TwistedProd f) := Fintype.ofEquiv _ equivProd.symm

lemma card [Fintype V] : Fintype.card (TwistedProd f) = Fintype.card V ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, sq]

lemma two_nsmul_eq (hsym : ∀ u v : V, f u v = f v u) (a : TwistedProd f) :
    let _ := addCommGroup hsym
    2 • a = ⟨0, f a.fst a.fst⟩ := by
  let _ := addCommGroup hsym
  rw [two_nsmul]
  ext
  · exact add_self_eq_zero _
  · calc a.snd + a.snd + f a.fst a.fst = 0 + f a.fst a.fst := by rw [add_self_eq_zero]
      _ = f a.fst a.fst := zero_add _

lemma four_nsmul_eq_zero (hsym : ∀ u v : V, f u v = f v u) (a : TwistedProd f) :
    let _ := addCommGroup hsym
    4 • a = 0 := by
  let _ := addCommGroup hsym
  rw [show 4 = 2 * 2 from rfl, mul_nsmul, two_nsmul_eq hsym, two_nsmul_eq hsym]
  ext <;> simp

/-- The graph `{(a, 0) : a ∈ V}` inside `TwistedProd f`. -/
def graph [Fintype V] [DecidableEq V] : Finset (TwistedProd f) :=
  univ.image fun a => ⟨a, 0⟩

lemma card_graph [Fintype V] [DecidableEq V] : #(graph (f := f)) = Fintype.card V := by
  rw [graph, card_image_of_injective _ (fun _ _ h => congrArg fst h), card_univ]

/-- **Exact `√n` Sidon criterion:** the graph `{(a, 0) : a ∈ V}` of size `|V| = √|TwistedProd f|`
is a Babai–Sós Sidon set if and only if `f` has no nonzero off-diagonal zeros. -/
theorem isBabaiSosSidon_graph_iff [Fintype V] [DecidableEq V]
    (hsym : ∀ u v : V, f u v = f v u) :
    let _ := addCommGroup hsym
    (graph (f := f)).IsBabaiSosSidon ↔ ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v → f u v ≠ 0 := by
  let _ := addCommGroup hsym
  constructor
  · intro hS u v hu hv huv hzero
    have heq : (⟨u, 0⟩ : TwistedProd f) + ⟨v, 0⟩ = ⟨u + v, 0⟩ + ⟨0, 0⟩ := by
      ext <;> simp [hzero]
    have hmem : ∀ x : V, (⟨x, 0⟩ : TwistedProd f) ∈ graph := fun x =>
      mem_image_of_mem _ (mem_univ x)
    rcases hS _ (hmem u) _ (hmem v) _ (hmem (u + v)) _ (hmem 0) heq with
      ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hv (congrArg fst h)
    · exact hu (congrArg fst h)
    · exact huv (congrArg fst h)
  · intro hnz
    simp only [Finset.IsBabaiSosSidon, graph, forall_mem_image]
    intro a _ b _ c _ d _ heq
    have hsum : a + b = c + d := congrArg fst heq
    have hcar : f a b = f c d := by simpa using congrArg snd heq
    set s := a + b
    by_cases hs : s = 0
    · have hab : a = b := by
        rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_self]
        exact hs
      have hcd : c = d := by
        rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_self]
        exact hsum.symm.trans hs
      exact .inr (.inr ⟨by rw [hab], by rw [hcd]⟩)
    · have hb : b = a + s := by
        calc b = (a + a) + b := by rw [add_self_eq_zero, zero_add]
          _ = a + (a + b) := add_assoc _ _ _
      have hd : d = c + s := by
        calc d = (c + c) + d := by rw [add_self_eq_zero, zero_add]
          _ = c + (c + d) := add_assoc _ _ _
          _ = c + s := by rw [hsum]
      have hf0 : f (a + c) (a + c + s) = 0 := by
        have hlin : f (a + c) (a + c + s) = f a (a + s) + f c (c + s) + (f a c + f c a) := by
          simp only [map_add, LinearMap.add_apply]
          abel
        rw [hlin, hsym c a, add_self_eq_zero, add_zero, ← hb, ← hd, hcar, add_self_eq_zero]
      have hne : a + c ≠ a + c + s := fun h => hs (by
        have := congrArg (· - (a + c)) h
        simpa using this.symm)
      by_cases hu : a + c = 0
      · have hac : a = c := by
          rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_self]
          exact hu
        have hbd : b = d := by rw [hb, hd, hac]
        exact .inl ⟨by rw [hac], by rw [hbd]⟩
      · by_cases hv : a + c + s = 0
        · have had : a = d := by
            rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_self, hd]
            calc a + (c + s) = a + c + s := (add_assoc _ _ _).symm
              _ = 0 := hv
          have hbc : b = c := by
            calc b = (d + d) + b := by rw [add_self_eq_zero, zero_add]
              _ = d + (a + b) := by rw [had, add_assoc]
              _ = d + (c + d) := by rw [show a + b = s from rfl, hsum]
              _ = (d + d) + c := by abel
              _ = c := by rw [add_self_eq_zero, zero_add]
          exact .inr (.inl ⟨by rw [had], by rw [hbc]⟩)
        · exact absurd hf0 (hnz (a + c) (a + c + s) hu hv hne)

end General

section MixedFamily

/-- **Mixed-exponent bad-difference bound.** Over a finite field `F` of characteristic `2` with
`|F| = h ^ 2` (`h = 2 ^ g`), the symmetric `𝔽₂`-bilinear cocycle
`f(u, v) = (u * v + u ^ h * v ^ h) + α * (u * v ^ 2 + u ^ 2 * v)` satisfies
`f u u = (u + u ^ h) ^ 2` (so its image has size `h`), and any off-diagonal zero
`f u (u + s) = 0` (`u ≠ 0, u ≠ s`) forces `(1 + α * s) ^ (h + 1) = 1` (at most `h` bad
differences `s ∈ F*` out of `h ^ 2 - 1`). -/
theorem norm_eq_one_of_twistedMix_eq_zero {F : Type*} [Field F] [CharP F 2] [Fintype F]
    {g : ℕ} (hF : Fintype.card F = (2 ^ g) ^ 2) (α s u : F)
    (hs : s ≠ 0) (hu : u ≠ 0) (hus : u ≠ s)
    (hzero : let h := 2 ^ g
      (u * (u + s) + u ^ h * (u + s) ^ h) + α * (u * (u + s) ^ 2 + u ^ 2 * (u + s)) = 0) :
    (1 + α * s) ^ (2 ^ g + 1) = 1 := by
  set h := 2 ^ g
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsq : ∀ x : F, x + x = 0 := fun x => by linear_combination x * hchar
  have hadd_pow_h : ∀ x y : F, (x + y) ^ h = x ^ h + y ^ h := fun x y => by
    exact add_pow_char_pow x y 2 g
  have hadd_sq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    linear_combination x * y * hchar
  set t : F := u / s
  have ht0 : t ≠ 0 := div_ne_zero hu hs
  have ht1 : t ≠ 1 := fun h1 => hus ((div_eq_one_iff_eq hs).1 h1)
  have hu_eq : u = s * t := (mul_div_cancel₀ u hs).symm
  have huv_eq : u + s = s * (t + 1) := by rw [hu_eq]; ring
  set z : F := t + t ^ 2
  have hz_ne : z ≠ 0 := fun hz0 => by
    have : t * (t + 1) = 0 := by linear_combination hz0
    rcases mul_eq_zero.1 this with ht | ht
    · exact ht0 ht
    · exact ht1 (by linear_combination ht - hsq 1)
  have hfactor1 : u * (u + s) = s ^ 2 * z := by
    rw [huv_eq, hu_eq]
    simp only [z]
    ring
  have hfactor2 : u ^ h * (u + s) ^ h = s ^ (2 * h) * z ^ h := by
    rw [← mul_pow, hfactor1, mul_pow, ← pow_mul]
  have hfactor3 : u * (u + s) ^ 2 + u ^ 2 * (u + s) = s ^ 3 * z := by
    rw [huv_eq, hu_eq, mul_pow, hadd_sq]
    simp only [z]
    linear_combination s ^ 3 * t ^ 3 * hchar
  dsimp only at hzero
  rw [hfactor1, hfactor2, hfactor3] at hzero
  have hz_eq : z * (s ^ (2 * h) * z ^ (h - 1)) = z * (s ^ 2 * (1 + α * s)) := by
    have hh_pos : 1 ≤ h := Nat.one_le_pow g 2 (by norm_num)
    have hpow_z : z ^ h = z * z ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
    rw [hpow_z] at hzero
    have h1 : s ^ (2 * h) * (z * z ^ (h - 1)) = -(s ^ 2 * z + α * (s ^ 3 * z)) :=
      eq_neg_of_add_eq_zero_left (by linear_combination hzero)
    have h2 : -(s ^ 2 * z + α * (s ^ 3 * z)) = s ^ 2 * z + α * (s ^ 3 * z) := by
      linear_combination -(s ^ 2 * z + α * (s ^ 3 * z)) * hchar
    rw [h2] at h1
    linear_combination h1
  have hcancel : s ^ (2 * h) * z ^ (h - 1) = s ^ 2 * (1 + α * s) :=
    mul_left_cancel₀ hz_ne hz_eq
  have hpow := congrArg (· ^ (h + 1)) hcancel
  have hz_one : (z ^ (h - 1)) ^ (h + 1) = 1 := by
    have hh_pos : 1 ≤ h := Nat.one_le_pow g 2 (by norm_num)
    have hexp : (h - 1) * (h + 1) = Fintype.card F - 1 := by
      rw [hF]
      zify [hh_pos, show 1 ≤ h ^ 2 by nlinarith]
      ring
    rw [← pow_mul, hexp]
    exact FiniteField.pow_card_sub_one_eq_one z hz_ne
  have hs_eq : (s ^ (2 * h)) ^ (h + 1) = (s ^ 2) ^ (h + 1) := by
    have hh_pos : 1 ≤ h := Nat.one_le_pow g 2 (by norm_num)
    have hs_card : s ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one s hs
    have hexp : 2 * h * (h + 1) = 2 * (h + 1) + (Fintype.card F - 1) * 2 := by
      rw [hF]
      zify [show 1 ≤ h ^ 2 by nlinarith]
      ring
    rw [← pow_mul, hexp, pow_add, pow_mul s (Fintype.card F - 1) 2, hs_card, one_pow,
      mul_one, ← pow_mul]
  rw [mul_pow, mul_pow, hz_one, mul_one, hs_eq] at hpow
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hs)) (hpow.symm.trans (mul_one _).symm)

end MixedFamily

section F16Example

/-- Elements of `𝔽₁₆ = 𝔽₂[t] / (t⁴ + t + 1)` represented as `4`-tuples of booleans. -/
@[ext]
structure F16 where
  /-- Coefficient of `1`. -/
  a0 : Bool
  /-- Coefficient of `t`. -/
  a1 : Bool
  /-- Coefficient of `t²`. -/
  a2 : Bool
  /-- Coefficient of `t³`. -/
  a3 : Bool
deriving DecidableEq

/-- Zero in `F16`. -/
def f16Zero : F16 := ⟨false, false, false, false⟩

/-- Addition (XOR) in `F16`. -/
def f16Add (x y : F16) : F16 :=
  ⟨xor x.a0 y.a0, xor x.a1 y.a1, xor x.a2 y.a2, xor x.a3 y.a3⟩

/-- Multiplication modulo `t⁴ + t + 1` in `F16`. -/
def f16Mul (x y : F16) : F16 :=
  let p0 := x.a0 && y.a0
  let p1 := xor (x.a0 && y.a1) (x.a1 && y.a0)
  let p2 := xor (xor (x.a0 && y.a2) (x.a1 && y.a1)) (x.a2 && y.a0)
  let p3 := xor (xor (x.a0 && y.a3) (x.a1 && y.a2)) (xor (x.a2 && y.a1) (x.a3 && y.a0))
  let p4 := xor (xor (x.a1 && y.a3) (x.a2 && y.a2)) (x.a3 && y.a1)
  let p5 := xor (x.a2 && y.a3) (x.a3 && y.a2)
  let p6 := x.a3 && y.a3
  ⟨xor p0 p4, xor (xor p1 p4) p5, xor (xor p2 p5) p6, xor p3 p6⟩

/-- Squaring in `F16` (`t⁴ = 1 + t`, `t⁶ = t² + t³`). -/
def f16Sq (x : F16) : F16 := ⟨xor x.a0 x.a2, x.a2, xor x.a1 x.a3, x.a3⟩

/-- Fourth power in `F16`. -/
def f16P4 (x : F16) : F16 := f16Sq (f16Sq x)

/-- Eighth power in `F16`. -/
def f16P8 (x : F16) : F16 := f16Sq (f16P4 x)

/-- `L(x) = x + x⁴`, whose image is `𝔽₄` (size `4`). -/
def f16L (x : F16) : F16 := f16Add x (f16P4 x)

/-- The linearized polynomial `A(x) = 13 x² + 12 x⁴ + 3 x⁸` over `𝔽₁₆`
(`13 = 1 + t² + t³`, `12 = t² + t³`, `3 = 1 + t`). -/
def f16A (x : F16) : F16 :=
  f16Add (f16Add (f16Mul ⟨true, false, true, true⟩ (f16Sq x))
    (f16Mul ⟨false, false, true, true⟩ (f16P4 x)))
    (f16Mul ⟨true, true, false, false⟩ (f16P8 x))

/-- The symmetric `𝔽₂`-bilinear cocycle `f(u, v) = L(u) L(v) + u A(v) + A(u) v` on `𝔽₁₆`. -/
def f16Cocycle (u v : F16) : F16 :=
  f16Add (f16Mul (f16L u) (f16L v)) (f16Add (f16Mul u (f16A v)) (f16Mul (f16A u) v))

/-- Equivalence between `F16` and `Bool × Bool × Bool × Bool`. -/
def f16Equiv : F16 ≃ Bool × Bool × Bool × Bool where
  toFun x := (x.a0, x.a1, x.a2, x.a3)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

instance : Fintype F16 := Fintype.ofEquiv _ f16Equiv.symm

lemma card_f16 : Fintype.card F16 = 16 := by
  rw [Fintype.card_congr f16Equiv]; decide

instance : Zero F16 := ⟨f16Zero⟩
instance : Add F16 := ⟨f16Add⟩
instance : Neg F16 := ⟨id⟩

lemma f16_add_assoc : ∀ a b c : F16, f16Add (f16Add a b) c = f16Add a (f16Add b c) := fun a b c => by
  ext <;> simp [f16Add]
lemma f16_zero_add : ∀ a : F16, f16Add f16Zero a = a := fun a => by
  ext <;> simp [f16Add, f16Zero]
lemma f16_add_zero : ∀ a : F16, f16Add a f16Zero = a := fun a => by
  ext <;> simp [f16Add, f16Zero]
lemma f16_add_comm : ∀ a b : F16, f16Add a b = f16Add b a := fun a b => by
  ext <;> simp [f16Add, Bool.xor_comm]
lemma f16_add_self : ∀ a : F16, f16Add a a = f16Zero := fun a => by
  ext <;> simp [f16Add, f16Zero]

instance : AddCommGroup F16 where
  add_assoc := f16_add_assoc
  zero_add := f16_zero_add
  add_zero := f16_add_zero
  add_comm := f16_add_comm
  neg_add_cancel := f16_add_self
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma f16_two_nsmul : ∀ a : F16, 2 • a = 0 := fun a => by
  rw [two_nsmul]; exact f16_add_self a

instance : Module (ZMod 2) F16 := AddCommGroup.zmodModule f16_two_nsmul

private lemma f16Mul_comm : ∀ u v : F16, f16Mul u v = f16Mul v u := by decide

private lemma xor_shuffle : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

private lemma f16Mul_add_right : ∀ u v₁ v₂ : F16,
    f16Mul u (f16Add v₁ v₂) = f16Add (f16Mul u v₁) (f16Mul u v₂) := fun u v₁ v₂ => by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  ext <;> simp only [f16Mul, f16Add, Bool.and_xor_distrib_left] <;> ac_rfl

private lemma f16Mul_add_left : ∀ u₁ u₂ v : F16,
    f16Mul (f16Add u₁ u₂) v = f16Add (f16Mul u₁ v) (f16Mul u₂ v) := fun u₁ u₂ v => by
  rw [f16Mul_comm, f16Mul_add_right, f16Mul_comm v u₁, f16Mul_comm v u₂]

private lemma f16Sq_add : ∀ x y : F16, f16Sq (f16Add x y) = f16Add (f16Sq x) (f16Sq y) := fun x y => by
  ext <;> simp [f16Sq, f16Add] <;> cases x.a0 <;> cases x.a1 <;> cases x.a2 <;> cases x.a3 <;>
    cases y.a0 <;> cases y.a1 <;> cases y.a2 <;> cases y.a3 <;> rfl

private lemma f16P4_add : ∀ x y : F16, f16P4 (f16Add x y) = f16Add (f16P4 x) (f16P4 y) :=
  fun x y => by simp only [f16P4, f16Sq_add]

private lemma f16P8_add : ∀ x y : F16, f16P8 (f16Add x y) = f16Add (f16P8 x) (f16P8 y) :=
  fun x y => by simp only [f16P8, f16Sq_add, f16P4_add]

lemma f16L_add : ∀ x y : F16, f16L (f16Add x y) = f16Add (f16L x) (f16L y) := fun x y => by
  simp only [f16L, f16P4_add]
  exact xor_f16 x (f16P4 x) y (f16P4 y)
where
  xor_f16 (a b c d : F16) : f16Add (f16Add a c) (f16Add b d) = f16Add (f16Add a b) (f16Add c d) := by
    ext <;> exact xor_shuffle _ _ _ _

private lemma f16A_add : ∀ x y : F16, f16A (f16Add x y) = f16Add (f16A x) (f16A y) := fun x y => by
  have hsh : ∀ a b c d : F16,
      f16Add (f16Add a c) (f16Add b d) = f16Add (f16Add a b) (f16Add c d) := fun a b c d => by
    ext <;> exact xor_shuffle _ _ _ _
  simp only [f16A, f16Sq_add, f16P4_add, f16P8_add, f16Mul_add_right, hsh]

lemma f16Cocycle_symm : ∀ u v : F16, f16Cocycle u v = f16Cocycle v u := fun u v => by
  simp only [f16Cocycle, f16Mul_comm (f16L u), f16Mul_comm u (f16A v), f16Mul_comm (f16A u) v]
  ext <;> simp only [f16Add, Bool.xor_comm]

lemma f16Cocycle_add_right :
    ∀ u v₁ v₂ : F16, f16Cocycle u (v₁ + v₂) = f16Cocycle u v₁ + f16Cocycle u v₂ := fun u v₁ v₂ => by
  change f16Cocycle u (f16Add v₁ v₂) = f16Add (f16Cocycle u v₁) (f16Cocycle u v₂)
  simp only [f16Cocycle, f16L_add, f16A_add, f16Mul_add_right]
  change (f16Mul (f16L u) (f16L v₁) + f16Mul (f16L u) (f16L v₂)) +
      ((f16Mul u (f16A v₁) + f16Mul u (f16A v₂)) + (f16Mul (f16A u) v₁ + f16Mul (f16A u) v₂)) =
    (f16Mul (f16L u) (f16L v₁) + (f16Mul u (f16A v₁) + f16Mul (f16A u) v₁)) +
      (f16Mul (f16L u) (f16L v₂) + (f16Mul u (f16A v₂) + f16Mul (f16A u) v₂))
  abel

lemma f16Cocycle_add_left :
    ∀ u₁ u₂ v : F16, f16Cocycle (u₁ + u₂) v = f16Cocycle u₁ v + f16Cocycle u₂ v := fun u₁ u₂ v => by
  rw [f16Cocycle_symm, f16Cocycle_add_right, f16Cocycle_symm v u₁, f16Cocycle_symm v u₂]

lemma f16Cocycle_zero_right : ∀ u : F16, f16Cocycle u 0 = 0 := by decide
lemma f16Cocycle_zero_left : ∀ v : F16, f16Cocycle 0 v = 0 := by decide

lemma f16Cocycle_nz :
    ∀ u v : F16, u ≠ 0 → v ≠ 0 → u ≠ v → f16Cocycle u v ≠ 0 := by decide

/-- `f16Cocycle` bundled as a `ZMod 2`-bilinear map `F16 →ₗ[ZMod 2] F16 →ₗ[ZMod 2] F16`. -/
def f16Bilin : F16 →ₗ[ZMod 2] F16 →ₗ[ZMod 2] F16 where
  toFun u :=
    { toFun := fun v => f16Cocycle u v
      map_add' := f16Cocycle_add_right u
      map_smul' := fun c v => by
        fin_cases c
        · change f16Cocycle u ((0 : ZMod 2) • v) = (0 : ZMod 2) • f16Cocycle u v
          rw [zero_smul, zero_smul, f16Cocycle_zero_right]
        · change f16Cocycle u ((1 : ZMod 2) • v) = (1 : ZMod 2) • f16Cocycle u v
          rw [one_smul, one_smul] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    exact f16Cocycle_add_left u₁ u₂ v
  map_smul' c u := by
    apply LinearMap.ext; intro v
    fin_cases c
    · change f16Cocycle ((0 : ZMod 2) • u) v = (0 : ZMod 2) • f16Cocycle u v
      rw [zero_smul, zero_smul, f16Cocycle_zero_left]
    · change f16Cocycle ((1 : ZMod 2) • u) v = (1 : ZMod 2) • f16Cocycle u v
      rw [one_smul, one_smul]

/-- Explicit `AddCommGroup` on `TwistedProd f16Bilin`. -/
@[instance_reducible]
def f16TwistedGroup : AddCommGroup (TwistedProd f16Bilin) :=
  addCommGroup f16Cocycle_symm

/-- Explicit isomorphism `((ℤ/4)² × (ℤ/2)⁴) ≃+ TwistedProd f16Bilin`.
The generators are `g0 = (t, 0)`, `g1 = (t³, 0)` (both of order `4`, with `2 g0 = (0, 1)` and
`2 g1 = (0, t + t²)` spanning `im(f(x, x)) = 𝔽₄`), `g2 = (1, 0)`, `g3 = (t + t², 0)` (in `ker L`,
of order `2`), and `g4 = (0, t)`, `g5 = (0, t³)` (completing the carry subgroup `{0} × 𝔽₁₆`). -/
noncomputable def piZModFourTwoProdTwoFourEquiv :
    ((Fin 2 → ZMod 4) × (Fin 4 → ZMod 2)) ≃+ TwistedProd f16Bilin := by
  let _ := f16TwistedGroup
  let g0 : TwistedProd f16Bilin := ⟨⟨false, true, false, false⟩, 0⟩   -- (t, 0)
  let g1 : TwistedProd f16Bilin := ⟨⟨false, false, false, true⟩, 0⟩   -- (t³, 0)
  let g2 : TwistedProd f16Bilin := ⟨⟨true, false, false, false⟩, 0⟩   -- (1, 0)
  let g3 : TwistedProd f16Bilin := ⟨⟨false, true, true, false⟩, 0⟩    -- (t + t², 0)
  let g4 : TwistedProd f16Bilin := ⟨0, ⟨false, true, false, false⟩⟩   -- (0, t)
  let g5 : TwistedProd f16Bilin := ⟨0, ⟨false, false, false, true⟩⟩   -- (0, t³)
  have h4 : ∀ (x y : ZMod 4) (g : TwistedProd f16Bilin),
      (x + y).val • g = x.val • g + y.val • g := fun x y g => by
    rw [ZMod.val_add, ← add_nsmul]
    have hmod := Nat.div_add_mod (x.val + y.val) 4
    conv_rhs => rw [← hmod, add_nsmul, mul_nsmul, four_nsmul_eq_zero f16Cocycle_symm g,
      nsmul_zero, zero_add]
  have h2 : ∀ (x y : ZMod 2) (g : TwistedProd f16Bilin), 2 • g = 0 →
      (x + y).val • g = x.val • g + y.val • g := fun x y g hg => by
    rw [ZMod.val_add, ← add_nsmul]
    have hmod := Nat.div_add_mod (x.val + y.val) 2
    conv_rhs => rw [← hmod, add_nsmul, mul_nsmul, hg, nsmul_zero, zero_add]
  have hg2 : 2 • g2 = 0 := by rw [two_nsmul_eq f16Cocycle_symm]; decide
  have hg3 : 2 • g3 = 0 := by rw [two_nsmul_eq f16Cocycle_symm]; decide
  have hg4 : 2 • g4 = 0 := by rw [two_nsmul_eq f16Cocycle_symm]; decide
  have hg5 : 2 • g5 = 0 := by rw [two_nsmul_eq f16Cocycle_symm]; decide
  let φ : (Fin 2 → ZMod 4) × (Fin 4 → ZMod 2) →+ TwistedProd f16Bilin :=
    { toFun := fun p =>
        (p.1 0).val • g0 + (p.1 1).val • g1 +
        (p.2 0).val • g2 + (p.2 1).val • g3 +
        (p.2 2).val • g4 + (p.2 3).val • g5
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h4, h2 _ _ _ hg2, h2 _ _ _ hg3,
          h2 _ _ _ hg4, h2 _ _ _ hg5]
        abel }
  have hker : ∀ p : (Fin 2 → ZMod 4) × (Fin 4 → ZMod 2), φ p = 0 → p = 0 := by
    have hfst : ∀ p : (Fin 2 → ZMod 4) × (Fin 4 → ZMod 2),
        (φ p).fst = (p.1 0).val • g0.fst + (p.1 1).val • g1.fst +
          (p.2 0).val • g2.fst + (p.2 1).val • g3.fst := fun p => by
      have h0 : ∀ (n : ℕ) (g : TwistedProd f16Bilin), (n • g).fst = n • g.fst := fun n g => by
        induction n with
        | zero => simp
        | succ n ih => simp [succ_nsmul, ih]
      simp [φ, h0, g4, g5]
    intro p hp
    have hL : ∀ p : (Fin 2 → ZMod 4) × (Fin 4 → ZMod 2),
        f16L (φ p).fst = f16L ((p.1 0).val • g0.fst + (p.1 1).val • g1.fst) := by
      intro p; rw [hfst]
      have hz2 : f16L g2.fst = 0 := by decide
      have hz3 : f16L g3.fst = 0 := by decide
      have hsm : ∀ (n : ℕ) (x : F16), f16L (n • x) = n • f16L x := fun n x => by
        induction n with
        | zero => change f16L 0 = 0; decide
        | succ n ih => rw [succ_nsmul, succ_nsmul, show f16L (n • x + x) =
            f16L (n • x) + f16L x from f16L_add _ _, ih]
      simp only [show ∀ x y : F16, f16L (x + y) = f16L x + f16L y from f16L_add,
        hsm, hz2, hz3, nsmul_zero, add_zero]
    have hp1_even : (p.1 0).val % 2 = 0 ∧ (p.1 1).val % 2 = 0 := by
      have := congrArg (fun x => f16L x.fst) hp
      rw [hL] at this
      change f16L ((p.1 0).val • g0.fst + (p.1 1).val • g1.fst) = 0 at this
      have h0 : ∀ (n : ℕ) (x : F16), n • x = (n % 2) • x := fun n x => by
        have hmod := Nat.div_add_mod n 2
        conv_lhs => rw [← hmod, add_nsmul, mul_nsmul, f16_two_nsmul, nsmul_zero, zero_add]
      rw [h0 (p.1 0).val, h0 (p.1 1).val] at this
      have ha := Nat.mod_lt (p.1 0).val (by norm_num : 0 < 2)
      have hb := Nat.mod_lt (p.1 1).val (by norm_num : 0 < 2)
      revert this; generalize (p.1 0).val % 2 = a at ha ⊢
      generalize (p.1 1).val % 2 = b at hb ⊢
      interval_cases a <;> interval_cases b <;> decide
    have hp2_01 : p.2 0 = 0 ∧ p.2 1 = 0 := by
      have hfp := congrArg fst hp
      rw [hfst] at hfp
      have h0 : ∀ (n : ℕ) (x : F16), n • x = (n % 2) • x := fun n x => by
        have hmod := Nat.div_add_mod n 2
        conv_lhs => rw [← hmod, add_nsmul, mul_nsmul, f16_two_nsmul, nsmul_zero, zero_add]
      rw [h0 (p.1 0).val, hp1_even.1, h0 (p.1 1).val, hp1_even.2] at hfp
      simp only [zero_nsmul, zero_add] at hfp
      have h20 : (p.2 0).val < 2 := ZMod.val_lt _
      have h21 : (p.2 1).val < 2 := ZMod.val_lt _
      have : (p.2 0).val = 0 ∧ (p.2 1).val = 0 := by
        revert hfp; generalize (p.2 0).val = c at h20 ⊢
        generalize (p.2 1).val = d at h21 ⊢
        interval_cases c <;> interval_cases d <;> decide
      exact ⟨(ZMod.val_eq_zero _).1 this.1, (ZMod.val_eq_zero _).1 this.2⟩
    have hp_rest : p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.2 2 = 0 ∧ p.2 3 = 0 := by
      have hfp := hp
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hp2_01.1, hp2_01.2,
        ZMod.val_zero, zero_nsmul, add_zero] at hfp
      have hv0 : (p.1 0).val = 2 * ((p.1 0).val / 2) := by omega
      have hv1 : (p.1 1).val = 2 * ((p.1 1).val / 2) := by omega
      have hk0 : (p.1 0).val / 2 < 2 := by have := ZMod.val_lt (p.1 0); omega
      have hk1 : (p.1 1).val / 2 < 2 := by have := ZMod.val_lt (p.1 1); omega
      have hk2 : (p.2 2).val < 2 := ZMod.val_lt _
      have hk3 : (p.2 3).val < 2 := ZMod.val_lt _
      rw [hv0, hv1, mul_nsmul, mul_nsmul, two_nsmul_eq f16Cocycle_symm,
        two_nsmul_eq f16Cocycle_symm] at hfp
      have hsadd : ∀ (x y : F16), (⟨0, x⟩ + ⟨0, y⟩ : TwistedProd f16Bilin) = ⟨0, x + y⟩ :=
        fun x y => by ext <;> simp
      have hstep : ∀ (n : ℕ) (x : F16),
          n • (⟨0, x⟩ : TwistedProd f16Bilin) = ⟨0, n • x⟩ := fun n x => by
        induction n with
        | zero => ext <;> simp
        | succ n ih => rw [succ_nsmul, ih, hsadd, ← succ_nsmul]
      have hsnd_eq :
          ((p.1 0).val / 2) • f16Cocycle g0.fst g0.fst +
          ((p.1 1).val / 2) • f16Cocycle g1.fst g1.fst +
          (p.2 2).val • g4.snd + (p.2 3).val • g5.snd = 0 := by
        rw [hstep, hstep, hstep, hstep, hsadd, hsadd, hsadd] at hfp
        exact congrArg snd hfp
      have hall : (p.1 0).val / 2 = 0 ∧ (p.1 1).val / 2 = 0 ∧
          (p.2 2).val = 0 ∧ (p.2 3).val = 0 := by
        revert hsnd_eq
        generalize (p.1 0).val / 2 = k0 at hk0 ⊢
        generalize (p.1 1).val / 2 = k1 at hk1 ⊢
        generalize (p.2 2).val = k2 at hk2 ⊢
        generalize (p.2 3).val = k3 at hk3 ⊢
        interval_cases k0 <;> interval_cases k1 <;> interval_cases k2 <;> interval_cases k3 <;>
          decide
      refine ⟨(ZMod.val_eq_zero _).1 (by omega), (ZMod.val_eq_zero _).1 (by omega),
        (ZMod.val_eq_zero _).1 hall.2.2.1, (ZMod.val_eq_zero _).1 hall.2.2.2⟩
    ext i
    · fin_cases i
      · exact hp_rest.1
      · exact hp_rest.2.1
    · fin_cases i
      · exact hp2_01.1
      · exact hp2_01.2
      · exact hp_rest.2.2.1
      · exact hp_rest.2.2.2
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 hker
  have hcard : Fintype.card ((Fin 2 → ZMod 4) × (Fin 4 → ZMod 2)) =
      Fintype.card (TwistedProd f16Bilin) := by
    rw [card, card_f16]
    simp [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  exact AddEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)

/-- **Exact `16 = √256` Babai–Sós Sidon set in `(ℤ/4)² × (ℤ/2)⁴`.**
Obtained from the symmetric `𝔽₂`-bilinear cocycle `f(u, v) = L(u) L(v) + u A(v) + A(u) v` on
`𝔽₁₆ = 𝔽₂[t] / (t⁴ + t + 1)` with `L(x) = x + x⁴` and `A(x) = 13 x² + 12 x⁴ + 3 x⁸`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_two_prod_two_four :
    ∃ S : Finset ((Fin 2 → ZMod 4) × (Fin 4 → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 16 := by
  let _ := f16TwistedGroup
  have hS : (graph (f := f16Bilin)).IsBabaiSosSidon :=
    (isBabaiSosSidon_graph_iff (f := f16Bilin) f16Cocycle_symm).2 f16Cocycle_nz
  let e := piZModFourTwoProdTwoFourEquiv.symm
  refine ⟨(graph (f := f16Bilin)).image e, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, card_graph, card_f16]

end F16Example

end TwistedProd
