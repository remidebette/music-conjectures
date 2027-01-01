module

public import Mathlib.Algebra.Ring.Parity
public import Cui.A11.TreeBridge

/-!
# Inverting the odd character matrix over the coefficient ring

If all branches have odd arity, every denominator is odd. The inverse
constructed over the larger field therefore already has entries in the
coefficient ring whenever odd integers and the character entries are units.
This avoids a separate norm or determinant argument.
-/

@[expose] public section

namespace A11.Tree

open Finset Matrix A11.Lift

variable {X Y A 𝕜 : Type*} [Fintype Y] [Field 𝕜]

/-- Unary steps or full steps of odd arity. -/
def Node.oddBranches {K : Matrix X Y 𝕜} {y : Y} :
    {U : Finset X} → {V : Finset Y} → Node K y U V → Prop
  | _, _, .leaf _ => True
  | _, _, .split _ _ _ n _ _ _ _ child => Odd n ∧ ∀ i, (child i).oddBranches

theorem Node.odd_denom {K : Matrix X Y 𝕜} {y : Y} {U : Finset X} {V : Finset Y}
    (t : Node K y U V) (ho : t.oddBranches) (x : X) : Odd (t.denom x) := by
  induction t with
  | leaf => exact odd_one
  | split U V W n hn d hs hp ch ih =>
    rw [oddBranches] at ho
    exact ho.1.mul (ih (d x) (ho.2 (d x)))

variable [CommRing A] [Fintype X] [DecidableEq X] [DecidableEq Y] [CharZero 𝕜]

/-- Odd denominators and unit entries suffice for an actual two-sided inverse
over A. The character field is only used to check the tree computations. -/
theorem odd_inverse (φ : A →+* 𝕜) (hφ : Function.Injective φ)
    (ho : ∀ d : ℕ, Odd d → IsUnit (d : A)) (K : Matrix X Y A)
    (hu : ∀ x y, IsUnit (K x y)) (hcard : Fintype.card X = Fintype.card Y)
    (trees : ∀ y, Node (K.map φ) y univ {y}) (ht : ∀ y, (trees y).oddBranches) :
    ∃ L : Matrix Y X A, L * K = 1 ∧ K * L = 1 ∧ L.map φ = dual trees := by
  have hk (x : X) (y : Y) : K.map φ x y ≠ 0 := ((hu x y).map φ).ne_zero
  have hd (y : Y) (x : X) : IsUnit (((trees y).denom x : A) * K x y) :=
    (ho _ ((trees y).odd_denom (ht y) x)).mul (hu x y)
  choose l hl using fun y x ↦ isUnit_iff_exists_inv.mp (hd y x)
  let L := Matrix.of l
  have hL : L.map φ = dual trees := by
    ext y x
    have hd' : ((trees y).denom x : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr ((trees y).denom_ne x)
    have hw := congrArg φ (hl y x)
    rw [map_mul, map_mul, map_natCast, map_one] at hw
    apply mul_left_cancel₀ (mul_ne_zero hd' (hk x y))
    calc
      _ = 1 := hw
      _ = _ := by
        change 1 = _ * ((trees y).weight x / K.map φ x y)
        rw [Node.weight, div_eq_mul_inv, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero hd' (hk x y))]
  obtain ⟨hlk, hkl⟩ := dual_inverse trees hk hcard
  refine ⟨L, ?_, ?_, hL⟩
  · apply Matrix.map_injective hφ
    simp only [Matrix.map_mul, hL, hlk, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · apply Matrix.map_injective hφ
    simp only [Matrix.map_mul, hL, hkl, Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- All coefficient-ring inputs to the area argument that come from the
odd tree, without assuming that K is invertible or orthogonal. -/
theorem odd_rectangles (φ : A →+* 𝕜) (hφ : Function.Injective φ)
    (ho : ∀ d : ℕ, Odd d → IsUnit (d : A)) (K : Matrix X Y A)
    (hu : ∀ x y, IsUnit (K x y)) (hcard : Fintype.card X = Fintype.card Y)
    (trees : ∀ y, Node (K.map φ) y univ {y}) (ht : ∀ y, (trees y).oddBranches)
    (hc : ∀ y U V, (trees y).visits U V →
      Factors (K.map φ) U V ∧ Through (K.map φ) U V ∧ Through (K.map φ)ᵀ V U) :
    ∃ L : Matrix Y X A, L * K = 1 ∧ K * L = 1 ∧
      (∀ x y, ((trees y).denom x : A) * (L y x * K x y) = 1) ∧
      ∀ y U V, (trees y).visits U V →
        Commute (diagonal (bit A U)) (transport K L (bit A V)) ∧
        trace (diagonal (bit A U) * transport K L (bit A V)) = 1 := by
  obtain ⟨L, hl, hr, _⟩ := odd_inverse φ hφ ho K hu hcard trees ht
  have hk (x : X) (y : Y) : K x y ≠ 0 := by
    intro hz
    exact ((hu x y).map φ).ne_zero ((congrArg φ hz).trans (map_zero φ))
  exact ⟨L, hl, hr, descend φ hφ K L hl hr hk trees hc⟩

end A11.Tree
