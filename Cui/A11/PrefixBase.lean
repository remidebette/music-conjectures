module

public import Cui.A11.LocalCubic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Independent primitive substitutions on two axes

The two root orders are independent, even for arbitrary natural labels.
An inverse transpose is always evaluated at the inverse roots.
-/

@[expose] public section

namespace A11.Prefix

variable {I J K : Type*} [Field K]

def wave (a b : K) (x y : ℕ) : K := a ^ (x * y) * b ^ (x * y)

def matrix (X : I → ℕ) (Y : J → ℕ) (a b : K) : Matrix I J K :=
  Matrix.of fun x y => wave a b (X x) (Y y)

def piece (X : I → ℕ) (p h : ℕ) (x : I) : Set I :=
  {z | X z % p^h = X x % p^h}

theorem matrix_apply (X : I → ℕ) (Y : J → ℕ) (a b : K) (x : I) (y : J) :
    matrix X Y a b x y = wave a b (X x) (Y y) := rfl

theorem mem_piece (X : I → ℕ) (p h : ℕ) (x z : I) :
    z ∈ piece X p h x ↔ X z % p^h = X x % p^h := Iff.rfl

/-- Orthogonality of different rows, simultaneously at every independent pair
of primitive roots. Interchange X and Y to state the column version. -/
def Rows (K : Type*) [Field K] [Fintype J] (X : I → ℕ) (Y : J → ℕ) (p r q s : ℕ) : Prop :=
  ∀ a b : K, IsPrimitiveRoot a (p ^ r) → IsPrimitiveRoot b (q ^ s) →
    ∀ x z : I, x ≠ z → (∑ j, matrix X Y a b x j * matrix Y X a⁻¹ b⁻¹ j z) = 0

end A11.Prefix
