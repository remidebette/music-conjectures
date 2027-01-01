module

public import Cui.A11.States

@[expose] public section

namespace A11.Sync
open Prefix

variable {I J : Type*} [Fintype J]

def Boundary (K : Type*) [Field K] (X : I → ℕ) (Y : J → ℕ)
    (x : I) (y : J) (p r q h u t v : ℕ) : Prop :=
  ∃ w ∈ piece X q u x ∩ piece X p h x, w ∉ piece X p (h+1) x ∧
    ∃ a : K, IsPrimitiveRoot a (p^r) ∧
      total (piece Y p t y ∩ piece Y q v y) (pure X Y x y a w) ≠ 0

end A11.Sync
