module

public import MusicConjectures.Paths.SmallLayers

/-!
# Six neighbours, small cyclic layers in any finite commutative group

`SmallLayers.lean` settles layers of 5 to 16 places by certificates that the kernel checks, for the
steps of a note clock. The certificates speak of the layer only, so they serve whenever the layer is
cyclic, whatever the group.

**`LayerStages.isHamiltonDecomposableInto_of_small_layers`**: `a` and `e` generate a finite
commutative group, and `e` has order `N`, from 5 to 16. The steps are `a`, `p e` and `q e`. The
multiples of `e` are one layer of `x ≥ 3`, and `x a = r e`. The steps `a` alone make `gcd r N`
tours, from 2 to `2 x - 1`. Then there are three Hamilton cycles, unless parity stands in the way:
`N` even, `p` and `q` odd, `r` and `x` even.

When the steps `a` make one tour, `a` generates the group (`DeanSix.lean`). The preprint of Q. Peng
and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph ColourSwitch

/-- **Six neighbours, small cyclic layers**, in any finite commutative group. -/
theorem isHamiltonDecomposableInto_of_small_layers {A : Type*} [AddCommGroup A] [Finite A]
    {a e : A} {N p q x r : ℕ} (he : addOrderOf e = N) (hA : Nat.card A = x * N)
    (gen : AddSubgroup.closure {a, e} = ⊤) (ha : x • a = r • e) (hx : 3 ≤ x) (hN : N ≤ 16)
    (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N) (hg : Nat.gcd (Nat.gcd p q) N = 1)
    (h2 : 2 ≤ Nat.gcd r N) (h : Nat.gcd r N ≤ 2 * x - 1)
    (par : ¬ (Even N ∧ Odd p ∧ Odd q ∧ Even r ∧ Even x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, p • e, q • e}) 3 := by
  have a0 : a ≠ 0 := by
    rintro rfl
    have h1 : AddSubgroup.zmultiples e = ⊤ := by
      rw [← gen, AddSubgroup.closure_insert_zero, AddSubgroup.zmultiples_eq_closure]
    have h3 : Nat.card A = N := by
      rw [← he, ← Nat.card_zmultiples, h1, AddSubgroup.card_top]
    rw [h3] at hA
    nlinarith
  obtain ⟨ψ⟩ := exists_iso_of_order he hA gen ha hp hpq hq (by omega) a0
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1
    (settles_le (by omega) hN p q r x hx hp hpq hq hg h2 h par)

end LayerStages
