module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.FieldTheory.Finite.Basic
public import PaperLib.Combinatorics.Additive.Sidon

/-!
# The parabola is a Sidon set in the sense of Babai and Sós

In the plane `F × F` over a finite field `F` of odd characteristic, the `|F|` points `(x, x ^ 2)`
form a Sidon set, so the group `F × F` of order `|F| ^ 2` has one whose size is the square root of
the order. PaperLib proves the strict Sidon property (`Set.isAddSidon_parabolaSidon`) and the count
(`Finset.card_parabolaSidonFinset`). This file reads them with Tau Ceti's `Finset.IsSidon` and with
the notion of Babai and Sós, `Finset.IsBabaiSosSidon`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Proposition 5.1 p. 106, odd case.

## Lean: what exists

* PaperLib (AI-written and agent-reviewed), `PaperLib/Combinatorics/Additive/Sidon.lean`:
  `Set.IsAddSidon`, `Finset.parabolaSidonFinset`, `Set.isAddSidon_parabolaSidon`. Tau Ceti has the
  Erdős–Turán set of natural numbers built from the parabola modulo a prime
  (`TauCeti.isSidon_erdosTuranSet`), not the parabola in `F × F`.
-/

@[expose] public section

namespace Finset

/-- PaperLib's additive Sidon sets, on a finite set, are Tau Ceti's Sidon sets. -/
theorem isAddSidon_coe_iff_isSidon {G : Type*} [AddCommMonoid G] {A : Finset G} :
    Set.IsAddSidon (A : Set G) ↔ A.IsSidon := by
  simp only [Set.isAddSidon_iff, isSidon_iff, mem_coe]

variable (F : Type*) [Field F] [Fintype F]

/-- The parabola `{(x, x ^ 2)}` over a finite field of odd characteristic is a strict Sidon set
of `F × F`. -/
theorem isSidon_parabolaSidonFinset (hF : ringChar F ≠ 2) : (parabolaSidonFinset F).IsSidon := by
  rw [← isAddSidon_coe_iff_isSidon, coe_parabolaSidonFinset]
  exact Set.isAddSidon_parabolaSidon (Ring.two_ne_zero hF)

/-- **Babai and Sós, odd case.** Over a finite field `F` of odd characteristic, `F × F` has a Sidon
set in the sense of Babai and Sós with `|F|` elements, the parabola `{(x, x ^ 2)}`. -/
theorem isBabaiSosSidon_parabolaSidonFinset (hF : ringChar F ≠ 2) :
    (parabolaSidonFinset F).IsBabaiSosSidon ∧ #(parabolaSidonFinset F) = Fintype.card F :=
  ⟨(isSidon_parabolaSidonFinset F hF).isBabaiSosSidon, card_parabolaSidonFinset⟩

end Finset
