module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Length

/-!
# A table of the roots of `F₄`

Finite checks on the 24 positive roots of `F₄`, numbered as in Tau Ceti's `DynkinType.f4Root`,
for the commutators of root groups in characteristic 2. `rootCode` sends a root to an integer, so
that the sums of positive roots can be read on integers.

N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Springer, 2002, Plate VIII.
-/

@[expose] public section

namespace TauCeti.F4ShortRoot

open DynkinType

/-- The coordinates of a root on the simple roots, as the digits in base 16 of an integer. -/
def rootCode : Fin 48 → ℤ :=
  ![1, 16, 256, 4096, 4352, 272, 4368, 528, 4624, 8720, 17, 273,
    4369, 529, 4625, 8721, 545, 4641, 8737, 4897, 8993, 9249, 9265, 9266,
    -1, -16, -256, -4096, -4352, -272, -4368, -528, -4624, -8720, -17, -273,
    -4369, -529, -4625, -8721, -545, -4641, -8737, -4897, -8993, -9249, -9265, -9266]

/-- The squared lengths of the roots: Tau Ceti's `f4Length`, with a table that computes. -/
def rootLen : Fin 48 → ℤ :=
  ![2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1,
    1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2,
    2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1,
    1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2]

theorem rootLen_eq : rootLen = f4Length := f4Length_def.symm

/-- The root `k` occurs in the commutator of the root groups of `i` and `j`, in characteristic 2. -/
def isComb (i j k : Fin 48) : Bool :=
  (rootCode k = rootCode i + rootCode j ∧ ¬(rootLen i = rootLen j ∧ rootLen k ≠ rootLen i)) ∨
    rootCode k = 2 * rootCode i + rootCode j ∨ rootCode k = rootCode i + 2 * rootCode j

theorem isComb_iff {i j k : Fin 48} : isComb i j k ↔
    (rootCode k = rootCode i + rootCode j ∧ ¬(rootLen i = rootLen j ∧ rootLen k ≠ rootLen i)) ∨
      rootCode k = 2 * rootCode i + rootCode j ∨ rootCode k = rootCode i + 2 * rootCode j :=
  decide_eq_true_iff

theorem rootCode_pos_iff (i : Fin 48) : 0 < rootCode i ↔ (i : ℕ) < 24 := by
  decide +kernel +revert

theorem rootCode_injective : Function.Injective rootCode := by
  decide +kernel

theorem rootCode_eq (i : Fin 48) : rootCode i =
    9266 * f4Root i 0 + 18531 * f4Root i 1 + 13890 * f4Root i 2 + 8993 * f4Root i 3 := by
  decide +kernel +revert

theorem rootCode_eq_add {i j k : Fin 48} (h : f4Root k = f4Root i + f4Root j) :
    rootCode k = rootCode i + rootCode j := by
  simp only [rootCode_eq, h, Pi.add_apply]; ring

theorem f4Root_eq_add : ∀ i j k : Fin 48, (i : ℕ) < 24 → (j : ℕ) < 24 →
    rootCode k = rootCode i + rootCode j → f4Root k = f4Root i + f4Root j := by
  decide +kernel

/-- If the sum of two positive roots is a root, their difference is not, but for two short roots
with a long sum. -/
theorem rootCode_ne_sub : ∀ i j k : Fin 48, (i : ℕ) < 24 → (j : ℕ) < 24 →
    rootCode k = rootCode i + rootCode j → ¬(rootLen i = rootLen j ∧ rootLen k ≠ rootLen i) →
      ∀ m, rootCode m ≠ rootCode j - rootCode i := by
  decide +kernel

theorem exists_f4Root_eq_sub : ∀ i j k : Fin 48, (i : ℕ) < 24 → (j : ℕ) < 24 →
    rootCode k = rootCode i + rootCode j → (rootLen i = rootLen j ∧ rootLen k ≠ rootLen i) →
      ∃ m, f4Root m = f4Root j - f4Root i := by
  decide +kernel

end TauCeti.F4ShortRoot
