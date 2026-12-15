module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import PaperLib.Combinatorics.ChipFiring.CriticalGroup

/-!
# The sandpile group of the triads and of the notes: where the factor three comes from

The sandpile group (critical group, graph Jacobian) of a connected graph is the torsion of the
cokernel of its Laplacian, and its order is the number of spanning trees. Both are in PaperLib:
`SimpleGraph.criticalGroup` is `(G.lapMatrix ℤ).intCriticalGroup`, and
`SimpleGraph.Connected.natCard_criticalGroup_eq_spanningTreeCount` is Kirchhoff's order formula
(PaperLib files `PaperLib/Combinatorics/ChipFiring/CriticalGroup.lean` and
`PaperLib/LinearAlgebra/Matrix/CofactorCriticalGroup.lean` — notably
`Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe`, used in `threeTimes` for the cofactor
determinant reduction — at release v4.36.0; AI-written and agent-reviewed). The
result goes back to N. Biggs, *Chip-firing and the critical group of a graph*, J. Algebraic
Combin. 9 (1999) 25–45, Thm 7.3 p. 38 (the group itself as `Ker σ / Im Q`: Thm 4.2 p. 31); the
description of the structure by the Smith normal form to S. Corry and D. Perkinson, *Divisors
and Sandpiles*, AMS 2018, Thm 2.33 p. 35 (pages of the authors' draft).

**The two graphs.** On an `n`-note clock with a chord shape (a third `t`, a fifth `f`):

* the **triad graph** has the `n` major and the `n` minor triads, a major triad joined to the
  three minor triads that share two of its notes (the moves P, L, R). It is bipartite with three
  neighbours each way, so its Laplacian is `lapTriad 3 (biadj c)` below, with `c` the three
  offsets `0`, `t`, `t - f`.
* the **note graph** has the `n` notes, each joined to the notes a third `t`, a third `f - t` and
  a fifth `f` away: the hexagonal pad layout of the Tonnetz. `lapNote c` below is its Laplacian,
  and `biadj_mul_add_lapNote` says that it is `9 - Bᵀ * B`: the nine differences of the three offsets
  are three zeros, giving `3`, and the six steps `± t`, `± (f - t)`, `± f`. So the note graph is
  the triads' two-move graph.

**What is proved here.**
* `lapTriad_mul`: for any commutative ring, any `k` and any `B`,

  `lapTriad k B * swapTriad k B = fromBlocks (k² • 1 - B * Bᵀ) 0 0 (k² • 1 - Bᵀ * B)`.

* **`threeTimes` (`ThreeTimes`, Pattern 1):** on every connected note clock, the triads'
  critical group has three times the order of the notes' critical group (Schur complement
  cofactor reduction `det_submatrix_ne_lapTriad`, `natCard_intCriticalGroup_lapTriad`, and
  Laplacian nonsingularity `det_submatrix_ne_lapNote_ne_zero`).
* **`sameAwayFromThree` (`SameAwayFromThree`, Pattern 2):** away from the prime three, the two
  groups agree via `natCard_criticalGroup_nsmul_eq` (for any `k`-regular bipartite block form
  and any `m` prime to `k`).
* **`exists_inj_index_of_corank_one` and `oneFactorTripled_twelve` (§2 of Pattern 3):** whenever
  `B mod k` maps onto the sum-zero subspace over `ZMod k`, `K(L)` embeds as a subgroup of index
  `k` of `K(lapTriad k B)`, proving `OneFactorTripled` for the 12-note Tonnetz `![0, 4, 9]`.
* **`oneFactorTripled_of_gcd_eq` (§2 for every corank-one shape):** on any note clock, if
  `gcd(X ^ c₀ + X ^ c₁ + X ^ c₂, X ^ n - 1) = X - 1` over the field of three elements, pattern 3
  holds for that shape (`oneFactorTripled_of_mem_span` with Bézout coefficients, which a
  computation can supply for a given shape).

## Sources and attribution

The note graph is the triads' **two-move graph** (two of P, L, R take a major triad to a major
triad a third or a fifth away), not a quotient of the triad graph: the triad graph is not a
double cover of it, so the covering theory of Reiner and Tseng does not apply
(`notes/problems/sandpile-tonnetz.md`). Neither Mathlib (which has `SimpleGraph.lapMatrix` but
no critical group) nor Tau Ceti (which has the critical group as a `sorry` roadmap target in
`LaplacianSpectraAndSpanningTrees`) formalizes these results.

* **Pattern 1 (`ThreeTimes`, `threeTimes`):** classical consequence of Kirchhoff's matrix-tree
  theorem and the bipartite singular-value identity `lapTriad_mul`; nearest published
  spanning-tree / Jacobian literature includes A. Berget, A. Manion, M. Maxwell, A. Potechin,
  V. Reiner, *The critical group of a line graph*, Ann. Comb. 16 (2012) 449–488, Cor. 1.4
  (arXiv:0904.1246), V. Reiner, D. Tseng, *Critical groups of covering, voltage and signed
  graphs*, Discrete Math. 318 (2014) 10–40, §9 (arXiv:1301.2977), A. D. Mednykh, I. A. Mednykh,
  Doklady Math. 94 (2016) 445–449, Cor. 4 p. 448, A. Dartois, F. Fiorenzi, P. Francini,
  European J. Combin. 24 (2003) 815–824, §3 pp. 818–821 (arithmetic-progression offsets), and
  J. Yang, F. Xian, *On the number of spanning trees of bicirculant graphs*, arXiv:2601.12899
  (2026).
* **Pattern 2 (`SameAwayFromThree`, `sameAwayFromThree`):** at primes not dividing `2k` (`p ≥ 5`
  for triads) this follows from D. Lorenzini, *Smith normal form and Laplacians*, *J. Combin.
  Theory Ser. B* 98 (2008) 1271–1300, Prop. 3.6 applied to `lapTriad_mul`; the prime `2` case
  and the unified two-map proof (`natCard_criticalGroup_nsmul_eq`) are ours.
* **Pattern 3 (`OneFactorTripled`, §2 corank-one proof `exists_inj_index_of_corank_one` and
  `oneFactorTripled_twelve`), plus `lapTriad_mul`:** ours (no published source found).

**What remains open in Lean** (`OneFactorTripled` in general): the third pattern (the invariant
factors of the triads are those of the notes with exactly one multiplied by three, stated as an
embedding of index three); its proof on paper covers every note clock whose size is not divisible
by `27`, and with finite checks every note clock whose size is not divisible by `3 ^ 6`
(`notes/problems/sandpile-tonnetz.md`, "The factor three"); the general case (`27 ∣ n`,
non-progression offsets) is open.
-/

@[expose] public section

namespace Sandpile

open Matrix

/-! ### The two Laplacians as block matrices -/

section Blocks

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Laplacian of a `k`-regular bipartite graph with biadjacency matrix `B`. -/
def lapTriad (k : R) (B : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks (k • 1) (-B) (-Bᵀ) (k • 1)

/-- The same blocks with the signs of the off-diagonal ones turned round. -/
def swapTriad (k : R) (B : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks (k • 1) B Bᵀ (k • 1)

private theorem smul_one_mul' (k : R) (M : Matrix ι ι R) :
    (k • (1 : Matrix ι ι R)) * M = k • M := by
  rw [Matrix.smul_mul, Matrix.one_mul]

private theorem mul_smul_one' (k : R) (M : Matrix ι ι R) :
    M * (k • (1 : Matrix ι ι R)) = k • M := by
  rw [Matrix.mul_smul, Matrix.mul_one]

/-- **The identity behind the factor three.** The two block matrices multiply to the Laplacians
of the two projections: `k² • 1 - B * Bᵀ` on the majors, `k² • 1 - Bᵀ * B` on the minors. -/
theorem lapTriad_mul (k : R) (B : Matrix ι ι R) :
    lapTriad k B * swapTriad k B =
      fromBlocks ((k * k) • 1 - B * Bᵀ) 0 0 ((k * k) • 1 - Bᵀ * B) := by
  have h₁₁ : (k • (1 : Matrix ι ι R)) * (k • 1) + (-B) * Bᵀ = (k * k) • 1 - B * Bᵀ := by
    rw [smul_one_mul', smul_smul, neg_mul, sub_eq_add_neg]
  have h₁₂ : (k • (1 : Matrix ι ι R)) * B + (-B) * (k • 1) = 0 := by
    rw [smul_one_mul', mul_smul_one', smul_neg, add_neg_cancel]
  have h₂₁ : (-Bᵀ) * (k • (1 : Matrix ι ι R)) + (k • 1) * Bᵀ = 0 := by
    rw [mul_smul_one', smul_one_mul', smul_neg, neg_add_cancel]
  have h₂₂ : (-Bᵀ) * B + (k • (1 : Matrix ι ι R)) * (k • 1) = (k * k) • 1 - Bᵀ * B := by
    rw [smul_one_mul', smul_smul, neg_mul, sub_eq_add_neg, add_comm]
  rw [lapTriad, swapTriad, fromBlocks_multiply, h₁₁, h₁₂, h₂₁, h₂₂]

end Blocks

/-! ### The note clock: steps, the three offsets, the note graph -/

section Clock

variable {n : ℕ} [NeZero n]

/-- The matrix of the step `s` on the note clock: the note `a` joined to the note `a + s`. -/
def shift (s : ZMod n) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun a b => if b = a + s then 1 else 0

omit [NeZero n] in
theorem shift_zero : shift (0 : ZMod n) = 1 := by
  ext a b
  simp only [shift, Matrix.of_apply, Matrix.one_apply, add_zero]
  by_cases h : b = a
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun ha => h ha.symm]

omit [NeZero n] in
theorem shift_transpose (s : ZMod n) : (shift s)ᵀ = shift (-s) := by
  ext a b
  simp only [Matrix.transpose_apply, shift, Matrix.of_apply]
  by_cases h : a = b + s
  · rw [ite_eq_left h, ite_eq_left (show b = a + -s by rw [h]; abel)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ b = a + -s from fun hb => h (by rw [hb]; abel))]

theorem shift_mul (s t : ZMod n) : shift s * shift t = shift (s + t) := by
  ext a b
  rw [Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (a + s) (Finset.mem_univ _) fun x _ hx => by
      simp only [shift, Matrix.of_apply, ite_eq_right hx, zero_mul]]
  simp [shift, add_assoc]

/-- The biadjacency matrix of the triad graph: the three offsets from a major triad to the minor
triads sharing two of its notes. -/
def biadj (c : Fin 3 → ZMod n) : Matrix (ZMod n) (ZMod n) ℤ := ∑ i, shift (c i)

/-- The Laplacian of the note graph of a shape: degree six, the six steps `c j - c i` for
`i ≠ j`, which for the triad offsets `0`, `t`, `t - f` are `± t`, `± (f - t)` and `± f`. -/
def lapNote (c : Fin 3 → ZMod n) : Matrix (ZMod n) (ZMod n) ℤ :=
  (6 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) -
    ∑ i, ∑ j ∈ Finset.univ.erase i, shift (c j - c i)

omit [NeZero n] in
/-- The transpose of the biadjacency matrix is the sum of the three backward steps. -/
theorem biadj_transpose (c : Fin 3 → ZMod n) : (biadj c)ᵀ = ∑ i, shift (-(c i)) := by
  ext a b
  rw [Matrix.transpose_apply, biadj, Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← shift_transpose, Matrix.transpose_apply]

/-- `Bᵀ * B` is the sum of the shifts by the nine differences of the offsets. -/
theorem biadj_transpose_mul (c : Fin 3 → ZMod n) :
    (biadj c)ᵀ * biadj c = ∑ i, ∑ j, shift (c j - c i) := by
  rw [biadj_transpose, biadj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift_mul, neg_add_eq_sub]

/-- The three differences `c i - c i` give `3`: so `Bᵀ * B` is three times the identity plus the
six steps of the note graph. -/
theorem biadj_mul_eq (c : Fin 3 → ZMod n) :
    (biadj c)ᵀ * biadj c = (3 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, shift (c j - c i) := by
  have hsplit : ∀ i : Fin 3, ∑ j, shift (c j - c i) =
      (1 : Matrix (ZMod n) (ZMod n) ℤ) + ∑ j ∈ Finset.univ.erase i, shift (c j - c i) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, shift_zero]
  have h3 : ∑ _i : Fin 3, (1 : Matrix (ZMod n) (ZMod n) ℤ) = (3 : ℕ) • 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [biadj_transpose_mul, Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, h3]

/-- The note graph's Laplacian is `9 - Bᵀ * B`: the right-hand block of `lapTriad_mul` with
`k = 3`, so the note graph is the triads' two-move graph. -/
theorem biadj_mul_add_lapNote (c : Fin 3 → ZMod n) :
    (biadj c)ᵀ * biadj c + lapNote c = (9 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) :=
  calc (biadj c)ᵀ * biadj c + lapNote c
      = (3 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) +
          ∑ i, ∑ j ∈ Finset.univ.erase i, shift (c j - c i) +
          ((6 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) -
            ∑ i, ∑ j ∈ Finset.univ.erase i, shift (c j - c i)) := by
        rw [biadj_mul_eq, lapNote]
    _ = (3 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) + (6 : ℕ) • 1 := by abel
    _ = (9 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
        rw [show (9 : ℕ) = 3 + 6 from rfl, add_smul]

end Clock

/-! ### The patterns -/

/-- **Pattern 1 (proved below, `threeTimes`)**: on every note clock where the three offsets reach
every note (so the graphs are connected; with `r` components the factor is `3 ^ r`), the triads'
critical group has order three times that of the notes' critical group. -/
def ThreeTimes : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Fin 3 → ZMod n),
    AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ →
      Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c))) =
        3 * Nat.card (Matrix.intCriticalGroup (lapNote c))

/-- **Ours, proved below** (`sameAwayFromThree`); first computed on the 1421 shapes of the
note clocks of 5 to 42 notes (`scripts/sandpile.py --survey 42`): away from the prime three the two
groups agree. For finite abelian groups, having the same number of elements killed by every power
of `p` is the same as having isomorphic `p`-parts. -/
def SameAwayFromThree : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Fin 3 → ZMod n) (p j : ℕ), p.Prime → p ≠ 3 →
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)))
        ((p ^ j : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapNote c)) ((p ^ j : ℕ) : ℤ))

/-! ### Away from three: two maps whose composites are multiplication by `k`

For any `k`, any `B` and any `L` with `Bᵀ * B + L = k² • 1` (for the triads, `L` is the note
graph's Laplacian, `biadj_mul_add_lapNote`), the matrices `fromRows 0 1` and `fromCols Bᵀ (k • 1)`
induce maps between the cokernels of `L` and of `lapTriad k B`, one each way, and both composites
are multiplication by `k`. So, for every `m` prime to `k`, the elements killed by `m` are as many
in one critical group as in the other: the two groups have the same `p`-parts for every prime `p`
not dividing `k`. Ours (`notes/problems/sandpile-tonnetz.md`, "The factor three"); it uses
nothing about the graphs but the identity `Bᵀ * B + L = k² • 1`. The nearest published tool is
D. Lorenzini, *Smith normal form and Laplacians*, J. Combin. Theory Ser. B 98 (2008) 1271–1300,
Prop. 3.6 p. 1285 (the torsion of `coker (M g(M))` against that of `coker M × coker g(M)`, an
isomorphism away from the primes dividing `g(0)`; stated there for `g` from a factor of the
characteristic polynomial, its proof uses only `g(0) ≠ 0`): with `M = lapTriad k B` and `g(x) = 2k − x`,
`lapTriad_mul` makes it compare the two projections with two copies of the triads' group, away
from the primes dividing `2k` only, so it misses the prime 2 for the triads. -/

section Maps

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `lapTriad k B` carries the column `(B, k)` to `(0, L)`: the map up, `x ↦ (0, x)`. -/
theorem lapTriad_mul_fromRows (k : R) (B L : Matrix ι ι R) (hL : Bᵀ * B + L = (k * k) • 1) :
    lapTriad k B * fromRows B (k • (1 : Matrix ι ι R)) =
      fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R) * L := by
  have hL' : L = (k * k) • 1 - Bᵀ * B := eq_sub_of_add_eq' hL
  rw [lapTriad, fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
  congr 1
  · rw [smul_one_mul', mul_smul_one', smul_neg, add_neg_cancel]
  · rw [smul_one_mul', smul_smul, neg_mul, hL']
    abel

/-- The row `(Bᵀ, k)` carries `lapTriad k B` to `(0, L)`: the map down, `(y, z) ↦ Bᵀ y + k z`. -/
theorem fromCols_mul_lapTriad (k : R) (B L : Matrix ι ι R) (hL : Bᵀ * B + L = (k * k) • 1) :
    fromCols Bᵀ (k • (1 : Matrix ι ι R)) * lapTriad k B =
      L * fromCols (0 : Matrix ι ι R) (1 : Matrix ι ι R) := by
  have hL' : L = (k * k) • 1 - Bᵀ * B := eq_sub_of_add_eq' hL
  rw [lapTriad, fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
  congr 1
  · rw [mul_smul_one', smul_one_mul', smul_neg, add_neg_cancel]
  · rw [smul_one_mul', smul_smul, mul_neg, hL']
    abel

/-- Down after up is `k`. -/
theorem fromCols_mul_fromRows_zero_one (k : R) (B L : Matrix ι ι R) :
    fromCols Bᵀ (k • (1 : Matrix ι ι R)) * fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R) =
      k • (1 : Matrix ι ι R) + L * 0 := by
  rw [fromCols_mul_fromRows]
  simp

/-- Up after down is `k`, up to the image of `lapTriad k B`. -/
theorem fromRows_zero_one_mul_fromCols (k : R) (B : Matrix ι ι R) :
    fromRows (0 : Matrix ι ι R) (1 : Matrix ι ι R) * fromCols Bᵀ (k • (1 : Matrix ι ι R)) =
      k • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) +
        lapTriad k B * (fromBlocks (-1) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) := by
  have hk : (k • 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = fromBlocks (k • 1) 0 0 (k • 1) := by
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  rw [fromRows_mul_fromCols, lapTriad, fromBlocks_multiply, hk, fromBlocks_add]
  congr 1 <;> simp

end Maps

section Coker

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix `P` with `P * A = A' * Q` maps the cokernel of `A` to the cokernel of `A'`. -/
noncomputable def cokerMap (A : Matrix ι ι ℤ) (A' : Matrix κ κ ℤ) (P Q : Matrix κ ι ℤ)
    (h : P * A = A' * Q) : A.intCokernel →ₗ[ℤ] A'.intCokernel :=
  Submodule.mapQ _ _ P.mulVecLin (by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
    rw [Submodule.mem_comap, LinearMap.mem_range]
    exact ⟨Q *ᵥ v, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]⟩)

theorem cokerMap_mk (A : Matrix ι ι ℤ) (A' : Matrix κ κ ℤ) (P Q : Matrix κ ι ℤ)
    (h : P * A = A' * Q) (v : ι → ℤ) :
    cokerMap A A' P Q h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (P *ᵥ v) := by
  rw [cokerMap, Submodule.mapQ_apply, Matrix.mulVecLin_apply]

/-- If `P₂ * P₁ = k + A * D`, the composite of the two induced maps is multiplication by `k`. -/
theorem cokerMap_cokerMap [DecidableEq ι] (A : Matrix ι ι ℤ) (A' : Matrix κ κ ℤ)
    (P₁ Q₁ : Matrix κ ι ℤ) (h₁ : P₁ * A = A' * Q₁) (P₂ Q₂ : Matrix ι κ ℤ)
    (h₂ : P₂ * A' = A * Q₂) (k : ℤ) (D : Matrix ι ι ℤ) (hk : P₂ * P₁ = k • 1 + A * D)
    (x : A.intCokernel) : cokerMap A' A P₂ Q₂ h₂ (cokerMap A A' P₁ Q₁ h₁ x) = k • x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    have hz : (Submodule.Quotient.mk (A *ᵥ (D *ᵥ v)) : A.intCokernel) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (LinearMap.mem_range.2 ⟨D *ᵥ v, Matrix.mulVecLin_apply A (D *ᵥ v)⟩)
    rw [cokerMap_mk, cokerMap_mk, Matrix.mulVec_mulVec, hk, Matrix.add_mulVec,
      Submodule.Quotient.mk_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      Submodule.Quotient.mk_smul, ← Matrix.mulVec_mulVec,
      hz, add_zero]

/-- A linear map between cokernels maps the critical group (the torsion) into the critical
group. -/
noncomputable def critMap {A : Matrix ι ι ℤ} {A' : Matrix κ κ ℤ}
    (f : A.intCokernel →ₗ[ℤ] A'.intCokernel) : A.intCriticalGroup →ₗ[ℤ] A'.intCriticalGroup :=
  f.restrict fun x hx => by
    rw [Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder] at hx ⊢
    exact f.toAddMonoidHom.isOfFinAddOrder hx

theorem critMap_apply {A : Matrix ι ι ℤ} {A' : Matrix κ κ ℤ}
    (f : A.intCokernel →ₗ[ℤ] A'.intCokernel) (x : A.intCriticalGroup) :
    (critMap f x : A'.intCokernel) = f x := rfl

theorem critMap_critMap {A : Matrix ι ι ℤ} {A' : Matrix κ κ ℤ}
    (f : A.intCokernel →ₗ[ℤ] A'.intCokernel) (g : A'.intCokernel →ₗ[ℤ] A.intCokernel) (k : ℤ)
    (h : ∀ x, g (f x) = k • x) (x : A.intCriticalGroup) : critMap g (critMap f x) = k • x :=
  Subtype.ext <| by rw [critMap_apply, critMap_apply, h, Submodule.coe_smul]

end Coker

section Counting

private theorem eq_zero_of_isCoprime {X : Type*} [AddCommGroup X] {k m : ℤ} (h : IsCoprime k m)
    {x : X} (hk : k • x = 0) (hm : m • x = 0) : x = 0 := by
  obtain ⟨u, v, huv⟩ := h
  calc x = (u * k + v * m) • x := by rw [huv, one_smul]
    _ = u • (k • x) + v • (m • x) := by rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [hk, hm, smul_zero, smul_zero, add_zero]

/-- If `g ∘ f` is multiplication by `k` and `m` is prime to `k`, then `f` is injective on the
elements killed by `m`. -/
theorem natCard_le_of_comp {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite Y]
    (f : X →+ Y) (g : Y →+ X) (k : ℤ) (hgf : ∀ x, g (f x) = k • x) (m : ℕ)
    (hm : IsCoprime k (m : ℤ)) :
    Nat.card (AddSubgroup.torsionBy X m) ≤ Nat.card (AddSubgroup.torsionBy Y m) := by
  refine Nat.card_le_card_of_injective (fun x => ⟨f x.1, AddSubgroup.torsionBy.nsmul_iff.2 (by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 x.2, map_zero])⟩) ?_
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ hxx'
  rw [AddSubgroup.torsionBy.nsmul_iff] at hx hx'
  have hf : f x = f x' := congrArg Subtype.val hxx'
  apply Subtype.ext
  rw [← sub_eq_zero]
  refine eq_zero_of_isCoprime hm ?_ ?_
  · rw [smul_sub, ← hgf, ← hgf, hf, sub_self]
  · rw [natCast_zsmul, smul_sub, hx, hx', sub_self]

end Counting

/-- **Away from `k` the two groups agree** (ours). For any integer matrices `B` and `L` with
`Bᵀ * B + L = k² • 1` and any `m` prime to `k`, the critical groups of `lapTriad k B` and of `L`
have as many elements killed by `m` (Mathlib's `AddSubgroup.torsionBy`, written `X[m]`). -/
theorem natCard_criticalGroup_nsmul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℤ)
    (B L : Matrix ι ι ℤ) (hL : Bᵀ * B + L = (k * k) • 1) (m : ℕ) (hm : IsCoprime k (m : ℤ)) :
    Nat.card (AddSubgroup.torsionBy (lapTriad k B).intCriticalGroup m) =
      Nat.card (AddSubgroup.torsionBy L.intCriticalGroup m) := by
  have := Matrix.finite_intCriticalGroup (lapTriad k B)
  have := Matrix.finite_intCriticalGroup L
  let up := cokerMap L (lapTriad k B) (fromRows (0 : Matrix ι ι ℤ) 1) (fromRows B (k • (1 : Matrix ι ι ℤ)))
    (lapTriad_mul_fromRows k B L hL).symm
  let down := cokerMap (lapTriad k B) L (fromCols Bᵀ (k • (1 : Matrix ι ι ℤ))) (fromCols (0 : Matrix ι ι ℤ) 1)
    (fromCols_mul_lapTriad k B L hL)
  have h₁ : ∀ x, down (up x) = k • x := fun x =>
    cokerMap_cokerMap L (lapTriad k B) (fromRows (0 : Matrix ι ι ℤ) 1) (fromRows B (k • (1 : Matrix ι ι ℤ)))
      (lapTriad_mul_fromRows k B L hL).symm (fromCols Bᵀ (k • (1 : Matrix ι ι ℤ))) (fromCols (0 : Matrix ι ι ℤ) 1)
      (fromCols_mul_lapTriad k B L hL) k 0 (fromCols_mul_fromRows_zero_one k B L) x
  have h₂ : ∀ y, up (down y) = k • y := fun y =>
    cokerMap_cokerMap (lapTriad k B) L (fromCols Bᵀ (k • (1 : Matrix ι ι ℤ))) (fromCols (0 : Matrix ι ι ℤ) 1)
      (fromCols_mul_lapTriad k B L hL) (fromRows (0 : Matrix ι ι ℤ) 1) (fromRows B (k • (1 : Matrix ι ι ℤ)))
      (lapTriad_mul_fromRows k B L hL).symm k (fromBlocks (-1) 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
      (fromRows_zero_one_mul_fromCols k B) y
  exact le_antisymm
    (natCard_le_of_comp (critMap down).toAddMonoidHom (critMap up).toAddMonoidHom k
      (critMap_critMap down up k h₂) m hm)
    (natCard_le_of_comp (critMap up).toAddMonoidHom (critMap down).toAddMonoidHom k
      (critMap_critMap up down k h₁) m hm)

/-- **Pattern 2 proved**: on every note clock and for every chord shape, the critical groups of the
triads and of the notes have the same `p`-part for every prime `p ≠ 3`. -/
theorem sameAwayFromThree : SameAwayFromThree := by
  unfold SameAwayFromThree
  intro n _ c p j hp hp3
  have hL : (biadj c)ᵀ * biadj c + lapNote c = ((3 : ℤ) * 3) • 1 := by
    rw [biadj_mul_add_lapNote, ← Nat.cast_smul_eq_nsmul ℤ]
    norm_num
  have hcop : IsCoprime (3 : ℤ) ((p ^ j : ℕ) : ℤ) := by
    have h3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
    exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right j h3p)
  exact natCard_criticalGroup_nsmul_eq 3 (biadj c) (lapNote c) hL (p ^ j) hcop

/-! ### Pattern 1: determinant reduction and `threeTimes` -/

section TreeRatio

private def equivSubNeInr {ι : Type*} (v₀ : ι) :
    ι ⊕ {x : ι // x ≠ v₀} ≃ {x : ι ⊕ ι // x ≠ Sum.inr v₀} where
  toFun
    | Sum.inl x => ⟨Sum.inl x, Sum.inl_ne_inr⟩
    | Sum.inr x => ⟨Sum.inr x.1, fun h => x.2 (Sum.inr.inj h)⟩
  invFun
    | ⟨Sum.inl x, _⟩ => Sum.inl x
    | ⟨Sum.inr x, hx⟩ => Sum.inr ⟨x, fun h => hx (congrArg Sum.inr h)⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨x, hx⟩; cases x <;> rfl

private def equivSubNeUnit {ι : Type*} [DecidableEq ι] (v₀ : ι) :
    {x : ι // x ≠ v₀} ⊕ Unit ≃ ι where
  toFun
    | Sum.inl x => x.1
    | Sum.inr _ => v₀
  invFun x := if hx : x = v₀ then Sum.inr () else Sum.inl ⟨x, hx⟩
  left_inv x := by
    cases x with
    | inl x => simp [x.2]
    | inr u => cases u; simp
  right_inv x := by by_cases hx : x = v₀ <;> simp [hx]

private theorem intCast_det_rat {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) :
    ((M.det : ℤ) : ℚ) = (M.map (Int.cast : ℤ → ℚ)).det :=
  RingHom.map_det (Int.castRingHom ℚ) M

/-- **Schur-complement cofactor reduction for `lapTriad`**: deleting one vertex from the minor
side of a `k`-regular bipartite Laplacian multiplies the reduced determinant of the two-move
Laplacian `k² • 1 - Bᵀ * B` by `k` (for any integer `k ≠ 0`). -/
theorem det_submatrix_ne_lapTriad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℤ) (hk : k ≠ 0) (B : Matrix ι ι ℤ) (v₀ : ι) :
    ((lapTriad k B).submatrix (Subtype.val : {x // x ≠ Sum.inr v₀} → ι ⊕ ι) Subtype.val).det =
      k * (((k * k) • 1 - Bᵀ * B).submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).det := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, intCast_det_rat, intCast_det_rat]
  let kq : ℚ := k
  have hkq : kq ≠ 0 := Int.cast_ne_zero.mpr hk
  let Bq : Matrix ι ι ℚ := B.map (Int.cast : ℤ → ℚ)
  let Bcol : Matrix ι {x : ι // x ≠ v₀} ℚ := Bq.submatrix id Subtype.val
  have hLHS :
      ((lapTriad k B).submatrix (Subtype.val : {x // x ≠ Sum.inr v₀} → ι ⊕ ι) Subtype.val).map
          (Int.cast : ℤ → ℚ) =
        (fromBlocks (kq • (1 : Matrix ι ι ℚ)) (-Bcol) (-Bcolᵀ)
          (kq • (1 : Matrix {x // x ≠ v₀} {x // x ≠ v₀} ℚ))).submatrix
            (equivSubNeInr v₀).symm (equivSubNeInr v₀).symm := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    cases i <;> cases j <;>
      simp only [lapTriad, equivSubNeInr, Bcol, Bq, kq, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.coe_fn_symm_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, id_eq,
        Subtype.mk.injEq, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_neg, Int.cast_zero]
  let val : {x : ι // x ≠ v₀} → ι := Subtype.val
  have hRHS :
      (((k * k) • 1 - Bᵀ * B).submatrix val val).map (Int.cast : ℤ → ℚ) =
        ((kq * kq) • (1 : Matrix ι ι ℚ) - Bqᵀ * Bq).submatrix val val := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [val, Bq, kq, Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_zero,
      Int.cast_sum]
  rw [hLHS, hRHS, det_submatrix_equiv_self]
  let _ : Invertible (kq • (1 : Matrix ι ι ℚ)) :=
    ⟨kq⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hkq, Matrix.one_mul,
        one_smul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hkq, Matrix.one_mul,
        one_smul]⟩
  have hinv : ⅟(kq • (1 : Matrix ι ι ℚ)) = kq⁻¹ • (1 : Matrix ι ι ℚ) := rfl
  rw [det_fromBlocks₁₁, hinv]
  have hsub_mat : (-Bcolᵀ) * (kq⁻¹ • (1 : Matrix ι ι ℚ)) * (-Bcol) = kq⁻¹ • (Bcolᵀ * Bcol) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  have hschur :
      kq • (1 : Matrix {x // x ≠ v₀} {x // x ≠ v₀} ℚ) -
          (-Bcolᵀ) * (kq⁻¹ • (1 : Matrix ι ι ℚ)) * (-Bcol) =
        kq⁻¹ • (((kq * kq) • (1 : Matrix ι ι ℚ) - Bqᵀ * Bq).submatrix val val) := by
    rw [hsub_mat]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hmul : (Bcolᵀ * Bcol) ⟨i, hi⟩ ⟨j, hj⟩ = (Bqᵀ * Bq) i j := by
      simp [Bcol, Matrix.mul_apply]
    simp only [val, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul, Matrix.submatrix_apply,
      Matrix.one_apply, Subtype.mk.injEq]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, mul_one, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hkq, one_mul]
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub, mul_neg]
  rw [hschur, det_smul, det_smul, det_one, mul_one]
  have hcard : Fintype.card ι = Fintype.card {x : ι // x ≠ v₀} + 1 := by
    simpa [Fintype.card_sum] using (Fintype.card_congr (equivSubNeUnit v₀)).symm
  rw [hcard, pow_succ', mul_assoc, ← mul_assoc (kq ^ Fintype.card {x // x ≠ v₀}),
    ← mul_pow, mul_inv_cancel₀ hkq, one_pow, one_mul]

/-- **General `k`-regular bipartite order formula**: whenever `Bᵀ * B + L = k² • 1`, both `B` and
`Bᵀ` have constant row sum `k > 0`, and a minor-deleted submatrix of `L` is nonsingular, the
critical group of `lapTriad k B` has `k` times as many elements as that of `L`. -/
theorem natCard_intCriticalGroup_lapTriad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℤ) (hk : 0 < k) (B L : Matrix ι ι ℤ)
    (hL : Bᵀ * B + L = (k * k) • 1)
    (hB_row : B *ᵥ (fun _ => 1) = k • (fun _ => 1))
    (hB_col : Bᵀ *ᵥ (fun _ => 1) = k • (fun _ => 1))
    (v₀ : ι) (hdet : (L.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).det ≠ 0) :
    Nat.card (Matrix.intCriticalGroup (lapTriad k B)) =
      k.natAbs * Nat.card (Matrix.intCriticalGroup L) := by
  have hL_eq : L = (k * k) • 1 - Bᵀ * B := eq_sub_of_add_eq' hL
  have hL_symm : L.IsSymm := by
    rw [Matrix.IsSymm, hL_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hM_symm : (lapTriad k B).IsSymm := by
    rw [Matrix.IsSymm, lapTriad, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose]
  have hL_ker : L *ᵥ (fun _ => 1) = 0 := by
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hB_row, Matrix.mulVec_smul, hB_col, smul_smul, sub_self]
  have hM_ker : lapTriad k B *ᵥ (fun _ => 1) = 0 := by
    have h1 : (fun _ : ι ⊕ ι => (1 : ℤ)) = Sum.elim (fun _ => 1) (fun _ => 1) := by
      ext (x | x) <;> rfl
    have hnegB : (-B) *ᵥ (fun _ => 1) = -(k • fun _ => 1) := by rw [Matrix.neg_mulVec, hB_row]
    have hnegBT : (-Bᵀ) *ᵥ (fun _ => 1) = -(k • fun _ => 1) := by rw [Matrix.neg_mulVec, hB_col]
    rw [h1, lapTriad, fromBlocks_mulVec]
    change ((k • (1 : Matrix ι ι ℤ)) *ᵥ (fun _ => 1) + (-B) *ᵥ (fun _ => 1)) ⊕ᵥ
      ((-Bᵀ) *ᵥ (fun _ => 1) + (k • (1 : Matrix ι ι ℤ)) *ᵥ (fun _ => 1)) = 0
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, hnegB, hnegBT, add_neg_cancel, neg_add_cancel]
    ext (i | i) <;> rfl
  have hMdet_eq :
      ((lapTriad k B).submatrix (Subtype.val : {x // x ≠ Sum.inr v₀} → ι ⊕ ι) Subtype.val).det =
        k * (L.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).det := by
    rw [det_submatrix_ne_lapTriad k (ne_of_gt hk) B v₀, ← hL_eq]
  have hMdet :
      ((lapTriad k B).submatrix (Subtype.val : {x // x ≠ Sum.inr v₀} → ι ⊕ ι) Subtype.val).det ≠ 0 := by
    rw [hMdet_eq]
    exact mul_ne_zero (ne_of_gt hk) hdet
  have eG := Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hM_symm hM_ker
    (i := Sum.inr v₀) (by simp) hMdet
  have eH := Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hL_symm hL_ker
    (i := v₀) (by simp) hdet
  rw [Nat.card_congr eG.toEquiv, Nat.card_congr eH.toEquiv,
    Matrix.natCard_intCokernel_of_det_ne_zero hMdet,
    Matrix.natCard_intCokernel_of_det_ne_zero hdet, hMdet_eq, Int.natAbs_mul]

section ClockLaplacian

variable {n : ℕ} [NeZero n]

theorem shift_mulVec_one (s : ZMod n) : shift s *ᵥ (fun _ => 1) = fun _ => 1 := by
  ext a
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single_of_mem (a + s) (Finset.mem_univ _) fun b _ hb => by
      simp [shift, hb]]
  simp [shift]

theorem biadj_mulVec_one (c : Fin 3 → ZMod n) :
    biadj c *ᵥ (fun _ => 1) = (3 : ℤ) • (fun _ => 1) := by
  ext a
  simp only [biadj, Matrix.sum_mulVec, Finset.sum_apply, shift_mulVec_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul]
  norm_num

theorem biadj_transpose_mulVec_one (c : Fin 3 → ZMod n) :
    (biadj c)ᵀ *ᵥ (fun _ => 1) = (3 : ℤ) • (fun _ => 1) := by
  ext a
  simp only [biadj_transpose, Matrix.sum_mulVec, Finset.sum_apply, shift_mulVec_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.smul_apply,
    smul_eq_mul]
  norm_num

private theorem two_mul_dotProduct_lapNote (c : Fin 3 → ZMod n) (v : ZMod n → ℤ) :
    2 * (v ⬝ᵥ (lapNote c *ᵥ v)) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n,
        (v x - v (x + (c j - c i))) ^ 2 := by
  have hshift_dot : ∀ s : ZMod n, v ⬝ᵥ (shift s *ᵥ v) = ∑ x : ZMod n, v x * v (x + s) := by
    intro s
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec, dotProduct,
      Finset.sum_eq_single_of_mem (x + s) (Finset.mem_univ _) fun b _ hb => by
        simp [shift, hb]]
    simp [shift]
  have hsum_sq : ∀ s : ZMod n, ∑ x : ZMod n, v (x + s) ^ 2 = ∑ x : ZMod n, v x ^ 2 := fun s =>
    Equiv.sum_comp (Equiv.addRight s) (fun y => v y ^ 2)
  have hlap : v ⬝ᵥ (lapNote c *ᵥ v) =
      6 * (∑ x : ZMod n, v x ^ 2) -
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n, v x * v (x + (c j - c i)) := by
    have h6 : v ⬝ᵥ (((6 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)) *ᵥ v) =
        6 * ∑ x : ZMod n, v x ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by push_cast; ring
    have hsum_dot : v ⬝ᵥ ((∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, shift (c j - c i)) *ᵥ v) =
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n, v x * v (x + (c j - c i)) := by
      rw [dotProduct]
      simp only [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hshift_dot (c j - c i)
    rw [lapNote, Matrix.sub_mulVec, dotProduct_sub, h6, hsum_dot]
  rw [hlap]
  have hterm : ∀ s : ZMod n, ∑ x : ZMod n, (v x - v (x + s)) ^ 2 =
      2 * (∑ x : ZMod n, v x ^ 2) - 2 * (∑ x : ZMod n, v x * v (x + s)) := by
    intro s
    calc
      ∑ x : ZMod n, (v x - v (x + s)) ^ 2
          = ∑ x : ZMod n, (v x ^ 2 + v (x + s) ^ 2 - 2 * (v x * v (x + s))) :=
            Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : ZMod n, v x ^ 2) + (∑ x : ZMod n, v (x + s) ^ 2) -
            ∑ x : ZMod n, 2 * (v x * v (x + s)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * (∑ x : ZMod n, v x ^ 2) - 2 * (∑ x : ZMod n, v x * v (x + s)) := by
            rw [hsum_sq s, ← Finset.mul_sum]; ring
  have hrhs :
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n, (v x - v (x + (c j - c i))) ^ 2 =
        12 * (∑ x : ZMod n, v x ^ 2) -
          2 * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            ∑ x : ZMod n, v x * v (x + (c j - c i)) := by
    calc
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n, (v x - v (x + (c j - c i))) ^ 2
          = ∑ i : Fin 3, ∑ _j ∈ Finset.univ.erase i, (2 * ∑ x : ZMod n, v x ^ 2) -
              ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, 2 * ∑ x : ZMod n, v x * v (x + (c j - c i)) := by
            simp only [hterm, Finset.sum_sub_distrib]
      _ = 12 * (∑ x : ZMod n, v x ^ 2) -
            2 * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n, v x * v (x + (c j - c i)) := by
            congr 1
            · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            · simp only [← Finset.mul_sum]
  rw [hrhs]; ring

/-- On a connected note clock, deleting note `0` from `lapNote c` leaves a nonsingular matrix. -/
theorem det_submatrix_ne_lapNote_ne_zero (c : Fin 3 → ZMod n)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    ((lapNote c).submatrix (Subtype.val : {x : ZMod n // x ≠ 0} → ZMod n) Subtype.val).det ≠ 0 := by
  intro hdet
  let Lred := (lapNote c).submatrix (Subtype.val : {x : ZMod n // x ≠ 0} → ZMod n)
    (Subtype.val : {x : ZMod n // x ≠ 0} → ZMod n)
  obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Lred)).mpr hdet
  let v : ZMod n → ℤ := fun x => if hx : x = 0 then 0 else w ⟨x, hx⟩
  have hv0 : v 0 = 0 := by simp [v]
  have hv_ne : v ≠ 0 := by
    intro hv
    apply hw0
    ext ⟨x, hx⟩
    have := congrFun hv x
    simpa [v, hx] using this
  have hmul : ∀ x : ZMod n, x ≠ 0 → (lapNote c *ᵥ v) x = 0 := by
    intro x hx
    have hwx := congrFun hw ⟨x, hx⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hwx
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ y : ZMod n, lapNote c x y * v y =
        ∑ y ∈ (Finset.univ : Finset (ZMod n)).erase 0, lapNote c x y * v y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n)), hv0, mul_zero, zero_add]
    rw [hsum, ← hwx]
    symm
    refine Finset.sum_bij (fun y _ => (y : ZMod n)) ?_ ?_ ?_ ?_
    · intro y _
      exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro y hy
      exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
    · intro y _
      simp [Lred, v, y.2]
  have hdot : v ⬝ᵥ (lapNote c *ᵥ v) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx, hv0]
    · simp [hmul x hx]
  have hsq : ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ x : ZMod n,
      (v x - v (x + (c j - c i))) ^ 2 = 0 := by
    rw [← two_mul_dotProduct_lapNote c v, hdot, mul_zero]
  have hper_step : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i, ∀ x : ZMod n,
      v (x + (c j - c i)) = v x := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _).mp hsq
    intro i j hj x
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun x _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i)) j hj
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp h2 x (Finset.mem_univ x)
    have : v x - v (x + (c j - c i)) = 0 := sq_eq_zero_iff.mp h3
    linarith
  let P : AddSubgroup (ZMod n) :=
    { carrier := {g | ∀ x : ZMod n, v (x + g) = v x}
      zero_mem' := fun x => by simp
      add_mem' := fun {g₁ g₂} h₁ h₂ x => by rw [← add_assoc, h₂ (x + g₁), h₁ x]
      neg_mem' := fun {g} hg x => by rw [← hg (x + -g), neg_add_cancel_right] }
  have hP_top : P = ⊤ := by
    rw [eq_top_iff, ← hconn, AddSubgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact hper_step 0 1 (by decide)
    · exact hper_step 0 2 (by decide)
  apply hv_ne
  ext x
  have hxP : x ∈ P := hP_top ▸ AddSubgroup.mem_top x
  simpa [zero_add, hv0] using hxP 0

end ClockLaplacian

/-- **Pattern 1 proved**: on every connected note clock, the critical group of the triads has order
three times that of the notes. -/
theorem threeTimes : ThreeTimes := by
  intro n _ c hconn
  have hL : (biadj c)ᵀ * biadj c + lapNote c = ((3 : ℤ) * 3) • 1 := by
    rw [biadj_mul_add_lapNote, ← Nat.cast_smul_eq_nsmul ℤ]
    norm_num
  have hcard := natCard_intCriticalGroup_lapTriad 3 (by norm_num) (biadj c) (lapNote c) hL
    (biadj_mulVec_one c) (biadj_transpose_mulVec_one c) (0 : ZMod n)
    (det_submatrix_ne_lapNote_ne_zero c hconn)
  simpa using hcard

end TreeRatio

/-! ### Pattern 3: corank-one embedding (`OneFactorTripled`) and 12-note Tonnetz -/

/-- **Pattern 3, ours, proved in Lean for the corank-one shapes only** (`oneFactorTripled_of_gcd_eq`).
On a note clock where the three offsets reach
every note (the triad graph is connected), the critical group of the notes is isomorphic to a
subgroup of index three of the critical group of the triads. For finite abelian groups this is
the same as "the invariant factors of the triads are those of the notes with exactly one of them
multiplied by three": a subgroup of index `p` of a finite abelian `p`-group has the type of the
group with one box removed from its Young diagram, and conversely (the usual
statement about Hall polynomials with a cyclic quotient of order `p`). The proof on paper covers
every note clock whose size is not divisible by `27`, and with a finite exact computation (the note clocks
of `27`, `81` and `243` notes, `scripts/sandpile.py --hard`) every note clock whose size is not
divisible by `3 ^ 6` (`notes/problems/sandpile-tonnetz.md`, "The factor three"); the general case
is open. -/
def OneFactorTripled : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Fin 3 → ZMod n),
    AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ →
      ∃ f : Matrix.intCriticalGroup (lapNote c) →+
          Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
        Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
          f.range) = 3

section CorankOne

/-- **Corank-one index-`k` subgroup (§2 of "The factor three")**: when `B mod k` maps onto the
sum-zero vectors `(ι → ZMod k)₀` (equivalently `Bᵀ mod k` has corank one, since `Bᵀ *ᵥ 1 = k • 1`),
`up` embeds `K(L)` as a subgroup of index `k` in `K(lapTriad k B)`. -/
theorem exists_inj_index_of_corank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) [NeZero k] (B L : Matrix ι ι ℤ)
    (hL : Bᵀ * B + L = ((k : ℤ) * k) • 1)
    (hB_row : B *ᵥ (fun _ => 1) = (k : ℤ) • (fun _ => 1))
    (hB_col : Bᵀ *ᵥ (fun _ => 1) = (k : ℤ) • (fun _ => 1))
    (v₀ : ι) (hdet : (L.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).det ≠ 0)
    (hcorank : ∀ y : ι → ZMod k, ∑ i, y i = 0 →
      ∃ v : ι → ZMod k, B.map (Int.cast : ℤ → ZMod k) *ᵥ v = y) :
    ∃ f : L.intCriticalGroup →+ (lapTriad (k : ℤ) B).intCriticalGroup,
      Function.Injective f ∧
        Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) = k := by
  have hkpos : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let h₁ := (lapTriad_mul_fromRows (k : ℤ) B L hL).symm
  let h₂ := fromCols_mul_lapTriad (k : ℤ) B L hL
  let up := cokerMap L (lapTriad (k : ℤ) B) (fromRows (0 : Matrix ι ι ℤ) 1)
    (fromRows B ((k : ℤ) • (1 : Matrix ι ι ℤ))) h₁
  let down := cokerMap (lapTriad (k : ℤ) B) L (fromCols Bᵀ ((k : ℤ) • (1 : Matrix ι ι ℤ)))
    (fromCols (0 : Matrix ι ι ℤ) 1) h₂
  let f : L.intCriticalGroup →+ (lapTriad (k : ℤ) B).intCriticalGroup :=
    (critMap up).toAddMonoidHom
  let g : (lapTriad (k : ℤ) B).intCriticalGroup →+ L.intCriticalGroup :=
    (critMap down).toAddMonoidHom
  have hgf : ∀ x, g (f x) = (k : ℤ) • x :=
    critMap_critMap up down (k : ℤ) fun x =>
      cokerMap_cokerMap L (lapTriad (k : ℤ) B) _ _ h₁ _ _ h₂ (k : ℤ) 0
        (fromCols_mul_fromRows_zero_one (k : ℤ) B L) x
  let φ : (ι ⊕ ι → ℤ) →+ ZMod k :=
    { toFun := fun v => ∑ i : ι, (v (Sum.inl i) : ZMod k)
      map_zero' := by simp
      map_add' := fun u v => by simp [Finset.sum_add_distrib] }
  have hφ_ker : (LinearMap.range (lapTriad (k : ℤ) B).mulVecLin).toAddSubgroup ≤ φ.ker := by
    rintro x hx
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
    rw [AddMonoidHom.mem_ker, Matrix.mulVecLin_apply]
    dsimp [φ]
    have hmul : ∀ i : ι,
        ((lapTriad (k : ℤ) B *ᵥ w) (Sum.inl i) : ZMod k) =
          -(∑ j : ι, (B i j : ZMod k) * (w (Sum.inr j) : ZMod k)) := by
      intro i
      have hw_split : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
        ext (a | a) <;> rfl
      rw [hw_split]
      change ((fromBlocks ((k : ℤ) • (1 : Matrix ι ι ℤ)) (-B) (-Bᵀ) ((k : ℤ) • 1) *ᵥ
        Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) (Sum.inl i) : ZMod k) = _
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Function.comp_apply,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_neg,
        Matrix.mulVec, dotProduct, Int.cast_sum]
      simp
    simp_rw [hmul, Finset.sum_neg_distrib, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul]
    have hcol : ∑ i : ι, (B i j : ZMod k) = 0 := by
      have hc := congrArg (fun x : ℤ => (x : ZMod k)) (congrFun hB_col j)
      simpa [Matrix.mulVec, dotProduct, Int.cast_sum] using hc
    rw [hcol, zero_mul]
  let ψ : (lapTriad (k : ℤ) B).intCokernel →+ ZMod k :=
    QuotientAddGroup.lift (LinearMap.range (lapTriad (k : ℤ) B).mulVecLin).toAddSubgroup φ hφ_ker
  let ψc : (lapTriad (k : ℤ) B).intCriticalGroup →+ ZMod k :=
    ψ.comp (lapTriad (k : ℤ) B).intCriticalGroup.subtype
  have hrange : f.range = ψc.ker := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change ψ (up y.1) = 0
      induction y.1 using Submodule.Quotient.induction_on with
      | H u =>
        change ψ (Submodule.Quotient.mk ((fromRows (0 : Matrix ι ι ℤ) 1) *ᵥ u)) = 0
        change φ ((fromRows (0 : Matrix ι ι ℤ) 1) *ᵥ u) = 0
        simp [φ]
    · intro α hα
      rw [AddMonoidHom.mem_ker] at hα
      obtain ⟨yz, hyz⟩ := Submodule.Quotient.mk_surjective _ α.1
      let y : ι → ℤ := yz ∘ Sum.inl
      let z : ι → ℤ := yz ∘ Sum.inr
      have hsum_y : ∑ i : ι, -(y i : ZMod k) = 0 := by
        have hψ : ψ (Submodule.Quotient.mk yz) = 0 := by simpa [ψc, hyz] using hα
        change ∑ i : ι, (y i : ZMod k) = 0 at hψ
        simp [Finset.sum_neg_distrib, hψ]
      obtain ⟨v', hv'⟩ := hcorank (fun i => -(y i : ZMod k)) hsum_y
      let v : ι → ℤ := fun i => ((v' i).val : ℤ)
      have hv_cast : ∀ i : ι, (v i : ZMod k) = v' i := fun i => by
        dsimp [v]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hdvd : ∀ i : ι, (k : ℤ) ∣ y i + (B *ᵥ v) i := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add]
        have hi := congrFun hv' i
        have hB : ((B *ᵥ v) i : ZMod k) = (B.map (Int.cast : ℤ → ZMod k) *ᵥ v') i := by
          simp [Matrix.mulVec, dotProduct, Int.cast_sum, hv_cast]
        rw [hB, hi]
        ring
      let u : ι → ℤ := fun i => (y i + (B *ᵥ v) i) / (k : ℤ)
      have hu : ∀ i : ι, (k : ℤ) * u i = y i + (B *ᵥ v) i := fun i => Int.mul_ediv_cancel' (hdvd i)
      let z' : ι → ℤ := fun i => z i + (Bᵀ *ᵥ u) i - (k : ℤ) * v i
      have hdecomp : lapTriad (k : ℤ) B *ᵥ Sum.elim u v =
          yz - (fromRows (0 : Matrix ι ι ℤ) 1) *ᵥ z' := by
        change fromBlocks ((k : ℤ) • (1 : Matrix ι ι ℤ)) (-B) (-Bᵀ) ((k : ℤ) • 1) *ᵥ
            Sum.elim u v = _
        rw [fromBlocks_mulVec]
        ext (i | i)
        · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Matrix.smul_mulVec,
            Matrix.one_mulVec, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, fromRows_apply_inl, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, sub_zero, hu i, y, Function.comp_apply]
          ring
        · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Matrix.smul_mulVec,
            Matrix.one_mulVec, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, fromRows_apply_inr, Matrix.one_apply, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, z', z, Function.comp_apply]
          ring
      have hup_eq : up (Submodule.Quotient.mk z') = α.1 := by
        rw [cokerMap_mk, ← hyz, eq_comm, Submodule.Quotient.eq, LinearMap.mem_range]
        exact ⟨Sum.elim u v, by rw [Matrix.mulVecLin_apply, hdecomp]⟩
      have hcrit_z' : Submodule.Quotient.mk z' ∈ L.intCriticalGroup := by
        rw [Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder]
        have hα_fin : IsOfFinAddOrder α.1 :=
          (Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder (lapTriad (k : ℤ) B) α.1).mp α.2
        obtain ⟨m, hmpos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hα_fin
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * k, Nat.mul_pos hmpos (NeZero.pos k), ?_⟩
        have hmk : (m * k) • (Submodule.Quotient.mk z' : L.intCokernel) =
            m • ((k : ℤ) • (Submodule.Quotient.mk z' : L.intCokernel)) := by
          rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_mul, mul_smul]
        rw [hmk]
        have hdn : (k : ℤ) • (Submodule.Quotient.mk z' : L.intCokernel) =
            down (up (Submodule.Quotient.mk z')) :=
          (cokerMap_cokerMap L (lapTriad (k : ℤ) B) _ _ h₁ _ _ h₂ (k : ℤ) 0
            (fromCols_mul_fromRows_zero_one (k : ℤ) B L) (Submodule.Quotient.mk z')).symm
        rw [hdn, hup_eq, ← map_nsmul, hm0, map_zero]
      exact ⟨⟨Submodule.Quotient.mk z', hcrit_z'⟩, Subtype.ext hup_eq⟩
  have : Finite (lapTriad (k : ℤ) B).intCriticalGroup := Matrix.finite_intCriticalGroup _
  have : Finite L.intCriticalGroup := Matrix.finite_intCriticalGroup _
  have hle_k : Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) ≤ k := by
    rw [hrange, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψc).toEquiv]
    calc
      Nat.card ψc.range ≤ Nat.card (ZMod k) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = k := Nat.card_zmod k
  have hidx1 : Nat.card f.range * Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) =
      Nat.card (lapTriad (k : ℤ) B).intCriticalGroup := by
    simpa [AddSubgroup.index_eq_card] using AddSubgroup.card_mul_index f.range
  have hidx2 : Nat.card f.ker * Nat.card f.range = Nat.card L.intCriticalGroup := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    simpa [AddSubgroup.index_eq_card] using AddSubgroup.card_mul_index f.ker
  have hord_eq : Nat.card (lapTriad (k : ℤ) B).intCriticalGroup =
      k * Nat.card L.intCriticalGroup := by
    simpa [Int.natAbs_natCast] using
      natCard_intCriticalGroup_lapTriad (k : ℤ) hkpos B L hL hB_row hB_col v₀ hdet
  have hmul_eq : Nat.card f.ker * (k * Nat.card L.intCriticalGroup) =
      Nat.card L.intCriticalGroup * Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) := by
    calc
      Nat.card f.ker * (k * Nat.card L.intCriticalGroup)
          = Nat.card f.ker * Nat.card (lapTriad (k : ℤ) B).intCriticalGroup := by rw [hord_eq]
      _ = Nat.card f.ker * (Nat.card f.range *
            Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range)) := by rw [hidx1]
      _ = (Nat.card f.ker * Nat.card f.range) *
            Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) := by ring
      _ = Nat.card L.intCriticalGroup *
            Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) := by rw [hidx2]
  have hL_pos : 0 < Nat.card L.intCriticalGroup := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨0, Submodule.zero_mem _⟩, inferInstance⟩
  have hq_eq : Nat.card ((lapTriad (k : ℤ) B).intCriticalGroup ⧸ f.range) = Nat.card f.ker * k := by
    nlinarith
  have hker_pos : 0 < Nat.card f.ker := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨0, f.ker.zero_mem⟩, inferInstance⟩
  have hk_nat_pos : 0 < k := NeZero.pos k
  have hker_one : Nat.card f.ker = 1 := by nlinarith
  have hinj : Function.Injective f := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_bot]
    have : Subsingleton f.ker := (Nat.card_eq_one_iff_unique.mp hker_one).1
    exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ ⟨0, f.ker.zero_mem⟩)
  exact ⟨f, hinj, by rw [hq_eq, hker_one, one_mul]⟩

/-- Circulant right-inverse criterion mod `k`: if `Bk * P = shift 1 - 1` over `ZMod k`, then `Bk`
reaches every vector of sum `0`. -/
theorem corank_one_of_mul_eq_shift_sub_one {n k : ℕ} [NeZero n] [NeZero k]
    (Bk P : Matrix (ZMod n) (ZMod n) (ZMod k))
    (hBP : Bk * P = (shift (1 : ZMod n)).map (Int.cast : ℤ → ZMod k) - 1) :
    ∀ y : ZMod n → ZMod k, ∑ x, y x = 0 → ∃ v : ZMod n → ZMod k, Bk *ᵥ v = y := by
  intro y hy
  let z : ZMod n → ZMod k := fun a => ∑ j ∈ Finset.range a.val, y (j : ZMod n)
  have hz_step : ∀ a : ZMod n, z (a + 1) - z a = y a := by
    intro a
    dsimp [z]
    by_cases ha : a.val + 1 < n
    · have hval : (a + 1 : ZMod n).val = a.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt ha]
      rw [hval, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val]
    · have ha' : a.val + 1 = n := by have := ZMod.val_lt a; omega
      have hval : (a + 1 : ZMod n).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, ha', Nat.mod_self]
      have htot : ∑ j ∈ Finset.range n, y (j : ZMod n) = 0 := by
        rw [← hy]
        refine Finset.sum_bij (fun j _ => (j : ZMod n)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at this
        · intro b _
          exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
        · intro _ _; rfl
      have htot' : ∑ j ∈ Finset.range (a.val + 1), y (j : ZMod n) = 0 := ha'.symm ▸ htot
      rw [Finset.sum_range_succ, ZMod.natCast_zmod_val] at htot'
      rw [hval, Finset.range_zero, Finset.sum_empty, zero_sub]
      linear_combination -htot'
  refine ⟨P *ᵥ z, ?_⟩
  rw [Matrix.mulVec_mulVec, hBP, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext a
  have hshift : ((shift (1 : ZMod n)).map (Int.cast : ℤ → ZMod k) *ᵥ z) a = z (a + 1) := by
    rw [Matrix.mulVec, dotProduct,
      Finset.sum_eq_single_of_mem (a + 1) (Finset.mem_univ _) fun b _ hb => by
        simp [shift, hb]]
    simp [shift]
  rw [Pi.sub_apply, hshift, hz_step a]

/-- Powers of the unit step: `shift 1 ^ m = shift m`. -/
theorem shift_one_pow {n : ℕ} [NeZero n] (m : ℕ) : shift (1 : ZMod n) ^ m = shift (m : ZMod n) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, shift_zero]
  | succ m ih => rw [pow_succ, ih, shift_mul, Nat.cast_succ]

/-- **Pattern 3 when the biadjacency matrix has corank one modulo three**, stated by a right
inverse: if `biadj c * P = shift 1 - 1` over `ZMod 3`, the notes' sandpile group embeds as a
subgroup of index three of the triads'. -/
theorem oneFactorTripled_of_mul_eq_shift_sub_one {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤)
    (P : Matrix (ZMod n) (ZMod n) (ZMod 3))
    (hBP : (biadj c).map (Int.cast : ℤ → ZMod 3) * P =
      (shift (1 : ZMod n)).map (Int.cast : ℤ → ZMod 3) - 1) :
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 := by
  have hL : (biadj c)ᵀ * biadj c + lapNote c = ((3 : ℤ) * 3) • 1 := by
    rw [biadj_mul_add_lapNote, ← Nat.cast_smul_eq_nsmul ℤ]
    norm_num
  exact exists_inj_index_of_corank_one 3 (biadj c) (lapNote c) hL
    (biadj_mulVec_one c) (biadj_transpose_mulVec_one c) (0 : ZMod n)
    (det_submatrix_ne_lapNote_ne_zero c hconn)
    (corank_one_of_mul_eq_shift_sub_one ((biadj c).map (Int.cast : ℤ → ZMod 3)) P hBP)

open Polynomial in
/-- **Pattern 3 for every shape of corank one modulo three**, by Bézout: if `X - 1` is a
combination of `X ^ c₀ + X ^ c₁ + X ^ c₂` and `X ^ n - 1` over the field of three elements
(the polynomial of the biadjacency matrix, `notes/problems/sandpile-tonnetz.md`, "The factor
three", §2), the notes' sandpile group is a subgroup of index three of the triads'. -/
theorem oneFactorTripled_of_mem_span {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤)
    (h : (X - 1 : (ZMod 3)[X]) ∈
      Ideal.span {∑ i, (X : (ZMod 3)[X]) ^ (c i).val, X ^ n - 1}) :
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 := by
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp h
  let φ := (Int.castRingHom (ZMod 3)).mapMatrix (m := ZMod n)
  let s : Matrix (ZMod n) (ZMod n) (ZMod 3) := φ (shift 1)
  have hφ : ∀ M : Matrix (ZMod n) (ZMod n) ℤ, φ M = M.map (Int.cast : ℤ → ZMod 3) := fun M => by
    simp [φ, RingHom.mapMatrix_apply]
  have hs : ∀ j : ZMod n, φ (shift j) = s ^ j.val := fun j => by
    show φ (shift j) = φ (shift 1) ^ j.val
    rw [← map_pow, shift_one_pow, ZMod.natCast_zmod_val]
  have hb : aeval s (∑ i, (X : (ZMod 3)[X]) ^ (c i).val) = φ (biadj c) := by
    simp only [map_sum, map_pow, aeval_X, biadj, hs]
  have hn : aeval s ((X : (ZMod 3)[X]) ^ n - 1) = 0 := by
    have hsn : s ^ n = 1 := by
      show φ (shift 1) ^ n = 1
      rw [← map_pow, shift_one_pow, ZMod.natCast_self, shift_zero, map_one]
    rw [map_sub, map_pow, aeval_X, map_one, hsn, sub_self]
  refine oneFactorTripled_of_mul_eq_shift_sub_one c hconn (aeval s p) ?_
  rw [mul_comm p, mul_comm q] at hpq
  have := congrArg (aeval s) hpq
  rw [map_add, map_mul, map_mul, hb, hn, zero_mul, add_zero, map_sub, aeval_X, map_one] at this
  rw [← hφ, ← hφ]
  exact this

open Polynomial in
/-- The same, with the greatest common divisor: if `gcd(X ^ c₀ + X ^ c₁ + X ^ c₂, X ^ n - 1)` over
the field of three elements is `X - 1` (the corank-one shapes, 1231 of the 1421 counted by
`scripts/sandpile.py --factor 42`), pattern 3 holds. -/
theorem oneFactorTripled_of_gcd_eq {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤)
    (h : gcd (∑ i, (X : (ZMod 3)[X]) ^ (c i).val) (X ^ n - 1) = X - 1) :
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 := by
  refine oneFactorTripled_of_mem_span c hconn ?_
  rw [← span_gcd, h]
  exact Ideal.subset_span rfl

/-- **Pattern 3 proved for the 12-note Tonnetz** (`c = ![0, 4, 9]`): the notes' sandpile group embeds
as a subgroup of index 3 inside the triads' sandpile group. -/
theorem oneFactorTripled_twelve :
    let c : Fin 3 → ZMod 12 := ![0, 4, 9]
    AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ ∧
      ∃ f : Matrix.intCriticalGroup (lapNote c) →+
          Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
        Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
          f.range) = 3 := by
  intro c
  have hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ZMod 12) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} := by
      have hc1 : (4 : ZMod 12) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} :=
        AddSubgroup.subset_closure (by simp [c])
      have hc2 : (9 : ZMod 12) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} :=
        AddSubgroup.subset_closure (by simp [c])
      have heq : (1 : ZMod 12) = (9 : ZMod 12) - ((4 : ZMod 12) + 4) := by decide
      rw [heq]
      exact sub_mem hc2 (add_mem hc1 hc1)
    have hnat : (x.val • (1 : ZMod 12)) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} :=
      nsmul_mem h1 x.val
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hnat
  refine ⟨hconn, ?_⟩
  let s : ZMod 12 → Matrix (ZMod 12) (ZMod 12) (ZMod 3) := fun j =>
    (shift j).map (Int.cast : ℤ → ZMod 3)
  have hs_mul : ∀ a b : ZMod 12, s a * s b = s (a + b) := fun a b => by
    ext i j
    simp only [s, Matrix.mul_apply, Matrix.map_apply, ← Int.cast_mul, ← Int.cast_sum]
    have h := congrFun (congrFun (shift_mul a b) i) j
    simpa [Matrix.mul_apply] using congrArg (Int.cast : ℤ → ZMod 3) h
  let P : Matrix (ZMod 12) (ZMod 12) (ZMod 3) :=
    s 0 + s 1 + s 2 + s 3 - s 5 - s 6 - s 7
  have hB_map : (biadj c).map (Int.cast : ℤ → ZMod 3) = s 0 + s 4 + s 9 := by
    ext i j
    simp [biadj, Fin.sum_univ_three, c, s]
  have hs0 : s 0 = 1 := by
    ext i j
    simp only [s, shift_zero, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hBP : (biadj c).map (Int.cast : ℤ → ZMod 3) * P = s 1 - 1 := by
    rw [hB_map]
    dsimp [P]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, hs_mul]
    rw [show (0 : ZMod 12) + 0 = 0 from rfl, show (0 : ZMod 12) + 1 = 1 from rfl,
      show (0 : ZMod 12) + 2 = 2 from rfl, show (0 : ZMod 12) + 3 = 3 from rfl,
      show (0 : ZMod 12) + 5 = 5 from rfl, show (0 : ZMod 12) + 6 = 6 from rfl,
      show (0 : ZMod 12) + 7 = 7 from rfl,
      show (4 : ZMod 12) + 0 = 4 from rfl, show (4 : ZMod 12) + 1 = 5 from rfl,
      show (4 : ZMod 12) + 2 = 6 from rfl, show (4 : ZMod 12) + 3 = 7 from rfl,
      show (4 : ZMod 12) + 5 = 9 from rfl, show (4 : ZMod 12) + 6 = 10 from rfl,
      show (4 : ZMod 12) + 7 = 11 from rfl,
      show (9 : ZMod 12) + 0 = 9 from rfl, show (9 : ZMod 12) + 1 = 10 from rfl,
      show (9 : ZMod 12) + 2 = 11 from rfl, show (9 : ZMod 12) + 3 = 0 from rfl,
      show (9 : ZMod 12) + 5 = 2 from rfl, show (9 : ZMod 12) + 6 = 3 from rfl,
      show (9 : ZMod 12) + 7 = 4 from rfl]
    have h3 : (s 0 + s 0 + s 0 : Matrix (ZMod 12) (ZMod 12) (ZMod 3)) = 0 := by
      rw [hs0]; ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs <;> decide
    rw [← hs0]
    have hsum :
        s 0 + s 4 + s 9 + (s 1 + s 5 + s 10) + (s 2 + s 6 + s 11) + (s 3 + s 7 + s 0) -
            (s 5 + s 9 + s 2) - (s 6 + s 10 + s 3) - (s 7 + s 11 + s 4) =
          s 1 - s 0 + (s 0 + s 0 + s 0) := by
      abel
    rw [hsum, h3, add_zero]
  exact oneFactorTripled_of_mul_eq_shift_sub_one c hconn P hBP

end CorankOne

end Sandpile
