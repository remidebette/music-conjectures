module

public import Mathlib.Algebra.Algebra.Basic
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
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Abel
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import PaperLib.Combinatorics.ChipFiring.CriticalGroup

/-!
# The sandpile group of the triads and of the notes: where the factor three comes from

The sandpile group (critical group, graph Jacobian) of a connected graph is the torsion of the
cokernel of its Laplacian, and its order is the number of spanning trees. Both are in PaperLib:
`SimpleGraph.criticalGroup` is `(G.lapMatrix ℤ).intCriticalGroup`, and
`SimpleGraph.Connected.natCard_criticalGroup_eq_spanningTreeCount` is Kirchhoff's order formula
(PaperLib file `PaperLib/Combinatorics/ChipFiring/CriticalGroup.lean`, release v4.36.0: the
statements were read, the proofs are written by AI agents and reviewed only by agents). The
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

**What is proved here.** `lapTriad_mul`: for any commutative ring, any `k` and any `B`,

  `lapTriad k B * swapTriad k B = fromBlocks (k² • 1 - B * Bᵀ) 0 0 (k² • 1 - Bᵀ * B)`.

This identity is what the problem note (`notes/problems/sandpile-tonnetz.md`) builds on: the
eigenvalues of `lapTriad k B` are `k ± σ` over the singular values `σ` of `B`, so its nonzero
eigenvalues multiply to `k` times those of `k² • 1 - Bᵀ * B`, and the triad graph of any note clock has
exactly three times as many spanning trees as its note graph. The note graph is the triads'
**two-move graph** (two of P, L, R take a major triad to a major triad a third or a fifth away),
not a quotient of the triad graph: the triad graph is not a double cover of it, so the covering
theory of Reiner and Tseng does not apply (`notes/problems/sandpile-tonnetz.md`). Ours: no source
states the identity
in this form, as far as our search went; the nearest published results are
A. Berget, A. Manion, M. Maxwell, A. Potechin, V. Reiner, *The critical group of a line graph*,
Ann. Comb. 16 (2012) 449–488, Cor. 1.4 (arXiv 0904.1246), and V. Reiner,
D. Tseng, *Critical groups of covering, voltage and signed graphs*, Discrete Math. 318 (2014)
10–40, §9 (arXiv 1301.2977). For the triads of offsets in arithmetic progression (`0, 1, −1`,
a shape outside the survey below) the triad graph is the Möbius ladder (odd `n`) or the prism
(even `n`), whose groups are published: A. D. Mednykh, I. A. Mednykh, Doklady Math. 94 (2016)
445–449, Cor. 4 p. 448, and A. Dartois, F. Fiorenzi, P. Francini, European J. Combin. 24 (2003)
815–824, §3 pp. 818–821.

**What is stated and not proved** (`ThreeTimes`, `OneFactorTripled`): two of the three patterns
found by `scripts/sandpile.py` over the 1421 chord shapes of the note clocks of 5 to 42 notes,
without an exception. The first has the proof on paper outlined above (in the problem note), not
yet written in Lean.
The third (the invariant factors of the triads are those of the notes with exactly one multiplied
by three) is stated as "the notes' group is a subgroup of index three of the triads' group"; its
proof on paper covers part of the note clocks only (`notes/problems/sandpile-tonnetz.md`, "The
factor three").

**Proved here** (`sameAwayFromThree`): the second pattern, that away from the
prime three the two groups agree. Two matrices give maps between the two cokernels, one each way,
whose composites are multiplication by three (`natCard_criticalGroup_nsmul_eq`, for any `k`-regular
bipartite block form and any `m` prime to `k`).
-/

@[expose] public section

namespace MusicConjectures.Sandpile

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

/-! ### The patterns, stated only -/

/-- **Ours, not proved here**; the proof on paper is in `notes/problems/sandpile-tonnetz.md`: a
`k`-regular bipartite graph has `k` times as many spanning trees as the multigraph whose Laplacian
is `k² - Bᵀ * B`, so on every note clock the triads have three times as many as the notes. Stated with
the critical groups, whose orders are those counts (Biggs, as above). -/
def ThreeTimes : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Fin 3 → ZMod n),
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

/-! ### The factor three itself, stated only -/

/-- **Pattern 3, ours, stated and not proved in Lean.** On a note clock where the three offsets reach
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

end MusicConjectures.Sandpile
