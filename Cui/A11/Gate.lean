module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

/-!
# The odd Fourier gate obstruction

Once the two anchors have been chosen, transpositions on the row side
alone suffice. The frequency table is specified by its inverse product
and its normalized central column and inverse central column.
-/

@[expose] public section

namespace A11.Gate

open Matrix

variable {I J K : Type*}

/-- One of two physical anchors leaves a nonconstant vector on its
complement, provided there is a third label. The third need not be physical. -/
theorem anchor {n : I → K} {S : I → Prop}
    (spare : ∀ a b : I, a ≠ b → ∃ t, t ≠ a ∧ t ≠ b)
    (actual : ∃ a b, a ≠ b ∧ S a ∧ S b)
    (varies : ∃ k l, n k ≠ n l) :
    ∃ i, S i ∧ ∃ k l, k ≠ i ∧ l ≠ i ∧ n k ≠ n l := by
  obtain ⟨a,b,ab,sa,sb⟩ := actual
  obtain ⟨t,ta,tb⟩ := spare a b ab
  obtain ⟨k,l,kl⟩ := varies
  apply Classical.byContradiction
  intro bad
  have constant : ∀ x, n x = n t := by
    intro x
    by_cases xa : x = a
    · exact Classical.byContradiction fun e =>
        bad ⟨b, sb, x, t, xa ▸ ab, tb, e⟩
    exact Classical.byContradiction fun e =>
      bad ⟨a, sa, x, t, xa, ta, e⟩
  exact kl ((constant k).trans (constant l).symm)

variable [Field K] [Fintype I] [DecidableEq I]

/-- Invariance under a single transposition forces equality of the two
frequency values whenever the corresponding counts differ. -/
theorem swapEqual {n g : I → K} {a b : I}
    (ne : n a ≠ n b)
    (swap : (∑ i, n i * g i) = ∑ i, n i * g (Equiv.swap a b i)) :
    g a = g b := by
  have ab : a ≠ b := fun e => ne (congrArg n e)
  have point : ∀ i, n i * g i - n i * g (Equiv.swap a b i) =
      (if i = a then n a * (g a - g b) else 0) +
      (if i = b then n b * (g b - g a) else 0) := by
    intro i
    by_cases ia : i = a
    · subst i
      simp [ab, mul_sub]
    by_cases ib : i = b
    · subst i
      simp [ia, mul_sub]
    simp [ia, ib, Equiv.swap_apply_of_ne_of_ne ia ib]
  have e : (n a - n b) * (g a - g b) = 0 := by
    have z := sub_eq_zero.mpr swap
    rw [← Finset.sum_sub_distrib] at z
    simp_rw [point] at z
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at z
    rw [← z]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))

/-- It is enough to compare every off-centre entry to one of two
distinguished entries whose counts differ. -/
theorem constantOff {n g : I → K} {i₀ : I}
    (varies : ∃ k l, k ≠ i₀ ∧ l ≠ i₀ ∧ n k ≠ n l)
    (swaps : ∀ a b, a ≠ i₀ → b ≠ i₀ →
      (∑ i, n i * g i) = ∑ i, n i * g (Equiv.swap a b i)) :
    ∃ c, ∀ i, i ≠ i₀ → g i = c := by
  obtain ⟨k,l,hk,hl,ne⟩ := varies
  have eq := swapEqual ne (swaps k l hk hl)
  refine ⟨g k, ?_⟩
  intro i hi
  by_cases e : n i = n k
  · have il : n i ≠ n l := fun z => ne (e.symm.trans z)
    exact (swapEqual il (swaps i l hi hl)).trans eq.symm
  exact swapEqual e (swaps i k hi hk)

variable [Fintype J] [DecidableEq J]

/-- Inverting the two-valued frequency vector. This argument uses no
positivity, conjugation, or division by two. -/
theorem inverseOff {F : Matrix I J K} {G : Matrix J I K} {m : K}
    {l : J → K} {i₀ : I} {j₀ : J} {c : K}
    (inv : G * F = m • (1 : Matrix J J K))
    (zeroCol : ∀ i, F i j₀ = 1) (zeroRow : ∀ j, G j i₀ = 1)
    (flat : ∀ i, i ≠ i₀ → (F *ᵥ l) i = c) {j : J} (hj : j ≠ j₀) :
    m * l j = (F *ᵥ l) i₀ - c := by
  let g := F *ᵥ l
  have a : ∑ i, G j i = 0 := by
    have z := congrArg (fun M : Matrix J J K => M j j₀) inv
    simpa [Matrix.mul_apply, zeroCol, Matrix.one_apply, hj] using z
  have b : G *ᵥ g = m • l := by
    rw [show g = F *ᵥ l from rfl, Matrix.mulVec_mulVec, inv,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have e : ∀ i, G j i * g i = G j i * c + if i = i₀ then g i₀ - c else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst i
      simp [zeroRow]
    simp [g, flat i hi, hi]
  have q := congrFun b j
  change (∑ i, G j i * g i) = m * l j at q
  simp_rw [e] at q
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, a, zero_mul, zero_add] at q
  simpa [g] using q.symm

/-- If both count vectors vary off their chosen anchors, the proposed
invariance of the inner gate sum is impossible. -/
theorem obstruction {F : Matrix I J K} {G : Matrix J I K} {m : K}
    {n : I → K} {l : J → K} {i₀ : I} {j₀ : J}
    (hm : m ≠ 0) (inv : G * F = m • (1 : Matrix J J K))
    (zeroCol : ∀ i, F i j₀ = 1) (zeroRow : ∀ j, G j i₀ = 1)
    (rowVar : ∃ k r, k ≠ i₀ ∧ r ≠ i₀ ∧ n k ≠ n r)
    (colVar : ∃ k r, k ≠ j₀ ∧ r ≠ j₀ ∧ l k ≠ l r)
    (swaps : ∀ a b, a ≠ i₀ → b ≠ i₀ →
      (∑ i, n i * (F *ᵥ l) i) = ∑ i, n i * (F *ᵥ l) (Equiv.swap a b i)) :
    False := by
  obtain ⟨c, flat⟩ := constantOff rowVar swaps
  obtain ⟨k,r,hk,hr,ne⟩ := colVar
  have eq := (inverseOff inv zeroCol zeroRow flat hk).trans
    (inverseOff inv zeroCol zeroRow flat hr).symm
  exact ne (mul_left_cancel₀ hm eq)

end A11.Gate
