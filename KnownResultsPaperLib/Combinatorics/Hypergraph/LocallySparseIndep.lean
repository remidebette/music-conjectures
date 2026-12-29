module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseLower

/-!
# Independent sets of sparse hypergraphs: the theorem for edges of 4 vertices

A linear hypergraph with edges of 4 vertices, no 3-cycle and at most `t³` edges through each
vertex, `t ≥ 16`, has an independent set of at least
`(1 / (288 e)) * (n / t) * (log t) ^ (1/3)` vertices, `n` the number of vertices
(`SparseHypergraph.IsLocallySparse.exists_indepSets_card_ge`). This is the case of edges of 4
vertices of the theorem of Verstraëte and Wilson, with a constant; the first proof of a bound
of this form is by Ajtai, Komlós, Pintz, Spencer and Szemerédi, for hypergraphs with no cycle of
length 2, 3 or 4.

It follows from `IsLocallySparse.exists_indepSets_mul_card_ge` with `A = t` and
`δ = (log t) ^ (1/3) / t`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Theorem 1,
  p. 2.
* M. Ajtai, J. Komlós, J. Pintz, J. Spencer, E. Szemerédi, *Extremal uncrowded hypergraphs*,
  J. Combin. Theory Ser. A 32 (1982), 321–335: Theorem 1.
* `notes/problems/green31-hypergraph-theorem.md` (the proof followed here).
-/

@[expose] public section

open Finset

namespace SparseHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- **Independent sets of a linear hypergraph with edges of 4 vertices and no 3-cycle**
(Verstraëte and Wilson, Theorem 1, for edges of 4 vertices). If every vertex lies in at most
`t ^ 3` edges, `t ≥ 16`, some independent set has at least
`(1 / (288 e)) * (|V| / t) * (log t) ^ (1/3)` vertices. -/
theorem IsLocallySparse.exists_indepSets_card_ge (hE : IsLocallySparse E) {t : ℝ}
    (ht : 16 ≤ t) (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ t ^ 3) :
    ∃ I ∈ indepSets E,
      1 / (288 * Real.exp 1) * ((Fintype.card V : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #I := by
  have ht0 : 0 < t := by linarith
  by_cases hV : 0 < Fintype.card V
  swap
  · refine ⟨∅, mem_indepSets.mpr fun e he hsub => ?_, ?_⟩
    · have h := Finset.card_le_card hsub
      rw [hE.card_eq e he, Finset.card_empty] at h
      omega
    · have h0 : (Fintype.card V : ℝ) = 0 := by exact_mod_cast (by omega : Fintype.card V = 0)
      rw [h0, zero_div, mul_zero, zero_mul]
      exact Nat.cast_nonneg _
  -- `log t ≥ 2`
  have hexp2 : Real.exp 2 ≤ t := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp (-(1 / 2)) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by
      rw [ha]
      exact (Real.exp_pos _).le
    have ha2 : 1 / 2 ≤ a := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [ha]
      linarith
    have h1 : Real.exp 2 * (a * a * a * a) = 1 := by
      rw [ha, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have a2 : 1 / 4 ≤ a * a := by
      have h := mul_le_mul ha2 ha2 (by norm_num : (0 : ℝ) ≤ 1 / 2) ha0
      linarith
    have a4 : 1 / 16 ≤ a * a * a * a := by
      have h := mul_le_mul a2 a2 (by norm_num : (0 : ℝ) ≤ 1 / 4) (mul_nonneg ha0 ha0)
      calc (1 : ℝ) / 16 = 1 / 4 * (1 / 4) := by norm_num
        _ ≤ a * a * (a * a) := h
        _ = a * a * a * a := by ring
    have h2 := mul_le_mul_of_nonneg_left a4 (Real.exp_pos 2).le
    rw [h1] at h2
    linarith
  have hlog2 : 2 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr hexp2
  have hlog0 : 0 ≤ Real.log t := by linarith
  have hlogt : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos ht0
    linarith
  -- `y` is the cube root of `log t`
  have h3 : (1 / 3 : ℝ) = (((3 : ℕ) : ℝ))⁻¹ := by norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log t ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hy3 : y ^ 3 = Real.log t := by
    rw [hy, h3]
    exact Real.rpow_inv_natCast_pow hlog0 (by norm_num)
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hyt : y ≤ t / 3 := by
    have h256 : 256 ≤ t ^ 2 := by nlinarith
    have h1 : 256 * t ≤ t ^ 2 * t := mul_le_mul_of_nonneg_right h256 ht0.le
    have h2 : (t / 3) ^ 3 = t ^ 2 * t / 27 := by ring
    have h4 : Real.log t ≤ (t / 3) ^ 3 := by
      rw [h2]
      linarith
    have h5 := Real.rpow_le_rpow hlog0 h4 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← hy, h3, Real.pow_rpow_inv_natCast (by linarith : (0 : ℝ) ≤ t / 3) (by norm_num)] at h5
    exact h5
  -- `δ = y / t`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = y / t := ⟨_, rfl⟩
  have hδt : δ * t = y := by
    rw [hδdef, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one]
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact div_pos hy0 ht0
  have hδ : δ ≤ 1 / 3 := by
    rw [hδdef, div_le_iff₀ ht0]
    linarith
  obtain ⟨I, hI, hmain⟩ := hE.exists_indepSets_mul_card_ge (pow_nonneg ht0.le 3) hdeg hδ0 hδ ht
    (le_refl (t ^ 3)) hV
  refine ⟨I, hI, ?_⟩
  -- the three terms are at most `6 t y²`
  have hX : t + 3 * t ^ 3 * δ ^ 2 + (2 + Real.log t) / δ ≤ 6 * t * y ^ 2 := by
    have e1 : 3 * t ^ 3 * δ ^ 2 = 3 * t * y ^ 2 := by
      rw [← hδt]
      ring
    have e2 : (2 + Real.log t) / δ ≤ 2 * t * y ^ 2 := by
      rw [div_le_iff₀ hδ0]
      have h1 : 2 * t * y ^ 2 * δ = 2 * y ^ 2 * (δ * t) := by ring
      have h2 : 2 * y ^ 2 * y = 2 * y ^ 3 := by ring
      rw [h1, hδt, h2, hy3]
      linarith
    have e3 : t ≤ t * y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy2 ht0.le
      linarith
    rw [e1]
    linarith
  have hI0 : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have h1 := hmain.trans (mul_le_mul_of_nonneg_left hX hI0)
  have hK : (0 : ℝ) < 8 * (2 * Real.exp 1 * 3) := by
    have := Real.exp_pos 1
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK, ← hy3] at h1
  have hD : (0 : ℝ) < 288 * Real.exp 1 * t :=
    mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) ht0
  have e4 : 1 / (288 * Real.exp 1) * ((Fintype.card V : ℝ) / t) * y =
      (Fintype.card V : ℝ) * y / (288 * Real.exp 1 * t) := by ring
  rw [← hy, e4, div_le_iff₀ hD]
  have hy20 : 0 < y ^ 2 := by linarith
  refine le_of_mul_le_mul_right ?_ hy20
  calc (Fintype.card V : ℝ) * y * y ^ 2 = y ^ 3 * (Fintype.card V : ℝ) := by ring
    _ ≤ #I * (6 * t * y ^ 2) * (8 * (2 * Real.exp 1 * 3)) := h1
    _ = #I * (288 * Real.exp 1 * t) * y ^ 2 := by ring

end SparseHypergraph
