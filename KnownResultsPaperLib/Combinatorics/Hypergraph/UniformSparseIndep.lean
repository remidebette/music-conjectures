module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.UniformSparseLower

/-!
# Independent sets of sparse hypergraphs: the theorem for edges of any size

A linear hypergraph with edges of `s ≥ 2` vertices, no 3-cycle and at most `t ^ (s - 1)` edges
through each vertex has an independent set of at least
`c (n / t) (log t) ^ (1 / (s - 1))` vertices, `n` the number of vertices, with
`c = 1 / (16 e s² 2 ^ s (s + 2))`, when `t ≥ 16` and `s² 2 ^ s log t ≤ t`
(`UniformSparse.exists_indepSets_card_ge_of_cycleFree`). This is the theorem of Verstraëte
and Wilson with a constant; for `s = 2` the hypergraph is a graph with no triangle, and the
first proof for `s ≥ 3` is by Ajtai, Komlós, Pintz, Spencer and Szemerédi, for hypergraphs
with no cycle of length 2, 3 or 4. `LocallySparseIndep.lean` has the case
`s = 4` with a better constant.

It follows from `UniformSparse.exists_indepSets_mul_card_ge` with `A = t` and
`δ = (log t) ^ (1 / (s - 1)) / t`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Theorem 1,
  p. 2.
* M. Ajtai, J. Komlós, J. Pintz, J. Spencer, E. Szemerédi, *Extremal uncrowded hypergraphs*,
  J. Combin. Theory Ser. A 32 (1982), 321–335: Theorem 1.
-/

@[expose] public section

open Finset

open SparseHypergraph (indepSets IsCycleFree mem_indepSets)

namespace UniformSparse

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)} {s : ℕ}

/-- **Independent sets of a linear hypergraph with edges of `s` vertices and no 3-cycle**
(Verstraëte and Wilson, Theorem 1). If every vertex lies in at most `t ^ (s - 1)` edges, with
`t ≥ 16` and `s² 2 ^ s log t ≤ t`, some independent set has at least
`(1 / (16 e s² 2 ^ s (s + 2))) * (|V| / t) * (log t) ^ (1 / (s - 1))` vertices. -/
theorem exists_indepSets_card_ge_of_cycleFree (hE : IsCycleFree E)
    (hcard : ∀ e ∈ E, #e = s) (hs : 2 ≤ s) {t : ℝ} (ht : 16 ≤ t)
    (hrt : ratio s * Real.log t ≤ t)
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ t ^ (s - 1)) :
    ∃ I ∈ indepSets E,
      1 / (8 * (2 * Real.exp 1 * ratio s) * (((s - 1 : ℕ) : ℝ) + 3)) *
        ((Fintype.card V : ℝ) / t) * Real.log t ^ (((s - 1 : ℕ) : ℝ)⁻¹) ≤ #I := by
  have ht0 : 0 < t := by linarith
  have hr : 1 ≤ ratio s := one_le_ratio (by omega)
  by_cases hV : 0 < Fintype.card V
  swap
  · refine ⟨∅, mem_indepSets.mpr fun e he hsub => ?_, ?_⟩
    · have h := Finset.card_le_card hsub
      rw [hcard e he, Finset.card_empty] at h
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
  -- `y` is the root of order `s - 1` of `log t`
  have hs1 : s - 1 ≠ 0 := by omega
  have hsucc : s - 1 = (s - 2) + 1 := by omega
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log t ^ (((s - 1 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hypow : y ^ (s - 1) = Real.log t := by
    rw [hy]
    exact Real.rpow_inv_natCast_pow hlog0 hs1
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.one_le_rpow (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hy0 : 0 < y := by linarith
  have hq1 : 1 ≤ y ^ (s - 2) := one_le_pow₀ hy1
  have hq0 : 0 < y ^ (s - 2) := by linarith
  have hyq : y ^ (s - 2) * y = Real.log t := by
    rw [← hypow, hsucc, pow_succ]
  have hyL : y ≤ Real.log t := by
    have h := mul_le_mul_of_nonneg_right hq1 hy0.le
    rw [one_mul, hyq] at h
    exact h
  -- `δ = y / t`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = y / t := ⟨_, rfl⟩
  have hδt : δ * t = y := by
    rw [hδdef, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one]
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact div_pos hy0 ht0
  have hδ : δ * ratio s ≤ 1 := by
    have h1 : ratio s * y ≤ t :=
      (mul_le_mul_of_nonneg_left hyL (by linarith : (0 : ℝ) ≤ ratio s)).trans hrt
    have h2 : δ * ratio s = ratio s * y / t := by
      rw [hδdef]
      ring
    rw [h2, div_le_one ht0]
    exact h1
  obtain ⟨I, hI, hmain⟩ := exists_indepSets_mul_card_ge hE hcard hs
    (pow_nonneg ht0.le (s - 1)) hdeg hδ0 hδ ht (le_refl (t ^ (s - 1))) hV
  refine ⟨I, hI, ?_⟩
  -- the three terms are at most `(s + 2) t y ^ (s - 2)`
  have hc0 : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hX : t + ((s - 1 : ℕ) : ℝ) * t ^ (s - 1) * δ ^ (s - 2) + (2 + Real.log t) / δ ≤
      (((s - 1 : ℕ) : ℝ) + 3) * t * y ^ (s - 2) := by
    have hp : t ^ (s - 1) = t ^ (s - 2) * t := by
      rw [hsucc, pow_succ]
    have e1 : ((s - 1 : ℕ) : ℝ) * t ^ (s - 1) * δ ^ (s - 2) =
        ((s - 1 : ℕ) : ℝ) * t * y ^ (s - 2) := by
      rw [hp, ← hδt, mul_pow]
      ring
    have e2 : (2 + Real.log t) / δ ≤ 2 * t * y ^ (s - 2) := by
      rw [div_le_iff₀ hδ0]
      have h1 : 2 * t * y ^ (s - 2) * δ = 2 * (y ^ (s - 2) * (δ * t)) := by ring
      rw [h1, hδt, hyq]
      linarith
    have e3 : t ≤ t * y ^ (s - 2) := by
      have := mul_le_mul_of_nonneg_left hq1 ht0.le
      linarith
    rw [e1]
    linarith
  have hI0 : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have h1 := hmain.trans (mul_le_mul_of_nonneg_left hX hI0)
  have hK : (0 : ℝ) < 8 * (2 * Real.exp 1 * ratio s) := by
    have h2 := mul_pos (Real.exp_pos 1) (by linarith : (0 : ℝ) < ratio s)
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK, ← hyq] at h1
  have hc3 : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) + 3 := by linarith
  have hD : (0 : ℝ) < 8 * (2 * Real.exp 1 * ratio s) * (((s - 1 : ℕ) : ℝ) + 3) * t :=
    mul_pos (mul_pos hK hc3) ht0
  have e4 : 1 / (8 * (2 * Real.exp 1 * ratio s) * (((s - 1 : ℕ) : ℝ) + 3)) *
      ((Fintype.card V : ℝ) / t) * y =
      (Fintype.card V : ℝ) * y /
        (8 * (2 * Real.exp 1 * ratio s) * (((s - 1 : ℕ) : ℝ) + 3) * t) := by
    rw [div_mul_div_comm, one_mul, div_mul_eq_mul_div]
  rw [← hy, e4, div_le_iff₀ hD]
  refine le_of_mul_le_mul_right ?_ hq0
  calc (Fintype.card V : ℝ) * y * y ^ (s - 2) = y ^ (s - 2) * y * (Fintype.card V : ℝ) := by ring
    _ ≤ #I * ((((s - 1 : ℕ) : ℝ) + 3) * t * y ^ (s - 2)) * (8 * (2 * Real.exp 1 * ratio s)) := h1
    _ = #I * (8 * (2 * Real.exp 1 * ratio s) * (((s - 1 : ℕ) : ℝ) + 3) * t) * y ^ (s - 2) := by
        ring

end UniformSparse
