module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.LinearIndep
public import MusicConjectures.Chords.SidonLog
public import MusicConjectures.Chords.SidonLogGroup

/-!
# A logarithm above the cube root, in every finite abelian group, and in every finite group

Every finite abelian group of order `n ≥ 65536 ^ 60` has a Sidon set (a chord in which no
interval occurs twice; here in the sense of Babai and Sós, `Finset.IsBabaiSosSidon`) of at least
`(1 / (165888 e)) * (n log n) ^ (1/3)` elements
(`Finset.exists_isBabaiSosSidon_mul_log_le_of_card`).

`SidonLog.lean` proves this given a theorem on the independent sets of hypergraphs with edges of
4 vertices, `Finset.SparseLinearIndepDeg`. That theorem is
`SparseHypergraph.exists_subset_card_ge_of_linear`
(`KnownResultsPaperLib/Combinatorics/Hypergraph/LinearIndep.lean`), so the hypothesis holds:
`Finset.sparseLinearIndepDeg`.

`Finset.exists_isMulBabaiSosSidon_mul_log_le_of_card` is the same bound in every finite group,
abelian or not, for Sidon sets of the first kind in the sense of Babai and Sós
(`SidonLogGroup.lean`).

The bound `(n log n) ^ (1/3)` is that of Ajtai, Komlós and Szemerédi for Sidon sequences of
integers; the statement for every finite abelian group was not found in the literature
(`notes/problems/green31-above-cube-root.md`, Theorem 3).

## Sources

* M. Ajtai, J. Komlós, E. Szemerédi, *A dense infinite Sidon sequence*, European J. Combin. 2
  (1981), 1–11: the Theorem, p. 1.
* R. Duke, H. Lefmann, V. Rödl, *On uncrowded hypergraphs*, Random Structures & Algorithms 6
  (1995), 209–212: Theorem 2, p. 210.
* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Theorem 1,
  p. 2.
-/

@[expose] public section

namespace Finset

universe u

/-- **The theorem on sparse hypergraphs holds** (Duke, Lefmann and Rödl, Theorem 2, p. 210, for
edges of 4 vertices), with the constant `1 / (2304 e)` from `t = 16 ^ 4` on. -/
theorem sparseLinearIndepDeg : SparseLinearIndepDeg.{u} (1 / (2304 * Real.exp 1)) 65536 :=
  fun _ _ X E _ ht hE hlin hdeg =>
    SparseHypergraph.exists_subset_card_ge_of_linear X E ht hE hlin hdeg

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- **A logarithm above the cube root.** Every finite abelian group of order
`n ≥ 65536 ^ 60` has a Sidon set `S` in the sense of Babai and Sós with
`(1 / (2304 e)) / 72 * (n log n) ^ (1/3) ≤ |S|`. -/
theorem exists_isBabaiSosSidon_mul_log_le_of_card
    (hn : (65536 : ℝ) ^ 60 ≤ (Fintype.card G : ℝ)) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧
      1 / (2304 * Real.exp 1) / 72 *
        ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) ^ (1 / 3 : ℝ) ≤ #S := by
  have hc : (0 : ℝ) ≤ 1 / (2304 * Real.exp 1) :=
    (div_pos one_pos (mul_pos (by norm_num) (Real.exp_pos 1))).le
  have hmax : max (5 : ℝ) 65536 = 65536 := max_eq_right (by norm_num)
  refine exists_isBabaiSosSidon_mul_log_le_of_deg sparseLinearIndepDeg hc (by norm_num) ?_
  rw [hmax]
  exact hn

/-- **A logarithm above the cube root, in every finite group.** Every finite group of order
`n ≥ 65536 ^ 60`, abelian or not, has a Sidon set `S` of the first kind in the sense of Babai and
Sós (`Finset.IsMulBabaiSosSidon`) with `(1 / (2304 e)) / 72 * (n log n) ^ (1/3) ≤ |S|`. -/
theorem exists_isMulBabaiSosSidon_mul_log_le_of_card {H : Type u} [Group H] [DecidableEq H]
    [Fintype H] (hn : (65536 : ℝ) ^ 60 ≤ (Fintype.card H : ℝ)) :
    ∃ S : Finset H, S.IsMulBabaiSosSidon ∧
      1 / (2304 * Real.exp 1) / 72 *
        ((Fintype.card H : ℝ) * Real.log (Fintype.card H)) ^ (1 / 3 : ℝ) ≤ #S := by
  have hc : (0 : ℝ) ≤ 1 / (2304 * Real.exp 1) :=
    (div_pos one_pos (mul_pos (by norm_num) (Real.exp_pos 1))).le
  have hmax : max (8 : ℝ) 65536 = 65536 := max_eq_right (by norm_num)
  obtain ⟨S, hS, hb⟩ := exists_isMulBabaiSosSidon_mul_log_le (G := H)
    (sparseLinearIndepDeg.sparseLinearIndep hc (by norm_num)) (div_nonneg hc (by norm_num))
    (by rw [hmax]; exact hn)
  have h72 : 1 / (2304 * Real.exp 1) / 72 = 1 / (2304 * Real.exp 1) / 4 / 18 := by ring
  rw [h72]
  exact ⟨S, hS, hb⟩

end Finset
