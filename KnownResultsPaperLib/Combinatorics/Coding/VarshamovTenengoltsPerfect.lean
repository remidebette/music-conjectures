module

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Order.SuccPred.IntermediateValue

/-!
# Varshamov–Tenengolts codes are perfect single-deletion codes

The Varshamov–Tenengolts code `VT_a(n)` is the set of binary words `x` of length `n` with
`∑ (i + 1) x_i ≡ a (mod n + 1)` (PaperLib's `TauCeti.vtCode`, positions counted from `1`). For
every `n ≥ 1` and every `a`, each binary word of length `n - 1` is obtained by deleting one letter
from exactly one codeword: the single-deletion sets of the codewords are disjoint and cover all
words of length `n - 1`. The codeword is unique; the deleted position is not (deleting any letter
of a run gives the same word).

Musical reading: a rhythm of `n` pulses, each played or silent, from which one pulse has been
dropped, can be restored when it belongs to the code; and every rhythm of `n - 1` pulses is such a
dropped rhythm for exactly one rhythm of the code.

## Main results

* `TauCeti.vtSyndrome_insertNth`: inserting the letter `b` at position `p` adds `(p + 1) b` plus
  the number of ones of the word at positions `≥ p`.
* `TauCeti.exists_le_eq_of_step_down`: the discrete intermediate value theorem for steps down,
  from Tau Ceti's for steps up.
* `TauCeti.exists_mem_vtCode_deleteAt_eq`: every word of length `n - 1` is a deletion of a
  codeword (the covering half, which PaperLib does not have).
* `TauCeti.existsUnique_mem_vtCode_deleteAt_eq`: exactly one codeword, with PaperLib's
  `TauCeti.vtCode_single_deletion_unique` for the disjointness half.

## Proof

For a word `z` of length `n - 1` with `|z|` ones and `W(z) = ∑ (i + 1) z_i`, let `r` be
`a - W(z)` modulo `n + 1`. If `r ≤ |z|`, insert a `0` with exactly `r` ones to its right;
otherwise insert a `1` with exactly `n - r` zeros to its right. Both positions exist by a discrete
intermediate value argument: as the insertion point moves right, the number of ones to its right
falls by steps of at most one, and the position plus that number rises by steps of at most one.

## Source

V. I. Levenshtein, *On perfect codes in deletion and insertion metric*, Diskret. Mat. 3(1) (1991)
3–20, https://www.mathnet.ru/eng/dm771: the code, eq. (1.6) p. 5, perfect codes, definition p. 5,
and Theorem 2.1 p. 6, proof pp. 6–7 (pages of the Russian original; English translation Discrete
Math. Appl. 2(3) (1992) 241–258, https://doi.org/10.1515/dma.1992.2.3.241). The construction is
also in N. J. A. Sloane, *On single-deletion-correcting codes*,
https://arxiv.org/abs/math/0207197v1, Definition 2.1 p. 3 and p. 7. Single-deletion correction
is Levenshtein's 1965 theorem (V. I. Levenshtein, Dokl. Akad. Nauk SSSR 163(4) (1965) 845–848,
https://www.mathnet.ru/eng/dan31411, Theorem 1 p. 847), proved in PaperLib. The proof here is ours.

Related results already in PaperLib (AI-written, agent-reviewed): the size of an insertion ball,
`∑_{j ≤ s} C(n + s, j) (q - 1)^j` whatever the word (Levenshtein 1991, eq. (1.2) p. 4),
`List.card_insertionBall_eq`; a single-deletion ball has as many words as the word has runs
(eq. (1.3) p. 4), `List.card_deletionBall_one_eq_runCount`. For insertions no such perfect code
exists in general (Levenshtein 1991, Theorem 2.2 p. 8); that is not proved here.
-/

@[expose] public section

open Finset

namespace TauCeti

variable {m : ℕ}

/-- The number of ones of `z` at positions `≥ k`. -/
def onesFrom (z : Fin m → ZMod 2) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if k ≤ i.val then (z i).val else 0

theorem onesFrom_succ_le (z : Fin m → ZMod 2) (k : ℕ) : onesFrom z (k + 1) ≤ onesFrom z k :=
  sum_le_sum fun i _ ↦ by split_ifs <;> omega

theorem onesFrom_le_succ_add_one (z : Fin m → ZMod 2) (k : ℕ) :
    onesFrom z k ≤ onesFrom z (k + 1) + 1 := by
  have hle : onesFrom z k ≤ onesFrom z (k + 1) + ∑ i : Fin m, if i.val = k then 1 else 0 := by
    rw [onesFrom, onesFrom, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have := ZMod.val_lt (z i)
    split_ifs <;> omega
  have hone : (∑ i : Fin m, if i.val = k then 1 else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_id]
    exact card_le_one.2 fun i hi j hj ↦ Fin.ext ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
  omega

theorem onesFrom_zero (z : Fin m → ZMod 2) : onesFrom z 0 = ∑ i, (z i).val := by
  simp [onesFrom]

theorem onesFrom_self (z : Fin m → ZMod 2) : onesFrom z m = 0 :=
  sum_eq_zero fun i _ ↦ by split_ifs <;> first | rfl | omega

/-- A discrete intermediate value theorem for steps down of at most one, from Tau Ceti's
`Nat.exists_mem_Icc_eq_of_le_succ` in the order dual. -/
theorem exists_le_eq_of_step_down {f : ℕ → ℕ} {N c : ℕ} (hf : ∀ k < N, f k ≤ f (k + 1) + 1)
    (hN : f N ≤ c) (h0 : c ≤ f 0) : ∃ k ≤ N, f k = c := by
  obtain ⟨k, hk, hfk⟩ := Nat.exists_mem_Icc_eq_of_le_succ (f := fun k ↦ OrderDual.toDual (f k))
    (y := OrderDual.toDual c) (Nat.zero_le N) (fun i _ hi ↦ by
      change f i - 1 ≤ f (i + 1)
      have := hf i hi
      omega) h0 hN
  exact ⟨k, hk.2, hfk⟩

/-- Inserting the letter `b` at position `p` adds `(p + 1) b` to the Varshamov–Tenengolts
syndrome, plus the number of ones of the word at positions `≥ p`, which move one place right. -/
theorem vtSyndrome_insertNth (z : Fin m → ZMod 2) (p : Fin (m + 1)) (b : ZMod 2) :
    vtSyndrome 1 (Fin.insertNth p b z) =
      (p.val + 1) * b.val + vtSyndrome 1 z + onesFrom z p.val := by
  rw [vtSyndrome_one_eq, vtSyndrome_one_eq, Fin.sum_univ_succAbove _ p, onesFrom, add_assoc,
    ← sum_add_distrib]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rcases Fin.lt_or_le i.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    split_ifs <;> first | omega | simp
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    simp only [Fin.le_def, Fin.val_castSucc] at h
    simp only [h, ↓reduceIte, Fin.val_succ]
    ring

/-- Deleting the inserted letter gives the word back. -/
theorem deleteAt_insertNth (z : Fin m → ZMod 2) (p : Fin (m + 1)) (b : ZMod 2) :
    deleteAt (Fin.insertNth p b z) p = z := by
  funext i
  simp [deleteAt_apply]

/-- **Every word of length `n - 1` is a deletion of a word of `VT_a(n)`**, for every `a`. -/
theorem exists_mem_vtCode_deleteAt_eq (a : ZMod (m + 2)) (z : Fin m → ZMod 2) :
    ∃ x ∈ vtCode (m + 1) a, ∃ d, deleteAt x d = z := by
  set r := (a - (vtSyndrome 1 z : ZMod (m + 2))).val with hr
  have hrlt : r < m + 2 := ZMod.val_lt _
  have hcast : ((vtSyndrome 1 z + r : ℕ) : ZMod (m + 2)) = a := by
    rw [Nat.cast_add, hr, ZMod.natCast_zmod_val]
    ring
  by_cases hw : r ≤ onesFrom z 0
  · obtain ⟨k, hk, hfk⟩ := exists_le_eq_of_step_down (f := onesFrom z) (N := m)
      (fun k _ ↦ onesFrom_le_succ_add_one z k) (by rw [onesFrom_self]; omega) hw
    refine ⟨Fin.insertNth ⟨k, by omega⟩ 0 z, ?_, _, deleteAt_insertNth z _ 0⟩
    rw [mem_vtCode_iff, vtSyndrome_insertNth]
    simpa [hfk] using hcast
  · obtain ⟨k, ⟨-, hk⟩, hfk⟩ := Nat.exists_mem_Icc_eq_of_le_succ
      (f := fun k ↦ k + 1 + onesFrom z k) (y := r) (Nat.zero_le m)
      (fun k _ _ ↦ by
        have := onesFrom_succ_le z k
        simp only [Order.succ_eq_add_one]
        omega)
      (by omega) (by simp only [onesFrom_self]; omega)
    refine ⟨Fin.insertNth ⟨k, by omega⟩ 1 z, ?_, _, deleteAt_insertNth z _ 1⟩
    rw [mem_vtCode_iff, vtSyndrome_insertNth]
    have hval : (1 : ZMod 2).val = 1 := rfl
    rw [hval, mul_one, show (k + 1) + vtSyndrome 1 z + onesFrom z k = vtSyndrome 1 z + r by
      omega]
    exact hcast

/-- **Varshamov–Tenengolts codes are perfect single-deletion codes** (Levenshtein 1991,
Theorem 2.1): for every `a`, every binary word of length `n - 1` is obtained by one deletion from
exactly one word of `VT_a(n)`. -/
theorem existsUnique_mem_vtCode_deleteAt_eq (a : ZMod (m + 2)) (z : Fin m → ZMod 2) :
    ∃! x, x ∈ vtCode (m + 1) a ∧ ∃ d, deleteAt x d = z := by
  obtain ⟨x, hx, d, hd⟩ := exists_mem_vtCode_deleteAt_eq a z
  refine ⟨x, ⟨hx, d, hd⟩, fun x' ⟨hx', d', hd'⟩ ↦ ?_⟩
  exact vtCode_single_deletion_unique hx' hx (hd'.trans hd.symm)

end TauCeti
