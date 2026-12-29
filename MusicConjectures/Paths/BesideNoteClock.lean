module

public import MusicConjectures.Paths.StepBlockStocks1

/-!
# A note clock of any even length and a group of 8

`r` goes round a note clock of `n` notes, and `s`, `t` reach a group of 8 elements where `4 s = 0`
and `2 s + 2 t = 0`. This is `ZMod 2 × ZMod 4 × ZMod n`. As `n r = 0`, the step `r` alone makes 8
tours, whatever `n`, and parity stops the exchanges of `LayerStages.lean`. A start of 4 layers and a
block of 2 settle every even `n ≥ 4` (`stock1` of `StepBlockStocks1.lean`).

The same group of 8 is reached when `n r = 2 s` instead. For `n` even this is
`ZMod 2 × ZMod 2 × ZMod (2 n)`, where `r` has index 4 and the two others have order 4. A start of 2
layers and a block of 2 settle every even `n ≥ 2` (`stock2`).

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace StepBlocks

open SimpleGraph

universe v

/-- Six different neighbours, as an injective map. -/
theorem val_injective {A : Type v} [AddCommGroup A] {s r t : A} (s2 : s + s ≠ 0) (r2 : r + r ≠ 0)
    (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0)
    (rt' : r + t ≠ 0) : Function.Injective (val ![s, r, t]) := by
  have neg : ∀ {x y : A}, x + y ≠ 0 → x ≠ -y ∧ -y ≠ x ∧ y ≠ -x ∧ -x ≠ y := fun {x y} h =>
    ⟨fun k => h (by rw [k, neg_add_cancel]), fun k => h (by rw [← k, neg_add_cancel]),
      fun k => h (by rw [k, add_neg_cancel]), fun k => h (by rw [← k, add_neg_cancel])⟩
  have a1 := neg s2
  have a2 := neg r2
  have a3 := neg t2
  have a4 := neg sr'
  have a5 := neg st'
  have a6 := neg rt'
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> simp [val] at h ⊢ <;> tauto

/-- The group of 8 in which `4 s = 0` and `2 s + 2 t = 0`, as a layer. -/
theorem exists_layer_eight {A : Type v} [AddCommGroup A] {s t : A} (hs : 4 • s = 0)
    (hst : 2 • s + 2 • t = 0) :
    ∃ ι : ZMod 2 × ZMod 4 →+ A, ι (0, 1) = s ∧ ι (1, 3) = t ∧ ι (0, 2) = 2 • s := by
  have lift : ∀ (m : ℕ) (x : A), m • x = 0 → ∃ f : ZMod m →+ A, f 1 = x := fun m x h =>
    ⟨ZMod.lift m ⟨zmultiplesHom A x, by rw [zmultiplesHom_apply, natCast_zsmul, h]⟩, by
      simpa using ZMod.lift_coe m ⟨zmultiplesHom A x, by
        rw [zmultiplesHom_apply, natCast_zsmul, h]⟩ 1⟩
  obtain ⟨f, hf⟩ := lift 2 (s + t) (by rw [smul_add, hst])
  obtain ⟨g, hg⟩ := lift 4 s hs
  have h3 : g 3 = 3 • s := by rw [← hg, ← map_nsmul]; rfl
  have h2 : g 2 = 2 • s := by rw [← hg, ← map_nsmul]; rfl
  refine ⟨f.coprod g, by simp [hg], ?_, by simp [h2]⟩
  have : t = s + t + 3 • s - 4 • s := by abel
  rw [AddMonoidHom.coprod_apply, hf, h3]
  rwa [hs, sub_zero, eq_comm] at this

/-- **`ZMod 2 × ZMod 4 × ZMod n`, `n ≥ 4` even**, with `r` round the note clock of `n` notes and
`s`, `t` in the group of 8: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_beside_eight {A : Type v} [AddCommGroup A] {s r t : A} {n : ℕ}
    (hn : 4 ≤ n) (even : Even n) (hs : 4 • s = 0) (hst : 2 • s + 2 • t = 0) (hr : n • r = 0)
    (card : Nat.card A = 8 * n) (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t)
    (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + k * 2 := by
    obtain ⟨j, rfl⟩ := even
    exact ⟨j - 2, by omega⟩
  obtain ⟨ι, h1, h2, -⟩ := exists_layer_eight hs hst
  have e : ({s, r, t} : Set A) = Set.range ![s, r, t] := by
    ext x
    simp [eq_comm]
    tauto
  rw [e] at gen ⊢
  refine Stock.stock1_good.isHamiltonDecomposableInto (z := r) (ι := ι) k
    (val_injective s2 r2 t2 sr st rt sr' st' rt') (fun i => ?_) (hr.trans (map_zero ι).symm)
    (card.trans (by simp [Stock.stock1]; ring)) gen
  fin_cases i
  · change s = 0 • r + ι (0, 1)
    rw [h1, zero_smul, zero_add]
  · change r = 1 • r + ι (0, 0)
    rw [show ((0, 0) : ZMod 2 × ZMod 4) = 0 from rfl, map_zero, one_smul, add_zero]
  · change t = 0 • r + ι (1, 3)
    rw [h2, zero_smul, zero_add]

/-- **`ZMod 2 × ZMod 2 × ZMod (2 n)`, `n` even**, with a step `r` of index 4 and two steps of
order 4 in a group of 8 that holds `n r`: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_through_eight {A : Type v} [AddCommGroup A] {s r t : A} {n : ℕ}
    (hn : 2 ≤ n) (even : Even n) (hs : 4 • s = 0) (hst : 2 • s + 2 • t = 0) (hr : n • r = 2 • s)
    (card : Nat.card A = 8 * n) (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t)
    (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k * 2 := by
    obtain ⟨j, rfl⟩ := even
    exact ⟨j - 1, by omega⟩
  obtain ⟨ι, h1, h2, h3⟩ := exists_layer_eight hs hst
  have e : ({s, r, t} : Set A) = Set.range ![s, r, t] := by
    ext x
    simp [eq_comm]
    tauto
  rw [e] at gen ⊢
  refine Stock.stock2_good.isHamiltonDecomposableInto (z := r) (ι := ι) k
    (val_injective s2 r2 t2 sr st rt sr' st' rt') (fun i => ?_) (hr.trans h3.symm)
    (card.trans (by simp [Stock.stock2]; ring)) gen
  fin_cases i
  · change s = 0 • r + ι (0, 1)
    rw [h1, zero_smul, zero_add]
  · change r = 1 • r + ι (0, 0)
    rw [show ((0, 0) : ZMod 2 × ZMod 4) = 0 from rfl, map_zero, one_smul, add_zero]
  · change t = 0 • r + ι (1, 3)
    rw [h2, zero_smul, zero_add]

end StepBlocks
