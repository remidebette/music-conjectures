module

public import MusicConjectures.Paths.OwnOppositeSteps
public import MusicConjectures.Paths.TurnStocks

/-!
# Two steps equal to their own opposite, and two that differ by them

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0`, `2 b = 0` and `r = s + x`, where
`x` is `a`, `b` or `a + b`. Here `s` and `r` reach `x`, so that `OwnOpposites.lean` does not
apply when `x` is `a` or `b`.

**`isHamiltonDecomposableInto_of_differ`**: in any finite commutative group of 12 elements or
more, the graph splits into three Hamilton cycles. The layers are the copies of `0`, `a`, `b`,
`a + b`, and `s` climbs from one to the next. Blocks of two layers are inserted
(`TurnBlocks.lean`) in starts of 3 and 4 layers (`TurnStocks.lean`).
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

/-- For each `x` and closing, and each number of layers from 3, a start and a block. -/
theorem exists_turn (x c : Fin 4) (hx : x ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    ∃ T : Turn, T.Good (turns x) climb (plus c) 0 Fin.val ∧ ∃ k, n = T.n + k * T.d := by
  obtain ⟨k, hk⟩ : ∃ k, n = 3 + k * 2 ∨ n = 4 + k * 2 := ⟨(n - 3) / 2, by omega⟩
  fin_cases x
  · exact absurd rfl hx
  all_goals fin_cases c <;> rcases hk with hk | hk
  · exact ⟨turn103, turn103_good, k, hk⟩
  · exact ⟨turn104, turn104_good, k, hk⟩
  · exact ⟨turn113, turn113_good, k, hk⟩
  · exact ⟨turn114, turn114_good, k, hk⟩
  · exact ⟨turn123, turn123_good, k, hk⟩
  · exact ⟨turn124, turn124_good, k, hk⟩
  · exact ⟨turn133, turn133_good, k, hk⟩
  · exact ⟨turn134, turn134_good, k, hk⟩
  · exact ⟨turn203, turn203_good, k, hk⟩
  · exact ⟨turn204, turn204_good, k, hk⟩
  · exact ⟨turn213, turn213_good, k, hk⟩
  · exact ⟨turn214, turn214_good, k, hk⟩
  · exact ⟨turn223, turn223_good, k, hk⟩
  · exact ⟨turn224, turn224_good, k, hk⟩
  · exact ⟨turn233, turn233_good, k, hk⟩
  · exact ⟨turn234, turn234_good, k, hk⟩
  · exact ⟨turn303, turn303_good, k, hk⟩
  · exact ⟨turn304, turn304_good, k, hk⟩
  · exact ⟨turn313, turn313_good, k, hk⟩
  · exact ⟨turn314, turn314_good, k, hk⟩
  · exact ⟨turn323, turn323_good, k, hk⟩
  · exact ⟨turn324, turn324_good, k, hk⟩
  · exact ⟨turn333, turn333_good, k, hk⟩
  · exact ⟨turn334, turn334_good, k, hk⟩

/-- **Two steps equal to their own opposite, and two that differ by them**: three Hamilton cycles,
in every finite commutative group of 12 elements or more. -/
theorem isHamiltonDecomposableInto_of_differ [Finite A] {s r a b : A} (ha : a + a = 0)
    (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (six : [s, -s, r, -r, a, b].Nodup)
    (hr : r = s + a ∨ r = s + b ∨ r = s + (a + b)) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : 12 ≤ Nat.card A) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have ab : a ≠ b := by simp at six; tauto
  obtain ⟨x, hx, rx⟩ : ∃ x : Fin 4, x ≠ 0 ∧ r = s + spot a b x := by
    rcases hr with h | h | h
    exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩, ⟨3, by decide, h⟩]
  have gen' : AddSubgroup.closure {s, a, b} = ⊤ := by
    rw [← top_le_iff, ← gen, AddSubgroup.closure_le]
    have m : ∀ y ∈ ({s, a, b} : Set A), y ∈ AddSubgroup.closure {s, a, b} := fun y hy =>
      AddSubgroup.subset_closure hy
    rintro _ (rfl | rfl | rfl | rfl)
    · exact m _ (by simp)
    · rcases hr with h | h | h <;> rw [h]
      · exact add_mem (m _ (by simp)) (m _ (by simp))
      · exact add_mem (m _ (by simp)) (m _ (by simp))
      · exact add_mem (m _ (by simp)) (add_mem (m _ (by simp)) (m _ (by simp)))
    · exact m _ (by simp)
    · exact m _ (by simp)
  obtain ⟨n, hn, ⟨c, hc⟩, bij⟩ := layers ha hb a0 b0 ab gen'
  obtain ⟨T, good, k, rfl⟩ := exists_turn x c hx (n := n) (by omega)
  have apart : Apart ![s, r] a b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six
    have s0 : s ≠ 0 := by rintro rfl; simp at six
    have r0 : r ≠ 0 := by rintro rfl; simp at six
    refine ⟨?_, ?_, ?_, ?_, a0, b0, ab⟩
    · rintro ⟨i, d⟩ ⟨j, d'⟩ h
      fin_cases i <;> fin_cases j <;> cases d <;> cases d' <;> simp at h ⊢ <;> tauto
    all_goals intro i; fin_cases i
    exacts [s0, r0, ⟨six.1.2.2.2.1, six.2.1.2.2.1⟩, ⟨six.2.2.1.2.1, six.2.2.2.1.1⟩,
      ⟨six.1.2.2.2.2, six.2.1.2.2.2⟩, ⟨six.2.2.1.2.2, six.2.2.2.1.2⟩]
  obtain ⟨Q, hQ, turn⟩ := exists_round ha hb bij fun l p => by
    change _ = l.1 • s + 0 + spot a b p
    rw [add_zero]
  let P : Fin 3 → Equiv.Perm A := ![Equiv.addRight s, Equiv.addRight r, Q]
  have mv := moves ha hb apart turn (P := P) (fun i => by fin_cases i <;> rfl) rfl
  have e : ({s, r, a, b} : Set A) = Set.range ![s, r] ∪ {a, b} := by
    ext y
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_empty_iff_false]
    tauto
  rw [e]
  refine good.isHamiltonDecomposableInto (P := P) k (fun l p => l • s + spot a b p) bij
    (fun p => ?_) (fun l hl i p => ?_) mv.1 mv.2
  · rw [hc, zero_smul, zero_add, spot_plus ha hb, add_comm]
  · fin_cases i
    · change l • s + spot a b p + s = (l + 1) • s + spot a b (plus 0 p)
      rw [spot_plus ha hb, succ_nsmul]
      change _ = l • s + s + (spot a b p + 0)
      abel
    · change l • s + spot a b p + r = (l + 1) • s + spot a b (plus x p)
      rw [spot_plus ha hb, succ_nsmul, rx]
      abel
    · exact hQ ⟨l, hl⟩ p

end TurnBlocks
