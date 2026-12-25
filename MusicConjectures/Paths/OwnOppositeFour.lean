module

public import MusicConjectures.Paths.OwnOppositeSteps
public import MusicConjectures.Paths.TurnStocks

/-!
# Four neighbours, two of them their own opposites

**`isHamiltonDecomposableInto_two_of_own_opposites`**: `r`, `a` and `b` generate a finite
commutative group, with `2 a = 0`, `2 b = 0` and `r`, `-r`, `a`, `b` different. The graph of
`±r`, `a`, `b` splits into two Hamilton cycles.

This is part of the theorem on four neighbours of J.-C. Bermond, O. Favaron and M. Maheo; the
case of steps equal to their own opposite is in G. Fan, D. R. Lick and J. Liu, Discrete Math.
158 (1996) 49–62, Theorem 3.6 p. 56. The proof here is our own: layers `0`, `a`, `b`, `a + b`,
and a block of two layers (`TurnBlocks.lean`).
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

theorem exists_pair (c : Fin 4) {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : Turn, T.Good turnsOne climbOne (plus c) 0 Fin.val ∧ ∃ k, n = T.n + k * T.d := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 + k * 2 ∨ n = 3 + k * 2 := ⟨(n - 2) / 2, by omega⟩
  fin_cases c <;> rcases hk with hk | hk
  · exact ⟨pair02, pair02_good, k, hk⟩
  · exact ⟨pair03, pair03_good, k, hk⟩
  · exact ⟨pair12, pair12_good, k, hk⟩
  · exact ⟨pair13, pair13_good, k, hk⟩
  · exact ⟨pair22, pair22_good, k, hk⟩
  · exact ⟨pair23, pair23_good, k, hk⟩
  · exact ⟨pair32, pair32_good, k, hk⟩
  · exact ⟨pair33, pair33_good, k, hk⟩

/-- **Four neighbours `±r`, `a`, `b`, with `a` and `b` their own opposites**: two Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_two_of_own_opposites [Finite A] {r a b : A} (ha : a + a = 0)
    (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : a ≠ b) (r2 : r + r ≠ 0)
    (gen : AddSubgroup.closure {r, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, a, b}) 2 := by
  obtain ⟨n, hn, ⟨c, hc⟩, bij⟩ := layers ha hb a0 b0 ab gen
  have two : 2 ≤ n := by
    by_contra h
    obtain ⟨⟨l, p⟩, h1⟩ := bij.2 r
    have l0 : l.1 = 0 := by omega
    simp only [l0, zero_smul, zero_add] at h1
    apply r2
    rw [← h1, ← spot_plus ha hb, plus_self]
    rfl
  obtain ⟨T, good, k, rfl⟩ := exists_pair c two
  have rn : ∀ {x : A}, x + x = 0 → r ≠ x ∧ -r ≠ x := fun {x} hx => by
    refine ⟨fun h => r2 (by rw [h, hx]), fun h => r2 ?_⟩
    rw [← neg_eq_zero, neg_add, h, hx]
  have apart : Apart ![r] a b := by
    refine ⟨?_, ?_, ?_, ?_, a0, b0, ab⟩
    · rintro ⟨i, d⟩ ⟨j, d'⟩ h
      have k1 : r ≠ -r := fun h => r2 (eq_neg_iff_add_eq_zero.1 h)
      fin_cases i; fin_cases j
      cases d <;> cases d' <;> first | rfl | exact absurd h k1 | exact absurd h.symm k1
    all_goals intro i; fin_cases i
    exacts [fun h => r2 (by rw [show r = 0 from h, add_zero]), rn ha, rn hb]
  obtain ⟨Q, hQ, turn⟩ := exists_round ha hb bij fun l p => by
    change _ = l.1 • r + 0 + spot a b p
    rw [add_zero]
  let P : Fin 2 → Equiv.Perm A := ![Equiv.addRight r, Q]
  have mv := moves ha hb apart turn (P := P) (fun i => by fin_cases i; rfl) rfl
  have e : ({r, a, b} : Set A) = Set.range ![r] ∪ {a, b} := by
    ext y
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_empty_iff_false]
    tauto
  rw [e]
  refine good.isHamiltonDecomposableInto (P := P) k (fun l p => l • r + spot a b p) bij
    (fun p => ?_) (fun l hl i p => ?_) mv.1 mv.2
  · rw [hc, zero_smul, zero_add, spot_plus ha hb, add_comm]
  · fin_cases i
    · change l • r + spot a b p + r = (l + 1) • r + spot a b p
      rw [succ_nsmul]
      abel
    · exact hQ ⟨l, hl⟩ p

end TurnBlocks
