module

public import KnownResults.Combinatorics.Graph.CutSmallPart1
public import KnownResults.Combinatorics.Graph.CutSmallPart2
public import KnownResults.Combinatorics.Graph.CutSmallPart3

/-!
# Enough cuts for every modulus below 2000

* **`CyclicCut.enough_of_lt_2000`**: for `3 ≤ m < 2000` and any `a`, one of `a`, `a + 1`, `a + 2` has enough
  cuts. The kernel checks the table of `CutSmallRows.lean` with `CutSmall.lean`.
-/

@[expose] public section

namespace CyclicCut

private theorem below_three : IsTableBelow smallRows 3 := by
  have h : smallRows.getD 0 0 = 1 ∧ smallRows.getD 1 0 = 1 := by decide +kernel
  intro i hi a ha
  obtain rfl : a = 0 := by omega
  have h1 : smallRows.getD i 0 = 1 := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact h.1
    · exact h.2
  rw [h1]
  exact one_le_cutCount_zero (by omega)

/-- **Enough cuts for every modulus below 2000.** -/
theorem enough_of_lt_2000 {m : ℕ} (h1 : 3 ≤ m) (h2 : m < 2000) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  have t3 := of_checkFrom (by norm_num) checkFrom_3 below_three
  have t600 := of_checkFrom (by norm_num) checkFrom_600 t3.1
  have t850 := of_checkFrom (by norm_num) checkFrom_850 t600.1
  have t1050 := of_checkFrom (by norm_num) checkFrom_1050 t850.1
  have t1250 := of_checkFrom (by norm_num) checkFrom_1250 t1050.1
  have t1400 := of_checkFrom (by norm_num) checkFrom_1400 t1250.1
  have t1550 := of_checkFrom (by norm_num) checkFrom_1550 t1400.1
  have t1700 := of_checkFrom (by norm_num) checkFrom_1700 t1550.1
  have t1850 := of_checkFrom (by norm_num) checkFrom_1850 t1700.1
  rcases Nat.lt_or_ge m 600 with h600 | h600
  · exact t3.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 850 with h850 | h850
  · exact t600.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1050 with h1050 | h1050
  · exact t850.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1250 with h1250 | h1250
  · exact t1050.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1400 with h1400 | h1400
  · exact t1250.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1550 with h1550 | h1550
  · exact t1400.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1700 with h1700 | h1700
  · exact t1550.2 m (by omega) (by omega) a
  rcases Nat.lt_or_ge m 1850 with h1850 | h1850
  · exact t1700.2 m (by omega) (by omega) a
  exact t1850.2 m (by omega) (by omega) a

end CyclicCut
