module

public import MusicConjectures.Paths.BackbiteThirdsRules
public import MusicConjectures.Paths.BackbiteThirdsSweep

/-!
# Steps 3 and 4: the kernel checks the certificates of the sweep

Printed by `scripts/backbite_thirds_cert.py`. The entries are checked in 13 parts, so that no check
needs much memory; `sweepBook_ok` puts them together.
-/

@[expose] public section

namespace Backbite.Thirds

/-- The entries from `a` on pass. -/
abbrev SweepPasses (L : List (List ℕ)) (a : ℕ) : Prop :=
  passAll (sweeps sweepBook) L a = true

theorem sweep_ok0 : SweepPasses sweepOps0 0 := by decide +kernel
theorem sweep_len0 : sweepOps0.length = 345 := by decide +kernel
theorem sweep_ok1 : SweepPasses sweepOps1 345 := by decide +kernel
theorem sweep_len1 : sweepOps1.length = 318 := by decide +kernel
theorem sweep_ok2 : SweepPasses sweepOps2 663 := by decide +kernel
theorem sweep_len2 : sweepOps2.length = 299 := by decide +kernel
theorem sweep_ok3 : SweepPasses sweepOps3 962 := by decide +kernel
theorem sweep_len3 : sweepOps3.length = 330 := by decide +kernel
theorem sweep_ok4 : SweepPasses sweepOps4 1292 := by decide +kernel
theorem sweep_len4 : sweepOps4.length = 119 := by decide +kernel
theorem sweep_ok5 : SweepPasses sweepOps5 1411 := by decide +kernel
theorem sweep_len5 : sweepOps5.length = 67 := by decide +kernel
theorem sweep_ok6 : SweepPasses sweepOps6 1478 := by decide +kernel
theorem sweep_len6 : sweepOps6.length = 92 := by decide +kernel
theorem sweep_ok7 : SweepPasses sweepOps7 1570 := by decide +kernel
theorem sweep_len7 : sweepOps7.length = 103 := by decide +kernel
theorem sweep_ok8 : SweepPasses sweepOps8 1673 := by decide +kernel
theorem sweep_len8 : sweepOps8.length = 105 := by decide +kernel
theorem sweep_ok9 : SweepPasses sweepOps9 1778 := by decide +kernel
theorem sweep_len9 : sweepOps9.length = 106 := by decide +kernel
theorem sweep_ok10 : SweepPasses sweepOps10 1884 := by decide +kernel
theorem sweep_len10 : sweepOps10.length = 127 := by decide +kernel
theorem sweep_ok11 : SweepPasses sweepOps11 2011 := by decide +kernel
theorem sweep_len11 : sweepOps11.length = 162 := by decide +kernel
theorem sweep_ok12 : SweepPasses sweepOps12 2173 := by decide +kernel
theorem sweep_len12 : sweepOps12.length = 53 := by decide +kernel

/-- Every entry of the sweep passes. -/
theorem sweepBook_ok : ∀ i < 2226, ∃ ops, sweeps sweepBook i ops = true := by
  intro i hi
  rcases Nat.lt_or_ge i 345 with h1 | h1
  · exact passAll_spec sweep_ok0 (Nat.zero_le _) (by rw [sweep_len0]; omega)
  rcases Nat.lt_or_ge i 663 with h2 | h2
  · exact passAll_spec sweep_ok1 h1 (by rw [sweep_len1]; omega)
  rcases Nat.lt_or_ge i 962 with h3 | h3
  · exact passAll_spec sweep_ok2 h2 (by rw [sweep_len2]; omega)
  rcases Nat.lt_or_ge i 1292 with h4 | h4
  · exact passAll_spec sweep_ok3 h3 (by rw [sweep_len3]; omega)
  rcases Nat.lt_or_ge i 1411 with h5 | h5
  · exact passAll_spec sweep_ok4 h4 (by rw [sweep_len4]; omega)
  rcases Nat.lt_or_ge i 1478 with h6 | h6
  · exact passAll_spec sweep_ok5 h5 (by rw [sweep_len5]; omega)
  rcases Nat.lt_or_ge i 1570 with h7 | h7
  · exact passAll_spec sweep_ok6 h6 (by rw [sweep_len6]; omega)
  rcases Nat.lt_or_ge i 1673 with h8 | h8
  · exact passAll_spec sweep_ok7 h7 (by rw [sweep_len7]; omega)
  rcases Nat.lt_or_ge i 1778 with h9 | h9
  · exact passAll_spec sweep_ok8 h8 (by rw [sweep_len8]; omega)
  rcases Nat.lt_or_ge i 1884 with h10 | h10
  · exact passAll_spec sweep_ok9 h9 (by rw [sweep_len9]; omega)
  rcases Nat.lt_or_ge i 2011 with h11 | h11
  · exact passAll_spec sweep_ok10 h10 (by rw [sweep_len10]; omega)
  rcases Nat.lt_or_ge i 2173 with h12 | h12
  · exact passAll_spec sweep_ok11 h11 (by rw [sweep_len11]; omega)
  exact passAll_spec sweep_ok12 h12 (by rw [sweep_len12]; omega)

end Backbite.Thirds
