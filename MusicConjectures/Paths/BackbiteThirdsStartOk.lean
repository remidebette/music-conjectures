module

public import MusicConjectures.Paths.BackbiteThirdsRules
public import MusicConjectures.Paths.BackbiteThirdsStart

/-!
# Steps 3 and 4: the kernel checks the certificates of the start

Printed by `scripts/backbite_thirds_cert.py`. The entries are checked in 10 parts, so that no check
needs much memory; `startBook_ok` puts them together.
-/

@[expose] public section

namespace Backbite.Thirds

/-- The entries from `a` on pass. -/
abbrev StartPasses (L : List (List ℕ)) (a : ℕ) : Prop :=
  passAll (starts startBook) L a = true

theorem start_ok0 : StartPasses startOps0 0 := by decide +kernel
theorem start_len0 : startOps0.length = 182 := by decide +kernel
theorem start_ok1 : StartPasses startOps1 182 := by decide +kernel
theorem start_len1 : startOps1.length = 222 := by decide +kernel
theorem start_ok2 : StartPasses startOps2 404 := by decide +kernel
theorem start_len2 : startOps2.length = 129 := by decide +kernel
theorem start_ok3 : StartPasses startOps3 533 := by decide +kernel
theorem start_len3 : startOps3.length = 275 := by decide +kernel
theorem start_ok4 : StartPasses startOps4 808 := by decide +kernel
theorem start_len4 : startOps4.length = 333 := by decide +kernel
theorem start_ok5 : StartPasses startOps5 1141 := by decide +kernel
theorem start_len5 : startOps5.length = 269 := by decide +kernel
theorem start_ok6 : StartPasses startOps6 1410 := by decide +kernel
theorem start_len6 : startOps6.length = 333 := by decide +kernel
theorem start_ok7 : StartPasses startOps7 1743 := by decide +kernel
theorem start_len7 : startOps7.length = 371 := by decide +kernel
theorem start_ok8 : StartPasses startOps8 2114 := by decide +kernel
theorem start_len8 : startOps8.length = 204 := by decide +kernel
theorem start_ok9 : StartPasses startOps9 2318 := by decide +kernel
theorem start_len9 : startOps9.length = 14 := by decide +kernel

/-- Every entry of the start passes. -/
theorem startBook_ok : ∀ i < 2332, ∃ ops, starts startBook i ops = true := by
  intro i hi
  rcases Nat.lt_or_ge i 182 with h1 | h1
  · exact passAll_spec start_ok0 (Nat.zero_le _) (by rw [start_len0]; omega)
  rcases Nat.lt_or_ge i 404 with h2 | h2
  · exact passAll_spec start_ok1 h1 (by rw [start_len1]; omega)
  rcases Nat.lt_or_ge i 533 with h3 | h3
  · exact passAll_spec start_ok2 h2 (by rw [start_len2]; omega)
  rcases Nat.lt_or_ge i 808 with h4 | h4
  · exact passAll_spec start_ok3 h3 (by rw [start_len3]; omega)
  rcases Nat.lt_or_ge i 1141 with h5 | h5
  · exact passAll_spec start_ok4 h4 (by rw [start_len4]; omega)
  rcases Nat.lt_or_ge i 1410 with h6 | h6
  · exact passAll_spec start_ok5 h5 (by rw [start_len5]; omega)
  rcases Nat.lt_or_ge i 1743 with h7 | h7
  · exact passAll_spec start_ok6 h6 (by rw [start_len6]; omega)
  rcases Nat.lt_or_ge i 2114 with h8 | h8
  · exact passAll_spec start_ok7 h7 (by rw [start_len7]; omega)
  rcases Nat.lt_or_ge i 2318 with h9 | h9
  · exact passAll_spec start_ok8 h8 (by rw [start_len8]; omega)
  exact passAll_spec start_ok9 h9 (by rw [start_len9]; omega)

end Backbite.Thirds
