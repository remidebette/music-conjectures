module

public import MusicConjectures.Paths.BackbiteThirdsRules
public import MusicConjectures.Paths.BackbiteThirdsStart

/-!
# Steps 3 and 4: the kernel checks the certificates of the start

Printed by `scripts/backbite_thirds_cert.py`. The entries are checked in 8 parts, so that no check
needs much memory; `startBook_ok` puts them together.
-/

@[expose] public section

namespace Backbite.Thirds

/-- The entries from `a` on pass. -/
abbrev StartPasses (L : List (List ℕ)) (a : ℕ) : Prop :=
  passAll (passes (par 9 51) (start startBook) startBook) L a = true

theorem start_ok0 : StartPasses startOps0 0 := by decide +kernel
theorem start_len0 : startOps0.length = 142 := by decide +kernel
theorem start_ok1 : StartPasses startOps1 142 := by decide +kernel
theorem start_len1 : startOps1.length = 79 := by decide +kernel
theorem start_ok2 : StartPasses startOps2 221 := by decide +kernel
theorem start_len2 : startOps2.length = 47 := by decide +kernel
theorem start_ok3 : StartPasses startOps3 268 := by decide +kernel
theorem start_len3 : startOps3.length = 90 := by decide +kernel
theorem start_ok4 : StartPasses startOps4 358 := by decide +kernel
theorem start_len4 : startOps4.length = 31 := by decide +kernel
theorem start_ok5 : StartPasses startOps5 389 := by decide +kernel
theorem start_len5 : startOps5.length = 49 := by decide +kernel
theorem start_ok6 : StartPasses startOps6 438 := by decide +kernel
theorem start_len6 : startOps6.length = 68 := by decide +kernel
theorem start_ok7 : StartPasses startOps7 506 := by decide +kernel
theorem start_len7 : startOps7.length = 17 := by decide +kernel

/-- Every entry of the start passes. -/
theorem startBook_ok : ∀ i < 523, ∃ ops,
    passes (par 9 51) (start startBook) startBook i ops = true := by
  intro i hi
  rcases Nat.lt_or_ge i 142 with h1 | h1
  · exact passAll_spec start_ok0 (Nat.zero_le _) (by rw [start_len0]; omega)
  rcases Nat.lt_or_ge i 221 with h2 | h2
  · exact passAll_spec start_ok1 h1 (by rw [start_len1]; omega)
  rcases Nat.lt_or_ge i 268 with h3 | h3
  · exact passAll_spec start_ok2 h2 (by rw [start_len2]; omega)
  rcases Nat.lt_or_ge i 358 with h4 | h4
  · exact passAll_spec start_ok3 h3 (by rw [start_len3]; omega)
  rcases Nat.lt_or_ge i 389 with h5 | h5
  · exact passAll_spec start_ok4 h4 (by rw [start_len4]; omega)
  rcases Nat.lt_or_ge i 438 with h6 | h6
  · exact passAll_spec start_ok5 h5 (by rw [start_len5]; omega)
  rcases Nat.lt_or_ge i 506 with h7 | h7
  · exact passAll_spec start_ok6 h6 (by rw [start_len6]; omega)
  exact passAll_spec start_ok7 h7 (by rw [start_len7]; omega)

end Backbite.Thirds
