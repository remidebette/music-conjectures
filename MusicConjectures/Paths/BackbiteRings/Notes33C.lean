module

public import MusicConjectures.Paths.BackbiteRings.Notes33CPart1
public import MusicConjectures.Paths.BackbiteRings.Notes33CPart2

/-!
# Two steps on 33 notes

Printed by `scripts/backbite_ring_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds for each number of notes and each pair of steps: 1 and 6 on 33.
Nothing here is trusted: the kernel checks it (`ringPasses`).
-/

@[expose] public section

namespace Backbite.Ring

open Backbite.Thirds

/-- Backbites link all rows of the steps 1 and 6 on 33 notes. -/
theorem linked33S1S6 : BackbiteLinked (Tree.steps 33 1 6) := by
  refine backbiteLinked_ring (B := book33S1S6) (N := 2217) (i₀ := 2216) (j₀ := 1872) (t := 32) (x := 32)
    (ms := 9933) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  rcases Nat.lt_or_ge i 181 with h1 | h1
  · exact passAll_spec book33S1S6_ok0 (Nat.zero_le _) (by rw [book33S1S6_len0]; omega)
  rcases Nat.lt_or_ge i 318 with h2 | h2
  · exact passAll_spec book33S1S6_ok1 h1 (by rw [book33S1S6_len1]; omega)
  rcases Nat.lt_or_ge i 421 with h3 | h3
  · exact passAll_spec book33S1S6_ok2 h2 (by rw [book33S1S6_len2]; omega)
  rcases Nat.lt_or_ge i 510 with h4 | h4
  · exact passAll_spec book33S1S6_ok3 h3 (by rw [book33S1S6_len3]; omega)
  rcases Nat.lt_or_ge i 586 with h5 | h5
  · exact passAll_spec book33S1S6_ok4 h4 (by rw [book33S1S6_len4]; omega)
  rcases Nat.lt_or_ge i 664 with h6 | h6
  · exact passAll_spec book33S1S6_ok5 h5 (by rw [book33S1S6_len5]; omega)
  rcases Nat.lt_or_ge i 733 with h7 | h7
  · exact passAll_spec book33S1S6_ok6 h6 (by rw [book33S1S6_len6]; omega)
  rcases Nat.lt_or_ge i 796 with h8 | h8
  · exact passAll_spec book33S1S6_ok7 h7 (by rw [book33S1S6_len7]; omega)
  rcases Nat.lt_or_ge i 868 with h9 | h9
  · exact passAll_spec book33S1S6_ok8 h8 (by rw [book33S1S6_len8]; omega)
  rcases Nat.lt_or_ge i 933 with h10 | h10
  · exact passAll_spec book33S1S6_ok9 h9 (by rw [book33S1S6_len9]; omega)
  rcases Nat.lt_or_ge i 1006 with h11 | h11
  · exact passAll_spec book33S1S6_ok10 h10 (by rw [book33S1S6_len10]; omega)
  rcases Nat.lt_or_ge i 1121 with h12 | h12
  · exact passAll_spec book33S1S6_ok11 h11 (by rw [book33S1S6_len11]; omega)
  rcases Nat.lt_or_ge i 1210 with h13 | h13
  · exact passAll_spec book33S1S6_ok12 h12 (by rw [book33S1S6_len12]; omega)
  rcases Nat.lt_or_ge i 1284 with h14 | h14
  · exact passAll_spec book33S1S6_ok13 h13 (by rw [book33S1S6_len13]; omega)
  rcases Nat.lt_or_ge i 1366 with h15 | h15
  · exact passAll_spec book33S1S6_ok14 h14 (by rw [book33S1S6_len14]; omega)
  rcases Nat.lt_or_ge i 1483 with h16 | h16
  · exact passAll_spec book33S1S6_ok15 h15 (by rw [book33S1S6_len15]; omega)
  rcases Nat.lt_or_ge i 1561 with h17 | h17
  · exact passAll_spec book33S1S6_ok16 h16 (by rw [book33S1S6_len16]; omega)
  rcases Nat.lt_or_ge i 1634 with h18 | h18
  · exact passAll_spec book33S1S6_ok17 h17 (by rw [book33S1S6_len17]; omega)
  rcases Nat.lt_or_ge i 1705 with h19 | h19
  · exact passAll_spec book33S1S6_ok18 h18 (by rw [book33S1S6_len18]; omega)
  rcases Nat.lt_or_ge i 1776 with h20 | h20
  · exact passAll_spec book33S1S6_ok19 h19 (by rw [book33S1S6_len19]; omega)
  rcases Nat.lt_or_ge i 1875 with h21 | h21
  · exact passAll_spec book33S1S6_ok20 h20 (by rw [book33S1S6_len20]; omega)
  rcases Nat.lt_or_ge i 1925 with h22 | h22
  · exact passAll_spec book33S1S6_ok21 h21 (by rw [book33S1S6_len21]; omega)
  rcases Nat.lt_or_ge i 1970 with h23 | h23
  · exact passAll_spec book33S1S6_ok22 h22 (by rw [book33S1S6_len22]; omega)
  rcases Nat.lt_or_ge i 2043 with h24 | h24
  · exact passAll_spec book33S1S6_ok23 h23 (by rw [book33S1S6_len23]; omega)
  rcases Nat.lt_or_ge i 2096 with h25 | h25
  · exact passAll_spec book33S1S6_ok24 h24 (by rw [book33S1S6_len24]; omega)
  rcases Nat.lt_or_ge i 2138 with h26 | h26
  · exact passAll_spec book33S1S6_ok25 h25 (by rw [book33S1S6_len25]; omega)
  rcases Nat.lt_or_ge i 2199 with h27 | h27
  · exact passAll_spec book33S1S6_ok26 h26 (by rw [book33S1S6_len26]; omega)
  exact passAll_spec book33S1S6_ok27 h27 (by rw [book33S1S6_len27]; omega)

end Backbite.Ring
