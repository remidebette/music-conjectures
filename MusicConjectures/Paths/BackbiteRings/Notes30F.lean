module

public import MusicConjectures.Paths.BackbiteRings.Notes30FPart1
public import MusicConjectures.Paths.BackbiteRings.Notes30FPart2

/-!
# Two steps on 30 notes

Printed by `scripts/backbite_ring_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds for each number of notes and each pair of steps: 3 and 5 on 30.
Nothing here is trusted: the kernel checks it (`ringPasses`).
-/

@[expose] public section

namespace Backbite.Ring

open Backbite.Thirds

/-- Backbites link all rows of the steps 3 and 5 on 30 notes. -/
theorem linked30S3S5 : BackbiteLinked (Tree.steps 30 3 5) := by
  refine backbiteLinked_ring (B := book30S3S5) (N := 1910) (i₀ := 1909) (j₀ := 1814) (t := 29) (x := 1)
    (ms := 5990699290103279906) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  rcases Nat.lt_or_ge i 149 with h1 | h1
  · exact passAll_spec book30S3S5_ok0 (Nat.zero_le _) (by rw [book30S3S5_len0]; omega)
  rcases Nat.lt_or_ge i 291 with h2 | h2
  · exact passAll_spec book30S3S5_ok1 h1 (by rw [book30S3S5_len1]; omega)
  rcases Nat.lt_or_ge i 382 with h3 | h3
  · exact passAll_spec book30S3S5_ok2 h2 (by rw [book30S3S5_len2]; omega)
  rcases Nat.lt_or_ge i 503 with h4 | h4
  · exact passAll_spec book30S3S5_ok3 h3 (by rw [book30S3S5_len3]; omega)
  rcases Nat.lt_or_ge i 613 with h5 | h5
  · exact passAll_spec book30S3S5_ok4 h4 (by rw [book30S3S5_len4]; omega)
  rcases Nat.lt_or_ge i 697 with h6 | h6
  · exact passAll_spec book30S3S5_ok5 h5 (by rw [book30S3S5_len5]; omega)
  rcases Nat.lt_or_ge i 796 with h7 | h7
  · exact passAll_spec book30S3S5_ok6 h6 (by rw [book30S3S5_len6]; omega)
  rcases Nat.lt_or_ge i 894 with h8 | h8
  · exact passAll_spec book30S3S5_ok7 h7 (by rw [book30S3S5_len7]; omega)
  rcases Nat.lt_or_ge i 965 with h9 | h9
  · exact passAll_spec book30S3S5_ok8 h8 (by rw [book30S3S5_len8]; omega)
  rcases Nat.lt_or_ge i 1035 with h10 | h10
  · exact passAll_spec book30S3S5_ok9 h9 (by rw [book30S3S5_len9]; omega)
  rcases Nat.lt_or_ge i 1092 with h11 | h11
  · exact passAll_spec book30S3S5_ok10 h10 (by rw [book30S3S5_len10]; omega)
  rcases Nat.lt_or_ge i 1155 with h12 | h12
  · exact passAll_spec book30S3S5_ok11 h11 (by rw [book30S3S5_len11]; omega)
  rcases Nat.lt_or_ge i 1220 with h13 | h13
  · exact passAll_spec book30S3S5_ok12 h12 (by rw [book30S3S5_len12]; omega)
  rcases Nat.lt_or_ge i 1287 with h14 | h14
  · exact passAll_spec book30S3S5_ok13 h13 (by rw [book30S3S5_len13]; omega)
  rcases Nat.lt_or_ge i 1343 with h15 | h15
  · exact passAll_spec book30S3S5_ok14 h14 (by rw [book30S3S5_len14]; omega)
  rcases Nat.lt_or_ge i 1408 with h16 | h16
  · exact passAll_spec book30S3S5_ok15 h15 (by rw [book30S3S5_len15]; omega)
  rcases Nat.lt_or_ge i 1472 with h17 | h17
  · exact passAll_spec book30S3S5_ok16 h16 (by rw [book30S3S5_len16]; omega)
  rcases Nat.lt_or_ge i 1516 with h18 | h18
  · exact passAll_spec book30S3S5_ok17 h17 (by rw [book30S3S5_len17]; omega)
  rcases Nat.lt_or_ge i 1572 with h19 | h19
  · exact passAll_spec book30S3S5_ok18 h18 (by rw [book30S3S5_len18]; omega)
  rcases Nat.lt_or_ge i 1636 with h20 | h20
  · exact passAll_spec book30S3S5_ok19 h19 (by rw [book30S3S5_len19]; omega)
  rcases Nat.lt_or_ge i 1690 with h21 | h21
  · exact passAll_spec book30S3S5_ok20 h20 (by rw [book30S3S5_len20]; omega)
  rcases Nat.lt_or_ge i 1734 with h22 | h22
  · exact passAll_spec book30S3S5_ok21 h21 (by rw [book30S3S5_len21]; omega)
  rcases Nat.lt_or_ge i 1759 with h23 | h23
  · exact passAll_spec book30S3S5_ok22 h22 (by rw [book30S3S5_len22]; omega)
  rcases Nat.lt_or_ge i 1806 with h24 | h24
  · exact passAll_spec book30S3S5_ok23 h23 (by rw [book30S3S5_len23]; omega)
  rcases Nat.lt_or_ge i 1842 with h25 | h25
  · exact passAll_spec book30S3S5_ok24 h24 (by rw [book30S3S5_len24]; omega)
  rcases Nat.lt_or_ge i 1866 with h26 | h26
  · exact passAll_spec book30S3S5_ok25 h25 (by rw [book30S3S5_len25]; omega)
  rcases Nat.lt_or_ge i 1902 with h27 | h27
  · exact passAll_spec book30S3S5_ok26 h26 (by rw [book30S3S5_len26]; omega)
  exact passAll_spec book30S3S5_ok27 h27 (by rw [book30S3S5_len27]; omega)

end Backbite.Ring
