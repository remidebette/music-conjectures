module

public import MusicConjectures.Paths.BackbiteRings.Notes32CPart1
public import MusicConjectures.Paths.BackbiteRings.Notes32CPart2
public import MusicConjectures.Paths.BackbiteRings.Notes32CPart3

/-!
# Two steps on 32 notes

Printed by `scripts/backbite_ring_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds for each number of notes and each pair of steps: 3 and 5 on 32.
Nothing here is trusted: the kernel checks it (`ringPasses`).
-/

@[expose] public section

namespace Backbite.Ring

open Backbite.Thirds

/-- Backbites link all rows of the steps 3 and 5 on 32 notes. -/
theorem linked32S3S5 : BackbiteLinked (Tree.steps 32 3 5) := by
  refine backbiteLinked_ring (B := book32S3S5) (N := 2516) (i₀ := 2514) (j₀ := 2515) (t := 29) (x := 29)
    (ms := 9930) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  rcases Nat.lt_or_ge i 145 with h1 | h1
  · exact passAll_spec book32S3S5_ok0 (Nat.zero_le _) (by rw [book32S3S5_len0]; omega)
  rcases Nat.lt_or_ge i 295 with h2 | h2
  · exact passAll_spec book32S3S5_ok1 h1 (by rw [book32S3S5_len1]; omega)
  rcases Nat.lt_or_ge i 416 with h3 | h3
  · exact passAll_spec book32S3S5_ok2 h2 (by rw [book32S3S5_len2]; omega)
  rcases Nat.lt_or_ge i 549 with h4 | h4
  · exact passAll_spec book32S3S5_ok3 h3 (by rw [book32S3S5_len3]; omega)
  rcases Nat.lt_or_ge i 623 with h5 | h5
  · exact passAll_spec book32S3S5_ok4 h4 (by rw [book32S3S5_len4]; omega)
  rcases Nat.lt_or_ge i 719 with h6 | h6
  · exact passAll_spec book32S3S5_ok5 h5 (by rw [book32S3S5_len5]; omega)
  rcases Nat.lt_or_ge i 802 with h7 | h7
  · exact passAll_spec book32S3S5_ok6 h6 (by rw [book32S3S5_len6]; omega)
  rcases Nat.lt_or_ge i 886 with h8 | h8
  · exact passAll_spec book32S3S5_ok7 h7 (by rw [book32S3S5_len7]; omega)
  rcases Nat.lt_or_ge i 1012 with h9 | h9
  · exact passAll_spec book32S3S5_ok8 h8 (by rw [book32S3S5_len8]; omega)
  rcases Nat.lt_or_ge i 1077 with h10 | h10
  · exact passAll_spec book32S3S5_ok9 h9 (by rw [book32S3S5_len9]; omega)
  rcases Nat.lt_or_ge i 1143 with h11 | h11
  · exact passAll_spec book32S3S5_ok10 h10 (by rw [book32S3S5_len10]; omega)
  rcases Nat.lt_or_ge i 1225 with h12 | h12
  · exact passAll_spec book32S3S5_ok11 h11 (by rw [book32S3S5_len11]; omega)
  rcases Nat.lt_or_ge i 1287 with h13 | h13
  · exact passAll_spec book32S3S5_ok12 h12 (by rw [book32S3S5_len12]; omega)
  rcases Nat.lt_or_ge i 1346 with h14 | h14
  · exact passAll_spec book32S3S5_ok13 h13 (by rw [book32S3S5_len13]; omega)
  rcases Nat.lt_or_ge i 1430 with h15 | h15
  · exact passAll_spec book32S3S5_ok14 h14 (by rw [book32S3S5_len14]; omega)
  rcases Nat.lt_or_ge i 1491 with h16 | h16
  · exact passAll_spec book32S3S5_ok15 h15 (by rw [book32S3S5_len15]; omega)
  rcases Nat.lt_or_ge i 1566 with h17 | h17
  · exact passAll_spec book32S3S5_ok16 h16 (by rw [book32S3S5_len16]; omega)
  rcases Nat.lt_or_ge i 1622 with h18 | h18
  · exact passAll_spec book32S3S5_ok17 h17 (by rw [book32S3S5_len17]; omega)
  rcases Nat.lt_or_ge i 1683 with h19 | h19
  · exact passAll_spec book32S3S5_ok18 h18 (by rw [book32S3S5_len18]; omega)
  rcases Nat.lt_or_ge i 1748 with h20 | h20
  · exact passAll_spec book32S3S5_ok19 h19 (by rw [book32S3S5_len19]; omega)
  rcases Nat.lt_or_ge i 1814 with h21 | h21
  · exact passAll_spec book32S3S5_ok20 h20 (by rw [book32S3S5_len20]; omega)
  rcases Nat.lt_or_ge i 1898 with h22 | h22
  · exact passAll_spec book32S3S5_ok21 h21 (by rw [book32S3S5_len21]; omega)
  rcases Nat.lt_or_ge i 1962 with h23 | h23
  · exact passAll_spec book32S3S5_ok22 h22 (by rw [book32S3S5_len22]; omega)
  rcases Nat.lt_or_ge i 2011 with h24 | h24
  · exact passAll_spec book32S3S5_ok23 h23 (by rw [book32S3S5_len23]; omega)
  rcases Nat.lt_or_ge i 2067 with h25 | h25
  · exact passAll_spec book32S3S5_ok24 h24 (by rw [book32S3S5_len24]; omega)
  rcases Nat.lt_or_ge i 2130 with h26 | h26
  · exact passAll_spec book32S3S5_ok25 h25 (by rw [book32S3S5_len25]; omega)
  rcases Nat.lt_or_ge i 2180 with h27 | h27
  · exact passAll_spec book32S3S5_ok26 h26 (by rw [book32S3S5_len26]; omega)
  rcases Nat.lt_or_ge i 2209 with h28 | h28
  · exact passAll_spec book32S3S5_ok27 h27 (by rw [book32S3S5_len27]; omega)
  rcases Nat.lt_or_ge i 2231 with h29 | h29
  · exact passAll_spec book32S3S5_ok28 h28 (by rw [book32S3S5_len28]; omega)
  rcases Nat.lt_or_ge i 2328 with h30 | h30
  · exact passAll_spec book32S3S5_ok29 h29 (by rw [book32S3S5_len29]; omega)
  rcases Nat.lt_or_ge i 2379 with h31 | h31
  · exact passAll_spec book32S3S5_ok30 h30 (by rw [book32S3S5_len30]; omega)
  rcases Nat.lt_or_ge i 2397 with h32 | h32
  · exact passAll_spec book32S3S5_ok31 h31 (by rw [book32S3S5_len31]; omega)
  rcases Nat.lt_or_ge i 2423 with h33 | h33
  · exact passAll_spec book32S3S5_ok32 h32 (by rw [book32S3S5_len32]; omega)
  rcases Nat.lt_or_ge i 2447 with h34 | h34
  · exact passAll_spec book32S3S5_ok33 h33 (by rw [book32S3S5_len33]; omega)
  rcases Nat.lt_or_ge i 2476 with h35 | h35
  · exact passAll_spec book32S3S5_ok34 h34 (by rw [book32S3S5_len34]; omega)
  rcases Nat.lt_or_ge i 2501 with h36 | h36
  · exact passAll_spec book32S3S5_ok35 h35 (by rw [book32S3S5_len35]; omega)
  rcases Nat.lt_or_ge i 2515 with h37 | h37
  · exact passAll_spec book32S3S5_ok36 h36 (by rw [book32S3S5_len36]; omega)
  exact passAll_spec book32S3S5_ok37 h37 (by rw [book32S3S5_len37]; omega)

end Backbite.Ring
