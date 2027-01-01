module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 2 × ZMod 8`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add2_8 : ℕ → ℕ → ℕ :=
  addPair 2 8

private def ng2_8 : ℕ :=
  0x122858c1a3878802081840a18380

private def auts2_8 : List ℕ := [0x1e3868c16284880e182840608080, 0x1a2878c12385880a083840218180,
  0x163848c1e2868806180840e08280, 0x122858c1a3878802081840a18380, 0xe3828c06280881e186841608480,
  0xa2838c02381881a087841218580, 0x63808c0e2828816184841e08680, 0x22818c0a3838812085841a18780,
  0x16284881e3868c0e182840608080, 0x12385881a2878c0a083840218180, 0x1e28688163848c06180840e08280,
  0x1a38788122858c02081840a18380, 0x6280880e3828c1e186841608480, 0xe28288063808c16184841e08680,
  0x2381880a2838c1a087841218580, 0xa38388022818c12085841a18780]

private def parts2_8 : List (List ℕ) := [[0, 2, 4, 6, 8, 10, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7], [0,
  2, 4, 6, 9, 11, 13, 15]]

private def l2_8_9_0 : List ℕ := [0x338d919c0981e5440b]

private theorem c2_8_9 : Checked 16 add2_8 ng2_8 auts2_8 parts2_8 9 :=
  ⟨l2_8_9_0, by decide +kernel⟩

private def l2_8_10_0 : List ℕ := [0x2603901621c3ea640b, 0x1c80614e1ac3e4280b, 0x7a00c770c587]

private theorem c2_8_10 : Checked 16 add2_8 ng2_8 auts2_8 parts2_8 10 :=
  ⟨l2_8_10_0, by decide +kernel⟩

private def l2_8_11_0 : List ℕ := [0x5c2434405]

private theorem c2_8_11 : Checked 16 add2_8 ng2_8 auts2_8 parts2_8 11 :=
  ⟨l2_8_11_0, by decide +kernel⟩

/-- **Eight neighbours in `ZMod 2 × ZMod 8`.** -/
theorem settlesEight_2_8 : SettlesEight (ZMod 2 × ZMod 8) :=
  settlesEight_of (ng := ng2_8) (G := [8, 1])
    (A := auts2_8) (B := parts2_8)
    ⟨coding_pair 2 8, by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [9, 10, 11]) (List.forall_mem_cons.2 ⟨c2_8_9, (List.forall_mem_cons.2 ⟨c2_8_10,
      (List.forall_mem_cons.2 ⟨c2_8_11, (List.forall_mem_nil _)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
