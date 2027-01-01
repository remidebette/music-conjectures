module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 2 × ZMod 2 × ZMod 5`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add2_2_5 : ℕ → ℕ → ℕ :=
  fun x y => (x / 10 + y / 10) % 2 * 10 + (addPair 2 5) (x %
    10) (y % 10)

private def ng2_2_5 : ℕ :=
  0x20449131e2c60d1c283071024281040c200

private def auts2_2_5 : List ℕ := [0x26488901e3868c16284880e182840608080,
  0x26488901e244070c1470d182c5040608080, 0x24409911e203090e1468b1c305030210100,
  0x24409911e3458e1828406121c2830210100, 0x20449131e2c60d1c283071024281040c200,
  0x20449131e18388121458c1a38501040c200, 0x224c8121e1c486101460e16345020804180,
  0x224c8121e3070b1a283890c202820804180, 0x1c3460b14244070c1499222407840608080,
  0x12203860a3868c162899222407840608080, 0x1c3460b144c911203c4880e182840608080,
  0x10184870a3458e182891026447830210100, 0x1a2c70c1448813223c406121c2830210100,
  0x1a2c70c14203090e1491026447830210100, 0x163068e14183881214811244c781040c200,
  0xc1c4090a2c60d1c28811244c781040c200, 0x163068e1440892263c3071024281040c200,
  0xe243080a3070b1a2889320487820804180, 0x183858d1444990243c3890c202820804180,
  0x183858d141c486101489320487820804180, 0x12203860a4c911203c70d182c5040608080,
  0x10184870a48813223c68b1c305030210100, 0xc1c4090a40892263c58c1a38501040c200,
  0xe243080a44990243c60e16345020804180]

private def parts2_2_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5,
  6, 7, 8, 9], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19], [0, 5, 10, 15]]

private def l2_2_5_11_0 : List ℕ := [0xa43b05e8f71064d8670460f, 0x14c3b0138182182346d8460f,
  0x4582c13038826e440b, 0x8b86c1224207f3420b]

private theorem c2_2_5_11 : Checked 20 add2_2_5 ng2_2_5 auts2_2_5 parts2_2_5 11 :=
  ⟨l2_2_5_11_0, by decide +kernel⟩

private def l2_2_5_12_0 : List ℕ := [0x4341134405]

private theorem c2_2_5_12 : Checked 20 add2_2_5 ng2_2_5 auts2_2_5 parts2_2_5 12 :=
  ⟨l2_2_5_12_0, by decide +kernel⟩

private def l2_2_5_16_0 : List ℕ := [0x8b0511c21e09dac40b, 0x289262221e085b440b,
  0x5c1240d831c4db440b, 0x669110b81047cb440b, 0x4e03eb4405, 0x1081bb4405]

private theorem c2_2_5_16 : Checked 20 add2_2_5 ng2_2_5 auts2_2_5 parts2_2_5 16 :=
  ⟨l2_2_5_16_0, by decide +kernel⟩

/-- **Eight neighbours in `ZMod 2 × ZMod 2 × ZMod 5`.** -/
theorem settlesEight_2_2_5 : SettlesEight (ZMod 2 × ZMod 2 × ZMod 5) :=
  settlesEight_of (ng := ng2_2_5) (G := [10, 5, 1])
    (A := auts2_2_5) (B := parts2_2_5)
    ⟨((coding_zmod 2).prod (coding_pair 2 5)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [11, 12, 16]) (List.forall_mem_cons.2 ⟨c2_2_5_11, (List.forall_mem_cons.2
      ⟨c2_2_5_12, (List.forall_mem_cons.2 ⟨c2_2_5_16, (List.forall_mem_nil _)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
