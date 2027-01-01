module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 2 × ZMod 3 × ZMod 4`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add2_3_4 : ℕ → ℕ → ℕ :=
  fun x y => (x / 12 + y / 12) % 2 * 12 + (addPair 3 4) (x %
    12) (y % 12)

private def ng2_3_4 : ℕ :=
  0x22489902a58b941a3878c0a1838412285880208180

private def auts2_3_4 : List ℕ := [0x2e58a9426488901e3868c16284880e182840608080,
  0x2a58b9422489901a3878c12285880a183840208180, 0x16584940e48290063808c2e28a8826188841e08680,
  0x12585940a48390023818c2a28b8822189841a08780, 0x26488902e58a941e3868c0e1828416284880608080,
  0x22489902a58b941a3878c0a1838412285880208180, 0xe482901658494063808c26188842e28a881e08680,
  0xa483901258594023818c22189842a28b881a08780, 0x2a50b9622409921a3078e16284880e182840608080,
  0x2e50a9626408921e3068e12285880a183840208180, 0x12505960a40392023018e2e28a8826188841e08680,
  0x16504960e40292063008e2a28b8822189841a08780, 0x22409922a50b961a3078e0e1828416284880608080,
  0x26408922e50a961e3068e0a1838412285880208180, 0xa403921250596023018e26188842e28a881e08680,
  0xe402921650496063008e22189842a28b881a08780]

private def parts2_3_4 : List (List ℕ) := [[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22], [0, 1, 2,
  3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 4, 6, 8, 10, 13, 15, 17, 19, 21, 23], [0, 1, 2, 3, 12, 13,
  14, 15]]

private def l2_3_4_13_0 : List ℕ := [0x2324b450836176398860f419806441e4417,
  0x20e470488372fc490b68072a41c41114c17, 0xe113058c2b9660184707584591,
  0xc6544111430180cc840a911c5b42d83997, 0x1e420c4a0bb0e601c6614c0f,
  0x3e0cc2b84849991211a52c0234093, 0x22841c4183d01c3509ba640f]

private theorem c2_3_4_13 : Checked 24 add2_3_4 ng2_3_4 auts2_3_4 parts2_3_4 13 :=
  ⟨l2_3_4_13_0, by decide +kernel⟩

private def l2_3_4_16_0 : List ℕ := [0x5ac870330e23d8920992a835c0244095,
  0xba3f80c8692c84049989107022c94b8417, 0x1c21f8588480a63348c3420f,
  0x104e01c1480ee3048d82c15c2047ce1097, 0x1ba4f88907c1b02482c3060f,
  0x2c9e0f12c41602e8be08654c5226415, 0x5582d1785d03a4440b, 0x2c2248c1712020985603109c34c48ba817,
  0x144070064471332a40b82238411, 0x23840938144590698370704a02f35015, 0x1481863a0ba16b2ba0248432811,
  0x1a44f03b1fa524143440d, 0x3913b03c5b86b3440b]

private theorem c2_3_4_16 : Checked 24 add2_3_4 ng2_3_4 auts2_3_4 parts2_3_4 16 :=
  ⟨l2_3_4_16_0, by decide +kernel⟩

private def l2_3_4_17_0 : List ℕ := [0xa494c01a284430540b65449a1a813, 0x13a1e0840c106218c9db500f,
  0x2ae2708d8660c6304a60fc0e20cc7b34417, 0xe4044818ad2f026c60e440f,
  0x3613218e2f0540f12160c46a34413, 0xaf06d032370b0b440b, 0xbc5e0390d315204858b420f,
  0x3b8a689909c2087b3280d, 0x3103400224e5504c3050d, 0x404008d61780e4540d31221e005a6095,
  0x359371d21dc443440b, 0x150010a3112560723050d, 0x3c4570121845f0b20210e62788b04615,
  0x2cc12c3134407, 0x640721c836c8b3440b]

private theorem c2_3_4_17 : Checked 24 add2_3_4 ng2_3_4 auts2_3_4 parts2_3_4 17 :=
  ⟨l2_3_4_17_0, by decide +kernel⟩

private def l2_3_4_18_0 : List ℕ := [0x2ce0f40113c02e52c4d8741c25c49491517,
  0xb61f0488ac0103601cb050f, 0x1b65105617311a5505c14e1285a400e4097, 0x2682082211800659c6d8558f,
  0x10440c4a0d909c3c40e3440f, 0x12b2f63f03cb4409, 0xc0ee0d8b40bc2923848883191,
  0x2188b8f70ec2ac08d440d, 0x6d1124dc3e34409]

private theorem c2_3_4_18 : Checked 24 add2_3_4 ng2_3_4 auts2_3_4 parts2_3_4 18 :=
  ⟨l2_3_4_18_0, by decide +kernel⟩

private def l2_3_4_19_0 : List ℕ := [0xa026b4405]

private theorem c2_3_4_19 : Checked 24 add2_3_4 ng2_3_4 auts2_3_4 parts2_3_4 19 :=
  ⟨l2_3_4_19_0, by decide +kernel⟩

/-- **Eight neighbours in `ZMod 2 × ZMod 3 × ZMod 4`.** -/
theorem settlesEight_2_3_4 : SettlesEight (ZMod 2 × ZMod 3 × ZMod 4) :=
  settlesEight_of (ng := ng2_3_4) (G := [12, 4, 1])
    (A := auts2_3_4) (B := parts2_3_4)
    ⟨((coding_zmod 2).prod (coding_pair 3 4)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [13, 16, 17, 18, 19]) (List.forall_mem_cons.2 ⟨c2_3_4_13,
      (List.forall_mem_cons.2 ⟨c2_3_4_16, (List.forall_mem_cons.2 ⟨c2_3_4_17,
      (List.forall_mem_cons.2 ⟨c2_3_4_18, (List.forall_mem_cons.2 ⟨c2_3_4_19, (List.forall_mem_nil
      _)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
