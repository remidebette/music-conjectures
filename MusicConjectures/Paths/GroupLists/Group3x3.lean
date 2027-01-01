module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 3 × ZMod 3`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add3_3 : ℕ → ℕ → ℕ :=
  addPair 3 3

private def ng3_3 : ℕ :=
  0x40a0c3880c04100

private def auts3_3 : List ℕ := [0x80e182840608080, 0x80a083840218180, 0x706083050220200,
  0x502181070620200, 0x70c201850808080, 0x30220106081c280, 0x106203020814380, 0x3041c0860a20200,
  0x1081c4020a0c300, 0x308144060e04100, 0x1100c2020c1c280, 0x40a0c3880c04100, 0x40e04288040c300,
  0x50c041870410400, 0x7040c0850c10400, 0x506103071004100, 0x604100831014380, 0x20c10181101c280,
  0x602141030e10400, 0x210142010e18180, 0x6101c2030a08080, 0x208184010614380, 0x60808403021c280,
  0x406143080e08080, 0x4021c1080a18180, 0x40c081880214380, 0x30e082860210400, 0x10a183820610400,
  0x30a103861008080, 0x70210105100c300, 0x10e102821018180, 0x10c141820e20200, 0x51008207020c300,
  0x710182050604100, 0x5080c4070c08080, 0x60e202830804100, 0x8020c1040c14380, 0x80604304041c280,
  0x804140840e0c300, 0x708044050418180, 0x40418088061c280, 0x2061c3010a10400, 0x80c1c1840a04100,
  0x20e0c2810c20200, 0x60a043830420200, 0x20a20381080c300, 0x504200870818180, 0x310042060414380]

private def parts3_3 : List (List ℕ) := [[0, 3, 6], [0, 1, 2], [0, 5, 7], [0, 4, 8]]

private def l3_3_5_0 : List ℕ := [0x4d1040a02eb0509]

private theorem c3_3_5 : Checked 9 add3_3 ng3_3 auts3_3 parts3_3 5 :=
  ⟨l3_3_5_0, by decide +kernel⟩

/-- **Eight neighbours in `ZMod 3 × ZMod 3`.** -/
theorem settlesEight_3_3 : SettlesEight (ZMod 3 × ZMod 3) :=
  settlesEight_of (ng := ng3_3) (G := [3, 1])
    (A := auts3_3) (B := parts3_3)
    ⟨coding_pair 3 3, by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [5]) (List.forall_mem_cons.2 ⟨c3_3_5, (List.forall_mem_nil _)⟩)
      (by decide +kernel))

end GroupSquares
