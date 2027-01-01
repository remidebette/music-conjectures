module

public import MusicConjectures.Paths.GroupLists.Group2x2x16T

/-!
# Lists of squares for the group `ZMod 2 × ZMod 2 × ZMod 16`, part 2 of 2

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private def l2_2_16_54_0 : List ℕ := [0x1a31b85989106c4daedd3ba947dabe5e91d85d2c647f34421,
  0x37b312748a99ad730044eea9e2dcfdd96ba92521987d8e226eaa03f1075c83397cb4431,
  0x7868f06da39204535cd96c188b84e93f4698f59d5917272dcc068267081e1291cc2f,
  0x3e2410fc5cd8926c8d1d609fd748404bc25b5b891c5b32903219016abc39a8f46650631]

theorem c2_2_16_54 : Checked 64 add2_2_16 ng2_2_16 auts2_2_16 parts2_2_16 54 :=
  ⟨l2_2_16_54_0, by decide +kernel⟩

end GroupSquares
