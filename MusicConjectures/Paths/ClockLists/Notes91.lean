module

public import MusicConjectures.Paths.ClockSquares

/-!
# Lists of squares for note clocks of 91 notes

Written by `scripts/alspach_note_clocks.py`; do not edit by hand. The kernel checks each list
(`ClockSquares.lean`).
-/

public section

namespace ClockSquares

private def l91_7_0 : List ℕ := [
  0x2d3a79aa4145f75817ad21dc3c5178eec4f31ad65ae514b579466404733442b,
  0x109d5b5274acb65c9101b12a0660bf69c32501e0c91cf234b39ed44eb923bb422d,
  0x2bb0449a3586481652e9da33af4266e9e092b1afa626a21c6a29211363502b, 4,
  0x8232c51a14b02c019708c73969dcdb1d78081b568bb6afa7a579519b4cd4dc6b282f, 16, 18,
  0x144464541a5c3d0d0bec4a5151adbc3727650c38976780b4574e23bb1f03c1438092894c06bb04d8eb4c28230c0e4a38383c4b8a9532542910cb3b9699206264cc508820f8850e5,
  6, 4, 4, 50, 24, 50, 36, 4, 24, 10, 4, 6, 16, 8, 6, 10, 4, 6, 4, 4, 6, 4, 4]

private theorem c91_7 : Checked 91 7 :=
  ⟨l91_7_0, by decide +kernel⟩

private theorem c91_13 : Checked 91 13 :=
  ⟨[], by decide +kernel⟩

theorem settled91 : Settled 91 :=
  settled_of (L := [7, 13]) (by decide +kernel)
    (all_cons c91_7 (all_cons c91_13 all_nil))

end ClockSquares
