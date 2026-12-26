module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSixHundred
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSixtyBounds

/-!
# Fuglede's conjecture on 600 pulses (complete)

Combines the 145 kernel-verified exact integer Farkas certificates (`checkLeafDirect`,
`decide +kernel`, zero `native_decide`) with the reduction in `SpectralSixHundred.lean`
to prove `TilingCanons.fugledeOnClock_sixHundred : FugledeOnClock 600`.

To our knowledge, `600 = 2³ · 3 · 5²` is outside the cyclic-group families listed in
`notes/problems/fuglede-dim-1.md`. All proofs use only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace TilingCanons.SixHundredCert

open ZMod Polynomial TilingCanons TilingCanons.Farkas

private def r_hC0 : Row := ⟨false, 2, [(0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (9, 1), (13, 1)]⟩
private def r_hC1 : Row := ⟨false, 2, [(0, 1), (2, 1), (5, 1), (11, 1), (14, 1), (17, 1), (20, 1)]⟩
private def r_hTA : Row := ⟨true, 210, [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1)]⟩
private def r_pA10 : Row := ⟨false, -60, [(0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (5, -4), (6, 4), (7, 4), (8, 4), (9, 4), (10, -4), (11, -1), (12, 4), (13, -4), (14, -1), (15, 4), (16, -1), (17, -1), (18, -4), (19, -1), (20, 1), (21, -1), (22, 1)]⟩
private def r_pA100 : Row := ⟨false, -600, [(0, 40), (1, 40), (2, -40), (3, -10), (4, 40), (6, -10), (7, -40), (8, -10), (9, 10), (12, -10), (15, 10)]⟩
private def r_pA12 : Row := ⟨false, -60, [(0, 4), (1, -2), (2, -4), (3, 4), (4, -2), (6, 4), (7, 2), (8, -2), (9, -4), (11, 4), (12, -2), (14, 4), (15, 2), (16, -2), (17, -4), (19, -2), (21, 2)]⟩
private def r_pA120 : Row := ⟨false, -480, [(0, -32), (1, -16), (3, 32), (4, 16), (6, -32), (8, -16), (11, -8), (12, 16), (14, 8), (16, 4), (19, -4)]⟩
private def r_pA15 : Row := ⟨false, -120, [(0, 8), (1, -4), (2, 8), (3, 8), (4, -4), (5, 8), (6, 8), (7, -4), (8, -4), (9, 8), (10, -4), (11, -2), (12, -4), (13, 8), (14, -2), (15, -4), (16, 1), (17, -2), (18, -4), (19, 1), (20, -2), (21, 1), (22, 1)]⟩
private def r_pA2 : Row := ⟨false, -15, [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, 1), (10, -1), (11, 1), (12, 1), (13, -1), (14, 1), (15, 1), (16, 1), (17, 1), (18, -1), (19, 1), (20, -1), (21, 1), (22, -1)]⟩
private def r_pA20 : Row := ⟨false, -120, [(0, 8), (1, 8), (2, -8), (3, 8), (4, 8), (6, 8), (7, -8), (8, 8), (9, -8), (11, -2), (12, 8), (14, -2), (15, -8), (16, -2), (17, 2), (19, -2), (21, 2)]⟩
private def r_pA200 : Row := ⟨false, -1200, [(0, -80), (1, 80), (3, -20), (4, -80), (6, 20), (8, -20), (12, 20)]⟩
private def r_pA24 : Row := ⟨false, -120, [(0, -8), (1, -4), (3, 8), (4, 4), (6, -8), (8, -4), (11, 8), (12, 4), (14, -8), (16, -4), (19, 4)]⟩
private def r_pA3 : Row := ⟨false, -30, [(0, 2), (1, -1), (2, 2), (3, 2), (4, -1), (5, 2), (6, 2), (7, -1), (8, -1), (9, 2), (10, -1), (11, 2), (12, -1), (13, 2), (14, 2), (15, -1), (16, -1), (17, 2), (18, -1), (19, -1), (20, 2), (21, -1), (22, -1)]⟩
private def r_pA30 : Row := ⟨false, -120, [(0, 8), (1, -4), (2, 8), (3, 8), (4, -4), (5, -8), (6, 8), (7, -4), (8, -4), (9, 8), (10, 4), (11, -2), (12, -4), (13, -8), (14, -2), (15, -4), (16, 1), (17, -2), (18, 4), (19, 1), (20, 2), (21, 1), (22, -1)]⟩
private def r_pA4 : Row := ⟨false, -30, [(0, 2), (1, 2), (2, -2), (3, 2), (4, 2), (6, 2), (7, -2), (8, 2), (9, -2), (11, 2), (12, 2), (14, 2), (15, -2), (16, 2), (17, -2), (19, 2), (21, -2)]⟩
private def r_pA40 : Row := ⟨false, -240, [(0, -16), (1, 16), (3, 16), (4, -16), (6, -16), (8, 16), (11, -4), (12, -16), (14, 4), (16, -4), (19, 4)]⟩
private def r_pA6 : Row := ⟨false, -30, [(0, 2), (1, -1), (2, 2), (3, 2), (4, -1), (5, -2), (6, 2), (7, -1), (8, -1), (9, 2), (10, 1), (11, 2), (12, -1), (13, -2), (14, 2), (15, -1), (16, -1), (17, 2), (18, 1), (19, -1), (20, -2), (21, -1), (22, 1)]⟩
private def r_pA60 : Row := ⟨false, -240, [(0, 16), (1, -8), (2, -16), (3, 16), (4, -8), (6, 16), (7, 8), (8, -8), (9, -16), (11, -4), (12, -8), (14, -4), (15, 8), (16, 2), (17, 4), (19, 2), (21, -2)]⟩
private def r_pA8 : Row := ⟨false, -60, [(0, -4), (1, 4), (3, 4), (4, -4), (6, -4), (8, 4), (11, 4), (12, -4), (14, -4), (16, 4), (19, -4)]⟩
private def r_qA100 : Row := ⟨true, -600, [(0, 40), (1, 40), (2, -40), (3, -10), (4, 40), (6, -10), (7, -40), (8, -10), (9, 10), (12, -10), (15, 10)]⟩
private def r_qA150 : Row := ⟨true, -600, [(0, 40), (1, -20), (2, 40), (3, -10), (4, -20), (5, -40), (6, -10), (7, -20), (8, 5), (9, -10), (10, 20), (12, 5), (13, 10), (15, 5), (18, -5)]⟩
private def r_qA200 : Row := ⟨true, -1200, [(0, -80), (1, 80), (3, -20), (4, -80), (6, 20), (8, -20), (12, 20)]⟩
private def r_qA300 : Row := ⟨true, -1200, [(0, 80), (1, -40), (2, -80), (3, -20), (4, -40), (6, -20), (7, 40), (8, 10), (9, 20), (12, 10), (15, -10)]⟩
private def r_qA600 : Row := ⟨true, -2400, [(0, -160), (1, -80), (3, -40), (4, 80), (6, 40), (8, 20), (12, -20)]⟩
private def r_qA75 : Row := ⟨true, -600, [(0, 40), (1, -20), (2, 40), (3, -10), (4, -20), (5, 40), (6, -10), (7, -20), (8, 5), (9, -10), (10, -20), (12, 5), (13, -10), (15, 5), (18, 5)]⟩
private def r_sA12_2_4 : Row := ⟨false, -30, [(0, -1), (1, -1), (2, -1), (4, -1), (7, -1)]⟩
private def r_sA15_5 : Row := ⟨false, -30, [(1, -1), (3, -1), (8, -1)]⟩
private def r_sA24_3_2_6_4_12 : Row := ⟨false, -15, [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (10, -1)]⟩
private def r_sA30_5_2_10 : Row := ⟨false, -30, [(0, -1), (1, -1), (3, -1), (4, -1), (6, -1), (8, -1), (12, -1)]⟩
private def r_sA600_5_25_2_10_50 : Row := ⟨false, -165, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1)]⟩
private def r_sA6_2 : Row := ⟨false, -30, [(0, -1), (1, -1), (4, -1)]⟩
private def r_uA12 : Row := ⟨false, 2, [(7, 1)]⟩
private def r_uA15 : Row := ⟨false, 2, [(8, 1)]⟩
private def r_uA40 : Row := ⟨false, 2, [(13, 1)]⟩
private def r_uA6 : Row := ⟨false, 2, [(4, 1)]⟩
private def r_zA10 : Row := ⟨true, 0, [(6, 1)]⟩
private def r_zA100 : Row := ⟨true, 0, [(17, 1)]⟩
private def r_zA12 : Row := ⟨true, 0, [(7, 1)]⟩
private def r_zA2 : Row := ⟨true, 0, [(0, 1)]⟩
private def r_zA20 : Row := ⟨true, 0, [(9, 1)]⟩
private def r_zA200 : Row := ⟨true, 0, [(20, 1)]⟩
private def r_zA25 : Row := ⟨true, 0, [(11, 1)]⟩
private def r_zA3 : Row := ⟨true, 0, [(1, 1)]⟩
private def r_zA4 : Row := ⟨true, 0, [(2, 1)]⟩
private def r_zA40 : Row := ⟨true, 0, [(13, 1)]⟩
private def r_zA5 : Row := ⟨true, 0, [(3, 1)]⟩
private def r_zA50 : Row := ⟨true, 0, [(14, 1)]⟩
private def r_zA6 : Row := ⟨true, 0, [(4, 1)]⟩
private def r_zA8 : Row := ⟨true, 0, [(5, 1)]⟩

private theorem l_0 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA25, -1), (r_zA50, -1), (r_zA100, -1), (r_zA200, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_1 : checkLeafDirect [(r_zA2, -140), (r_pA3, 1), (r_zA5, -80), (r_pA6, 1), (r_uA6, 160), (r_pA12, 1), (r_pA15, 1), (r_pA30, 1), (r_pA60, 1), (r_qA600, -1), (r_sA6_2, 60)] = true := by decide +kernel
private theorem l_2 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA25, -1), (r_zA50, -1), (r_zA100, -1), (r_zA200, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_3 : checkLeafDirect [(r_pA3, 1), (r_zA4, -70), (r_zA5, -40), (r_pA6, 1), (r_zA10, -40), (r_uA12, 80), (r_pA15, 1), (r_pA30, 1), (r_qA300, -1), (r_sA12_2_4, 30)] = true := by decide +kernel
private theorem l_4 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_5 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_6 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_7 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_8 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_9 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_10 : checkLeafDirect [(r_zA4, -40), (r_zA12, -40), (r_qA100, -1), (r_sA30_5_2_10, 10)] = true := by decide +kernel
private theorem l_11 : checkLeafDirect [(r_pA3, 1), (r_zA4, -100), (r_zA5, -10), (r_pA6, 1), (r_zA10, -10), (r_pA15, 1), (r_uA15, 50), (r_pA30, 1), (r_qA300, -1), (r_sA30_5_2_10, 30)] = true := by decide +kernel
private theorem l_12 : checkLeafDirect [(r_pA3, 1), (r_zA5, -35), (r_zA8, -50), (r_zA10, -35), (r_pA12, 1), (r_zA12, -25), (r_pA15, 1), (r_uA15, 25), (r_pA60, 1), (r_qA150, -1), (r_sA30_5_2_10, 5)] = true := by decide +kernel
private theorem l_13 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_14 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_15 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_16 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_17 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_18 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_19 : checkLeafDirect [(r_zA2, -80), (r_zA6, -80), (r_qA200, -1), (r_sA15_5, 20)] = true := by decide +kernel
private theorem l_20 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA25, -1), (r_zA50, -1), (r_zA100, -1), (r_zA200, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_21 : checkLeafDirect [(r_pA3, 1), (r_zA4, -70), (r_zA5, -40), (r_pA6, 1), (r_zA10, -40), (r_uA12, 80), (r_pA15, 1), (r_pA30, 1), (r_qA300, -1), (r_sA12_2_4, 30)] = true := by decide +kernel
private theorem l_22 : checkLeafDirect [(r_zA2, -80), (r_zA5, -20), (r_uA12, 60), (r_qA600, -1), (r_sA12_2_4, 60), (r_sA30_5_2_10, 20)] = true := by decide +kernel
private theorem l_23 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_24 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_25 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_26 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_27 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_28 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_29 : checkLeafDirect [(r_zA4, -40), (r_zA12, -40), (r_qA100, -1), (r_sA30_5_2_10, 10)] = true := by decide +kernel
private theorem l_30 : checkLeafDirect [(r_zA2, -140), (r_uA15, 100), (r_qA600, -1), (r_sA15_5, 60), (r_sA30_5_2_10, 20)] = true := by decide +kernel
private theorem l_31 : checkLeafDirect [(r_pA3, 1), (r_zA4, -100), (r_zA5, -10), (r_pA6, 1), (r_zA6, -30), (r_zA10, -40), (r_pA15, 1), (r_uA15, 50), (r_pA30, 1), (r_qA300, -1), (r_sA15_5, 30)] = true := by decide +kernel
private theorem l_32 : checkLeafDirect [(r_pA3, 1), (r_zA5, -35), (r_zA6, -5), (r_zA8, -50), (r_zA10, -40), (r_pA12, 1), (r_zA12, -25), (r_pA15, 1), (r_uA15, 25), (r_pA60, 1), (r_qA150, -1), (r_sA15_5, 5)] = true := by decide +kernel
private theorem l_33 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_34 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_35 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_36 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_37 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_38 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_39 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA25, -1), (r_zA50, -1), (r_zA100, -1), (r_zA200, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_40 : checkLeafDirect [(r_zA2, -140), (r_zA3, -100), (r_zA5, -60), (r_pA8, 1), (r_pA40, 1), (r_qA600, -1)] = true := by decide +kernel
private theorem l_41 : checkLeafDirect [(r_pA3, 30), (r_zA3, -1800), (r_zA4, -3000), (r_zA5, -2400), (r_pA6, 30), (r_pA8, 43), (r_pA15, 30), (r_pA24, 10), (r_pA30, 30), (r_pA40, 43), (r_pA120, 10), (r_pA200, 3), (r_qA300, -30)] = true := by decide +kernel
private theorem l_42 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA25, -1), (r_zA50, -1), (r_zA100, -1), (r_zA200, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_43 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_44 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_45 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_46 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_47 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_48 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_49 : checkLeafDirect [(r_zA4, -40), (r_zA12, -40), (r_qA100, -1), (r_sA30_5_2_10, 10)] = true := by decide +kernel
private theorem l_50 : checkLeafDirect [(r_pA3, 4), (r_zA3, -40), (r_zA5, -180), (r_pA8, 1), (r_zA8, -200), (r_zA10, -140), (r_pA12, 4), (r_zA12, -100), (r_pA15, 4), (r_pA40, 1), (r_pA60, 4), (r_qA150, -4)] = true := by decide +kernel
private theorem l_51 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_52 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_53 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_54 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_55 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_56 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_57 : checkLeafDirect [(r_zA2, -80), (r_zA6, -80), (r_qA200, -1), (r_sA15_5, 20)] = true := by decide +kernel
private theorem l_58 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA25, -1), (r_zA50, -1), (r_zA100, -1), (r_zA200, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_59 : checkLeafDirect [(r_pA3, 30), (r_zA3, -900), (r_pA4, 43), (r_zA5, -1200), (r_zA6, -900), (r_zA8, -1500), (r_zA10, -1200), (r_pA12, 10), (r_pA15, 30), (r_pA20, 43), (r_pA60, 10), (r_pA100, 3), (r_qA150, -30)] = true := by decide +kernel
private theorem l_60 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_61 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_62 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_63 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_64 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_65 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_66 : checkLeafDirect [(r_zA4, -40), (r_zA12, -40), (r_qA100, -1), (r_sA30_5_2_10, 10)] = true := by decide +kernel
private theorem l_67 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_68 : checkLeafDirect [(r_pA2, 4), (r_zA3, -30), (r_zA5, -60), (r_pA6, 1), (r_zA6, -30), (r_pA10, 4), (r_zA10, -60), (r_zA12, -30), (r_zA20, -60), (r_pA30, 1), (r_qA75, -3), (r_sA24_3_2_6_4_12, 45)] = true := by decide +kernel
private theorem l_69 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_70 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_71 : checkLeafDirect [(r_hTA, 1), (r_sA600_5_25_2_10_50, 1)] = true := by decide +kernel
private theorem l_72 : checkLeafDirect [(r_pA2, 4), (r_zA3, -30), (r_zA5, -60), (r_pA6, 1), (r_zA6, -30), (r_pA10, 4), (r_zA10, -60), (r_zA12, -30), (r_zA20, -60), (r_pA30, 1), (r_qA75, -3), (r_sA24_3_2_6_4_12, 45)] = true := by decide +kernel
private theorem l_73 : checkLeafDirect [(r_hTA, 1), (r_zA2, -15), (r_pA3, 1), (r_zA4, -15), (r_zA5, -15), (r_pA10, 1), (r_zA10, -15), (r_zA20, -15), (r_pA30, 1), (r_uA40, 9), (r_zA200, -6)] = true := by decide +kernel
private theorem l_74 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA5, -1), (r_zA8, -1), (r_zA10, -1), (r_zA20, -1), (r_zA40, -1), (r_hC0, 1)] = true := by decide +kernel

private noncomputable def vec (A B : Finset (ZMod 600)) : ℕ → ℝ
  | 0 => (pairsGcd A 300 : ℝ)
  | 1 => (pairsGcd A 200 : ℝ)
  | 2 => (pairsGcd A 150 : ℝ)
  | 3 => (pairsGcd A 120 : ℝ)
  | 4 => (pairsGcd A 100 : ℝ)
  | 5 => (pairsGcd A 75 : ℝ)
  | 6 => (pairsGcd A 60 : ℝ)
  | 7 => (pairsGcd A 50 : ℝ)
  | 8 => (pairsGcd A 40 : ℝ)
  | 9 => (pairsGcd A 30 : ℝ)
  | 10 => (pairsGcd A 25 : ℝ)
  | 11 => (pairsGcd A 24 : ℝ)
  | 12 => (pairsGcd A 20 : ℝ)
  | 13 => (pairsGcd A 15 : ℝ)
  | 14 => (pairsGcd A 12 : ℝ)
  | 15 => (pairsGcd A 10 : ℝ)
  | 16 => (pairsGcd A 8 : ℝ)
  | 17 => (pairsGcd A 6 : ℝ)
  | 18 => (pairsGcd A 5 : ℝ)
  | 19 => (pairsGcd A 4 : ℝ)
  | 20 => (pairsGcd A 3 : ℝ)
  | 21 => (pairsGcd A 2 : ℝ)
  | 22 => (pairsGcd A 1 : ℝ)
  | 23 => (pairsGcd B 300 : ℝ)
  | 24 => (pairsGcd B 200 : ℝ)
  | 25 => (pairsGcd B 150 : ℝ)
  | 26 => (pairsGcd B 120 : ℝ)
  | 27 => (pairsGcd B 100 : ℝ)
  | 28 => (pairsGcd B 75 : ℝ)
  | 29 => (pairsGcd B 60 : ℝ)
  | 30 => (pairsGcd B 50 : ℝ)
  | 31 => (pairsGcd B 40 : ℝ)
  | 32 => (pairsGcd B 30 : ℝ)
  | 33 => (pairsGcd B 25 : ℝ)
  | 34 => (pairsGcd B 24 : ℝ)
  | 35 => (pairsGcd B 20 : ℝ)
  | 36 => (pairsGcd B 15 : ℝ)
  | 37 => (pairsGcd B 12 : ℝ)
  | 38 => (pairsGcd B 10 : ℝ)
  | 39 => (pairsGcd B 8 : ℝ)
  | 40 => (pairsGcd B 6 : ℝ)
  | 41 => (pairsGcd B 5 : ℝ)
  | 42 => (pairsGcd B 4 : ℝ)
  | 43 => (pairsGcd B 3 : ℝ)
  | 44 => (pairsGcd B 2 : ℝ)
  | 45 => (pairsGcd B 1 : ℝ)
  | _ => 0

private theorem vec_nonneg (A B : Finset (ZMod 600)) (j : ℕ) : 0 ≤ vec A B j := by
  unfold vec; split <;> positivity

private lemma pairsDvd_600 (C : Finset (ZMod 600)) {e : ℕ} (he : e ∣ 600) :
    (pairsDvd C e : ℝ) = ∑ g ∈ Nat.divisors 600 with e ∣ g, (pairsGcd C g : ℝ) := by
  exact_mod_cast pairsDvd_eq_sum he C

private lemma pairsGcd_self_600 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast (pairsGcd_self C).trans hC

private lemma sum_pairs_600 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 75 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 50 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 25 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 5 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 3 : ℝ) + (pairsGcd C 2 : ℝ) + (pairsGcd C 1 : ℝ) = 210 := by
  have h1 := pairsDvd_600 C (one_dvd 600)
  rw [pairsDvd_one, hC] at h1
  have hdiv : (Nat.divisors 600).filter (1 ∣ ·) = {600, 300, 200, 150, 120, 100, 75, 60, 50, 40, 30, 25, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1} := by decide +kernel
  rw [hdiv] at h1
  norm_num [Finset.sum_insert, Finset.sum_singleton] at h1
  have hs := pairsGcd_self_600 hC
  linarith only [h1, hs]

private lemma power_600_eq {C : Finset (ZMod 600)} {e : ℕ} (he : e ∣ 600) :
    ∑ d ∈ e.divisors, power C d = (e : ℝ) * (pairsDvd C e : ℝ) := sum_power he C

private lemma eq_e1 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 = 1 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 75 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 50 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 25 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 5 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 3 : ℝ) + (pairsGcd C 2 : ℝ) + (pairsGcd C 1 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 1 ∣ 600 by norm_num)
  rw [show Nat.divisors 1 = ({1} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 1 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (1 ∣ ·) = ({600, 300, 200, 150, 120, 100, 75, 60, 50, 40, 30, 25, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e2 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 = 2 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 50 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 2 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 2 ∣ 600 by norm_num)
  rw [show Nat.divisors 2 = ({1, 2} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 2 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (2 ∣ ·) = ({600, 300, 200, 150, 120, 100, 60, 50, 40, 30, 24, 20, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e3 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 3 = 3 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 75 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 3 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 3 ∣ 600 by norm_num)
  rw [show Nat.divisors 3 = ({1, 3} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 3 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (3 ∣ ·) = ({600, 300, 150, 120, 75, 60, 30, 24, 15, 12, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e4 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 4 = 4 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 4 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 4 ∣ 600 by norm_num)
  rw [show Nat.divisors 4 = ({1, 2, 4} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 4 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (4 ∣ ·) = ({600, 300, 200, 120, 100, 60, 40, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e5 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 5 = 5 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 75 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 50 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 25 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 5 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 5 ∣ 600 by norm_num)
  rw [show Nat.divisors 5 = ({1, 5} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 5 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (5 ∣ ·) = ({600, 300, 200, 150, 120, 100, 75, 60, 50, 40, 30, 25, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e6 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 6 = 6 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 6 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 6 ∣ 600 by norm_num)
  rw [show Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 6 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (6 ∣ ·) = ({600, 300, 150, 120, 60, 30, 24, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e8 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 4 + power C 8 = 8 * (15 + (pairsGcd C 200 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 8 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 8 ∣ 600 by norm_num)
  rw [show Nat.divisors 8 = ({1, 2, 4, 8} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 8 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (8 ∣ ·) = ({600, 200, 120, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e10 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 5 + power C 10 = 10 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 50 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 10 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 10 ∣ 600 by norm_num)
  rw [show Nat.divisors 10 = ({1, 2, 5, 10} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 10 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (10 ∣ ·) = ({600, 300, 200, 150, 120, 100, 60, 50, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e12 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 12 = 12 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 12 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 12 ∣ 600 by norm_num)
  rw [show Nat.divisors 12 = ({1, 2, 3, 4, 6, 12} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 12 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (12 ∣ ·) = ({600, 300, 120, 60, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e15 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 3 + power C 5 + power C 15 = 15 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 75 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 15 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 15 ∣ 600 by norm_num)
  rw [show Nat.divisors 15 = ({1, 3, 5, 15} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 15 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (15 ∣ ·) = ({600, 300, 150, 120, 75, 60, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e20 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 4 + power C 5 + power C 10 + power C 20 = 20 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 20 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 20 ∣ 600 by norm_num)
  rw [show Nat.divisors 20 = ({1, 2, 4, 5, 10, 20} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 20 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (20 ∣ ·) = ({600, 300, 200, 120, 100, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e24 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 8 + power C 12 + power C 24 = 24 * (15 + (pairsGcd C 120 : ℝ) + (pairsGcd C 24 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 24 ∣ 600 by norm_num)
  rw [show Nat.divisors 24 = ({1, 2, 3, 4, 6, 8, 12, 24} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 24 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (24 ∣ ·) = ({600, 120, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e25 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 5 + power C 25 = 25 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 75 : ℝ) + (pairsGcd C 50 : ℝ) + (pairsGcd C 25 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 25 ∣ 600 by norm_num)
  rw [show Nat.divisors 25 = ({1, 5, 25} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 25 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (25 ∣ ·) = ({600, 300, 200, 150, 100, 75, 50, 25} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e30 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 5 + power C 6 + power C 10 + power C 15 + power C 30 = 30 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 30 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 30 ∣ 600 by norm_num)
  rw [show Nat.divisors 30 = ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 30 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (30 ∣ ·) = ({600, 300, 150, 120, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e40 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 4 + power C 5 + power C 8 + power C 10 + power C 20 + power C 40 = 40 * (15 + (pairsGcd C 200 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 40 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 40 ∣ 600 by norm_num)
  rw [show Nat.divisors 40 = ({1, 2, 4, 5, 8, 10, 20, 40} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 40 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (40 ∣ ·) = ({600, 200, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e50 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 5 + power C 10 + power C 25 + power C 50 = 50 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 100 : ℝ) + (pairsGcd C 50 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 50 ∣ 600 by norm_num)
  rw [show Nat.divisors 50 = ({1, 2, 5, 10, 25, 50} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 50 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (50 ∣ ·) = ({600, 300, 200, 150, 100, 50} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e60 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 10 + power C 12 + power C 15 + power C 20 + power C 30 + power C 60 = 60 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 60 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 60 ∣ 600 by norm_num)
  rw [show Nat.divisors 60 = ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 60 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (60 ∣ ·) = ({600, 300, 120, 60} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e75 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 3 + power C 5 + power C 15 + power C 25 + power C 75 = 75 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 150 : ℝ) + (pairsGcd C 75 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 75 ∣ 600 by norm_num)
  rw [show Nat.divisors 75 = ({1, 3, 5, 15, 25, 75} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 75 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (75 ∣ ·) = ({600, 300, 150, 75} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e100 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 4 + power C 5 + power C 10 + power C 20 + power C 25 + power C 50 + power C 100 = 100 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 200 : ℝ) + (pairsGcd C 100 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 100 ∣ 600 by norm_num)
  rw [show Nat.divisors 100 = ({1, 2, 4, 5, 10, 20, 25, 50, 100} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 100 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (100 ∣ ·) = ({600, 300, 200, 100} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e120 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 8 + power C 10 + power C 12 + power C 15 + power C 20 + power C 24 + power C 30 + power C 40 + power C 60 + power C 120 = 120 * (15 + (pairsGcd C 120 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 120 ∣ 600 by norm_num)
  rw [show Nat.divisors 120 = ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 120 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (120 ∣ ·) = ({600, 120} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e150 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 5 + power C 6 + power C 10 + power C 15 + power C 25 + power C 30 + power C 50 + power C 75 + power C 150 = 150 * (15 + (pairsGcd C 300 : ℝ) + (pairsGcd C 150 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 150 ∣ 600 by norm_num)
  rw [show Nat.divisors 150 = ({1, 2, 3, 5, 6, 10, 15, 25, 30, 50, 75, 150} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 150 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (150 ∣ ·) = ({600, 300, 150} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e200 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 4 + power C 5 + power C 8 + power C 10 + power C 20 + power C 25 + power C 40 + power C 50 + power C 100 + power C 200 = 200 * (15 + (pairsGcd C 200 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 200 ∣ 600 by norm_num)
  rw [show Nat.divisors 200 = ({1, 2, 4, 5, 8, 10, 20, 25, 40, 50, 100, 200} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 200 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (200 ∣ ·) = ({600, 200} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e300 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 10 + power C 12 + power C 15 + power C 20 + power C 25 + power C 30 + power C 50 + power C 60 + power C 75 + power C 100 + power C 150 + power C 300 = 300 * (15 + (pairsGcd C 300 : ℝ)) := by
  have hp := power_600_eq (C := C) (show 300 ∣ 600 by norm_num)
  rw [show Nat.divisors 300 = ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 25, 30, 50, 60, 75, 100, 150, 300} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 300 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (300 ∣ ·) = ({600, 300} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e600 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 8 + power C 10 + power C 12 + power C 15 + power C 20 + power C 24 + power C 25 + power C 30 + power C 40 + power C 50 + power C 60 + power C 75 + power C 100 + power C 120 + power C 150 + power C 200 + power C 300 + power C 600 = 600 * (15) := by
  have hp := power_600_eq (C := C) (show 600 ∣ 600 by norm_num)
  rw [show Nat.divisors 600 = ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 25, 30, 40, 50, 60, 75, 100, 120, 150, 200, 300, 600} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_600 C (show 600 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (600 ∣ ·) = ({600} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 600 = 15 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 600 : ℝ) = 15 := by exact_mod_cast hs
  rw [hs] at hd; have hdR : (pairsDvd C 600 : ℝ) = 15 := by exact_mod_cast hd
  linarith only [hp, hdR]

private lemma power_form_2 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 2 = 15 + (1 : ℝ) * (pairsGcd C 300 : ℝ) + (1 : ℝ) * (pairsGcd C 200 : ℝ) + (1 : ℝ) * (pairsGcd C 150 : ℝ) + (1 : ℝ) * (pairsGcd C 120 : ℝ) + (1 : ℝ) * (pairsGcd C 100 : ℝ) + (-1 : ℝ) * (pairsGcd C 75 : ℝ) + (1 : ℝ) * (pairsGcd C 60 : ℝ) + (1 : ℝ) * (pairsGcd C 50 : ℝ) + (1 : ℝ) * (pairsGcd C 40 : ℝ) + (1 : ℝ) * (pairsGcd C 30 : ℝ) + (-1 : ℝ) * (pairsGcd C 25 : ℝ) + (1 : ℝ) * (pairsGcd C 24 : ℝ) + (1 : ℝ) * (pairsGcd C 20 : ℝ) + (-1 : ℝ) * (pairsGcd C 15 : ℝ) + (1 : ℝ) * (pairsGcd C 12 : ℝ) + (1 : ℝ) * (pairsGcd C 10 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (1 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 5 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (-1 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e2 hC)
private lemma power_form_3 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 3 = 30 + (2 : ℝ) * (pairsGcd C 300 : ℝ) + (-1 : ℝ) * (pairsGcd C 200 : ℝ) + (2 : ℝ) * (pairsGcd C 150 : ℝ) + (2 : ℝ) * (pairsGcd C 120 : ℝ) + (-1 : ℝ) * (pairsGcd C 100 : ℝ) + (2 : ℝ) * (pairsGcd C 75 : ℝ) + (2 : ℝ) * (pairsGcd C 60 : ℝ) + (-1 : ℝ) * (pairsGcd C 50 : ℝ) + (-1 : ℝ) * (pairsGcd C 40 : ℝ) + (2 : ℝ) * (pairsGcd C 30 : ℝ) + (-1 : ℝ) * (pairsGcd C 25 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (-1 : ℝ) * (pairsGcd C 20 : ℝ) + (2 : ℝ) * (pairsGcd C 15 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 10 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e3 hC)
private lemma power_form_4 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 4 = 30 + (2 : ℝ) * (pairsGcd C 300 : ℝ) + (2 : ℝ) * (pairsGcd C 200 : ℝ) + (-2 : ℝ) * (pairsGcd C 150 : ℝ) + (2 : ℝ) * (pairsGcd C 120 : ℝ) + (2 : ℝ) * (pairsGcd C 100 : ℝ) + (2 : ℝ) * (pairsGcd C 60 : ℝ) + (-2 : ℝ) * (pairsGcd C 50 : ℝ) + (2 : ℝ) * (pairsGcd C 40 : ℝ) + (-2 : ℝ) * (pairsGcd C 30 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (2 : ℝ) * (pairsGcd C 20 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-2 : ℝ) * (pairsGcd C 10 : ℝ) + (2 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (2 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination - (eq_e2 hC) + (eq_e4 hC)
private lemma power_form_6 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 6 = 30 + (2 : ℝ) * (pairsGcd C 300 : ℝ) + (-1 : ℝ) * (pairsGcd C 200 : ℝ) + (2 : ℝ) * (pairsGcd C 150 : ℝ) + (2 : ℝ) * (pairsGcd C 120 : ℝ) + (-1 : ℝ) * (pairsGcd C 100 : ℝ) + (-2 : ℝ) * (pairsGcd C 75 : ℝ) + (2 : ℝ) * (pairsGcd C 60 : ℝ) + (-1 : ℝ) * (pairsGcd C 50 : ℝ) + (-1 : ℝ) * (pairsGcd C 40 : ℝ) + (2 : ℝ) * (pairsGcd C 30 : ℝ) + (1 : ℝ) * (pairsGcd C 25 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (-1 : ℝ) * (pairsGcd C 20 : ℝ) + (-2 : ℝ) * (pairsGcd C 15 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 10 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (1 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e2 hC) - (eq_e3 hC) + (eq_e6 hC)
private lemma power_form_8 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 8 = 60 + (-4 : ℝ) * (pairsGcd C 300 : ℝ) + (4 : ℝ) * (pairsGcd C 200 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (-4 : ℝ) * (pairsGcd C 100 : ℝ) + (-4 : ℝ) * (pairsGcd C 60 : ℝ) + (4 : ℝ) * (pairsGcd C 40 : ℝ) + (4 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 20 : ℝ) + (-4 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination - (eq_e4 hC) + (eq_e8 hC)
private lemma power_form_10 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 10 = 60 + (4 : ℝ) * (pairsGcd C 300 : ℝ) + (4 : ℝ) * (pairsGcd C 200 : ℝ) + (4 : ℝ) * (pairsGcd C 150 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (4 : ℝ) * (pairsGcd C 100 : ℝ) + (-4 : ℝ) * (pairsGcd C 75 : ℝ) + (4 : ℝ) * (pairsGcd C 60 : ℝ) + (4 : ℝ) * (pairsGcd C 50 : ℝ) + (4 : ℝ) * (pairsGcd C 40 : ℝ) + (4 : ℝ) * (pairsGcd C 30 : ℝ) + (-4 : ℝ) * (pairsGcd C 25 : ℝ) + (-1 : ℝ) * (pairsGcd C 24 : ℝ) + (4 : ℝ) * (pairsGcd C 20 : ℝ) + (-4 : ℝ) * (pairsGcd C 15 : ℝ) + (-1 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 10 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (-1 : ℝ) * (pairsGcd C 6 : ℝ) + (-4 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (1 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e2 hC) - (eq_e5 hC) + (eq_e10 hC)
private lemma power_form_12 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 12 = 60 + (4 : ℝ) * (pairsGcd C 300 : ℝ) + (-2 : ℝ) * (pairsGcd C 200 : ℝ) + (-4 : ℝ) * (pairsGcd C 150 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (-2 : ℝ) * (pairsGcd C 100 : ℝ) + (4 : ℝ) * (pairsGcd C 60 : ℝ) + (2 : ℝ) * (pairsGcd C 50 : ℝ) + (-2 : ℝ) * (pairsGcd C 40 : ℝ) + (-4 : ℝ) * (pairsGcd C 30 : ℝ) + (4 : ℝ) * (pairsGcd C 24 : ℝ) + (-2 : ℝ) * (pairsGcd C 20 : ℝ) + (4 : ℝ) * (pairsGcd C 12 : ℝ) + (2 : ℝ) * (pairsGcd C 10 : ℝ) + (-2 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 6 : ℝ) + (-2 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination (eq_e2 hC) - (eq_e4 hC) - (eq_e6 hC) + (eq_e12 hC)
private lemma power_form_15 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 15 = 120 + (8 : ℝ) * (pairsGcd C 300 : ℝ) + (-4 : ℝ) * (pairsGcd C 200 : ℝ) + (8 : ℝ) * (pairsGcd C 150 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (-4 : ℝ) * (pairsGcd C 100 : ℝ) + (8 : ℝ) * (pairsGcd C 75 : ℝ) + (8 : ℝ) * (pairsGcd C 60 : ℝ) + (-4 : ℝ) * (pairsGcd C 50 : ℝ) + (-4 : ℝ) * (pairsGcd C 40 : ℝ) + (8 : ℝ) * (pairsGcd C 30 : ℝ) + (-4 : ℝ) * (pairsGcd C 25 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 20 : ℝ) + (8 : ℝ) * (pairsGcd C 15 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 10 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (-4 : ℝ) * (pairsGcd C 5 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e3 hC) - (eq_e5 hC) + (eq_e15 hC)
private lemma power_form_20 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 20 = 120 + (8 : ℝ) * (pairsGcd C 300 : ℝ) + (8 : ℝ) * (pairsGcd C 200 : ℝ) + (-8 : ℝ) * (pairsGcd C 150 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (8 : ℝ) * (pairsGcd C 100 : ℝ) + (8 : ℝ) * (pairsGcd C 60 : ℝ) + (-8 : ℝ) * (pairsGcd C 50 : ℝ) + (8 : ℝ) * (pairsGcd C 40 : ℝ) + (-8 : ℝ) * (pairsGcd C 30 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (8 : ℝ) * (pairsGcd C 20 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-8 : ℝ) * (pairsGcd C 10 : ℝ) + (-2 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-2 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination (eq_e2 hC) - (eq_e4 hC) - (eq_e10 hC) + (eq_e20 hC)
private lemma power_form_24 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 24 = 120 + (-8 : ℝ) * (pairsGcd C 300 : ℝ) + (-4 : ℝ) * (pairsGcd C 200 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (4 : ℝ) * (pairsGcd C 100 : ℝ) + (-8 : ℝ) * (pairsGcd C 60 : ℝ) + (-4 : ℝ) * (pairsGcd C 40 : ℝ) + (8 : ℝ) * (pairsGcd C 24 : ℝ) + (4 : ℝ) * (pairsGcd C 20 : ℝ) + (-8 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination (eq_e4 hC) - (eq_e8 hC) - (eq_e12 hC) + (eq_e24 hC)
private lemma power_form_30 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 30 = 120 + (8 : ℝ) * (pairsGcd C 300 : ℝ) + (-4 : ℝ) * (pairsGcd C 200 : ℝ) + (8 : ℝ) * (pairsGcd C 150 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (-4 : ℝ) * (pairsGcd C 100 : ℝ) + (-8 : ℝ) * (pairsGcd C 75 : ℝ) + (8 : ℝ) * (pairsGcd C 60 : ℝ) + (-4 : ℝ) * (pairsGcd C 50 : ℝ) + (-4 : ℝ) * (pairsGcd C 40 : ℝ) + (8 : ℝ) * (pairsGcd C 30 : ℝ) + (4 : ℝ) * (pairsGcd C 25 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 20 : ℝ) + (-8 : ℝ) * (pairsGcd C 15 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 10 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (4 : ℝ) * (pairsGcd C 5 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e2 hC) + (eq_e3 hC) + (eq_e5 hC) - (eq_e6 hC) - (eq_e10 hC) - (eq_e15 hC) + (eq_e30 hC)
private lemma power_form_40 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 40 = 240 + (-16 : ℝ) * (pairsGcd C 300 : ℝ) + (16 : ℝ) * (pairsGcd C 200 : ℝ) + (16 : ℝ) * (pairsGcd C 120 : ℝ) + (-16 : ℝ) * (pairsGcd C 100 : ℝ) + (-16 : ℝ) * (pairsGcd C 60 : ℝ) + (16 : ℝ) * (pairsGcd C 40 : ℝ) + (-4 : ℝ) * (pairsGcd C 24 : ℝ) + (-16 : ℝ) * (pairsGcd C 20 : ℝ) + (4 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination (eq_e4 hC) - (eq_e8 hC) - (eq_e20 hC) + (eq_e40 hC)
private lemma power_form_60 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 60 = 240 + (16 : ℝ) * (pairsGcd C 300 : ℝ) + (-8 : ℝ) * (pairsGcd C 200 : ℝ) + (-16 : ℝ) * (pairsGcd C 150 : ℝ) + (16 : ℝ) * (pairsGcd C 120 : ℝ) + (-8 : ℝ) * (pairsGcd C 100 : ℝ) + (16 : ℝ) * (pairsGcd C 60 : ℝ) + (8 : ℝ) * (pairsGcd C 50 : ℝ) + (-8 : ℝ) * (pairsGcd C 40 : ℝ) + (-16 : ℝ) * (pairsGcd C 30 : ℝ) + (-4 : ℝ) * (pairsGcd C 24 : ℝ) + (-8 : ℝ) * (pairsGcd C 20 : ℝ) + (-4 : ℝ) * (pairsGcd C 12 : ℝ) + (8 : ℝ) * (pairsGcd C 10 : ℝ) + (2 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 6 : ℝ) + (2 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination - (eq_e2 hC) + (eq_e4 hC) + (eq_e6 hC) + (eq_e10 hC) - (eq_e12 hC) - (eq_e20 hC) - (eq_e30 hC) + (eq_e60 hC)
private lemma power_form_75 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 75 = 600 + (40 : ℝ) * (pairsGcd C 300 : ℝ) + (-20 : ℝ) * (pairsGcd C 200 : ℝ) + (40 : ℝ) * (pairsGcd C 150 : ℝ) + (-10 : ℝ) * (pairsGcd C 120 : ℝ) + (-20 : ℝ) * (pairsGcd C 100 : ℝ) + (40 : ℝ) * (pairsGcd C 75 : ℝ) + (-10 : ℝ) * (pairsGcd C 60 : ℝ) + (-20 : ℝ) * (pairsGcd C 50 : ℝ) + (5 : ℝ) * (pairsGcd C 40 : ℝ) + (-10 : ℝ) * (pairsGcd C 30 : ℝ) + (-20 : ℝ) * (pairsGcd C 25 : ℝ) + (5 : ℝ) * (pairsGcd C 20 : ℝ) + (-10 : ℝ) * (pairsGcd C 15 : ℝ) + (5 : ℝ) * (pairsGcd C 10 : ℝ) + (5 : ℝ) * (pairsGcd C 5 : ℝ) := by
  linear_combination (eq_e5 hC) - (eq_e15 hC) - (eq_e25 hC) + (eq_e75 hC)
private lemma power_form_100 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 100 = 600 + (40 : ℝ) * (pairsGcd C 300 : ℝ) + (40 : ℝ) * (pairsGcd C 200 : ℝ) + (-40 : ℝ) * (pairsGcd C 150 : ℝ) + (-10 : ℝ) * (pairsGcd C 120 : ℝ) + (40 : ℝ) * (pairsGcd C 100 : ℝ) + (-10 : ℝ) * (pairsGcd C 60 : ℝ) + (-40 : ℝ) * (pairsGcd C 50 : ℝ) + (-10 : ℝ) * (pairsGcd C 40 : ℝ) + (10 : ℝ) * (pairsGcd C 30 : ℝ) + (-10 : ℝ) * (pairsGcd C 20 : ℝ) + (10 : ℝ) * (pairsGcd C 10 : ℝ) := by
  linear_combination (eq_e10 hC) - (eq_e20 hC) - (eq_e50 hC) + (eq_e100 hC)
private lemma power_form_120 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 120 = 480 + (-32 : ℝ) * (pairsGcd C 300 : ℝ) + (-16 : ℝ) * (pairsGcd C 200 : ℝ) + (32 : ℝ) * (pairsGcd C 120 : ℝ) + (16 : ℝ) * (pairsGcd C 100 : ℝ) + (-32 : ℝ) * (pairsGcd C 60 : ℝ) + (-16 : ℝ) * (pairsGcd C 40 : ℝ) + (-8 : ℝ) * (pairsGcd C 24 : ℝ) + (16 : ℝ) * (pairsGcd C 20 : ℝ) + (8 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination - (eq_e4 hC) + (eq_e8 hC) + (eq_e12 hC) + (eq_e20 hC) - (eq_e24 hC) - (eq_e40 hC) - (eq_e60 hC) + (eq_e120 hC)
private lemma power_form_150 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 150 = 600 + (40 : ℝ) * (pairsGcd C 300 : ℝ) + (-20 : ℝ) * (pairsGcd C 200 : ℝ) + (40 : ℝ) * (pairsGcd C 150 : ℝ) + (-10 : ℝ) * (pairsGcd C 120 : ℝ) + (-20 : ℝ) * (pairsGcd C 100 : ℝ) + (-40 : ℝ) * (pairsGcd C 75 : ℝ) + (-10 : ℝ) * (pairsGcd C 60 : ℝ) + (-20 : ℝ) * (pairsGcd C 50 : ℝ) + (5 : ℝ) * (pairsGcd C 40 : ℝ) + (-10 : ℝ) * (pairsGcd C 30 : ℝ) + (20 : ℝ) * (pairsGcd C 25 : ℝ) + (5 : ℝ) * (pairsGcd C 20 : ℝ) + (10 : ℝ) * (pairsGcd C 15 : ℝ) + (5 : ℝ) * (pairsGcd C 10 : ℝ) + (-5 : ℝ) * (pairsGcd C 5 : ℝ) := by
  linear_combination - (eq_e5 hC) + (eq_e10 hC) + (eq_e15 hC) + (eq_e25 hC) - (eq_e30 hC) - (eq_e50 hC) - (eq_e75 hC) + (eq_e150 hC)
private lemma power_form_200 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 200 = 1200 + (-80 : ℝ) * (pairsGcd C 300 : ℝ) + (80 : ℝ) * (pairsGcd C 200 : ℝ) + (-20 : ℝ) * (pairsGcd C 120 : ℝ) + (-80 : ℝ) * (pairsGcd C 100 : ℝ) + (20 : ℝ) * (pairsGcd C 60 : ℝ) + (-20 : ℝ) * (pairsGcd C 40 : ℝ) + (20 : ℝ) * (pairsGcd C 20 : ℝ) := by
  linear_combination (eq_e20 hC) - (eq_e40 hC) - (eq_e100 hC) + (eq_e200 hC)
private lemma power_form_300 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 300 = 1200 + (80 : ℝ) * (pairsGcd C 300 : ℝ) + (-40 : ℝ) * (pairsGcd C 200 : ℝ) + (-80 : ℝ) * (pairsGcd C 150 : ℝ) + (-20 : ℝ) * (pairsGcd C 120 : ℝ) + (-40 : ℝ) * (pairsGcd C 100 : ℝ) + (-20 : ℝ) * (pairsGcd C 60 : ℝ) + (40 : ℝ) * (pairsGcd C 50 : ℝ) + (10 : ℝ) * (pairsGcd C 40 : ℝ) + (20 : ℝ) * (pairsGcd C 30 : ℝ) + (10 : ℝ) * (pairsGcd C 20 : ℝ) + (-10 : ℝ) * (pairsGcd C 10 : ℝ) := by
  linear_combination - (eq_e10 hC) + (eq_e20 hC) + (eq_e30 hC) + (eq_e50 hC) - (eq_e60 hC) - (eq_e100 hC) - (eq_e150 hC) + (eq_e300 hC)
private lemma power_form_600 {C : Finset (ZMod 600)} (hC : C.card = 15) :
    power C 600 = 2400 + (-160 : ℝ) * (pairsGcd C 300 : ℝ) + (-80 : ℝ) * (pairsGcd C 200 : ℝ) + (-40 : ℝ) * (pairsGcd C 120 : ℝ) + (80 : ℝ) * (pairsGcd C 100 : ℝ) + (40 : ℝ) * (pairsGcd C 60 : ℝ) + (20 : ℝ) * (pairsGcd C 40 : ℝ) + (-20 : ℝ) * (pairsGcd C 20 : ℝ) := by
  linear_combination - (eq_e20 hC) + (eq_e40 hC) + (eq_e60 hC) + (eq_e100 hC) - (eq_e120 hC) - (eq_e200 hC) - (eq_e300 hC) + (eq_e600 hC)

private theorem holds_hC0 {A B : Finset (ZMod 600)} (hcl : ∃ d ∈ ({2, 4, 5, 8, 10, 20, 40} : Finset ℕ), 2 ≤ pairsGcd A (600 / d)) :
    r_hC0.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (600 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC0, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 300), Nat.cast_nonneg (α := ℝ) (pairsGcd A 150), Nat.cast_nonneg (α := ℝ) (pairsGcd A 120), Nat.cast_nonneg (α := ℝ) (pairsGcd A 75), Nat.cast_nonneg (α := ℝ) (pairsGcd A 60), Nat.cast_nonneg (α := ℝ) (pairsGcd A 30), Nat.cast_nonneg (α := ℝ) (pairsGcd A 15)]
private theorem holds_hC1 {A B : Finset (ZMod 600)} (hcl : ∃ d ∈ ({2, 4, 8, 25, 50, 100, 200} : Finset ℕ), 2 ≤ pairsGcd A (600 / d)) :
    r_hC1.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (600 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 300), Nat.cast_nonneg (α := ℝ) (pairsGcd A 150), Nat.cast_nonneg (α := ℝ) (pairsGcd A 75), Nat.cast_nonneg (α := ℝ) (pairsGcd A 24), Nat.cast_nonneg (α := ℝ) (pairsGcd A 12), Nat.cast_nonneg (α := ℝ) (pairsGcd A 6), Nat.cast_nonneg (α := ℝ) (pairsGcd A 3)]
private theorem holds_hTA {A B : Finset (ZMod 600)} (hA : A.card = 15) (_hB : B.card = 15) :
    r_hTA.holds (vec A B) := by
  simp only [r_hTA, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  linarith only [sum_pairs_600 hA]
private theorem holds_pA10 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA10.holds (vec A B) := by
  have h0 := power_nonneg A 10
  rw [power_form_10 hA] at h0
  simp only [r_pA10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA100 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA100.holds (vec A B) := by
  have h0 := power_nonneg A 100
  rw [power_form_100 hA] at h0
  simp only [r_pA100, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA12 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA12.holds (vec A B) := by
  have h0 := power_nonneg A 12
  rw [power_form_12 hA] at h0
  simp only [r_pA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA120 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA120.holds (vec A B) := by
  have h0 := power_nonneg A 120
  rw [power_form_120 hA] at h0
  simp only [r_pA120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA15 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA15.holds (vec A B) := by
  have h0 := power_nonneg A 15
  rw [power_form_15 hA] at h0
  simp only [r_pA15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA2 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA2.holds (vec A B) := by
  have h0 := power_nonneg A 2
  rw [power_form_2 hA] at h0
  simp only [r_pA2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA20 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA20.holds (vec A B) := by
  have h0 := power_nonneg A 20
  rw [power_form_20 hA] at h0
  simp only [r_pA20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA200 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA200.holds (vec A B) := by
  have h0 := power_nonneg A 200
  rw [power_form_200 hA] at h0
  simp only [r_pA200, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA24 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA24.holds (vec A B) := by
  have h0 := power_nonneg A 24
  rw [power_form_24 hA] at h0
  simp only [r_pA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA3 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA3.holds (vec A B) := by
  have h0 := power_nonneg A 3
  rw [power_form_3 hA] at h0
  simp only [r_pA3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA30 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA30.holds (vec A B) := by
  have h0 := power_nonneg A 30
  rw [power_form_30 hA] at h0
  simp only [r_pA30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA4 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA4.holds (vec A B) := by
  have h0 := power_nonneg A 4
  rw [power_form_4 hA] at h0
  simp only [r_pA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA40 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA40.holds (vec A B) := by
  have h0 := power_nonneg A 40
  rw [power_form_40 hA] at h0
  simp only [r_pA40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA6 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA6.holds (vec A B) := by
  have h0 := power_nonneg A 6
  rw [power_form_6 hA] at h0
  simp only [r_pA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA60 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA60.holds (vec A B) := by
  have h0 := power_nonneg A 60
  rw [power_form_60 hA] at h0
  simp only [r_pA60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA8 {A B : Finset (ZMod 600)} (hA : A.card = 15) :
    r_pA8.holds (vec A B) := by
  have h0 := power_nonneg A 8
  rw [power_form_8 hA] at h0
  simp only [r_pA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA100 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hd : cyclotomic 100 ℤ ∣ setMaskPoly A) : r_qA100.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_100 hA] at h0
  simp only [r_qA100, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA150 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hd : cyclotomic 150 ℤ ∣ setMaskPoly A) : r_qA150.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_150 hA] at h0
  simp only [r_qA150, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA200 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hd : cyclotomic 200 ℤ ∣ setMaskPoly A) : r_qA200.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_200 hA] at h0
  simp only [r_qA200, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA300 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hd : cyclotomic 300 ℤ ∣ setMaskPoly A) : r_qA300.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_300 hA] at h0
  simp only [r_qA300, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA600 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hd : cyclotomic 600 ℤ ∣ setMaskPoly A) : r_qA600.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_600 hA] at h0
  simp only [r_qA600, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA75 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hd : cyclotomic 75 ℤ ∣ setMaskPoly A) : r_qA75.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_75 hA] at h0
  simp only [r_qA75, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_sA12_2_4 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hz2 : pairsGcd A 300 = 0) (hz4 : pairsGcd A 150 = 0) : r_sA12_2_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 600) (m := 12) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 12 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 600 / 12 = 50 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_600 A (show 50 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (50 ∣ ·) = ({600, 300, 200, 150, 100, 50} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 600 = 15 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 600 : ℝ) = 15 := by exact_mod_cast hs
  have hleR : (pairsDvd A 50 : ℝ) ≤ (45 : ℝ) := by exact_mod_cast hle
  simp only [r_sA12_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA15_5 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hz5 : pairsGcd A 120 = 0) : r_sA15_5.holds (vec A B) := by
  have : NeZero 15 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 600) (m := 15) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 15).erase 15, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 15 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 15 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 15 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 600 / 15 = 40 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_600 A (show 40 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (40 ∣ ·) = ({600, 200, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 600 = 15 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 600 : ℝ) = 15 := by exact_mod_cast hs
  have hleR : (pairsDvd A 40 : ℝ) ≤ (45 : ℝ) := by exact_mod_cast hle
  simp only [r_sA15_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA24_3_2_6_4_12 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hz3 : pairsGcd A 200 = 0) (hz2 : pairsGcd A 300 = 0) (hz6 : pairsGcd A 100 = 0) (hz4 : pairsGcd A 150 = 0) (hz12 : pairsGcd A 50 = 0) : r_sA24_3_2_6_4_12.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 600) (m := 24) (by norm_num) (S := {3, 4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3, 4, 8} : Finset ℕ)) → 24 / g ∈ ({3, 2, 6, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 600 / 24 = 25 by norm_num, hA, show ∏ s ∈ ({3, 4, 8} : Finset ℕ), s.minFac = 12 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_600 A (show 25 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (25 ∣ ·) = ({600, 300, 200, 150, 100, 75, 50, 25} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 600 = 15 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 600 : ℝ) = 15 := by exact_mod_cast hs
  have hleR : (pairsDvd A 25 : ℝ) ≤ (30 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_3_2_6_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA30_5_2_10 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hz5 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 300 = 0) (hz10 : pairsGcd A 60 = 0) : r_sA30_5_2_10.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 600) (m := 30) (by norm_num) (S := {2, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 30 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 600 / 30 = 20 by norm_num, hA, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_600 A (show 20 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (20 ∣ ·) = ({600, 300, 200, 120, 100, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 600 = 15 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 600 : ℝ) = 15 := by exact_mod_cast hs
  have hleR : (pairsDvd A 20 : ℝ) ≤ (45 : ℝ) := by exact_mod_cast hle
  simp only [r_sA30_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA600_5_25_2_10_50 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hz5 : pairsGcd A 120 = 0) (hz25 : pairsGcd A 24 = 0) (hz2 : pairsGcd A 300 = 0) (hz10 : pairsGcd A 60 = 0) (hz50 : pairsGcd A 12 = 0) : r_sA600_5_25_2_10_50.holds (vec A B) := by
  have : NeZero 600 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 600) (m := 600) (by norm_num) (S := {5, 8, 25}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 600).erase 600, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 600 → p ^ (v + 1) ∈ ({5, 8, 25} : Finset ℕ)) → 600 / g ∈ ({5, 25, 2, 10, 50} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 600 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_25 | h_2 | h_10 | h_50
    · rw [h_5]; exact hz5
    · rw [h_25]; exact hz25
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
    · rw [h_50]; exact hz50
  )
  rw [show 600 / 600 = 1 by norm_num, hA, show ∏ s ∈ ({5, 8, 25} : Finset ℕ), s.minFac = 50 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_600 A (show 1 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (1 ∣ ·) = ({600, 300, 200, 150, 120, 100, 75, 60, 50, 40, 30, 25, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 600 = 15 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 600 : ℝ) = 15 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA600_5_25_2_10_50, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA6_2 {A B : Finset (ZMod 600)} (hA : A.card = 15)
    (hz2 : pairsGcd A 300 = 0) : r_sA6_2.holds (vec A B) := by
  have : NeZero 6 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 600) (m := 6) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 6).erase 6, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 6 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 6 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 600 / 6 = 100 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_600 A (show 100 ∣ 600 by norm_num)
  rw [show (Nat.divisors 600).filter (100 ∣ ·) = ({600, 300, 200, 100} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 600 = 15 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 600 : ℝ) = 15 := by exact_mod_cast hs
  have hleR : (pairsDvd A 100 : ℝ) ≤ (45 : ℝ) := by exact_mod_cast hle
  simp only [r_sA6_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_uA12 {A B : Finset (ZMod 600)} (hu : 2 ≤ pairsGcd A 50) :
    r_uA12.holds (vec A B) := by
  simp only [r_uA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA15 {A B : Finset (ZMod 600)} (hu : 2 ≤ pairsGcd A 40) :
    r_uA15.holds (vec A B) := by
  simp only [r_uA15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA40 {A B : Finset (ZMod 600)} (hu : 2 ≤ pairsGcd A 15) :
    r_uA40.holds (vec A B) := by
  simp only [r_uA40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA6 {A B : Finset (ZMod 600)} (hu : 2 ≤ pairsGcd A 100) :
    r_uA6.holds (vec A B) := by
  simp only [r_uA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_zA10 {A B : Finset (ZMod 600)} (hz : pairsGcd A 60 = 0) :
    r_zA10.holds (vec A B) := by
  simp [r_zA10, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA100 {A B : Finset (ZMod 600)} (hz : pairsGcd A 6 = 0) :
    r_zA100.holds (vec A B) := by
  simp [r_zA100, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA12 {A B : Finset (ZMod 600)} (hz : pairsGcd A 50 = 0) :
    r_zA12.holds (vec A B) := by
  simp [r_zA12, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA2 {A B : Finset (ZMod 600)} (hz : pairsGcd A 300 = 0) :
    r_zA2.holds (vec A B) := by
  simp [r_zA2, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA20 {A B : Finset (ZMod 600)} (hz : pairsGcd A 30 = 0) :
    r_zA20.holds (vec A B) := by
  simp [r_zA20, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA200 {A B : Finset (ZMod 600)} (hz : pairsGcd A 3 = 0) :
    r_zA200.holds (vec A B) := by
  simp [r_zA200, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA25 {A B : Finset (ZMod 600)} (hz : pairsGcd A 24 = 0) :
    r_zA25.holds (vec A B) := by
  simp [r_zA25, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA3 {A B : Finset (ZMod 600)} (hz : pairsGcd A 200 = 0) :
    r_zA3.holds (vec A B) := by
  simp [r_zA3, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA4 {A B : Finset (ZMod 600)} (hz : pairsGcd A 150 = 0) :
    r_zA4.holds (vec A B) := by
  simp [r_zA4, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA40 {A B : Finset (ZMod 600)} (hz : pairsGcd A 15 = 0) :
    r_zA40.holds (vec A B) := by
  simp [r_zA40, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA5 {A B : Finset (ZMod 600)} (hz : pairsGcd A 120 = 0) :
    r_zA5.holds (vec A B) := by
  simp [r_zA5, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA50 {A B : Finset (ZMod 600)} (hz : pairsGcd A 12 = 0) :
    r_zA50.holds (vec A B) := by
  simp [r_zA50, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA6 {A B : Finset (ZMod 600)} (hz : pairsGcd A 100 = 0) :
    r_zA6.holds (vec A B) := by
  simp [r_zA6, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA8 {A B : Finset (ZMod 600)} (hz : pairsGcd A 75 = 0) :
    r_zA8.holds (vec A B) := by
  simp [r_zA8, Row.holds, evalCoeffs, vec, hz]

private lemma holds_nil {x : ℕ → ℝ} : ∀ p ∈ ([] : List (Row × ℤ)), p.1.holds x := by simp

private lemma holds_cons {x : ℕ → ℝ} {r : Row} {y : ℤ} {ps : List (Row × ℤ)}
    (hr : r.holds x) (hps : ∀ p ∈ ps, p.1.holds x) : ∀ p ∈ (r, y) :: ps, p.1.holds x := by
  intro p hp; rcases List.mem_cons.1 hp with rfl | hm
  · exact hr
  · exact hps p hm

private lemma split_pairs {A B : Finset (ZMod 600)} (h : ZMod.IsSpectralPair B A) {d g : ℕ}
    (hok : d ∣ 600 ∧ d ≠ 1 ∧ g ≠ 600 ∧ 600 / d = g ∧ 600 / g = d) :
    pairsGcd A g = 0 ∨ (2 ≤ pairsGcd A g ∧ cyclotomic d ℤ ∣ setMaskPoly B) := by
  have hz := pairsGcd_eq_zero_or_two_le A hok.1 hok.2.1
  rw [hok.2.2.2.1] at hz
  rcases hz with h0 | h2
  · exact Or.inl h0
  · refine Or.inr ⟨h2, ?_⟩
    by_contra hnc
    have h0 := pairsGcd_eq_zero h hok.2.2.1 (by rwa [hok.2.2.2.2])
    omega

private lemma mod_impossible {C : Finset (ZMod 600)} (hC : C.card = 15) {p s : ℕ}
    (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ 600)
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly C)
    (hbad : ∀ c < p, (s : ZMod p) * (c : ZMod p) = (15 : ZMod p) → 15 < s * c) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  have hsum : ∑ y ∈ Finset.range s, (C.filter fun a => a.val % s = y).card = 15 := by
    rw [← card_eq_sum_class_of_dvd hs C, hC]
  have hsc : (s : ZMod p) * (c.val : ZMod p) = (15 : ZMod p) := by
    have h1 := congrArg (Nat.cast (R := ZMod p)) hsum
    rw [Nat.cast_sum, Finset.sum_congr rfl fun y hy => hc y (Finset.mem_range.1 hy),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [ZMod.natCast_zmod_val]; simpa using h1
  have hge : ∀ y ∈ Finset.range s, c.val ≤ (C.filter fun a => a.val % s = y).card := fun y hy => by
    have h1 := congrArg ZMod.val (hc y (Finset.mem_range.1 hy))
    rw [ZMod.val_natCast] at h1
    rw [← h1]
    exact Nat.mod_le _ _
  have htot := Finset.sum_le_sum hge
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at htot
  have := hbad c.val (ZMod.val_lt c) hsc
  omega

private lemma level_excl_zero {A B : Finset (ZMod 600)} (h : ZMod.IsSpectralPair A B) (hB : B.card = 15)
    {p ep i d g : ℕ} (hp : p.Prime) (hpk : p ^ ep ∣ 600) (hi : i ∈ Finset.Icc 1 ep)
    (hdi : p ^ i = d) (hg : g ≠ 600) (hdiv : 600 / g = d) (hnd : ¬ p ∣ 15) : pairsGcd A g = 0 := by
  classical
  refine pairsGcd_eq_zero h.symm hg fun hd => hnd ?_
  rw [hdiv, ← hdi] at hd
  have hcard := pow_card_levels_dvd (n := 600) hp hpk B
  have hc1 : 1 ≤ (levels p ep B).card := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hd⟩⟩
  rw [← hB]
  simpa using (pow_dvd_pow p hc1).trans hcard

private lemma level_excl {A B : Finset (ZMod 600)} (h : ZMod.IsSpectralPair A B) (hB : B.card = 15)
    {p ep i j d d2 g : ℕ} (hp : p.Prime) (hpk : p ^ ep ∣ 600) (hi : i ∈ Finset.Icc 1 ep)
    (hj : j ∈ Finset.Icc 1 ep) (hij : i ≠ j) (hdi : p ^ i = d) (hdj : p ^ j = d2)
    (hg : g ≠ 600) (hdiv : 600 / g = d2) (hnd : ¬ p ^ 2 ∣ 15)
    (hd : cyclotomic d ℤ ∣ setMaskPoly B) : pairsGcd A g = 0 := by
  classical
  refine pairsGcd_eq_zero h.symm hg fun h2 => hnd ?_
  rw [hdiv, ← hdj] at h2
  rw [← hdi] at hd
  have hcard := pow_card_levels_dvd (n := 600) hp hpk B
  have hc2 : 2 ≤ (levels p ep B).card := Finset.one_lt_card.2
    ⟨i, Finset.mem_filter.2 ⟨hi, hd⟩, j, Finset.mem_filter.2 ⟨hj, h2⟩, hij⟩
  rw [← hB]
  exact (pow_dvd_pow p hc2).trans hcard

theorem fifteen_false {A B : Finset (ZMod 600)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 15) (hB : B.card = 15) (hC0 : ∃ d ∈ ({2, 4, 5, 8, 10, 20, 40} : Finset ℕ), 2 ≤ pairsGcd A (600 / d)) (hC1 : ∃ d ∈ ({2, 4, 8, 25, 50, 100, 200} : Finset ℕ), 2 ≤ pairsGcd A (600 / d)) : False := by
  have zA2_0 : pairsGcd A 300 = 0 := level_excl_zero h hB (p := 2) (ep := 3) (i := 1) (d := 2) (g := 300) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zA4_0 : pairsGcd A 150 = 0 := level_excl_zero h hB (p := 2) (ep := 3) (i := 2) (d := 4) (g := 150) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zA8_0 : pairsGcd A 75 = 0 := level_excl_zero h hB (p := 2) (ep := 3) (i := 3) (d := 8) (g := 75) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zB2_0 : pairsGcd B 300 = 0 := level_excl_zero h.symm hA (p := 2) (ep := 3) (i := 1) (d := 2) (g := 300) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zB4_0 : pairsGcd B 150 = 0 := level_excl_zero h.symm hA (p := 2) (ep := 3) (i := 2) (d := 4) (g := 150) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zB8_0 : pairsGcd B 75 = 0 := level_excl_zero h.symm hA (p := 2) (ep := 3) (i := 3) (d := 8) (g := 75) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases split_pairs h.symm (d := 3) (g := 200) (by decide) with zA3_0 | ⟨uA3_0, phiB3_0⟩
  ·
    rcases split_pairs h.symm (d := 5) (g := 120) (by decide) with zA5_1 | ⟨uA5_1, phiB5_1⟩
    ·
      rcases split_pairs h (d := 600) (g := 1) (by decide) with zB600_2 | ⟨uB600_2, phiA600_2⟩
      ·
        rcases split_pairs h (d := 300) (g := 2) (by decide) with zB300_3 | ⟨uB300_3, phiA300_3⟩
        ·
          rcases split_pairs h.symm (d := 6) (g := 100) (by decide) with zA6_4 | ⟨uA6_4, phiB6_4⟩
          ·
            rcases split_pairs h (d := 200) (g := 3) (by decide) with zB200_5 | ⟨uB200_5, phiA200_5⟩
            ·
              rcases split_pairs h.symm (d := 10) (g := 60) (by decide) with zA10_6 | ⟨uA10_6, phiB10_6⟩
              ·
                rcases split_pairs h (d := 150) (g := 4) (by decide) with zB150_7 | ⟨uB150_7, phiA150_7⟩
                ·
                  rcases split_pairs h.symm (d := 12) (g := 50) (by decide) with zA12_8 | ⟨uA12_8, phiB12_8⟩
                  ·
                    rcases split_pairs h (d := 100) (g := 6) (by decide) with zB100_9 | ⟨uB100_9, phiA100_9⟩
                    ·
                      rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_10 | ⟨uA15_10, phiB15_10⟩
                      ·
                        rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_11 | ⟨uA20_11, phiB20_11⟩
                        ·
                          rcases split_pairs h (d := 75) (g := 8) (by decide) with zB75_12 | ⟨uB75_12, phiA75_12⟩
                          ·
                            rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_13 | ⟨uA40_13, phiB40_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_zA40 zA40_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_74
                            ·
                              rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_14 | ⟨uA200_14, phiB200_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_13) (holds_cons (holds_zA200 zA200_14) (holds_nil)))))))))))) l_73
                              ·
                                exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB40_13⟩, ⟨3, phiB200_14⟩⟩) (by decide +kernel)
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA2 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_4) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA12 zA12_8) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_pA30 hA) (holds_cons (holds_qA75 hA phiA75_12) (holds_cons (holds_sA24_3_2_6_4_12 hA zA3_0 zA2_0 zA6_4 zA4_0 zA12_8) (holds_nil))))))))))))) l_72
                        ·
                          rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_12 | ⟨uA25_12, phiB25_12⟩
                          ·
                            rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_13 | ⟨uA50_13, phiB50_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_12 zA2_0 zA10_6 zA50_13) (holds_nil))) l_71
                            ·
                              exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB20_11⟩, ⟨1, phiB50_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_11⟩, ⟨0, phiB25_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_11 | ⟨uA20_11, phiB20_11⟩
                        ·
                          rcases split_pairs h (d := 75) (g := 8) (by decide) with zB75_12 | ⟨uB75_12, phiA75_12⟩
                          ·
                            rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_13 | ⟨uA40_13, phiB40_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_zA40 zA40_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_70
                            ·
                              rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_14 | ⟨uA200_14, phiB200_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_13) (holds_cons (holds_zA200 zA200_14) (holds_nil)))))))))))) l_69
                              ·
                                exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB40_13⟩, ⟨3, phiB200_14⟩⟩) (by decide +kernel)
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA2 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_4) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA12 zA12_8) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_pA30 hA) (holds_cons (holds_qA75 hA phiA75_12) (holds_cons (holds_sA24_3_2_6_4_12 hA zA3_0 zA2_0 zA6_4 zA4_0 zA12_8) (holds_nil))))))))))))) l_68
                        ·
                          rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_12 | ⟨uA25_12, phiB25_12⟩
                          ·
                            rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_13 | ⟨uA50_13, phiB50_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_12 zA2_0 zA10_6 zA50_13) (holds_nil))) l_67
                            ·
                              exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB20_11⟩, ⟨1, phiB50_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_11⟩, ⟨0, phiB25_12⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_8) (holds_cons (holds_qA100 hA phiA100_9) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_6) (holds_nil))))) l_66
                  ·
                    rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_9 | ⟨uA15_9, phiB15_9⟩
                    ·
                      rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_10 | ⟨uA20_10, phiB20_10⟩
                      ·
                        rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_11 | ⟨uA40_11, phiB40_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_zA40 zA40_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_65
                        ·
                          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_12 | ⟨uA200_12, phiB200_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_11) (holds_cons (holds_zA200 zA200_12) (holds_nil)))))))))))) l_64
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB40_11⟩, ⟨3, phiB200_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_11 | ⟨uA25_11, phiB25_11⟩
                        ·
                          rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_12 | ⟨uA50_12, phiB50_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_11 zA2_0 zA10_6 zA50_12) (holds_nil))) l_63
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_10⟩, ⟨1, phiB50_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_10⟩, ⟨0, phiB25_11⟩⟩) (by decide +kernel)
                    ·
                      rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_10 | ⟨uA20_10, phiB20_10⟩
                      ·
                        rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_11 | ⟨uA40_11, phiB40_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_zA40 zA40_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_62
                        ·
                          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_12 | ⟨uA200_12, phiB200_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_11) (holds_cons (holds_zA200 zA200_12) (holds_nil)))))))))))) l_61
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB40_11⟩, ⟨3, phiB200_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_11 | ⟨uA25_11, phiB25_11⟩
                        ·
                          rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_12 | ⟨uA50_12, phiB50_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_11 zA2_0 zA10_6 zA50_12) (holds_nil))) l_60
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_10⟩, ⟨1, phiB50_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_10⟩, ⟨0, phiB25_11⟩⟩) (by decide +kernel)
                ·
                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA6 zA6_4) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_6) (holds_cons (holds_pA12 hA) (holds_cons (holds_pA15 hA) (holds_cons (holds_pA20 hA) (holds_cons (holds_pA60 hA) (holds_cons (holds_pA100 hA) (holds_cons (holds_qA150 hA phiA150_7) (holds_nil)))))))))))))) l_59
              ·
                rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_7 | ⟨uA25_7, phiB25_7⟩
                ·
                  rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_8 | ⟨uA50_8, phiB50_8⟩
                  ·
                    rcases split_pairs h.symm (d := 100) (g := 6) (by decide) with zA100_9 | ⟨uA100_9, phiB100_9⟩
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA25 zA25_7) (holds_cons (holds_zA50 zA50_8) (holds_cons (holds_zA100 zA100_9) (holds_cons (holds_zA200 zA200_10) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_58
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB10_6⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB10_6⟩, ⟨2, phiB100_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB10_6⟩, ⟨1, phiB50_8⟩⟩) (by decide +kernel)
                ·
                  exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                    (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                        exact ⟨⟨1, phiB10_6⟩, ⟨0, phiB25_7⟩⟩) (by decide +kernel)
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA6 zA6_4) (holds_cons (holds_qA200 hA phiA200_5) (holds_cons (holds_sA15_5 hA zA5_1) (holds_nil))))) l_57
          ·
            rcases split_pairs h.symm (d := 10) (g := 60) (by decide) with zA10_5 | ⟨uA10_5, phiB10_5⟩
            ·
              rcases split_pairs h.symm (d := 12) (g := 50) (by decide) with zA12_6 | ⟨uA12_6, phiB12_6⟩
              ·
                rcases split_pairs h (d := 100) (g := 6) (by decide) with zB100_7 | ⟨uB100_7, phiA100_7⟩
                ·
                  rcases split_pairs h (d := 150) (g := 4) (by decide) with zB150_8 | ⟨uB150_8, phiA150_8⟩
                  ·
                    rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_9 | ⟨uA15_9, phiB15_9⟩
                    ·
                      rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_10 | ⟨uA20_10, phiB20_10⟩
                      ·
                        rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_11 | ⟨uA40_11, phiB40_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_zA40 zA40_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_56
                        ·
                          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_12 | ⟨uA200_12, phiB200_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_11) (holds_cons (holds_zA200 zA200_12) (holds_nil)))))))))))) l_55
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB40_11⟩, ⟨3, phiB200_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_11 | ⟨uA25_11, phiB25_11⟩
                        ·
                          rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_12 | ⟨uA50_12, phiB50_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_11 zA2_0 zA10_5 zA50_12) (holds_nil))) l_54
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_10⟩, ⟨1, phiB50_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_10⟩, ⟨0, phiB25_11⟩⟩) (by decide +kernel)
                    ·
                      rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_10 | ⟨uA20_10, phiB20_10⟩
                      ·
                        rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_11 | ⟨uA40_11, phiB40_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_zA40 zA40_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_53
                        ·
                          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_12 | ⟨uA200_12, phiB200_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_11) (holds_cons (holds_zA200 zA200_12) (holds_nil)))))))))))) l_52
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB40_11⟩, ⟨3, phiB200_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_11 | ⟨uA25_11, phiB25_11⟩
                        ·
                          rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_12 | ⟨uA50_12, phiB50_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_11 zA2_0 zA10_5 zA50_12) (holds_nil))) l_51
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_10⟩, ⟨1, phiB50_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_10⟩, ⟨0, phiB25_11⟩⟩) (by decide +kernel)
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA8 hA) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_6) (holds_cons (holds_pA15 hA) (holds_cons (holds_pA40 hA) (holds_cons (holds_pA60 hA) (holds_cons (holds_qA150 hA phiA150_8) (holds_nil))))))))))))) l_50
                ·
                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_6) (holds_cons (holds_qA100 hA phiA100_7) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_5) (holds_nil))))) l_49
              ·
                rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_7 | ⟨uA15_7, phiB15_7⟩
                ·
                  rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_8 | ⟨uA20_8, phiB20_8⟩
                  ·
                    rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_9 | ⟨uA40_9, phiB40_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_zA40 zA40_9) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_48
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_9) (holds_cons (holds_zA200 zA200_10) (holds_nil)))))))))))) l_47
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨3, phiB40_9⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_9 | ⟨uA25_9, phiB25_9⟩
                    ·
                      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_10 | ⟨uA50_10, phiB50_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_9 zA2_0 zA10_5 zA50_10) (holds_nil))) l_46
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_8⟩, ⟨1, phiB50_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨2, phiB20_8⟩, ⟨0, phiB25_9⟩⟩) (by decide +kernel)
                ·
                  rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_8 | ⟨uA20_8, phiB20_8⟩
                  ·
                    rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_9 | ⟨uA40_9, phiB40_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_zA40 zA40_9) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_45
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_5) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_9) (holds_cons (holds_zA200 zA200_10) (holds_nil)))))))))))) l_44
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨3, phiB40_9⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_9 | ⟨uA25_9, phiB25_9⟩
                    ·
                      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_10 | ⟨uA50_10, phiB50_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_9 zA2_0 zA10_5 zA50_10) (holds_nil))) l_43
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_8⟩, ⟨1, phiB50_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨2, phiB20_8⟩, ⟨0, phiB25_9⟩⟩) (by decide +kernel)
            ·
              rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_6 | ⟨uA25_6, phiB25_6⟩
              ·
                rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_7 | ⟨uA50_7, phiB50_7⟩
                ·
                  rcases split_pairs h.symm (d := 100) (g := 6) (by decide) with zA100_8 | ⟨uA100_8, phiB100_8⟩
                  ·
                    rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_9 | ⟨uA200_9, phiB200_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA25 zA25_6) (holds_cons (holds_zA50 zA50_7) (holds_cons (holds_zA100 zA100_8) (holds_cons (holds_zA200 zA200_9) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_42
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB10_5⟩, ⟨3, phiB200_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB10_5⟩, ⟨2, phiB100_8⟩⟩) (by decide +kernel)
                ·
                  exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                    (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                        exact ⟨⟨1, phiB10_5⟩, ⟨1, phiB50_7⟩⟩) (by decide +kernel)
              ·
                exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                  (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                      exact ⟨⟨1, phiB10_5⟩, ⟨0, phiB25_6⟩⟩) (by decide +kernel)
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA15 hA) (holds_cons (holds_pA24 hA) (holds_cons (holds_pA30 hA) (holds_cons (holds_pA40 hA) (holds_cons (holds_pA120 hA) (holds_cons (holds_pA200 hA) (holds_cons (holds_qA300 hA phiA300_3) (holds_nil)))))))))))))) l_41
      ·
        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA40 hA) (holds_cons (holds_qA600 hA phiA600_2) (holds_nil))))))) l_40
    ·
      have zxA25_1 : pairsGcd A 24 = 0 := level_excl h hB (p := 5) (ep := 2) (i := 1) (j := 2) (d := 5) (d2 := 25) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiB5_1
      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_2 | ⟨uA50_2, phiB50_2⟩
      ·
        rcases split_pairs h.symm (d := 100) (g := 6) (by decide) with zA100_3 | ⟨uA100_3, phiB100_3⟩
        ·
          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_4 | ⟨uA200_4, phiB200_4⟩
          ·
            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA25 zxA25_1) (holds_cons (holds_zA50 zA50_2) (holds_cons (holds_zA100 zA100_3) (holds_cons (holds_zA200 zA200_4) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_39
          ·
            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                  exact ⟨⟨0, phiB5_1⟩, ⟨3, phiB200_4⟩⟩) (by decide +kernel)
        ·
          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                exact ⟨⟨0, phiB5_1⟩, ⟨2, phiB100_3⟩⟩) (by decide +kernel)
      ·
        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
              exact ⟨⟨0, phiB5_1⟩, ⟨1, phiB50_2⟩⟩) (by decide +kernel)
  ·
    rcases split_pairs h.symm (d := 5) (g := 120) (by decide) with zA5_1 | ⟨uA5_1, phiB5_1⟩
    ·
      rcases split_pairs h.symm (d := 6) (g := 100) (by decide) with zA6_2 | ⟨uA6_2, phiB6_2⟩
      ·
        rcases split_pairs h (d := 200) (g := 3) (by decide) with zB200_3 | ⟨uB200_3, phiA200_3⟩
        ·
          rcases split_pairs h.symm (d := 10) (g := 60) (by decide) with zA10_4 | ⟨uA10_4, phiB10_4⟩
          ·
            rcases split_pairs h.symm (d := 12) (g := 50) (by decide) with zA12_5 | ⟨uA12_5, phiB12_5⟩
            ·
              rcases split_pairs h (d := 100) (g := 6) (by decide) with zB100_6 | ⟨uB100_6, phiA100_6⟩
              ·
                rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_7 | ⟨uA15_7, phiB15_7⟩
                ·
                  rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_8 | ⟨uA20_8, phiB20_8⟩
                  ·
                    rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_9 | ⟨uA40_9, phiB40_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_zA40 zA40_9) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_38
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_9) (holds_cons (holds_zA200 zA200_10) (holds_nil)))))))))))) l_37
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨3, phiB40_9⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_9 | ⟨uA25_9, phiB25_9⟩
                    ·
                      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_10 | ⟨uA50_10, phiB50_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_9 zA2_0 zA10_4 zA50_10) (holds_nil))) l_36
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_8⟩, ⟨1, phiB50_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨2, phiB20_8⟩, ⟨0, phiB25_9⟩⟩) (by decide +kernel)
                ·
                  rcases split_pairs h (d := 600) (g := 1) (by decide) with zB600_8 | ⟨uB600_8, phiA600_8⟩
                  ·
                    rcases split_pairs h (d := 300) (g := 2) (by decide) with zB300_9 | ⟨uB300_9, phiA300_9⟩
                    ·
                      rcases split_pairs h (d := 150) (g := 4) (by decide) with zB150_10 | ⟨uB150_10, phiA150_10⟩
                      ·
                        rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_11 | ⟨uA20_11, phiB20_11⟩
                        ·
                          rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_12 | ⟨uA40_12, phiB40_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_zA40 zA40_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_35
                          ·
                            rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_13 | ⟨uA200_13, phiB200_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_11) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_12) (holds_cons (holds_zA200 zA200_13) (holds_nil)))))))))))) l_34
                            ·
                              exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB40_12⟩, ⟨3, phiB200_13⟩⟩) (by decide +kernel)
                        ·
                          rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_12 | ⟨uA25_12, phiB25_12⟩
                          ·
                            rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_13 | ⟨uA50_13, phiB50_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_12 zA2_0 zA10_4 zA50_13) (holds_nil))) l_33
                            ·
                              exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB20_11⟩, ⟨1, phiB50_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_11⟩, ⟨0, phiB25_12⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA6 zA6_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_pA15 hA) (holds_cons (holds_uA15 uA15_7) (holds_cons (holds_pA60 hA) (holds_cons (holds_qA150 hA phiA150_10) (holds_cons (holds_sA15_5 hA zA5_1) (holds_nil))))))))))))) l_32
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_2) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_pA15 hA) (holds_cons (holds_uA15 uA15_7) (holds_cons (holds_pA30 hA) (holds_cons (holds_qA300 hA phiA300_9) (holds_cons (holds_sA15_5 hA zA5_1) (holds_nil)))))))))))) l_31
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_uA15 uA15_7) (holds_cons (holds_qA600 hA phiA600_8) (holds_cons (holds_sA15_5 hA zA5_1) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_4) (holds_nil)))))) l_30
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_qA100 hA phiA100_6) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_4) (holds_nil))))) l_29
            ·
              rcases split_pairs h (d := 300) (g := 2) (by decide) with zB300_6 | ⟨uB300_6, phiA300_6⟩
              ·
                rcases split_pairs h (d := 600) (g := 1) (by decide) with zB600_7 | ⟨uB600_7, phiA600_7⟩
                ·
                  rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_8 | ⟨uA15_8, phiB15_8⟩
                  ·
                    rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_9 | ⟨uA20_9, phiB20_9⟩
                    ·
                      rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_10 | ⟨uA40_10, phiB40_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_9) (holds_cons (holds_zA40 zA40_10) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_28
                      ·
                        rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_11 | ⟨uA200_11, phiB200_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_9) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_10) (holds_cons (holds_zA200 zA200_11) (holds_nil)))))))))))) l_27
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨3, phiB40_10⟩, ⟨3, phiB200_11⟩⟩) (by decide +kernel)
                    ·
                      rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_10 | ⟨uA25_10, phiB25_10⟩
                      ·
                        rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_11 | ⟨uA50_11, phiB50_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_10 zA2_0 zA10_4 zA50_11) (holds_nil))) l_26
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_9⟩, ⟨1, phiB50_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_9⟩, ⟨0, phiB25_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_9 | ⟨uA20_9, phiB20_9⟩
                    ·
                      rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_10 | ⟨uA40_10, phiB40_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_9) (holds_cons (holds_zA40 zA40_10) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_25
                      ·
                        rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_11 | ⟨uA200_11, phiB200_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_9) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_10) (holds_cons (holds_zA200 zA200_11) (holds_nil)))))))))))) l_24
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨3, phiB40_10⟩, ⟨3, phiB200_11⟩⟩) (by decide +kernel)
                    ·
                      rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_10 | ⟨uA25_10, phiB25_10⟩
                      ·
                        rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_11 | ⟨uA50_11, phiB50_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_10 zA2_0 zA10_4 zA50_11) (holds_nil))) l_23
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_9⟩, ⟨1, phiB50_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_9⟩, ⟨0, phiB25_10⟩⟩) (by decide +kernel)
                ·
                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_uA12 uA12_5) (holds_cons (holds_qA600 hA phiA600_7) (holds_cons (holds_sA12_2_4 hA zA2_0 zA4_0) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_4) (holds_nil))))))) l_22
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_uA12 uA12_5) (holds_cons (holds_pA15 hA) (holds_cons (holds_pA30 hA) (holds_cons (holds_qA300 hA phiA300_6) (holds_cons (holds_sA12_2_4 hA zA2_0 zA4_0) (holds_nil))))))))))) l_21
          ·
            rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_5 | ⟨uA25_5, phiB25_5⟩
            ·
              rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_6 | ⟨uA50_6, phiB50_6⟩
              ·
                rcases split_pairs h.symm (d := 100) (g := 6) (by decide) with zA100_7 | ⟨uA100_7, phiB100_7⟩
                ·
                  rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_8 | ⟨uA200_8, phiB200_8⟩
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA25 zA25_5) (holds_cons (holds_zA50 zA50_6) (holds_cons (holds_zA100 zA100_7) (holds_cons (holds_zA200 zA200_8) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_20
                  ·
                    exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB10_4⟩, ⟨3, phiB200_8⟩⟩) (by decide +kernel)
                ·
                  exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                    (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                        exact ⟨⟨1, phiB10_4⟩, ⟨2, phiB100_7⟩⟩) (by decide +kernel)
              ·
                exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                  (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                      exact ⟨⟨1, phiB10_4⟩, ⟨1, phiB50_6⟩⟩) (by decide +kernel)
            ·
              exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                    exact ⟨⟨1, phiB10_4⟩, ⟨0, phiB25_5⟩⟩) (by decide +kernel)
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA6 zA6_2) (holds_cons (holds_qA200 hA phiA200_3) (holds_cons (holds_sA15_5 hA zA5_1) (holds_nil))))) l_19
      ·
        rcases split_pairs h (d := 600) (g := 1) (by decide) with zB600_3 | ⟨uB600_3, phiA600_3⟩
        ·
          rcases split_pairs h.symm (d := 10) (g := 60) (by decide) with zA10_4 | ⟨uA10_4, phiB10_4⟩
          ·
            rcases split_pairs h.symm (d := 12) (g := 50) (by decide) with zA12_5 | ⟨uA12_5, phiB12_5⟩
            ·
              rcases split_pairs h (d := 100) (g := 6) (by decide) with zB100_6 | ⟨uB100_6, phiA100_6⟩
              ·
                rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_7 | ⟨uA15_7, phiB15_7⟩
                ·
                  rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_8 | ⟨uA20_8, phiB20_8⟩
                  ·
                    rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_9 | ⟨uA40_9, phiB40_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_zA40 zA40_9) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_18
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_9) (holds_cons (holds_zA200 zA200_10) (holds_nil)))))))))))) l_17
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨3, phiB40_9⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_9 | ⟨uA25_9, phiB25_9⟩
                    ·
                      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_10 | ⟨uA50_10, phiB50_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_9 zA2_0 zA10_4 zA50_10) (holds_nil))) l_16
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_8⟩, ⟨1, phiB50_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨2, phiB20_8⟩, ⟨0, phiB25_9⟩⟩) (by decide +kernel)
                ·
                  rcases split_pairs h (d := 300) (g := 2) (by decide) with zB300_8 | ⟨uB300_8, phiA300_8⟩
                  ·
                    rcases split_pairs h (d := 150) (g := 4) (by decide) with zB150_9 | ⟨uB150_9, phiA150_9⟩
                    ·
                      rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_10 | ⟨uA20_10, phiB20_10⟩
                      ·
                        rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_11 | ⟨uA40_11, phiB40_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_zA40 zA40_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_15
                        ·
                          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_12 | ⟨uA200_12, phiB200_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_10) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_11) (holds_cons (holds_zA200 zA200_12) (holds_nil)))))))))))) l_14
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB40_11⟩, ⟨3, phiB200_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_11 | ⟨uA25_11, phiB25_11⟩
                        ·
                          rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_12 | ⟨uA50_12, phiB50_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_11 zA2_0 zA10_4 zA50_12) (holds_nil))) l_13
                          ·
                            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB20_10⟩, ⟨1, phiB50_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB20_10⟩, ⟨0, phiB25_11⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_pA15 hA) (holds_cons (holds_uA15 uA15_7) (holds_cons (holds_pA60 hA) (holds_cons (holds_qA150 hA phiA150_9) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_4) (holds_nil)))))))))))) l_12
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_pA15 hA) (holds_cons (holds_uA15 uA15_7) (holds_cons (holds_pA30 hA) (holds_cons (holds_qA300 hA phiA300_8) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_4) (holds_nil))))))))))) l_11
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_qA100 hA phiA100_6) (holds_cons (holds_sA30_5_2_10 hA zA5_1 zA2_0 zA10_4) (holds_nil))))) l_10
            ·
              rcases split_pairs h (d := 300) (g := 2) (by decide) with zB300_6 | ⟨uB300_6, phiA300_6⟩
              ·
                rcases split_pairs h.symm (d := 15) (g := 40) (by decide) with zA15_7 | ⟨uA15_7, phiB15_7⟩
                ·
                  rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_8 | ⟨uA20_8, phiB20_8⟩
                  ·
                    rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_9 | ⟨uA40_9, phiB40_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_zA40 zA40_9) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_9
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_9) (holds_cons (holds_zA200 zA200_10) (holds_nil)))))))))))) l_8
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨3, phiB40_9⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_9 | ⟨uA25_9, phiB25_9⟩
                    ·
                      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_10 | ⟨uA50_10, phiB50_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_9 zA2_0 zA10_4 zA50_10) (holds_nil))) l_7
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_8⟩, ⟨1, phiB50_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨2, phiB20_8⟩, ⟨0, phiB25_9⟩⟩) (by decide +kernel)
                ·
                  rcases split_pairs h.symm (d := 20) (g := 30) (by decide) with zA20_8 | ⟨uA20_8, phiB20_8⟩
                  ·
                    rcases split_pairs h.symm (d := 40) (g := 15) (by decide) with zA40_9 | ⟨uA40_9, phiB40_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_zA40 zA40_9) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_6
                    ·
                      rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_10 | ⟨uA200_10, phiB200_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA10 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_zA20 zA20_8) (holds_cons (holds_pA30 hA) (holds_cons (holds_uA40 uA40_9) (holds_cons (holds_zA200 zA200_10) (holds_nil)))))))))))) l_5
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨3, phiB40_9⟩, ⟨3, phiB200_10⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_9 | ⟨uA25_9, phiB25_9⟩
                    ·
                      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_10 | ⟨uA50_10, phiB50_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA600_5_25_2_10_50 hA zA5_1 zA25_9 zA2_0 zA10_4 zA50_10) (holds_nil))) l_4
                      ·
                        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB20_8⟩, ⟨1, phiB50_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨2, phiB20_8⟩, ⟨0, phiB25_9⟩⟩) (by decide +kernel)
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA10 zA10_4) (holds_cons (holds_uA12 uA12_5) (holds_cons (holds_pA15 hA) (holds_cons (holds_pA30 hA) (holds_cons (holds_qA300 hA phiA300_6) (holds_cons (holds_sA12_2_4 hA zA2_0 zA4_0) (holds_nil))))))))))) l_3
          ·
            rcases split_pairs h.symm (d := 25) (g := 24) (by decide) with zA25_5 | ⟨uA25_5, phiB25_5⟩
            ·
              rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_6 | ⟨uA50_6, phiB50_6⟩
              ·
                rcases split_pairs h.symm (d := 100) (g := 6) (by decide) with zA100_7 | ⟨uA100_7, phiB100_7⟩
                ·
                  rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_8 | ⟨uA200_8, phiB200_8⟩
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA25 zA25_5) (holds_cons (holds_zA50 zA50_6) (holds_cons (holds_zA100 zA100_7) (holds_cons (holds_zA200 zA200_8) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_2
                  ·
                    exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB10_4⟩, ⟨3, phiB200_8⟩⟩) (by decide +kernel)
                ·
                  exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                    (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                        exact ⟨⟨1, phiB10_4⟩, ⟨2, phiB100_7⟩⟩) (by decide +kernel)
              ·
                exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                  (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                      exact ⟨⟨1, phiB10_4⟩, ⟨1, phiB50_6⟩⟩) (by decide +kernel)
            ·
              exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
                (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                    exact ⟨⟨1, phiB10_4⟩, ⟨0, phiB25_5⟩⟩) (by decide +kernel)
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA5 zA5_1) (holds_cons (holds_pA6 hA) (holds_cons (holds_uA6 uA6_2) (holds_cons (holds_pA12 hA) (holds_cons (holds_pA15 hA) (holds_cons (holds_pA30 hA) (holds_cons (holds_pA60 hA) (holds_cons (holds_qA600 hA phiA600_3) (holds_cons (holds_sA6_2 hA zA2_0) (holds_nil)))))))))))) l_1
    ·
      have zxA25_1 : pairsGcd A 24 = 0 := level_excl h hB (p := 5) (ep := 2) (i := 1) (j := 2) (d := 5) (d2 := 25) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiB5_1
      rcases split_pairs h.symm (d := 50) (g := 12) (by decide) with zA50_2 | ⟨uA50_2, phiB50_2⟩
      ·
        rcases split_pairs h.symm (d := 100) (g := 6) (by decide) with zA100_3 | ⟨uA100_3, phiB100_3⟩
        ·
          rcases split_pairs h.symm (d := 200) (g := 3) (by decide) with zA200_4 | ⟨uA200_4, phiB200_4⟩
          ·
            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA25 zxA25_1) (holds_cons (holds_zA50 zA50_2) (holds_cons (holds_zA100 zA100_3) (holds_cons (holds_zA200 zA200_4) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_0
          ·
            exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
              (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                  exact ⟨⟨0, phiB5_1⟩, ⟨3, phiB200_4⟩⟩) (by decide +kernel)
        ·
          exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
            (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                exact ⟨⟨0, phiB5_1⟩, ⟨2, phiB100_3⟩⟩) (by decide +kernel)
      ·
        exact mod_impossible hB (p := 2) (s := 25) (by decide) (by norm_num) (by norm_num)
          (by rw [show (Nat.divisors 25).erase 1 = ({5, 25} : Finset ℕ) by decide +kernel]
              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
              exact ⟨⟨0, phiB5_1⟩, ⟨1, phiB50_2⟩⟩) (by decide +kernel)

end TilingCanons.SixHundredCert

namespace TilingCanons

open ZMod TilingCanons.SixHundredCert

/-- **15 onsets on 600 pulses.** Every spectral rhythm of 15 onsets on `600 = 2³ · 3 · 5²`
pulses tiles. -/
theorem exists_isTiling_of_card_eq_fifteen_600 {A B : Finset (ZMod 600)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 15) : ∃ C, IsTiling A C := by
  by_contra hno
  have hne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; norm_num)
  have hcl : ∀ i : ℕ, i ∈ Finset.Icc 1 2 →
      ∃ d ∈ ({5 ^ i, 2, 4, 8, 5 ^ i * 2, 5 ^ i * 4, 5 ^ i * 8} : Finset ℕ), 2 ≤ pairsGcd A (600 / d) := by
    intro i hi
    by_contra h0; push Not at h0
    have hz : ∀ d ∈ ({5 ^ i, 2, 4, 8, 5 ^ i * 2, 5 ^ i * 4, 5 ^ i * 8} : Finset ℕ), pairsGcd A (600 / d) = 0 := by
      intro d hd
      have hlt2 := h0 d hd
      have hhd : d ∣ 600 ∧ d ≠ 1 := by
        have hdec : ∀ i ∈ Finset.Icc 1 2, ∀ d ∈ ({5 ^ i, 2, 4, 8, 5 ^ i * 2, 5 ^ i * 4, 5 ^ i * 8} : Finset ℕ), d ∣ 600 ∧ d ≠ 1 := by decide +kernel
        exact hdec i hi d hd
      rcases pairsGcd_eq_zero_or_two_le A hhd.1 hhd.2 with hz0 | hu2
      · exact hz0
      · omega
    refine hno (exists_isTiling_of_pairsGcd_eq_zero hne (S := {5 ^ (3 - i), 2, 4, 8}) ?_ ?_ ?_)
    · intro s hs
      have hi' := Finset.mem_Icc.1 hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(pow_dvd_pow 5 (by lia : 3 - i ≤ 2)).trans (by norm_num), by norm_num⟩, Nat.prime_five.isPrimePow.pow (by lia)⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel, Nat.prime_two.isPrimePow⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel, by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.prime_two.isPrimePow.pow (by norm_num)⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel, by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact Nat.prime_two.isPrimePow.pow (by norm_num)⟩
    · have hi' := Finset.mem_Icc.1 hi
      have h5pow : 5 ^ (3 - i) = 5 ∨ 5 ^ (3 - i) = 25 := by
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;> norm_num
      rw [hA]
      rcases h5pow with h5 | h5 <;> rw [h5] <;> decide +kernel
    · intro g hg hall
      have hdec : ∀ i ∈ Finset.Icc 1 2, ∀ g ∈ (Nat.divisors 600).erase 600,
          (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4,
            p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 600 → p ^ (v + 1) ∈ ({5 ^ (3 - i), 2, 4, 8} : Finset ℕ)) →
          600 / g ∈ ({5 ^ i, 2, 4, 8, 5 ^ i * 2, 5 ^ i * 4, 5 ^ i * 8} : Finset ℕ) := by decide +kernel
      have hm := hdec i hi g hg fun p hp v _ => hall p (by rwa [primeFactors_sixHundred]) v
      have hzg := hz _ hm
      rwa [Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg)) (by norm_num)] at hzg
  exact fifteen_false h hA (h.card_eq.symm.trans hA)
    (by obtain ⟨d, hd, h2⟩ := hcl 1 (by decide); exact ⟨d, by simpa [show ({5, 2, 4, 8, 10, 20, 40} : Finset ℕ) = {2, 4, 5, 8, 10, 20, 40} by decide] using hd, h2⟩)
    (by obtain ⟨d, hd, h2⟩ := hcl 2 (by decide); exact ⟨d, by simpa [show ({25, 2, 4, 8, 50, 100, 200} : Finset ℕ) = {2, 4, 8, 25, 50, 100, 200} by decide] using hd, h2⟩)

/-- **Fuglede's conjecture on 600 pulses.** -/
theorem fugledeOnClock_sixHundred : FugledeOnClock 600 :=
  fugledeOnClock_sixHundred_of_fifteen exists_isTiling_of_card_eq_fifteen_600

end TilingCanons
