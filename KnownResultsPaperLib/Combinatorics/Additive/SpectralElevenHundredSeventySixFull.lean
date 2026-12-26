module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralElevenHundredSeventySix
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSixtyBounds

/-!
# Fuglede's conjecture on 1176 pulses (complete)

Combines the 207 kernel-verified exact integer Farkas certificates (`checkLeafDirect`,
`decide +kernel`, zero `native_decide`) and modular class-count contradictions with the
reduction in `SpectralElevenHundredSeventySix.lean` to prove
`TilingCanons.fugledeOnClock_elevenHundredSeventySix : FugledeOnClock 1176`.

To our knowledge, `1176 = 2³ · 3 · 7²` is outside the cyclic-group families listed in
`notes/problems/fuglede-dim-1.md`. All proofs use only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace TilingCanons.ElevenHundredSeventySixCert

open ZMod Polynomial TilingCanons TilingCanons.Farkas

private def r_eA4 : Row := ⟨false, 90, [(0, 1), (1, 1), (3, 1), (4, 1), (7, 1), (8, 1), (11, 1), (12, 1), (15, 1), (16, 1), (19, 1)]⟩
private def r_eA8 : Row := ⟨false, 36, [(1, 1), (4, 1), (8, 1), (12, 1), (16, 1)]⟩
private def r_fB7_2 : Row := ⟨false, -126, [(27, -1), (35, -1)]⟩
private def r_hC0 : Row := ⟨false, 2, [(0, 1), (2, 1), (4, 1), (5, 1), (7, 1), (10, 1), (13, 1)]⟩
private def r_hC1 : Row := ⟨false, 2, [(0, 1), (2, 1), (5, 1), (12, 1), (15, 1), (18, 1), (20, 1)]⟩
private def r_hTA : Row := ⟨true, 420, [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1)]⟩
private def r_hTB : Row := ⟨true, 420, [(23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 1), (30, 1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1)]⟩
private def r_pA12 : Row := ⟨false, -84, [(0, 4), (1, -2), (2, -4), (3, -2), (4, 4), (6, 2), (7, 4), (8, -2), (10, -4), (11, -2), (12, 4), (14, 2), (15, 4), (16, -2), (18, -4), (19, -2), (21, 2)]⟩
private def r_pA14 : Row := ⟨false, -126, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, -6), (6, 6), (7, 6), (8, 6), (9, -6), (10, 6), (11, 6), (12, -1), (13, -6), (14, 6), (15, -1), (16, -1), (17, -6), (18, -1), (19, -1), (20, 1), (21, -1), (22, 1)]⟩
private def r_pA168 : Row := ⟨false, -1008, [(0, -48), (1, -24), (3, 24), (4, 48), (7, -48), (8, -24), (11, 24), (12, -8), (15, 8), (16, 4), (19, -4)]⟩
private def r_pA196 : Row := ⟨false, -1764, [(0, 84), (1, 84), (2, -84), (3, 84), (4, -14), (6, -84), (7, -14), (8, -14), (10, 14), (11, -14), (14, 14)]⟩
private def r_pA2 : Row := ⟨false, -21, [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, -1), (14, 1), (15, 1), (16, 1), (17, -1), (18, 1), (19, 1), (20, -1), (21, 1), (22, -1)]⟩
private def r_pA21 : Row := ⟨false, -252, [(0, 12), (1, -6), (2, 12), (3, -6), (4, 12), (5, 12), (6, -6), (7, 12), (8, -6), (9, -6), (10, 12), (11, -6), (12, -2), (13, 12), (14, -6), (15, -2), (16, 1), (17, -6), (18, -2), (19, 1), (20, -2), (21, 1), (22, 1)]⟩
private def r_pA24 : Row := ⟨false, -168, [(0, -8), (1, -4), (3, 4), (4, 8), (7, -8), (8, -4), (11, 4), (12, 8), (15, -8), (16, -4), (19, 4)]⟩
private def r_pA28 : Row := ⟨false, -252, [(0, 12), (1, 12), (2, -12), (3, 12), (4, 12), (6, -12), (7, 12), (8, 12), (10, -12), (11, 12), (12, -2), (14, -12), (15, -2), (16, -2), (18, 2), (19, -2), (21, 2)]⟩
private def r_pA3 : Row := ⟨false, -42, [(0, 2), (1, -1), (2, 2), (3, -1), (4, 2), (5, 2), (6, -1), (7, 2), (8, -1), (9, -1), (10, 2), (11, -1), (12, 2), (13, 2), (14, -1), (15, 2), (16, -1), (17, -1), (18, 2), (19, -1), (20, 2), (21, -1), (22, -1)]⟩
private def r_pA392 : Row := ⟨false, -3528, [(0, -168), (1, 168), (3, -168), (4, -28), (7, 28), (8, -28), (11, 28)]⟩
private def r_pA4 : Row := ⟨false, -42, [(0, 2), (1, 2), (2, -2), (3, 2), (4, 2), (6, -2), (7, 2), (8, 2), (10, -2), (11, 2), (12, 2), (14, -2), (15, 2), (16, 2), (18, -2), (19, 2), (21, -2)]⟩
private def r_pA42 : Row := ⟨false, -252, [(0, 12), (1, -6), (2, 12), (3, -6), (4, 12), (5, -12), (6, -6), (7, 12), (8, -6), (9, 6), (10, 12), (11, -6), (12, -2), (13, -12), (14, -6), (15, -2), (16, 1), (17, 6), (18, -2), (19, 1), (20, 2), (21, 1), (22, -1)]⟩
private def r_pA56 : Row := ⟨false, -504, [(0, -24), (1, 24), (3, -24), (4, 24), (7, -24), (8, 24), (11, -24), (12, -4), (15, 4), (16, -4), (19, 4)]⟩
private def r_pA6 : Row := ⟨false, -42, [(0, 2), (1, -1), (2, 2), (3, -1), (4, 2), (5, -2), (6, -1), (7, 2), (8, -1), (9, 1), (10, 2), (11, -1), (12, 2), (13, -2), (14, -1), (15, 2), (16, -1), (17, 1), (18, 2), (19, -1), (20, -2), (21, -1), (22, 1)]⟩
private def r_pA8 : Row := ⟨false, -84, [(0, -4), (1, 4), (3, -4), (4, 4), (7, -4), (8, 4), (11, -4), (12, 4), (15, -4), (16, 4), (19, -4)]⟩
private def r_pA84 : Row := ⟨false, -504, [(0, 24), (1, -12), (2, -24), (3, -12), (4, 24), (6, 12), (7, 24), (8, -12), (10, -24), (11, -12), (12, -4), (14, 12), (15, -4), (16, 2), (18, 4), (19, 2), (21, -2)]⟩
private def r_pA98 : Row := ⟨false, -882, [(0, 42), (1, 42), (2, 42), (3, 42), (4, -7), (5, -42), (6, 42), (7, -7), (8, -7), (9, -42), (10, -7), (11, -7), (13, 7), (14, -7), (17, 7)]⟩
private def r_pB12 : Row := ⟨false, -84, [(23, 4), (24, -2), (25, -4), (26, -2), (27, 4), (29, 2), (30, 4), (31, -2), (33, -4), (34, -2), (35, 4), (37, 2), (38, 4), (39, -2), (41, -4), (42, -2), (44, 2)]⟩
private def r_pB14 : Row := ⟨false, -126, [(23, 6), (24, 6), (25, 6), (26, 6), (27, 6), (28, -6), (29, 6), (30, 6), (31, 6), (32, -6), (33, 6), (34, 6), (35, -1), (36, -6), (37, 6), (38, -1), (39, -1), (40, -6), (41, -1), (42, -1), (43, 1), (44, -1), (45, 1)]⟩
private def r_pB147 : Row := ⟨false, -1764, [(23, 84), (24, -42), (25, 84), (26, -42), (27, -14), (28, 84), (29, -42), (30, -14), (31, 7), (32, -42), (33, -14), (34, 7), (36, -14), (37, 7), (40, 7)]⟩
private def r_pB168 : Row := ⟨false, -1008, [(23, -48), (24, -24), (26, 24), (27, 48), (30, -48), (31, -24), (34, 24), (35, -8), (38, 8), (39, 4), (42, -4)]⟩
private def r_pB196 : Row := ⟨false, -1764, [(23, 84), (24, 84), (25, -84), (26, 84), (27, -14), (29, -84), (30, -14), (31, -14), (33, 14), (34, -14), (37, 14)]⟩
private def r_pB2 : Row := ⟨false, -21, [(23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, -1), (29, 1), (30, 1), (31, 1), (32, -1), (33, 1), (34, 1), (35, 1), (36, -1), (37, 1), (38, 1), (39, 1), (40, -1), (41, 1), (42, 1), (43, -1), (44, 1), (45, -1)]⟩
private def r_pB21 : Row := ⟨false, -252, [(23, 12), (24, -6), (25, 12), (26, -6), (27, 12), (28, 12), (29, -6), (30, 12), (31, -6), (32, -6), (33, 12), (34, -6), (35, -2), (36, 12), (37, -6), (38, -2), (39, 1), (40, -6), (41, -2), (42, 1), (43, -2), (44, 1), (45, 1)]⟩
private def r_pB24 : Row := ⟨false, -168, [(23, -8), (24, -4), (26, 4), (27, 8), (30, -8), (31, -4), (34, 4), (35, 8), (38, -8), (39, -4), (42, 4)]⟩
private def r_pB294 : Row := ⟨false, -1764, [(23, 84), (24, -42), (25, 84), (26, -42), (27, -14), (28, -84), (29, -42), (30, -14), (31, 7), (32, 42), (33, -14), (34, 7), (36, 14), (37, 7), (40, -7)]⟩
private def r_pB4 : Row := ⟨false, -42, [(23, 2), (24, 2), (25, -2), (26, 2), (27, 2), (29, -2), (30, 2), (31, 2), (33, -2), (34, 2), (35, 2), (37, -2), (38, 2), (39, 2), (41, -2), (42, 2), (44, -2)]⟩
private def r_pB42 : Row := ⟨false, -252, [(23, 12), (24, -6), (25, 12), (26, -6), (27, 12), (28, -12), (29, -6), (30, 12), (31, -6), (32, 6), (33, 12), (34, -6), (35, -2), (36, -12), (37, -6), (38, -2), (39, 1), (40, 6), (41, -2), (42, 1), (43, 2), (44, 1), (45, -1)]⟩
private def r_pB56 : Row := ⟨false, -504, [(23, -24), (24, 24), (26, -24), (27, 24), (30, -24), (31, 24), (34, -24), (35, -4), (38, 4), (39, -4), (42, 4)]⟩
private def r_pB8 : Row := ⟨false, -84, [(23, -4), (24, 4), (26, -4), (27, 4), (30, -4), (31, 4), (34, -4), (35, 4), (38, -4), (39, 4), (42, -4)]⟩
private def r_pB84 : Row := ⟨false, -504, [(23, 24), (24, -12), (25, -24), (26, -12), (27, 24), (29, 12), (30, 24), (31, -12), (33, -24), (34, -12), (35, -4), (37, 12), (38, -4), (39, 2), (41, 4), (42, 2), (44, -2)]⟩
private def r_qA1176 : Row := ⟨true, -7056, [(0, -336), (1, -168), (3, 168), (4, -56), (7, 56), (8, 28), (11, -28)]⟩
private def r_qA147 : Row := ⟨true, -1764, [(0, 84), (1, -42), (2, 84), (3, -42), (4, -14), (5, 84), (6, -42), (7, -14), (8, 7), (9, -42), (10, -14), (11, 7), (13, -14), (14, 7), (17, 7)]⟩
private def r_qA196 : Row := ⟨true, -1764, [(0, 84), (1, 84), (2, -84), (3, 84), (4, -14), (6, -84), (7, -14), (8, -14), (10, 14), (11, -14), (14, 14)]⟩
private def r_qA21 : Row := ⟨true, -252, [(0, 12), (1, -6), (2, 12), (3, -6), (4, 12), (5, 12), (6, -6), (7, 12), (8, -6), (9, -6), (10, 12), (11, -6), (12, -2), (13, 12), (14, -6), (15, -2), (16, 1), (17, -6), (18, -2), (19, 1), (20, -2), (21, 1), (22, 1)]⟩
private def r_qA294 : Row := ⟨true, -1764, [(0, 84), (1, -42), (2, 84), (3, -42), (4, -14), (5, -84), (6, -42), (7, -14), (8, 7), (9, 42), (10, -14), (11, 7), (13, 14), (14, 7), (17, -7)]⟩
private def r_qA3 : Row := ⟨true, -42, [(0, 2), (1, -1), (2, 2), (3, -1), (4, 2), (5, 2), (6, -1), (7, 2), (8, -1), (9, -1), (10, 2), (11, -1), (12, 2), (13, 2), (14, -1), (15, 2), (16, -1), (17, -1), (18, 2), (19, -1), (20, 2), (21, -1), (22, -1)]⟩
private def r_qA392 : Row := ⟨true, -3528, [(0, -168), (1, 168), (3, -168), (4, -28), (7, 28), (8, -28), (11, 28)]⟩
private def r_qA49 : Row := ⟨true, -882, [(0, 42), (1, 42), (2, 42), (3, 42), (4, -7), (5, 42), (6, 42), (7, -7), (8, -7), (9, 42), (10, -7), (11, -7), (13, -7), (14, -7), (17, -7)]⟩
private def r_qA588 : Row := ⟨true, -3528, [(0, 168), (1, -84), (2, -168), (3, -84), (4, -28), (6, 84), (7, -28), (8, 14), (10, 28), (11, 14), (14, -14)]⟩
private def r_qA7 : Row := ⟨true, -126, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6), (10, 6), (11, 6), (12, -1), (13, 6), (14, 6), (15, -1), (16, -1), (17, 6), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1)]⟩
private def r_qA98 : Row := ⟨true, -882, [(0, 42), (1, 42), (2, 42), (3, 42), (4, -7), (5, -42), (6, 42), (7, -7), (8, -7), (9, -42), (10, -7), (11, -7), (13, 7), (14, -7), (17, 7)]⟩
private def r_qB12 : Row := ⟨true, -84, [(23, 4), (24, -2), (25, -4), (26, -2), (27, 4), (29, 2), (30, 4), (31, -2), (33, -4), (34, -2), (35, 4), (37, 2), (38, 4), (39, -2), (41, -4), (42, -2), (44, 2)]⟩
private def r_qB14 : Row := ⟨true, -126, [(23, 6), (24, 6), (25, 6), (26, 6), (27, 6), (28, -6), (29, 6), (30, 6), (31, 6), (32, -6), (33, 6), (34, 6), (35, -1), (36, -6), (37, 6), (38, -1), (39, -1), (40, -6), (41, -1), (42, -1), (43, 1), (44, -1), (45, 1)]⟩
private def r_qB21 : Row := ⟨true, -252, [(23, 12), (24, -6), (25, 12), (26, -6), (27, 12), (28, 12), (29, -6), (30, 12), (31, -6), (32, -6), (33, 12), (34, -6), (35, -2), (36, 12), (37, -6), (38, -2), (39, 1), (40, -6), (41, -2), (42, 1), (43, -2), (44, 1), (45, 1)]⟩
private def r_qB28 : Row := ⟨true, -252, [(23, 12), (24, 12), (25, -12), (26, 12), (27, 12), (29, -12), (30, 12), (31, 12), (33, -12), (34, 12), (35, -2), (37, -12), (38, -2), (39, -2), (41, 2), (42, -2), (44, 2)]⟩
private def r_qB3 : Row := ⟨true, -42, [(23, 2), (24, -1), (25, 2), (26, -1), (27, 2), (28, 2), (29, -1), (30, 2), (31, -1), (32, -1), (33, 2), (34, -1), (35, 2), (36, 2), (37, -1), (38, 2), (39, -1), (40, -1), (41, 2), (42, -1), (43, 2), (44, -1), (45, -1)]⟩
private def r_qB6 : Row := ⟨true, -42, [(23, 2), (24, -1), (25, 2), (26, -1), (27, 2), (28, -2), (29, -1), (30, 2), (31, -1), (32, 1), (33, 2), (34, -1), (35, 2), (36, -2), (37, -1), (38, 2), (39, -1), (40, 1), (41, 2), (42, -1), (43, -2), (44, -1), (45, 1)]⟩
private def r_rB3_2 : Row := ⟨false, 204, [(23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (29, 1), (30, 1), (31, 1), (33, 1), (34, 1), (35, 1), (37, 1), (38, 1), (39, 1), (41, 1), (42, 1), (44, 1)]⟩
private def r_rB7_12 : Row := ⟨false, 126, [(23, 1), (27, 1), (30, 1), (35, 1), (38, 1)]⟩
private def r_rB7_6 : Row := ⟨false, 126, [(23, 1), (25, 1), (27, 1), (30, 1), (33, 1), (35, 1), (38, 1), (41, 1)]⟩
private def r_sA1176_7_49_2_14_98 : Row := ⟨false, -231, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1)]⟩
private def r_sA12_2_4 : Row := ⟨false, -42, [(0, -1), (1, -1), (2, -1), (3, -1), (6, -1)]⟩
private def r_sA14_7 : Row := ⟨false, -21, [(0, -1), (4, -1), (7, -1)]⟩
private def r_sA168_7_2_14 : Row := ⟨false, -231, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (13, -1), (14, -1), (17, -1)]⟩
private def r_sA168_7_2_14_4_28 : Row := ⟨false, -105, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (13, -1), (14, -1), (17, -1)]⟩
private def r_sA168_7_3_21 : Row := ⟨false, -147, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (13, -1), (14, -1), (17, -1)]⟩
private def r_sA21_7 : Row := ⟨false, -42, [(1, -1), (4, -1), (8, -1)]⟩
private def r_sA24_2_4_8 : Row := ⟨false, -42, [(0, -1), (1, -1), (2, -1), (3, -1), (5, -1), (6, -1), (9, -1)]⟩
private def r_sA28_7 : Row := ⟨false, -63, [(0, -1), (2, -1), (4, -1), (7, -1), (10, -1)]⟩
private def r_sA28_7_2_14 : Row := ⟨false, -21, [(0, -1), (2, -1), (4, -1), (7, -1), (10, -1)]⟩
private def r_sA42_7 : Row := ⟨false, -105, [(0, -1), (1, -1), (3, -1), (4, -1), (7, -1), (8, -1), (11, -1)]⟩
private def r_sA42_7_2_14 : Row := ⟨false, -42, [(0, -1), (1, -1), (3, -1), (4, -1), (7, -1), (8, -1), (11, -1)]⟩
private def r_sA56_7_2_14 : Row := ⟨false, -63, [(0, -1), (2, -1), (4, -1), (5, -1), (7, -1), (10, -1), (13, -1)]⟩
private def r_sA56_7_4_28 : Row := ⟨false, -63, [(0, -1), (2, -1), (4, -1), (5, -1), (7, -1), (10, -1), (13, -1)]⟩
private def r_sA6_2 : Row := ⟨false, -42, [(0, -1), (1, -1), (3, -1)]⟩
private def r_sA84_7_2_14 : Row := ⟨false, -105, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (6, -1), (7, -1), (8, -1), (10, -1), (11, -1), (14, -1)]⟩
private def r_sA84_7_3_21 : Row := ⟨false, -63, [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (6, -1), (7, -1), (8, -1), (10, -1), (11, -1), (14, -1)]⟩
private def r_sB12_2_4 : Row := ⟨false, -42, [(23, -1), (24, -1), (25, -1), (26, -1), (29, -1)]⟩
private def r_sB24_2_4_8 : Row := ⟨false, -42, [(23, -1), (24, -1), (25, -1), (26, -1), (28, -1), (29, -1), (32, -1)]⟩
private def r_sB294_7_3_21 : Row := ⟨false, -273, [(23, -1), (24, -1), (26, -1), (27, -1), (30, -1), (31, -1), (34, -1), (35, -1), (38, -1), (39, -1), (42, -1)]⟩
private def r_sB56_2_4_8 : Row := ⟨false, -126, [(23, -1), (25, -1), (27, -1), (28, -1), (30, -1), (33, -1), (36, -1)]⟩
private def r_sB588_7_49 : Row := ⟨false, -231, [(23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (29, -1), (30, -1), (31, -1), (33, -1), (34, -1), (35, -1), (37, -1), (38, -1), (39, -1), (41, -1), (42, -1), (44, -1)]⟩
private def r_uA12 : Row := ⟨false, 2, [(6, 1)]⟩
private def r_uA21 : Row := ⟨false, 2, [(8, 1)]⟩
private def r_uA24 : Row := ⟨false, 2, [(9, 1)]⟩
private def r_uA56 : Row := ⟨false, 2, [(13, 1)]⟩
private def r_uA6 : Row := ⟨false, 2, [(3, 1)]⟩
private def r_uB392 : Row := ⟨false, 2, [(43, 1)]⟩
private def r_uB49 : Row := ⟨false, 2, [(35, 1)]⟩
private def r_zA12 : Row := ⟨true, 0, [(6, 1)]⟩
private def r_zA14 : Row := ⟨true, 0, [(7, 1)]⟩
private def r_zA196 : Row := ⟨true, 0, [(18, 1)]⟩
private def r_zA2 : Row := ⟨true, 0, [(0, 1)]⟩
private def r_zA21 : Row := ⟨true, 0, [(8, 1)]⟩
private def r_zA24 : Row := ⟨true, 0, [(9, 1)]⟩
private def r_zA28 : Row := ⟨true, 0, [(10, 1)]⟩
private def r_zA3 : Row := ⟨true, 0, [(1, 1)]⟩
private def r_zA392 : Row := ⟨true, 0, [(20, 1)]⟩
private def r_zA4 : Row := ⟨true, 0, [(2, 1)]⟩
private def r_zA49 : Row := ⟨true, 0, [(12, 1)]⟩
private def r_zA56 : Row := ⟨true, 0, [(13, 1)]⟩
private def r_zA6 : Row := ⟨true, 0, [(3, 1)]⟩
private def r_zA7 : Row := ⟨true, 0, [(4, 1)]⟩
private def r_zA8 : Row := ⟨true, 0, [(5, 1)]⟩
private def r_zA98 : Row := ⟨true, 0, [(15, 1)]⟩
private def r_zB1176 : Row := ⟨true, 0, [(45, 1)]⟩
private def r_zB147 : Row := ⟨true, 0, [(39, 1)]⟩
private def r_zB196 : Row := ⟨true, 0, [(41, 1)]⟩
private def r_zB2 : Row := ⟨true, 0, [(23, 1)]⟩
private def r_zB28 : Row := ⟨true, 0, [(33, 1)]⟩
private def r_zB294 : Row := ⟨true, 0, [(42, 1)]⟩
private def r_zB392 : Row := ⟨true, 0, [(43, 1)]⟩
private def r_zB4 : Row := ⟨true, 0, [(25, 1)]⟩
private def r_zB49 : Row := ⟨true, 0, [(35, 1)]⟩
private def r_zB588 : Row := ⟨true, 0, [(44, 1)]⟩
private def r_zB84 : Row := ⟨true, 0, [(37, 1)]⟩
private def r_zB98 : Row := ⟨true, 0, [(38, 1)]⟩

private theorem l_0 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_1 : checkLeafDirect [(r_zA2, -252), (r_pA3, 1), (r_pA6, 1), (r_uA6, 336), (r_zA7, -112), (r_pA12, 1), (r_pA21, 1), (r_pA42, 1), (r_pA84, 1), (r_qA1176, -1), (r_sA6_2, 140)] = true := by decide +kernel
private theorem l_2 : checkLeafDirect [(r_hTA, -6), (r_qA7, -6), (r_qA147, -1), (r_hC0, 28)] = true := by decide +kernel
private theorem l_3 : checkLeafDirect [(r_hTA, -42), (r_qA21, -7), (r_qA49, -6), (r_qA147, -6), (r_hC1, 28)] = true := by decide +kernel
private theorem l_4 : checkLeafDirect [(r_hTA, -7), (r_qA3, -7), (r_qA49, -1), (r_qA147, -1), (r_hC1, 21)] = true := by decide +kernel
private theorem l_5 : checkLeafDirect [(r_qB3, -1), (r_qB6, -1), (r_qB12, -1), (r_sB294_7_3_21, 4), (r_rB7_12, 12)] = true := by decide +kernel
private theorem l_6 : checkLeafDirect [(r_qA49, -1), (r_zA56, -21), (r_qA147, -1), (r_sA28_7, 21)] = true := by decide +kernel
private theorem l_7 : checkLeafDirect [(r_qA49, -1), (r_qA147, -1), (r_sA56_7_4_28, 21)] = true := by decide +kernel
private theorem l_8 : checkLeafDirect [(r_qB3, -1), (r_qB6, -1), (r_sB588_7_49, 2), (r_rB7_6, 6)] = true := by decide +kernel
private theorem l_9 : checkLeafDirect [(r_hTB, -96), (r_qB3, -61), (r_pB4, 9), (r_qB6, -61), (r_pB8, 19), (r_qB12, -12), (r_qB14, -16), (r_zB147, -168), (r_pB168, 2), (r_rB7_6, 294)] = true := by decide +kernel
private theorem l_10 : checkLeafDirect [(r_pA3, 1), (r_zA4, -126), (r_pA6, 1), (r_zA7, -56), (r_uA12, 168), (r_zA14, -56), (r_pA21, 1), (r_pA42, 1), (r_qA588, -1), (r_sA24_2_4_8, 70)] = true := by decide +kernel
private theorem l_11 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_12 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_13 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_14 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_15 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_16 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_17 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_18 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_19 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_20 : checkLeafDirect [(r_hTA, -7), (r_uA6, 392), (r_zA7, -392), (r_uA12, 392), (r_pA14, 7), (r_zA21, -392), (r_uA24, 392), (r_pA28, 7), (r_qA49, -8), (r_pA56, 7), (r_sA168_7_2_14, 7), (r_eA8, 56)] = true := by decide +kernel
private theorem l_21 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_22 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_23 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_24 : checkLeafDirect [(r_pA4, 1), (r_zA7, -56), (r_pA8, 1), (r_zA8, -84), (r_zA21, -56), (r_zA24, -84), (r_pA28, 1), (r_pA56, 1), (r_qA98, -2)] = true := by decide +kernel
private theorem l_25 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_26 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_27 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_28 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_29 : checkLeafDirect [(r_zA4, -84), (r_zA12, -84), (r_qA196, -1), (r_sA42_7, 14)] = true := by decide +kernel
private theorem l_30 : checkLeafDirect [(r_hTB, -144), (r_qB3, -60), (r_qB6, -60), (r_pB8, 7), (r_qB14, -24), (r_pB24, 7), (r_zB49, -168), (r_zB196, -84), (r_rB7_6, 444)] = true := by decide +kernel
private theorem l_31 : checkLeafDirect [(r_hTB, -1), (r_qB3, -1), (r_uB392, 3), (r_rB7_6, 3)] = true := by decide +kernel
private theorem l_32 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_33 : checkLeafDirect [(r_qB3, -1), (r_qB6, -1), (r_sB588_7_49, 2), (r_rB7_6, 6)] = true := by decide +kernel
private theorem l_34 : checkLeafDirect [(r_pA3, 1), (r_zA4, -196), (r_pA6, 1), (r_pA21, 1), (r_uA21, 98), (r_pA42, 1), (r_qA588, -1), (r_sA42_7_2_14, 70)] = true := by decide +kernel
private theorem l_35 : checkLeafDirect [(r_pA3, 1), (r_zA7, -35), (r_zA8, -98), (r_pA12, 1), (r_zA12, -49), (r_zA14, -35), (r_pA21, 1), (r_uA21, 49), (r_pA84, 1), (r_qA294, -1), (r_sA42_7_2_14, 21)] = true := by decide +kernel
private theorem l_36 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_37 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_38 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_39 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_40 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_41 : checkLeafDirect [(r_pA6, 1), (r_zA7, -35), (r_pA12, 1), (r_zA12, -49), (r_zA14, -35), (r_uA21, 49), (r_zA24, -49), (r_pA42, 1), (r_pA84, 1), (r_qA147, -1), (r_sA42_7_2_14, 21)] = true := by decide +kernel
private theorem l_42 : checkLeafDirect [(r_qB3, -6), (r_qB21, 1), (r_zB147, -7), (r_zB294, -7), (r_uB392, 14), (r_zB588, -7), (r_zB1176, -7)] = true := by decide +kernel
private theorem l_43 : checkLeafDirect [(r_qB3, -6), (r_qB21, 1), (r_uB49, 14), (r_zB147, -7), (r_zB294, -7), (r_zB588, -7), (r_zB1176, -7)] = true := by decide +kernel
private theorem l_44 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_45 : checkLeafDirect [(r_hTB, 588), (r_pB2, 588), (r_qB3, -294), (r_qB6, -294), (r_pB12, 294), (r_qB28, -77), (r_zB49, -1330), (r_zB84, -3528), (r_zB98, -1330), (r_zB147, -1330), (r_pB196, 18), (r_zB294, -1330), (r_zB588, -2198), (r_sB12_2_4, 1764)] = true := by decide +kernel
private theorem l_46 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_47 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_48 : checkLeafDirect [(r_pA3, 1), (r_zA7, -56), (r_zA8, -77), (r_pA12, 1), (r_zA12, -28), (r_zA14, -56), (r_pA21, 1), (r_uA24, 70), (r_pA84, 1), (r_qA294, -1), (r_sA24_2_4_8, 21)] = true := by decide +kernel
private theorem l_49 : checkLeafDirect [(r_pA3, 1), (r_zA4, -126), (r_pA6, 1), (r_zA7, -56), (r_zA14, -56), (r_pA21, 1), (r_uA24, 70), (r_pA42, 1), (r_qA588, -1), (r_sA24_2_4_8, 70)] = true := by decide +kernel
private theorem l_50 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_51 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_52 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_53 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_54 : checkLeafDirect [(r_pA4, 1), (r_zA7, -56), (r_pA8, 1), (r_zA8, -84), (r_zA21, -56), (r_zA24, -84), (r_pA28, 1), (r_pA56, 1), (r_qA98, -2)] = true := by decide +kernel
private theorem l_55 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_56 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_57 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_58 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_59 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_60 : checkLeafDirect [(r_zA2, -168), (r_zA6, -168), (r_qA392, -1), (r_sA21_7, 28)] = true := by decide +kernel
private theorem l_61 : checkLeafDirect [(r_pA3, 1), (r_zA4, -154), (r_pA6, 1), (r_zA6, -56), (r_zA7, -112), (r_uA12, 140), (r_pA21, 1), (r_pA24, 1), (r_pA42, 1), (r_pA168, 1), (r_qA588, -1), (r_sA12_2_4, 42)] = true := by decide +kernel
private theorem l_62 : checkLeafDirect [(r_zA2, -252), (r_pA3, 1), (r_pA6, 1), (r_zA7, -112), (r_pA12, 1), (r_uA12, 140), (r_pA21, 1), (r_pA42, 1), (r_pA84, 1), (r_qA1176, -1), (r_sA12_2_4, 140)] = true := by decide +kernel
private theorem l_63 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_64 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_65 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_66 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_67 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_68 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_69 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_70 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_71 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_72 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_73 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_74 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_75 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_76 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_77 : checkLeafDirect [(r_pA4, 1), (r_zA7, -56), (r_pA8, 1), (r_zA8, -84), (r_zA21, -56), (r_zA24, -84), (r_pA28, 1), (r_pA56, 1), (r_qA98, -2)] = true := by decide +kernel
private theorem l_78 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_79 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_80 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_81 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_82 : checkLeafDirect [(r_zA4, -84), (r_zA12, -84), (r_qA196, -1), (r_sA42_7, 14)] = true := by decide +kernel
private theorem l_83 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_84 : checkLeafDirect [(r_zA2, -308), (r_uA21, 196), (r_qA1176, -1), (r_sA21_7, 140), (r_sA42_7_2_14, 28)] = true := by decide +kernel
private theorem l_85 : checkLeafDirect [(r_pA3, 1), (r_zA4, -196), (r_pA6, 1), (r_zA6, -70), (r_zA14, -56), (r_pA21, 1), (r_uA21, 98), (r_pA42, 1), (r_qA588, -1), (r_sA21_7, 70)] = true := by decide +kernel
private theorem l_86 : checkLeafDirect [(r_pA3, 1), (r_zA6, -21), (r_zA7, -35), (r_zA8, -98), (r_pA12, 1), (r_zA12, -49), (r_zA14, -56), (r_pA21, 1), (r_uA21, 49), (r_pA84, 1), (r_qA294, -1), (r_sA21_7, 21)] = true := by decide +kernel
private theorem l_87 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_88 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_89 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_90 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_91 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_92 : checkLeafDirect [(r_pA6, 1), (r_zA6, -21), (r_zA7, -35), (r_pA12, 1), (r_zA12, -49), (r_zA14, -56), (r_uA21, 49), (r_zA24, -49), (r_pA42, 1), (r_pA84, 1), (r_qA147, -1), (r_sA21_7, 21)] = true := by decide +kernel
private theorem l_93 : checkLeafDirect [(r_qB3, -6), (r_qB21, 1), (r_uB49, 14), (r_zB147, -7), (r_zB294, -7), (r_zB588, -7), (r_zB1176, -7)] = true := by decide +kernel
private theorem l_94 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_95 : checkLeafDirect [(r_hTB, 273), (r_pB2, 315), (r_zB2, -882), (r_qB3, -168), (r_zB4, -882), (r_pB12, 147), (r_qB28, -49), (r_zB49, -938), (r_zB84, -1764), (r_zB98, -938), (r_zB147, -560), (r_pB294, 18), (r_zB294, -560), (r_zB588, -952), (r_zB1176, -126), (r_sB24_2_4_8, 882)] = true := by decide +kernel
private theorem l_96 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_97 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_98 : checkLeafDirect [(r_pA3, 1), (r_zA7, -56), (r_zA8, -77), (r_pA12, 1), (r_zA12, -28), (r_zA14, -56), (r_pA21, 1), (r_uA24, 70), (r_pA84, 1), (r_qA294, -1), (r_sA24_2_4_8, 21)] = true := by decide +kernel
private theorem l_99 : checkLeafDirect [(r_zA2, -168), (r_zA7, -28), (r_uA24, 140), (r_qA1176, -1), (r_sA24_2_4_8, 140), (r_sA42_7_2_14, 28)] = true := by decide +kernel
private theorem l_100 : checkLeafDirect [(r_pA3, 1), (r_zA4, -126), (r_pA6, 1), (r_zA7, -56), (r_zA14, -56), (r_pA21, 1), (r_uA24, 70), (r_pA42, 1), (r_qA588, -1), (r_sA24_2_4_8, 70)] = true := by decide +kernel
private theorem l_101 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_102 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_103 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_104 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_105 : checkLeafDirect [(r_pA4, 1), (r_zA7, -56), (r_pA8, 1), (r_zA8, -84), (r_zA21, -56), (r_zA24, -84), (r_pA28, 1), (r_pA56, 1), (r_qA98, -2)] = true := by decide +kernel
private theorem l_106 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_107 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_108 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_109 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_110 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_111 : checkLeafDirect [(r_zA2, -308), (r_zA3, -196), (r_zA7, -84), (r_pA8, 1), (r_pA56, 1), (r_qA1176, -1)] = true := by decide +kernel
private theorem l_112 : checkLeafDirect [(r_pA3, 14), (r_zA3, -1960), (r_zA4, -2744), (r_pA6, 14), (r_zA7, -784), (r_pA8, 17), (r_pA21, 14), (r_pA42, 14), (r_pA56, 17), (r_pA392, 3), (r_qA588, -14), (r_sA14_7, 392)] = true := by decide +kernel
private theorem l_113 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_114 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_115 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_116 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_117 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_118 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_119 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_120 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_121 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_122 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_123 : checkLeafDirect [(r_uA6, 49), (r_uA12, 49), (r_qA49, -1), (r_sA168_7_3_21, 7)] = true := by decide +kernel
private theorem l_124 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_125 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_126 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_127 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_3_21, 7)] = true := by decide +kernel
private theorem l_128 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_129 : checkLeafDirect [(r_zB2, -8036), (r_zB4, -4116), (r_qB12, 616), (r_qB28, -182), (r_zB49, -3696), (r_zB84, -4998), (r_zB98, -3696), (r_pB147, 31), (r_pB196, 20), (r_pB294, 31), (r_zB588, -1736), (r_rB3_2, 868)] = true := by decide +kernel
private theorem l_130 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_131 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_132 : checkLeafDirect [(r_zA4, -84), (r_zA12, -84), (r_qA196, -1), (r_sA42_7, 14)] = true := by decide +kernel
private theorem l_133 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_134 : checkLeafDirect [(r_pA3, 4), (r_zA3, -168), (r_zA7, -308), (r_pA8, 3), (r_zA8, -392), (r_pA12, 4), (r_zA12, -196), (r_zA14, -140), (r_pA21, 4), (r_pA56, 3), (r_pA84, 4), (r_qA294, -4)] = true := by decide +kernel
private theorem l_135 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_136 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_137 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_138 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_139 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_140 : checkLeafDirect [(r_zA3, -168), (r_pA6, 4), (r_zA7, -308), (r_pA8, 3), (r_pA12, 4), (r_zA12, -196), (r_zA14, -140), (r_zA24, -196), (r_pA42, 4), (r_pA56, 3), (r_pA84, 4), (r_qA147, -4)] = true := by decide +kernel
private theorem l_141 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_142 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_143 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_144 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_145 : checkLeafDirect [(r_uA6, 49), (r_uA24, 49), (r_qA49, -1), (r_sA168_7_3_21, 7)] = true := by decide +kernel
private theorem l_146 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_147 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_148 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_149 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_3_21, 7)] = true := by decide +kernel
private theorem l_150 : checkLeafDirect [(r_zA3, -168), (r_pA6, 4), (r_zA7, -308), (r_pA8, 3), (r_pA12, 4), (r_zA12, -196), (r_zA14, -140), (r_zA24, -196), (r_pA42, 4), (r_pA56, 3), (r_pA84, 4), (r_qA147, -4)] = true := by decide +kernel
private theorem l_151 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_152 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_153 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_154 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_155 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_156 : checkLeafDirect [(r_zA2, -308), (r_zA3, -196), (r_zA7, -84), (r_pA8, 1), (r_pA56, 1), (r_qA1176, -1)] = true := by decide +kernel
private theorem l_157 : checkLeafDirect [(r_zA2, -168), (r_zA6, -168), (r_qA392, -1), (r_sA21_7, 28)] = true := by decide +kernel
private theorem l_158 : checkLeafDirect [(r_zA3, -196), (r_pA4, 2), (r_zA4, -308), (r_zA6, -196), (r_zA7, -168), (r_pA8, 1), (r_pA24, 1), (r_pA28, 2), (r_pA56, 1), (r_pA168, 1), (r_qA588, -2)] = true := by decide +kernel
private theorem l_159 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_160 : checkLeafDirect [(r_pA3, 14), (r_zA3, -980), (r_pA4, 17), (r_zA6, -980), (r_zA7, -392), (r_zA8, -1372), (r_zA14, -392), (r_pA21, 14), (r_pA28, 17), (r_pA196, 3), (r_qA294, -14), (r_sA28_7_2_14, 196)] = true := by decide +kernel
private theorem l_161 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_162 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_163 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_164 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_165 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_166 : checkLeafDirect [(r_zA3, -980), (r_pA4, 17), (r_pA6, 14), (r_zA6, -980), (r_zA7, -392), (r_zA14, -392), (r_zA24, -686), (r_pA28, 17), (r_pA42, 14), (r_qA147, -14), (r_pA196, 3), (r_sA28_7_2_14, 196)] = true := by decide +kernel
private theorem l_167 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_168 : checkLeafDirect [(r_hTB, 24), (r_pB4, 40), (r_zB4, -336), (r_qB12, -26), (r_pB14, 4), (r_qB21, 5), (r_qB28, -12), (r_zB28, -336), (r_pB42, 5), (r_zB147, -186), (r_zB294, -186), (r_zB392, -28), (r_zB1176, -28)] = true := by decide +kernel
private theorem l_169 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_170 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_171 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_172 : checkLeafDirect [(r_uA12, 49), (r_uA24, 49), (r_qA49, -1), (r_sA168_7_3_21, 7)] = true := by decide +kernel
private theorem l_173 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_174 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_175 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_176 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_3_21, 7)] = true := by decide +kernel
private theorem l_177 : checkLeafDirect [(r_zA3, -784), (r_pA4, 22), (r_pA6, 14), (r_zA6, -784), (r_zA7, -588), (r_zA14, -588), (r_zA24, -686), (r_pA28, 22), (r_pA42, 14), (r_qA147, -14), (r_pA196, 1), (r_sA84_7_3_21, 98)] = true := by decide +kernel
private theorem l_178 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_179 : checkLeafDirect [(r_hTB, 24), (r_pB4, 40), (r_zB4, -336), (r_qB12, -26), (r_pB14, 4), (r_pB21, 5), (r_qB28, -12), (r_zB28, -336), (r_pB42, 5), (r_zB147, -186), (r_zB294, -186), (r_zB392, -28), (r_zB1176, -28)] = true := by decide +kernel
private theorem l_180 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_181 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_182 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_183 : checkLeafDirect [(r_zA4, -84), (r_zA12, -84), (r_qA196, -1), (r_sA42_7, 14)] = true := by decide +kernel
private theorem l_184 : checkLeafDirect [(r_pA2, 1), (r_zA3, -49), (r_zA6, -49), (r_zA8, -77), (r_zA12, -49), (r_pA14, 1), (r_qA294, -1), (r_sA28_7, 21)] = true := by decide +kernel
private theorem l_185 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA8, -1), (r_zA49, -1), (r_zA98, -1), (r_zA196, -1), (r_zA392, -1), (r_hC1, 1)] = true := by decide +kernel
private theorem l_186 : checkLeafDirect [(r_hTA, -7), (r_pA2, 29), (r_zA3, -1764), (r_zA6, -1764), (r_zA7, -588), (r_pA12, 7), (r_zA12, -1764), (r_pA14, 36), (r_zA14, -588), (r_pA28, 7), (r_pA84, 7), (r_pA98, 15), (r_qA147, -21), (r_sA56_7_2_14, 147), (r_eA4, 28)] = true := by decide +kernel
private theorem l_187 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_188 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_189 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_190 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_191 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_2_14, 7)] = true := by decide +kernel
private theorem l_192 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_193 : checkLeafDirect [(r_hTB, 4932), (r_zB2, -58212), (r_zB4, -19404), (r_pB14, 1386), (r_qB21, -564), (r_qB28, -821), (r_pB56, 26), (r_pB84, 565), (r_zB84, -38808), (r_zB98, -4368), (r_pB147, 198), (r_zB147, -5754), (r_pB168, 26), (r_pB196, 198), (r_zB196, -5292), (r_pB294, 198), (r_zB294, -5754), (r_zB392, -7446), (r_zB588, -210), (r_zB1176, -5754), (r_fB7_2, 3744)] = true := by decide +kernel
private theorem l_194 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_195 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_196 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_197 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_198 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_199 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_200 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel
private theorem l_201 : checkLeafDirect [(r_zA8, -42), (r_zA24, -42), (r_qA98, -1), (r_sA84_7_3_21, 7)] = true := by decide +kernel
private theorem l_202 : checkLeafDirect [(r_hTA, 1), (r_sA1176_7_49_2_14_98, 1)] = true := by decide +kernel
private theorem l_203 : checkLeafDirect [(r_hTB, 34020), (r_zB2, -381024), (r_zB4, -381024), (r_pB14, 5670), (r_qB28, -5117), (r_pB56, 175), (r_pB84, 2821), (r_zB84, -190512), (r_zB98, -29400), (r_pB147, 1944), (r_zB147, -44226), (r_pB168, 175), (r_zB196, -29400), (r_pB294, 1944), (r_zB294, -44226), (r_zB392, -39690), (r_zB588, -12474), (r_zB1176, -39690), (r_fB7_2, 25200), (r_sB56_2_4_8, 7308)] = true := by decide +kernel
private theorem l_204 : checkLeafDirect [(r_qA49, -1), (r_sA168_7_2_14_4_28, 7)] = true := by decide +kernel
private theorem l_205 : checkLeafDirect [(r_hTA, 1), (r_zA2, -21), (r_pA3, 1), (r_zA4, -21), (r_zA7, -21), (r_pA14, 1), (r_zA14, -21), (r_zA28, -21), (r_pA42, 1), (r_uA56, 15), (r_zA392, -6)] = true := by decide +kernel
private theorem l_206 : checkLeafDirect [(r_zA2, -1), (r_zA4, -1), (r_zA7, -1), (r_zA8, -1), (r_zA14, -1), (r_zA28, -1), (r_zA56, -1), (r_hC0, 1)] = true := by decide +kernel

private noncomputable def vec (A B : Finset (ZMod 1176)) : ℕ → ℝ
  | 0 => (pairsGcd A 588 : ℝ)
  | 1 => (pairsGcd A 392 : ℝ)
  | 2 => (pairsGcd A 294 : ℝ)
  | 3 => (pairsGcd A 196 : ℝ)
  | 4 => (pairsGcd A 168 : ℝ)
  | 5 => (pairsGcd A 147 : ℝ)
  | 6 => (pairsGcd A 98 : ℝ)
  | 7 => (pairsGcd A 84 : ℝ)
  | 8 => (pairsGcd A 56 : ℝ)
  | 9 => (pairsGcd A 49 : ℝ)
  | 10 => (pairsGcd A 42 : ℝ)
  | 11 => (pairsGcd A 28 : ℝ)
  | 12 => (pairsGcd A 24 : ℝ)
  | 13 => (pairsGcd A 21 : ℝ)
  | 14 => (pairsGcd A 14 : ℝ)
  | 15 => (pairsGcd A 12 : ℝ)
  | 16 => (pairsGcd A 8 : ℝ)
  | 17 => (pairsGcd A 7 : ℝ)
  | 18 => (pairsGcd A 6 : ℝ)
  | 19 => (pairsGcd A 4 : ℝ)
  | 20 => (pairsGcd A 3 : ℝ)
  | 21 => (pairsGcd A 2 : ℝ)
  | 22 => (pairsGcd A 1 : ℝ)
  | 23 => (pairsGcd B 588 : ℝ)
  | 24 => (pairsGcd B 392 : ℝ)
  | 25 => (pairsGcd B 294 : ℝ)
  | 26 => (pairsGcd B 196 : ℝ)
  | 27 => (pairsGcd B 168 : ℝ)
  | 28 => (pairsGcd B 147 : ℝ)
  | 29 => (pairsGcd B 98 : ℝ)
  | 30 => (pairsGcd B 84 : ℝ)
  | 31 => (pairsGcd B 56 : ℝ)
  | 32 => (pairsGcd B 49 : ℝ)
  | 33 => (pairsGcd B 42 : ℝ)
  | 34 => (pairsGcd B 28 : ℝ)
  | 35 => (pairsGcd B 24 : ℝ)
  | 36 => (pairsGcd B 21 : ℝ)
  | 37 => (pairsGcd B 14 : ℝ)
  | 38 => (pairsGcd B 12 : ℝ)
  | 39 => (pairsGcd B 8 : ℝ)
  | 40 => (pairsGcd B 7 : ℝ)
  | 41 => (pairsGcd B 6 : ℝ)
  | 42 => (pairsGcd B 4 : ℝ)
  | 43 => (pairsGcd B 3 : ℝ)
  | 44 => (pairsGcd B 2 : ℝ)
  | 45 => (pairsGcd B 1 : ℝ)
  | _ => 0

private theorem vec_nonneg (A B : Finset (ZMod 1176)) (j : ℕ) : 0 ≤ vec A B j := by
  unfold vec; split <;> positivity

private lemma pairsDvd_1176 (C : Finset (ZMod 1176)) {e : ℕ} (he : e ∣ 1176) :
    (pairsDvd C e : ℝ) = ∑ g ∈ Nat.divisors 1176 with e ∣ g, (pairsGcd C g : ℝ) := by
  exact_mod_cast pairsDvd_eq_sum he C

private lemma pairsGcd_self_1176 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self C).trans hC

private lemma sum_pairs_1176 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 147 : ℝ) + (pairsGcd C 98 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 49 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 28 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 21 : ℝ) + (pairsGcd C 14 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 7 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 3 : ℝ) + (pairsGcd C 2 : ℝ) + (pairsGcd C 1 : ℝ) = 420 := by
  have h1 := pairsDvd_1176 C (one_dvd 1176)
  rw [pairsDvd_one, hC] at h1
  have hdiv : (Nat.divisors 1176).filter (1 ∣ ·) = {1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 24, 21, 14, 12, 8, 7, 6, 4, 3, 2, 1} := by decide +kernel
  rw [hdiv] at h1
  norm_num [Finset.sum_insert, Finset.sum_singleton] at h1
  have hs := pairsGcd_self_1176 hC
  linarith only [h1, hs]

private lemma power_1176_eq {C : Finset (ZMod 1176)} {e : ℕ} (he : e ∣ 1176) :
    ∑ d ∈ e.divisors, power C d = (e : ℝ) * (pairsDvd C e : ℝ) := sum_power he C

private lemma eq_e1 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 = 1 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 147 : ℝ) + (pairsGcd C 98 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 49 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 28 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 21 : ℝ) + (pairsGcd C 14 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 7 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 3 : ℝ) + (pairsGcd C 2 : ℝ) + (pairsGcd C 1 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 1 ∣ 1176 by norm_num)
  rw [show Nat.divisors 1 = ({1} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 1 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (1 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 24, 21, 14, 12, 8, 7, 6, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e2 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 = 2 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 98 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 28 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 14 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 2 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 2 ∣ 1176 by norm_num)
  rw [show Nat.divisors 2 = ({1, 2} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 2 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (2 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 98, 84, 56, 42, 28, 24, 14, 12, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e3 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 3 = 3 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 147 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 21 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 3 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 3 ∣ 1176 by norm_num)
  rw [show Nat.divisors 3 = ({1, 3} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 3 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (3 ∣ ·) = ({1176, 588, 294, 168, 147, 84, 42, 24, 21, 12, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e4 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 4 = 4 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 28 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 4 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 4 ∣ 1176 by norm_num)
  rw [show Nat.divisors 4 = ({1, 2, 4} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 4 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (4 ∣ ·) = ({1176, 588, 392, 196, 168, 84, 56, 28, 24, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e6 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 6 = 6 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 6 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 6 ∣ 1176 by norm_num)
  rw [show Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 6 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (6 ∣ ·) = ({1176, 588, 294, 168, 84, 42, 24, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e7 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 7 = 7 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 147 : ℝ) + (pairsGcd C 98 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 49 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 28 : ℝ) + (pairsGcd C 21 : ℝ) + (pairsGcd C 14 : ℝ) + (pairsGcd C 7 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 7 ∣ 1176 by norm_num)
  rw [show Nat.divisors 7 = ({1, 7} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 7 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (7 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 21, 14, 7} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e8 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 4 + power C 8 = 8 * (21 + (pairsGcd C 392 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 8 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 8 ∣ 1176 by norm_num)
  rw [show Nat.divisors 8 = ({1, 2, 4, 8} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 8 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (8 ∣ ·) = ({1176, 392, 168, 56, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e12 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 12 = 12 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 12 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 12 ∣ 1176 by norm_num)
  rw [show Nat.divisors 12 = ({1, 2, 3, 4, 6, 12} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 12 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (12 ∣ ·) = ({1176, 588, 168, 84, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e14 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 7 + power C 14 = 14 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 98 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 28 : ℝ) + (pairsGcd C 14 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 14 ∣ 1176 by norm_num)
  rw [show Nat.divisors 14 = ({1, 2, 7, 14} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 14 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (14 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 98, 84, 56, 42, 28, 14} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e21 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 3 + power C 7 + power C 21 = 21 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 147 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 42 : ℝ) + (pairsGcd C 21 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 21 ∣ 1176 by norm_num)
  rw [show Nat.divisors 21 = ({1, 3, 7, 21} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 21 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (21 ∣ ·) = ({1176, 588, 294, 168, 147, 84, 42, 21} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e24 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 8 + power C 12 + power C 24 = 24 * (21 + (pairsGcd C 168 : ℝ) + (pairsGcd C 24 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 24 ∣ 1176 by norm_num)
  rw [show Nat.divisors 24 = ({1, 2, 3, 4, 6, 8, 12, 24} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 24 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (24 ∣ ·) = ({1176, 168, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e28 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 4 + power C 7 + power C 14 + power C 28 = 28 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 56 : ℝ) + (pairsGcd C 28 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 28 ∣ 1176 by norm_num)
  rw [show Nat.divisors 28 = ({1, 2, 4, 7, 14, 28} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 28 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (28 ∣ ·) = ({1176, 588, 392, 196, 168, 84, 56, 28} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e42 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 6 + power C 7 + power C 14 + power C 21 + power C 42 = 42 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 84 : ℝ) + (pairsGcd C 42 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 42 ∣ 1176 by norm_num)
  rw [show Nat.divisors 42 = ({1, 2, 3, 6, 7, 14, 21, 42} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 42 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (42 ∣ ·) = ({1176, 588, 294, 168, 84, 42} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e49 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 7 + power C 49 = 49 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 147 : ℝ) + (pairsGcd C 98 : ℝ) + (pairsGcd C 49 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 49 ∣ 1176 by norm_num)
  rw [show Nat.divisors 49 = ({1, 7, 49} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 49 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (49 ∣ ·) = ({1176, 588, 392, 294, 196, 147, 98, 49} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e56 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 4 + power C 7 + power C 8 + power C 14 + power C 28 + power C 56 = 56 * (21 + (pairsGcd C 392 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 56 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 56 ∣ 1176 by norm_num)
  rw [show Nat.divisors 56 = ({1, 2, 4, 7, 8, 14, 28, 56} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 56 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (56 ∣ ·) = ({1176, 392, 168, 56} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e84 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 7 + power C 12 + power C 14 + power C 21 + power C 28 + power C 42 + power C 84 = 84 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 168 : ℝ) + (pairsGcd C 84 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 84 ∣ 1176 by norm_num)
  rw [show Nat.divisors 84 = ({1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 84 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (84 ∣ ·) = ({1176, 588, 168, 84} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e98 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 7 + power C 14 + power C 49 + power C 98 = 98 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 196 : ℝ) + (pairsGcd C 98 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 98 ∣ 1176 by norm_num)
  rw [show Nat.divisors 98 = ({1, 2, 7, 14, 49, 98} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 98 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (98 ∣ ·) = ({1176, 588, 392, 294, 196, 98} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e147 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 3 + power C 7 + power C 21 + power C 49 + power C 147 = 147 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 294 : ℝ) + (pairsGcd C 147 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 147 ∣ 1176 by norm_num)
  rw [show Nat.divisors 147 = ({1, 3, 7, 21, 49, 147} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 147 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (147 ∣ ·) = ({1176, 588, 294, 147} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e168 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 7 + power C 8 + power C 12 + power C 14 + power C 21 + power C 24 + power C 28 + power C 42 + power C 56 + power C 84 + power C 168 = 168 * (21 + (pairsGcd C 168 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 168 ∣ 1176 by norm_num)
  rw [show Nat.divisors 168 = ({1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 168 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (168 ∣ ·) = ({1176, 168} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e196 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 4 + power C 7 + power C 14 + power C 28 + power C 49 + power C 98 + power C 196 = 196 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 392 : ℝ) + (pairsGcd C 196 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 196 ∣ 1176 by norm_num)
  rw [show Nat.divisors 196 = ({1, 2, 4, 7, 14, 28, 49, 98, 196} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 196 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (196 ∣ ·) = ({1176, 588, 392, 196} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e294 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 6 + power C 7 + power C 14 + power C 21 + power C 42 + power C 49 + power C 98 + power C 147 + power C 294 = 294 * (21 + (pairsGcd C 588 : ℝ) + (pairsGcd C 294 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 294 ∣ 1176 by norm_num)
  rw [show Nat.divisors 294 = ({1, 2, 3, 6, 7, 14, 21, 42, 49, 98, 147, 294} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 294 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (294 ∣ ·) = ({1176, 588, 294} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e392 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 4 + power C 7 + power C 8 + power C 14 + power C 28 + power C 49 + power C 56 + power C 98 + power C 196 + power C 392 = 392 * (21 + (pairsGcd C 392 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 392 ∣ 1176 by norm_num)
  rw [show Nat.divisors 392 = ({1, 2, 4, 7, 8, 14, 28, 49, 56, 98, 196, 392} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 392 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (392 ∣ ·) = ({1176, 392} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e588 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 7 + power C 12 + power C 14 + power C 21 + power C 28 + power C 42 + power C 49 + power C 84 + power C 98 + power C 147 + power C 196 + power C 294 + power C 588 = 588 * (21 + (pairsGcd C 588 : ℝ)) := by
  have hp := power_1176_eq (C := C) (show 588 ∣ 1176 by norm_num)
  rw [show Nat.divisors 588 = ({1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 49, 84, 98, 147, 196, 294, 588} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 588 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (588 ∣ ·) = ({1176, 588} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e1176 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 7 + power C 8 + power C 12 + power C 14 + power C 21 + power C 24 + power C 28 + power C 42 + power C 49 + power C 56 + power C 84 + power C 98 + power C 147 + power C 168 + power C 196 + power C 294 + power C 392 + power C 588 + power C 1176 = 1176 * (21) := by
  have hp := power_1176_eq (C := C) (show 1176 ∣ 1176 by norm_num)
  rw [show Nat.divisors 1176 = ({1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 49, 56, 84, 98, 147, 168, 196, 294, 392, 588, 1176} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_1176 C (show 1176 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (1176 ∣ ·) = ({1176} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 1176 = 21 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 1176 : ℝ) = 21 := by exact_mod_cast hs
  rw [hs] at hd; have hdR : (pairsDvd C 1176 : ℝ) = 21 := by exact_mod_cast hd
  linarith only [hp, hdR]

private lemma power_form_2 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 2 = 21 + (1 : ℝ) * (pairsGcd C 588 : ℝ) + (1 : ℝ) * (pairsGcd C 392 : ℝ) + (1 : ℝ) * (pairsGcd C 294 : ℝ) + (1 : ℝ) * (pairsGcd C 196 : ℝ) + (1 : ℝ) * (pairsGcd C 168 : ℝ) + (-1 : ℝ) * (pairsGcd C 147 : ℝ) + (1 : ℝ) * (pairsGcd C 98 : ℝ) + (1 : ℝ) * (pairsGcd C 84 : ℝ) + (1 : ℝ) * (pairsGcd C 56 : ℝ) + (-1 : ℝ) * (pairsGcd C 49 : ℝ) + (1 : ℝ) * (pairsGcd C 42 : ℝ) + (1 : ℝ) * (pairsGcd C 28 : ℝ) + (1 : ℝ) * (pairsGcd C 24 : ℝ) + (-1 : ℝ) * (pairsGcd C 21 : ℝ) + (1 : ℝ) * (pairsGcd C 14 : ℝ) + (1 : ℝ) * (pairsGcd C 12 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (-1 : ℝ) * (pairsGcd C 7 : ℝ) + (1 : ℝ) * (pairsGcd C 6 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (-1 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e2 hC)
private lemma power_form_3 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 3 = 42 + (2 : ℝ) * (pairsGcd C 588 : ℝ) + (-1 : ℝ) * (pairsGcd C 392 : ℝ) + (2 : ℝ) * (pairsGcd C 294 : ℝ) + (-1 : ℝ) * (pairsGcd C 196 : ℝ) + (2 : ℝ) * (pairsGcd C 168 : ℝ) + (2 : ℝ) * (pairsGcd C 147 : ℝ) + (-1 : ℝ) * (pairsGcd C 98 : ℝ) + (2 : ℝ) * (pairsGcd C 84 : ℝ) + (-1 : ℝ) * (pairsGcd C 56 : ℝ) + (-1 : ℝ) * (pairsGcd C 49 : ℝ) + (2 : ℝ) * (pairsGcd C 42 : ℝ) + (-1 : ℝ) * (pairsGcd C 28 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (2 : ℝ) * (pairsGcd C 21 : ℝ) + (-1 : ℝ) * (pairsGcd C 14 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (-1 : ℝ) * (pairsGcd C 7 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e3 hC)
private lemma power_form_4 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 4 = 42 + (2 : ℝ) * (pairsGcd C 588 : ℝ) + (2 : ℝ) * (pairsGcd C 392 : ℝ) + (-2 : ℝ) * (pairsGcd C 294 : ℝ) + (2 : ℝ) * (pairsGcd C 196 : ℝ) + (2 : ℝ) * (pairsGcd C 168 : ℝ) + (-2 : ℝ) * (pairsGcd C 98 : ℝ) + (2 : ℝ) * (pairsGcd C 84 : ℝ) + (2 : ℝ) * (pairsGcd C 56 : ℝ) + (-2 : ℝ) * (pairsGcd C 42 : ℝ) + (2 : ℝ) * (pairsGcd C 28 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (-2 : ℝ) * (pairsGcd C 14 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (2 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (2 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination - (eq_e2 hC) + (eq_e4 hC)
private lemma power_form_6 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 6 = 42 + (2 : ℝ) * (pairsGcd C 588 : ℝ) + (-1 : ℝ) * (pairsGcd C 392 : ℝ) + (2 : ℝ) * (pairsGcd C 294 : ℝ) + (-1 : ℝ) * (pairsGcd C 196 : ℝ) + (2 : ℝ) * (pairsGcd C 168 : ℝ) + (-2 : ℝ) * (pairsGcd C 147 : ℝ) + (-1 : ℝ) * (pairsGcd C 98 : ℝ) + (2 : ℝ) * (pairsGcd C 84 : ℝ) + (-1 : ℝ) * (pairsGcd C 56 : ℝ) + (1 : ℝ) * (pairsGcd C 49 : ℝ) + (2 : ℝ) * (pairsGcd C 42 : ℝ) + (-1 : ℝ) * (pairsGcd C 28 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (-2 : ℝ) * (pairsGcd C 21 : ℝ) + (-1 : ℝ) * (pairsGcd C 14 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (1 : ℝ) * (pairsGcd C 7 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e2 hC) - (eq_e3 hC) + (eq_e6 hC)
private lemma power_form_7 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 7 = 126 + (6 : ℝ) * (pairsGcd C 588 : ℝ) + (6 : ℝ) * (pairsGcd C 392 : ℝ) + (6 : ℝ) * (pairsGcd C 294 : ℝ) + (6 : ℝ) * (pairsGcd C 196 : ℝ) + (6 : ℝ) * (pairsGcd C 168 : ℝ) + (6 : ℝ) * (pairsGcd C 147 : ℝ) + (6 : ℝ) * (pairsGcd C 98 : ℝ) + (6 : ℝ) * (pairsGcd C 84 : ℝ) + (6 : ℝ) * (pairsGcd C 56 : ℝ) + (6 : ℝ) * (pairsGcd C 49 : ℝ) + (6 : ℝ) * (pairsGcd C 42 : ℝ) + (6 : ℝ) * (pairsGcd C 28 : ℝ) + (-1 : ℝ) * (pairsGcd C 24 : ℝ) + (6 : ℝ) * (pairsGcd C 21 : ℝ) + (6 : ℝ) * (pairsGcd C 14 : ℝ) + (-1 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (6 : ℝ) * (pairsGcd C 7 : ℝ) + (-1 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (-1 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e7 hC)
private lemma power_form_8 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 8 = 84 + (-4 : ℝ) * (pairsGcd C 588 : ℝ) + (4 : ℝ) * (pairsGcd C 392 : ℝ) + (-4 : ℝ) * (pairsGcd C 196 : ℝ) + (4 : ℝ) * (pairsGcd C 168 : ℝ) + (-4 : ℝ) * (pairsGcd C 84 : ℝ) + (4 : ℝ) * (pairsGcd C 56 : ℝ) + (-4 : ℝ) * (pairsGcd C 28 : ℝ) + (4 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination - (eq_e4 hC) + (eq_e8 hC)
private lemma power_form_12 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 12 = 84 + (4 : ℝ) * (pairsGcd C 588 : ℝ) + (-2 : ℝ) * (pairsGcd C 392 : ℝ) + (-4 : ℝ) * (pairsGcd C 294 : ℝ) + (-2 : ℝ) * (pairsGcd C 196 : ℝ) + (4 : ℝ) * (pairsGcd C 168 : ℝ) + (2 : ℝ) * (pairsGcd C 98 : ℝ) + (4 : ℝ) * (pairsGcd C 84 : ℝ) + (-2 : ℝ) * (pairsGcd C 56 : ℝ) + (-4 : ℝ) * (pairsGcd C 42 : ℝ) + (-2 : ℝ) * (pairsGcd C 28 : ℝ) + (4 : ℝ) * (pairsGcd C 24 : ℝ) + (2 : ℝ) * (pairsGcd C 14 : ℝ) + (4 : ℝ) * (pairsGcd C 12 : ℝ) + (-2 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 6 : ℝ) + (-2 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination (eq_e2 hC) - (eq_e4 hC) - (eq_e6 hC) + (eq_e12 hC)
private lemma power_form_14 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 14 = 126 + (6 : ℝ) * (pairsGcd C 588 : ℝ) + (6 : ℝ) * (pairsGcd C 392 : ℝ) + (6 : ℝ) * (pairsGcd C 294 : ℝ) + (6 : ℝ) * (pairsGcd C 196 : ℝ) + (6 : ℝ) * (pairsGcd C 168 : ℝ) + (-6 : ℝ) * (pairsGcd C 147 : ℝ) + (6 : ℝ) * (pairsGcd C 98 : ℝ) + (6 : ℝ) * (pairsGcd C 84 : ℝ) + (6 : ℝ) * (pairsGcd C 56 : ℝ) + (-6 : ℝ) * (pairsGcd C 49 : ℝ) + (6 : ℝ) * (pairsGcd C 42 : ℝ) + (6 : ℝ) * (pairsGcd C 28 : ℝ) + (-1 : ℝ) * (pairsGcd C 24 : ℝ) + (-6 : ℝ) * (pairsGcd C 21 : ℝ) + (6 : ℝ) * (pairsGcd C 14 : ℝ) + (-1 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (-6 : ℝ) * (pairsGcd C 7 : ℝ) + (-1 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (1 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e2 hC) - (eq_e7 hC) + (eq_e14 hC)
private lemma power_form_21 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 21 = 252 + (12 : ℝ) * (pairsGcd C 588 : ℝ) + (-6 : ℝ) * (pairsGcd C 392 : ℝ) + (12 : ℝ) * (pairsGcd C 294 : ℝ) + (-6 : ℝ) * (pairsGcd C 196 : ℝ) + (12 : ℝ) * (pairsGcd C 168 : ℝ) + (12 : ℝ) * (pairsGcd C 147 : ℝ) + (-6 : ℝ) * (pairsGcd C 98 : ℝ) + (12 : ℝ) * (pairsGcd C 84 : ℝ) + (-6 : ℝ) * (pairsGcd C 56 : ℝ) + (-6 : ℝ) * (pairsGcd C 49 : ℝ) + (12 : ℝ) * (pairsGcd C 42 : ℝ) + (-6 : ℝ) * (pairsGcd C 28 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (12 : ℝ) * (pairsGcd C 21 : ℝ) + (-6 : ℝ) * (pairsGcd C 14 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (-6 : ℝ) * (pairsGcd C 7 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e3 hC) - (eq_e7 hC) + (eq_e21 hC)
private lemma power_form_24 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 24 = 168 + (-8 : ℝ) * (pairsGcd C 588 : ℝ) + (-4 : ℝ) * (pairsGcd C 392 : ℝ) + (4 : ℝ) * (pairsGcd C 196 : ℝ) + (8 : ℝ) * (pairsGcd C 168 : ℝ) + (-8 : ℝ) * (pairsGcd C 84 : ℝ) + (-4 : ℝ) * (pairsGcd C 56 : ℝ) + (4 : ℝ) * (pairsGcd C 28 : ℝ) + (8 : ℝ) * (pairsGcd C 24 : ℝ) + (-8 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination (eq_e4 hC) - (eq_e8 hC) - (eq_e12 hC) + (eq_e24 hC)
private lemma power_form_28 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 28 = 252 + (12 : ℝ) * (pairsGcd C 588 : ℝ) + (12 : ℝ) * (pairsGcd C 392 : ℝ) + (-12 : ℝ) * (pairsGcd C 294 : ℝ) + (12 : ℝ) * (pairsGcd C 196 : ℝ) + (12 : ℝ) * (pairsGcd C 168 : ℝ) + (-12 : ℝ) * (pairsGcd C 98 : ℝ) + (12 : ℝ) * (pairsGcd C 84 : ℝ) + (12 : ℝ) * (pairsGcd C 56 : ℝ) + (-12 : ℝ) * (pairsGcd C 42 : ℝ) + (12 : ℝ) * (pairsGcd C 28 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (-12 : ℝ) * (pairsGcd C 14 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-2 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-2 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination (eq_e2 hC) - (eq_e4 hC) - (eq_e14 hC) + (eq_e28 hC)
private lemma power_form_42 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 42 = 252 + (12 : ℝ) * (pairsGcd C 588 : ℝ) + (-6 : ℝ) * (pairsGcd C 392 : ℝ) + (12 : ℝ) * (pairsGcd C 294 : ℝ) + (-6 : ℝ) * (pairsGcd C 196 : ℝ) + (12 : ℝ) * (pairsGcd C 168 : ℝ) + (-12 : ℝ) * (pairsGcd C 147 : ℝ) + (-6 : ℝ) * (pairsGcd C 98 : ℝ) + (12 : ℝ) * (pairsGcd C 84 : ℝ) + (-6 : ℝ) * (pairsGcd C 56 : ℝ) + (6 : ℝ) * (pairsGcd C 49 : ℝ) + (12 : ℝ) * (pairsGcd C 42 : ℝ) + (-6 : ℝ) * (pairsGcd C 28 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (-12 : ℝ) * (pairsGcd C 21 : ℝ) + (-6 : ℝ) * (pairsGcd C 14 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (6 : ℝ) * (pairsGcd C 7 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e2 hC) + (eq_e3 hC) - (eq_e6 hC) + (eq_e7 hC) - (eq_e14 hC) - (eq_e21 hC) + (eq_e42 hC)
private lemma power_form_49 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 49 = 882 + (42 : ℝ) * (pairsGcd C 588 : ℝ) + (42 : ℝ) * (pairsGcd C 392 : ℝ) + (42 : ℝ) * (pairsGcd C 294 : ℝ) + (42 : ℝ) * (pairsGcd C 196 : ℝ) + (-7 : ℝ) * (pairsGcd C 168 : ℝ) + (42 : ℝ) * (pairsGcd C 147 : ℝ) + (42 : ℝ) * (pairsGcd C 98 : ℝ) + (-7 : ℝ) * (pairsGcd C 84 : ℝ) + (-7 : ℝ) * (pairsGcd C 56 : ℝ) + (42 : ℝ) * (pairsGcd C 49 : ℝ) + (-7 : ℝ) * (pairsGcd C 42 : ℝ) + (-7 : ℝ) * (pairsGcd C 28 : ℝ) + (-7 : ℝ) * (pairsGcd C 21 : ℝ) + (-7 : ℝ) * (pairsGcd C 14 : ℝ) + (-7 : ℝ) * (pairsGcd C 7 : ℝ) := by
  linear_combination - (eq_e7 hC) + (eq_e49 hC)
private lemma power_form_56 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 56 = 504 + (-24 : ℝ) * (pairsGcd C 588 : ℝ) + (24 : ℝ) * (pairsGcd C 392 : ℝ) + (-24 : ℝ) * (pairsGcd C 196 : ℝ) + (24 : ℝ) * (pairsGcd C 168 : ℝ) + (-24 : ℝ) * (pairsGcd C 84 : ℝ) + (24 : ℝ) * (pairsGcd C 56 : ℝ) + (-24 : ℝ) * (pairsGcd C 28 : ℝ) + (-4 : ℝ) * (pairsGcd C 24 : ℝ) + (4 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination (eq_e4 hC) - (eq_e8 hC) - (eq_e28 hC) + (eq_e56 hC)
private lemma power_form_84 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 84 = 504 + (24 : ℝ) * (pairsGcd C 588 : ℝ) + (-12 : ℝ) * (pairsGcd C 392 : ℝ) + (-24 : ℝ) * (pairsGcd C 294 : ℝ) + (-12 : ℝ) * (pairsGcd C 196 : ℝ) + (24 : ℝ) * (pairsGcd C 168 : ℝ) + (12 : ℝ) * (pairsGcd C 98 : ℝ) + (24 : ℝ) * (pairsGcd C 84 : ℝ) + (-12 : ℝ) * (pairsGcd C 56 : ℝ) + (-24 : ℝ) * (pairsGcd C 42 : ℝ) + (-12 : ℝ) * (pairsGcd C 28 : ℝ) + (-4 : ℝ) * (pairsGcd C 24 : ℝ) + (12 : ℝ) * (pairsGcd C 14 : ℝ) + (-4 : ℝ) * (pairsGcd C 12 : ℝ) + (2 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 6 : ℝ) + (2 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination - (eq_e2 hC) + (eq_e4 hC) + (eq_e6 hC) - (eq_e12 hC) + (eq_e14 hC) - (eq_e28 hC) - (eq_e42 hC) + (eq_e84 hC)
private lemma power_form_98 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 98 = 882 + (42 : ℝ) * (pairsGcd C 588 : ℝ) + (42 : ℝ) * (pairsGcd C 392 : ℝ) + (42 : ℝ) * (pairsGcd C 294 : ℝ) + (42 : ℝ) * (pairsGcd C 196 : ℝ) + (-7 : ℝ) * (pairsGcd C 168 : ℝ) + (-42 : ℝ) * (pairsGcd C 147 : ℝ) + (42 : ℝ) * (pairsGcd C 98 : ℝ) + (-7 : ℝ) * (pairsGcd C 84 : ℝ) + (-7 : ℝ) * (pairsGcd C 56 : ℝ) + (-42 : ℝ) * (pairsGcd C 49 : ℝ) + (-7 : ℝ) * (pairsGcd C 42 : ℝ) + (-7 : ℝ) * (pairsGcd C 28 : ℝ) + (7 : ℝ) * (pairsGcd C 21 : ℝ) + (-7 : ℝ) * (pairsGcd C 14 : ℝ) + (7 : ℝ) * (pairsGcd C 7 : ℝ) := by
  linear_combination (eq_e7 hC) - (eq_e14 hC) - (eq_e49 hC) + (eq_e98 hC)
private lemma power_form_147 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 147 = 1764 + (84 : ℝ) * (pairsGcd C 588 : ℝ) + (-42 : ℝ) * (pairsGcd C 392 : ℝ) + (84 : ℝ) * (pairsGcd C 294 : ℝ) + (-42 : ℝ) * (pairsGcd C 196 : ℝ) + (-14 : ℝ) * (pairsGcd C 168 : ℝ) + (84 : ℝ) * (pairsGcd C 147 : ℝ) + (-42 : ℝ) * (pairsGcd C 98 : ℝ) + (-14 : ℝ) * (pairsGcd C 84 : ℝ) + (7 : ℝ) * (pairsGcd C 56 : ℝ) + (-42 : ℝ) * (pairsGcd C 49 : ℝ) + (-14 : ℝ) * (pairsGcd C 42 : ℝ) + (7 : ℝ) * (pairsGcd C 28 : ℝ) + (-14 : ℝ) * (pairsGcd C 21 : ℝ) + (7 : ℝ) * (pairsGcd C 14 : ℝ) + (7 : ℝ) * (pairsGcd C 7 : ℝ) := by
  linear_combination (eq_e7 hC) - (eq_e21 hC) - (eq_e49 hC) + (eq_e147 hC)
private lemma power_form_168 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 168 = 1008 + (-48 : ℝ) * (pairsGcd C 588 : ℝ) + (-24 : ℝ) * (pairsGcd C 392 : ℝ) + (24 : ℝ) * (pairsGcd C 196 : ℝ) + (48 : ℝ) * (pairsGcd C 168 : ℝ) + (-48 : ℝ) * (pairsGcd C 84 : ℝ) + (-24 : ℝ) * (pairsGcd C 56 : ℝ) + (24 : ℝ) * (pairsGcd C 28 : ℝ) + (-8 : ℝ) * (pairsGcd C 24 : ℝ) + (8 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination - (eq_e4 hC) + (eq_e8 hC) + (eq_e12 hC) - (eq_e24 hC) + (eq_e28 hC) - (eq_e56 hC) - (eq_e84 hC) + (eq_e168 hC)
private lemma power_form_196 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 196 = 1764 + (84 : ℝ) * (pairsGcd C 588 : ℝ) + (84 : ℝ) * (pairsGcd C 392 : ℝ) + (-84 : ℝ) * (pairsGcd C 294 : ℝ) + (84 : ℝ) * (pairsGcd C 196 : ℝ) + (-14 : ℝ) * (pairsGcd C 168 : ℝ) + (-84 : ℝ) * (pairsGcd C 98 : ℝ) + (-14 : ℝ) * (pairsGcd C 84 : ℝ) + (-14 : ℝ) * (pairsGcd C 56 : ℝ) + (14 : ℝ) * (pairsGcd C 42 : ℝ) + (-14 : ℝ) * (pairsGcd C 28 : ℝ) + (14 : ℝ) * (pairsGcd C 14 : ℝ) := by
  linear_combination (eq_e14 hC) - (eq_e28 hC) - (eq_e98 hC) + (eq_e196 hC)
private lemma power_form_294 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 294 = 1764 + (84 : ℝ) * (pairsGcd C 588 : ℝ) + (-42 : ℝ) * (pairsGcd C 392 : ℝ) + (84 : ℝ) * (pairsGcd C 294 : ℝ) + (-42 : ℝ) * (pairsGcd C 196 : ℝ) + (-14 : ℝ) * (pairsGcd C 168 : ℝ) + (-84 : ℝ) * (pairsGcd C 147 : ℝ) + (-42 : ℝ) * (pairsGcd C 98 : ℝ) + (-14 : ℝ) * (pairsGcd C 84 : ℝ) + (7 : ℝ) * (pairsGcd C 56 : ℝ) + (42 : ℝ) * (pairsGcd C 49 : ℝ) + (-14 : ℝ) * (pairsGcd C 42 : ℝ) + (7 : ℝ) * (pairsGcd C 28 : ℝ) + (14 : ℝ) * (pairsGcd C 21 : ℝ) + (7 : ℝ) * (pairsGcd C 14 : ℝ) + (-7 : ℝ) * (pairsGcd C 7 : ℝ) := by
  linear_combination - (eq_e7 hC) + (eq_e14 hC) + (eq_e21 hC) - (eq_e42 hC) + (eq_e49 hC) - (eq_e98 hC) - (eq_e147 hC) + (eq_e294 hC)
private lemma power_form_392 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 392 = 3528 + (-168 : ℝ) * (pairsGcd C 588 : ℝ) + (168 : ℝ) * (pairsGcd C 392 : ℝ) + (-168 : ℝ) * (pairsGcd C 196 : ℝ) + (-28 : ℝ) * (pairsGcd C 168 : ℝ) + (28 : ℝ) * (pairsGcd C 84 : ℝ) + (-28 : ℝ) * (pairsGcd C 56 : ℝ) + (28 : ℝ) * (pairsGcd C 28 : ℝ) := by
  linear_combination (eq_e28 hC) - (eq_e56 hC) - (eq_e196 hC) + (eq_e392 hC)
private lemma power_form_588 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 588 = 3528 + (168 : ℝ) * (pairsGcd C 588 : ℝ) + (-84 : ℝ) * (pairsGcd C 392 : ℝ) + (-168 : ℝ) * (pairsGcd C 294 : ℝ) + (-84 : ℝ) * (pairsGcd C 196 : ℝ) + (-28 : ℝ) * (pairsGcd C 168 : ℝ) + (84 : ℝ) * (pairsGcd C 98 : ℝ) + (-28 : ℝ) * (pairsGcd C 84 : ℝ) + (14 : ℝ) * (pairsGcd C 56 : ℝ) + (28 : ℝ) * (pairsGcd C 42 : ℝ) + (14 : ℝ) * (pairsGcd C 28 : ℝ) + (-14 : ℝ) * (pairsGcd C 14 : ℝ) := by
  linear_combination - (eq_e14 hC) + (eq_e28 hC) + (eq_e42 hC) - (eq_e84 hC) + (eq_e98 hC) - (eq_e196 hC) - (eq_e294 hC) + (eq_e588 hC)
private lemma power_form_1176 {C : Finset (ZMod 1176)} (hC : C.card = 21) :
    power C 1176 = 7056 + (-336 : ℝ) * (pairsGcd C 588 : ℝ) + (-168 : ℝ) * (pairsGcd C 392 : ℝ) + (168 : ℝ) * (pairsGcd C 196 : ℝ) + (-56 : ℝ) * (pairsGcd C 168 : ℝ) + (56 : ℝ) * (pairsGcd C 84 : ℝ) + (28 : ℝ) * (pairsGcd C 56 : ℝ) + (-28 : ℝ) * (pairsGcd C 28 : ℝ) := by
  linear_combination - (eq_e28 hC) + (eq_e56 hC) + (eq_e84 hC) - (eq_e168 hC) + (eq_e196 hC) - (eq_e392 hC) - (eq_e588 hC) + (eq_e1176 hC)

private theorem holds_eA4 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_eA4.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 1176) (s := 4) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_1176 A (show 4 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (4 ∣ ·) = ({1176, 588, 392, 196, 168, 84, 56, 28, 24, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hgeR : (111 : ℝ) ≤ (pairsDvd A 4 : ℝ) := by exact_mod_cast hge
  simp only [r_eA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
private theorem holds_eA8 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_eA8.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 1176) (s := 8) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_1176 A (show 8 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (8 ∣ ·) = ({1176, 392, 168, 56, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hgeR : (57 : ℝ) ≤ (pairsDvd A 8 : ℝ) := by exact_mod_cast hge
  simp only [r_eA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
private theorem holds_fB7_2 {A B : Finset (ZMod 1176)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 21) (hB : B.card = 21) :
    r_fB7_2.holds (vec A B) := by
  have hle : pairsDvd B 24 ≤ 7 * 21 := by
    have : NeZero (7 ^ 2 * 24) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 7) (k := 2) (r := 24) (by decide) (by norm_num) (by norm_num) h (v := 1) (by rw [hA]; norm_num)
    have hsub : pairsDvd B 24 ≤ pairsDvd B 24 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 24 ∣ 24) (Finset.mem_filter.1 hx).2⟩
    rw [show A.card = 21 from hA] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_1176 B (show 24 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (24 ∣ ·) = ({1176, 168, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd B 24 : ℝ) ≤ (147 : ℝ) := by exact_mod_cast hle
  simp only [r_fB7_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_hC0 {A B : Finset (ZMod 1176)} (hcl : ∃ d ∈ ({2, 4, 7, 8, 14, 28, 56} : Finset ℕ), 2 ≤ pairsGcd A (1176 / d)) :
    r_hC0.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (1176 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC0, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 588), Nat.cast_nonneg (α := ℝ) (pairsGcd A 294), Nat.cast_nonneg (α := ℝ) (pairsGcd A 168), Nat.cast_nonneg (α := ℝ) (pairsGcd A 147), Nat.cast_nonneg (α := ℝ) (pairsGcd A 84), Nat.cast_nonneg (α := ℝ) (pairsGcd A 42), Nat.cast_nonneg (α := ℝ) (pairsGcd A 21)]
private theorem holds_hC1 {A B : Finset (ZMod 1176)} (hcl : ∃ d ∈ ({2, 4, 8, 49, 98, 196, 392} : Finset ℕ), 2 ≤ pairsGcd A (1176 / d)) :
    r_hC1.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (1176 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 588), Nat.cast_nonneg (α := ℝ) (pairsGcd A 294), Nat.cast_nonneg (α := ℝ) (pairsGcd A 147), Nat.cast_nonneg (α := ℝ) (pairsGcd A 24), Nat.cast_nonneg (α := ℝ) (pairsGcd A 12), Nat.cast_nonneg (α := ℝ) (pairsGcd A 6), Nat.cast_nonneg (α := ℝ) (pairsGcd A 3)]
private theorem holds_hTA {A B : Finset (ZMod 1176)} (hA : A.card = 21) (_hB : B.card = 21) :
    r_hTA.holds (vec A B) := by
  simp only [r_hTA, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  linarith only [sum_pairs_1176 hA]
private theorem holds_hTB {A B : Finset (ZMod 1176)} (_hA : A.card = 21) (hB : B.card = 21) :
    r_hTB.holds (vec A B) := by
  simp only [r_hTB, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  linarith only [sum_pairs_1176 hB]
private theorem holds_pA12 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA12.holds (vec A B) := by
  have h0 := power_nonneg A 12
  rw [power_form_12 hA] at h0
  simp only [r_pA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA14 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA14.holds (vec A B) := by
  have h0 := power_nonneg A 14
  rw [power_form_14 hA] at h0
  simp only [r_pA14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA168 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA168.holds (vec A B) := by
  have h0 := power_nonneg A 168
  rw [power_form_168 hA] at h0
  simp only [r_pA168, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA196 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA196.holds (vec A B) := by
  have h0 := power_nonneg A 196
  rw [power_form_196 hA] at h0
  simp only [r_pA196, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA2 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA2.holds (vec A B) := by
  have h0 := power_nonneg A 2
  rw [power_form_2 hA] at h0
  simp only [r_pA2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA21 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA21.holds (vec A B) := by
  have h0 := power_nonneg A 21
  rw [power_form_21 hA] at h0
  simp only [r_pA21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA24 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA24.holds (vec A B) := by
  have h0 := power_nonneg A 24
  rw [power_form_24 hA] at h0
  simp only [r_pA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA28 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA28.holds (vec A B) := by
  have h0 := power_nonneg A 28
  rw [power_form_28 hA] at h0
  simp only [r_pA28, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA3 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA3.holds (vec A B) := by
  have h0 := power_nonneg A 3
  rw [power_form_3 hA] at h0
  simp only [r_pA3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA392 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA392.holds (vec A B) := by
  have h0 := power_nonneg A 392
  rw [power_form_392 hA] at h0
  simp only [r_pA392, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA4 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA4.holds (vec A B) := by
  have h0 := power_nonneg A 4
  rw [power_form_4 hA] at h0
  simp only [r_pA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA42 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA42.holds (vec A B) := by
  have h0 := power_nonneg A 42
  rw [power_form_42 hA] at h0
  simp only [r_pA42, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA56 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA56.holds (vec A B) := by
  have h0 := power_nonneg A 56
  rw [power_form_56 hA] at h0
  simp only [r_pA56, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA6 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA6.holds (vec A B) := by
  have h0 := power_nonneg A 6
  rw [power_form_6 hA] at h0
  simp only [r_pA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA8 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA8.holds (vec A B) := by
  have h0 := power_nonneg A 8
  rw [power_form_8 hA] at h0
  simp only [r_pA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA84 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA84.holds (vec A B) := by
  have h0 := power_nonneg A 84
  rw [power_form_84 hA] at h0
  simp only [r_pA84, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pA98 {A B : Finset (ZMod 1176)} (hA : A.card = 21) :
    r_pA98.holds (vec A B) := by
  have h0 := power_nonneg A 98
  rw [power_form_98 hA] at h0
  simp only [r_pA98, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB12 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB12.holds (vec A B) := by
  have h0 := power_nonneg B 12
  rw [power_form_12 hB] at h0
  simp only [r_pB12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB14 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB14.holds (vec A B) := by
  have h0 := power_nonneg B 14
  rw [power_form_14 hB] at h0
  simp only [r_pB14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB147 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB147.holds (vec A B) := by
  have h0 := power_nonneg B 147
  rw [power_form_147 hB] at h0
  simp only [r_pB147, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB168 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB168.holds (vec A B) := by
  have h0 := power_nonneg B 168
  rw [power_form_168 hB] at h0
  simp only [r_pB168, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB196 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB196.holds (vec A B) := by
  have h0 := power_nonneg B 196
  rw [power_form_196 hB] at h0
  simp only [r_pB196, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB2 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB2.holds (vec A B) := by
  have h0 := power_nonneg B 2
  rw [power_form_2 hB] at h0
  simp only [r_pB2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB21 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB21.holds (vec A B) := by
  have h0 := power_nonneg B 21
  rw [power_form_21 hB] at h0
  simp only [r_pB21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB24 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB24.holds (vec A B) := by
  have h0 := power_nonneg B 24
  rw [power_form_24 hB] at h0
  simp only [r_pB24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB294 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB294.holds (vec A B) := by
  have h0 := power_nonneg B 294
  rw [power_form_294 hB] at h0
  simp only [r_pB294, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB4 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB4.holds (vec A B) := by
  have h0 := power_nonneg B 4
  rw [power_form_4 hB] at h0
  simp only [r_pB4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB42 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB42.holds (vec A B) := by
  have h0 := power_nonneg B 42
  rw [power_form_42 hB] at h0
  simp only [r_pB42, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB56 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB56.holds (vec A B) := by
  have h0 := power_nonneg B 56
  rw [power_form_56 hB] at h0
  simp only [r_pB56, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB8 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB8.holds (vec A B) := by
  have h0 := power_nonneg B 8
  rw [power_form_8 hB] at h0
  simp only [r_pB8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_pB84 {A B : Finset (ZMod 1176)} (hB : B.card = 21) :
    r_pB84.holds (vec A B) := by
  have h0 := power_nonneg B 84
  rw [power_form_84 hB] at h0
  simp only [r_pB84, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA1176 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 1176 ℤ ∣ setMaskPoly A) : r_qA1176.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_1176 hA] at h0
  simp only [r_qA1176, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA147 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 147 ℤ ∣ setMaskPoly A) : r_qA147.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_147 hA] at h0
  simp only [r_qA147, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA196 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 196 ℤ ∣ setMaskPoly A) : r_qA196.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_196 hA] at h0
  simp only [r_qA196, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA21 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 21 ℤ ∣ setMaskPoly A) : r_qA21.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_21 hA] at h0
  simp only [r_qA21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA294 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 294 ℤ ∣ setMaskPoly A) : r_qA294.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_294 hA] at h0
  simp only [r_qA294, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA3 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 3 ℤ ∣ setMaskPoly A) : r_qA3.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_3 hA] at h0
  simp only [r_qA3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA392 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 392 ℤ ∣ setMaskPoly A) : r_qA392.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_392 hA] at h0
  simp only [r_qA392, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA49 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 49 ℤ ∣ setMaskPoly A) : r_qA49.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_49 hA] at h0
  simp only [r_qA49, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA588 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 588 ℤ ∣ setMaskPoly A) : r_qA588.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_588 hA] at h0
  simp only [r_qA588, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA7 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 7 ℤ ∣ setMaskPoly A) : r_qA7.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_7 hA] at h0
  simp only [r_qA7, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qA98 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hd : cyclotomic 98 ℤ ∣ setMaskPoly A) : r_qA98.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_98 hA] at h0
  simp only [r_qA98, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qB12 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd : cyclotomic 12 ℤ ∣ setMaskPoly B) : r_qB12.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_12 hB] at h0
  simp only [r_qB12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qB14 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd : cyclotomic 14 ℤ ∣ setMaskPoly B) : r_qB14.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_14 hB] at h0
  simp only [r_qB14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qB21 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd : cyclotomic 21 ℤ ∣ setMaskPoly B) : r_qB21.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_21 hB] at h0
  simp only [r_qB21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qB28 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd : cyclotomic 28 ℤ ∣ setMaskPoly B) : r_qB28.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_28 hB] at h0
  simp only [r_qB28, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qB3 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd : cyclotomic 3 ℤ ∣ setMaskPoly B) : r_qB3.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_3 hB] at h0
  simp only [r_qB3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_qB6 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd : cyclotomic 6 ℤ ∣ setMaskPoly B) : r_qB6.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_6 hB] at h0
  simp only [r_qB6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
private theorem holds_rB3_2 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly B) : r_rB3_2.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 1176) (p := 3) (s := 2) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 2).erase 1 = ({2} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_singleton, forall_eq]
      exact hd2) (α := 9) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_1176 B (show 2 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (2 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 98, 84, 56, 42, 28, 24, 14, 12, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have h1R : (225 : ℝ) ≤ (pairsDvd B 2 : ℝ) := by exact_mod_cast (by omega : 225 ≤ pairsDvd B 2)
  simp only [r_rB3_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
private theorem holds_rB7_12 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd2 : ∃ i, cyclotomic (7 ^ i * 2) ℤ ∣ setMaskPoly B) (hd3 : ∃ i, cyclotomic (7 ^ i * 3) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (7 ^ i * 4) ℤ ∣ setMaskPoly B) (hd6 : ∃ i, cyclotomic (7 ^ i * 6) ℤ ∣ setMaskPoly B) (hd12 : ∃ i, cyclotomic (7 ^ i * 12) ℤ ∣ setMaskPoly B) : r_rB7_12.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 1176) (p := 7) (s := 12) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 12).erase 1 = ({2, 3, 4, 6, 12} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd12⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_1176 B (show 12 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (12 ∣ ·) = ({1176, 588, 168, 84, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have h1R : (147 : ℝ) ≤ (pairsDvd B 12 : ℝ) := by exact_mod_cast (by omega : 147 ≤ pairsDvd B 12)
  simp only [r_rB7_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
private theorem holds_rB7_6 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hd2 : ∃ i, cyclotomic (7 ^ i * 2) ℤ ∣ setMaskPoly B) (hd3 : ∃ i, cyclotomic (7 ^ i * 3) ℤ ∣ setMaskPoly B) (hd6 : ∃ i, cyclotomic (7 ^ i * 6) ℤ ∣ setMaskPoly B) : r_rB7_6.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 1176) (p := 7) (s := 6) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 6).erase 1 = ({2, 3, 6} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd6⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_1176 B (show 6 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (6 ∣ ·) = ({1176, 588, 294, 168, 84, 42, 24, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have h1R : (147 : ℝ) ≤ (pairsDvd B 6 : ℝ) := by exact_mod_cast (by omega : 147 ≤ pairsDvd B 6)
  simp only [r_rB7_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
private theorem holds_sA1176_7_49_2_14_98 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz49 : pairsGcd A 24 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) (hz98 : pairsGcd A 12 = 0) : r_sA1176_7_49_2_14_98.holds (vec A B) := by
  have : NeZero 1176 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 1176) (by norm_num) (S := {7, 8, 49}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 1176).erase 1176, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 1176 → p ^ (v + 1) ∈ ({7, 8, 49} : Finset ℕ)) → 1176 / g ∈ ({7, 49, 2, 14, 98} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 1176 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_49 | h_2 | h_14 | h_98
    · rw [h_7]; exact hz7
    · rw [h_49]; exact hz49
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
    · rw [h_98]; exact hz98
  )
  rw [show 1176 / 1176 = 1 by norm_num, hA, show ∏ s ∈ ({7, 8, 49} : Finset ℕ), s.minFac = 98 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 1 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (1 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 24, 21, 14, 12, 8, 7, 6, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (252 : ℝ) := by exact_mod_cast hle
  simp only [r_sA1176_7_49_2_14_98, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA12_2_4 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz2 : pairsGcd A 588 = 0) (hz4 : pairsGcd A 294 = 0) : r_sA12_2_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 12) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 12 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 1176 / 12 = 98 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 98 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (98 ∣ ·) = ({1176, 588, 392, 294, 196, 98} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 98 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sA12_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA14_7 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) : r_sA14_7.holds (vec A B) := by
  have : NeZero 14 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 14) (by norm_num) (S := {7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 14).erase 14, (∀ p ∈ ({2, 7} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 14 → p ^ (v + 1) ∈ ({7} : Finset ℕ)) → 14 / g ∈ ({7} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 14 = {2, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz7
  )
  rw [show 1176 / 14 = 84 by norm_num, hA, show ∏ s ∈ ({7} : Finset ℕ), s.minFac = 7 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 84 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (84 ∣ ·) = ({1176, 588, 168, 84} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 84 : ℝ) ≤ (42 : ℝ) := by exact_mod_cast hle
  simp only [r_sA14_7, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA168_7_2_14 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) : r_sA168_7_2_14.holds (vec A B) := by
  have : NeZero 168 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 168) (by norm_num) (S := {7, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 168).erase 168, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 168 → p ^ (v + 1) ∈ ({7, 8} : Finset ℕ)) → 168 / g ∈ ({7, 2, 14} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 168 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_2 | h_14
    · rw [h_7]; exact hz7
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
  )
  rw [show 1176 / 168 = 7 by norm_num, hA, show ∏ s ∈ ({7, 8} : Finset ℕ), s.minFac = 14 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 7 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (7 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 21, 14, 7} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 7 : ℝ) ≤ (252 : ℝ) := by exact_mod_cast hle
  simp only [r_sA168_7_2_14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA168_7_2_14_4_28 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) (hz4 : pairsGcd A 294 = 0) (hz28 : pairsGcd A 42 = 0) : r_sA168_7_2_14_4_28.holds (vec A B) := by
  have : NeZero 168 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 168) (by norm_num) (S := {4, 7, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 168).erase 168, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 168 → p ^ (v + 1) ∈ ({4, 7, 8} : Finset ℕ)) → 168 / g ∈ ({7, 2, 14, 4, 28} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 168 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_2 | h_14 | h_4 | h_28
    · rw [h_7]; exact hz7
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
    · rw [h_4]; exact hz4
    · rw [h_28]; exact hz28
  )
  rw [show 1176 / 168 = 7 by norm_num, hA, show ∏ s ∈ ({4, 7, 8} : Finset ℕ), s.minFac = 28 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 7 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (7 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 21, 14, 7} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 7 : ℝ) ≤ (126 : ℝ) := by exact_mod_cast hle
  simp only [r_sA168_7_2_14_4_28, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA168_7_3_21 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz3 : pairsGcd A 392 = 0) (hz21 : pairsGcd A 56 = 0) : r_sA168_7_3_21.holds (vec A B) := by
  have : NeZero 168 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 168) (by norm_num) (S := {3, 7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 168).erase 168, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 168 → p ^ (v + 1) ∈ ({3, 7} : Finset ℕ)) → 168 / g ∈ ({7, 3, 21} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 168 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_3 | h_21
    · rw [h_7]; exact hz7
    · rw [h_3]; exact hz3
    · rw [h_21]; exact hz21
  )
  rw [show 1176 / 168 = 7 by norm_num, hA, show ∏ s ∈ ({3, 7} : Finset ℕ), s.minFac = 21 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 7 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (7 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 147, 98, 84, 56, 49, 42, 28, 21, 14, 7} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 7 : ℝ) ≤ (168 : ℝ) := by exact_mod_cast hle
  simp only [r_sA168_7_3_21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA21_7 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) : r_sA21_7.holds (vec A B) := by
  have : NeZero 21 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 21) (by norm_num) (S := {7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 21).erase 21, (∀ p ∈ ({3, 7} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 21 → p ^ (v + 1) ∈ ({7} : Finset ℕ)) → 21 / g ∈ ({7} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 21 = {3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz7
  )
  rw [show 1176 / 21 = 56 by norm_num, hA, show ∏ s ∈ ({7} : Finset ℕ), s.minFac = 7 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 56 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (56 ∣ ·) = ({1176, 392, 168, 56} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 56 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sA21_7, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA24_2_4_8 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz2 : pairsGcd A 588 = 0) (hz4 : pairsGcd A 294 = 0) (hz8 : pairsGcd A 147 = 0) : r_sA24_2_4_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 24) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 24 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 1176 / 24 = 49 by norm_num, hA, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 49 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (49 ∣ ·) = ({1176, 588, 392, 294, 196, 147, 98, 49} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 49 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA28_7 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) : r_sA28_7.holds (vec A B) := by
  have : NeZero 28 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 28) (by norm_num) (S := {7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 28).erase 28, (∀ p ∈ ({2, 7} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 28 → p ^ (v + 1) ∈ ({7} : Finset ℕ)) → 28 / g ∈ ({7} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 28 = {2, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz7
  )
  rw [show 1176 / 28 = 42 by norm_num, hA, show ∏ s ∈ ({7} : Finset ℕ), s.minFac = 7 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 42 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (42 ∣ ·) = ({1176, 588, 294, 168, 84, 42} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 42 : ℝ) ≤ (84 : ℝ) := by exact_mod_cast hle
  simp only [r_sA28_7, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA28_7_2_14 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) : r_sA28_7_2_14.holds (vec A B) := by
  have : NeZero 28 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 28) (by norm_num) (S := {4, 7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 28).erase 28, (∀ p ∈ ({2, 7} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 28 → p ^ (v + 1) ∈ ({4, 7} : Finset ℕ)) → 28 / g ∈ ({7, 2, 14} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 28 = {2, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_2 | h_14
    · rw [h_7]; exact hz7
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
  )
  rw [show 1176 / 28 = 42 by norm_num, hA, show ∏ s ∈ ({4, 7} : Finset ℕ), s.minFac = 14 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 42 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (42 ∣ ·) = ({1176, 588, 294, 168, 84, 42} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 42 : ℝ) ≤ (42 : ℝ) := by exact_mod_cast hle
  simp only [r_sA28_7_2_14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA42_7 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) : r_sA42_7.holds (vec A B) := by
  have : NeZero 42 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 42) (by norm_num) (S := {7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 42).erase 42, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 42 → p ^ (v + 1) ∈ ({7} : Finset ℕ)) → 42 / g ∈ ({7} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 42 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz7
  )
  rw [show 1176 / 42 = 28 by norm_num, hA, show ∏ s ∈ ({7} : Finset ℕ), s.minFac = 7 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 28 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (28 ∣ ·) = ({1176, 588, 392, 196, 168, 84, 56, 28} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 28 : ℝ) ≤ (126 : ℝ) := by exact_mod_cast hle
  simp only [r_sA42_7, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA42_7_2_14 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) : r_sA42_7_2_14.holds (vec A B) := by
  have : NeZero 42 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 42) (by norm_num) (S := {2, 7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 42).erase 42, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 42 → p ^ (v + 1) ∈ ({2, 7} : Finset ℕ)) → 42 / g ∈ ({7, 2, 14} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 42 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_2 | h_14
    · rw [h_7]; exact hz7
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
  )
  rw [show 1176 / 42 = 28 by norm_num, hA, show ∏ s ∈ ({2, 7} : Finset ℕ), s.minFac = 14 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 28 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (28 ∣ ·) = ({1176, 588, 392, 196, 168, 84, 56, 28} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 28 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sA42_7_2_14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA56_7_2_14 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) : r_sA56_7_2_14.holds (vec A B) := by
  have : NeZero 56 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 56) (by norm_num) (S := {7, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 56).erase 56, (∀ p ∈ ({2, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 56 → p ^ (v + 1) ∈ ({7, 8} : Finset ℕ)) → 56 / g ∈ ({7, 2, 14} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 56 = {2, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_2 | h_14
    · rw [h_7]; exact hz7
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
  )
  rw [show 1176 / 56 = 21 by norm_num, hA, show ∏ s ∈ ({7, 8} : Finset ℕ), s.minFac = 14 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 21 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (21 ∣ ·) = ({1176, 588, 294, 168, 147, 84, 42, 21} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 21 : ℝ) ≤ (84 : ℝ) := by exact_mod_cast hle
  simp only [r_sA56_7_2_14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA56_7_4_28 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz4 : pairsGcd A 294 = 0) (hz28 : pairsGcd A 42 = 0) : r_sA56_7_4_28.holds (vec A B) := by
  have : NeZero 56 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 56) (by norm_num) (S := {4, 7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 56).erase 56, (∀ p ∈ ({2, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 56 → p ^ (v + 1) ∈ ({4, 7} : Finset ℕ)) → 56 / g ∈ ({7, 4, 28} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 56 = {2, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_4 | h_28
    · rw [h_7]; exact hz7
    · rw [h_4]; exact hz4
    · rw [h_28]; exact hz28
  )
  rw [show 1176 / 56 = 21 by norm_num, hA, show ∏ s ∈ ({4, 7} : Finset ℕ), s.minFac = 14 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 21 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (21 ∣ ·) = ({1176, 588, 294, 168, 147, 84, 42, 21} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 21 : ℝ) ≤ (84 : ℝ) := by exact_mod_cast hle
  simp only [r_sA56_7_4_28, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA6_2 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz2 : pairsGcd A 588 = 0) : r_sA6_2.holds (vec A B) := by
  have : NeZero 6 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 6) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 6).erase 6, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 6 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 6 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 1176 / 6 = 196 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 196 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (196 ∣ ·) = ({1176, 588, 392, 196} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 196 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sA6_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA84_7_2_14 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz2 : pairsGcd A 588 = 0) (hz14 : pairsGcd A 84 = 0) : r_sA84_7_2_14.holds (vec A B) := by
  have : NeZero 84 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 84) (by norm_num) (S := {4, 7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 84).erase 84, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 84 → p ^ (v + 1) ∈ ({4, 7} : Finset ℕ)) → 84 / g ∈ ({7, 2, 14} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 84 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_2 | h_14
    · rw [h_7]; exact hz7
    · rw [h_2]; exact hz2
    · rw [h_14]; exact hz14
  )
  rw [show 1176 / 84 = 14 by norm_num, hA, show ∏ s ∈ ({4, 7} : Finset ℕ), s.minFac = 14 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 14 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (14 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 98, 84, 56, 42, 28, 14} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 14 : ℝ) ≤ (126 : ℝ) := by exact_mod_cast hle
  simp only [r_sA84_7_2_14, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sA84_7_3_21 {A B : Finset (ZMod 1176)} (hA : A.card = 21)
    (hz7 : pairsGcd A 168 = 0) (hz3 : pairsGcd A 392 = 0) (hz21 : pairsGcd A 56 = 0) : r_sA84_7_3_21.holds (vec A B) := by
  have : NeZero 84 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 84) (by norm_num) (S := {3, 7}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 84).erase 84, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 84 → p ^ (v + 1) ∈ ({3, 7} : Finset ℕ)) → 84 / g ∈ ({7, 3, 21} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 84 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_3 | h_21
    · rw [h_7]; exact hz7
    · rw [h_3]; exact hz3
    · rw [h_21]; exact hz21
  )
  rw [show 1176 / 84 = 14 by norm_num, hA, show ∏ s ∈ ({3, 7} : Finset ℕ), s.minFac = 21 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 A (show 14 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (14 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 98, 84, 56, 42, 28, 14} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 1176 = 21 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd A 14 : ℝ) ≤ (84 : ℝ) := by exact_mod_cast hle
  simp only [r_sA84_7_3_21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sB12_2_4 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hz2 : pairsGcd B 588 = 0) (hz4 : pairsGcd B 294 = 0) : r_sB12_2_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 12) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 12 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 1176 / 12 = 98 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 B (show 98 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (98 ∣ ·) = ({1176, 588, 392, 294, 196, 98} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd B 98 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sB12_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sB24_2_4_8 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hz2 : pairsGcd B 588 = 0) (hz4 : pairsGcd B 294 = 0) (hz8 : pairsGcd B 147 = 0) : r_sB24_2_4_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 24) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 24 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 1176 / 24 = 49 by norm_num, hB, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 B (show 49 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (49 ∣ ·) = ({1176, 588, 392, 294, 196, 147, 98, 49} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd B 49 : ℝ) ≤ (63 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sB294_7_3_21 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hz7 : pairsGcd B 168 = 0) (hz3 : pairsGcd B 392 = 0) (hz21 : pairsGcd B 56 = 0) : r_sB294_7_3_21.holds (vec A B) := by
  have : NeZero 294 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 294) (by norm_num) (S := {3, 49}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 294).erase 294, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 294 → p ^ (v + 1) ∈ ({3, 49} : Finset ℕ)) → 294 / g ∈ ({7, 3, 21} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 294 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_3 | h_21
    · rw [h_7]; exact hz7
    · rw [h_3]; exact hz3
    · rw [h_21]; exact hz21
  )
  rw [show 1176 / 294 = 4 by norm_num, hB, show ∏ s ∈ ({3, 49} : Finset ℕ), s.minFac = 21 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 B (show 4 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (4 ∣ ·) = ({1176, 588, 392, 196, 168, 84, 56, 28, 24, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd B 4 : ℝ) ≤ (294 : ℝ) := by exact_mod_cast hle
  simp only [r_sB294_7_3_21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sB56_2_4_8 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hz2 : pairsGcd B 588 = 0) (hz4 : pairsGcd B 294 = 0) (hz8 : pairsGcd B 147 = 0) : r_sB56_2_4_8.holds (vec A B) := by
  have : NeZero 56 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 56) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 56).erase 56, (∀ p ∈ ({2, 7} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 56 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 56 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 56 = {2, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 1176 / 56 = 21 by norm_num, hB, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 B (show 21 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (21 ∣ ·) = ({1176, 588, 294, 168, 147, 84, 42, 21} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd B 21 : ℝ) ≤ (147 : ℝ) := by exact_mod_cast hle
  simp only [r_sB56_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_sB588_7_49 {A B : Finset (ZMod 1176)} (hB : B.card = 21)
    (hz7 : pairsGcd B 168 = 0) (hz49 : pairsGcd B 24 = 0) : r_sB588_7_49.holds (vec A B) := by
  have : NeZero 588 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 1176) (m := 588) (by norm_num) (S := {7, 49}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 588).erase 588, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 588 → p ^ (v + 1) ∈ ({7, 49} : Finset ℕ)) → 588 / g ∈ ({7, 49} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 588 = {2, 3, 7} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_7 | h_49
    · rw [h_7]; exact hz7
    · rw [h_49]; exact hz49
  )
  rw [show 1176 / 588 = 2 by norm_num, hB, show ∏ s ∈ ({7, 49} : Finset ℕ), s.minFac = 49 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_1176 B (show 2 ∣ 1176 by norm_num)
  rw [show (Nat.divisors 1176).filter (2 ∣ ·) = ({1176, 588, 392, 294, 196, 168, 98, 84, 56, 42, 28, 24, 14, 12, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 1176 = 21 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 1176 : ℝ) = 21 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (252 : ℝ) := by exact_mod_cast hle
  simp only [r_sB588_7_49, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
private theorem holds_uA12 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd A 98) :
    r_uA12.holds (vec A B) := by
  simp only [r_uA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA21 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd A 56) :
    r_uA21.holds (vec A B) := by
  simp only [r_uA21, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA24 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd A 49) :
    r_uA24.holds (vec A B) := by
  simp only [r_uA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA56 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd A 21) :
    r_uA56.holds (vec A B) := by
  simp only [r_uA56, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uA6 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd A 196) :
    r_uA6.holds (vec A B) := by
  simp only [r_uA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uB392 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd B 3) :
    r_uB392.holds (vec A B) := by
  simp only [r_uB392, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_uB49 {A B : Finset (ZMod 1176)} (hu : 2 ≤ pairsGcd B 24) :
    r_uB49.holds (vec A B) := by
  simp only [r_uB49, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
private theorem holds_zA12 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 98 = 0) :
    r_zA12.holds (vec A B) := by
  simp [r_zA12, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA14 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 84 = 0) :
    r_zA14.holds (vec A B) := by
  simp [r_zA14, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA196 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 6 = 0) :
    r_zA196.holds (vec A B) := by
  simp [r_zA196, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA2 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 588 = 0) :
    r_zA2.holds (vec A B) := by
  simp [r_zA2, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA21 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 56 = 0) :
    r_zA21.holds (vec A B) := by
  simp [r_zA21, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA24 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 49 = 0) :
    r_zA24.holds (vec A B) := by
  simp [r_zA24, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA28 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 42 = 0) :
    r_zA28.holds (vec A B) := by
  simp [r_zA28, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA3 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 392 = 0) :
    r_zA3.holds (vec A B) := by
  simp [r_zA3, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA392 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 3 = 0) :
    r_zA392.holds (vec A B) := by
  simp [r_zA392, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA4 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 294 = 0) :
    r_zA4.holds (vec A B) := by
  simp [r_zA4, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA49 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 24 = 0) :
    r_zA49.holds (vec A B) := by
  simp [r_zA49, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA56 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 21 = 0) :
    r_zA56.holds (vec A B) := by
  simp [r_zA56, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA6 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 196 = 0) :
    r_zA6.holds (vec A B) := by
  simp [r_zA6, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA7 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 168 = 0) :
    r_zA7.holds (vec A B) := by
  simp [r_zA7, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA8 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 147 = 0) :
    r_zA8.holds (vec A B) := by
  simp [r_zA8, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zA98 {A B : Finset (ZMod 1176)} (hz : pairsGcd A 12 = 0) :
    r_zA98.holds (vec A B) := by
  simp [r_zA98, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB1176 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 1 = 0) :
    r_zB1176.holds (vec A B) := by
  simp [r_zB1176, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB147 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 8 = 0) :
    r_zB147.holds (vec A B) := by
  simp [r_zB147, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB196 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 6 = 0) :
    r_zB196.holds (vec A B) := by
  simp [r_zB196, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB2 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 588 = 0) :
    r_zB2.holds (vec A B) := by
  simp [r_zB2, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB28 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 42 = 0) :
    r_zB28.holds (vec A B) := by
  simp [r_zB28, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB294 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 4 = 0) :
    r_zB294.holds (vec A B) := by
  simp [r_zB294, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB392 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 3 = 0) :
    r_zB392.holds (vec A B) := by
  simp [r_zB392, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB4 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 294 = 0) :
    r_zB4.holds (vec A B) := by
  simp [r_zB4, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB49 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 24 = 0) :
    r_zB49.holds (vec A B) := by
  simp [r_zB49, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB588 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 2 = 0) :
    r_zB588.holds (vec A B) := by
  simp [r_zB588, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB84 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 14 = 0) :
    r_zB84.holds (vec A B) := by
  simp [r_zB84, Row.holds, evalCoeffs, vec, hz]
private theorem holds_zB98 {A B : Finset (ZMod 1176)} (hz : pairsGcd B 12 = 0) :
    r_zB98.holds (vec A B) := by
  simp [r_zB98, Row.holds, evalCoeffs, vec, hz]

private lemma holds_nil {x : ℕ → ℝ} : ∀ p ∈ ([] : List (Row × ℤ)), p.1.holds x := by simp

private lemma holds_cons {x : ℕ → ℝ} {r : Row} {y : ℤ} {ps : List (Row × ℤ)}
    (hr : r.holds x) (hps : ∀ p ∈ ps, p.1.holds x) : ∀ p ∈ (r, y) :: ps, p.1.holds x := by
  intro p hp; rcases List.mem_cons.1 hp with rfl | hm
  · exact hr
  · exact hps p hm

private lemma split_pairs {A B : Finset (ZMod 1176)} (h : ZMod.IsSpectralPair B A) {d g : ℕ}
    (hok : d ∣ 1176 ∧ d ≠ 1 ∧ g ≠ 1176 ∧ 1176 / d = g ∧ 1176 / g = d) :
    pairsGcd A g = 0 ∨ (2 ≤ pairsGcd A g ∧ cyclotomic d ℤ ∣ setMaskPoly B) := by
  have hz := pairsGcd_eq_zero_or_two_le A hok.1 hok.2.1
  rw [hok.2.2.2.1] at hz
  rcases hz with h0 | h2
  · exact Or.inl h0
  · refine Or.inr ⟨h2, ?_⟩
    by_contra hnc
    have h0 := pairsGcd_eq_zero h hok.2.2.1 (by rwa [hok.2.2.2.2])
    omega

private lemma mod_impossible {C : Finset (ZMod 1176)} (hC : C.card = 21) {p s : ℕ}
    (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ 1176)
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly C)
    (hbad : ∀ c < p, (s : ZMod p) * (c : ZMod p) = (21 : ZMod p) → 21 < s * c) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  have hsum : ∑ y ∈ Finset.range s, (C.filter fun a => a.val % s = y).card = 21 := by
    rw [← card_eq_sum_class_of_dvd hs C, hC]
  have hsc : (s : ZMod p) * (c.val : ZMod p) = (21 : ZMod p) := by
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

private lemma level_excl_zero {A B : Finset (ZMod 1176)} (h : ZMod.IsSpectralPair A B) (hB : B.card = 21)
    {p ep i d g : ℕ} (hp : p.Prime) (hpk : p ^ ep ∣ 1176) (hi : i ∈ Finset.Icc 1 ep)
    (hdi : p ^ i = d) (hg : g ≠ 1176) (hdiv : 1176 / g = d) (hnd : ¬ p ∣ 21) : pairsGcd A g = 0 := by
  classical
  refine pairsGcd_eq_zero h.symm hg fun hd => hnd ?_
  rw [hdiv, ← hdi] at hd
  have hcard := pow_card_levels_dvd (n := 1176) hp hpk B
  have hc1 : 1 ≤ (levels p ep B).card := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hd⟩⟩
  rw [← hB]
  simpa using (pow_dvd_pow p hc1).trans hcard

private lemma level_excl {A B : Finset (ZMod 1176)} (h : ZMod.IsSpectralPair A B) (hB : B.card = 21)
    {p ep i j d d2 g : ℕ} (hp : p.Prime) (hpk : p ^ ep ∣ 1176) (hi : i ∈ Finset.Icc 1 ep)
    (hj : j ∈ Finset.Icc 1 ep) (hij : i ≠ j) (hdi : p ^ i = d) (hdj : p ^ j = d2)
    (hg : g ≠ 1176) (hdiv : 1176 / g = d2) (hnd : ¬ p ^ 2 ∣ 21)
    (hd : cyclotomic d ℤ ∣ setMaskPoly B) : pairsGcd A g = 0 := by
  classical
  refine pairsGcd_eq_zero h.symm hg fun h2 => hnd ?_
  rw [hdiv, ← hdj] at h2
  rw [← hdi] at hd
  have hcard := pow_card_levels_dvd (n := 1176) hp hpk B
  have hc2 : 2 ≤ (levels p ep B).card := Finset.one_lt_card.2
    ⟨i, Finset.mem_filter.2 ⟨hi, hd⟩, j, Finset.mem_filter.2 ⟨hj, h2⟩, hij⟩
  rw [← hB]
  exact (pow_dvd_pow p hc2).trans hcard

theorem twentyOne_false {A B : Finset (ZMod 1176)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 21) (hB : B.card = 21) (hC0 : ∃ d ∈ ({2, 4, 7, 8, 14, 28, 56} : Finset ℕ), 2 ≤ pairsGcd A (1176 / d)) (hC1 : ∃ d ∈ ({2, 4, 8, 49, 98, 196, 392} : Finset ℕ), 2 ≤ pairsGcd A (1176 / d)) : False := by
  have zA2_0 : pairsGcd A 588 = 0 := level_excl_zero h hB (p := 2) (ep := 3) (i := 1) (d := 2) (g := 588) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zA4_0 : pairsGcd A 294 = 0 := level_excl_zero h hB (p := 2) (ep := 3) (i := 2) (d := 4) (g := 294) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zA8_0 : pairsGcd A 147 = 0 := level_excl_zero h hB (p := 2) (ep := 3) (i := 3) (d := 8) (g := 147) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zB2_0 : pairsGcd B 588 = 0 := level_excl_zero h.symm hA (p := 2) (ep := 3) (i := 1) (d := 2) (g := 588) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zB4_0 : pairsGcd B 294 = 0 := level_excl_zero h.symm hA (p := 2) (ep := 3) (i := 2) (d := 4) (g := 294) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zB8_0 : pairsGcd B 147 = 0 := level_excl_zero h.symm hA (p := 2) (ep := 3) (i := 3) (d := 8) (g := 147) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases split_pairs h.symm (d := 3) (g := 392) (by decide) with zA3_0 | ⟨uA3_0, phiB3_0⟩
  ·
    rcases split_pairs h.symm (d := 6) (g := 196) (by decide) with zA6_1 | ⟨uA6_1, phiB6_1⟩
    ·
      rcases split_pairs h.symm (d := 7) (g := 168) (by decide) with zA7_2 | ⟨uA7_2, phiB7_2⟩
      ·
        rcases split_pairs h (d := 1176) (g := 1) (by decide) with zB1176_3 | ⟨uB1176_3, phiA1176_3⟩
        ·
          rcases split_pairs h (d := 392) (g := 3) (by decide) with zB392_4 | ⟨uB392_4, phiA392_4⟩
          ·
            rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_5 | ⟨uB588_5, phiA588_5⟩
            ·
              rcases split_pairs h.symm (d := 12) (g := 98) (by decide) with zA12_6 | ⟨uA12_6, phiB12_6⟩
              ·
                rcases split_pairs h (d := 196) (g := 6) (by decide) with zB196_7 | ⟨uB196_7, phiA196_7⟩
                ·
                  rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_8 | ⟨uB294_8, phiA294_8⟩
                  ·
                    rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_9 | ⟨uA14_9, phiB14_9⟩
                    ·
                      rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_10 | ⟨uB147_10, phiA147_10⟩
                      ·
                        rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_11 | ⟨uA21_11, phiB21_11⟩
                        ·
                          rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_12 | ⟨uA24_12, phiB24_12⟩
                          ·
                            rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_13 | ⟨uB98_13, phiA98_13⟩
                            ·
                              rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_14 | ⟨uA28_14, phiB28_14⟩
                              ·
                                rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_15 | ⟨uB49_15, phiA49_15⟩
                                ·
                                  rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_16 | ⟨uA56_16, phiB56_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_14) (holds_cons (holds_zA56 zA56_16) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_206
                                  ·
                                    rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_17 | ⟨uA392_17, phiB392_17⟩
                                    ·
                                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_14) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_16) (holds_cons (holds_zA392 zA392_17) (holds_nil)))))))))))) l_205
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨3, phiB56_16⟩, ⟨3, phiB392_17⟩⟩) (by decide +kernel)
                                ·
                                  have zxB7_15 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_15
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_15) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_9 zA4_0 zA28_14) (holds_nil))) l_204
                              ·
                                rcases split_pairs h (d := 84) (g := 14) (by decide) with zB84_15 | ⟨uB84_15, phiA84_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_zB2 zB2_0) (holds_cons (holds_zB4 zB4_0) (holds_cons (holds_pB14 hB) (holds_cons (holds_qB28 hB phiB28_14) (holds_cons (holds_pB56 hB) (holds_cons (holds_pB84 hB) (holds_cons (holds_zB84 zB84_15) (holds_cons (holds_zB98 zB98_13) (holds_cons (holds_pB147 hB) (holds_cons (holds_zB147 zB147_10) (holds_cons (holds_pB168 hB) (holds_cons (holds_zB196 zB196_7) (holds_cons (holds_pB294 hB) (holds_cons (holds_zB294 zB294_8) (holds_cons (holds_zB392 zB392_4) (holds_cons (holds_zB588 zB588_5) (holds_cons (holds_zB1176 zB1176_3) (holds_cons (holds_fB7_2 h hA hB) (holds_cons (holds_sB56_2_4_8 hB zB2_0 zB4_0 zB8_0) (holds_nil))))))))))))))))))))) l_203
                                ·
                                  rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_16 | ⟨uA49_16, phiB49_16⟩
                                  ·
                                    rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_17 | ⟨uA98_17, phiB98_17⟩
                                    ·
                                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_16 zA2_0 zA14_9 zA98_17) (holds_nil))) l_202
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨2, phiB28_14⟩, ⟨1, phiB98_17⟩⟩) (by decide +kernel)
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨2, phiB28_14⟩, ⟨0, phiB49_16⟩⟩) (by decide +kernel)
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_12) (holds_cons (holds_qA98 hA phiA98_13) (holds_cons (holds_sA84_7_3_21 hA zA7_2 zA3_0 zA21_11) (holds_nil))))) l_201
                          ·
                            rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_13 | ⟨uA28_13, phiB28_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_15 | ⟨uA56_15, phiB56_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_zA56 zA56_15) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_200
                                ·
                                  rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_16 | ⟨uA392_16, phiB392_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_15) (holds_cons (holds_zA392 zA392_16) (holds_nil)))))))))))) l_199
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨3, phiB56_15⟩, ⟨3, phiB392_16⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_14) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_9 zA4_0 zA28_13) (holds_nil))) l_198
                            ·
                              rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_14 | ⟨uA49_14, phiB49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_15 | ⟨uA98_15, phiB98_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_14 zA2_0 zA14_9 zA98_15) (holds_nil))) l_197
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨2, phiB28_13⟩, ⟨1, phiB98_15⟩⟩) (by decide +kernel)
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_13⟩, ⟨0, phiB49_14⟩⟩) (by decide +kernel)
                        ·
                          rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_12 | ⟨uA24_12, phiB24_12⟩
                          ·
                            rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_13 | ⟨uB98_13, phiA98_13⟩
                            ·
                              rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_14 | ⟨uA28_14, phiB28_14⟩
                              ·
                                rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_15 | ⟨uB49_15, phiA49_15⟩
                                ·
                                  rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_16 | ⟨uA56_16, phiB56_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_14) (holds_cons (holds_zA56 zA56_16) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_196
                                  ·
                                    rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_17 | ⟨uA392_17, phiB392_17⟩
                                    ·
                                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_14) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_16) (holds_cons (holds_zA392 zA392_17) (holds_nil)))))))))))) l_195
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨3, phiB56_16⟩, ⟨3, phiB392_17⟩⟩) (by decide +kernel)
                                ·
                                  have zxB7_15 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_15
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_15) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_9 zA4_0 zA28_14) (holds_nil))) l_194
                              ·
                                rcases split_pairs h (d := 84) (g := 14) (by decide) with zB84_15 | ⟨uB84_15, phiA84_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_zB2 zB2_0) (holds_cons (holds_zB4 zB4_0) (holds_cons (holds_pB14 hB) (holds_cons (holds_qB21 hB phiB21_11) (holds_cons (holds_qB28 hB phiB28_14) (holds_cons (holds_pB56 hB) (holds_cons (holds_pB84 hB) (holds_cons (holds_zB84 zB84_15) (holds_cons (holds_zB98 zB98_13) (holds_cons (holds_pB147 hB) (holds_cons (holds_zB147 zB147_10) (holds_cons (holds_pB168 hB) (holds_cons (holds_pB196 hB) (holds_cons (holds_zB196 zB196_7) (holds_cons (holds_pB294 hB) (holds_cons (holds_zB294 zB294_8) (holds_cons (holds_zB392 zB392_4) (holds_cons (holds_zB588 zB588_5) (holds_cons (holds_zB1176 zB1176_3) (holds_cons (holds_fB7_2 h hA hB) (holds_nil)))))))))))))))))))))) l_193
                                ·
                                  rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_16 | ⟨uA49_16, phiB49_16⟩
                                  ·
                                    rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_17 | ⟨uA98_17, phiB98_17⟩
                                    ·
                                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_16 zA2_0 zA14_9 zA98_17) (holds_nil))) l_192
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨2, phiB28_14⟩, ⟨1, phiB98_17⟩⟩) (by decide +kernel)
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨2, phiB28_14⟩, ⟨0, phiB49_16⟩⟩) (by decide +kernel)
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_12) (holds_cons (holds_qA98 hA phiA98_13) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_9) (holds_nil))))) l_191
                          ·
                            rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_13 | ⟨uA28_13, phiB28_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_15 | ⟨uA56_15, phiB56_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_zA56 zA56_15) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_190
                                ·
                                  rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_16 | ⟨uA392_16, phiB392_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_15) (holds_cons (holds_zA392 zA392_16) (holds_nil)))))))))))) l_189
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨3, phiB56_15⟩, ⟨3, phiB392_16⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_14) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_9 zA4_0 zA28_13) (holds_nil))) l_188
                            ·
                              rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_14 | ⟨uA49_14, phiB49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_15 | ⟨uA98_15, phiB98_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_14 zA2_0 zA14_9 zA98_15) (holds_nil))) l_187
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨2, phiB28_13⟩, ⟨1, phiB98_15⟩⟩) (by decide +kernel)
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_13⟩, ⟨0, phiB49_14⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_pA2 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_6) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_9) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_pA98 hA) (holds_cons (holds_qA147 hA phiA147_10) (holds_cons (holds_sA56_7_2_14 hA zA7_2 zA2_0 zA14_9) (holds_cons (holds_eA4 hA) (holds_nil)))))))))))))))) l_186
                    ·
                      rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_10 | ⟨uA49_10, phiB49_10⟩
                      ·
                        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_11 | ⟨uA98_11, phiB98_11⟩
                        ·
                          rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_12 | ⟨uA196_12, phiB196_12⟩
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_10) (holds_cons (holds_zA98 zA98_11) (holds_cons (holds_zA196 zA196_12) (holds_cons (holds_zA392 zA392_13) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_185
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨1, phiB14_9⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨1, phiB14_9⟩, ⟨2, phiB196_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨1, phiB14_9⟩, ⟨1, phiB98_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_9⟩, ⟨0, phiB49_10⟩⟩) (by decide +kernel)
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA2 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA12 zA12_6) (holds_cons (holds_pA14 hA) (holds_cons (holds_qA294 hA phiA294_8) (holds_cons (holds_sA28_7 hA zA7_2) (holds_nil))))))))) l_184
                ·
                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_6) (holds_cons (holds_qA196 hA phiA196_7) (holds_cons (holds_sA42_7 hA zA7_2) (holds_nil))))) l_183
              ·
                rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_7 | ⟨uA14_7, phiB14_7⟩
                ·
                  rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_8 | ⟨uB294_8, phiA294_8⟩
                  ·
                    rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_9 | ⟨uA21_9, phiB21_9⟩
                    ·
                      rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_10 | ⟨uA24_10, phiB24_10⟩
                      ·
                        rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_11 | ⟨uB98_11, phiA98_11⟩
                        ·
                          rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_12 | ⟨uB147_12, phiA147_12⟩
                          ·
                            rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_13 | ⟨uA28_13, phiB28_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_15 | ⟨uA56_15, phiB56_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_zA56 zA56_15) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_182
                                ·
                                  rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_16 | ⟨uA392_16, phiB392_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_15) (holds_cons (holds_zA392 zA392_16) (holds_nil)))))))))))) l_181
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨3, phiB56_15⟩, ⟨3, phiB392_16⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_14) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_13) (holds_nil))) l_180
                            ·
                              rcases split_pairs h (d := 28) (g := 42) (by decide) with zB28_14 | ⟨uB28_14, phiA28_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_pB4 hB) (holds_cons (holds_zB4 zB4_0) (holds_cons (holds_qB12 hB phiB12_6) (holds_cons (holds_pB14 hB) (holds_cons (holds_pB21 hB) (holds_cons (holds_qB28 hB phiB28_13) (holds_cons (holds_zB28 zB28_14) (holds_cons (holds_pB42 hB) (holds_cons (holds_zB147 zB147_12) (holds_cons (holds_zB294 zB294_8) (holds_cons (holds_zB392 zB392_4) (holds_cons (holds_zB1176 zB1176_3) (holds_nil)))))))))))))) l_179
                              ·
                                rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_15 | ⟨uA49_15, phiB49_15⟩
                                ·
                                  rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_16 | ⟨uA98_16, phiB98_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_15 zA2_0 zA14_7 zA98_16) (holds_nil))) l_178
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨2, phiB28_13⟩, ⟨1, phiB98_16⟩⟩) (by decide +kernel)
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨2, phiB28_13⟩, ⟨0, phiB49_15⟩⟩) (by decide +kernel)
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA4 hA) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA147 hA phiA147_12) (holds_cons (holds_pA196 hA) (holds_cons (holds_sA84_7_3_21 hA zA7_2 zA3_0 zA21_9) (holds_nil))))))))))))) l_177
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_qA98 hA phiA98_11) (holds_cons (holds_sA84_7_3_21 hA zA7_2 zA3_0 zA21_9) (holds_nil))))) l_176
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_12 | ⟨uA28_12, phiB28_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_175
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_174
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_13 | ⟨uA49_13, phiB49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_14 | ⟨uA98_14, phiB98_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_13 zA2_0 zA14_7 zA98_14) (holds_nil))) l_173
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_12⟩, ⟨1, phiB98_14⟩⟩) (by decide +kernel)
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_12⟩, ⟨0, phiB49_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_uA12 uA12_6) (holds_cons (holds_uA24 uA24_10) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_3_21 hA zA7_2 zA3_0 zA21_9) (holds_nil))))) l_172
                    ·
                      rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_10 | ⟨uA24_10, phiB24_10⟩
                      ·
                        rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_11 | ⟨uB98_11, phiA98_11⟩
                        ·
                          rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_12 | ⟨uB147_12, phiA147_12⟩
                          ·
                            rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_13 | ⟨uA28_13, phiB28_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_15 | ⟨uA56_15, phiB56_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_zA56 zA56_15) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_171
                                ·
                                  rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_16 | ⟨uA392_16, phiB392_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_15) (holds_cons (holds_zA392 zA392_16) (holds_nil)))))))))))) l_170
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨3, phiB56_15⟩, ⟨3, phiB392_16⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_14) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_13) (holds_nil))) l_169
                            ·
                              rcases split_pairs h (d := 28) (g := 42) (by decide) with zB28_14 | ⟨uB28_14, phiA28_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_pB4 hB) (holds_cons (holds_zB4 zB4_0) (holds_cons (holds_qB12 hB phiB12_6) (holds_cons (holds_pB14 hB) (holds_cons (holds_qB21 hB phiB21_9) (holds_cons (holds_qB28 hB phiB28_13) (holds_cons (holds_zB28 zB28_14) (holds_cons (holds_pB42 hB) (holds_cons (holds_zB147 zB147_12) (holds_cons (holds_zB294 zB294_8) (holds_cons (holds_zB392 zB392_4) (holds_cons (holds_zB1176 zB1176_3) (holds_nil)))))))))))))) l_168
                              ·
                                rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_15 | ⟨uA49_15, phiB49_15⟩
                                ·
                                  rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_16 | ⟨uA98_16, phiB98_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_15 zA2_0 zA14_7 zA98_16) (holds_nil))) l_167
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨2, phiB28_13⟩, ⟨1, phiB98_16⟩⟩) (by decide +kernel)
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨2, phiB28_13⟩, ⟨0, phiB49_15⟩⟩) (by decide +kernel)
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA4 hA) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA147 hA phiA147_12) (holds_cons (holds_pA196 hA) (holds_cons (holds_sA28_7_2_14 hA zA7_2 zA2_0 zA14_7) (holds_nil))))))))))))) l_166
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_qA98 hA phiA98_11) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_7) (holds_nil))))) l_165
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_12 | ⟨uB49_12, phiA49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_164
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_163
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            have zxB7_12 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_12
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_12) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_11) (holds_nil))) l_162
                        ·
                          rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_12 | ⟨uA49_12, phiB49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_13 | ⟨uA98_13, phiB98_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_12 zA2_0 zA14_7 zA98_13) (holds_nil))) l_161
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_12⟩⟩) (by decide +kernel)
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA196 hA) (holds_cons (holds_qA294 hA phiA294_8) (holds_cons (holds_sA28_7_2_14 hA zA7_2 zA2_0 zA14_7) (holds_nil))))))))))))) l_160
                ·
                  rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_8 | ⟨uA49_8, phiB49_8⟩
                  ·
                    rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_9 | ⟨uA98_9, phiB98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_10 | ⟨uA196_10, phiB196_10⟩
                      ·
                        rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_11 | ⟨uA392_11, phiB392_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_8) (holds_cons (holds_zA98 zA98_9) (holds_cons (holds_zA196 zA196_10) (holds_cons (holds_zA392 zA392_11) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_159
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨1, phiB14_7⟩, ⟨3, phiB392_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_7⟩, ⟨2, phiB196_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB14_7⟩, ⟨1, phiB98_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB14_7⟩, ⟨0, phiB49_8⟩⟩) (by decide +kernel)
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA24 hA) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_pA168 hA) (holds_cons (holds_qA588 hA phiA588_5) (holds_nil)))))))))))) l_158
          ·
            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_qA392 hA phiA392_4) (holds_cons (holds_sA21_7 hA zA7_2) (holds_nil))))) l_157
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_qA1176 hA phiA1176_3) (holds_nil))))))) l_156
      ·
        have zxA49_2 : pairsGcd A 24 = 0 := level_excl h hB (p := 7) (ep := 2) (i := 1) (j := 2) (d := 7) (d2 := 49) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiB7_2
        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_3 | ⟨uA98_3, phiB98_3⟩
        ·
          rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_4 | ⟨uA196_4, phiB196_4⟩
          ·
            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_5 | ⟨uA392_5, phiB392_5⟩
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zxA49_2) (holds_cons (holds_zA98 zA98_3) (holds_cons (holds_zA196 zA196_4) (holds_cons (holds_zA392 zA392_5) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_155
            ·
              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                    exact ⟨⟨0, phiB7_2⟩, ⟨3, phiB392_5⟩⟩) (by decide +kernel)
          ·
            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                  exact ⟨⟨0, phiB7_2⟩, ⟨2, phiB196_4⟩⟩) (by decide +kernel)
        ·
          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                exact ⟨⟨0, phiB7_2⟩, ⟨1, phiB98_3⟩⟩) (by decide +kernel)
    ·
      rcases split_pairs h.symm (d := 7) (g := 168) (by decide) with zA7_2 | ⟨uA7_2, phiB7_2⟩
      ·
        rcases split_pairs h (d := 1176) (g := 1) (by decide) with zB1176_3 | ⟨uB1176_3, phiA1176_3⟩
        ·
          rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_4 | ⟨uB588_4, phiA588_4⟩
          ·
            rcases split_pairs h.symm (d := 12) (g := 98) (by decide) with zA12_5 | ⟨uA12_5, phiB12_5⟩
            ·
              rcases split_pairs h (d := 196) (g := 6) (by decide) with zB196_6 | ⟨uB196_6, phiA196_6⟩
              ·
                rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_7 | ⟨uA14_7, phiB14_7⟩
                ·
                  rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_8 | ⟨uB294_8, phiA294_8⟩
                  ·
                    rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_9 | ⟨uA21_9, phiB21_9⟩
                    ·
                      rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_10 | ⟨uA24_10, phiB24_10⟩
                      ·
                        rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_11 | ⟨uB98_11, phiA98_11⟩
                        ·
                          rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_12 | ⟨uB147_12, phiA147_12⟩
                          ·
                            rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_13 | ⟨uA28_13, phiB28_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_15 | ⟨uA56_15, phiB56_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_zA56 zA56_15) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_154
                                ·
                                  rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_16 | ⟨uA392_16, phiB392_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_15) (holds_cons (holds_zA392 zA392_16) (holds_nil)))))))))))) l_153
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨3, phiB56_15⟩, ⟨3, phiB392_16⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_14) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_13) (holds_nil))) l_152
                            ·
                              rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_14 | ⟨uA49_14, phiB49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_15 | ⟨uA98_15, phiB98_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_14 zA2_0 zA14_7 zA98_15) (holds_nil))) l_151
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨2, phiB28_13⟩, ⟨1, phiB98_15⟩⟩) (by decide +kernel)
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_13⟩, ⟨0, phiB49_14⟩⟩) (by decide +kernel)
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA147 hA phiA147_12) (holds_nil))))))))))))) l_150
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_qA98 hA phiA98_11) (holds_cons (holds_sA84_7_3_21 hA zA7_2 zA3_0 zA21_9) (holds_nil))))) l_149
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_12 | ⟨uA28_12, phiB28_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_148
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_147
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_13 | ⟨uA49_13, phiB49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_14 | ⟨uA98_14, phiB98_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_13 zA2_0 zA14_7 zA98_14) (holds_nil))) l_146
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_12⟩, ⟨1, phiB98_14⟩⟩) (by decide +kernel)
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_12⟩, ⟨0, phiB49_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_uA6 uA6_1) (holds_cons (holds_uA24 uA24_10) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_3_21 hA zA7_2 zA3_0 zA21_9) (holds_nil))))) l_145
                    ·
                      rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_10 | ⟨uA24_10, phiB24_10⟩
                      ·
                        rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_11 | ⟨uB98_11, phiA98_11⟩
                        ·
                          rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_12 | ⟨uB147_12, phiA147_12⟩
                          ·
                            rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_13 | ⟨uA28_13, phiB28_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_15 | ⟨uA56_15, phiB56_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_zA56 zA56_15) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_144
                                ·
                                  rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_16 | ⟨uA392_16, phiB392_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_13) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_15) (holds_cons (holds_zA392 zA392_16) (holds_nil)))))))))))) l_143
                                  ·
                                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                          exact ⟨⟨3, phiB56_15⟩, ⟨3, phiB392_16⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_14) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_13) (holds_nil))) l_142
                            ·
                              rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_14 | ⟨uA49_14, phiB49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_15 | ⟨uA98_15, phiB98_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_14 zA2_0 zA14_7 zA98_15) (holds_nil))) l_141
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨2, phiB28_13⟩, ⟨1, phiB98_15⟩⟩) (by decide +kernel)
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_13⟩, ⟨0, phiB49_14⟩⟩) (by decide +kernel)
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA147 hA phiA147_12) (holds_nil))))))))))))) l_140
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_qA98 hA phiA98_11) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_7) (holds_nil))))) l_139
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_12 | ⟨uB49_12, phiA49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_138
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_137
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            have zxB7_12 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_12
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_12) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_11) (holds_nil))) l_136
                        ·
                          rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_12 | ⟨uA49_12, phiB49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_13 | ⟨uA98_13, phiB98_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_12 zA2_0 zA14_7 zA98_13) (holds_nil))) l_135
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_12⟩⟩) (by decide +kernel)
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA294 hA phiA294_8) (holds_nil))))))))))))) l_134
                ·
                  rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_8 | ⟨uA49_8, phiB49_8⟩
                  ·
                    rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_9 | ⟨uA98_9, phiB98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_10 | ⟨uA196_10, phiB196_10⟩
                      ·
                        rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_11 | ⟨uA392_11, phiB392_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_8) (holds_cons (holds_zA98 zA98_9) (holds_cons (holds_zA196 zA196_10) (holds_cons (holds_zA392 zA392_11) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_133
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨1, phiB14_7⟩, ⟨3, phiB392_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_7⟩, ⟨2, phiB196_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB14_7⟩, ⟨1, phiB98_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB14_7⟩, ⟨0, phiB49_8⟩⟩) (by decide +kernel)
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_5) (holds_cons (holds_qA196 hA phiA196_6) (holds_cons (holds_sA42_7 hA zA7_2) (holds_nil))))) l_132
            ·
              rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_6 | ⟨uA14_6, phiB14_6⟩
              ·
                rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_7 | ⟨uA21_7, phiB21_7⟩
                ·
                  rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_8 | ⟨uB49_8, phiA49_8⟩
                  ·
                    rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_9 | ⟨uA24_9, phiB24_9⟩
                    ·
                      rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_10 | ⟨uB98_10, phiA98_10⟩
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_131
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_130
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          rcases split_pairs h (d := 84) (g := 14) (by decide) with zB84_12 | ⟨uB84_12, phiA84_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zB2 zB2_0) (holds_cons (holds_zB4 zB4_0) (holds_cons (holds_qB12 hB phiB12_5) (holds_cons (holds_qB28 hB phiB28_11) (holds_cons (holds_zB49 zB49_8) (holds_cons (holds_zB84 zB84_12) (holds_cons (holds_zB98 zB98_10) (holds_cons (holds_pB147 hB) (holds_cons (holds_pB196 hB) (holds_cons (holds_pB294 hB) (holds_cons (holds_zB588 zB588_4) (holds_cons (holds_rB3_2 hB ⟨1, phiB6_1⟩) (holds_nil))))))))))))) l_129
                          ·
                            rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_13 | ⟨uA49_13, phiB49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_14 | ⟨uA98_14, phiB98_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_13 zA2_0 zA14_6 zA98_14) (holds_nil))) l_128
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_14⟩⟩) (by decide +kernel)
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_13⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_9) (holds_cons (holds_qA98 hA phiA98_10) (holds_cons (holds_sA84_7_3_21 hA zA7_2 zA3_0 zA21_7) (holds_nil))))) l_127
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_11 | ⟨uA56_11, phiB56_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_126
                        ·
                          rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_12 | ⟨uA392_12, phiB392_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_11) (holds_cons (holds_zA392 zA392_12) (holds_nil)))))))))))) l_125
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB56_11⟩, ⟨3, phiB392_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_6 zA98_12) (holds_nil))) l_124
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                  ·
                    have zxB7_8 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_8
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_uA6 uA6_1) (holds_cons (holds_uA12 uA12_5) (holds_cons (holds_qA49 hA phiA49_8) (holds_cons (holds_sA168_7_3_21 hA zA7_2 zA3_0 zA21_7) (holds_nil))))) l_123
                ·
                  rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_8 | ⟨uA24_8, phiB24_8⟩
                  ·
                    rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_9 | ⟨uB98_9, phiA98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_122
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_121
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_10) (holds_nil))) l_120
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_6 zA98_12) (holds_nil))) l_119
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_8) (holds_cons (holds_qA98 hA phiA98_9) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil))))) l_118
                  ·
                    rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_9 | ⟨uA28_9, phiB28_9⟩
                    ·
                      rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_10 | ⟨uB49_10, phiA49_10⟩
                      ·
                        rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_11 | ⟨uA56_11, phiB56_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_9) (holds_cons (holds_zA56 zA56_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_117
                        ·
                          rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_12 | ⟨uA392_12, phiB392_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_9) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_11) (holds_cons (holds_zA392 zA392_12) (holds_nil)))))))))))) l_116
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB56_11⟩, ⟨3, phiB392_12⟩⟩) (by decide +kernel)
                      ·
                        have zxB7_10 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_10
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_10) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_9) (holds_nil))) l_115
                    ·
                      rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_10 | ⟨uA49_10, phiB49_10⟩
                      ·
                        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_11 | ⟨uA98_11, phiB98_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_10 zA2_0 zA14_6 zA98_11) (holds_nil))) l_114
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_9⟩, ⟨1, phiB98_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB28_9⟩, ⟨0, phiB49_10⟩⟩) (by decide +kernel)
              ·
                rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_7 | ⟨uA49_7, phiB49_7⟩
                ·
                  rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_8 | ⟨uA98_8, phiB98_8⟩
                  ·
                    rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_9 | ⟨uA196_9, phiB196_9⟩
                    ·
                      rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_10 | ⟨uA392_10, phiB392_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_7) (holds_cons (holds_zA98 zA98_8) (holds_cons (holds_zA196 zA196_9) (holds_cons (holds_zA392 zA392_10) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_113
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_6⟩, ⟨3, phiB392_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB14_6⟩, ⟨2, phiB196_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB14_6⟩, ⟨1, phiB98_8⟩⟩) (by decide +kernel)
                ·
                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                        exact ⟨⟨1, phiB14_6⟩, ⟨0, phiB49_7⟩⟩) (by decide +kernel)
          ·
            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_pA392 hA) (holds_cons (holds_qA588 hA phiA588_4) (holds_cons (holds_sA14_7 hA zA7_2) (holds_nil))))))))))))) l_112
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA3 zA3_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_qA1176 hA phiA1176_3) (holds_nil))))))) l_111
      ·
        have zxA49_2 : pairsGcd A 24 = 0 := level_excl h hB (p := 7) (ep := 2) (i := 1) (j := 2) (d := 7) (d2 := 49) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiB7_2
        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_3 | ⟨uA98_3, phiB98_3⟩
        ·
          rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_4 | ⟨uA196_4, phiB196_4⟩
          ·
            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_5 | ⟨uA392_5, phiB392_5⟩
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zxA49_2) (holds_cons (holds_zA98 zA98_3) (holds_cons (holds_zA196 zA196_4) (holds_cons (holds_zA392 zA392_5) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_110
            ·
              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                    exact ⟨⟨0, phiB7_2⟩, ⟨3, phiB392_5⟩⟩) (by decide +kernel)
          ·
            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                  exact ⟨⟨0, phiB7_2⟩, ⟨2, phiB196_4⟩⟩) (by decide +kernel)
        ·
          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                exact ⟨⟨0, phiB7_2⟩, ⟨1, phiB98_3⟩⟩) (by decide +kernel)
  ·
    rcases split_pairs h.symm (d := 6) (g := 196) (by decide) with zA6_1 | ⟨uA6_1, phiB6_1⟩
    ·
      rcases split_pairs h.symm (d := 7) (g := 168) (by decide) with zA7_2 | ⟨uA7_2, phiB7_2⟩
      ·
        rcases split_pairs h (d := 392) (g := 3) (by decide) with zB392_3 | ⟨uB392_3, phiA392_3⟩
        ·
          rcases split_pairs h.symm (d := 12) (g := 98) (by decide) with zA12_4 | ⟨uA12_4, phiB12_4⟩
          ·
            rcases split_pairs h (d := 196) (g := 6) (by decide) with zB196_5 | ⟨uB196_5, phiA196_5⟩
            ·
              rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_6 | ⟨uA14_6, phiB14_6⟩
              ·
                rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_7 | ⟨uA21_7, phiB21_7⟩
                ·
                  rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_8 | ⟨uA24_8, phiB24_8⟩
                  ·
                    rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_9 | ⟨uB98_9, phiA98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_109
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_108
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_10) (holds_nil))) l_107
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_6 zA98_12) (holds_nil))) l_106
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA21 zA21_7) (holds_cons (holds_zA24 zA24_8) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_qA98 hA phiA98_9) (holds_nil)))))))))) l_105
                  ·
                    rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_9 | ⟨uB294_9, phiA294_9⟩
                    ·
                      rcases split_pairs h (d := 1176) (g := 1) (by decide) with zB1176_10 | ⟨uB1176_10, phiA1176_10⟩
                      ·
                        rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_11 | ⟨uB588_11, phiA588_11⟩
                        ·
                          rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_12 | ⟨uA28_12, phiB28_12⟩
                          ·
                            rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_13 | ⟨uB49_13, phiA49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_14 | ⟨uA56_14, phiB56_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_zA56 zA56_14) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_104
                              ·
                                rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_15 | ⟨uA392_15, phiB392_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_14) (holds_cons (holds_zA392 zA392_15) (holds_nil)))))))))))) l_103
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨3, phiB56_14⟩, ⟨3, phiB392_15⟩⟩) (by decide +kernel)
                            ·
                              have zxB7_13 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_13
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_13) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_12) (holds_nil))) l_102
                          ·
                            rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_13 | ⟨uA49_13, phiB49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_14 | ⟨uA98_14, phiB98_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_13 zA2_0 zA14_6 zA98_14) (holds_nil))) l_101
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_12⟩, ⟨1, phiB98_14⟩⟩) (by decide +kernel)
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_12⟩, ⟨0, phiB49_13⟩⟩) (by decide +kernel)
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA24 uA24_8) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA588 hA phiA588_11) (holds_cons (holds_sA24_2_4_8 hA zA2_0 zA4_0 zA8_0) (holds_nil))))))))))) l_100
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_uA24 uA24_8) (holds_cons (holds_qA1176 hA phiA1176_10) (holds_cons (holds_sA24_2_4_8 hA zA2_0 zA4_0 zA8_0) (holds_cons (holds_sA42_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil))))))) l_99
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA24 uA24_8) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA294 hA phiA294_9) (holds_cons (holds_sA24_2_4_8 hA zA2_0 zA4_0 zA8_0) (holds_nil)))))))))))) l_98
                ·
                  rcases split_pairs h (d := 1176) (g := 1) (by decide) with zB1176_8 | ⟨uB1176_8, phiA1176_8⟩
                  ·
                    rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_9 | ⟨uB588_9, phiA588_9⟩
                    ·
                      rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_10 | ⟨uB294_10, phiA294_10⟩
                      ·
                        rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_11 | ⟨uA24_11, phiB24_11⟩
                        ·
                          rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_12 | ⟨uB98_12, phiA98_12⟩
                          ·
                            rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_13 | ⟨uB147_13, phiA147_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_15 | ⟨uA28_15, phiB28_15⟩
                                ·
                                  rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_16 | ⟨uA56_16, phiB56_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_15) (holds_cons (holds_zA56 zA56_16) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_97
                                  ·
                                    rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_17 | ⟨uA392_17, phiB392_17⟩
                                    ·
                                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_15) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_16) (holds_cons (holds_zA392 zA392_17) (holds_nil)))))))))))) l_96
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨3, phiB56_16⟩, ⟨3, phiB392_17⟩⟩) (by decide +kernel)
                                ·
                                  rcases split_pairs h (d := 84) (g := 14) (by decide) with zB84_16 | ⟨uB84_16, phiA84_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_pB2 hB) (holds_cons (holds_zB2 zB2_0) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_zB4 zB4_0) (holds_cons (holds_pB12 hB) (holds_cons (holds_qB28 hB phiB28_15) (holds_cons (holds_zB49 zB49_14) (holds_cons (holds_zB84 zB84_16) (holds_cons (holds_zB98 zB98_12) (holds_cons (holds_zB147 zB147_13) (holds_cons (holds_pB294 hB) (holds_cons (holds_zB294 zB294_10) (holds_cons (holds_zB588 zB588_9) (holds_cons (holds_zB1176 zB1176_8) (holds_cons (holds_sB24_2_4_8 hB zB2_0 zB4_0 zB8_0) (holds_nil))))))))))))))))) l_95
                                  ·
                                    rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_17 | ⟨uA49_17, phiB49_17⟩
                                    ·
                                      rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_18 | ⟨uA98_18, phiB98_18⟩
                                      ·
                                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_17 zA2_0 zA14_6 zA98_18) (holds_nil))) l_94
                                      ·
                                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                              exact ⟨⟨2, phiB28_15⟩, ⟨1, phiB98_18⟩⟩) (by decide +kernel)
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨2, phiB28_15⟩, ⟨0, phiB49_17⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB21 hB phiB21_7) (holds_cons (holds_uB49 uB49_14) (holds_cons (holds_zB147 zB147_13) (holds_cons (holds_zB294 zB294_10) (holds_cons (holds_zB588 zB588_9) (holds_cons (holds_zB1176 zB1176_8) (holds_nil)))))))) l_93
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_zA24 zA24_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA147 hA phiA147_13) (holds_cons (holds_sA21_7 hA zA7_2) (holds_nil))))))))))))) l_92
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_11) (holds_cons (holds_qA98 hA phiA98_12) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil))))) l_91
                        ·
                          rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_12 | ⟨uA28_12, phiB28_12⟩
                          ·
                            rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_13 | ⟨uB49_13, phiA49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_14 | ⟨uA56_14, phiB56_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_zA56 zA56_14) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_90
                              ·
                                rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_15 | ⟨uA392_15, phiB392_15⟩
                                ·
                                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_12) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_14) (holds_cons (holds_zA392 zA392_15) (holds_nil)))))))))))) l_89
                                ·
                                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                        exact ⟨⟨3, phiB56_14⟩, ⟨3, phiB392_15⟩⟩) (by decide +kernel)
                            ·
                              have zxB7_13 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_13
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_13) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_12) (holds_nil))) l_88
                          ·
                            rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_13 | ⟨uA49_13, phiB49_13⟩
                            ·
                              rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_14 | ⟨uA98_14, phiB98_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_13 zA2_0 zA14_6 zA98_14) (holds_nil))) l_87
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨2, phiB28_12⟩, ⟨1, phiB98_14⟩⟩) (by decide +kernel)
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_12⟩, ⟨0, phiB49_13⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA294 hA phiA294_10) (holds_cons (holds_sA21_7 hA zA7_2) (holds_nil))))))))))))) l_86
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA588 hA phiA588_9) (holds_cons (holds_sA21_7 hA zA7_2) (holds_nil))))))))))) l_85
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_qA1176 hA phiA1176_8) (holds_cons (holds_sA21_7 hA zA7_2) (holds_cons (holds_sA42_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil)))))) l_84
              ·
                rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_7 | ⟨uA49_7, phiB49_7⟩
                ·
                  rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_8 | ⟨uA98_8, phiB98_8⟩
                  ·
                    rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_9 | ⟨uA196_9, phiB196_9⟩
                    ·
                      rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_10 | ⟨uA392_10, phiB392_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_7) (holds_cons (holds_zA98 zA98_8) (holds_cons (holds_zA196 zA196_9) (holds_cons (holds_zA392 zA392_10) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_83
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_6⟩, ⟨3, phiB392_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB14_6⟩, ⟨2, phiB196_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB14_6⟩, ⟨1, phiB98_8⟩⟩) (by decide +kernel)
                ·
                  exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                    (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                        exact ⟨⟨1, phiB14_6⟩, ⟨0, phiB49_7⟩⟩) (by decide +kernel)
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_qA196 hA phiA196_5) (holds_cons (holds_sA42_7 hA zA7_2) (holds_nil))))) l_82
          ·
            rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_5 | ⟨uB588_5, phiA588_5⟩
            ·
              rcases split_pairs h (d := 1176) (g := 1) (by decide) with zB1176_6 | ⟨uB1176_6, phiA1176_6⟩
              ·
                rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_7 | ⟨uA14_7, phiB14_7⟩
                ·
                  rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_8 | ⟨uA21_8, phiB21_8⟩
                  ·
                    rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_9 | ⟨uA24_9, phiB24_9⟩
                    ·
                      rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_10 | ⟨uB98_10, phiA98_10⟩
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_12 | ⟨uB49_12, phiA49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_81
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_80
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            have zxB7_12 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_12
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_12) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_11) (holds_nil))) l_79
                        ·
                          rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_12 | ⟨uA49_12, phiB49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_13 | ⟨uA98_13, phiB98_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_12 zA2_0 zA14_7 zA98_13) (holds_nil))) l_78
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_12⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA21 zA21_8) (holds_cons (holds_zA24 zA24_9) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_qA98 hA phiA98_10) (holds_nil)))))))))) l_77
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_76
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_75
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_10) (holds_nil))) l_74
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_7 zA98_12) (holds_nil))) l_73
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                  ·
                    rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_9 | ⟨uA24_9, phiB24_9⟩
                    ·
                      rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_10 | ⟨uB98_10, phiA98_10⟩
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_12 | ⟨uB49_12, phiA49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_72
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_71
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            have zxB7_12 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_12
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_12) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_11) (holds_nil))) l_70
                        ·
                          rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_12 | ⟨uA49_12, phiB49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_13 | ⟨uA98_13, phiB98_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_12 zA2_0 zA14_7 zA98_13) (holds_nil))) l_69
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_12⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_9) (holds_cons (holds_qA98 hA phiA98_10) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_7) (holds_nil))))) l_68
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_67
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_7) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_66
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_7 zA4_0 zA28_10) (holds_nil))) l_65
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_7 zA98_12) (holds_nil))) l_64
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                ·
                  rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_8 | ⟨uA49_8, phiB49_8⟩
                  ·
                    rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_9 | ⟨uA98_9, phiB98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_10 | ⟨uA196_10, phiB196_10⟩
                      ·
                        rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_11 | ⟨uA392_11, phiB392_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_8) (holds_cons (holds_zA98 zA98_9) (holds_cons (holds_zA196 zA196_10) (holds_cons (holds_zA392 zA392_11) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_63
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨1, phiB14_7⟩, ⟨3, phiB392_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_7⟩, ⟨2, phiB196_10⟩⟩) (by decide +kernel)
                    ·
                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                            exact ⟨⟨1, phiB14_7⟩, ⟨1, phiB98_9⟩⟩) (by decide +kernel)
                  ·
                    exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                      (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                          exact ⟨⟨1, phiB14_7⟩, ⟨0, phiB49_8⟩⟩) (by decide +kernel)
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA12 hA) (holds_cons (holds_uA12 uA12_4) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA1176 hA phiA1176_6) (holds_cons (holds_sA12_2_4 hA zA2_0 zA4_0) (holds_nil)))))))))))) l_62
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_uA12 uA12_4) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA24 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA168 hA) (holds_cons (holds_qA588 hA phiA588_5) (holds_cons (holds_sA12_2_4 hA zA2_0 zA4_0) (holds_nil))))))))))))) l_61
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA6 zA6_1) (holds_cons (holds_qA392 hA phiA392_3) (holds_cons (holds_sA21_7 hA zA7_2) (holds_nil))))) l_60
      ·
        have zxA49_2 : pairsGcd A 24 = 0 := level_excl h hB (p := 7) (ep := 2) (i := 1) (j := 2) (d := 7) (d2 := 49) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiB7_2
        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_3 | ⟨uA98_3, phiB98_3⟩
        ·
          rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_4 | ⟨uA196_4, phiB196_4⟩
          ·
            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_5 | ⟨uA392_5, phiB392_5⟩
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zxA49_2) (holds_cons (holds_zA98 zA98_3) (holds_cons (holds_zA196 zA196_4) (holds_cons (holds_zA392 zA392_5) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_59
            ·
              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                    exact ⟨⟨0, phiB7_2⟩, ⟨3, phiB392_5⟩⟩) (by decide +kernel)
          ·
            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                  exact ⟨⟨0, phiB7_2⟩, ⟨2, phiB196_4⟩⟩) (by decide +kernel)
        ·
          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                exact ⟨⟨0, phiB7_2⟩, ⟨1, phiB98_3⟩⟩) (by decide +kernel)
    ·
      rcases split_pairs h.symm (d := 7) (g := 168) (by decide) with zA7_2 | ⟨uA7_2, phiB7_2⟩
      ·
        rcases split_pairs h (d := 1176) (g := 1) (by decide) with zB1176_3 | ⟨uB1176_3, phiA1176_3⟩
        ·
          rcases split_pairs h.symm (d := 12) (g := 98) (by decide) with zA12_4 | ⟨uA12_4, phiB12_4⟩
          ·
            rcases split_pairs h (d := 196) (g := 6) (by decide) with zB196_5 | ⟨uB196_5, phiA196_5⟩
            ·
              rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_6 | ⟨uA14_6, phiB14_6⟩
              ·
                rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_7 | ⟨uA21_7, phiB21_7⟩
                ·
                  rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_8 | ⟨uA24_8, phiB24_8⟩
                  ·
                    rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_9 | ⟨uB98_9, phiA98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_58
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_57
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_10) (holds_nil))) l_56
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_6 zA98_12) (holds_nil))) l_55
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA21 zA21_7) (holds_cons (holds_zA24 zA24_8) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_qA98 hA phiA98_9) (holds_nil)))))))))) l_54
                  ·
                    rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_9 | ⟨uB294_9, phiA294_9⟩
                    ·
                      rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_10 | ⟨uB588_10, phiA588_10⟩
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_12 | ⟨uB49_12, phiA49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_53
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_52
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            have zxB7_12 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_12
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_12) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_11) (holds_nil))) l_51
                        ·
                          rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_12 | ⟨uA49_12, phiB49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_13 | ⟨uA98_13, phiB98_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_12 zA2_0 zA14_6 zA98_13) (holds_nil))) l_50
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_12⟩⟩) (by decide +kernel)
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA24 uA24_8) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA588 hA phiA588_10) (holds_cons (holds_sA24_2_4_8 hA zA2_0 zA4_0 zA8_0) (holds_nil))))))))))) l_49
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA24 uA24_8) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA294 hA phiA294_9) (holds_cons (holds_sA24_2_4_8 hA zA2_0 zA4_0 zA8_0) (holds_nil)))))))))))) l_48
                ·
                  rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_8 | ⟨uB588_8, phiA588_8⟩
                  ·
                    rcases split_pairs h (d := 294) (g := 4) (by decide) with zB294_9 | ⟨uB294_9, phiA294_9⟩
                    ·
                      rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_10 | ⟨uA24_10, phiB24_10⟩
                      ·
                        rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_11 | ⟨uB98_11, phiA98_11⟩
                        ·
                          rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_12 | ⟨uB147_12, phiA147_12⟩
                          ·
                            rcases split_pairs h (d := 392) (g := 3) (by decide) with zB392_13 | ⟨uB392_13, phiA392_13⟩
                            ·
                              rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_14 | ⟨uB49_14, phiA49_14⟩
                              ·
                                rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_15 | ⟨uA28_15, phiB28_15⟩
                                ·
                                  rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_16 | ⟨uA56_16, phiB56_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_15) (holds_cons (holds_zA56 zA56_16) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_47
                                  ·
                                    rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_17 | ⟨uA392_17, phiB392_17⟩
                                    ·
                                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_15) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_16) (holds_cons (holds_zA392 zA392_17) (holds_nil)))))))))))) l_46
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨3, phiB56_16⟩, ⟨3, phiB392_17⟩⟩) (by decide +kernel)
                                ·
                                  rcases split_pairs h (d := 84) (g := 14) (by decide) with zB84_16 | ⟨uB84_16, phiA84_16⟩
                                  ·
                                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_pB2 hB) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB6 hB phiB6_1) (holds_cons (holds_pB12 hB) (holds_cons (holds_qB28 hB phiB28_15) (holds_cons (holds_zB49 zB49_14) (holds_cons (holds_zB84 zB84_16) (holds_cons (holds_zB98 zB98_11) (holds_cons (holds_zB147 zB147_12) (holds_cons (holds_pB196 hB) (holds_cons (holds_zB294 zB294_9) (holds_cons (holds_zB588 zB588_8) (holds_cons (holds_sB12_2_4 hB zB2_0 zB4_0) (holds_nil))))))))))))))) l_45
                                  ·
                                    rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_17 | ⟨uA49_17, phiB49_17⟩
                                    ·
                                      rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_18 | ⟨uA98_18, phiB98_18⟩
                                      ·
                                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_17 zA2_0 zA14_6 zA98_18) (holds_nil))) l_44
                                      ·
                                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                              exact ⟨⟨2, phiB28_15⟩, ⟨1, phiB98_18⟩⟩) (by decide +kernel)
                                    ·
                                      exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                        (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                            simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                            exact ⟨⟨2, phiB28_15⟩, ⟨0, phiB49_17⟩⟩) (by decide +kernel)
                              ·
                                have zxB7_14 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_14
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB21 hB phiB21_7) (holds_cons (holds_uB49 uB49_14) (holds_cons (holds_zB147 zB147_12) (holds_cons (holds_zB294 zB294_9) (holds_cons (holds_zB588 zB588_8) (holds_cons (holds_zB1176 zB1176_3) (holds_nil)))))))) l_43
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB21 hB phiB21_7) (holds_cons (holds_zB147 zB147_12) (holds_cons (holds_zB294 zB294_9) (holds_cons (holds_uB392 uB392_13) (holds_cons (holds_zB588 zB588_8) (holds_cons (holds_zB1176 zB1176_3) (holds_nil)))))))) l_42
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA147 hA phiA147_12) (holds_cons (holds_sA42_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil)))))))))))) l_41
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_10) (holds_cons (holds_qA98 hA phiA98_11) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil))))) l_40
                      ·
                        rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_11 | ⟨uA28_11, phiB28_11⟩
                        ·
                          rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_12 | ⟨uB49_12, phiA49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_13 | ⟨uA56_13, phiB56_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_zA56 zA56_13) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_39
                            ·
                              rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_14 | ⟨uA392_14, phiB392_14⟩
                              ·
                                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_zA28 zA28_11) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_13) (holds_cons (holds_zA392 zA392_14) (holds_nil)))))))))))) l_38
                              ·
                                exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                  (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                      exact ⟨⟨3, phiB56_13⟩, ⟨3, phiB392_14⟩⟩) (by decide +kernel)
                          ·
                            have zxB7_12 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_12
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_12) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_6 zA4_0 zA28_11) (holds_nil))) l_37
                        ·
                          rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_12 | ⟨uA49_12, phiB49_12⟩
                          ·
                            rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_13 | ⟨uA98_13, phiB98_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_12 zA2_0 zA14_6 zA98_13) (holds_nil))) l_36
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨2, phiB28_11⟩, ⟨1, phiB98_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_11⟩, ⟨0, phiB49_12⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_pA12 hA) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_zA14 zA14_6) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA294 hA phiA294_9) (holds_cons (holds_sA42_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil)))))))))))) l_35
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_pA21 hA) (holds_cons (holds_uA21 uA21_7) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA588 hA phiA588_8) (holds_cons (holds_sA42_7_2_14 hA zA7_2 zA2_0 zA14_6) (holds_nil))))))))) l_34
              ·
                rcases split_pairs h (d := 7) (g := 168) (by decide) with zB7_7 | ⟨uB7_7, phiA7_7⟩
                ·
                  rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_8 | ⟨uB49_8, phiA49_8⟩
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB6 hB phiB6_1) (holds_cons (holds_sB588_7_49 hB zB7_7 zB49_8) (holds_cons (holds_rB7_6 hB ⟨1, phiB14_6⟩ ⟨0, phiB3_0⟩ ⟨0, phiB6_1⟩) (holds_nil))))) l_33
                  ·
                    rcases split_pairs h (d := 392) (g := 3) (by decide) with zB392_9 | ⟨uB392_9, phiA392_9⟩
                    ·
                      rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_10 | ⟨uA49_10, phiB49_10⟩
                      ·
                        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_11 | ⟨uA98_11, phiB98_11⟩
                        ·
                          rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_12 | ⟨uA196_12, phiB196_12⟩
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zA49_10) (holds_cons (holds_zA98 zA98_11) (holds_cons (holds_zA196 zA196_12) (holds_cons (holds_zA392 zA392_13) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_32
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨1, phiB14_6⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨1, phiB14_6⟩, ⟨2, phiB196_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨1, phiB14_6⟩, ⟨1, phiB98_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨1, phiB14_6⟩, ⟨0, phiB49_10⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_uB392 uB392_9) (holds_cons (holds_rB7_6 hB ⟨1, phiB14_6⟩ ⟨0, phiB3_0⟩ ⟨0, phiB6_1⟩) (holds_nil))))) l_31
                ·
                  have zxB49_7 : pairsGcd B 24 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 1) (j := 2) (d := 7) (d2 := 49) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA7_7
                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB6 hB phiB6_1) (holds_cons (holds_pB8 hB) (holds_cons (holds_qB14 hB phiB14_6) (holds_cons (holds_pB24 hB) (holds_cons (holds_zB49 zxB49_7) (holds_cons (holds_zB196 zB196_5) (holds_cons (holds_rB7_6 hB ⟨1, phiB14_6⟩ ⟨0, phiB3_0⟩ ⟨0, phiB6_1⟩) (holds_nil)))))))))) l_30
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA12 zA12_4) (holds_cons (holds_qA196 hA phiA196_5) (holds_cons (holds_sA42_7 hA zA7_2) (holds_nil))))) l_29
          ·
            rcases split_pairs h.symm (d := 14) (g := 84) (by decide) with zA14_5 | ⟨uA14_5, phiB14_5⟩
            ·
              rcases split_pairs h (d := 588) (g := 2) (by decide) with zB588_6 | ⟨uB588_6, phiA588_6⟩
              ·
                rcases split_pairs h.symm (d := 21) (g := 56) (by decide) with zA21_7 | ⟨uA21_7, phiB21_7⟩
                ·
                  rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_8 | ⟨uA24_8, phiB24_8⟩
                  ·
                    rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_9 | ⟨uB98_9, phiA98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_28
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_27
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_5 zA4_0 zA28_10) (holds_nil))) l_26
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_5 zA98_12) (holds_nil))) l_25
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA4 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA8 hA) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA21 zA21_7) (holds_cons (holds_zA24 zA24_8) (holds_cons (holds_pA28 hA) (holds_cons (holds_pA56 hA) (holds_cons (holds_qA98 hA phiA98_9) (holds_nil)))))))))) l_24
                  ·
                    rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_9 | ⟨uB49_9, phiA49_9⟩
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_11 | ⟨uA56_11, phiB56_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_23
                        ·
                          rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_12 | ⟨uA392_12, phiB392_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_11) (holds_cons (holds_zA392 zA392_12) (holds_nil)))))))))))) l_22
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB56_11⟩, ⟨3, phiB392_12⟩⟩) (by decide +kernel)
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_5 zA98_12) (holds_nil))) l_21
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                    ·
                      have zxB7_9 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_9
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_uA6 uA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_uA12 uA12_4) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA21 zA21_7) (holds_cons (holds_uA24 uA24_8) (holds_cons (holds_pA28 hA) (holds_cons (holds_qA49 hA phiA49_9) (holds_cons (holds_pA56 hA) (holds_cons (holds_sA168_7_2_14 hA zA7_2 zA2_0 zA14_5) (holds_cons (holds_eA8 hA) (holds_nil))))))))))))) l_20
                ·
                  rcases split_pairs h.symm (d := 24) (g := 49) (by decide) with zA24_8 | ⟨uA24_8, phiB24_8⟩
                  ·
                    rcases split_pairs h (d := 98) (g := 12) (by decide) with zB98_9 | ⟨uB98_9, phiA98_9⟩
                    ·
                      rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_10 | ⟨uA28_10, phiB28_10⟩
                      ·
                        rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_11 | ⟨uB49_11, phiA49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_12 | ⟨uA56_12, phiB56_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_zA56 zA56_12) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_19
                          ·
                            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_13 | ⟨uA392_13, phiB392_13⟩
                            ·
                              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_10) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_12) (holds_cons (holds_zA392 zA392_13) (holds_nil)))))))))))) l_18
                            ·
                              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                    exact ⟨⟨3, phiB56_12⟩, ⟨3, phiB392_13⟩⟩) (by decide +kernel)
                        ·
                          have zxB7_11 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_11
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_11) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_5 zA4_0 zA28_10) (holds_nil))) l_17
                      ·
                        rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_11 | ⟨uA49_11, phiB49_11⟩
                        ·
                          rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_12 | ⟨uA98_12, phiB98_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_11 zA2_0 zA14_5 zA98_12) (holds_nil))) l_16
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨2, phiB28_10⟩, ⟨1, phiB98_12⟩⟩) (by decide +kernel)
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_10⟩, ⟨0, phiB49_11⟩⟩) (by decide +kernel)
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA24 zA24_8) (holds_cons (holds_qA98 hA phiA98_9) (holds_cons (holds_sA84_7_2_14 hA zA7_2 zA2_0 zA14_5) (holds_nil))))) l_15
                  ·
                    rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_9 | ⟨uA28_9, phiB28_9⟩
                    ·
                      rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_10 | ⟨uB49_10, phiA49_10⟩
                      ·
                        rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_11 | ⟨uA56_11, phiB56_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_9) (holds_cons (holds_zA56 zA56_11) (holds_cons (holds_hC0 hC0) (holds_nil))))))))) l_14
                        ·
                          rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_12 | ⟨uA392_12, phiB392_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA14 hA) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_zA28 zA28_9) (holds_cons (holds_pA42 hA) (holds_cons (holds_uA56 uA56_11) (holds_cons (holds_zA392 zA392_12) (holds_nil)))))))))))) l_13
                          ·
                            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                  exact ⟨⟨3, phiB56_11⟩, ⟨3, phiB392_12⟩⟩) (by decide +kernel)
                      ·
                        have zxB7_10 : pairsGcd B 168 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 2) (j := 1) (d := 49) (d2 := 7) (g := 168) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA49_10
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_10) (holds_cons (holds_sA168_7_2_14_4_28 hA zA7_2 zA2_0 zA14_5 zA4_0 zA28_9) (holds_nil))) l_12
                    ·
                      rcases split_pairs h.symm (d := 49) (g := 24) (by decide) with zA49_10 | ⟨uA49_10, phiB49_10⟩
                      ·
                        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_11 | ⟨uA98_11, phiB98_11⟩
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_sA1176_7_49_2_14_98 hA zA7_2 zA49_10 zA2_0 zA14_5 zA98_11) (holds_nil))) l_11
                        ·
                          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                                exact ⟨⟨2, phiB28_9⟩, ⟨1, phiB98_11⟩⟩) (by decide +kernel)
                      ·
                        exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                          (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                              simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                              exact ⟨⟨2, phiB28_9⟩, ⟨0, phiB49_10⟩⟩) (by decide +kernel)
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_pA3 hA) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_pA6 hA) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_uA12 uA12_4) (holds_cons (holds_zA14 zA14_5) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_qA588 hA phiA588_6) (holds_cons (holds_sA24_2_4_8 hA zA2_0 zA4_0 zA8_0) (holds_nil))))))))))) l_10
            ·
              rcases split_pairs h (d := 147) (g := 8) (by decide) with zB147_6 | ⟨uB147_6, phiA147_6⟩
              ·
                exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTB hA hB) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_pB4 hB) (holds_cons (holds_qB6 hB phiB6_1) (holds_cons (holds_pB8 hB) (holds_cons (holds_qB12 hB phiB12_4) (holds_cons (holds_qB14 hB phiB14_5) (holds_cons (holds_zB147 zB147_6) (holds_cons (holds_pB168 hB) (holds_cons (holds_rB7_6 hB ⟨1, phiB14_5⟩ ⟨0, phiB3_0⟩ ⟨0, phiB6_1⟩) (holds_nil))))))))))) l_9
              ·
                rcases split_pairs h (d := 7) (g := 168) (by decide) with zB7_7 | ⟨uB7_7, phiA7_7⟩
                ·
                  rcases split_pairs h (d := 49) (g := 24) (by decide) with zB49_8 | ⟨uB49_8, phiA49_8⟩
                  ·
                    exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB6 hB phiB6_1) (holds_cons (holds_sB588_7_49 hB zB7_7 zB49_8) (holds_cons (holds_rB7_6 hB ⟨1, phiB14_5⟩ ⟨0, phiB3_0⟩ ⟨0, phiB6_1⟩) (holds_nil))))) l_8
                  ·
                    rcases split_pairs h.symm (d := 28) (g := 42) (by decide) with zA28_9 | ⟨uA28_9, phiB28_9⟩
                    ·
                      exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_8) (holds_cons (holds_qA147 hA phiA147_6) (holds_cons (holds_sA56_7_4_28 hA zA7_2 zA4_0 zA28_9) (holds_nil)))) l_7
                    ·
                      rcases split_pairs h.symm (d := 56) (g := 21) (by decide) with zA56_10 | ⟨uA56_10, phiB56_10⟩
                      ·
                        exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qA49 hA phiA49_8) (holds_cons (holds_zA56 zA56_10) (holds_cons (holds_qA147 hA phiA147_6) (holds_cons (holds_sA28_7 hA zA7_2) (holds_nil))))) l_6
                      ·
                        rcases split_pairs h (d := 21) (g := 56) (by decide) with zB21_11 | ⟨uB21_11, phiA21_11⟩
                        ·
                          rcases split_pairs h (d := 3) (g := 392) (by decide) with zB3_12 | ⟨uB3_12, phiA3_12⟩
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_qB3 hB phiB3_0) (holds_cons (holds_qB6 hB phiB6_1) (holds_cons (holds_qB12 hB phiB12_4) (holds_cons (holds_sB294_7_3_21 hB zB7_7 zB3_12 zB21_11) (holds_cons (holds_rB7_12 hB ⟨1, phiB14_5⟩ ⟨0, phiB3_0⟩ ⟨1, phiB28_9⟩ ⟨0, phiB6_1⟩ ⟨0, phiB12_4⟩) (holds_nil)))))) l_5
                          ·
                            exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_qA3 hA phiA3_12) (holds_cons (holds_qA49 hA phiA49_8) (holds_cons (holds_qA147 hA phiA147_6) (holds_cons (holds_hC1 hC1) (holds_nil)))))) l_4
                        ·
                          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_qA21 hA phiA21_11) (holds_cons (holds_qA49 hA phiA49_8) (holds_cons (holds_qA147 hA phiA147_6) (holds_cons (holds_hC1 hC1) (holds_nil)))))) l_3
                ·
                  have zxB49_7 : pairsGcd B 24 = 0 := level_excl h.symm hA (p := 7) (ep := 2) (i := 1) (j := 2) (d := 7) (d2 := 49) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiA7_7
                  exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_hTA hA hB) (holds_cons (holds_qA7 hA phiA7_7) (holds_cons (holds_qA147 hA phiA147_6) (holds_cons (holds_hC0 hC0) (holds_nil))))) l_2
        ·
          exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_pA3 hA) (holds_cons (holds_pA6 hA) (holds_cons (holds_uA6 uA6_1) (holds_cons (holds_zA7 zA7_2) (holds_cons (holds_pA12 hA) (holds_cons (holds_pA21 hA) (holds_cons (holds_pA42 hA) (holds_cons (holds_pA84 hA) (holds_cons (holds_qA1176 hA phiA1176_3) (holds_cons (holds_sA6_2 hA zA2_0) (holds_nil)))))))))))) l_1
      ·
        have zxA49_2 : pairsGcd A 24 = 0 := level_excl h hB (p := 7) (ep := 2) (i := 1) (j := 2) (d := 7) (d2 := 49) (g := 24) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) phiB7_2
        rcases split_pairs h.symm (d := 98) (g := 12) (by decide) with zA98_3 | ⟨uA98_3, phiB98_3⟩
        ·
          rcases split_pairs h.symm (d := 196) (g := 6) (by decide) with zA196_4 | ⟨uA196_4, phiB196_4⟩
          ·
            rcases split_pairs h.symm (d := 392) (g := 3) (by decide) with zA392_5 | ⟨uA392_5, phiB392_5⟩
            ·
              exact checkLeafDirect_sound (vec_nonneg A B) (holds_cons (holds_zA2 zA2_0) (holds_cons (holds_zA4 zA4_0) (holds_cons (holds_zA8 zA8_0) (holds_cons (holds_zA49 zxA49_2) (holds_cons (holds_zA98 zA98_3) (holds_cons (holds_zA196 zA196_4) (holds_cons (holds_zA392 zA392_5) (holds_cons (holds_hC1 hC1) (holds_nil))))))))) l_0
            ·
              exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
                (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                    exact ⟨⟨0, phiB7_2⟩, ⟨3, phiB392_5⟩⟩) (by decide +kernel)
          ·
            exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
              (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                  exact ⟨⟨0, phiB7_2⟩, ⟨2, phiB196_4⟩⟩) (by decide +kernel)
        ·
          exact mod_impossible hB (p := 2) (s := 49) (by decide) (by norm_num) (by norm_num)
            (by rw [show (Nat.divisors 49).erase 1 = ({7, 49} : Finset ℕ) by decide +kernel]
                simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
                exact ⟨⟨0, phiB7_2⟩, ⟨1, phiB98_3⟩⟩) (by decide +kernel)

end TilingCanons.ElevenHundredSeventySixCert

namespace TilingCanons

open ZMod TilingCanons.ElevenHundredSeventySixCert

/-- **21 onsets on 1176 pulses.** Every spectral rhythm of 21 onsets on `1176 = 2³ · 3 · 7²`
pulses tiles. -/
theorem exists_isTiling_of_card_eq_twentyOne_1176 {A B : Finset (ZMod 1176)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 21) : ∃ C, IsTiling A C := by
  by_contra hno
  have hne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; norm_num)
  have hcl : ∀ i : ℕ, i ∈ Finset.Icc 1 2 →
      ∃ d ∈ ({7 ^ i, 2, 4, 8, 7 ^ i * 2, 7 ^ i * 4, 7 ^ i * 8} : Finset ℕ), 2 ≤ pairsGcd A (1176 / d) := by
    intro i hi
    by_contra h0; push Not at h0
    have hz : ∀ d ∈ ({7 ^ i, 2, 4, 8, 7 ^ i * 2, 7 ^ i * 4, 7 ^ i * 8} : Finset ℕ), pairsGcd A (1176 / d) = 0 := by
      intro d hd
      have hlt2 := h0 d hd
      have hhd : d ∣ 1176 ∧ d ≠ 1 := by
        have hdec : ∀ i ∈ Finset.Icc 1 2, ∀ d ∈ ({7 ^ i, 2, 4, 8, 7 ^ i * 2, 7 ^ i * 4, 7 ^ i * 8} : Finset ℕ), d ∣ 1176 ∧ d ≠ 1 := by decide +kernel
        exact hdec i hi d hd
      rcases pairsGcd_eq_zero_or_two_le A hhd.1 hhd.2 with hz0 | hu2
      · exact hz0
      · omega
    refine hno (exists_isTiling_of_pairsGcd_eq_zero hne (S := {7 ^ (3 - i), 2, 4, 8}) ?_ ?_ ?_)
    · intro s hs
      have hi' := Finset.mem_Icc.1 hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(pow_dvd_pow 7 (by lia : 3 - i ≤ 2)).trans (by norm_num), by norm_num⟩, (by decide : Nat.Prime 7).isPrimePow.pow (by lia)⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel, Nat.prime_two.isPrimePow⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel, by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.prime_two.isPrimePow.pow (by norm_num)⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel, by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact Nat.prime_two.isPrimePow.pow (by norm_num)⟩
    · have hi' := Finset.mem_Icc.1 hi
      have h7pow : 7 ^ (3 - i) = 7 ∨ 7 ^ (3 - i) = 49 := by
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;> norm_num
      rw [hA]
      rcases h7pow with h7 | h7 <;> rw [h7] <;> decide +kernel
    · intro g hg hall
      have hdec : ∀ i ∈ Finset.Icc 1 2, ∀ g ∈ (Nat.divisors 1176).erase 1176,
          (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 4,
            p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 1176 → p ^ (v + 1) ∈ ({7 ^ (3 - i), 2, 4, 8} : Finset ℕ)) →
          1176 / g ∈ ({7 ^ i, 2, 4, 8, 7 ^ i * 2, 7 ^ i * 4, 7 ^ i * 8} : Finset ℕ) := by decide +kernel
      have hm := hdec i hi g hg fun p hp v _ => hall p (by rwa [primeFactors_elevenHundredSeventySix]) v
      have hzg := hz _ hm
      rwa [Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg)) (by norm_num)] at hzg
  exact twentyOne_false h hA (h.card_eq.symm.trans hA)
    (by obtain ⟨d, hd, h2⟩ := hcl 1 (by decide); exact ⟨d, by simpa [show ({7, 2, 4, 8, 14, 28, 56} : Finset ℕ) = {2, 4, 7, 8, 14, 28, 56} by decide] using hd, h2⟩)
    (by obtain ⟨d, hd, h2⟩ := hcl 2 (by decide); exact ⟨d, by simpa [show ({49, 2, 4, 8, 98, 196, 392} : Finset ℕ) = {2, 4, 8, 49, 98, 196, 392} by decide] using hd, h2⟩)

/-- **Fuglede's conjecture on 1176 pulses.** -/
theorem fugledeOnClock_elevenHundredSeventySix : FugledeOnClock 1176 :=
  fugledeOnClock_elevenHundredSeventySix_of_twentyOne exists_isTiling_of_card_eq_twentyOne_1176

end TilingCanons
