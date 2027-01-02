"""Check the 1116-note even-N two-ended trap on steps 2 and 31 with two extra shifted rungs allowed.

usage: python scripts/backbite_shift_elim_extra2_twoend.py            (runs extra = 0, 1, 2, 3, plain=True & False on both ends)
       python scripts/backbite_shift_elim_extra2_twoend.py quick      (runs extra = 0, 1, 3 and direct two-ended extra = 0 only; under 1 second)

On the note clock of 1116 notes with steps 2 and 31 (N = 558 even, n = 1116 = 0 mod 4, b = 31 odd,
gcd(2, 31, 1116) = 1), the exact parity invariant chi(end) + |r cap E| = const (mod 2) holds on
every same-end backbite sequence. This row is exactly palindromic under the E/P-preserving
automorphism v -> (927 - v) mod 1116 (i.e. ROW[1115 - i] == (927 - ROW[i]) mod 1116), and has
m = 116 shifted rungs and 223 plain rungs (339 rungs in total), with ends 233 and 694.

With either end held fixed and at most m + 2 = 118 shifted rungs allowed, every reachable row is
explored: 68 736 rows per end (2 048 at m = 116, 7 808 at m = 117, 58 880 at m = 118; 61 distinct
ends; max depth 77; 0 closed rows; 0 parity-invariant violations; no better row found, whether or
not plain-rung tie-breaking is enabled).

Exact two-ended separation proof: the touched vertex sets T_L and T_R of the left-end and
right-end extra = 2 searches each have 126 vertices, are disjoint (T_L cap T_R = empty), and the
reachable end sets E_L and E_R (61 vertices each) have zero edges between them. Therefore left-end
and right-end moves commute throughout any interleaved two-ended sequence keeping |r cap E| <= m + 2,
giving dE_L >= 0 and dE_R >= 0 at every step (so 0 <= dE_L, dE_R <= 2), no closed row, and
dP = dP_L + dP_R >= 0 whenever dE = 0. Directly exploring both ends simultaneously at extra = 0
confirms 16 * 16 = 256 states, 0 wins, and 0 closed rows.

With m + 3 = 119 shifted rungs allowed, either end escapes in 12 moves (left end: dE = -1 in 1 857
rows with plain = True or False; right end: plain dP = -3 in 1 925 rows with plain = True, or
dE = -1 in 2 448 rows with plain = False; 0 parity violations throughout).
"""
from collections import deque
import math
import sys

N_NOTES = 1116
STEP_B = 31
SYM_SUM = 927
ROW = [
    233, 202, 200, 198, 196, 227, 229, 231, 262, 260, 258, 256, 287, 289, 291, 293, 295, 264, 266, 268,
    270, 301, 299, 297, 328, 326, 324, 322, 320, 318, 316, 314, 312, 310, 308, 306, 304, 335, 337, 339,
    341, 343, 345, 347, 349, 351, 353, 355, 357, 359, 361, 330, 332, 334, 336, 338, 340, 342, 373, 371,
    369, 367, 365, 363, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 447, 445, 443, 441,
    439, 437, 435, 433, 431, 429, 427, 425, 423, 392, 390, 421, 419, 388, 386, 384, 382, 380, 378, 376,
    374, 372, 370, 368, 366, 364, 395, 397, 399, 401, 403, 405, 407, 409, 411, 413, 415, 417, 448, 446,
    477, 475, 444, 442, 473, 471, 440, 438, 469, 467, 436, 434, 465, 463, 432, 430, 461, 459, 428, 426,
    457, 455, 453, 451, 449, 418, 420, 422, 424, 393, 362, 360, 391, 389, 358, 327, 329, 331, 333, 302,
    300, 298, 296, 294, 325, 323, 292, 261, 230, 199, 201, 170, 139, 137, 168, 166, 135, 133, 164, 195,
    197, 228, 226, 257, 259, 290, 288, 286, 317, 348, 350, 319, 321, 352, 354, 356, 387, 385, 383, 381,
    379, 377, 375, 344, 346, 315, 284, 253, 255, 224, 193, 162, 131, 100, 98, 129, 160, 158, 156, 154,
    152, 150, 148, 146, 177, 179, 181, 212, 214, 183, 185, 216, 247, 245, 276, 278, 280, 249, 218, 187,
    189, 191, 222, 220, 251, 282, 313, 311, 309, 307, 305, 303, 272, 274, 243, 241, 210, 208, 239, 237,
    235, 204, 206, 175, 144, 142, 173, 171, 169, 167, 136, 138, 140, 109, 107, 105, 103, 101, 99, 97,
    95, 93, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 111, 113, 115, 117, 86, 84, 82, 51,
    53, 55, 57, 59, 61, 92, 90, 88, 119, 121, 123, 125, 127, 96, 94, 63, 65, 67, 69, 71,
    102, 104, 73, 75, 106, 108, 110, 141, 143, 174, 172, 203, 205, 207, 176, 178, 209, 240, 238, 236,
    234, 232, 263, 265, 267, 269, 271, 273, 242, 244, 275, 277, 246, 215, 213, 211, 180, 182, 184, 186,
    217, 248, 279, 281, 283, 285, 254, 252, 250, 219, 221, 223, 225, 194, 192, 190, 188, 157, 159, 161,
    163, 165, 134, 132, 130, 128, 126, 124, 155, 153, 122, 120, 151, 149, 118, 116, 147, 145, 114, 112,
    81, 83, 85, 54, 52, 21, 23, 1108, 1077, 1046, 1044, 1042, 1040, 1038, 1069, 1100, 1098, 1096, 1094, 1092,
    1090, 1088, 1086, 1084, 1082, 1080, 1078, 1076, 1074, 1072, 1070, 1068, 1066, 1064, 1062, 1060, 1058, 1056, 1054, 1052,
    1083, 1081, 1112, 1114, 0, 1085, 1087, 1089, 1091, 1093, 1095, 1097, 1099, 1101, 1103, 1105, 1107, 1109, 1111, 1113,
    1115, 1, 3, 5, 7, 9, 11, 13, 15, 17, 1102, 1071, 1073, 1075, 1106, 1104, 19, 50, 48, 79,
    77, 46, 44, 42, 40, 38, 36, 34, 32, 30, 28, 26, 24, 22, 20, 18, 49, 47, 16, 14,
    45, 43, 12, 10, 41, 39, 8, 6, 37, 35, 4, 2, 33, 31, 29, 27, 58, 60, 91, 89,
    87, 56, 25, 1110, 1079, 1048, 1050, 1019, 1017, 1015, 1013, 1011, 1009, 1007, 976, 978, 980, 982, 984, 986,
    988, 990, 1021, 1023, 992, 994, 1025, 1027, 996, 998, 1029, 1031, 1000, 1002, 1033, 1035, 1004, 1006, 1037, 1039,
    1008, 1010, 1041, 1043, 1012, 1014, 1045, 1047, 1016, 1018, 1049, 1051, 1020, 1022, 1053, 1055, 1057, 1059, 1061, 1063,
    1065, 1067, 1036, 1034, 1032, 1030, 1028, 1026, 1024, 993, 995, 964, 933, 902, 871, 840, 838, 836, 867, 869,
    900, 898, 896, 894, 925, 923, 892, 890, 921, 919, 888, 886, 917, 915, 884, 882, 913, 911, 880, 878,
    909, 907, 905, 903, 901, 899, 897, 895, 893, 891, 889, 887, 885, 883, 881, 850, 848, 879, 877, 908,
    939, 937, 968, 970, 972, 941, 910, 912, 914, 916, 918, 920, 922, 924, 926, 928, 930, 932, 934, 936,
    938, 940, 942, 944, 946, 948, 950, 952, 954, 956, 958, 927, 929, 931, 962, 960, 991, 989, 987, 985,
    983, 981, 979, 977, 975, 973, 971, 969, 967, 965, 963, 961, 959, 957, 955, 953, 951, 949, 947, 945,
    943, 974, 1005, 1003, 1001, 999, 997, 966, 935, 904, 906, 875, 873, 842, 844, 846, 815, 813, 782, 780,
    811, 809, 778, 776, 807, 805, 774, 772, 803, 801, 799, 797, 795, 793, 762, 764, 766, 768, 770, 739,
    737, 735, 733, 702, 704, 706, 708, 677, 675, 673, 642, 644, 646, 648, 679, 710, 741, 743, 745, 747,
    716, 714, 712, 681, 650, 652, 683, 685, 654, 656, 658, 660, 662, 664, 695, 693, 691, 689, 687, 718,
    749, 751, 720, 722, 724, 755, 753, 784, 786, 817, 819, 821, 852, 854, 823, 825, 856, 858, 860, 862,
    864, 833, 831, 800, 802, 804, 806, 808, 839, 837, 835, 866, 868, 870, 872, 874, 876, 845, 843, 841,
    810, 812, 814, 816, 847, 849, 851, 853, 855, 857, 859, 861, 863, 865, 834, 832, 830, 828, 826, 824,
    822, 820, 818, 787, 789, 791, 760, 758, 756, 754, 785, 783, 752, 721, 723, 692, 690, 688, 719, 717,
    686, 684, 653, 655, 624, 622, 620, 618, 616, 614, 645, 676, 707, 705, 736, 738, 740, 709, 678, 647,
    649, 651, 682, 680, 711, 742, 744, 713, 715, 746, 748, 750, 781, 779, 777, 775, 773, 771, 769, 767,
    798, 829, 827, 796, 765, 734, 703, 672, 674, 643, 612, 581, 583, 552, 550, 548, 546, 544, 542, 540,
    571, 573, 575, 606, 608, 577, 579, 610, 641, 639, 637, 668, 670, 701, 699, 730, 732, 763, 794, 792,
    761, 759, 790, 788, 757, 726, 728, 697, 666, 635, 604, 602, 633, 631, 629, 627, 625, 594, 596, 598,
    600, 569, 538, 536, 567, 565, 534, 503, 505, 507, 509, 478, 476, 474, 472, 470, 501, 499, 468, 466,
    497, 495, 464, 462, 493, 491, 460, 458, 489, 487, 456, 454, 485, 483, 452, 450, 481, 479, 510, 512,
    514, 516, 518, 520, 522, 524, 526, 528, 530, 532, 563, 561, 559, 557, 555, 553, 551, 549, 547, 545,
    543, 541, 539, 508, 506, 537, 535, 504, 502, 500, 498, 496, 494, 492, 490, 488, 486, 484, 482, 480,
    511, 513, 515, 517, 519, 521, 523, 525, 527, 529, 531, 533, 564, 562, 560, 558, 556, 554, 585, 587,
    589, 591, 593, 595, 597, 566, 568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 623,
    621, 619, 617, 615, 613, 611, 609, 607, 605, 603, 601, 599, 630, 628, 626, 657, 659, 661, 663, 632,
    634, 636, 638, 640, 671, 669, 667, 665, 696, 698, 700, 731, 729, 727, 725, 694,
]


def _shifted(x, y, n, b):
    return (y - x) % n == b and x % 2 == 1 or (x - y) % n == b and y % 2 == 1


def _near(x, y, n, b):
    return min((x - y) % n, (y - x) % n) in (2, min(b % n, -b % n))


def _chi(v, n, b):
    half = n // 2
    if v % 2 == 0:
        return (v // 2) % 2
    c = (((v - b) % n) // 2) % half
    return (1 + c) % 2


def check_row_properties(row, b):
    n = len(row)
    half = n // 2
    assert math.gcd(2, b, n) == 1 and n % 4 == 0 and half % 2 == 0 and b % 2 == 1 and 2 * b != n
    assert sorted(row) == list(range(n))
    assert all(_near(x, y, n, b) for x, y in zip(row, row[1:]))
    assert all(row[n - 1 - i] == (SYM_SUM - row[i]) % n for i in range(n))
    for x in range(n):
        ax = (SYM_SUM - x) % n
        for d in (2, -2, b, -b):
            y = (x + d) % n
            ay = (SYM_SUM - y) % n
            assert _near(ax, ay, n, b)
            assert _shifted(x, y, n, b) == _shifted(ax, ay, n, b)


def search_one_end(row, b, extra, plain=True):
    n = len(row)
    m0 = sum(_shifted(x, y, n, b) for x, y in zip(row, row[1:]))
    ar0 = sum((x - y) % 2 for x, y in zip(row, row[1:]))
    start = tuple(row)
    parity0 = (_chi(start[0], n, b) + m0) & 1
    seen = {start}
    q = deque([(start, m0, ar0, 0)])
    by_de = {}
    closed_by_de = {}
    ends = {start[0]}
    touched = {start[0]}
    max_depth = 0
    parity_violations = 0
    while q:
        p, have, ar, depth = q.popleft()
        if ((_chi(p[0], n, b) + have) & 1) != parity0:
            parity_violations += 1
        if depth > max_depth:
            max_depth = depth
        de = have - m0
        by_de[de] = by_de.get(de, 0) + 1
        x = p[0]
        for y in ((x + 2) % n, (x - 2) % n, (x + b) % n, (x - b) % n):
            i = p.index(y)
            if i == 1:
                continue
            add = 1 if _shifted(x, y, n, b) else 0
            if i == n - 1:
                cde = have + add - m0
                closed_by_de[cde] = closed_by_de.get(cde, 0) + 1
                if 0 < have + add <= m0:
                    return m0, ar0, depth + 1, len(seen), by_de, closed_by_de, ends, touched, max_depth, parity_violations, f"dE={have + add - m0}"
                continue
            rem = p[i - 1]
            now = have + add - (1 if _shifted(rem, y, n, b) else 0)
            nar = ar + (1 if (x - y) % 2 else 0) - (1 if (rem - y) % 2 else 0)
            if now < m0:
                return m0, ar0, depth + 1, len(seen), by_de, closed_by_de, ends, touched, max_depth, parity_violations, f"dE={now - m0}"
            if now > m0 + extra:
                continue
            if plain and now == m0 and nar < ar0:
                return m0, ar0, depth + 1, len(seen), by_de, closed_by_de, ends, touched, max_depth, parity_violations, f"plain dP={nar - ar0}"
            np = p[:i][::-1] + p[i:]
            if np not in seen:
                seen.add(np)
                ends.add(np[0])
                touched.add(np[0])
                touched.add(y)
                touched.add(rem)
                q.append((np, now, nar, depth + 1))
    return m0, ar0, None, len(seen), by_de, closed_by_de, ends, touched, max_depth, parity_violations, None


def search_two_ended(row, b, extra):
    n = len(row)
    m0 = sum(_shifted(x, y, n, b) for x, y in zip(row, row[1:]))
    ar0 = sum((x - y) % 2 for x, y in zip(row, row[1:]))
    start = tuple(row)
    seen = {start}
    q = deque([(start, m0, ar0, 0)])
    wins = 0
    closed = 0
    while q:
        p, have, ar, depth = q.popleft()
        for side in (0, 1):
            rp = p if side == 0 else p[::-1]
            x = rp[0]
            for y in ((x + 2) % n, (x - 2) % n, (x + b) % n, (x - b) % n):
                i = rp.index(y)
                if i == 1:
                    continue
                add = 1 if _shifted(x, y, n, b) else 0
                if i == n - 1:
                    if have + add <= m0 + extra:
                        closed += 1
                    continue
                rem = rp[i - 1]
                now = have + add - (1 if _shifted(rem, y, n, b) else 0)
                if now < m0:
                    wins += 1
                    continue
                if now > m0 + extra:
                    continue
                nar = ar + (1 if (x - y) % 2 else 0) - (1 if (rem - y) % 2 else 0)
                np = rp[:i][::-1] + rp[i:]
                if side == 1:
                    np = np[::-1]
                if np not in seen:
                    seen.add(np)
                    q.append((np, now, nar, depth + 1))
    return len(seen), wins, closed


def main():
    check_row_properties(ROW, STEP_B)
    extras = (0, 1, 3) if sys.argv[1:] == ["quick"] else (0, 1, 2, 3)
    for extra in extras:
        ends_by_side = {}
        touched_by_side = {}
        for side, r in (("left", ROW), ("right", ROW[::-1])):
            for plain in (True, False):
                m0, ar0, win, states, by_de, cde, ends, touched, max_d, pv, reason = search_one_end(
                    r, STEP_B, extra, plain=plain
                )
                status = "STUCK" if win is None else f"better in {win} moves ({reason})"
                print(
                    f"{side:5s} end ({r[0]}), m={m0}, plain_rungs={ar0 - m0}, extra={extra}, "
                    f"plain={plain}: {status} (states={states}, ends={len(ends)}, max_depth={max_d}, "
                    f"parity_violations={pv}, by_dE={dict(sorted(by_de.items()))}, "
                    f"closed_by_dE={dict(sorted(cde.items()))})"
                )
                if extra == 2 and not plain:
                    assert win is None and not cde and pv == 0
                    ends_by_side[side] = ends
                    touched_by_side[side] = touched
        if extra == 2:
            tl, tr = touched_by_side["left"], touched_by_side["right"]
            el, er = ends_by_side["left"], ends_by_side["right"]
            cross = sum(
                1
                for u in el
                for d in (2, -2, STEP_B, -STEP_B)
                if (u + d) % N_NOTES in er
            )
            print(
                f"separation check (extra=2): |T_L|={len(tl)}, |T_R|={len(tr)}, "
                f"|T_L cap T_R|={len(tl & tr)}, |E_L|={len(el)}, |E_R|={len(er)}, "
                f"|E(E_L, E_R)|={cross}"
            )
            assert not (tl & tr) and cross == 0
    states, wins, closed = search_two_ended(ROW, STEP_B, 0)
    print(f"direct two-ended BFS (extra=0): states={states}, wins={wins}, closed={closed}")
    assert wins == 0 and closed == 0


if __name__ == "__main__":
    main()
