module

public import MusicConjectures.Regions.TwelveHexData

/-!
# Kernel checks of the levels, step 6 to 7 (generated)

Printed by `scripts/gen_level_trees.py` (do not edit by hand). Part of the count proved from
`MusicConjectures.TwelveHexData`: each part of a level is checked by the kernel (`decide +kernel`) with
the checks of `MusicConjectures.LevelCheck`, and the parts are put together with
`KTree.all_node_true`. The levels are split into parts so that no single kernel check holds too
much memory, and the steps into modules so that they build in parallel.
-/

@[expose] public section

namespace MusicConjectures.TwelveHex

open MusicConjectures MusicConjectures.NoteGrid MusicConjectures.LevelCheck MusicConjectures.TwelveHexData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem valid_hx7_0 : hx7_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_1 : hx7_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_2 : hx7_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_3 : hx7_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_4 : hx7_4.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_5 : hx7_5.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_6 : hx7_6.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_7 : hx7_7.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_8 : hx7_8.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_9 : hx7_9.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_10 : hx7_10.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_11 : hx7_11.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_12 : hx7_12.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_13 : hx7_13.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_14 : hx7_14.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_15 : hx7_15.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_16 : hx7_16.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_17 : hx7_17.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_18 : hx7_18.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_19 : hx7_19.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_20 : hx7_20.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_21 : hx7_21.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_22 : hx7_22.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_23 : hx7_23.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_24 : hx7_24.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_25 : hx7_25.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_26 : hx7_26.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_27 : hx7_27.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_28 : hx7_28.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_29 : hx7_29.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_30 : hx7_30.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx7_31 : hx7_31.all (fun k _ => validB k) = true := by decide +kernel
theorem valid7 : validAll hx7 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx7_0
    (by decide +kernel : (fun k _ => validB k) 25770262556 13194340874304 = true) valid_hx7_1)
    (by decide +kernel : (fun k _ => validB k) 38655426567 4398784715876 = true) (KTree.all_node_true valid_hx7_2
    (by decide +kernel : (fun k _ => validB k) 60129869837 61572986712097 = true) valid_hx7_3))
    (by decide +kernel : (fun k _ => validB k) 68722884623 70370086370374 = true) (KTree.all_node_true (KTree.all_node_true valid_hx7_4
    (by decide +kernel : (fun k _ => validB k) 120259346447 52776826584165 = true) valid_hx7_5)
    (by decide +kernel : (fun k _ => validB k) 206159413272 70369750835302 = true) (KTree.all_node_true valid_hx7_6
    (by decide +kernel : (fun k _ => validB k) 481037320200 211107239174247 = true) valid_hx7_7)))
    (by decide +kernel : (fun k _ => validB k) 562958544797709 576469548799112261 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx7_8
    (by decide +kernel : (fun k _ => validB k) 563078802833409 576522325357233253 = true) valid_hx7_9)
    (by decide +kernel : (fun k _ => validB k) 1125942858481665 43982478378115 = true) (KTree.all_node_true valid_hx7_10
    (by decide +kernel : (fun k _ => validB k) 1407387769372680 288243571230777475 = true) valid_hx7_11))
    (by decide +kernel : (fun k _ => validB k) 2251829878652934 30786526910596 = true) (KTree.all_node_true (KTree.all_node_true valid_hx7_12
    (by decide +kernel : (fun k _ => validB k) 2251864238522370 2305908980179798081 = true) valid_hx7_13)
    (by decide +kernel : (fun k _ => validB k) 2533322035429378 288278755065989252 = true) (KTree.all_node_true valid_hx7_14
    (by decide +kernel : (fun k _ => validB k) 3377751260856322 1729408645524882496 = true) valid_hx7_15))))
    (by decide +kernel : (fun k _ => validB k) 4503655462666244 57175342846085 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx7_16
    (by decide +kernel : (fun k _ => validB k) 6755459571187716 2305904582468833413 = true) valid_hx7_17)
    (by decide +kernel : (fun k _ => validB k) 11259102148558849 2305948563269485702 = true) (KTree.all_node_true valid_hx7_18
    (by decide +kernel : (fun k _ => validB k) 18447025578751426564 288234774667991043 = true) valid_hx7_19))
    (by decide +kernel : (fun k _ => validB k) 73788102250579820546 75559016700195689728097 = true) (KTree.all_node_true (KTree.all_node_true valid_hx7_20
    (by decide +kernel : (fun k _ => validB k) 147575078532533321731 1152965485474614436 = true) valid_hx7_21)
    (by decide +kernel : (fun k _ => validB k) 147576204453914869762 75559016678205390062688 = true) (KTree.all_node_true valid_hx7_22
    (by decide +kernel : (fun k _ => validB k) 184471381391064498177 37782967092621399295140 = true) valid_hx7_23)))
    (by decide +kernel : (fun k _ => validB k) 295150157030706774019 2305895786442919077 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx7_24
    (by decide +kernel : (fun k _ => validB k) 442724109603203055619 151118033330022635277477 = true) valid_hx7_25)
    (by decide +kernel : (fun k _ => validB k) 4835924641076255368740865 4951835716734633668943807652 = true) (KTree.all_node_true valid_hx7_26
    (by decide +kernel : (fun k _ => validB k) 9671554133121452952649730 4951835716158181712733406304 = true) valid_hx7_27))
    (by decide +kernel : (fun k _ => validB k) 19342960688912573558751235 151116880390925775277253 = true) (KTree.all_node_true (KTree.all_node_true valid_hx7_28
    (by decide +kernel : (fun k _ => validB k) 19343108265116963048783875 302234913685763568700613 = true) valid_hx7_29)
    (by decide +kernel : (fun k _ => validB k) 38686068950651819706941441 453348335294583136060614 = true) (KTree.all_node_true valid_hx7_30
    (by decide +kernel : (fun k _ => validB k) 633834971742033109624807292929 9903671433469267337887613953 = true) valid_hx7_31)))))

theorem grow_hx6_0 : hx6_0.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_1 : hx6_1.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_2 : hx6_2.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_3 : hx6_3.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_4 : hx6_4.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_5 : hx6_5.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_6 : hx6_6.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow_hx6_7 : hx6_7.all (growsB 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem grow6 : checkA 12 4 3 hexDirs hx6 hx7 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx6_0
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 30065623042 30787130886209 = true) grow_hx6_1)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 68720787471 1342192741 = true) (KTree.all_node_true grow_hx6_2
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 281505041874948 30786728235137 = true) grow_hx6_3))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 1688901400264705 1152974281567634562 = true) (KTree.all_node_true (KTree.all_node_true grow_hx6_4
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 3377742670462979 3458799698461068386 = true) grow_hx6_5)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 110682153296412606465 37780661249612185601187 = true) (KTree.all_node_true grow_hx6_6
    (by decide +kernel : (growsB 12 4 3 hexDirs hx7) 442723546636069502977 151117456851677877372069 = true) grow_hx6_7)))

theorem parent_hx7_0 : hx7_0.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_1 : hx7_1.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_2 : hx7_2.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_3 : hx7_3.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_4 : hx7_4.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_5 : hx7_5.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_6 : hx7_6.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_7 : hx7_7.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_8 : hx7_8.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_9 : hx7_9.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_10 : hx7_10.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_11 : hx7_11.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_12 : hx7_12.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_13 : hx7_13.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_14 : hx7_14.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_15 : hx7_15.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_16 : hx7_16.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_17 : hx7_17.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_18 : hx7_18.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_19 : hx7_19.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_20 : hx7_20.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_21 : hx7_21.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_22 : hx7_22.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_23 : hx7_23.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_24 : hx7_24.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_25 : hx7_25.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_26 : hx7_26.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_27 : hx7_27.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_28 : hx7_28.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_29 : hx7_29.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_30 : hx7_30.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent_hx7_31 : hx7_31.all (parentOK 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem parent6 : checkB 12 4 3 hexDirs hx6 hx7 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx7_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 25770262556 13194340874304 = true) parent_hx7_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 38655426567 4398784715876 = true) (KTree.all_node_true parent_hx7_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 60129869837 61572986712097 = true) parent_hx7_3))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 68722884623 70370086370374 = true) (KTree.all_node_true (KTree.all_node_true parent_hx7_4
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 120259346447 52776826584165 = true) parent_hx7_5)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 206159413272 70369750835302 = true) (KTree.all_node_true parent_hx7_6
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 481037320200 211107239174247 = true) parent_hx7_7)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 562958544797709 576469548799112261 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx7_8
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 563078802833409 576522325357233253 = true) parent_hx7_9)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 1125942858481665 43982478378115 = true) (KTree.all_node_true parent_hx7_10
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 1407387769372680 288243571230777475 = true) parent_hx7_11))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 2251829878652934 30786526910596 = true) (KTree.all_node_true (KTree.all_node_true parent_hx7_12
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 2251864238522370 2305908980179798081 = true) parent_hx7_13)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 2533322035429378 288278755065989252 = true) (KTree.all_node_true parent_hx7_14
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 3377751260856322 1729408645524882496 = true) parent_hx7_15))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 4503655462666244 57175342846085 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx7_16
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 6755459571187716 2305904582468833413 = true) parent_hx7_17)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 11259102148558849 2305948563269485702 = true) (KTree.all_node_true parent_hx7_18
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 18447025578751426564 288234774667991043 = true) parent_hx7_19))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 73788102250579820546 75559016700195689728097 = true) (KTree.all_node_true (KTree.all_node_true parent_hx7_20
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 147575078532533321731 1152965485474614436 = true) parent_hx7_21)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 147576204453914869762 75559016678205390062688 = true) (KTree.all_node_true parent_hx7_22
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 184471381391064498177 37782967092621399295140 = true) parent_hx7_23)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 295150157030706774019 2305895786442919077 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx7_24
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 442724109603203055619 151118033330022635277477 = true) parent_hx7_25)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 4835924641076255368740865 4951835716734633668943807652 = true) (KTree.all_node_true parent_hx7_26
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 9671554133121452952649730 4951835716158181712733406304 = true) parent_hx7_27))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 19342960688912573558751235 151116880390925775277253 = true) (KTree.all_node_true (KTree.all_node_true parent_hx7_28
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 19343108265116963048783875 302234913685763568700613 = true) parent_hx7_29)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 38686068950651819706941441 453348335294583136060614 = true) (KTree.all_node_true parent_hx7_30
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx6) 633834971742033109624807292929 9903671433469267337887613953 = true) parent_hx7_31)))))

end MusicConjectures.TwelveHex
