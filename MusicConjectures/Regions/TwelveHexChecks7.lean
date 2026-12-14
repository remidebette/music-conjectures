module

public import MusicConjectures.Regions.TwelveHexData

/-!
# Kernel checks of the levels, step 7 to 8 (generated)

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

theorem valid_hx8_0 : hx8_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_1 : hx8_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_2 : hx8_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_3 : hx8_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_4 : hx8_4.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_5 : hx8_5.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_6 : hx8_6.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_7 : hx8_7.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_8 : hx8_8.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_9 : hx8_9.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_10 : hx8_10.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_11 : hx8_11.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_12 : hx8_12.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_13 : hx8_13.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_14 : hx8_14.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_15 : hx8_15.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_16 : hx8_16.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_17 : hx8_17.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_18 : hx8_18.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_19 : hx8_19.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_20 : hx8_20.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_21 : hx8_21.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_22 : hx8_22.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_23 : hx8_23.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_24 : hx8_24.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_25 : hx8_25.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_26 : hx8_26.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_27 : hx8_27.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_28 : hx8_28.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_29 : hx8_29.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_30 : hx8_30.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_31 : hx8_31.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_32 : hx8_32.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_33 : hx8_33.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_34 : hx8_34.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_35 : hx8_35.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_36 : hx8_36.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_37 : hx8_37.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_38 : hx8_38.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_39 : hx8_39.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_40 : hx8_40.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_41 : hx8_41.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_42 : hx8_42.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_43 : hx8_43.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_44 : hx8_44.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_45 : hx8_45.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_46 : hx8_46.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_47 : hx8_47.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_48 : hx8_48.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_49 : hx8_49.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_50 : hx8_50.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_51 : hx8_51.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_52 : hx8_52.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_53 : hx8_53.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_54 : hx8_54.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_55 : hx8_55.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_56 : hx8_56.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_57 : hx8_57.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_58 : hx8_58.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_59 : hx8_59.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_60 : hx8_60.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_61 : hx8_61.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_62 : hx8_62.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx8_63 : hx8_63.all (fun k _ => validB k) = true := by decide +kernel
theorem valid8 : validAll hx8 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_0
    (by decide +kernel : (fun k _ => validB k) 30065950735 26389487041633 = true) valid_hx8_1)
    (by decide +kernel : (fun k _ => validB k) 47246606384 21991239213152 = true) (KTree.all_node_true valid_hx8_2
    (by decide +kernel : (fun k _ => validB k) 64425033758 30786594028640 = true) valid_hx8_3))
    (by decide +kernel : (fun k _ => validB k) 85900066846 17592924272741 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_4
    (by decide +kernel : (fun k _ => validB k) 120260067337 52777564775525 = true) valid_hx8_5)
    (by decide +kernel : (fun k _ => validB k) 206159413274 70369750837350 = true) (KTree.all_node_true valid_hx8_6
    (by decide +kernel : (fun k _ => validB k) 257699217421 131941999319072 = true) valid_hx8_7)))
    (by decide +kernel : (fun k _ => validB k) 515397517321 246292081026151 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_8
    (by decide +kernel : (fun k _ => validB k) 281522222268426 48379451156609 = true) valid_hx8_9)
    (by decide +kernel : (fun k _ => validB k) 562988609110025 39583425242242 = true) (KTree.all_node_true valid_hx8_10
    (by decide +kernel : (fun k _ => validB k) 563078802767877 576522325290128485 = true) valid_hx8_11))
    (by decide +kernel : (fun k _ => validB k) 844553779806216 288296347184926848 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_12
    (by decide +kernel : (fun k _ => validB k) 1125960037236745 1152983078130425889 = true) valid_hx8_13)
    (by decide +kernel : (fun k _ => validB k) 1126028757303297 1153053446404834373 = true) (KTree.all_node_true valid_hx8_14
    (by decide +kernel : (fun k _ => validB k) 1688905695690753 26389151495169 = true) valid_hx8_15))))
    (by decide +kernel : (fun k _ => validB k) 2251825584472067 26389285702788 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_16
    (by decide +kernel : (fun k _ => validB k) 2251864238391299 65970898996356 = true) valid_hx8_17)
    (by decide +kernel : (fun k _ => validB k) 2251928663031813 2305904582200398949 = true) (KTree.all_node_true valid_hx8_18
    (by decide +kernel : (fun k _ => validB k) 2533304856084482 288261163416815748 = true) valid_hx8_19))
    (by decide +kernel : (fun k _ => validB k) 3377708311445507 1152930301706505348 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_20
    (by decide +kernel : (fun k _ => validB k) 3377802800660483 2305948563269487747 = true) valid_hx8_21)
    (by decide +kernel : (fun k _ => validB k) 3940705509179393 4035278043353187425 = true) (KTree.all_node_true valid_hx8_22
    (by decide +kernel : (fun k _ => validB k) 4503694117502986 96757895669893 = true) valid_hx8_23)))
    (by decide +kernel : (fun k _ => validB k) 5629594024345602 1153018262502508677 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_24
    (by decide +kernel : (fun k _ => validB k) 7318379459641348 2882334548245352581 = true) valid_hx8_25)
    (by decide +kernel : (fun k _ => validB k) 9007328104480776 131942133538950 = true) (KTree.all_node_true valid_hx8_26
    (by decide +kernel : (fun k _ => validB k) 11259119329214465 2305966156260836486 = true) valid_hx8_27))
    (by decide +kernel : (fun k _ => validB k) 15762753315078148 16140918657151668326 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_28
    (by decide +kernel : (fun k _ => validB k) 22518255835086850 4611949901419382919 = true) valid_hx8_29)
    (by decide +kernel : (fun k _ => validB k) 36029346782642183 18447025552712797216 = true) (KTree.all_node_true valid_hx8_30
    (by decide +kernel : (fun k _ => validB k) 18447588563064455172 18890330653393630007396 = true) valid_hx8_31)))))
    (by decide +kernel : (fun k _ => validB k) 36894332598120873992 18889754175049811628160 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_32
    (by decide +kernel : (fun k _ => validB k) 55340795265572143112 18889754210233646846112 = true) valid_hx8_33)
    (by decide +kernel : (fun k _ => validB k) 73788102452444266497 75559016770565440537702 = true) (KTree.all_node_true valid_hx8_34
    (by decide +kernel : (fun k _ => validB k) 73792605854502158338 75559016708991782750341 = true) valid_hx8_35))
    (by decide +kernel : (fun k _ => validB k) 147575078618432667649 1153053446404834468 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_36
    (by decide +kernel : (fun k _ => validB k) 147576204501159641091 75559016704593736238112 = true) valid_hx8_37)
    (by decide +kernel : (fun k _ => validB k) 147577330336641712131 151119186229536741133412 = true) (KTree.all_node_true valid_hx8_38
    (by decide +kernel : (fun k _ => validB k) 147580708075017273346 151122644998448943728741 = true) valid_hx8_39)))
    (by decide +kernel : (fun k _ => validB k) 221363180701508370439 151118033312430247910563 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_40
    (by decide +kernel : (fun k _ => validB k) 295150157004937232387 2305869398432287909 = true) valid_hx8_41)
    (by decide +kernel : (fun k _ => validB k) 295151282904843943939 3458790902904917157 = true) (KTree.all_node_true valid_hx8_42
    (by decide +kernel : (fun k _ => validB k) 295168171618194423811 20752833373796306085 = true) valid_hx8_43))
    (by decide +kernel : (fun k _ => validB k) 442725235520289636355 151119186269119293951141 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_44
    (by decide +kernel : (fun k _ => validB k) 590304817686809739268 9223503978585657510 = true) valid_hx8_45)
    (by decide +kernel : (fun k _ => validB k) 2066037588089643728903 906696670589166003690663 = true) (KTree.all_node_true valid_hx8_46
    (by decide +kernel : (fun k _ => validB k) 4835777068812558502330369 4951835718464024722014209124 = true) valid_hx8_47))))
    (by decide +kernel : (fun k _ => validB k) 9671517237944455673217025 113337372080410181240004 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_48
    (by decide +kernel : (fun k _ => validB k) 9671554134247352859492353 9903671433469284930073658465 = true) valid_hx8_49)
    (by decide +kernel : (fun k _ => validB k) 9671849280182190195474434 9903671431451659102872144037 = true) (KTree.all_node_true valid_hx8_50
    (by decide +kernel : (fun k _ => validB k) 14507368090355536278650881 4952024610241026950145508548 = true) valid_hx8_51))
    (by decide +kernel : (fun k _ => validB k) 19342960691164399142043651 151119186260323066711237 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_52
    (by decide +kernel : (fun k _ => validB k) 19343108264554056044904449 302234337268991596168389 = true) valid_hx8_53)
    (by decide +kernel : (fun k _ => validB k) 29014293461105103341682691 9903595875605541423497088197 = true) (KTree.all_node_true valid_hx8_54
    (by decide +kernel : (fun k _ => validB k) 29014588608447341331087361 29710938734473616770730034306 = true) valid_hx8_55)))
    (by decide +kernel : (fun k _ => validB k) 38686068953466569473785857 453351217598344384742598 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx8_56
    (by decide +kernel : (fun k _ => validB k) 67699919688773245522280449 29710636504171634618043204806 = true) valid_hx8_57)
    (by decide +kernel : (fun k _ => validB k) 633834971594459719989379334147 9903595873299702812397014244 = true) (KTree.all_node_true valid_hx8_58
    (by decide +kernel : (fun k _ => validB k) 633839807371525154796621398019 649047010988284616990640715074755 = true) valid_hx8_59))
    (by decide +kernel : (fun k _ => validB k) 1267660271782362522949655855106 9903671432316367823513323749 = true) (KTree.all_node_true (KTree.all_node_true valid_hx8_60
    (by decide +kernel : (fun k _ => validB k) 2535330214749917656314114342913 29710636501865800404922533094 = true) valid_hx8_61)
    (by decide +kernel : (fun k _ => validB k) 7605922944330066447470864760833 2596168236459160413679669185873127 = true) (KTree.all_node_true valid_hx8_62
    (by decide +kernel : (fun k _ => validB k) 83077383571528910303184238369964033 649047010988284617008232901117189 = true) valid_hx8_63))))))

theorem grow_hx7_0 : hx7_0.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_1 : hx7_1.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_2 : hx7_2.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_3 : hx7_3.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_4 : hx7_4.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_5 : hx7_5.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_6 : hx7_6.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_7 : hx7_7.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_8 : hx7_8.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_9 : hx7_9.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_10 : hx7_10.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_11 : hx7_11.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_12 : hx7_12.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_13 : hx7_13.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_14 : hx7_14.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_15 : hx7_15.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_16 : hx7_16.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_17 : hx7_17.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_18 : hx7_18.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_19 : hx7_19.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_20 : hx7_20.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_21 : hx7_21.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_22 : hx7_22.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_23 : hx7_23.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_24 : hx7_24.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_25 : hx7_25.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_26 : hx7_26.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_27 : hx7_27.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_28 : hx7_28.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_29 : hx7_29.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_30 : hx7_30.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow_hx7_31 : hx7_31.all (growsB 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem grow7 : checkA 12 4 3 hexDirs hx7 hx8 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx7_0
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 25770262556 13194340874304 = true) grow_hx7_1)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 38655426567 4398784715876 = true) (KTree.all_node_true grow_hx7_2
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 60129869837 61572986712097 = true) grow_hx7_3))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 68722884623 70370086370374 = true) (KTree.all_node_true (KTree.all_node_true grow_hx7_4
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 120259346447 52776826584165 = true) grow_hx7_5)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 206159413272 70369750835302 = true) (KTree.all_node_true grow_hx7_6
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 481037320200 211107239174247 = true) grow_hx7_7)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 562958544797709 576469548799112261 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx7_8
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 563078802833409 576522325357233253 = true) grow_hx7_9)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 1125942858481665 43982478378115 = true) (KTree.all_node_true grow_hx7_10
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 1407387769372680 288243571230777475 = true) grow_hx7_11))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 2251829878652934 30786526910596 = true) (KTree.all_node_true (KTree.all_node_true grow_hx7_12
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 2251864238522370 2305908980179798081 = true) grow_hx7_13)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 2533322035429378 288278755065989252 = true) (KTree.all_node_true grow_hx7_14
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 3377751260856322 1729408645524882496 = true) grow_hx7_15))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 4503655462666244 57175342846085 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx7_16
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 6755459571187716 2305904582468833413 = true) grow_hx7_17)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 11259102148558849 2305948563269485702 = true) (KTree.all_node_true grow_hx7_18
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 18447025578751426564 288234774667991043 = true) grow_hx7_19))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 73788102250579820546 75559016700195689728097 = true) (KTree.all_node_true (KTree.all_node_true grow_hx7_20
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 147575078532533321731 1152965485474614436 = true) grow_hx7_21)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 147576204453914869762 75559016678205390062688 = true) (KTree.all_node_true grow_hx7_22
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 184471381391064498177 37782967092621399295140 = true) grow_hx7_23)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 295150157030706774019 2305895786442919077 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx7_24
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 442724109603203055619 151118033330022635277477 = true) grow_hx7_25)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 4835924641076255368740865 4951835716734633668943807652 = true) (KTree.all_node_true grow_hx7_26
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 9671554133121452952649730 4951835716158181712733406304 = true) grow_hx7_27))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 19342960688912573558751235 151116880390925775277253 = true) (KTree.all_node_true (KTree.all_node_true grow_hx7_28
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 19343108265116963048783875 302234913685763568700613 = true) grow_hx7_29)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 38686068950651819706941441 453348335294583136060614 = true) (KTree.all_node_true grow_hx7_30
    (by decide +kernel : (growsB 12 4 3 hexDirs hx8) 633834971742033109624807292929 9903671433469267337887613953 = true) grow_hx7_31)))))

theorem parent_hx8_0 : hx8_0.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_1 : hx8_1.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_2 : hx8_2.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_3 : hx8_3.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_4 : hx8_4.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_5 : hx8_5.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_6 : hx8_6.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_7 : hx8_7.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_8 : hx8_8.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_9 : hx8_9.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_10 : hx8_10.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_11 : hx8_11.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_12 : hx8_12.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_13 : hx8_13.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_14 : hx8_14.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_15 : hx8_15.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_16 : hx8_16.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_17 : hx8_17.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_18 : hx8_18.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_19 : hx8_19.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_20 : hx8_20.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_21 : hx8_21.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_22 : hx8_22.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_23 : hx8_23.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_24 : hx8_24.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_25 : hx8_25.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_26 : hx8_26.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_27 : hx8_27.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_28 : hx8_28.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_29 : hx8_29.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_30 : hx8_30.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_31 : hx8_31.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_32 : hx8_32.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_33 : hx8_33.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_34 : hx8_34.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_35 : hx8_35.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_36 : hx8_36.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_37 : hx8_37.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_38 : hx8_38.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_39 : hx8_39.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_40 : hx8_40.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_41 : hx8_41.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_42 : hx8_42.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_43 : hx8_43.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_44 : hx8_44.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_45 : hx8_45.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_46 : hx8_46.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_47 : hx8_47.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_48 : hx8_48.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_49 : hx8_49.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_50 : hx8_50.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_51 : hx8_51.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_52 : hx8_52.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_53 : hx8_53.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_54 : hx8_54.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_55 : hx8_55.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_56 : hx8_56.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_57 : hx8_57.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_58 : hx8_58.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_59 : hx8_59.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_60 : hx8_60.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_61 : hx8_61.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_62 : hx8_62.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent_hx8_63 : hx8_63.all (parentOK 12 4 3 hexDirs hx7) = true := by decide +kernel
theorem parent7 : checkB 12 4 3 hexDirs hx7 hx8 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 30065950735 26389487041633 = true) parent_hx8_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 47246606384 21991239213152 = true) (KTree.all_node_true parent_hx8_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 64425033758 30786594028640 = true) parent_hx8_3))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 85900066846 17592924272741 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_4
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 120260067337 52777564775525 = true) parent_hx8_5)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 206159413274 70369750837350 = true) (KTree.all_node_true parent_hx8_6
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 257699217421 131941999319072 = true) parent_hx8_7)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 515397517321 246292081026151 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_8
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 281522222268426 48379451156609 = true) parent_hx8_9)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 562988609110025 39583425242242 = true) (KTree.all_node_true parent_hx8_10
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 563078802767877 576522325290128485 = true) parent_hx8_11))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 844553779806216 288296347184926848 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_12
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 1125960037236745 1152983078130425889 = true) parent_hx8_13)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 1126028757303297 1153053446404834373 = true) (KTree.all_node_true parent_hx8_14
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 1688905695690753 26389151495169 = true) parent_hx8_15))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 2251825584472067 26389285702788 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_16
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 2251864238391299 65970898996356 = true) parent_hx8_17)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 2251928663031813 2305904582200398949 = true) (KTree.all_node_true parent_hx8_18
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 2533304856084482 288261163416815748 = true) parent_hx8_19))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 3377708311445507 1152930301706505348 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_20
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 3377802800660483 2305948563269487747 = true) parent_hx8_21)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 3940705509179393 4035278043353187425 = true) (KTree.all_node_true parent_hx8_22
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 4503694117502986 96757895669893 = true) parent_hx8_23)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 5629594024345602 1153018262502508677 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_24
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 7318379459641348 2882334548245352581 = true) parent_hx8_25)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 9007328104480776 131942133538950 = true) (KTree.all_node_true parent_hx8_26
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 11259119329214465 2305966156260836486 = true) parent_hx8_27))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 15762753315078148 16140918657151668326 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_28
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 22518255835086850 4611949901419382919 = true) parent_hx8_29)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 36029346782642183 18447025552712797216 = true) (KTree.all_node_true parent_hx8_30
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 18447588563064455172 18890330653393630007396 = true) parent_hx8_31)))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 36894332598120873992 18889754175049811628160 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_32
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 55340795265572143112 18889754210233646846112 = true) parent_hx8_33)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 73788102452444266497 75559016770565440537702 = true) (KTree.all_node_true parent_hx8_34
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 73792605854502158338 75559016708991782750341 = true) parent_hx8_35))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 147575078618432667649 1153053446404834468 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_36
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 147576204501159641091 75559016704593736238112 = true) parent_hx8_37)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 147577330336641712131 151119186229536741133412 = true) (KTree.all_node_true parent_hx8_38
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 147580708075017273346 151122644998448943728741 = true) parent_hx8_39)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 221363180701508370439 151118033312430247910563 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_40
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 295150157004937232387 2305869398432287909 = true) parent_hx8_41)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 295151282904843943939 3458790902904917157 = true) (KTree.all_node_true parent_hx8_42
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 295168171618194423811 20752833373796306085 = true) parent_hx8_43))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 442725235520289636355 151119186269119293951141 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_44
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 590304817686809739268 9223503978585657510 = true) parent_hx8_45)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 2066037588089643728903 906696670589166003690663 = true) (KTree.all_node_true parent_hx8_46
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 4835777068812558502330369 4951835718464024722014209124 = true) parent_hx8_47))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 9671517237944455673217025 113337372080410181240004 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_48
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 9671554134247352859492353 9903671433469284930073658465 = true) parent_hx8_49)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 9671849280182190195474434 9903671431451659102872144037 = true) (KTree.all_node_true parent_hx8_50
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 14507368090355536278650881 4952024610241026950145508548 = true) parent_hx8_51))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 19342960691164399142043651 151119186260323066711237 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_52
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 19343108264554056044904449 302234337268991596168389 = true) parent_hx8_53)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 29014293461105103341682691 9903595875605541423497088197 = true) (KTree.all_node_true parent_hx8_54
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 29014588608447341331087361 29710938734473616770730034306 = true) parent_hx8_55)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 38686068953466569473785857 453351217598344384742598 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx8_56
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 67699919688773245522280449 29710636504171634618043204806 = true) parent_hx8_57)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 633834971594459719989379334147 9903595873299702812397014244 = true) (KTree.all_node_true parent_hx8_58
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 633839807371525154796621398019 649047010988284616990640715074755 = true) parent_hx8_59))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 1267660271782362522949655855106 9903671432316367823513323749 = true) (KTree.all_node_true (KTree.all_node_true parent_hx8_60
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 2535330214749917656314114342913 29710636501865800404922533094 = true) parent_hx8_61)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 7605922944330066447470864760833 2596168236459160413679669185873127 = true) (KTree.all_node_true parent_hx8_62
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx7) 83077383571528910303184238369964033 649047010988284617008232901117189 = true) parent_hx8_63))))))

end MusicConjectures.TwelveHex
