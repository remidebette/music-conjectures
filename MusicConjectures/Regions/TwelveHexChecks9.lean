module

public import MusicConjectures.Regions.TwelveHexData
public import MusicConjectures.Regions.TwelveHexChecks8

/-!
# Kernel checks of the levels, step 9 to 10 (generated)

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

theorem valid_hx10_0 : hx10_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_1 : hx10_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_2 : hx10_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_3 : hx10_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_4 : hx10_4.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_5 : hx10_5.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_6 : hx10_6.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_7 : hx10_7.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_8 : hx10_8.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_9 : hx10_9.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_10 : hx10_10.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_11 : hx10_11.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_12 : hx10_12.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_13 : hx10_13.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_14 : hx10_14.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_15 : hx10_15.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_16 : hx10_16.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_17 : hx10_17.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_18 : hx10_18.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_19 : hx10_19.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_20 : hx10_20.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_21 : hx10_21.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_22 : hx10_22.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_23 : hx10_23.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_24 : hx10_24.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_25 : hx10_25.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_26 : hx10_26.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_27 : hx10_27.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_28 : hx10_28.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_29 : hx10_29.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_30 : hx10_30.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_31 : hx10_31.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_32 : hx10_32.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_33 : hx10_33.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_34 : hx10_34.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_35 : hx10_35.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_36 : hx10_36.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_37 : hx10_37.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_38 : hx10_38.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_39 : hx10_39.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_40 : hx10_40.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_41 : hx10_41.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_42 : hx10_42.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_43 : hx10_43.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_44 : hx10_44.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_45 : hx10_45.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_46 : hx10_46.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_47 : hx10_47.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_48 : hx10_48.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_49 : hx10_49.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_50 : hx10_50.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_51 : hx10_51.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_52 : hx10_52.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_53 : hx10_53.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_54 : hx10_54.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_55 : hx10_55.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_56 : hx10_56.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_57 : hx10_57.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_58 : hx10_58.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_59 : hx10_59.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_60 : hx10_60.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_61 : hx10_61.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_62 : hx10_62.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx10_63 : hx10_63.all (fun k _ => validB k) = true := by decide +kernel
theorem valid10 : validAll hx10 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_0
    (by decide +kernel : (fun k _ => validB k) 64432373782 30790352120928 = true) valid_hx10_1)
    (by decide +kernel : (fun k _ => validB k) 481037320252 211107239227495 = true) (KTree.all_node_true valid_hx10_2
    (by decide +kernel : (fun k _ => validB k) 4123176468487 1970332890045546 = true) valid_hx10_3))
    (by decide +kernel : (fun k _ => validB k) 844489355493388 864757099958120513 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_4
    (by decide +kernel : (fun k _ => validB k) 1126028756844553 1152983078264644709 = true) valid_hx10_5)
    (by decide +kernel : (fun k _ => validB k) 1689043141656584 864787889504915552 = true) (KTree.all_node_true valid_hx10_6
    (by decide +kernel : (fun k _ => validB k) 2251928663556103 2305904582737271909 = true) valid_hx10_7)))
    (by decide +kernel : (fun k _ => validB k) 3096254809571332 864721915787350148 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_8
    (by decide +kernel : (fun k _ => validB k) 3659221942861826 1441200260276816004 = true) valid_hx10_9)
    (by decide +kernel : (fun k _ => validB k) 4504630424436742 4612178604669802600 = true) (KTree.all_node_true valid_hx10_10
    (by decide +kernel : (fun k _ => validB k) 7318413820690436 2882369733959618693 = true) valid_hx10_11))
    (by decide +kernel : (fun k _ => validB k) 10133356860604424 1153185388404154502 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_12
    (by decide +kernel : (fun k _ => validB k) 15762663121158148 6917594999211167878 = true) valid_hx10_13)
    (by decide +kernel : (fun k _ => validB k) 22519028929986562 11529742812119565376 = true) (KTree.all_node_true valid_hx10_14
    (by decide +kernel : (fun k _ => validB k) 36029278058250247 492584229149832 = true) valid_hx10_15))))
    (by decide +kernel : (fun k _ => validB k) 54043951445639171 55340443330381089896 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_16
    (by decide +kernel : (fun k _ => validB k) 18447588627489619972 864823070789996705 = true) valid_hx10_17)
    (by decide +kernel : (fun k _ => validB k) 36895177190554730512 18890330719364998766688 = true) (KTree.all_node_true valid_hx10_18
    (by decide +kernel : (fun k _ => validB k) 55341076740548853772 37779796650843445407905 = true) valid_hx10_19))
    (by decide +kernel : (fun k _ => validB k) 73788102259170279427 75559016713389829262404 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_20
    (by decide +kernel : (fun k _ => validB k) 73790072648431697924 3170666079735255203 = true) valid_hx10_21)
    (by decide +kernel : (fun k _ => validB k) 73797109582980055049 75559016840934721594502 = true) (KTree.all_node_true valid_hx10_22
    (by decide +kernel : (fun k _ => validB k) 110684405147766423553 1729443830433850369 = true) valid_hx10_23)))
    (by decide +kernel : (fun k _ => validB k) 147576204518339510279 151118033417983565503586 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_24
    (by decide +kernel : (fun k _ => validB k) 147579582346909122562 5764871406294665380 = true) valid_hx10_25)
    (by decide +kernel : (fun k _ => validB k) 147603226502650789889 151127257194640699294855 = true) (KTree.all_node_true valid_hx10_26
    (by decide +kernel : (fun k _ => validB k) 221364869598613209089 75561899017151279269028 = true) valid_hx10_27))
    (by decide +kernel : (fun k _ => validB k) 295150720023610130437 2882400519479891109 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_28
    (by decide +kernel : (fun k _ => validB k) 295168171635374424067 20752850966116568229 = true) valid_hx10_29)
    (by decide +kernel : (fun k _ => validB k) 442724672647645757441 151118609887531961943205 = true) (KTree.all_node_true valid_hx10_30
    (by decide +kernel : (fun k _ => validB k) 516516715393280245762 226681661659061677983909 = true) valid_hx10_31)))))
    (by decide +kernel : (fun k _ => validB k) 590311572987468054532 16140931852700487846 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_32
    (by decide +kernel : (fun k _ => validB k) 885450470967565090822 302238372463472065648806 = true) valid_hx10_33)
    (by decide +kernel : (fun k _ => validB k) 1180605131580718645256 13835124026718036135 = true) (KTree.all_node_true valid_hx10_34
    (by decide +kernel : (fun k _ => validB k) 1475759792352785989633 302252207754623678678183 = true) valid_hx10_35))
    (by decide +kernel : (fun k _ => validB k) 2361210263161436307457 27670248052429423784 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_36
    (by decide +kernel : (fun k _ => validB k) 3541804135678660968449 1208955795705690482279592 = true) valid_hx10_37)
    (by decide +kernel : (fun k _ => validB k) 8264159359678086774787 3626795905851844158557353 = true) (KTree.all_node_true valid_hx10_38
    (by decide +kernel : (fun k _ => validB k) 2417906981150385173692424 2475917859232062939280187553 = true) valid_hx10_39)))
    (by decide +kernel : (fun k _ => validB k) 4835777069375572880785409 4951835719040516261180081253 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_40
    (by decide +kernel : (fun k _ => validB k) 9671554133684402906267653 9903671432892828576018075681 = true) valid_hx10_41)
    (by decide +kernel : (fun k _ => validB k) 9671664813585895209893891 9903746990180093737769634978 = true) (KTree.all_node_true valid_hx10_42
    (by decide +kernel : (fun k _ => validB k) 14507331197430347403034627 4951986831885633541514464452 = true) valid_hx10_43))
    (by decide +kernel : (fun k _ => validB k) 19343034478140711160053763 226677050003829509065925 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_44
    (by decide +kernel : (fun k _ => validB k) 24178737757162160632496129 4951986834767968089290048709 = true) valid_hx10_45)
    (by decide +kernel : (fun k _ => validB k) 29015105116718455245766663 19807947325236655972472069316 = true) (KTree.all_node_true valid_hx10_46
    (by decide +kernel : (fun k _ => validB k) 38686216529670997619245064 604469250932765334970566 = true) valid_hx10_47))))
    (by decide +kernel : (fun k _ => validB k) 58029177214642900028358659 59421273004884522314451913894 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_48
    (by decide +kernel : (fun k _ => validB k) 116057173842168682272653317 39614383500116393053653046471 = true) valid_hx10_49)
    (by decide +kernel : (fun k _ => validB k) 316917485981699552572401123329 324523505645260341798954378200164 = true) (KTree.all_node_true valid_hx10_50
    (by decide +kernel : (fun k _ => validB k) 633839807371525154800916430851 649047010988284616995038828694723 = true) valid_hx10_51))
    (by decide +kernel : (fun k _ => validB k) 633893000107588198488898600963 649066818028913183083835395411142 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_52
    (by decide +kernel : (fun k _ => validB k) 1267669943262705290408049704962 19807267303310245218815576293 = true) valid_hx10_53)
    (by decide +kernel : (fun k _ => validB k) 2535320543712296746680584634373 19807493978054335670500988134 = true) (KTree.all_node_true valid_hx10_54
    (by decide +kernel : (fun k _ => validB k) 2535368900523721528828605104129 69324868877031255243462018278 = true) valid_hx10_55)))
    (by decide +kernel : (fun k _ => validB k) 5070660430090131122986934337539 59421877466641408124432420071 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx10_56
    (by decide +kernel : (fun k _ => validB k) 20770138184178924350323090935316481 21268621500599067419003393289117238436 = true) valid_hx10_57)
    (by decide +kernel : (fun k _ => validB k) 41541544023793485060601015919902721 42535944931935261288241175053815776486 = true) (KTree.all_node_true valid_hx10_58
    (by decide +kernel : (fun k _ => validB k) 83079918930757806103489423572336641 3245254861377584129517880130667781 = true) valid_hx10_59))
    (by decide +kernel : (fun k _ => validB k) 332309534281279790356948052894416897 2596183092041862140198732114691335 = true) (KTree.all_node_true (KTree.all_node_true valid_hx10_60
    (by decide +kernel : (fun k _ => validB k) 996923532197916095629443385255919617 340284963128789154997800811638525265160 = true) valid_hx10_61)
    (by decide +kernel : (fun k _ => validB k) 5444600948118591780101362337941018509313 85071240782197439865465889512577041701 = true) (KTree.all_node_true valid_hx10_62
    (by decide +kernel : (fun k _ => validB k) 43557139889412301896594465360584791687169 340290155386033608567144260629568685056 = true) valid_hx10_63))))))

theorem grow_hx9_0 : hx9_0.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_1 : hx9_1.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_2 : hx9_2.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_3 : hx9_3.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_4 : hx9_4.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_5 : hx9_5.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_6 : hx9_6.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_7 : hx9_7.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_8 : hx9_8.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_9 : hx9_9.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_10 : hx9_10.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_11 : hx9_11.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_12 : hx9_12.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_13 : hx9_13.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_14 : hx9_14.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_15 : hx9_15.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_16 : hx9_16.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_17 : hx9_17.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_18 : hx9_18.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_19 : hx9_19.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_20 : hx9_20.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_21 : hx9_21.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_22 : hx9_22.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_23 : hx9_23.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_24 : hx9_24.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_25 : hx9_25.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_26 : hx9_26.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_27 : hx9_27.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_28 : hx9_28.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_29 : hx9_29.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_30 : hx9_30.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_31 : hx9_31.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_32 : hx9_32.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_33 : hx9_33.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_34 : hx9_34.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_35 : hx9_35.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_36 : hx9_36.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_37 : hx9_37.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_38 : hx9_38.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_39 : hx9_39.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_40 : hx9_40.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_41 : hx9_41.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_42 : hx9_42.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_43 : hx9_43.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_44 : hx9_44.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_45 : hx9_45.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_46 : hx9_46.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_47 : hx9_47.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_48 : hx9_48.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_49 : hx9_49.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_50 : hx9_50.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_51 : hx9_51.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_52 : hx9_52.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_53 : hx9_53.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_54 : hx9_54.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_55 : hx9_55.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_56 : hx9_56.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_57 : hx9_57.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_58 : hx9_58.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_59 : hx9_59.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_60 : hx9_60.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_61 : hx9_61.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_62 : hx9_62.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow_hx9_63 : hx9_63.all (growsB 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem grow9 : checkA 12 4 3 hexDirs hx9 hx10 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_0
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 60131967036 30787533568064 = true) grow_hx9_1)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 85900329020 17593192738917 = true) (KTree.all_node_true grow_hx9_2
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 223339020318 87961668450406 = true) grow_hx9_3))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 481044201479 211114285603943 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_4
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 281505042202638 288243571029456995 = true) grow_hx9_5)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 563014378651660 576526723739295779 = true) (KTree.all_node_true grow_hx9_6
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 844519423344644 288278756676601984 = true) grow_hx9_7)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 1125964335022120 576491540508069984 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_8
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 1688875632033801 1152947894899188866 = true) grow_hx9_9)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 1970384967434248 864721915250479232 = true) (KTree.all_node_true grow_hx9_10
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 2251894303686663 96757761449092 = true) grow_hx9_11))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 2252315211333639 2306089301428935783 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_12
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 3377712606412803 1152934699753016452 = true) grow_hx9_13)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 3377957420269569 26390292345856 = true) (KTree.all_node_true grow_hx9_14
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 4503664053321740 65972174073989 = true) grow_hx9_15))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 5629611204345858 1153035854822770821 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_16
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 7881346593456130 3458812893271689349 = true) grow_hx9_17)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 9008230047875073 9223864619070653544 = true) (KTree.all_node_true grow_hx9_18
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 13510863306948620 4611751989460611206 = true) grow_hx9_19))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 18014656208437257 263883730199687 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_20
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 27021726614421513 9223503979458077831 = true) grow_hx9_21)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 36029312417923075 527768534125704 = true) (KTree.all_node_true grow_hx9_22
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 63050635302797313 27670362402645345416 = true) grow_hx9_23)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 36893769686820651014 288296347184928930 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_24
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 36895458566746144776 18890330670985950269568 = true) grow_hx9_25)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 55341921156889051160 18890330666587903766688 = true) (KTree.all_node_true grow_hx9_26
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 73788102315005837315 75559016700197233232997 = true) grow_hx9_27))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 73790354252256968706 75561322613573647599718 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_28
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 110681871872977010696 113338236793530412441697 = true) grow_hx9_29)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 147576204445324869639 2305900184019672228 = true) (KTree.all_node_true grow_hx9_30
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 147577330345231843331 3458821688760732836 = true) grow_hx9_31)))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 147581833919089410050 151119186247129128503429 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_32
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 221361491898892746753 75558440252637525836964 = true) grow_hx9_33)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 221373313903749103617 151128409711524758684835 = true) (KTree.all_node_true grow_hx9_34
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 295151282891959173123 3458777708899601573 = true) grow_hx9_35))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 295160290198587834369 12682259696648717477 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_36
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 442724391108244406274 151118321591184978348197 = true) grow_hx9_37)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 590300314022757793806 4611751989393504422 = true) (KTree.all_node_true grow_hx9_38
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 664088416217503105032 75563628399408592199846 = true) grow_hx9_39)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 1180601753936833675265 10376416688508765351 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_40
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 2361201256073850716163 18446990364783938728 = true) grow_hx9_41)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 4722420526305692221443 55340478512135933097 = true) (KTree.all_node_true grow_hx9_42
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 2417943874920003274276872 94449347322803061268674 = true) grow_hx9_43))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 7253739389069166112735233 2476068977265304999844381891 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_44
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 9671554138187998238670852 4951835718752255098165921856 = true) grow_hx9_45)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 9671849282433990009159682 9903671433757502112085837989 = true) (KTree.all_node_true grow_hx9_46
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 16925109050246252277727233 14855431588881401782594438338 = true) grow_hx9_47))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 19343034478140668210511875 226677049959849178172613 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_48
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 19343329626045881923010561 528908504898690776827077 = true) grow_hx9_49)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 29014441035620651561517057 9903746991909462800607478981 = true) (KTree.all_node_true grow_hx9_50
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 38685921378951132923297795 302234913791316684967110 = true) grow_hx9_51))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 58028660703557036347162626 19807267303310236422722554054 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_52
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 77372137902429547910135811 906697823519466435120327 = true) grow_hx9_53)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 633834971594459720006559203331 9903595873299720404583058660 = true) (KTree.all_node_true grow_hx9_54
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 633839807445312131091459604483 324525981411999811118827317494816 = true) grow_hx9_55)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 950747621799090459998983225345 649047011063841904255802802177251 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx9_56
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 1901480736266984615559060127746 649042059303685339199853488507109 = true) grow_hx9_57)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 2535330214934385097034029924353 29710825396525097598477927654 = true) (KTree.all_node_true grow_hx9_58
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 5070641086834295431219829669889 39614383490893038609252746471 = true) grow_hx9_59))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 41538691814778637928855067663859713 324553216017306225763358821319940 = true) (KTree.all_node_true (KTree.all_node_true grow_hx9_60
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 83077383571528910303184225485324290 649047010988284616995039030020357 = true) grow_hx9_61)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 332309534276443939505662863605891073 2596178140130590424164900664247559 = true) (KTree.all_node_true grow_hx9_62
    (by decide +kernel : (growsB 12 4 3 hexDirs hx10) 5444559409743718665629481682864009445379 42535944912128220659675090655295573285 = true) grow_hx9_63))))))

theorem parent_hx10_0 : hx10_0.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_1 : hx10_1.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_2 : hx10_2.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_3 : hx10_3.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_4 : hx10_4.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_5 : hx10_5.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_6 : hx10_6.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_7 : hx10_7.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_8 : hx10_8.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_9 : hx10_9.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_10 : hx10_10.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_11 : hx10_11.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_12 : hx10_12.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_13 : hx10_13.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_14 : hx10_14.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_15 : hx10_15.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_16 : hx10_16.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_17 : hx10_17.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_18 : hx10_18.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_19 : hx10_19.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_20 : hx10_20.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_21 : hx10_21.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_22 : hx10_22.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_23 : hx10_23.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_24 : hx10_24.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_25 : hx10_25.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_26 : hx10_26.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_27 : hx10_27.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_28 : hx10_28.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_29 : hx10_29.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_30 : hx10_30.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_31 : hx10_31.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_32 : hx10_32.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_33 : hx10_33.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_34 : hx10_34.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_35 : hx10_35.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_36 : hx10_36.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_37 : hx10_37.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_38 : hx10_38.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_39 : hx10_39.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_40 : hx10_40.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_41 : hx10_41.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_42 : hx10_42.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_43 : hx10_43.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_44 : hx10_44.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_45 : hx10_45.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_46 : hx10_46.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_47 : hx10_47.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_48 : hx10_48.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_49 : hx10_49.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_50 : hx10_50.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_51 : hx10_51.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_52 : hx10_52.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_53 : hx10_53.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_54 : hx10_54.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_55 : hx10_55.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_56 : hx10_56.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_57 : hx10_57.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_58 : hx10_58.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_59 : hx10_59.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_60 : hx10_60.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_61 : hx10_61.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_62 : hx10_62.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent_hx10_63 : hx10_63.all (parentOK 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem parent9 : checkB 12 4 3 hexDirs hx9 hx10 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 64432373782 30790352120928 = true) parent_hx10_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 481037320252 211107239227495 = true) (KTree.all_node_true parent_hx10_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 4123176468487 1970332890045546 = true) parent_hx10_3))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 844489355493388 864757099958120513 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_4
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 1126028756844553 1152983078264644709 = true) parent_hx10_5)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 1689043141656584 864787889504915552 = true) (KTree.all_node_true parent_hx10_6
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 2251928663556103 2305904582737271909 = true) parent_hx10_7)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 3096254809571332 864721915787350148 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_8
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 3659221942861826 1441200260276816004 = true) parent_hx10_9)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 4504630424436742 4612178604669802600 = true) (KTree.all_node_true parent_hx10_10
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 7318413820690436 2882369733959618693 = true) parent_hx10_11))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 10133356860604424 1153185388404154502 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_12
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 15762663121158148 6917594999211167878 = true) parent_hx10_13)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 22519028929986562 11529742812119565376 = true) (KTree.all_node_true parent_hx10_14
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 36029278058250247 492584229149832 = true) parent_hx10_15))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 54043951445639171 55340443330381089896 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_16
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 18447588627489619972 864823070789996705 = true) parent_hx10_17)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 36895177190554730512 18890330719364998766688 = true) (KTree.all_node_true parent_hx10_18
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 55341076740548853772 37779796650843445407905 = true) parent_hx10_19))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 73788102259170279427 75559016713389829262404 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_20
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 73790072648431697924 3170666079735255203 = true) parent_hx10_21)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 73797109582980055049 75559016840934721594502 = true) (KTree.all_node_true parent_hx10_22
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 110684405147766423553 1729443830433850369 = true) parent_hx10_23)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 147576204518339510279 151118033417983565503586 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_24
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 147579582346909122562 5764871406294665380 = true) parent_hx10_25)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 147603226502650789889 151127257194640699294855 = true) (KTree.all_node_true parent_hx10_26
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 221364869598613209089 75561899017151279269028 = true) parent_hx10_27))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 295150720023610130437 2882400519479891109 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_28
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 295168171635374424067 20752850966116568229 = true) parent_hx10_29)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 442724672647645757441 151118609887531961943205 = true) (KTree.all_node_true parent_hx10_30
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 516516715393280245762 226681661659061677983909 = true) parent_hx10_31)))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 590311572987468054532 16140931852700487846 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_32
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 885450470967565090822 302238372463472065648806 = true) parent_hx10_33)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 1180605131580718645256 13835124026718036135 = true) (KTree.all_node_true parent_hx10_34
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 1475759792352785989633 302252207754623678678183 = true) parent_hx10_35))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 2361210263161436307457 27670248052429423784 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_36
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 3541804135678660968449 1208955795705690482279592 = true) parent_hx10_37)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 8264159359678086774787 3626795905851844158557353 = true) (KTree.all_node_true parent_hx10_38
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 2417906981150385173692424 2475917859232062939280187553 = true) parent_hx10_39)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 4835777069375572880785409 4951835719040516261180081253 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_40
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 9671554133684402906267653 9903671432892828576018075681 = true) parent_hx10_41)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 9671664813585895209893891 9903746990180093737769634978 = true) (KTree.all_node_true parent_hx10_42
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 14507331197430347403034627 4951986831885633541514464452 = true) parent_hx10_43))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 19343034478140711160053763 226677050003829509065925 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_44
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 24178737757162160632496129 4951986834767968089290048709 = true) parent_hx10_45)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 29015105116718455245766663 19807947325236655972472069316 = true) (KTree.all_node_true parent_hx10_46
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 38686216529670997619245064 604469250932765334970566 = true) parent_hx10_47))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 58029177214642900028358659 59421273004884522314451913894 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_48
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 116057173842168682272653317 39614383500116393053653046471 = true) parent_hx10_49)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 316917485981699552572401123329 324523505645260341798954378200164 = true) (KTree.all_node_true parent_hx10_50
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 633839807371525154800916430851 649047010988284616995038828694723 = true) parent_hx10_51))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 633893000107588198488898600963 649066818028913183083835395411142 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_52
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 1267669943262705290408049704962 19807267303310245218815576293 = true) parent_hx10_53)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 2535320543712296746680584634373 19807493978054335670500988134 = true) (KTree.all_node_true parent_hx10_54
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 2535368900523721528828605104129 69324868877031255243462018278 = true) parent_hx10_55)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 5070660430090131122986934337539 59421877466641408124432420071 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx10_56
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 20770138184178924350323090935316481 21268621500599067419003393289117238436 = true) parent_hx10_57)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 41541544023793485060601015919902721 42535944931935261288241175053815776486 = true) (KTree.all_node_true parent_hx10_58
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 83079918930757806103489423572336641 3245254861377584129517880130667781 = true) parent_hx10_59))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 332309534281279790356948052894416897 2596183092041862140198732114691335 = true) (KTree.all_node_true (KTree.all_node_true parent_hx10_60
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 996923532197916095629443385255919617 340284963128789154997800811638525265160 = true) parent_hx10_61)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 5444600948118591780101362337941018509313 85071240782197439865465889512577041701 = true) (KTree.all_node_true parent_hx10_62
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx9) 43557139889412301896594465360584791687169 340290155386033608567144260629568685056 = true) parent_hx10_63))))))

end MusicConjectures.TwelveHex
