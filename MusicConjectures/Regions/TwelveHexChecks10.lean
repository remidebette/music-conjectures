module

public import MusicConjectures.Regions.TwelveHexData
public import MusicConjectures.Regions.TwelveHexChecks9

/-!
# Kernel checks of the levels, step 10 to 11 (generated)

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

theorem valid_hx11_0 : hx11_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_1 : hx11_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_2 : hx11_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_3 : hx11_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_4 : hx11_4.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_5 : hx11_5.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_6 : hx11_6.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_7 : hx11_7.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_8 : hx11_8.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_9 : hx11_9.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_10 : hx11_10.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_11 : hx11_11.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_12 : hx11_12.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_13 : hx11_13.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_14 : hx11_14.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx11_15 : hx11_15.all (fun k _ => validB k) = true := by decide +kernel
theorem valid11 : validAll hx11 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx11_0
    (by decide +kernel : (fun k _ => validB k) 1970518112469000 2017806149121744993 = true) valid_hx11_1)
    (by decide +kernel : (fun k _ => validB k) 10133228017483800 1153053453048635526 = true) (KTree.all_node_true valid_hx11_2
    (by decide +kernel : (fun k _ => validB k) 126101820359507970 55341287753297954953 = true) valid_hx11_3))
    (by decide +kernel : (fun k _ => validB k) 73792605923222159370 75559016779361063807109 = true) (KTree.all_node_true (KTree.all_node_true valid_hx11_4
    (by decide +kernel : (fun k _ => validB k) 147586338004048216065 151127257194640766403715 = true) valid_hx11_5)
    (by decide +kernel : (fun k _ => validB k) 442725798934099656705 151119763204860754789541 = true) (KTree.all_node_true valid_hx11_6
    (by decide +kernel : (fun k _ => validB k) 1180609635373619544090 18447007957238442151 = true) valid_hx11_7)))
    (by decide +kernel : (fun k _ => validB k) 3541837912675867295745 1208990383350829761430696 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx11_8
    (by decide +kernel : (fun k _ => validB k) 4835813962300705922875440 4951835718464059907862741154 = true) valid_hx11_9)
    (by decide +kernel : (fun k _ => validB k) 19343108263991106092269575 302233760808240098057413 = true) (KTree.all_node_true valid_hx11_10
    (by decide +kernel : (fun k _ => validB k) 67700878918339178512252935 29711618755247149999775030470 = true) valid_hx11_11))
    (by decide +kernel : (fun k _ => validB k) 633839807482205619243173609475 14855544925100538697734950116 = true) (KTree.all_node_true (KTree.all_node_true valid_hx11_12
    (by decide +kernel : (fun k _ => validB k) 3802971143645378243006525014020 1298094021825453506573433449746662 = true) valid_hx11_13)
    (by decide +kernel : (fun k _ => validB k) 83078651226964841811044238887354370 1947126177382148665648762708822277 = true) (KTree.all_node_true valid_hx11_14
    (by decide +kernel : (fun k _ => validB k) 5444559410060631315723431958452830797825 42536269430681916864757293608360477989 = true) valid_hx11_15))))

theorem grow_hx10_0 : hx10_0.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_1 : hx10_1.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_2 : hx10_2.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_3 : hx10_3.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_4 : hx10_4.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_5 : hx10_5.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_6 : hx10_6.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_7 : hx10_7.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_8 : hx10_8.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_9 : hx10_9.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_10 : hx10_10.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_11 : hx10_11.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_12 : hx10_12.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_13 : hx10_13.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_14 : hx10_14.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_15 : hx10_15.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_16 : hx10_16.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_17 : hx10_17.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_18 : hx10_18.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_19 : hx10_19.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_20 : hx10_20.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_21 : hx10_21.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_22 : hx10_22.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_23 : hx10_23.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_24 : hx10_24.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_25 : hx10_25.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_26 : hx10_26.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_27 : hx10_27.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_28 : hx10_28.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_29 : hx10_29.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_30 : hx10_30.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_31 : hx10_31.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_32 : hx10_32.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_33 : hx10_33.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_34 : hx10_34.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_35 : hx10_35.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_36 : hx10_36.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_37 : hx10_37.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_38 : hx10_38.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_39 : hx10_39.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_40 : hx10_40.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_41 : hx10_41.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_42 : hx10_42.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_43 : hx10_43.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_44 : hx10_44.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_45 : hx10_45.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_46 : hx10_46.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_47 : hx10_47.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_48 : hx10_48.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_49 : hx10_49.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_50 : hx10_50.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_51 : hx10_51.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_52 : hx10_52.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_53 : hx10_53.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_54 : hx10_54.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_55 : hx10_55.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_56 : hx10_56.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_57 : hx10_57.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_58 : hx10_58.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_59 : hx10_59.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_60 : hx10_60.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_61 : hx10_61.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_62 : hx10_62.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow_hx10_63 : hx10_63.all (growsB 12 4 3 hexDirs hx11) = true := by decide +kernel
theorem grow10 : checkA 12 4 3 hexDirs hx10 hx11 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_0
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 64432373782 30790352120928 = true) grow_hx10_1)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 481037320252 211107239227495 = true) (KTree.all_node_true grow_hx10_2
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 4123176468487 1970332890045546 = true) grow_hx10_3))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 844489355493388 864757099958120513 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_4
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 1126028756844553 1152983078264644709 = true) grow_hx10_5)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 1689043141656584 864787889504915552 = true) (KTree.all_node_true grow_hx10_6
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 2251928663556103 2305904582737271909 = true) grow_hx10_7)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 3096254809571332 864721915787350148 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_8
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 3659221942861826 1441200260276816004 = true) grow_hx10_9)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 4504630424436742 4612178604669802600 = true) (KTree.all_node_true grow_hx10_10
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 7318413820690436 2882369733959618693 = true) grow_hx10_11))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 10133356860604424 1153185388404154502 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_12
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 15762663121158148 6917594999211167878 = true) grow_hx10_13)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 22519028929986562 11529742812119565376 = true) (KTree.all_node_true grow_hx10_14
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 36029278058250247 492584229149832 = true) grow_hx10_15))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 54043951445639171 55340443330381089896 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_16
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 18447588627489619972 864823070789996705 = true) grow_hx10_17)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 36895177190554730512 18890330719364998766688 = true) (KTree.all_node_true grow_hx10_18
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 55341076740548853772 37779796650843445407905 = true) grow_hx10_19))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 73788102259170279427 75559016713389829262404 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_20
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 73790072648431697924 3170666079735255203 = true) grow_hx10_21)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 73797109582980055049 75559016840934721594502 = true) (KTree.all_node_true grow_hx10_22
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 110684405147766423553 1729443830433850369 = true) grow_hx10_23)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 147576204518339510279 151118033417983565503586 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_24
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 147579582346909122562 5764871406294665380 = true) grow_hx10_25)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 147603226502650789889 151127257194640699294855 = true) (KTree.all_node_true grow_hx10_26
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 221364869598613209089 75561899017151279269028 = true) grow_hx10_27))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 295150720023610130437 2882400519479891109 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_28
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 295168171635374424067 20752850966116568229 = true) grow_hx10_29)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 442724672647645757441 151118609887531961943205 = true) (KTree.all_node_true grow_hx10_30
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 516516715393280245762 226681661659061677983909 = true) grow_hx10_31)))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 590311572987468054532 16140931852700487846 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_32
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 885450470967565090822 302238372463472065648806 = true) grow_hx10_33)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 1180605131580718645256 13835124026718036135 = true) (KTree.all_node_true grow_hx10_34
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 1475759792352785989633 302252207754623678678183 = true) grow_hx10_35))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 2361210263161436307457 27670248052429423784 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_36
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 3541804135678660968449 1208955795705690482279592 = true) grow_hx10_37)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 8264159359678086774787 3626795905851844158557353 = true) (KTree.all_node_true grow_hx10_38
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 2417906981150385173692424 2475917859232062939280187553 = true) grow_hx10_39)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 4835777069375572880785409 4951835719040516261180081253 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_40
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 9671554133684402906267653 9903671432892828576018075681 = true) grow_hx10_41)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 9671664813585895209893891 9903746990180093737769634978 = true) (KTree.all_node_true grow_hx10_42
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 14507331197430347403034627 4951986831885633541514464452 = true) grow_hx10_43))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 19343034478140711160053763 226677050003829509065925 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_44
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 24178737757162160632496129 4951986834767968089290048709 = true) grow_hx10_45)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 29015105116718455245766663 19807947325236655972472069316 = true) (KTree.all_node_true grow_hx10_46
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 38686216529670997619245064 604469250932765334970566 = true) grow_hx10_47))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 58029177214642900028358659 59421273004884522314451913894 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_48
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 116057173842168682272653317 39614383500116393053653046471 = true) grow_hx10_49)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 316917485981699552572401123329 324523505645260341798954378200164 = true) (KTree.all_node_true grow_hx10_50
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 633839807371525154800916430851 649047010988284616995038828694723 = true) grow_hx10_51))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 633893000107588198488898600963 649066818028913183083835395411142 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_52
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 1267669943262705290408049704962 19807267303310245218815576293 = true) grow_hx10_53)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 2535320543712296746680584634373 19807493978054335670500988134 = true) (KTree.all_node_true grow_hx10_54
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 2535368900523721528828605104129 69324868877031255243462018278 = true) grow_hx10_55)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 5070660430090131122986934337539 59421877466641408124432420071 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx10_56
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 20770138184178924350323090935316481 21268621500599067419003393289117238436 = true) grow_hx10_57)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 41541544023793485060601015919902721 42535944931935261288241175053815776486 = true) (KTree.all_node_true grow_hx10_58
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 83079918930757806103489423572336641 3245254861377584129517880130667781 = true) grow_hx10_59))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 332309534281279790356948052894416897 2596183092041862140198732114691335 = true) (KTree.all_node_true (KTree.all_node_true grow_hx10_60
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 996923532197916095629443385255919617 340284963128789154997800811638525265160 = true) grow_hx10_61)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 5444600948118591780101362337941018509313 85071240782197439865465889512577041701 = true) (KTree.all_node_true grow_hx10_62
    (by decide +kernel : (growsB 12 4 3 hexDirs hx11) 43557139889412301896594465360584791687169 340290155386033608567144260629568685056 = true) grow_hx10_63))))))

theorem parent_hx11_0 : hx11_0.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_1 : hx11_1.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_2 : hx11_2.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_3 : hx11_3.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_4 : hx11_4.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_5 : hx11_5.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_6 : hx11_6.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_7 : hx11_7.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_8 : hx11_8.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_9 : hx11_9.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_10 : hx11_10.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_11 : hx11_11.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_12 : hx11_12.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_13 : hx11_13.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_14 : hx11_14.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent_hx11_15 : hx11_15.all (parentOK 12 4 3 hexDirs hx10) = true := by decide +kernel
theorem parent10 : checkB 12 4 3 hexDirs hx10 hx11 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx11_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 1970518112469000 2017806149121744993 = true) parent_hx11_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 10133228017483800 1153053453048635526 = true) (KTree.all_node_true parent_hx11_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 126101820359507970 55341287753297954953 = true) parent_hx11_3))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 73792605923222159370 75559016779361063807109 = true) (KTree.all_node_true (KTree.all_node_true parent_hx11_4
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 147586338004048216065 151127257194640766403715 = true) parent_hx11_5)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 442725798934099656705 151119763204860754789541 = true) (KTree.all_node_true parent_hx11_6
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 1180609635373619544090 18447007957238442151 = true) parent_hx11_7)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 3541837912675867295745 1208990383350829761430696 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx11_8
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 4835813962300705922875440 4951835718464059907862741154 = true) parent_hx11_9)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 19343108263991106092269575 302233760808240098057413 = true) (KTree.all_node_true parent_hx11_10
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 67700878918339178512252935 29711618755247149999775030470 = true) parent_hx11_11))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 633839807482205619243173609475 14855544925100538697734950116 = true) (KTree.all_node_true (KTree.all_node_true parent_hx11_12
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 3802971143645378243006525014020 1298094021825453506573433449746662 = true) parent_hx11_13)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 83078651226964841811044238887354370 1947126177382148665648762708822277 = true) (KTree.all_node_true parent_hx11_14
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx10) 5444559410060631315723431958452830797825 42536269430681916864757293608360477989 = true) parent_hx11_15))))

end MusicConjectures.TwelveHex
