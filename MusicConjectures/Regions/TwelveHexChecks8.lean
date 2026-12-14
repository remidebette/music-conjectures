module

public import MusicConjectures.Regions.TwelveHexData
public import MusicConjectures.Regions.TwelveHexChecks7

/-!
# Kernel checks of the levels, step 8 to 9 (generated)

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

theorem valid_hx9_0 : hx9_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_1 : hx9_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_2 : hx9_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_3 : hx9_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_4 : hx9_4.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_5 : hx9_5.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_6 : hx9_6.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_7 : hx9_7.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_8 : hx9_8.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_9 : hx9_9.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_10 : hx9_10.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_11 : hx9_11.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_12 : hx9_12.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_13 : hx9_13.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_14 : hx9_14.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_15 : hx9_15.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_16 : hx9_16.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_17 : hx9_17.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_18 : hx9_18.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_19 : hx9_19.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_20 : hx9_20.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_21 : hx9_21.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_22 : hx9_22.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_23 : hx9_23.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_24 : hx9_24.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_25 : hx9_25.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_26 : hx9_26.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_27 : hx9_27.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_28 : hx9_28.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_29 : hx9_29.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_30 : hx9_30.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_31 : hx9_31.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_32 : hx9_32.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_33 : hx9_33.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_34 : hx9_34.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_35 : hx9_35.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_36 : hx9_36.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_37 : hx9_37.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_38 : hx9_38.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_39 : hx9_39.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_40 : hx9_40.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_41 : hx9_41.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_42 : hx9_42.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_43 : hx9_43.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_44 : hx9_44.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_45 : hx9_45.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_46 : hx9_46.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_47 : hx9_47.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_48 : hx9_48.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_49 : hx9_49.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_50 : hx9_50.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_51 : hx9_51.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_52 : hx9_52.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_53 : hx9_53.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_54 : hx9_54.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_55 : hx9_55.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_56 : hx9_56.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_57 : hx9_57.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_58 : hx9_58.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_59 : hx9_59.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_60 : hx9_60.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_61 : hx9_61.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_62 : hx9_62.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx9_63 : hx9_63.all (fun k _ => validB k) = true := by decide +kernel
theorem valid9 : validAll hx9 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_0
    (by decide +kernel : (fun k _ => validB k) 60131967036 30787533568064 = true) valid_hx9_1)
    (by decide +kernel : (fun k _ => validB k) 85900329020 17593192738917 = true) (KTree.all_node_true valid_hx9_2
    (by decide +kernel : (fun k _ => validB k) 223339020318 87961668450406 = true) valid_hx9_3))
    (by decide +kernel : (fun k _ => validB k) 481044201479 211114285603943 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_4
    (by decide +kernel : (fun k _ => validB k) 281505042202638 288243571029456995 = true) valid_hx9_5)
    (by decide +kernel : (fun k _ => validB k) 563014378651660 576526723739295779 = true) (KTree.all_node_true valid_hx9_6
    (by decide +kernel : (fun k _ => validB k) 844519423344644 288278756676601984 = true) valid_hx9_7)))
    (by decide +kernel : (fun k _ => validB k) 1125964335022120 576491540508069984 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_8
    (by decide +kernel : (fun k _ => validB k) 1688875632033801 1152947894899188866 = true) valid_hx9_9)
    (by decide +kernel : (fun k _ => validB k) 1970384967434248 864721915250479232 = true) (KTree.all_node_true valid_hx9_10
    (by decide +kernel : (fun k _ => validB k) 2251894303686663 96757761449092 = true) valid_hx9_11))
    (by decide +kernel : (fun k _ => validB k) 2252315211333639 2306089301428935783 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_12
    (by decide +kernel : (fun k _ => validB k) 3377712606412803 1152934699753016452 = true) valid_hx9_13)
    (by decide +kernel : (fun k _ => validB k) 3377957420269569 26390292345856 = true) (KTree.all_node_true valid_hx9_14
    (by decide +kernel : (fun k _ => validB k) 4503664053321740 65972174073989 = true) valid_hx9_15))))
    (by decide +kernel : (fun k _ => validB k) 5629611204345858 1153035854822770821 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_16
    (by decide +kernel : (fun k _ => validB k) 7881346593456130 3458812893271689349 = true) valid_hx9_17)
    (by decide +kernel : (fun k _ => validB k) 9008230047875073 9223864619070653544 = true) (KTree.all_node_true valid_hx9_18
    (by decide +kernel : (fun k _ => validB k) 13510863306948620 4611751989460611206 = true) valid_hx9_19))
    (by decide +kernel : (fun k _ => validB k) 18014656208437257 263883730199687 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_20
    (by decide +kernel : (fun k _ => validB k) 27021726614421513 9223503979458077831 = true) valid_hx9_21)
    (by decide +kernel : (fun k _ => validB k) 36029312417923075 527768534125704 = true) (KTree.all_node_true valid_hx9_22
    (by decide +kernel : (fun k _ => validB k) 63050635302797313 27670362402645345416 = true) valid_hx9_23)))
    (by decide +kernel : (fun k _ => validB k) 36893769686820651014 288296347184928930 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_24
    (by decide +kernel : (fun k _ => validB k) 36895458566746144776 18890330670985950269568 = true) valid_hx9_25)
    (by decide +kernel : (fun k _ => validB k) 55341921156889051160 18890330666587903766688 = true) (KTree.all_node_true valid_hx9_26
    (by decide +kernel : (fun k _ => validB k) 73788102315005837315 75559016700197233232997 = true) valid_hx9_27))
    (by decide +kernel : (fun k _ => validB k) 73790354252256968706 75561322613573647599718 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_28
    (by decide +kernel : (fun k _ => validB k) 110681871872977010696 113338236793530412441697 = true) valid_hx9_29)
    (by decide +kernel : (fun k _ => validB k) 147576204445324869639 2305900184019672228 = true) (KTree.all_node_true valid_hx9_30
    (by decide +kernel : (fun k _ => validB k) 147577330345231843331 3458821688760732836 = true) valid_hx9_31)))))
    (by decide +kernel : (fun k _ => validB k) 147581833919089410050 151119186247129128503429 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_32
    (by decide +kernel : (fun k _ => validB k) 221361491898892746753 75558440252637525836964 = true) valid_hx9_33)
    (by decide +kernel : (fun k _ => validB k) 221373313903749103617 151128409711524758684835 = true) (KTree.all_node_true valid_hx9_34
    (by decide +kernel : (fun k _ => validB k) 295151282891959173123 3458777708899601573 = true) valid_hx9_35))
    (by decide +kernel : (fun k _ => validB k) 295160290198587834369 12682259696648717477 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_36
    (by decide +kernel : (fun k _ => validB k) 442724391108244406274 151118321591184978348197 = true) valid_hx9_37)
    (by decide +kernel : (fun k _ => validB k) 590300314022757793806 4611751989393504422 = true) (KTree.all_node_true valid_hx9_38
    (by decide +kernel : (fun k _ => validB k) 664088416217503105032 75563628399408592199846 = true) valid_hx9_39)))
    (by decide +kernel : (fun k _ => validB k) 1180601753936833675265 10376416688508765351 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_40
    (by decide +kernel : (fun k _ => validB k) 2361201256073850716163 18446990364783938728 = true) valid_hx9_41)
    (by decide +kernel : (fun k _ => validB k) 4722420526305692221443 55340478512135933097 = true) (KTree.all_node_true valid_hx9_42
    (by decide +kernel : (fun k _ => validB k) 2417943874920003274276872 94449347322803061268674 = true) valid_hx9_43))
    (by decide +kernel : (fun k _ => validB k) 7253739389069166112735233 2476068977265304999844381891 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_44
    (by decide +kernel : (fun k _ => validB k) 9671554138187998238670852 4951835718752255098165921856 = true) valid_hx9_45)
    (by decide +kernel : (fun k _ => validB k) 9671849282433990009159682 9903671433757502112085837989 = true) (KTree.all_node_true valid_hx9_46
    (by decide +kernel : (fun k _ => validB k) 16925109050246252277727233 14855431588881401782594438338 = true) valid_hx9_47))))
    (by decide +kernel : (fun k _ => validB k) 19343034478140668210511875 226677049959849178172613 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_48
    (by decide +kernel : (fun k _ => validB k) 19343329626045881923010561 528908504898690776827077 = true) valid_hx9_49)
    (by decide +kernel : (fun k _ => validB k) 29014441035620651561517057 9903746991909462800607478981 = true) (KTree.all_node_true valid_hx9_50
    (by decide +kernel : (fun k _ => validB k) 38685921378951132923297795 302234913791316684967110 = true) valid_hx9_51))
    (by decide +kernel : (fun k _ => validB k) 58028660703557036347162626 19807267303310236422722554054 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_52
    (by decide +kernel : (fun k _ => validB k) 77372137902429547910135811 906697823519466435120327 = true) valid_hx9_53)
    (by decide +kernel : (fun k _ => validB k) 633834971594459720006559203331 9903595873299720404583058660 = true) (KTree.all_node_true valid_hx9_54
    (by decide +kernel : (fun k _ => validB k) 633839807445312131091459604483 324525981411999811118827317494816 = true) valid_hx9_55)))
    (by decide +kernel : (fun k _ => validB k) 950747621799090459998983225345 649047011063841904255802802177251 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx9_56
    (by decide +kernel : (fun k _ => validB k) 1901480736266984615559060127746 649042059303685339199853488507109 = true) valid_hx9_57)
    (by decide +kernel : (fun k _ => validB k) 2535330214934385097034029924353 29710825396525097598477927654 = true) (KTree.all_node_true valid_hx9_58
    (by decide +kernel : (fun k _ => validB k) 5070641086834295431219829669889 39614383490893038609252746471 = true) valid_hx9_59))
    (by decide +kernel : (fun k _ => validB k) 41538691814778637928855067663859713 324553216017306225763358821319940 = true) (KTree.all_node_true (KTree.all_node_true valid_hx9_60
    (by decide +kernel : (fun k _ => validB k) 83077383571528910303184225485324290 649047010988284616995039030020357 = true) valid_hx9_61)
    (by decide +kernel : (fun k _ => validB k) 332309534276443939505662863605891073 2596178140130590424164900664247559 = true) (KTree.all_node_true valid_hx9_62
    (by decide +kernel : (fun k _ => validB k) 5444559409743718665629481682864009445379 42535944912128220659675090655295573285 = true) valid_hx9_63))))))

theorem grow_hx8_0 : hx8_0.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_1 : hx8_1.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_2 : hx8_2.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_3 : hx8_3.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_4 : hx8_4.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_5 : hx8_5.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_6 : hx8_6.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_7 : hx8_7.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_8 : hx8_8.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_9 : hx8_9.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_10 : hx8_10.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_11 : hx8_11.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_12 : hx8_12.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_13 : hx8_13.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_14 : hx8_14.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_15 : hx8_15.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_16 : hx8_16.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_17 : hx8_17.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_18 : hx8_18.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_19 : hx8_19.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_20 : hx8_20.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_21 : hx8_21.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_22 : hx8_22.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_23 : hx8_23.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_24 : hx8_24.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_25 : hx8_25.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_26 : hx8_26.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_27 : hx8_27.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_28 : hx8_28.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_29 : hx8_29.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_30 : hx8_30.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_31 : hx8_31.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_32 : hx8_32.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_33 : hx8_33.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_34 : hx8_34.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_35 : hx8_35.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_36 : hx8_36.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_37 : hx8_37.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_38 : hx8_38.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_39 : hx8_39.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_40 : hx8_40.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_41 : hx8_41.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_42 : hx8_42.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_43 : hx8_43.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_44 : hx8_44.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_45 : hx8_45.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_46 : hx8_46.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_47 : hx8_47.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_48 : hx8_48.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_49 : hx8_49.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_50 : hx8_50.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_51 : hx8_51.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_52 : hx8_52.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_53 : hx8_53.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_54 : hx8_54.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_55 : hx8_55.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_56 : hx8_56.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_57 : hx8_57.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_58 : hx8_58.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_59 : hx8_59.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_60 : hx8_60.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_61 : hx8_61.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_62 : hx8_62.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow_hx8_63 : hx8_63.all (growsB 12 4 3 hexDirs hx9) = true := by decide +kernel
theorem grow8 : checkA 12 4 3 hexDirs hx8 hx9 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_0
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 30065950735 26389487041633 = true) grow_hx8_1)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 47246606384 21991239213152 = true) (KTree.all_node_true grow_hx8_2
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 64425033758 30786594028640 = true) grow_hx8_3))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 85900066846 17592924272741 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_4
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 120260067337 52777564775525 = true) grow_hx8_5)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 206159413274 70369750837350 = true) (KTree.all_node_true grow_hx8_6
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 257699217421 131941999319072 = true) grow_hx8_7)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 515397517321 246292081026151 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_8
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 281522222268426 48379451156609 = true) grow_hx8_9)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 562988609110025 39583425242242 = true) (KTree.all_node_true grow_hx8_10
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 563078802767877 576522325290128485 = true) grow_hx8_11))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 844553779806216 288296347184926848 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_12
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 1125960037236745 1152983078130425889 = true) grow_hx8_13)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 1126028757303297 1153053446404834373 = true) (KTree.all_node_true grow_hx8_14
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 1688905695690753 26389151495169 = true) grow_hx8_15))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 2251825584472067 26389285702788 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_16
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 2251864238391299 65970898996356 = true) grow_hx8_17)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 2251928663031813 2305904582200398949 = true) (KTree.all_node_true grow_hx8_18
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 2533304856084482 288261163416815748 = true) grow_hx8_19))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 3377708311445507 1152930301706505348 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_20
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 3377802800660483 2305948563269487747 = true) grow_hx8_21)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 3940705509179393 4035278043353187425 = true) (KTree.all_node_true grow_hx8_22
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 4503694117502986 96757895669893 = true) grow_hx8_23)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 5629594024345602 1153018262502508677 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_24
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 7318379459641348 2882334548245352581 = true) grow_hx8_25)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 9007328104480776 131942133538950 = true) (KTree.all_node_true grow_hx8_26
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 11259119329214465 2305966156260836486 = true) grow_hx8_27))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 15762753315078148 16140918657151668326 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_28
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 22518255835086850 4611949901419382919 = true) grow_hx8_29)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 36029346782642183 18447025552712797216 = true) (KTree.all_node_true grow_hx8_30
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 18447588563064455172 18890330653393630007396 = true) grow_hx8_31)))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 36894332598120873992 18889754175049811628160 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_32
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 55340795265572143112 18889754210233646846112 = true) grow_hx8_33)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 73788102452444266497 75559016770565440537702 = true) (KTree.all_node_true grow_hx8_34
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 73792605854502158338 75559016708991782750341 = true) grow_hx8_35))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 147575078618432667649 1153053446404834468 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_36
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 147576204501159641091 75559016704593736238112 = true) grow_hx8_37)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 147577330336641712131 151119186229536741133412 = true) (KTree.all_node_true grow_hx8_38
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 147580708075017273346 151122644998448943728741 = true) grow_hx8_39)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 221363180701508370439 151118033312430247910563 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_40
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 295150157004937232387 2305869398432287909 = true) grow_hx8_41)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 295151282904843943939 3458790902904917157 = true) (KTree.all_node_true grow_hx8_42
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 295168171618194423811 20752833373796306085 = true) grow_hx8_43))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 442725235520289636355 151119186269119293951141 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_44
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 590304817686809739268 9223503978585657510 = true) grow_hx8_45)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 2066037588089643728903 906696670589166003690663 = true) (KTree.all_node_true grow_hx8_46
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 4835777068812558502330369 4951835718464024722014209124 = true) grow_hx8_47))))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 9671517237944455673217025 113337372080410181240004 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_48
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 9671554134247352859492353 9903671433469284930073658465 = true) grow_hx8_49)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 9671849280182190195474434 9903671431451659102872144037 = true) (KTree.all_node_true grow_hx8_50
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 14507368090355536278650881 4952024610241026950145508548 = true) grow_hx8_51))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 19342960691164399142043651 151119186260323066711237 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_52
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 19343108264554056044904449 302234337268991596168389 = true) grow_hx8_53)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 29014293461105103341682691 9903595875605541423497088197 = true) (KTree.all_node_true grow_hx8_54
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 29014588608447341331087361 29710938734473616770730034306 = true) grow_hx8_55)))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 38686068953466569473785857 453351217598344384742598 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true grow_hx8_56
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 67699919688773245522280449 29710636504171634618043204806 = true) grow_hx8_57)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 633834971594459719989379334147 9903595873299702812397014244 = true) (KTree.all_node_true grow_hx8_58
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 633839807371525154796621398019 649047010988284616990640715074755 = true) grow_hx8_59))
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 1267660271782362522949655855106 9903671432316367823513323749 = true) (KTree.all_node_true (KTree.all_node_true grow_hx8_60
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 2535330214749917656314114342913 29710636501865800404922533094 = true) grow_hx8_61)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 7605922944330066447470864760833 2596168236459160413679669185873127 = true) (KTree.all_node_true grow_hx8_62
    (by decide +kernel : (growsB 12 4 3 hexDirs hx9) 83077383571528910303184238369964033 649047010988284617008232901117189 = true) grow_hx8_63))))))

theorem parent_hx9_0 : hx9_0.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_1 : hx9_1.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_2 : hx9_2.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_3 : hx9_3.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_4 : hx9_4.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_5 : hx9_5.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_6 : hx9_6.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_7 : hx9_7.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_8 : hx9_8.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_9 : hx9_9.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_10 : hx9_10.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_11 : hx9_11.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_12 : hx9_12.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_13 : hx9_13.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_14 : hx9_14.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_15 : hx9_15.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_16 : hx9_16.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_17 : hx9_17.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_18 : hx9_18.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_19 : hx9_19.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_20 : hx9_20.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_21 : hx9_21.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_22 : hx9_22.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_23 : hx9_23.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_24 : hx9_24.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_25 : hx9_25.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_26 : hx9_26.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_27 : hx9_27.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_28 : hx9_28.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_29 : hx9_29.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_30 : hx9_30.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_31 : hx9_31.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_32 : hx9_32.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_33 : hx9_33.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_34 : hx9_34.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_35 : hx9_35.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_36 : hx9_36.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_37 : hx9_37.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_38 : hx9_38.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_39 : hx9_39.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_40 : hx9_40.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_41 : hx9_41.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_42 : hx9_42.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_43 : hx9_43.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_44 : hx9_44.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_45 : hx9_45.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_46 : hx9_46.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_47 : hx9_47.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_48 : hx9_48.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_49 : hx9_49.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_50 : hx9_50.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_51 : hx9_51.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_52 : hx9_52.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_53 : hx9_53.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_54 : hx9_54.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_55 : hx9_55.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_56 : hx9_56.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_57 : hx9_57.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_58 : hx9_58.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_59 : hx9_59.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_60 : hx9_60.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_61 : hx9_61.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_62 : hx9_62.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent_hx9_63 : hx9_63.all (parentOK 12 4 3 hexDirs hx8) = true := by decide +kernel
theorem parent8 : checkB 12 4 3 hexDirs hx8 hx9 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 60131967036 30787533568064 = true) parent_hx9_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 85900329020 17593192738917 = true) (KTree.all_node_true parent_hx9_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 223339020318 87961668450406 = true) parent_hx9_3))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 481044201479 211114285603943 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_4
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 281505042202638 288243571029456995 = true) parent_hx9_5)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 563014378651660 576526723739295779 = true) (KTree.all_node_true parent_hx9_6
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 844519423344644 288278756676601984 = true) parent_hx9_7)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 1125964335022120 576491540508069984 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_8
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 1688875632033801 1152947894899188866 = true) parent_hx9_9)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 1970384967434248 864721915250479232 = true) (KTree.all_node_true parent_hx9_10
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 2251894303686663 96757761449092 = true) parent_hx9_11))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 2252315211333639 2306089301428935783 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_12
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 3377712606412803 1152934699753016452 = true) parent_hx9_13)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 3377957420269569 26390292345856 = true) (KTree.all_node_true parent_hx9_14
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 4503664053321740 65972174073989 = true) parent_hx9_15))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 5629611204345858 1153035854822770821 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_16
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 7881346593456130 3458812893271689349 = true) parent_hx9_17)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 9008230047875073 9223864619070653544 = true) (KTree.all_node_true parent_hx9_18
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 13510863306948620 4611751989460611206 = true) parent_hx9_19))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 18014656208437257 263883730199687 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_20
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 27021726614421513 9223503979458077831 = true) parent_hx9_21)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 36029312417923075 527768534125704 = true) (KTree.all_node_true parent_hx9_22
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 63050635302797313 27670362402645345416 = true) parent_hx9_23)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 36893769686820651014 288296347184928930 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_24
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 36895458566746144776 18890330670985950269568 = true) parent_hx9_25)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 55341921156889051160 18890330666587903766688 = true) (KTree.all_node_true parent_hx9_26
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 73788102315005837315 75559016700197233232997 = true) parent_hx9_27))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 73790354252256968706 75561322613573647599718 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_28
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 110681871872977010696 113338236793530412441697 = true) parent_hx9_29)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 147576204445324869639 2305900184019672228 = true) (KTree.all_node_true parent_hx9_30
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 147577330345231843331 3458821688760732836 = true) parent_hx9_31)))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 147581833919089410050 151119186247129128503429 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_32
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 221361491898892746753 75558440252637525836964 = true) parent_hx9_33)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 221373313903749103617 151128409711524758684835 = true) (KTree.all_node_true parent_hx9_34
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 295151282891959173123 3458777708899601573 = true) parent_hx9_35))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 295160290198587834369 12682259696648717477 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_36
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 442724391108244406274 151118321591184978348197 = true) parent_hx9_37)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 590300314022757793806 4611751989393504422 = true) (KTree.all_node_true parent_hx9_38
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 664088416217503105032 75563628399408592199846 = true) parent_hx9_39)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 1180601753936833675265 10376416688508765351 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_40
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 2361201256073850716163 18446990364783938728 = true) parent_hx9_41)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 4722420526305692221443 55340478512135933097 = true) (KTree.all_node_true parent_hx9_42
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 2417943874920003274276872 94449347322803061268674 = true) parent_hx9_43))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 7253739389069166112735233 2476068977265304999844381891 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_44
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 9671554138187998238670852 4951835718752255098165921856 = true) parent_hx9_45)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 9671849282433990009159682 9903671433757502112085837989 = true) (KTree.all_node_true parent_hx9_46
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 16925109050246252277727233 14855431588881401782594438338 = true) parent_hx9_47))))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 19343034478140668210511875 226677049959849178172613 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_48
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 19343329626045881923010561 528908504898690776827077 = true) parent_hx9_49)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 29014441035620651561517057 9903746991909462800607478981 = true) (KTree.all_node_true parent_hx9_50
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 38685921378951132923297795 302234913791316684967110 = true) parent_hx9_51))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 58028660703557036347162626 19807267303310236422722554054 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_52
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 77372137902429547910135811 906697823519466435120327 = true) parent_hx9_53)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 633834971594459720006559203331 9903595873299720404583058660 = true) (KTree.all_node_true parent_hx9_54
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 633839807445312131091459604483 324525981411999811118827317494816 = true) parent_hx9_55)))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 950747621799090459998983225345 649047011063841904255802802177251 = true) (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx9_56
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 1901480736266984615559060127746 649042059303685339199853488507109 = true) parent_hx9_57)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 2535330214934385097034029924353 29710825396525097598477927654 = true) (KTree.all_node_true parent_hx9_58
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 5070641086834295431219829669889 39614383490893038609252746471 = true) parent_hx9_59))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 41538691814778637928855067663859713 324553216017306225763358821319940 = true) (KTree.all_node_true (KTree.all_node_true parent_hx9_60
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 83077383571528910303184225485324290 649047010988284616995039030020357 = true) parent_hx9_61)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 332309534276443939505662863605891073 2596178140130590424164900664247559 = true) (KTree.all_node_true parent_hx9_62
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx8) 5444559409743718665629481682864009445379 42535944912128220659675090655295573285 = true) parent_hx9_63))))))

end MusicConjectures.TwelveHex
