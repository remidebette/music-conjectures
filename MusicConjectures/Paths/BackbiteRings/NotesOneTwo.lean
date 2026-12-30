module

public import MusicConjectures.Paths.BackbiteRing

/-!
# Two steps on 5 to 33 notes

Printed by `scripts/backbite_ring_cert.py` from the trees of cases that
`scripts/backbite_thirds.cpp` finds for each number of notes and each pair of steps: 1 and 2 on 5, 1
and 2 on 6, 1 and 2 on 7, 1 and 2 on 8, 1 and 2 on 9, 1 and 2 on 10, 1 and 2 on 11, 1 and 2 on 12, 1
and 2 on 13, 1 and 2 on 14, 1 and 2 on 15, 1 and 2 on 16, 1 and 2 on 17, 1 and 2 on 18, 1 and 2 on
19, 1 and 2 on 20, 1 and 2 on 21, 1 and 2 on 22, 1 and 2 on 23, 1 and 2 on 24, 1 and 2 on 25, 1 and
2 on 26, 1 and 2 on 27, 1 and 2 on 28, 1 and 2 on 29, 1 and 2 on 30, 1 and 2 on 31, 1 and 2 on 32, 1
and 2 on 33. Nothing here is trusted: the kernel checks it (`ringPasses`).
-/

@[expose] public section

namespace Backbite.Ring

open Backbite.Thirds

/-- The 2 cases for the steps 1 and 2 on 5 notes. -/
noncomputable def book5S1S2 : Lean.RArray ℕ :=
  (.branch 1 (.leaf 10302000) (.leaf 10402000))

noncomputable def book5S1S2Ops0 : List (List ℕ) :=
  [[41, 43, 500990, 42, 12, 21, 33, 0, 22, 30500990, 500990], [11, 12, 19900990, 10400990, 500990]]

theorem book5S1S2_ok0 : ringPasses 5 1 2 book5S1S2 book5S1S2Ops0 0 = true := by
  decide +kernel
theorem book5S1S2_len0 : book5S1S2Ops0.length = 2 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 5 notes. -/
theorem linked5S1S2 : BackbiteLinked (Tree.steps 5 1 2) := by
  refine backbiteLinked_ring (B := book5S1S2) (N := 2) (i₀ := 0) (j₀ := 1) (t := 1) (x := 4)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book5S1S2_ok0 (Nat.zero_le _) (by rw [book5S1S2_len0]; omega)

/-- The 3 cases for the steps 1 and 2 on 6 notes. -/
noncomputable def book6S1S2 : Lean.RArray ℕ :=
  (.branch 1 (.leaf 1070302000) (.branch 2 (.leaf 10302000) (.leaf 10402000)))

noncomputable def book6S1S2Ops0 : List (List ℕ) :=
  [[600990], [51, 53, 1000, 12, 52, 43, 31, 33, 0, 32, 40600990, 52, 60199060206010600990, 600990],
  [11, 13, 12, 990201010, 40200990, 600990, 200990, 200990]]

theorem book6S1S2_ok0 : ringPasses 6 1 2 book6S1S2 book6S1S2Ops0 0 = true := by
  decide +kernel
theorem book6S1S2_len0 : book6S1S2Ops0.length = 3 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 6 notes. -/
theorem linked6S1S2 : BackbiteLinked (Tree.steps 6 1 2) := by
  refine backbiteLinked_ring (B := book6S1S2) (N := 3) (i₀ := 1) (j₀ := 2) (t := 1) (x := 5)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book6S1S2_ok0 (Nat.zero_le _) (by rw [book6S1S2_len0]; omega)

/-- The 4 cases for the steps 1 and 2 on 7 notes. -/
noncomputable def book7S1S2 : Lean.RArray ℕ :=
  (.branch 2 (.branch 1 (.leaf 10806010302000) (.leaf 1080302000)) (.branch 3 (.leaf 10402000)
  (.leaf 10302000)))

noncomputable def book7S1S2Ops0 : List (List ℕ) :=
  [[700990], [700990], [11, 13, 12, 990201030, 40200990, 700990, 200990, 200990], [61, 63, 1020, 62,
  12, 53, 22, 31, 43, 0, 701050, 6029901990207010701010, 50700990, 1000]]

theorem book7S1S2_ok0 : ringPasses 7 1 2 book7S1S2 book7S1S2Ops0 0 = true := by
  decide +kernel
theorem book7S1S2_len0 : book7S1S2Ops0.length = 4 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 7 notes. -/
theorem linked7S1S2 : BackbiteLinked (Tree.steps 7 1 2) := by
  refine backbiteLinked_ring (B := book7S1S2) (N := 4) (i₀ := 3) (j₀ := 2) (t := 1) (x := 6)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book7S1S2_ok0 (Nat.zero_le _) (by rw [book7S1S2_len0]; omega)

/-- The 4 cases for the steps 1 and 2 on 8 notes. -/
noncomputable def book8S1S2 : Lean.RArray ℕ :=
  (.branch 2 (.branch 1 (.leaf 10907010302000) (.leaf 1090302000)) (.branch 3 (.leaf 10402000)
  (.leaf 10302000)))

noncomputable def book8S1S2Ops0 : List (List ℕ) :=
  [[800990], [800990], [11, 13, 12, 990201030, 40200990, 800990, 200990, 200990], [71, 73, 1020, 72,
  12, 63, 22, 53, 41, 43, 0, 19908010208010801040, 801050, 7029901990208010801010, 60800990, 1000]]

theorem book8S1S2_ok0 : ringPasses 8 1 2 book8S1S2 book8S1S2Ops0 0 = true := by
  decide +kernel
theorem book8S1S2_len0 : book8S1S2Ops0.length = 4 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 8 notes. -/
theorem linked8S1S2 : BackbiteLinked (Tree.steps 8 1 2) := by
  refine backbiteLinked_ring (B := book8S1S2) (N := 4) (i₀ := 3) (j₀ := 2) (t := 1) (x := 7)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book8S1S2_ok0 (Nat.zero_le _) (by rw [book8S1S2_len0]; omega)

/-- The 5 cases for the steps 1 and 2 on 9 notes. -/
noncomputable def book9S1S2 : Lean.RArray ℕ :=
  (.branch 2 (.branch 1 (.leaf 11008010302000) (.leaf 1100302000)) (.branch 3 (.leaf 10402000)
  (.branch 4 (.leaf 100901050302000) (.leaf 10302000))))

noncomputable def book9S1S2Ops0 : List (List ℕ) :=
  [[900990], [900990], [11, 13, 12, 990201030, 40200990, 900990, 200990, 200990],
  [8029901990209010901010], [81, 83, 1020, 82, 12, 73, 22, 63, 32, 41, 42, 0, 901070,
  19909010209010901040, 901050, 1060, 70900990, 1000]]

theorem book9S1S2_ok0 : ringPasses 9 1 2 book9S1S2 book9S1S2Ops0 0 = true := by
  decide +kernel
theorem book9S1S2_len0 : book9S1S2Ops0.length = 5 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 9 notes. -/
theorem linked9S1S2 : BackbiteLinked (Tree.steps 9 1 2) := by
  refine backbiteLinked_ring (B := book9S1S2) (N := 5) (i₀ := 4) (j₀ := 2) (t := 1) (x := 8)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book9S1S2_ok0 (Nat.zero_le _) (by rw [book9S1S2_len0]; omega)

/-- The 6 cases for the steps 1 and 2 on 10 notes. -/
noncomputable def book10S1S2 : Lean.RArray ℕ :=
  (.branch 3 (.branch 1 (.leaf 1110302000) (.branch 2 (.leaf 10402000) (.leaf 1110090106040302000)))
  (.branch 4 (.leaf 11109010302000) (.branch 5 (.leaf 111001050302000) (.leaf 10302000))))

noncomputable def book10S1S2Ops0 : List (List ℕ) :=
  [[1000990], [11, 13, 12, 990201010, 40200990, 1000990, 200990, 200990], [19910010210011001020],
  [1000990], [9029901990210011001070], [91, 93, 1000, 92, 12, 83, 22, 73, 32, 63, 51, 53, 0,
  40199100104011001040, 1001090, 1040, 1001030, 1080, 81000990, 1060]]

theorem book10S1S2_ok0 : ringPasses 10 1 2 book10S1S2 book10S1S2Ops0 0 = true := by
  decide +kernel
theorem book10S1S2_len0 : book10S1S2Ops0.length = 6 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 10 notes. -/
theorem linked10S1S2 : BackbiteLinked (Tree.steps 10 1 2) := by
  refine backbiteLinked_ring (B := book10S1S2) (N := 6) (i₀ := 5) (j₀ := 1) (t := 1) (x := 9)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book10S1S2_ok0 (Nat.zero_le _) (by rw [book10S1S2_len0]; omega)

/-- The 6 cases for the steps 1 and 2 on 11 notes. -/
noncomputable def book11S1S2 : Lean.RArray ℕ :=
  (.branch 3 (.branch 1 (.leaf 1120302000) (.branch 2 (.leaf 10402000) (.leaf 1211100106040302000)))
  (.branch 4 (.leaf 11210010302000) (.branch 5 (.leaf 121101050302000) (.leaf 10302000))))

noncomputable def book11S1S2Ops0 : List (List ℕ) :=
  [[1100990], [11, 13, 12, 990201010, 40200990, 1100990, 200990, 200990], [19911010211011101020],
  [1100990], [10029901990211011101070], [101, 103, 1000, 102, 12, 93, 22, 83, 32, 73, 42, 51, 52, 0,
  1101050, 40199110104011101040, 1101090, 1040, 1101030, 1080, 91100990, 1060]]

theorem book11S1S2_ok0 : ringPasses 11 1 2 book11S1S2 book11S1S2Ops0 0 = true := by
  decide +kernel
theorem book11S1S2_len0 : book11S1S2Ops0.length = 6 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 11 notes. -/
theorem linked11S1S2 : BackbiteLinked (Tree.steps 11 1 2) := by
  refine backbiteLinked_ring (B := book11S1S2) (N := 6) (i₀ := 5) (j₀ := 1) (t := 1) (x := 10)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book11S1S2_ok0 (Nat.zero_le _) (by rw [book11S1S2_len0]; omega)

/-- The 7 cases for the steps 1 and 2 on 12 notes. -/
noncomputable def book12S1S2 : Lean.RArray ℕ :=
  (.branch 3 (.branch 1 (.leaf 1130302000) (.branch 2 (.leaf 10402000) (.leaf 1312110106040302000)))
  (.branch 5 (.branch 4 (.leaf 13121110010705040302000) (.leaf 11311010302000)) (.branch 6 (.leaf
  131201050302000) (.leaf 10302000))))

noncomputable def book12S1S2Ops0 : List (List ℕ) :=
  [[1200990], [11, 13, 12, 990201010, 40200990, 1200990, 200990, 200990], [19912010212011201020],
  [40199120104011201040], [1200990], [11029901990212011201090], [111, 113, 1000, 112, 12, 103, 22,
  93, 32, 83, 42, 73, 61, 63, 0, 4059911990504011201060, 1201050, 1060, 1201110, 1040, 1201030,
  1100, 101200990, 1080]]

theorem book12S1S2_ok0 : ringPasses 12 1 2 book12S1S2 book12S1S2Ops0 0 = true := by
  decide +kernel
theorem book12S1S2_len0 : book12S1S2Ops0.length = 7 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 12 notes. -/
theorem linked12S1S2 : BackbiteLinked (Tree.steps 12 1 2) := by
  refine backbiteLinked_ring (B := book12S1S2) (N := 7) (i₀ := 6) (j₀ := 1) (t := 1) (x := 11)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book12S1S2_ok0 (Nat.zero_le _) (by rw [book12S1S2_len0]; omega)

/-- The 7 cases for the steps 1 and 2 on 13 notes. -/
noncomputable def book13S1S2 : Lean.RArray ℕ :=
  (.branch 3 (.branch 1 (.leaf 1140302000) (.branch 2 (.leaf 10402000) (.leaf 1413120106040302000)))
  (.branch 5 (.branch 4 (.leaf 14131211010705040302000) (.leaf 11412010302000)) (.branch 6 (.leaf
  141301050302000) (.leaf 10302000))))

noncomputable def book13S1S2Ops0 : List (List ℕ) :=
  [[1300990], [11, 13, 12, 990201010, 40200990, 1300990, 200990, 200990], [19913010213011301020],
  [40199130104011301040], [1300990], [12029901990213011301090], [121, 123, 1000, 122, 12, 113, 22,
  103, 32, 93, 42, 83, 52, 61, 62, 0, 1301070, 4059912990504011301060, 1301050, 1060, 1301110, 1040,
  1301030, 1100, 111300990, 1080]]

theorem book13S1S2_ok0 : ringPasses 13 1 2 book13S1S2 book13S1S2Ops0 0 = true := by
  decide +kernel
theorem book13S1S2_len0 : book13S1S2Ops0.length = 7 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 13 notes. -/
theorem linked13S1S2 : BackbiteLinked (Tree.steps 13 1 2) := by
  refine backbiteLinked_ring (B := book13S1S2) (N := 7) (i₀ := 6) (j₀ := 1) (t := 1) (x := 12)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book13S1S2_ok0 (Nat.zero_le _) (by rw [book13S1S2_len0]; omega)

/-- The 8 cases for the steps 1 and 2 on 14 notes. -/
noncomputable def book14S1S2 : Lean.RArray ℕ :=
  (.branch 4 (.branch 2 (.branch 1 (.leaf 1150302000) (.leaf 10402000)) (.branch 3 (.leaf
  1514130106040302000) (.leaf 15141312010705040302000))) (.branch 6 (.branch 5 (.leaf
  151413121101080605040302000) (.leaf 11513010302000)) (.branch 7 (.leaf 151401050302000) (.leaf
  10302000))))

noncomputable def book14S1S2Ops0 : List (List ℕ) :=
  [[1400990], [11, 13, 12, 990201010, 40200990, 1400990, 200990, 200990], [19914010214011401020],
  [40199140104011401040], [4059913990504011401060], [1400990], [13029901990214011401110], [131, 133,
  1000, 132, 12, 123, 22, 113, 32, 103, 42, 93, 52, 83, 71, 73, 0, 4059913990504011401080, 1401070,
  1080, 1401050, 1060, 1401130, 1040, 1401030, 1120, 121400990, 1100]]

theorem book14S1S2_ok0 : ringPasses 14 1 2 book14S1S2 book14S1S2Ops0 0 = true := by
  decide +kernel
theorem book14S1S2_len0 : book14S1S2Ops0.length = 8 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 14 notes. -/
theorem linked14S1S2 : BackbiteLinked (Tree.steps 14 1 2) := by
  refine backbiteLinked_ring (B := book14S1S2) (N := 8) (i₀ := 7) (j₀ := 1) (t := 1) (x := 13)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book14S1S2_ok0 (Nat.zero_le _) (by rw [book14S1S2_len0]; omega)

/-- The 8 cases for the steps 1 and 2 on 15 notes. -/
noncomputable def book15S1S2 : Lean.RArray ℕ :=
  (.branch 4 (.branch 2 (.branch 1 (.leaf 1160302000) (.leaf 10402000)) (.branch 3 (.leaf
  1615140106040302000) (.leaf 16151413010705040302000))) (.branch 6 (.branch 5 (.leaf
  161514131201080605040302000) (.leaf 11614010302000)) (.branch 7 (.leaf 161501050302000) (.leaf
  10302000))))

noncomputable def book15S1S2Ops0 : List (List ℕ) :=
  [[1500990], [11, 13, 12, 990201010, 40200990, 1500990, 200990, 200990], [19915010215011501020],
  [40199150104011501040], [4059914990504011501060], [1500990], [14029901990215011501110], [141, 143,
  1000, 142, 12, 133, 22, 123, 32, 113, 42, 103, 52, 93, 62, 71, 72, 0, 1501090,
  4059914990504011501080, 1501070, 1080, 1501050, 1060, 1501130, 1040, 1501030, 1120, 131500990,
  1100]]

theorem book15S1S2_ok0 : ringPasses 15 1 2 book15S1S2 book15S1S2Ops0 0 = true := by
  decide +kernel
theorem book15S1S2_len0 : book15S1S2Ops0.length = 8 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 15 notes. -/
theorem linked15S1S2 : BackbiteLinked (Tree.steps 15 1 2) := by
  refine backbiteLinked_ring (B := book15S1S2) (N := 8) (i₀ := 7) (j₀ := 1) (t := 1) (x := 14)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book15S1S2_ok0 (Nat.zero_le _) (by rw [book15S1S2_len0]; omega)

/-- The 9 cases for the steps 1 and 2 on 16 notes. -/
noncomputable def book16S1S2 : Lean.RArray ℕ :=
  (.branch 4 (.branch 2 (.branch 1 (.leaf 1170302000) (.leaf 10402000)) (.branch 3 (.leaf
  1716150106040302000) (.leaf 17161514010705040302000))) (.branch 6 (.branch 5 (.leaf
  171615141301080605040302000) (.leaf 11715010302000)) (.branch 7 (.leaf 171601050302000) (.branch 8
  (.leaf 1716151413120109070605040302000) (.leaf 10302000)))))

noncomputable def book16S1S2Ops0 : List (List ℕ) :=
  [[1600990], [11, 13, 12, 990201010, 40200990, 1600990, 200990, 200990], [19916010216011601020],
  [40199160104011601040], [4059915990504011601060], [1600990], [15029901990216011601110],
  [4059915990504011601080], [151, 153, 1000, 152, 12, 143, 22, 133, 32, 123, 42, 113, 52, 103, 62,
  93, 81, 83, 0, 4059915990504011601140, 1601090, 1140, 1601070, 1080, 1601050, 1060, 1601130, 1040,
  1601030, 1120, 141600990, 1100]]

theorem book16S1S2_ok0 : ringPasses 16 1 2 book16S1S2 book16S1S2Ops0 0 = true := by
  decide +kernel
theorem book16S1S2_len0 : book16S1S2Ops0.length = 9 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 16 notes. -/
theorem linked16S1S2 : BackbiteLinked (Tree.steps 16 1 2) := by
  refine backbiteLinked_ring (B := book16S1S2) (N := 9) (i₀ := 8) (j₀ := 1) (t := 1) (x := 15)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book16S1S2_ok0 (Nat.zero_le _) (by rw [book16S1S2_len0]; omega)

/-- The 9 cases for the steps 1 and 2 on 17 notes. -/
noncomputable def book17S1S2 : Lean.RArray ℕ :=
  (.branch 4 (.branch 2 (.branch 1 (.leaf 1180302000) (.leaf 10402000)) (.branch 3 (.leaf
  1817160106040302000) (.leaf 18171615010705040302000))) (.branch 6 (.branch 5 (.leaf
  181716151401080605040302000) (.leaf 11816010302000)) (.branch 7 (.leaf 181701050302000) (.branch 8
  (.leaf 1817161514130109070605040302000) (.leaf 10302000)))))

noncomputable def book17S1S2Ops0 : List (List ℕ) :=
  [[1700990], [11, 13, 12, 990201010, 40200990, 1700990, 200990, 200990], [19917010217011701020],
  [40199170104011701040], [4059916990504011701060], [1700990], [16029901990217011701110],
  [4059916990504011701080], [161, 163, 1000, 162, 12, 153, 22, 143, 32, 133, 42, 123, 52, 113, 62,
  103, 72, 81, 82, 0, 1701150, 4059916990504011701140, 1701090, 1140, 1701070, 1080, 1701050, 1060,
  1701130, 1040, 1701030, 1120, 151700990, 1100]]

theorem book17S1S2_ok0 : ringPasses 17 1 2 book17S1S2 book17S1S2Ops0 0 = true := by
  decide +kernel
theorem book17S1S2_len0 : book17S1S2Ops0.length = 9 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 17 notes. -/
theorem linked17S1S2 : BackbiteLinked (Tree.steps 17 1 2) := by
  refine backbiteLinked_ring (B := book17S1S2) (N := 9) (i₀ := 8) (j₀ := 1) (t := 1) (x := 16)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book17S1S2_ok0 (Nat.zero_le _) (by rw [book17S1S2_len0]; omega)

/-- The 10 cases for the steps 1 and 2 on 18 notes. -/
noncomputable def book18S1S2 : Lean.RArray ℕ :=
  (.branch 5 (.branch 2 (.branch 1 (.leaf 1190302000) (.leaf 10402000)) (.branch 3 (.leaf
  1918170106040302000) (.branch 4 (.leaf 19181716010705040302000) (.leaf
  191817161501080605040302000)))) (.branch 7 (.branch 6 (.leaf 11917010302000) (.leaf
  191801050302000)) (.branch 8 (.leaf 1918171615140109070605040302000) (.branch 9 (.leaf
  19181716151413011008070605040302000) (.leaf 10302000)))))

noncomputable def book18S1S2Ops0 : List (List ℕ) :=
  [[1800990], [11, 13, 12, 990201010, 40200990, 1800990, 200990, 200990], [19918010218011801020],
  [40199180104011801040], [4059917990504011801060], [1800990], [17029901990218011801110],
  [4059917990504011801080], [4059917990504011801140], [171, 173, 1000, 172, 12, 163, 22, 153, 32,
  143, 42, 133, 52, 123, 62, 113, 72, 103, 91, 93, 0, 4059917990504011801160, 1801150, 1160,
  1801090, 1140, 1801070, 1080, 1801050, 1060, 1801130, 1040, 1801030, 1120, 161800990, 1100]]

theorem book18S1S2_ok0 : ringPasses 18 1 2 book18S1S2 book18S1S2Ops0 0 = true := by
  decide +kernel
theorem book18S1S2_len0 : book18S1S2Ops0.length = 10 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 18 notes. -/
theorem linked18S1S2 : BackbiteLinked (Tree.steps 18 1 2) := by
  refine backbiteLinked_ring (B := book18S1S2) (N := 10) (i₀ := 9) (j₀ := 1) (t := 1) (x := 17)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book18S1S2_ok0 (Nat.zero_le _) (by rw [book18S1S2_len0]; omega)

/-- The 10 cases for the steps 1 and 2 on 19 notes. -/
noncomputable def book19S1S2 : Lean.RArray ℕ :=
  (.branch 5 (.branch 2 (.branch 1 (.leaf 1200302000) (.leaf 10402000)) (.branch 3 (.leaf
  2019180106040302000) (.branch 4 (.leaf 20191817010705040302000) (.leaf
  201918171601080605040302000)))) (.branch 7 (.branch 6 (.leaf 12018010302000) (.leaf
  201901050302000)) (.branch 8 (.leaf 2019181716150109070605040302000) (.branch 9 (.leaf
  20191817161514011008070605040302000) (.leaf 10302000)))))

noncomputable def book19S1S2Ops0 : List (List ℕ) :=
  [[1900990], [11, 13, 12, 990201010, 40200990, 1900990, 200990, 200990], [19919010219011901020],
  [40199190104011901040], [4059918990504011901060], [1900990], [18029901990219011901110],
  [4059918990504011901080], [4059918990504011901140], [181, 183, 1000, 182, 12, 173, 22, 163, 32,
  153, 42, 143, 52, 133, 62, 123, 72, 113, 82, 91, 92, 0, 1901170, 4059918990504011901160, 1901150,
  1160, 1901090, 1140, 1901070, 1080, 1901050, 1060, 1901130, 1040, 1901030, 1120, 171900990, 1100]]

theorem book19S1S2_ok0 : ringPasses 19 1 2 book19S1S2 book19S1S2Ops0 0 = true := by
  decide +kernel
theorem book19S1S2_len0 : book19S1S2Ops0.length = 10 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 19 notes. -/
theorem linked19S1S2 : BackbiteLinked (Tree.steps 19 1 2) := by
  refine backbiteLinked_ring (B := book19S1S2) (N := 10) (i₀ := 9) (j₀ := 1) (t := 1) (x := 18)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book19S1S2_ok0 (Nat.zero_le _) (by rw [book19S1S2_len0]; omega)

/-- The 11 cases for the steps 1 and 2 on 20 notes. -/
noncomputable def book20S1S2 : Lean.RArray ℕ :=
  (.branch 5 (.branch 2 (.branch 1 (.leaf 1210302000) (.leaf 10402000)) (.branch 3 (.leaf
  2120190106040302000) (.branch 4 (.leaf 21201918010705040302000) (.leaf
  212019181701080605040302000)))) (.branch 8 (.branch 6 (.leaf 12119010302000) (.branch 7 (.leaf
  212001050302000) (.leaf 2120191817160109070605040302000))) (.branch 9 (.leaf
  21201918171615011008070605040302000) (.branch 10 (.leaf 212019181716151401110908070605040302000)
  (.leaf 10302000)))))

noncomputable def book20S1S2Ops0 : List (List ℕ) :=
  [[2000990], [11, 13, 12, 990201010, 40200990, 2000990, 200990, 200990], [19920010220012001020],
  [40199200104012001040], [4059919990504012001060], [2000990], [19029901990220012001110],
  [4059919990504012001080], [4059919990504012001140], [4059919990504012001160], [191, 193, 1000,
  192, 12, 183, 22, 173, 32, 163, 42, 153, 52, 143, 62, 133, 72, 123, 82, 113, 101, 103, 0,
  4059919990504012001180, 2001170, 1180, 2001150, 1160, 2001090, 1140, 2001070, 1080, 2001050, 1060,
  2001130, 1040, 2001030, 1120, 182000990, 1100]]

theorem book20S1S2_ok0 : ringPasses 20 1 2 book20S1S2 book20S1S2Ops0 0 = true := by
  decide +kernel
theorem book20S1S2_len0 : book20S1S2Ops0.length = 11 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 20 notes. -/
theorem linked20S1S2 : BackbiteLinked (Tree.steps 20 1 2) := by
  refine backbiteLinked_ring (B := book20S1S2) (N := 11) (i₀ := 10) (j₀ := 1) (t := 1) (x := 19)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book20S1S2_ok0 (Nat.zero_le _) (by rw [book20S1S2_len0]; omega)

/-- The 11 cases for the steps 1 and 2 on 21 notes. -/
noncomputable def book21S1S2 : Lean.RArray ℕ :=
  (.branch 5 (.branch 2 (.branch 1 (.leaf 1220302000) (.leaf 10402000)) (.branch 3 (.leaf
  2221200106040302000) (.branch 4 (.leaf 22212019010705040302000) (.leaf
  222120191801080605040302000)))) (.branch 8 (.branch 6 (.leaf 12220010302000) (.branch 7 (.leaf
  222101050302000) (.leaf 2221201918170109070605040302000))) (.branch 9 (.leaf
  22212019181716011008070605040302000) (.branch 10 (.leaf 222120191817161501110908070605040302000)
  (.leaf 10302000)))))

noncomputable def book21S1S2Ops0 : List (List ℕ) :=
  [[2100990], [11, 13, 12, 990201010, 40200990, 2100990, 200990, 200990], [19921010221012101020],
  [40199210104012101040], [4059920990504012101060], [2100990], [20029901990221012101110],
  [4059920990504012101080], [4059920990504012101140], [4059920990504012101160], [201, 203, 1000,
  202, 12, 193, 22, 183, 32, 173, 42, 163, 52, 153, 62, 143, 72, 133, 82, 123, 92, 101, 102, 0,
  2101190, 4059920990504012101180, 2101170, 1180, 2101150, 1160, 2101090, 1140, 2101070, 1080,
  2101050, 1060, 2101130, 1040, 2101030, 1120, 192100990, 1100]]

theorem book21S1S2_ok0 : ringPasses 21 1 2 book21S1S2 book21S1S2Ops0 0 = true := by
  decide +kernel
theorem book21S1S2_len0 : book21S1S2Ops0.length = 11 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 21 notes. -/
theorem linked21S1S2 : BackbiteLinked (Tree.steps 21 1 2) := by
  refine backbiteLinked_ring (B := book21S1S2) (N := 11) (i₀ := 10) (j₀ := 1) (t := 1) (x := 20)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book21S1S2_ok0 (Nat.zero_le _) (by rw [book21S1S2_len0]; omega)

/-- The 12 cases for the steps 1 and 2 on 22 notes. -/
noncomputable def book22S1S2 : Lean.RArray ℕ :=
  (.branch 6 (.branch 3 (.branch 1 (.leaf 1230302000) (.branch 2 (.leaf 10402000) (.leaf
  2322210106040302000))) (.branch 4 (.leaf 23222120010705040302000) (.branch 5 (.leaf
  232221201901080605040302000) (.leaf 12321010302000)))) (.branch 9 (.branch 7 (.leaf
  232201050302000) (.branch 8 (.leaf 2322212019180109070605040302000) (.leaf
  23222120191817011008070605040302000))) (.branch 10 (.leaf 232221201918171601110908070605040302000)
  (.branch 11 (.leaf 2322212019181716150112100908070605040302000) (.leaf 10302000)))))

noncomputable def book22S1S2Ops0 : List (List ℕ) :=
  [[2200990], [11, 13, 12, 990201010, 40200990, 2200990, 200990, 200990], [19922010222012201020],
  [40199220104012201040], [4059921990504012201060], [2200990], [21029901990222012201110],
  [4059921990504012201080], [4059921990504012201140], [4059921990504012201160],
  [4059921990504012201180], [211, 213, 1000, 212, 12, 203, 22, 193, 32, 183, 42, 173, 52, 163, 62,
  153, 72, 143, 82, 133, 92, 102, 111, 112, 0, 4059921990504012201200, 2201190, 1200, 2201170, 1180,
  2201150, 1160, 2201090, 1140, 2201070, 1080, 2201050, 1060, 2201130, 1040, 2201030, 1120,
  202200990, 1100]]

theorem book22S1S2_ok0 : ringPasses 22 1 2 book22S1S2 book22S1S2Ops0 0 = true := by
  decide +kernel
theorem book22S1S2_len0 : book22S1S2Ops0.length = 12 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 22 notes. -/
theorem linked22S1S2 : BackbiteLinked (Tree.steps 22 1 2) := by
  refine backbiteLinked_ring (B := book22S1S2) (N := 12) (i₀ := 11) (j₀ := 1) (t := 1) (x := 21)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book22S1S2_ok0 (Nat.zero_le _) (by rw [book22S1S2_len0]; omega)

/-- The 13 cases for the steps 1 and 2 on 23 notes. -/
noncomputable def book23S1S2 : Lean.RArray ℕ :=
  (.branch 6 (.branch 3 (.branch 1 (.leaf 1240302000) (.branch 2 (.leaf 10402000) (.leaf
  2423220106040302000))) (.branch 4 (.leaf 24232221010705040302000) (.branch 5 (.leaf
  242322212001080605040302000) (.leaf 12422010302000)))) (.branch 9 (.branch 7 (.leaf
  242301050302000) (.branch 8 (.leaf 2423222120190109070605040302000) (.leaf
  24232221201918011008070605040302000))) (.branch 11 (.branch 10 (.leaf
  242322212019181701110908070605040302000) (.leaf 2423222120191817160112100908070605040302000))
  (.branch 12 (.leaf 24232221201918171615011311100908070605040302000) (.leaf 10302000)))))

noncomputable def book23S1S2Ops0 : List (List ℕ) :=
  [[2300990], [11, 13, 12, 990201010, 40200990, 2300990, 200990, 200990], [19923010223012301020],
  [40199230104012301040], [4059922990504012301060], [2300990], [22029901990223012301110],
  [4059922990504012301080], [4059922990504012301140], [4059922990504012301160],
  [4059922990504012301180], [4059922990504012301200], [221, 223, 1000, 222, 12, 213, 22, 203, 32,
  193, 42, 183, 52, 173, 62, 163, 72, 153, 82, 143, 92, 102, 133, 121, 112, 0,
  4059922990504012301220, 1220, 2301190, 1200, 2301170, 1180, 2301150, 1160, 2301090, 1140, 2301070,
  1080, 2301050, 1060, 2301130, 1040, 2301030, 1120, 212300990, 1100]]

theorem book23S1S2_ok0 : ringPasses 23 1 2 book23S1S2 book23S1S2Ops0 0 = true := by
  decide +kernel
theorem book23S1S2_len0 : book23S1S2Ops0.length = 13 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 23 notes. -/
theorem linked23S1S2 : BackbiteLinked (Tree.steps 23 1 2) := by
  refine backbiteLinked_ring (B := book23S1S2) (N := 13) (i₀ := 12) (j₀ := 1) (t := 1) (x := 22)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book23S1S2_ok0 (Nat.zero_le _) (by rw [book23S1S2_len0]; omega)

/-- The 13 cases for the steps 1 and 2 on 24 notes. -/
noncomputable def book24S1S2 : Lean.RArray ℕ :=
  (.branch 6 (.branch 3 (.branch 1 (.leaf 1250302000) (.branch 2 (.leaf 10402000) (.leaf
  2524230106040302000))) (.branch 4 (.leaf 25242322010705040302000) (.branch 5 (.leaf
  252423222101080605040302000) (.leaf 12523010302000)))) (.branch 9 (.branch 7 (.leaf
  252401050302000) (.branch 8 (.leaf 2524232221200109070605040302000) (.leaf
  25242322212019011008070605040302000))) (.branch 11 (.branch 10 (.leaf
  252423222120191801110908070605040302000) (.leaf 2524232221201918170112100908070605040302000))
  (.branch 12 (.leaf 25242322212019181716011311100908070605040302000) (.leaf 10302000)))))

noncomputable def book24S1S2Ops0 : List (List ℕ) :=
  [[2400990], [11, 13, 12, 990201010, 40200990, 2400990, 200990, 200990], [19924010224012401020],
  [40199240104012401040], [4059923990504012401060], [2400990], [23029901990224012401110],
  [4059923990504012401080], [4059923990504012401140], [4059923990504012401160],
  [4059923990504012401180], [4059923990504012401200], [231, 233, 1000, 232, 12, 223, 22, 213, 32,
  203, 42, 193, 52, 183, 62, 173, 72, 163, 82, 153, 92, 102, 143, 112, 121, 122, 0, 2401210,
  4059923990504012401220, 1220, 2401190, 1200, 2401170, 1180, 2401150, 1160, 2401090, 1140, 2401070,
  1080, 2401050, 1060, 2401130, 1040, 2401030, 1120, 222400990, 1100]]

theorem book24S1S2_ok0 : ringPasses 24 1 2 book24S1S2 book24S1S2Ops0 0 = true := by
  decide +kernel
theorem book24S1S2_len0 : book24S1S2Ops0.length = 13 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 24 notes. -/
theorem linked24S1S2 : BackbiteLinked (Tree.steps 24 1 2) := by
  refine backbiteLinked_ring (B := book24S1S2) (N := 13) (i₀ := 12) (j₀ := 1) (t := 1) (x := 23)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book24S1S2_ok0 (Nat.zero_le _) (by rw [book24S1S2_len0]; omega)

/-- The 14 cases for the steps 1 and 2 on 25 notes. -/
noncomputable def book25S1S2 : Lean.RArray ℕ :=
  (.branch 7 (.branch 3 (.branch 1 (.leaf 1260302000) (.branch 2 (.leaf 10402000) (.leaf
  2625240106040302000))) (.branch 5 (.branch 4 (.leaf 26252423010705040302000) (.leaf
  262524232201080605040302000)) (.branch 6 (.leaf 2625242322210109070605040302000) (.leaf
  26252423222120011008070605040302000)))) (.branch 10 (.branch 8 (.leaf
  262524232221201901110908070605040302000) (.branch 9 (.leaf
  2625242322212019180112100908070605040302000) (.leaf
  26252423222120191817011311100908070605040302000))) (.branch 12 (.branch 11 (.leaf
  2625242322212019181701141211100908070605040302000) (.leaf 12624010302000)) (.branch 13 (.leaf
  262501050302000) (.leaf 10302000)))))

noncomputable def book25S1S2Ops0 : List (List ℕ) :=
  [[2500990], [11, 13, 12, 990201010, 40200990, 2500990, 200990, 200990], [19925010225012501020],
  [40199250104012501040], [4059924990504012501060], [4059924990504012501080],
  [4059924990504012501100], [4059924990504012501120], [4059924990504012501140],
  [4059924990504012501160], [4059924990504012501180], [2500990], [24029901990225012501230], [241,
  243, 1000, 242, 12, 233, 22, 223, 32, 213, 42, 203, 52, 193, 62, 183, 72, 173, 82, 163, 92, 102,
  153, 112, 143, 131, 122, 0, 4059924990504012501200, 2501170, 1200, 1180, 2501150, 1160, 2501130,
  1140, 2501110, 1120, 2501090, 1100, 2501070, 1080, 2501050, 1060, 2501250, 1040, 2501030, 1240,
  232500990, 1220]]

theorem book25S1S2_ok0 : ringPasses 25 1 2 book25S1S2 book25S1S2Ops0 0 = true := by
  decide +kernel
theorem book25S1S2_len0 : book25S1S2Ops0.length = 14 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 25 notes. -/
theorem linked25S1S2 : BackbiteLinked (Tree.steps 25 1 2) := by
  refine backbiteLinked_ring (B := book25S1S2) (N := 14) (i₀ := 13) (j₀ := 1) (t := 1) (x := 24)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book25S1S2_ok0 (Nat.zero_le _) (by rw [book25S1S2_len0]; omega)

/-- The 14 cases for the steps 1 and 2 on 26 notes. -/
noncomputable def book26S1S2 : Lean.RArray ℕ :=
  (.branch 7 (.branch 3 (.branch 1 (.leaf 1270302000) (.branch 2 (.leaf 10402000) (.leaf
  2726250106040302000))) (.branch 5 (.branch 4 (.leaf 27262524010705040302000) (.leaf
  272625242301080605040302000)) (.branch 6 (.leaf 2726252423220109070605040302000) (.leaf
  27262524232221011008070605040302000)))) (.branch 10 (.branch 8 (.leaf
  272625242322212001110908070605040302000) (.branch 9 (.leaf
  2726252423222120190112100908070605040302000) (.leaf
  27262524232221201918011311100908070605040302000))) (.branch 12 (.branch 11 (.leaf
  2726252423222120191801141211100908070605040302000) (.leaf 12725010302000)) (.branch 13 (.leaf
  272601050302000) (.leaf 10302000)))))

noncomputable def book26S1S2Ops0 : List (List ℕ) :=
  [[2600990], [11, 13, 12, 990201010, 40200990, 2600990, 200990, 200990], [19926010226012601020],
  [40199260104012601040], [4059925990504012601060], [4059925990504012601080],
  [4059925990504012601100], [4059925990504012601120], [4059925990504012601140],
  [4059925990504012601160], [4059925990504012601180], [2600990], [25029901990226012601230], [251,
  253, 1000, 252, 12, 243, 22, 233, 32, 223, 42, 213, 52, 203, 62, 193, 72, 183, 82, 173, 92, 102,
  163, 112, 153, 122, 131, 132, 0, 2601190, 4059925990504012601200, 2601170, 1200, 1180, 2601150,
  1160, 2601130, 1140, 2601110, 1120, 2601090, 1100, 2601070, 1080, 2601050, 1060, 2601250, 1040,
  2601030, 1240, 242600990, 1220]]

theorem book26S1S2_ok0 : ringPasses 26 1 2 book26S1S2 book26S1S2Ops0 0 = true := by
  decide +kernel
theorem book26S1S2_len0 : book26S1S2Ops0.length = 14 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 26 notes. -/
theorem linked26S1S2 : BackbiteLinked (Tree.steps 26 1 2) := by
  refine backbiteLinked_ring (B := book26S1S2) (N := 14) (i₀ := 13) (j₀ := 1) (t := 1) (x := 25)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book26S1S2_ok0 (Nat.zero_le _) (by rw [book26S1S2_len0]; omega)

/-- The 15 cases for the steps 1 and 2 on 27 notes. -/
noncomputable def book27S1S2 : Lean.RArray ℕ :=
  (.branch 7 (.branch 3 (.branch 1 (.leaf 1280302000) (.branch 2 (.leaf 10402000) (.leaf
  2827260106040302000))) (.branch 5 (.branch 4 (.leaf 28272625010705040302000) (.leaf
  282726252401080605040302000)) (.branch 6 (.leaf 2827262524230109070605040302000) (.leaf
  28272625242322011008070605040302000)))) (.branch 11 (.branch 9 (.branch 8 (.leaf
  282726252423222101110908070605040302000) (.leaf 2827262524232221200112100908070605040302000))
  (.branch 10 (.leaf 28272625242322212019011311100908070605040302000) (.leaf
  2827262524232221201901141211100908070605040302000))) (.branch 13 (.branch 12 (.leaf
  28272625242322212019180115131211100908070605040302000) (.leaf 12826010302000)) (.branch 14 (.leaf
  282701050302000) (.leaf 10302000)))))

noncomputable def book27S1S2Ops0 : List (List ℕ) :=
  [[2700990], [11, 13, 12, 990201010, 40200990, 2700990, 200990, 200990], [19927010227012701020],
  [40199270104012701040], [4059926990504012701060], [4059926990504012701080],
  [4059926990504012701100], [4059926990504012701120], [4059926990504012701140],
  [4059926990504012701160], [4059926990504012701180], [4059926990504012701200], [2700990],
  [26029901990227012701250], [261, 263, 1000, 262, 12, 253, 22, 243, 32, 233, 42, 223, 52, 213, 62,
  203, 72, 193, 82, 183, 92, 102, 173, 112, 163, 122, 153, 141, 132, 0, 4059926990504012701220,
  2701190, 1220, 2701170, 1200, 1180, 2701150, 1160, 2701130, 1140, 2701110, 1120, 2701090, 1100,
  2701070, 1080, 2701050, 1060, 2701270, 1040, 2701030, 1260, 252700990, 1240]]

theorem book27S1S2_ok0 : ringPasses 27 1 2 book27S1S2 book27S1S2Ops0 0 = true := by
  decide +kernel
theorem book27S1S2_len0 : book27S1S2Ops0.length = 15 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 27 notes. -/
theorem linked27S1S2 : BackbiteLinked (Tree.steps 27 1 2) := by
  refine backbiteLinked_ring (B := book27S1S2) (N := 15) (i₀ := 14) (j₀ := 1) (t := 1) (x := 26)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book27S1S2_ok0 (Nat.zero_le _) (by rw [book27S1S2_len0]; omega)

/-- The 15 cases for the steps 1 and 2 on 28 notes. -/
noncomputable def book28S1S2 : Lean.RArray ℕ :=
  (.branch 7 (.branch 3 (.branch 1 (.leaf 1290302000) (.branch 2 (.leaf 10402000) (.leaf
  2928270106040302000))) (.branch 5 (.branch 4 (.leaf 29282726010705040302000) (.leaf
  292827262501080605040302000)) (.branch 6 (.leaf 2928272625240109070605040302000) (.leaf
  29282726252423011008070605040302000)))) (.branch 11 (.branch 9 (.branch 8 (.leaf
  292827262524232201110908070605040302000) (.leaf 2928272625242322210112100908070605040302000))
  (.branch 10 (.leaf 29282726252423222120011311100908070605040302000) (.leaf
  2928272625242322212001141211100908070605040302000))) (.branch 13 (.branch 12 (.leaf
  29282726252423222120190115131211100908070605040302000) (.leaf 12927010302000)) (.branch 14 (.leaf
  292801050302000) (.leaf 10302000)))))

noncomputable def book28S1S2Ops0 : List (List ℕ) :=
  [[2800990], [11, 13, 12, 990201010, 40200990, 2800990, 200990, 200990], [19928010228012801020],
  [40199280104012801040], [4059927990504012801060], [4059927990504012801080],
  [4059927990504012801100], [4059927990504012801120], [4059927990504012801140],
  [4059927990504012801160], [4059927990504012801180], [4059927990504012801200], [2800990],
  [27029901990228012801250], [271, 273, 1000, 272, 12, 263, 22, 253, 32, 243, 42, 233, 52, 223, 62,
  213, 72, 203, 82, 193, 92, 102, 183, 112, 173, 122, 163, 132, 141, 142, 0, 2801210,
  4059927990504012801220, 2801190, 1220, 2801170, 1200, 1180, 2801150, 1160, 2801130, 1140, 2801110,
  1120, 2801090, 1100, 2801070, 1080, 2801050, 1060, 2801270, 1040, 2801030, 1260, 262800990, 1240]]

theorem book28S1S2_ok0 : ringPasses 28 1 2 book28S1S2 book28S1S2Ops0 0 = true := by
  decide +kernel
theorem book28S1S2_len0 : book28S1S2Ops0.length = 15 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 28 notes. -/
theorem linked28S1S2 : BackbiteLinked (Tree.steps 28 1 2) := by
  refine backbiteLinked_ring (B := book28S1S2) (N := 15) (i₀ := 14) (j₀ := 1) (t := 1) (x := 27)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book28S1S2_ok0 (Nat.zero_le _) (by rw [book28S1S2_len0]; omega)

/-- The 16 cases for the steps 1 and 2 on 29 notes. -/
noncomputable def book29S1S2 : Lean.RArray ℕ :=
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 1300302000) (.leaf 10402000)) (.branch 3 (.leaf
  3029280106040302000) (.leaf 30292827010705040302000))) (.branch 6 (.branch 5 (.leaf
  302928272601080605040302000) (.leaf 3029282726250109070605040302000)) (.branch 7 (.leaf
  30292827262524011008070605040302000) (.leaf 302928272625242301110908070605040302000)))) (.branch
  12 (.branch 10 (.branch 9 (.leaf 3029282726252423220112100908070605040302000) (.leaf
  30292827262524232221011311100908070605040302000)) (.branch 11 (.leaf
  3029282726252423222101141211100908070605040302000) (.leaf
  30292827262524232221200115131211100908070605040302000))) (.branch 14 (.branch 13 (.leaf
  302928272625242322212019011614131211100908070605040302000) (.leaf 13028010302000)) (.branch 15
  (.leaf 302901050302000) (.leaf 10302000)))))

noncomputable def book29S1S2Ops0 : List (List ℕ) :=
  [[2900990], [11, 13, 12, 990201010, 40200990, 2900990, 200990, 200990], [19929010229012901020],
  [40199290104012901040], [4059928990504012901060], [4059928990504012901080],
  [4059928990504012901100], [4059928990504012901120], [4059928990504012901140],
  [4059928990504012901160], [4059928990504012901180], [4059928990504012901200],
  [4059928990504012901220], [2900990], [28029901990229012901270], [281, 283, 1000, 282, 12, 273, 22,
  263, 32, 253, 42, 243, 52, 233, 62, 223, 72, 213, 82, 203, 92, 102, 193, 112, 183, 122, 173, 132,
  163, 151, 142, 0, 4059928990504012901240, 2901210, 1240, 2901190, 1220, 2901170, 1200, 1180,
  2901150, 1160, 2901130, 1140, 2901110, 1120, 2901090, 1100, 2901070, 1080, 2901050, 1060, 2901290,
  1040, 2901030, 1280, 272900990, 1260]]

theorem book29S1S2_ok0 : ringPasses 29 1 2 book29S1S2 book29S1S2Ops0 0 = true := by
  decide +kernel
theorem book29S1S2_len0 : book29S1S2Ops0.length = 16 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 29 notes. -/
theorem linked29S1S2 : BackbiteLinked (Tree.steps 29 1 2) := by
  refine backbiteLinked_ring (B := book29S1S2) (N := 16) (i₀ := 15) (j₀ := 1) (t := 1) (x := 28)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book29S1S2_ok0 (Nat.zero_le _) (by rw [book29S1S2_len0]; omega)

/-- The 16 cases for the steps 1 and 2 on 30 notes. -/
noncomputable def book30S1S2 : Lean.RArray ℕ :=
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 1310302000) (.leaf 10402000)) (.branch 3 (.leaf
  3130290106040302000) (.leaf 31302928010705040302000))) (.branch 6 (.branch 5 (.leaf
  313029282701080605040302000) (.leaf 3130292827260109070605040302000)) (.branch 7 (.leaf
  31302928272625011008070605040302000) (.leaf 313029282726252401110908070605040302000)))) (.branch
  12 (.branch 10 (.branch 9 (.leaf 3130292827262524230112100908070605040302000) (.leaf
  31302928272625242322011311100908070605040302000)) (.branch 11 (.leaf
  3130292827262524232201141211100908070605040302000) (.leaf
  31302928272625242322210115131211100908070605040302000))) (.branch 14 (.branch 13 (.leaf
  313029282726252423222120011614131211100908070605040302000) (.leaf 13129010302000)) (.branch 15
  (.leaf 313001050302000) (.leaf 10302000)))))

noncomputable def book30S1S2Ops0 : List (List ℕ) :=
  [[3000990], [11, 13, 12, 990201010, 40200990, 3000990, 200990, 200990], [19930010230013001020],
  [40199300104013001040], [4059929990504013001060], [4059929990504013001080],
  [4059929990504013001100], [4059929990504013001120], [4059929990504013001140],
  [4059929990504013001160], [4059929990504013001180], [4059929990504013001200],
  [4059929990504013001220], [3000990], [29029901990230013001270], [291, 293, 1000, 292, 12, 283, 22,
  273, 32, 263, 42, 253, 52, 243, 62, 233, 72, 223, 82, 213, 92, 102, 203, 112, 193, 122, 183, 132,
  173, 142, 151, 152, 0, 3001230, 4059929990504013001240, 3001210, 1240, 3001190, 1220, 3001170,
  1200, 1180, 3001150, 1160, 3001130, 1140, 3001110, 1120, 3001090, 1100, 3001070, 1080, 3001050,
  1060, 3001290, 1040, 3001030, 1280, 283000990, 1260]]

theorem book30S1S2_ok0 : ringPasses 30 1 2 book30S1S2 book30S1S2Ops0 0 = true := by
  decide +kernel
theorem book30S1S2_len0 : book30S1S2Ops0.length = 16 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 30 notes. -/
theorem linked30S1S2 : BackbiteLinked (Tree.steps 30 1 2) := by
  refine backbiteLinked_ring (B := book30S1S2) (N := 16) (i₀ := 15) (j₀ := 1) (t := 1) (x := 29)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book30S1S2_ok0 (Nat.zero_le _) (by rw [book30S1S2_len0]; omega)

/-- The 17 cases for the steps 1 and 2 on 31 notes. -/
noncomputable def book31S1S2 : Lean.RArray ℕ :=
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 1320302000) (.leaf 10402000)) (.branch 3 (.leaf
  3231300106040302000) (.leaf 32313029010705040302000))) (.branch 6 (.branch 5 (.leaf
  323130292801080605040302000) (.leaf 3231302928270109070605040302000)) (.branch 7 (.leaf
  32313029282726011008070605040302000) (.leaf 323130292827262501110908070605040302000)))) (.branch
  12 (.branch 10 (.branch 9 (.leaf 3231302928272625240112100908070605040302000) (.leaf
  32313029282726252423011311100908070605040302000)) (.branch 11 (.leaf
  3231302928272625242301141211100908070605040302000) (.leaf
  32313029282726252423220115131211100908070605040302000))) (.branch 14 (.branch 13 (.leaf
  323130292827262524232221011614131211100908070605040302000) (.leaf
  3231302928272625242322212001171514131211100908070605040302000)) (.branch 15 (.leaf 13230010302000)
  (.branch 16 (.leaf 323101050302000) (.leaf 10302000))))))

noncomputable def book31S1S2Ops0 : List (List ℕ) :=
  [[3100990], [11, 13, 12, 990201010, 40200990, 3100990, 200990, 200990], [19931010231013101020],
  [40199310104013101040], [4059930990504013101060], [4059930990504013101080],
  [4059930990504013101100], [4059930990504013101120], [4059930990504013101140],
  [4059930990504013101160], [4059930990504013101180], [4059930990504013101200],
  [4059930990504013101220], [4059930990504013101240], [3100990], [30029901990231013101290], [301,
  303, 1000, 302, 12, 293, 22, 283, 32, 273, 42, 263, 52, 253, 62, 243, 72, 233, 82, 223, 92, 102,
  213, 112, 203, 122, 193, 132, 183, 142, 173, 161, 152, 0, 4059930990504013101260, 3101230, 1260,
  3101210, 1240, 3101190, 1220, 3101170, 1200, 1180, 3101150, 1160, 3101130, 1140, 3101110, 1120,
  3101090, 1100, 3101070, 1080, 3101050, 1060, 3101310, 1040, 3101030, 1300, 293100990, 1280]]

theorem book31S1S2_ok0 : ringPasses 31 1 2 book31S1S2 book31S1S2Ops0 0 = true := by
  decide +kernel
theorem book31S1S2_len0 : book31S1S2Ops0.length = 17 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 31 notes. -/
theorem linked31S1S2 : BackbiteLinked (Tree.steps 31 1 2) := by
  refine backbiteLinked_ring (B := book31S1S2) (N := 17) (i₀ := 16) (j₀ := 1) (t := 1) (x := 30)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book31S1S2_ok0 (Nat.zero_le _) (by rw [book31S1S2_len0]; omega)

/-- The 17 cases for the steps 1 and 2 on 32 notes. -/
noncomputable def book32S1S2 : Lean.RArray ℕ :=
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 1330302000) (.leaf 10402000)) (.branch 3 (.leaf
  3332310106040302000) (.leaf 33323130010705040302000))) (.branch 6 (.branch 5 (.leaf
  333231302901080605040302000) (.leaf 3332313029280109070605040302000)) (.branch 7 (.leaf
  33323130292827011008070605040302000) (.leaf 333231302928272601110908070605040302000)))) (.branch
  12 (.branch 10 (.branch 9 (.leaf 3332313029282726250112100908070605040302000) (.leaf
  33323130292827262524011311100908070605040302000)) (.branch 11 (.leaf
  3332313029282726252401141211100908070605040302000) (.leaf
  33323130292827262524230115131211100908070605040302000))) (.branch 14 (.branch 13 (.leaf
  333231302928272625242322011614131211100908070605040302000) (.leaf
  3332313029282726252423222101171514131211100908070605040302000)) (.branch 15 (.leaf 13331010302000)
  (.branch 16 (.leaf 333201050302000) (.leaf 10302000))))))

noncomputable def book32S1S2Ops0 : List (List ℕ) :=
  [[3200990], [11, 13, 12, 990201010, 40200990, 3200990, 200990, 200990], [19932010232013201020],
  [40199320104013201040], [4059931990504013201060], [4059931990504013201080],
  [4059931990504013201100], [4059931990504013201120], [4059931990504013201140],
  [4059931990504013201160], [4059931990504013201180], [4059931990504013201200],
  [4059931990504013201220], [4059931990504013201240], [3200990], [31029901990232013201290], [311,
  313, 1000, 312, 12, 303, 22, 293, 32, 283, 42, 273, 52, 263, 62, 253, 72, 243, 82, 233, 92, 102,
  223, 112, 213, 122, 203, 132, 193, 142, 183, 152, 161, 162, 0, 3201250, 4059931990504013201260,
  3201230, 1260, 3201210, 1240, 3201190, 1220, 3201170, 1200, 1180, 3201150, 1160, 3201130, 1140,
  3201110, 1120, 3201090, 1100, 3201070, 1080, 3201050, 1060, 3201310, 1040, 3201030, 1300,
  303200990, 1280]]

theorem book32S1S2_ok0 : ringPasses 32 1 2 book32S1S2 book32S1S2Ops0 0 = true := by
  decide +kernel
theorem book32S1S2_len0 : book32S1S2Ops0.length = 17 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 32 notes. -/
theorem linked32S1S2 : BackbiteLinked (Tree.steps 32 1 2) := by
  refine backbiteLinked_ring (B := book32S1S2) (N := 17) (i₀ := 16) (j₀ := 1) (t := 1) (x := 31)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book32S1S2_ok0 (Nat.zero_le _) (by rw [book32S1S2_len0]; omega)

/-- The 18 cases for the steps 1 and 2 on 33 notes. -/
noncomputable def book33S1S2 : Lean.RArray ℕ :=
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf 1340302000) (.leaf 10402000)) (.branch 3 (.leaf
  3433320106040302000) (.leaf 34333231010705040302000))) (.branch 6 (.branch 5 (.leaf
  343332313001080605040302000) (.leaf 3433323130290109070605040302000)) (.branch 7 (.leaf
  34333231302928011008070605040302000) (.branch 8 (.leaf 343332313029282701110908070605040302000)
  (.leaf 3433323130292827260112100908070605040302000))))) (.branch 13 (.branch 11 (.branch 10 (.leaf
  34333231302928272625011311100908070605040302000) (.leaf
  3433323130292827262501141211100908070605040302000)) (.branch 12 (.leaf
  34333231302928272625240115131211100908070605040302000) (.leaf
  343332313029282726252423011614131211100908070605040302000))) (.branch 15 (.branch 14 (.leaf
  3433323130292827262524232201171514131211100908070605040302000) (.leaf 13432010302000)) (.branch 16
  (.leaf 343301050302000) (.branch 17 (.leaf
  34333231302928272625242322210118161514131211100908070605040302000) (.leaf 10302000))))))

noncomputable def book33S1S2Ops0 : List (List ℕ) :=
  [[3300990], [11, 13, 12, 990201010, 40200990, 3300990, 200990, 200990], [19933010233013301020],
  [40199330104013301040], [4059932990504013301060], [4059932990504013301080],
  [4059932990504013301100], [4059932990504013301120], [4059932990504013301140],
  [4059932990504013301160], [4059932990504013301180], [4059932990504013301200],
  [4059932990504013301220], [4059932990504013301240], [3300990], [32029901990233013301290],
  [4059932990504013301260], [321, 323, 1000, 322, 12, 313, 22, 303, 32, 293, 42, 283, 52, 273, 62,
  263, 72, 253, 82, 243, 92, 102, 233, 112, 223, 122, 213, 132, 203, 142, 193, 152, 183, 171, 162,
  0, 4059932990504013301320, 3301250, 1320, 3301230, 1260, 3301210, 1240, 3301190, 1220, 3301170,
  1200, 1180, 3301150, 1160, 3301130, 1140, 3301110, 1120, 3301090, 1100, 3301070, 1080, 3301050,
  1060, 3301310, 1040, 3301030, 1300, 313300990, 1280]]

theorem book33S1S2_ok0 : ringPasses 33 1 2 book33S1S2 book33S1S2Ops0 0 = true := by
  decide +kernel
theorem book33S1S2_len0 : book33S1S2Ops0.length = 18 := by decide +kernel

/-- Backbites link all rows of the steps 1 and 2 on 33 notes. -/
theorem linked33S1S2 : BackbiteLinked (Tree.steps 33 1 2) := by
  refine backbiteLinked_ring (B := book33S1S2) (N := 18) (i₀ := 17) (j₀ := 1) (t := 1) (x := 32)
    (ms := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => ?_) (by decide +kernel)
  exact passAll_spec book33S1S2_ok0 (Nat.zero_le _) (by rw [book33S1S2_len0]; omega)

end Backbite.Ring
