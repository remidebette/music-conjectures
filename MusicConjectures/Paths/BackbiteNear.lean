module

public import MusicConjectures.Paths.BackbiteCrossing
public import MusicConjectures.Paths.HamCycles
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Paths near a Hamiltonian cycle

Fix a Hamiltonian cycle as a graph `D`, a **loop** (`IsLoop`: connected, every vertex with two
neighbours). A **joint** of a path is a step of it that is not an edge of `D` (`joints`); a path
without joints is the loop with one edge left out. This file links a path with few joints to the
loop, with no hypothesis on the graph:

* `IsLoop.linked_of_isHamPath`: all the paths of a loop are linked.
* `loopsLinked_two`: **a Hamiltonian path with at most two joints is linked to the loop.** From a
  path with a joint, one or two backbites lower the number of joints, unless each end of the path
  closes a ring (a stretch whose two extreme vertices are neighbours in `D`) and the two rings are
  disjoint. Each ring has a joint inside, and there is one where the first ring stops, so such a path
  has at least three joints (`IsLoop.exists_linked_joints_lt`).
* `linked_of_card_sdiff_le_three`: so **two Hamiltonian cycles that differ by at most three edges are
  linked**, in any graph (`LoopsLinked.linked_of_card_sdiff_le` for any number of joints).
* `exists_not_linked_of_card_sdiff_eq_four`: **three is sharp**: a graph on 12 vertices with two
  Hamiltonian cycles that differ by four edges and are not linked.

`BackbiteJoints` goes further on graphs with the crossing property.

A loop is a cycle graph: PaperLib has the equivalence for finite graphs
(`SimpleGraph.connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph`,
`PaperLib/Combinatorics/SimpleGraph/GallaiTree.lean`; AI-written and agent-reviewed). It is not
needed here: the proofs read the two conditions. The question is A. Kazazi's (`Backbite`); the
theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

variable {V : Type*} {G D : SimpleGraph V}

/-! ### Joints -/

/-- `0` for an edge of `D`, else `1`. -/
noncomputable def off (D : SimpleGraph V) (a b : V) : ℕ :=
  open Classical in if D.Adj a b then 0 else 1

/-- The number of **joints** of a list: its steps that are not edges of `D`. -/
noncomputable def joints (D : SimpleGraph V) : List V → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => off D a b + joints D (b :: l)

theorem off_eq_zero {a b : V} : off D a b = 0 ↔ D.Adj a b := by
  unfold off; split <;> simp_all

theorem off_eq_one {a b : V} (h : ¬D.Adj a b) : off D a b = 1 := by
  simp [off, h]

theorem off_le_one (a b : V) : off D a b ≤ 1 := by
  unfold off; split <;> omega

theorem off_comm (a b : V) : off D a b = off D b a := by
  classical
  by_cases h : D.Adj a b
  · rw [off_eq_zero.mpr h, off_eq_zero.mpr h.symm]
  · rw [off_eq_one h, off_eq_one fun h' => h h'.symm]

theorem joints_cons {a b : V} {l : List V} (h : l.head? = some b) :
    joints D (a :: l) = off D a b + joints D l := by
  cases l with
  | nil => simp at h
  | cons c l => obtain rfl : c = b := by simpa using h
                rfl

theorem joints_append {U W : List V} {a b : V} (hU : U.getLast? = some a)
    (hW : W.head? = some b) : joints D (U ++ W) = joints D U + off D a b + joints D W := by
  induction U with
  | nil => simp at hU
  | cons c U ih =>
    rcases U with _ | ⟨d, U⟩
    · obtain rfl : c = a := by simpa using hU
      simp [joints_cons hW, joints]
    · have := ih (by simpa using hU)
      simp only [cons_append, joints] at this ⊢
      omega

theorem joints_reverse (l : List V) : joints D l.reverse = joints D l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · rfl
    · rw [reverse_cons, joints_append (a := b) (b := a) (by simp) (by simp), ih, off_comm]
      simp [joints]; omega

theorem joints_eq_zero {l : List V} : joints D l = 0 ↔ l.IsChain D.Adj := by
  induction l with
  | nil => simp [joints]
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [joints]
    · simp [joints, ih, off_eq_zero, isChain_cons_cons]

/-- At a place where two lists meet there is at most one joint. -/
theorem joints_append_bounds (U W : List V) :
    joints D U + joints D W ≤ joints D (U ++ W) ∧
      joints D (U ++ W) ≤ joints D U + joints D W + 1 := by
  rcases eq_or_ne U [] with rfl | hU
  · simp [joints]
  rcases eq_or_ne W [] with rfl | hW
  · simp [joints]
  obtain ⟨a, ha⟩ := exists_last hU
  obtain ⟨b, hb⟩ := exists_head hW
  have := off_le_one (D := D) a b
  rw [joints_append ha hb]
  omega

/-- A list with a joint is cut at one. -/
theorem exists_joint {l : List V} (h : 0 < joints D l) :
    ∃ U a b W, l = U ++ W ∧ U.getLast? = some a ∧ W.head? = some b ∧ ¬D.Adj a b := by
  induction l with
  | nil => simp [joints] at h
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [joints] at h
    · by_cases hab : D.Adj a b
      · obtain ⟨U, c, d, W, hl, hU, hW, hcd⟩ := ih (by simpa [joints, off_eq_zero.mpr hab] using h)
        refine ⟨a :: U, c, d, W, by rw [hl]; rfl, ?_, hW, hcd⟩
        cases U <;> simp_all
      · exact ⟨[a], a, b, b :: l, rfl, rfl, rfl, hab⟩

/-! ### Stretches -/

open Classical in
/-- The length of a longest **stretch** of `D` in `l`: a block of consecutive vertices of `l` whose
steps are all edges of `D`. -/
noncomputable def longest (D : SimpleGraph V) (l : List V) : ℕ :=
  Nat.findGreatest (fun t => ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = t) l.length

theorem le_longest {l T : List V} (h : T <:+: l) (hc : T.IsChain D.Adj) :
    T.length ≤ longest D l := by
  classical
  exact Nat.le_findGreatest h.length_le ⟨T, h, hc, rfl⟩

theorem exists_longest (D : SimpleGraph V) (l : List V) :
    ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = longest D l := by
  classical
  exact Nat.findGreatest_spec (P := fun t => ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = t)
    (Nat.zero_le _) ⟨[], nil_infix, by simp, rfl⟩

/-- **Climbing on the longest stretch.** If a path with the property `Q` is always linked to one with
the property `P`, or to one with `Q` and a longer stretch of `D`, then it is linked to one with `P`:
a stretch is no longer than the path. -/
theorem exists_linked_of_longest {P Q : List V → Prop}
    (h : ∀ l, IsHamPath G l → Q l →
      ∃ l', Linked G l l' ∧ (P l' ∨ Q l' ∧ longest D l < longest D l'))
    {l : List V} (hl : IsHamPath G l) (hQ : Q l) : ∃ l', Linked G l l' ∧ P l' := by
  induction hn : l.length - longest D l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    obtain ⟨l', h1, h2 | ⟨h2, h3⟩⟩ := h l hl hQ
    · exact ⟨l', h1, h2⟩
    · have hl' := h1.isHamPath hl
      obtain ⟨T, hT, -, hTl⟩ := exists_longest D l'
      have := hT.length_le
      have := hl.length_eq hl'
      obtain ⟨m, h4, h5⟩ := ih _ (by omega) hl' h2 rfl
      exact ⟨m, h1.trans h4, h5⟩

/-! ### Loops -/

/-- A **loop** through all the vertices, as a graph: it is connected and every vertex has two
neighbours. -/
structure IsLoop (D : SimpleGraph V) : Prop where
  connected : D.Connected
  ncard_neighborSet (v : V) : (D.neighborSet v).ncard = 2

namespace IsLoop

theorem two (hD : IsLoop D) (v : V) : ∃ a b, a ≠ b ∧ ∀ w, D.Adj v w ↔ w = a ∨ w = b := by
  obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.mp (hD.ncard_neighborSet v)
  exact ⟨a, b, hab, fun w => by simpa using Set.ext_iff.mp h w⟩

/-- A nonempty set of vertices closed under the edges is everything. -/
theorem mem_of_closed (hD : IsLoop D) {S : Set V} {u : V} (hu : u ∈ S)
    (h : ∀ v ∈ S, ∀ w, D.Adj v w → w ∈ S) (v : V) : v ∈ S := by
  obtain ⟨p⟩ := hD.connected.preconnected u v
  induction p with
  | nil => exact hu
  | cons hab _ ih => exact ih (h _ hu _ hab)

theorem eq_or_eq (hD : IsLoop D) {v a b w : V} (ha : D.Adj v a) (hb : D.Adj v b) (hab : a ≠ b)
    (hw : D.Adj v w) : w = a ∨ w = b := by
  obtain ⟨x, y, hxy, h⟩ := hD.two v
  rw [h] at ha hb hw
  grind

theorem exists_other (hD : IsLoop D) (v a : V) : ∃ y, y ≠ a ∧ D.Adj v y := by
  obtain ⟨x, y, hxy, h⟩ := hD.two v
  by_cases hx : x = a
  · exact ⟨y, by grind, (h y).mpr (Or.inr rfl)⟩
  · exact ⟨x, hx, (h x).mpr (Or.inl rfl)⟩

/-- The first vertex of a path has, in the loop, a neighbour further than the second vertex. -/
theorem exists_front (hD : IsLoop D) {l : List V} (hnd : l.Nodup) (hmem : ∀ v, v ∈ l)
    (h2 : 2 ≤ l.length) : ∃ X y R s p, l = X ++ y :: R ∧ X.head? = some s ∧
      X.getLast? = some p ∧ s ≠ p ∧ D.Adj s y := by
  match l, hnd, hmem, h2 with
  | s :: u :: l, hnd, hmem, _ =>
    obtain ⟨y, hyu, hsy⟩ := hD.exists_other s u
    have hy : y ∈ l := by
      have := hmem y
      have := hsy.ne
      grind
    obtain ⟨M, R, rfl⟩ := append_of_mem hy
    obtain ⟨p, hp⟩ := exists_last (cons_ne_nil u M)
    refine ⟨s :: u :: M, y, R, s, p, by simp, rfl, by simpa using hp, ?_, hsy⟩
    rintro rfl
    have := mem_of_getLast? hp
    grind

/-- A closed stretch of the loop is the whole of it. -/
theorem mem_of_ring (hD : IsLoop D) {X : List V} {y s p : V} (hX : (X ++ [y]).IsChain D.Adj)
    (hnd : (X ++ [y]).Nodup) (hs : X.head? = some s) (hp : X.getLast? = some p) (hsp : s ≠ p)
    (hsy : D.Adj s y) (hpy : D.Adj p y) (v : V) : v ∈ X ++ [y] := by
  refine hD.mem_of_closed (S := {v | v ∈ X ++ [y]}) (u := y) (by simp) (fun v hv w hw => ?_) v
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rcases mem_append.mp hv with hv | hv
  · obtain ⟨A, B, rfl⟩ := append_of_mem hv
    have hc : (A ++ v :: (B ++ [y])).IsChain D.Adj := by simpa using hX
    obtain ⟨b, hb⟩ := exists_head (l := B ++ [y]) (by simp)
    have hbm : b ∈ B ++ [y] := mem_of_head? hb
    have hvb : D.Adj v b := (isChain_cons.mp (isChain_append.mp hc).2.1).1 b hb
    rcases eq_or_ne A [] with rfl | hA
    · obtain rfl : v = s := by simpa using hs
      have hby : y ≠ b := by
        rintro rfl
        rcases B with _ | ⟨c, B⟩
        · simp at hp; exact hsp hp
        · obtain rfl : c = y := by simpa using hb
          simp at hnd
      rcases hD.eq_or_eq hsy hvb hby hw with rfl | rfl
      · simp
      · grind
    · obtain ⟨a, ha⟩ := exists_last hA
      have ham : a ∈ A := mem_of_getLast? ha
      have hva : D.Adj v a := ((isChain_append.mp hc).2.2 a ha v (by simp)).symm
      have hab : a ≠ b := by
        rintro rfl
        have : (A ++ v :: (B ++ [y])).Nodup := by simpa using hnd
        grind
      rcases hD.eq_or_eq hva hvb hab hw with rfl | rfl <;> grind
  · obtain rfl : v = y := by simpa using hv
    have hsm := mem_of_head? hs
    have hpm := mem_of_getLast? hp
    rcases hD.eq_or_eq hsy.symm hpy.symm hsp hw with rfl | rfl <;> grind

/-- A vertex inside a stretch of the loop has both its neighbours in it. -/
theorem mem_of_interior (hD : IsLoop D) {A B : List V} {v w : V} (hc : (A ++ v :: B).IsChain D.Adj)
    (hnd : (A ++ v :: B).Nodup) (hA : A ≠ []) (hB : B ≠ []) (h : D.Adj v w) :
    A.getLast? = some w ∨ B.head? = some w := by
  obtain ⟨a, ha⟩ := exists_last hA
  obtain ⟨b, hb⟩ := exists_head hB
  have ham := mem_of_getLast? ha
  have hbm := mem_of_head? hb
  have hva : D.Adj v a := ((isChain_append.mp hc).2.2 a ha v (by simp)).symm
  have hvb : D.Adj v b := (isChain_cons.mp (isChain_append.mp hc).2.1).1 b hb
  have hab : a ≠ b := by rintro rfl; grind
  rcases hD.eq_or_eq hva hvb hab h with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr hb

/-- The other neighbour of the last vertex of a stretch of the loop is out of it, or it is its first
vertex. -/
theorem exists_next_or_head (hD : IsLoop D) {X : List V} {y p : V}
    (hc : (X ++ [y]).IsChain D.Adj) (hnd : (X ++ [y]).Nodup) (hp : X.getLast? = some p) :
    ∃ w, D.Adj y w ∧ (w ∉ X ++ [y] ∨ w ≠ p ∧ X.head? = some w) := by
  obtain ⟨w, hwp, hyw⟩ := hD.exists_other y p
  refine ⟨w, hyw, or_iff_not_imp_left.mpr fun hw => ⟨hwp, ?_⟩⟩
  have hwX : w ∈ X := by
    have := hyw.ne
    grind
  obtain ⟨A, B, rfl⟩ := append_of_mem hwX
  rcases eq_or_ne A [] with rfl | hA
  · rfl
  exfalso
  have hc' : (A ++ w :: (B ++ [y])).IsChain D.Adj := by simpa using hc
  have hnd' : (A ++ w :: (B ++ [y])).Nodup := by simpa using hnd
  rcases hD.mem_of_interior hc' hnd' hA (by simp) hyw.symm with h | h
  · have := mem_of_getLast? h
    grind
  · rcases B with _ | ⟨c, B⟩
    · simp at hp; exact hwp hp
    · obtain rfl : c = y := by simpa using h
      grind

/-- The loop leaves a stretch of it at the last vertex, unless the stretch is everything. -/
theorem exists_next (hD : IsLoop D) {T : List V} {y v : V} (hc : T.IsChain D.Adj) (hnd : T.Nodup)
    (hy : T.getLast? = some y) (hv : v ∉ T) : ∃ w, w ∉ T ∧ D.Adj y w := by
  obtain ⟨X, rfl⟩ := getLast?_eq_some_iff.mp hy
  rcases eq_or_ne X [] with rfl | hX
  · obtain ⟨w, hw, h⟩ := hD.exists_other y y
    exact ⟨w, by simpa using hw, h⟩
  obtain ⟨p, hp⟩ := exists_last hX
  obtain ⟨w, hyw, hw | ⟨hwp, hw⟩⟩ := hD.exists_next_or_head hc hnd hp
  · exact ⟨w, hw, hyw⟩
  · exact absurd (hD.mem_of_ring hc hnd hw hp hwp hyw.symm
      ((isChain_append.mp hc).2.2 p hp y (by simp)) v) hv

/-- A path of a loop has at least three vertices. -/
theorem three_le (hD : IsLoop D) {l : List V} (hl : IsHamPath D l) : 3 ≤ l.length := by
  obtain ⟨v⟩ := hD.connected.nonempty
  obtain ⟨a, b, hab, h⟩ := hD.two v
  have hn : [v, a, b].Nodup := by
    have := ((h a).mpr (Or.inl rfl)).ne
    have := ((h b).mpr (Or.inr rfl)).ne
    simp [*]
  simpa using (hn.subperm fun x _ => hl.2.1 x).length_le

/-- The ends of a path of a loop are joined in the loop. -/
theorem endsJoined (hD : IsLoop D) {l : List V} (hl : IsHamPath D l) : EndsJoined D l := by
  have h3 := hD.three_le hl
  obtain ⟨x, hx⟩ := exists_head (l := l) (by rintro rfl; simp at h3)
  obtain ⟨y, hy⟩ := exists_last (l := l) (by rintro rfl; simp at h3)
  refine ⟨x, y, hx, hy, ?_⟩
  obtain ⟨X, rfl⟩ := getLast?_eq_some_iff.mp hy
  obtain ⟨p, hp⟩ := exists_last (l := X) (by rintro rfl; simp at h3)
  obtain ⟨w, hyw, hw | ⟨-, hw⟩⟩ := hD.exists_next_or_head hl.2.2 hl.1 hp
  · exact absurd (hl.2.1 w) hw
  · obtain rfl : w = x := by simpa [head?_append, hw] using hx
    exact hyw.symm

/-- A stretch of the loop is entered at one of its ends. -/
theorem end_of_adj (hD : IsLoop D) {T : List V} {w v : V} (hc : T.IsChain D.Adj) (hnd : T.Nodup)
    (hw : w ∈ T) (hv : v ∉ T) (h : D.Adj w v) : T.head? = some w ∨ T.getLast? = some w := by
  obtain ⟨A, B, rfl⟩ := append_of_mem hw
  rcases eq_or_ne A [] with rfl | hA
  · simp
  rcases eq_or_ne B [] with rfl | hB
  · simp
  rcases hD.mem_of_interior hc hnd hA hB h with h | h
  · have := mem_of_getLast? h
    grind
  · have := mem_of_head? h
    grind

/-- Two readings of the loop that start with the same two vertices are the same. -/
theorem eq_of_chains (hD : IsLoop D) : ∀ {l m : List V} {x y : V}, (x :: y :: l).IsChain D.Adj →
    (x :: y :: m).IsChain D.Adj → (x :: y :: l).Nodup → (x :: y :: m).Nodup →
    l.length = m.length → l = m
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | c :: l, e :: m, x, y, h₁, h₂, n₁, n₂, h => by
    have hyx : D.Adj y x := (isChain_cons_cons.mp h₁).1.symm
    have t₁ := (isChain_cons_cons.mp h₁).2
    have t₂ := (isChain_cons_cons.mp h₂).2
    have hxc : x ≠ c := by grind
    obtain rfl : c = e := by
      rcases hD.eq_or_eq hyx (isChain_cons_cons.mp t₁).1 hxc (isChain_cons_cons.mp t₂).1 with h | h
      · grind
      · exact h.symm
    rw [hD.eq_of_chains t₁ t₂ (nodup_cons.mp n₁).2 (nodup_cons.mp n₂).2 (by simpa using h)]

/-- **All the paths of a loop are linked.** -/
theorem linked_of_isHamPath (hD : IsLoop D) (hDG : D ≤ G) {l m : List V} (hl : IsHamPath D l)
    (hm : IsHamPath D m) : Linked G l m := by
  suffices h : Linked D m l by simpa using (h.symm hm).map (f := id) fun _ _ h => hDG h
  have h3 := hD.three_le hl
  match l, h3 with
  | x :: y :: l, _ =>
  have hxy : D.Adj x y := (isChain_cons_cons.mp hl.2.2).1
  -- a path that starts with `x` and `y` is `l`
  have key : ∀ {k}, IsHamPath D (x :: y :: k) → x :: y :: k = x :: y :: l := fun hk => by
    rw [hD.eq_of_chains hk.2.2 hl.2.2 hk.1 hl.1 (by simpa using hk.length_eq hl)]
  -- turn `m` so that it starts at `x`
  obtain ⟨A, B, rfl⟩ := append_of_mem (hm.2.1 x)
  obtain ⟨a, b, ha, hb, hab⟩ := hD.endsJoined hm
  have h1 : Linked D (A ++ x :: B) (x :: (B ++ A)) := linked_rot hm ha hb hab
  have hm1 := h1.isHamPath hm
  generalize B ++ A = M at h1 hm1
  have h3 := hD.three_le hm1
  obtain _ | ⟨y', M⟩ := M
  · simp at h3
  obtain rfl | ⟨M, q, rfl⟩ := eq_nil_or_concat' M
  · simp at h3
  by_cases hy : y' = y
  · subst hy
    exact key hm1 ▸ h1
  -- else read it the other way round
  obtain ⟨_, _, hx, hq, hxq⟩ := hD.endsJoined hm1
  obtain rfl := by simpa using hx
  obtain rfl := by simpa [getLast?_cons] using hq
  obtain rfl : y = q := (hD.eq_or_eq (isChain_cons_cons.mp hm1.2.2).1 hxq
    (by have := hm1.1; grind) hxy).resolve_left (Ne.symm hy)
  have h2 := h1.trans (Linked.reverse _)
  have h4 : Linked D _ (x :: y :: (M.reverse ++ [y'])) := h2.trans (by
    simpa using linked_rot (U := y :: (M.reverse ++ [y'])) (W := [x]) (x := y) (y := x)
      (by simpa using h2.isHamPath hm) rfl (by simp [getLast?_cons]) hxy.symm)
  exact key (h4.isHamPath hm) ▸ h4

/-- **A closed path is opened at a joint**, which goes away. -/
theorem _root_.Backbite.exists_linked_turn {l : List V} {a b : V} (hl : IsHamPath G l)
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hab : G.Adj a b) (h0 : 0 < joints D l) :
    ∃ l', Linked G l l' ∧ joints D l' + 1 = joints D l + off D b a := by
  obtain ⟨U, c, d, W, rfl, hU, hW, hcd⟩ := exists_joint h0
  obtain ⟨b', hb'⟩ := exists_last (l := W) (by rintro rfl; simp at hW)
  obtain ⟨a', ha'⟩ := exists_head (l := U) (by rintro rfl; simp at hU)
  obtain rfl : b' = b := by simpa [getLast?_append, hb'] using hb
  obtain rfl : a' = a := by simpa [head?_append, ha'] using ha
  refine ⟨W ++ U, linked_rot hl ha hb hab, ?_⟩
  rw [joints_append hU hW, off_eq_one hcd, joints_append hb' ha']
  omega

/-- **At most two joints: one fewer.** From a path with one or two joints, backbites lead to a path
with fewer. In the case that is left out, each end of the path closes a ring, a stretch at that end,
with a joint inside, whose two extreme vertices are neighbours in the loop, and the two rings are
disjoint: then the path has at least three joints. -/
theorem exists_linked_joints_lt (hD : IsLoop D) (hDG : D ≤ G) {l : List V} (hl : IsHamPath G l)
    (h0 : 0 < joints D l) (hj : joints D l ≤ 2) :
    ∃ l', Linked G l l' ∧ joints D l' < joints D l := by
  have h2 : 2 ≤ l.length := by
    match l, h0 with
    | [], h0 => simp [joints] at h0
    | [_], h0 => simp [joints] at h0
    | _ :: _ :: _, _ => simp
  obtain ⟨X, y, R, s, p, hlX, hs, hp, hsp, hsy⟩ := hD.exists_front hl.1 hl.2.1 h2
  obtain ⟨Y', z, L', t, q, hlY', ht', hq', htq, htz⟩ :=
    hD.exists_front hl.reverse.1 hl.reverse.2.1 (by simpa using h2)
  obtain ⟨Y, rfl⟩ : ∃ Y, Y' = Y.reverse := ⟨Y'.reverse, by simp⟩
  obtain ⟨L, rfl⟩ : ∃ L, L' = L.reverse := ⟨L'.reverse, by simp⟩
  have ht : Y.getLast? = some t := by simpa using ht'
  have hq : Y.head? = some q := by simpa using hq'
  have hlY : l = L ++ z :: Y := by simpa using congrArg List.reverse hlY'
  have hsX := mem_of_head? hs
  have hpX := mem_of_getLast? hp
  have hqY := mem_of_head? hq
  have htY := mem_of_getLast? ht
  -- the backbite at the first vertex
  by_cases hpy : D.Adj p y
  swap
  · refine ⟨X.reverse ++ y :: R, hlX ▸ linked_front hs rfl (hDG hsy), ?_⟩
    rw [hlX, joints_append hp rfl, joints_append (a := s) (by simpa using hs) rfl, joints_reverse,
      off_eq_one hpy, off_eq_zero.mpr hsy]
    omega
  -- the backbite at the last one
  by_cases hzq : D.Adj z q
  swap
  · refine ⟨(L ++ [z]) ++ Y.reverse, ?_, ?_⟩
    · have := linked_back (G := G) (U := L ++ [z]) (W := Y) (by simp) ht (hDG htz)
      rw [hlY]; simpa using this
    · have : l = (L ++ [z]) ++ Y := by simpa using hlY
      rw [this, joints_append (a := z) (by simp) hq, joints_append (a := z) (b := t) (by simp)
        (by simpa using ht), joints_reverse, off_eq_one hzq, off_comm z t, off_eq_zero.mpr htz]
      omega
  have hnd := hl.1
  have hyz : y = z → R = Y → False := by
    rintro rfl rfl
    rw [hlX] at hnd
    rcases hD.eq_or_eq hsy.symm hpy.symm hsp hzq with rfl | rfl <;> grind
  have hEq : X ++ y :: R = L ++ z :: Y := hlX.symm.trans hlY
  rcases append_eq_append_iff.mp hEq with ⟨A, rfl, hA⟩ | ⟨A, rfl, hA⟩
  · -- two disjoint rings
    rcases A with _ | ⟨y', B⟩
    · simp at hA; exact (hyz hA.1 hA.2).elim
    obtain ⟨rfl, rfl⟩ : y = y' ∧ R = B ++ z :: Y := by simpa using hA
    exfalso
    have hX : 0 < joints D (X ++ [y]) := by
      by_contra h
      have hc := joints_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      have hn : (X ++ [y]).Nodup := by rw [hlX] at hnd; grind
      have := hD.mem_of_ring hc hn hs hp hsp hsy hpy z
      rw [hlX] at hnd
      grind
    have hY : 0 < joints D (z :: Y) := by
      by_contra h
      have hc : (Y.reverse ++ [z]).IsChain D.Adj := by
        rw [← joints_eq_zero, ← reverse_cons, joints_reverse]
        omega
      have hn : (Y.reverse ++ [z]).Nodup := by
        have : (z :: Y).Nodup := by rw [hlX] at hnd; grind
        simpa using nodup_reverse.mpr this
      have := hD.mem_of_ring hc hn ht' hq' htq htz hzq.symm y
      rw [hlX] at hnd
      grind
    obtain ⟨b, hb⟩ := exists_head (l := B ++ z :: Y) (by simp)
    have hbm := mem_of_head? hb
    have hyb : ¬D.Adj y b := fun h => by
      rw [hlX] at hnd
      rcases hD.eq_or_eq hsy.symm hpy.symm hsp h with rfl | rfl <;> grind
    have h5 := (joints_append_bounds (D := D) B (z :: Y)).1
    have e : l = (X ++ [y]) ++ (B ++ z :: Y) := by simpa using hlX
    rw [e, joints_append (a := y) (by simp) hb, off_eq_one hyb] at hj
    omega
  · rcases A with _ | ⟨z', E⟩
    · simp at hA; exact (hyz hA.1.symm hA.2.symm).elim
    obtain ⟨rfl, rfl⟩ : z = z' ∧ Y = E ++ y :: R := by simpa using hA
    rcases eq_or_ne L [] with rfl | hL
    · -- the two ends are neighbours in the loop: turn round it to a joint
      obtain rfl : z = s := by simpa using hs
      obtain ⟨l', h1, h2⟩ := exists_linked_turn hl (by rw [hlY]; rfl)
        (by rw [hlY]; simp [getLast?_cons, ht]) (hDG htz.symm) h0
      rw [off_eq_zero.mpr htz] at h2
      exact ⟨l', h1, by omega⟩
    · -- the two rings overlap: two backbites
      obtain ⟨w, hw⟩ := exists_last hL
      have hwL := mem_of_getLast? hw
      have hLs : L.head? = some s := by
        obtain ⟨c, hc⟩ := exists_head hL
        rw [head?_append, hc] at hs; rw [hc]; simpa using hs
      have hzE : (z :: E).getLast? = some p := by
        obtain ⟨c, hc⟩ := exists_last (cons_ne_nil z E)
        rw [getLast?_append, hc] at hp; rw [hc]; simpa using hp
      have hRt : (y :: R).getLast? = some t := by
        obtain ⟨c, hc⟩ := exists_last (cons_ne_nil y R)
        rw [getLast?_append, hc] at ht; rw [hc]; simpa using ht
      have hwz : ¬D.Adj w z := by
        intro h
        rw [hlY] at hnd
        rcases hD.eq_or_eq htz.symm hzq htq h.symm with rfl | rfl <;> grind
      have e : l = (L ++ z :: E) ++ y :: R := hlX
      have m1 := linked_front (G := G) (U := L ++ z :: E) (W := y :: R) hs rfl (hDG hsy)
      have m2 := linked_back (G := G) (U := E.reverse ++ [z]) (W := L.reverse ++ y :: R)
        (u := z) (w := t) (by simp) (by rw [getLast?_append, hRt]; rfl) (hDG htz)
      refine ⟨(E.reverse ++ [z]) ++ ((y :: R).reverse ++ L), ?_, ?_⟩
      · rw [e]; exact m1.trans (by simpa using m2)
      · have e1 : joints D (E.reverse ++ [z]) = joints D (z :: E) := by
          rw [← joints_reverse (z :: E)]; simp
        rw [e, joints_append hp rfl, joints_append hw rfl,
          joints_append (a := z) (b := t) (by simp)
            (by simp only [head?_append, head?_reverse, hRt]; rfl),
          joints_append (a := y) (b := s) (by simp) hLs, joints_reverse, e1, off_eq_one hwz,
          off_eq_zero.mpr hpy, off_eq_zero.mpr htz.symm, off_eq_zero.mpr hsy.symm]
        omega

end IsLoop

/-- Every Hamiltonian path with at most `k` joints relative to a loop of `G` is linked to a path of
that loop. -/
def LoopsLinked (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ D : SimpleGraph V, IsLoop D → D ≤ G → ∀ l, IsHamPath G l → joints D l ≤ k →
    ∃ l', Linked G l l' ∧ joints D l' = 0

/-- **Two joints are never too many.** No hypothesis on the graph. -/
theorem loopsLinked_two : LoopsLinked G 2 := by
  intro D hD hDG l hl hj
  induction hn : joints D l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
    · exact ⟨l, Relation.ReflTransGen.refl, h0⟩
    obtain ⟨l', h, hlt⟩ := hD.exists_linked_joints_lt hDG hl h0 hj
    obtain ⟨m, hm, hm0⟩ := ih _ hlt l' (h.isHamPath hl) (by omega) rfl
    exact ⟨m, h.trans hm, hm0⟩

/-- A path with at most `k` joints is then linked to every path of the loop. -/
theorem LoopsLinked.linked {k : ℕ} (hk : LoopsLinked G k) (hD : IsLoop D) (hDG : D ≤ G)
    {l m : List V} (hl : IsHamPath G l) (hj : joints D l ≤ k) (hm : IsHamPath D m) :
    Linked G l m := by
  obtain ⟨l', h1, h0⟩ := hk D hD hDG l hl hj
  have hl' := h1.isHamPath hl
  exact h1.trans (hD.linked_of_isHamPath hDG ⟨hl'.1, hl'.2.1, joints_eq_zero.mp h0⟩ hm)

/-! ### Two Hamiltonian cycles that differ by few edges -/

/-- The joints of a closed list are its edges out of `D`. -/
theorem countP_zip [DecidableEq V] [DecidableRel D.Adj] (t : List V) : ∀ a b : V,
    (((a :: t).zip (t ++ [b])).map fun p => s(p.1, p.2)).countP (fun e => e ∉ D.edgeSet) =
      joints D (a :: t ++ [b]) := by
  induction t with
  | nil => intro a b; by_cases h : D.Adj a b <;> simp [joints, off, h]
  | cons c t ih =>
    intro a b
    have := ih c b
    simp only [cons_append, zip_cons_cons, map_cons, countP_cons, joints] at this ⊢
    rw [this]
    by_cases h : D.Adj a c <;> simp [off, h]
    omega

theorem countP_cycleEdges [DecidableEq V] [DecidableRel D.Adj] {l : List V} {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) :
    (cycleEdges l).countP (fun e => e ∉ D.edgeSet) = joints D l + off D b a := by
  rcases l with _ | ⟨c, t⟩
  · simp at ha
  obtain rfl : c = a := by simpa using ha
  have : (c :: t).rotate 1 = t ++ [c] := by simp
  rw [cycleEdges, this, countP_zip, joints_append hb (b := c) rfl]
  simp [joints]

/-- The edges of a Hamiltonian cycle are listed once. -/
theorem nodup_cycleEdges [DecidableEq V] {l : List V} (hl : IsHamPath G l) (hj : EndsJoined G l)
    (h3 : 3 ≤ l.length) : (cycleEdges l).Nodup := by
  obtain ⟨u, p, hp, hpe⟩ := mem_hamCycles_iff.mp ⟨l, hl, hj, h3, rfl⟩
  have : Fintype V := Fintype.ofList l hl.2.1
  have hc : p.edges.length = l.length := by
    rw [Walk.length_edges, hp.length_eq, ← toFinset_card_of_nodup hl.1,
      show l.toFinset = Finset.univ from Finset.eq_univ_iff_forall.mpr fun v => by simp [hl.2.1 v],
      Finset.card_univ]
  have h1 := toFinset_card_of_nodup hp.isCycle.isTrail.edges_nodup
  rw [hpe, hc] at h1
  have h2 : (cycleEdges l).length = l.length := by simp [cycleEdges]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp
    (show ((cycleEdges l : Multiset (Sym2 V))).toFinset.card = _ by simpa [h2] using h1)

/-- The graph of a Hamiltonian cycle given as a closed list is a loop. -/
theorem exists_isLoop [DecidableEq V] {m : List V} (hm : IsHamPath G m) (hj : EndsJoined G m)
    (h3 : 3 ≤ m.length) : ∃ D ≤ G, IsLoop D ∧ IsHamPath D m ∧
      ∀ e, e ∈ D.edgeSet ↔ e ∈ cycleEdges m := by
  obtain ⟨u, p, hp, hpe⟩ := mem_hamCycles_iff.mp ⟨m, hm, hj, h3, rfl⟩
  have hadj : ∀ e, e ∈ p.toSubgraph.spanningCoe.edgeSet ↔ e ∈ cycleEdges m := by
    intro e
    rw [← mem_toFinset, ← hpe, mem_toFinset]
    induction e using Sym2.ind with | _ a b => ?_
    rw [mem_edgeSet, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]
  refine ⟨p.toSubgraph.spanningCoe, p.toSubgraph.spanningCoe_le, ⟨?_, fun v =>
    hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)⟩, ⟨hm.1, hm.2.1, ?_⟩, hadj⟩
  · exact (Subgraph.spanningCoeEquivCoeOfSpanning p.toSubgraph fun v =>
      (Walk.mem_verts_toSubgraph p).mpr (hp.mem_support v)).connected_iff.mpr
        p.toSubgraph_connected.coe
  · classical
    obtain ⟨a, b, ha, hb, -⟩ := hj
    have h0 := countP_cycleEdges (D := p.toSubgraph.spanningCoe) ha hb
    rw [countP_eq_zero.mpr fun e he => by simpa using (hadj e).mpr he] at h0
    exact joints_eq_zero.mp (by omega)

/-- **From joints to cycles.** If `k` joints relative to a loop are never too many, two Hamiltonian
cycles that differ by at most `k + 1` edges are linked: leave out one of these edges. -/
theorem LoopsLinked.linked_of_card_sdiff_le [DecidableEq V] {k : ℕ} (hk : LoopsLinked G k)
    {l m : List V} (hl : IsHamPath G l) (hlj : EndsJoined G l) (hm : IsHamPath G m)
    (hmj : EndsJoined G m) (h3 : 3 ≤ l.length)
    (h : ((cycleEdges l).toFinset \ (cycleEdges m).toFinset).card ≤ k + 1) : Linked G l m := by
  classical
  obtain ⟨D, hDG, hD, hmD, hDe⟩ := exists_isLoop hm hmj (hl.length_eq hm ▸ h3)
  obtain ⟨a, b, ha, hb, hab⟩ := hlj
  have hcount : joints D l + off D b a ≤ k + 1 := by
    rw [← countP_cycleEdges ha hb, countP_eq_length_filter,
      ← toFinset_card_of_nodup ((nodup_cycleEdges hl ⟨a, b, ha, hb, hab⟩ h3).filter _)]
    refine (Finset.card_le_card fun e he => ?_).trans h
    simp only [mem_toFinset, mem_filter, Finset.mem_sdiff, ← hDe] at he ⊢
    simpa using he
  rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
  · exact hk.linked hD hDG hl (by omega) hmD
  · obtain ⟨l', h1, h2⟩ := exists_linked_turn hl ha hb hab h0
    exact h1.trans (hk.linked hD hDG (h1.isHamPath hl) (by omega) hmD)

/-- **Two Hamiltonian cycles that differ by at most three edges are linked**, in any graph. -/
theorem linked_of_card_sdiff_le_three [DecidableEq V] {l m : List V} (hl : IsHamPath G l)
    (hlj : EndsJoined G l) (hm : IsHamPath G m) (hmj : EndsJoined G m) (h3 : 3 ≤ l.length)
    (h : ((cycleEdges l).toFinset \ (cycleEdges m).toFinset).card ≤ 3) : Linked G l m :=
  loopsLinked_two.linked_of_card_sdiff_le hl hlj hm hmj h3 h

/-! ### Four edges are too many without crossings -/

namespace NearExample

/-- The 12-cycle with four chords. The chords join the last vertex of each of the four stretches
`0 1 2`, `3 4 5`, `6 7 8`, `9 10 11` to the first vertex of the stretch before it. -/
def adjB (a b : Fin 12) : Bool :=
  b == a + 1 || a == b + 1 ||
    ((a, b) ∈ [(2, 9), (5, 0), (8, 3), (11, 6), (9, 2), (0, 5), (3, 8), (6, 11)])

/-- The graph on 12 vertices. -/
def graph : SimpleGraph (Fin 12) where
  Adj a b := adjB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

/-- The paths linked to the 12-cycle, up to reading direction: six paths and their turns by three,
six and nine vertices. -/
def component : List (List (Fin 12)) :=
  (List.range 4).flatMap fun k =>
    ([[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 11, 10, 9, 8, 7],
      [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1], [1, 0, 11, 10, 9, 2, 3, 4, 5, 6, 7, 8],
      [1, 0, 11, 10, 9, 2, 3, 8, 7, 6, 5, 4], [1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]] :
      List (List (Fin 12))).map fun l => l.map (· + Fin.ofNat 12 (3 * k))

/-- The same with both reading directions. -/
def both : List (List (Fin 12)) := component ++ component.map List.reverse

theorem closed_both : ∀ l ∈ both, l.reverse ∈ both ∧ l.length = 12 ∧ ∀ j : Fin 12, 2 ≤ j.val →
    graph.Adj (l.getD 0 0) (l.getD j.val 0) → (l.take j.val).reverse ++ l.drop j.val ∈ both := by
  decide +kernel

theorem mem_both_of_linked {l m : List (Fin 12)} (h : Linked graph l m) (hl : l ∈ both) :
    m ∈ both := by
  induction h with
  | refl => exact hl
  | tail _ hm ih =>
    obtain ⟨h1, h2, h3⟩ := closed_both _ ih
    rcases hm with ⟨j, hj2, hj, hadj, rfl⟩ | rfl
    · refine h3 ⟨j, by omega⟩ hj2 ?_
      rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ hj]
      exact hadj
    · exact h1

end NearExample

open NearExample in
/-- **Four edges are too many without crossings**: a graph on 12 vertices with two Hamiltonian
cycles that differ by four edges and are not linked by backbites. -/
theorem exists_not_linked_of_card_sdiff_eq_four :
    ∃ (G : SimpleGraph (Fin 12)) (l m : List (Fin 12)), IsHamPath G l ∧ EndsJoined G l ∧
      IsHamPath G m ∧ EndsJoined G m ∧
      ((cycleEdges l).toFinset \ (cycleEdges m).toFinset).card = 4 ∧ ¬Linked G l m :=
  ⟨graph, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2],
    ⟨by decide, by decide, by decide +kernel⟩, ⟨0, 11, rfl, rfl, by decide +kernel⟩,
    ⟨by decide, by decide, by decide +kernel⟩, ⟨9, 2, rfl, rfl, by decide +kernel⟩,
    by decide +kernel, fun h => absurd (mem_both_of_linked h (by decide +kernel))
      (by decide +kernel)⟩

end Backbite
