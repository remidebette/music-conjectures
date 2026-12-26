module

public import MusicConjectures.Paths.BackbiteRings
public import MusicConjectures.Paths.HamCycles
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Hamiltonian cycles that differ by few edges are linked

Are all Hamiltonian paths of a graph with the crossing property linked by backbites? By
`backbiteLinked_iff_endsJoined` it is enough to link any two Hamiltonian cycles. Here this is done
for two cycles that differ by few edges:

* `linked_of_card_sdiff_le_three`: **two Hamiltonian cycles that differ by at most three edges are
  linked**, in any graph.
* `CrossingProperty.linked_of_card_sdiff_le_four`: **four edges, when the graph has the crossing
  property**.
* `exists_not_linked_of_card_sdiff_eq_four`: without it four is too many: a graph on 12 vertices
  with two Hamiltonian cycles that differ by four edges and are not linked. So the first theorem is
  sharp, and the second one needs a hypothesis.
* `linked_of_common_backbite`: two cycles, each one backbite away from the same Hamiltonian path,
  are linked.

The general question, cycles that differ by any number of edges, stays open; nothing here proves
it.

**Method.** Fix one of the cycles, the *loop*, as a graph `D` (`IsLoop`). A **joint** of a path is
a step of it that is not an edge of `D` (`joints`). A path without joints is the loop with one edge
left out. `IsLoop.descent`: from a path with a joint, one or two backbites lower the number of
joints, unless each end of the path closes a ring (a stretch whose two extreme vertices are
neighbours in `D`) and the two rings are disjoint. Each ring has a joint inside, and there is one
where it stops, so such a path has at least three joints. With exactly three it is a path over two
rings (`Rings`, perhaps after one more backbite, `IsLoop.of_crossed`), and `Rings.linked` applies.
The results by joints are `IsLoop.linked_of_joints_le_two` and `IsLoop.linked_of_joints_le_three`;
the second one asks for crossings only on the paths linked to the given one.

Backbites on a path are L. Pósa's rotations: "Hamiltonian circuits in random graphs", Discrete
Math. 14 (1976) 359–364. The question: see `BackbiteRings`. The theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

variable {V : Type*} {G : SimpleGraph V}

/-! ### Joints -/

/-- `0` for an edge of `D`, else `1`. -/
noncomputable def off (D : SimpleGraph V) (a b : V) : ℕ :=
  open Classical in if D.Adj a b then 0 else 1

/-- The number of **joints** of a list: its steps that are not edges of `D`. -/
noncomputable def joints (D : SimpleGraph V) : List V → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => off D a b + joints D (b :: l)

variable {D : SimpleGraph V}

theorem off_eq_zero {a b : V} : off D a b = 0 ↔ D.Adj a b := by
  unfold off; split <;> simp_all

theorem off_eq_one {a b : V} (h : ¬D.Adj a b) : off D a b = 1 := by
  simp [off, h]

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

/-- A **loop** through all the vertices, as a graph: every vertex has exactly two neighbours, and
no set of vertices but the empty one and the whole is closed under them. -/
structure IsLoop (D : SimpleGraph V) : Prop where
  two : ∀ v, ∃ a b, a ≠ b ∧ ∀ w, D.Adj v w ↔ w = a ∨ w = b
  closed : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, ∀ w, D.Adj v w → w ∈ S) → ∀ v, v ∈ S

namespace IsLoop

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
  refine hD.closed {v | v ∈ X ++ [y]} ⟨y, by simp⟩ (fun v hv w hw => ?_) v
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

/-- **What a path that no move improves looks like.** Either backbites lead to a path with fewer
joints, or each end of the path closes a ring: a stretch at that end, with a joint inside, whose
two extreme vertices are neighbours in the loop, and the two rings are disjoint. -/
theorem descent (hD : IsLoop D) (hDG : D ≤ G) {l : List V} (hl : IsHamPath G l)
    (h0 : 0 < joints D l) :
    (∃ l', Linked G l l' ∧ joints D l' < joints D l) ∨
      ∃ X y B z Y s p q t, l = X ++ ([y] ++ (B ++ ([z] ++ Y))) ∧
        X.head? = some s ∧ X.getLast? = some p ∧ s ≠ p ∧ D.Adj s y ∧ D.Adj p y ∧
        Y.head? = some q ∧ Y.getLast? = some t ∧ q ≠ t ∧ D.Adj t z ∧ D.Adj z q ∧
        0 < joints D (X ++ [y]) ∧ 0 < joints D ([z] ++ Y) := by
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
  · refine Or.inl ⟨X.reverse ++ y :: R, hlX ▸ linked_front hs rfl (hDG hsy), ?_⟩
    rw [hlX, joints_append hp rfl, joints_append (a := s) (by simpa using hs) rfl, joints_reverse,
      off_eq_one hpy, off_eq_zero.mpr hsy]
    omega
  -- the backbite at the last one
  by_cases hzq : D.Adj z q
  swap
  · refine Or.inl ⟨(L ++ [z]) ++ Y.reverse, ?_, ?_⟩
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
    refine Or.inr ⟨X, y, B, z, Y, s, p, q, t, by simpa using hlX, hs, hp, hsp, hsy, hpy, hq, ht,
      htq.symm, htz, hzq, ?_, ?_⟩
    · by_contra h
      have hc := joints_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      have hn : (X ++ [y]).Nodup := by rw [hlX] at hnd; grind
      have := hD.mem_of_ring hc hn hs hp hsp hsy hpy z
      rw [hlX] at hnd
      grind
    · by_contra h
      have hc := joints_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      have hc' : (Y.reverse ++ [z]).IsChain D.Adj := by
        have := isChain_reverse.mpr (hc.imp fun _ _ hab => SimpleGraph.Adj.symm hab)
        simpa using this
      have hn : (Y.reverse ++ [z]).Nodup := by
        have : ([z] ++ Y).Nodup := by rw [hlX] at hnd; grind
        simpa using nodup_reverse.mpr this
      have := hD.mem_of_ring hc' hn ht' hq' htq htz hzq.symm y
      rw [hlX] at hnd
      grind
  · rcases A with _ | ⟨z', E⟩
    · simp at hA; exact (hyz hA.1.symm hA.2.symm).elim
    obtain ⟨rfl, rfl⟩ : z = z' ∧ Y = E ++ y :: R := by simpa using hA
    refine Or.inl ?_
    rcases eq_or_ne L [] with rfl | hL
    · -- the two ends are neighbours in the loop: turn round it to a joint
      obtain rfl : z = s := by simpa using hs
      obtain ⟨U, a, b, W, hUW, hU, hW, hab⟩ := exists_joint h0
      have hlt : (U ++ W).getLast? = some t := by
        rw [← hUW, hlY]; simp [getLast?_append, getLast?_cons] at ht ⊢; simp [ht]
      have hlh : (U ++ W).head? = some z := by rw [← hUW, hlY]; rfl
      have hWt : W.getLast? = some t := by
        obtain ⟨c, hc⟩ := exists_last (l := W) (by rintro rfl; simp at hW)
        rw [getLast?_append, hc] at hlt; rw [hc]; simpa using hlt
      have hUs : U.head? = some z := by
        obtain ⟨c, hc⟩ := exists_head (l := U) (by rintro rfl; simp at hU)
        rw [head?_append, hc] at hlh; rw [hc]; simpa using hlh
      refine ⟨W ++ U, ?_, ?_⟩
      · rw [hUW]; exact linked_rot (hUW ▸ hl) hlh hlt (hDG htz.symm)
      · rw [hUW, joints_append hU hW, joints_append hWt hUs, off_eq_one hab, off_eq_zero.mpr htz]
        omega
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

/-- The loop leaves a stretch of it at the last vertex, unless the stretch is everything. -/
theorem exists_exit (hD : IsLoop D) {X : List V} {y p : V} (hc : (X ++ [y]).IsChain D.Adj)
    (hnd : (X ++ [y]).Nodup) (hp : X.getLast? = some p) {v : V} (hv : v ∉ X ++ [y]) :
    ∃ w, w ∉ X ++ [y] ∧ D.Adj y w := by
  obtain ⟨w, hwp, hyw⟩ := hD.exists_other y p
  refine ⟨w, fun hw => ?_, hyw⟩
  have hwX : w ∈ X := by
    have := hyw.ne
    grind
  obtain ⟨A, B, rfl⟩ := append_of_mem hwX
  have hpy : D.Adj p y := (isChain_append.mp hc).2.2 p hp y (by simp)
  rcases eq_or_ne A [] with rfl | hA
  · exact hv (hD.mem_of_ring hc hnd (s := w) (by simp) hp hwp hyw.symm hpy v)
  · have hc' : (A ++ w :: (B ++ [y])).IsChain D.Adj := by simpa using hc
    have hnd' : (A ++ w :: (B ++ [y])).Nodup := by simpa using hnd
    rcases hD.mem_of_interior hc' hnd' hA (by simp) hyw.symm with h | h
    · have := mem_of_getLast? h
      grind
    · rcases B with _ | ⟨c, B⟩
      · simp at hp; exact hwp hp
      · obtain rfl : c = y := by simpa using h
        grind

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

/-- The last vertex of a stretch of the loop has one neighbour out of it. -/
theorem eq_of_exit (hD : IsLoop D) {T : List V} {c u v : V} (hc : T.IsChain D.Adj)
    (h2 : 2 ≤ T.length) (hl : T.getLast? = some c) (hu : u ∉ T) (hv : v ∉ T) (hcu : D.Adj c u)
    (hcv : D.Adj c v) : u = v := by
  rcases nil_or_snoc T with rfl | ⟨X, c', rfl⟩
  · simp at h2
  obtain rfl : c' = c := by simpa using hl
  obtain ⟨p, hp⟩ := exists_last (l := X) (by rintro rfl; simp at h2)
  have hpm := mem_of_getLast? hp
  have hpc : D.Adj p c' := (isChain_append.mp hc).2.2 p hp c' (by simp)
  by_contra huv
  rcases hD.eq_or_eq hcu hcv huv hpc.symm with rfl | rfl <;> grind

/-- Two stretches that together hold all the vertices: the loop goes from the last vertex of the
first to an end of the second. -/
theorem exit_cases (hD : IsLoop D) {S T : List V} {a c d : V} (hS : S.IsChain D.Adj)
    (hT : T.IsChain D.Adj) (hnd : (S ++ T).Nodup) (hmem : ∀ v, v ∈ S ++ T) (h2 : 2 ≤ S.length)
    (ha : S.getLast? = some a) (hd : T.head? = some d) (hc : T.getLast? = some c) :
    D.Adj a d ∨ D.Adj a c := by
  rcases nil_or_snoc S with rfl | ⟨X, a', rfl⟩
  · simp at h2
  obtain rfl : a' = a := by simpa using ha
  obtain ⟨p, hp⟩ := exists_last (l := X) (by rintro rfl; simp at h2)
  have hdm := mem_of_head? hd
  obtain ⟨w, hw, haw⟩ := hD.exists_exit hS (by grind) hp (v := d) (by grind)
  have hwT : w ∈ T := (mem_append.mp (hmem w)).resolve_left hw
  rcases hD.end_of_adj hT (by grind) hwT (v := a') (by grind) haw.symm with h | h
  · obtain rfl : d = w := by simpa [hd] using h
    exact Or.inl haw
  · obtain rfl : c = w := by simpa [hc] using h
    exact Or.inr haw

/-- The two rings of a path with three joints, once in the form `Rings`. -/
theorem of_rings (_ : IsLoop D) {S₁ S₂ T₁ T₂ : List V} {a b : V} (R : Rings G S₁ S₂ T₁ T₂)
    (hc : ∀ l, Linked G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse))) l → HasCrossing G l)
    (hS : (S₁ ++ S₂).IsChain D.Adj) (hT : (T₁ ++ T₂).IsChain D.Adj)
    (ha : (S₁ ++ S₂).getLast? = some a) (hb : (T₁ ++ T₂).getLast? = some b) (hab : D.Adj a b) :
    ∃ l', Linked G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse))) l' ∧ joints D l' = 0 := by
  refine ⟨_, R.linked hc, ?_⟩
  rw [joints_append ha (by simpa using hb), joints_reverse, joints_eq_zero.mpr hS,
    joints_eq_zero.mpr hT, off_eq_zero.mpr hab]

/-- How the loop joins two stretches cut in two each. -/
theorem ends_cases (hD : IsLoop D) {U₁ U₂ V₁ V₂ : List V} {a b c d : V}
    (hσ : (U₁ ++ U₂).IsChain D.Adj) (hτ : (V₂ ++ V₁).IsChain D.Adj) (hUne : U₁ ≠ [])
    (hU2ne : U₂ ≠ []) (hVne : V₁ ≠ []) (hV2ne : V₂ ≠ [])
    (hndστ : ((U₁ ++ U₂) ++ (V₂ ++ V₁)).Nodup) (hmστ : ∀ v, v ∈ (U₁ ++ U₂) ++ (V₂ ++ V₁))
    (hb : U₁.head? = some b) (ha : U₂.getLast? = some a) (hd : V₂.head? = some d)
    (hc₁ : V₁.getLast? = some c) :
    (D.Adj a d ∧ D.Adj b c) ∨ (D.Adj a c ∧ D.Adj b d) := by
  have hbσ : (U₁ ++ U₂).head? = some b := by simp [hb]
  have haσ : (U₁ ++ U₂).getLast? = some a := by simp [ha, getLast?_append]
  have hdτ : (V₂ ++ V₁).head? = some d := by simp [hd]
  have hcτ : (V₂ ++ V₁).getLast? = some c := by simp [hc₁, getLast?_append]
  have lσ : 2 ≤ (U₁ ++ U₂).length := by
    have := length_pos_iff.mpr hUne
    have := length_pos_iff.mpr hU2ne
    simp; omega
  have lτ : 2 ≤ (V₂ ++ V₁).length := by
    have := length_pos_iff.mpr hVne
    have := length_pos_iff.mpr hV2ne
    simp; omega
  have hac := hD.exit_cases hσ hτ hndστ hmστ lσ haσ hdτ hcτ
  have hbc := hD.exit_cases (S := (U₁ ++ U₂).reverse) (a := b)
    (isChain_reverse.mpr (hσ.imp fun _ _ hab => SimpleGraph.Adj.symm hab)) hτ
    ((((reverse_perm (U₁ ++ U₂)).append_right _).nodup_iff).mpr hndστ)
    (fun v => (((reverse_perm (U₁ ++ U₂)).append_right _).mem_iff).mpr (hmστ v))
    (by rw [length_reverse]; exact lσ) (by rw [getLast?_reverse, hbσ]) hdτ hcτ
  have ham := mem_of_getLast? ha
  have hbm := mem_of_head? hb
  have hne : a ≠ b := by rintro rfl; grind
  have haτ : a ∉ V₂ ++ V₁ := by grind
  have hbτ : b ∉ V₂ ++ V₁ := by grind
  have hncc : ¬(D.Adj a c ∧ D.Adj b c) := fun h =>
    hne (hD.eq_of_exit hτ lτ hcτ haτ hbτ h.1.symm h.2.symm)
  have hndd : ¬(D.Adj a d ∧ D.Adj b d) := fun h =>
    hne (hD.eq_of_exit (T := (V₂ ++ V₁).reverse)
      (isChain_reverse.mpr (hτ.imp fun _ _ hab => SimpleGraph.Adj.symm hab))
      (by rw [length_reverse]; exact lτ)
      (by rw [getLast?_reverse, hdτ]) (mt mem_reverse.mp haτ)
      (mt mem_reverse.mp hbτ) h.1.symm h.2.symm)
  tauto

/-- The two rings the other way round: one backbite turns the first one. -/
theorem of_crossed (hD : IsLoop D) (hDG : D ≤ G) {U₂ A V₁ V₂ : List V} {a b c d s y z : V}
    (hl : IsHamPath G (U₂ ++ ((A ++ [y]) ++ (V₁ ++ V₂))))
    (hc : ∀ l, Linked G (U₂ ++ ((A ++ [y]) ++ (V₁ ++ V₂))) l → HasCrossing G l)
    (hA : A ≠ []) (hs₂ : U₂.head? = some s) (ha : U₂.getLast? = some a) (hAb : A.head? = some b)
    (hsy : D.Adj s y) (hU₂ : U₂.IsChain D.Adj) (hU₁ : (A ++ [y]).IsChain D.Adj)
    (hτr : (V₁.reverse ++ V₂.reverse).IsChain D.Adj) (hz₁ : V₁.head? = some z)
    (hcr : (V₁.reverse ++ V₂.reverse).head? = some c)
    (hdr : (V₁.reverse ++ V₂.reverse).getLast? = some d) (gab : G.Adj a b) (gyz : G.Adj y z)
    (gcd : G.Adj c d) (hac : D.Adj a c) (hbd : D.Adj b d) :
    ∃ l', Linked G (U₂ ++ ((A ++ [y]) ++ (V₁ ++ V₂))) l' ∧ joints D l' = 0 := by
  obtain ⟨a₁, ha₁⟩ := exists_last hA
  have hG : ∀ {m : List V}, m.IsChain D.Adj → m.IsChain G.Adj := fun h => h.imp fun _ _ h => hDG h
  have s1 : Linked G (U₂ ++ ((A ++ [y]) ++ (V₁ ++ V₂)))
      (A.reverse ++ ((U₂.reverse ++ [y]) ++ (V₁ ++ V₂))) := by
    simpa using linked_front (G := G) (U := U₂ ++ A) (W := [y] ++ (V₁ ++ V₂)) (u := s)
      (w := y) (by simp [hs₂]) rfl (hDG hsy)
  have hσ' : ((U₂.reverse ++ [y]) ++ A.reverse).IsChain D.Adj := by
    have hy₂ : (U₂.reverse ++ [y]).IsChain D.Adj := isChain_append.mpr
      ⟨isChain_reverse.mpr (hU₂.imp fun _ _ hab => SimpleGraph.Adj.symm hab), by simp, by
        rintro u hu v hv
        obtain rfl : s = u := by simpa [hs₂] using hu
        obtain rfl : y = v := by simpa using hv
        exact hsy⟩
    have hA₂ : (A.reverse).IsChain D.Adj := isChain_reverse.mpr
      ((isChain_append.mp hU₁).1.imp fun _ _ hab => SimpleGraph.Adj.symm hab)
    refine isChain_append.mpr ⟨hy₂, hA₂, ?_⟩
    rintro u hu v hv
    obtain rfl : y = u := by simpa [getLast?_append] using hu
    obtain rfl : a₁ = v := by simpa [ha₁] using hv
    exact ((isChain_append.mp hU₁).2.2 a₁ ha₁ y (by simp)).symm
  have hh : ((U₂.reverse ++ [y]) ++ A.reverse).head? = some a := by simp [ha]
  have ht' : ((U₂.reverse ++ [y]) ++ A.reverse).getLast? = some b := by
    rw [getLast?_append]; simp [hAb]
  have R : Rings G (U₂.reverse ++ [y]) A.reverse V₁.reverse V₂.reverse :=
    ⟨by simpa using s1.isHamPath hl, hG hσ', hG hτr, ⟨a, b, hh, ht', gab⟩,
      ⟨c, d, hcr, hdr, gcd⟩, ⟨a, c, hh, hcr, hDG hac⟩, ⟨b, d, ht', hdr, hDG hbd⟩,
      ⟨y, z, by simp [getLast?_append], by simp [hz₁], gyz⟩⟩
  obtain ⟨m, hm, hm0⟩ := hD.of_rings R (fun l h => hc l (s1.trans (by simpa using h))) hσ' hτr
    ht' hdr hbd
  exact ⟨m, s1.trans (by simpa using hm), hm0⟩

/-- **At most three joints.** -/
theorem exists_linked (hD : IsLoop D) (hDG : D ≤ G) {l : List V} (hl : IsHamPath G l)
    (hj : joints D l ≤ 3)
    (hc : joints D l ≤ 2 ∨ ∀ l', Linked G l l' → HasCrossing G l') :
    ∃ l', Linked G l l' ∧ joints D l' = 0 := by
  induction hn : joints D l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
  · exact ⟨l, Relation.ReflTransGen.refl, h0⟩
  have lower : (∃ l', Linked G l l' ∧ joints D l' < joints D l) →
      ∃ l', Linked G l l' ∧ joints D l' = 0 := by
    rintro ⟨l', h, hlt⟩
    obtain ⟨m, hm, hm0⟩ := ih _ hlt (h.isHamPath hl) (by omega) (Or.inl (by omega)) rfl
    exact ⟨m, h.trans hm, hm0⟩
  rcases hD.descent hDG hl h0 with h | ⟨X, y, B, z, Y, s, p, q, t, rfl, hs, hp, hsp, hsy, hpy, hq,
    ht, hqt, htz, hzq, hjX, hjY⟩
  · exact lower h
  have hnd := hl.1
  have hsX := mem_of_head? hs
  have hpX := mem_of_getLast? hp
  have hqY := mem_of_head? hq
  have htY := mem_of_getLast? ht
  have hy' : ∀ w, D.Adj y w → w = s ∨ w = p := fun w => hD.eq_or_eq hsy.symm hpy.symm hsp
  have hz' : ∀ w, D.Adj z w → w = q ∨ w = t := fun w => hD.eq_or_eq hzq htz.symm hqt
  have e : X ++ ([y] ++ (B ++ ([z] ++ Y))) = (X ++ [y]) ++ (B ++ ([z] ++ Y)) := by simp
  rcases eq_or_ne B [] with rfl | hB
  swap
  · -- something between the rings: at least four joints
    exfalso
    obtain ⟨b, hb⟩ := exists_head hB
    obtain ⟨b', hb'⟩ := exists_last hB
    have hbm := mem_of_head? hb
    have hbm' := mem_of_getLast? hb'
    have h1 : ¬D.Adj y b := fun h => by rcases hy' b h with rfl | rfl <;> grind
    have h2 : ¬D.Adj b' z := fun h => by rcases hz' b' h.symm with rfl | rfl <;> grind
    rw [e, joints_append (a := y) (b := b) (by simp) (by simp [hb]),
      joints_append (a := b') (b := z) hb' (by simp), off_eq_one h1, off_eq_one h2] at hj
    omega
  have h1 : ¬D.Adj y z := fun h => by rcases hy' z h with rfl | rfl <;> grind
  have e2 : joints D (X ++ ([y] ++ ([] ++ ([z] ++ Y)))) =
      joints D (X ++ [y]) + 1 + joints D ([z] ++ Y) := by
    rw [e, nil_append, joints_append (a := y) (b := z) (by simp) (by simp), off_eq_one h1]
  replace hc := hc.resolve_left (by omega)
  -- the joint of each ring
  obtain ⟨U₂, a, b, U₁, hU, ha, hb, hab⟩ := exists_joint hjX
  obtain ⟨V₁, c, d, V₂, hV, hc₁, hd, hcd⟩ := exists_joint hjY
  have hjU := joints_append (D := D) ha hb
  have hjV := joints_append (D := D) hc₁ hd
  rw [← hU, off_eq_one hab] at hjU
  rw [← hV, off_eq_one hcd] at hjV
  have hU₂ : U₂.IsChain D.Adj := joints_eq_zero.mp (by omega)
  have hU₁ : U₁.IsChain D.Adj := joints_eq_zero.mp (by omega)
  have hV₁ : V₁.IsChain D.Adj := joints_eq_zero.mp (by omega)
  have hV₂ : V₂.IsChain D.Adj := joints_eq_zero.mp (by omega)
  have hUne : U₁ ≠ [] := by rintro rfl; simp at hb
  have hU2ne : U₂ ≠ [] := by rintro rfl; simp at ha
  have hVne : V₁ ≠ [] := by rintro rfl; simp at hc₁
  have hV2ne : V₂ ≠ [] := by rintro rfl; simp at hd
  have hy₁ : U₁.getLast? = some y := by
    obtain ⟨u, hu⟩ := exists_last hUne
    have := congrArg List.getLast? hU
    rw [getLast?_append, getLast?_append, hu] at this
    rw [hu]; simpa using this.symm
  have hs₂ : U₂.head? = some s := by
    obtain ⟨u, hu⟩ := exists_head hU2ne
    have := congrArg List.head? hU
    rw [head?_append, head?_append, hs, hu] at this
    rw [hu]; simpa using this.symm
  have hz₁ : V₁.head? = some z := by
    obtain ⟨u, hu⟩ := exists_head hVne
    have := congrArg List.head? hV
    rw [head?_append, head?_append, hu] at this
    rw [hu]; simpa using this.symm
  have ht₂ : V₂.getLast? = some t := by
    obtain ⟨u, hu⟩ := exists_last hV2ne
    have := congrArg List.getLast? hV
    rw [getLast?_append, getLast?_append, ht, hu] at this
    rw [hu]; simpa using this.symm
  have eP : X ++ ([y] ++ ([] ++ ([z] ++ Y))) = U₂ ++ (U₁ ++ (V₁ ++ V₂)) := by
    rw [← hV, ← append_assoc U₂, ← hU]; simp
  rw [eP] at hl hnd hc lower e2 ⊢
  have hσ : (U₁ ++ U₂).IsChain D.Adj := isChain_append.mpr ⟨hU₁, hU₂, by
    rintro u hu v hv
    obtain rfl : y = u := by simpa [hy₁] using hu
    obtain rfl : s = v := by simpa [hs₂] using hv
    exact hsy.symm⟩
  have hτ : (V₂ ++ V₁).IsChain D.Adj := isChain_append.mpr ⟨hV₂, hV₁, by
    rintro u hu v hv
    obtain rfl : t = u := by simpa [ht₂] using hu
    obtain rfl : z = v := by simpa [hz₁] using hv
    exact htz⟩
  have hbσ : (U₁ ++ U₂).head? = some b := by simp [hb]
  have haσ : (U₁ ++ U₂).getLast? = some a := by simp [ha, getLast?_append]
  have hdτ : (V₂ ++ V₁).head? = some d := by simp [hd]
  have hcτ : (V₂ ++ V₁).getLast? = some c := by simp [hc₁, getLast?_append]
  have hpm : (U₂ ++ (U₁ ++ (V₁ ++ V₂))).Perm ((U₁ ++ U₂) ++ (V₂ ++ V₁)) := by
    rw [← append_assoc]
    exact perm_append_comm.append perm_append_comm
  -- the edges of the path
  have hch := hl.2.2
  have gab : G.Adj a b := (isChain_append.mp hch).2.2 a ha b (by simp [hb])
  have gyz : G.Adj y z :=
    (isChain_append.mp (isChain_append.mp hch).2.1).2.2 y hy₁ z (by simp [hz₁])
  have gcd : G.Adj c d :=
    (isChain_append.mp (isChain_append.mp (isChain_append.mp hch).2.1).2.1).2.2 c hc₁ d hd
  have hτr : (V₁.reverse ++ V₂.reverse).IsChain D.Adj := by
    have := isChain_reverse.mpr (hτ.imp fun _ _ hab => SimpleGraph.Adj.symm hab)
    simpa using this
  have hG : ∀ {m : List V}, m.IsChain D.Adj → m.IsChain G.Adj := fun h => h.imp fun _ _ h => hDG h
  have hcr : (V₁.reverse ++ V₂.reverse).head? = some c := by simp [hc₁]
  have hdr : (V₁.reverse ++ V₂.reverse).getLast? = some d := by simp [hd, getLast?_append]
  have cases := hD.ends_cases hσ hτ hUne hU2ne hVne hV2ne (hpm.nodup_iff.mp hnd)
    (fun v => hpm.mem_iff.mp (hl.2.1 v)) hb ha hd hc₁
  rcases cases with ⟨had, hbc'⟩ | ⟨hac', hbd⟩
  · -- the loop is `U₁ U₂ V₂ V₁`
    have R : Rings G U₁ U₂ V₁.reverse V₂.reverse :=
      ⟨by simpa using hl, hG hσ, hG hτr, ⟨b, a, hbσ, haσ, gab.symm⟩, ⟨c, d, hcr, hdr, gcd⟩,
        ⟨b, c, hbσ, hcr, hDG hbc'⟩, ⟨a, d, haσ, hdr, hDG had⟩, ⟨y, z, hy₁, by simp [hz₁], gyz⟩⟩
    simpa using hD.of_rings R (by simpa using hc) hσ hτr haσ hdr had
  · -- the loop is `U₁ U₂ V₁ V₂`: one backbite leads to a better path or to the first case
    rcases nil_or_snoc U₁ with rfl | ⟨A, y', rfl⟩
    · exact absurd rfl hUne
    obtain rfl : y' = y := by simpa using hy₁
    rcases eq_or_ne A [] with rfl | hA
    · refine lower ⟨U₂.reverse ++ ([y'] ++ (V₁ ++ V₂)), ?_, ?_⟩
      · simpa using linked_front (G := G) (U := U₂) (W := [y'] ++ (V₁ ++ V₂)) hs₂ rfl (hDG hsy)
      · rw [joints_append (a := s) (b := y') (by simpa using hs₂) rfl,
          joints_append (a := y') (b := z) rfl (by simp [hz₁]), joints_append hc₁ hd,
          joints_reverse, off_eq_zero.mpr hsy, off_eq_one h1, off_eq_one hcd, e2]
        simp only [joints]
        omega
    · have hAb : A.head? = some b := by
        obtain ⟨u, hu⟩ := exists_head hA
        rw [head?_append, hu] at hb; rw [hu]; simpa using hb
      exact hD.of_crossed hDG hl hc hA hs₂ ha hAb hsy hU₂ hU₁ hτr hz₁ hcr hdr gab gyz gcd hac' hbd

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
    (hm : IsHamPath D m) (hj : EndsJoined D m) : Linked G m l := by
  have up : ∀ {k : List V}, IsHamPath D k → IsHamPath G k := fun h =>
    ⟨h.1, h.2.1, h.2.2.imp fun _ _ h => hDG h⟩
  have hjG : EndsJoined G m := let ⟨a, b, ha, hb, h⟩ := hj; ⟨a, b, ha, hb, hDG h⟩
  have hlen : ∀ {k : List V}, IsHamPath D k → k.length = l.length := fun {k} hk =>
    ((perm_ext_iff_of_nodup hk.1 hl.1).mpr fun v => by simp [hk.2.1 v, hl.2.1 v]).length_eq
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · obtain ⟨a, -⟩ := hj
    exact absurd (hl.2.1 a) (by simp)
  · obtain ⟨a, b, -, -, h⟩ := hj
    have ha := hl.2.1 a
    have hb := hl.2.1 b
    have := h.ne
    grind
  · -- turn `m` so that it starts at `x`
    obtain ⟨A, B, hAB⟩ := append_of_mem (hm.2.1 x)
    have hrot : m ~r x :: (B ++ A) := ⟨A.length, by rw [hAB]; simp⟩
    obtain ⟨k, hk⟩ := hrot
    have h2 : 2 ≤ m.length := by rw [hlen hm]; simp
    obtain ⟨hm', p, q, hp, hq, hpq⟩ := hk ▸ hm.rotate hj h2 k
    obtain rfl : x = p := by simpa using hp
    generalize B ++ A = M at *
    rcases M with _ | ⟨y', M⟩
    · have := hlen hm'; simp at this
    have hxy : D.Adj x y := (isChain_cons_cons.mp hl.2.2).1
    have hxy' : D.Adj x y' := (isChain_cons_cons.mp hm'.2.2).1
    by_cases hyy : y' = y
    · subst hyy
      have := hD.eq_of_chains hm'.2.2 hl.2.2 hm'.1 hl.1 (by simpa using hlen hm')
      rw [← this]
      exact linked_of_isRotated (up hm) hjG ⟨k, hk⟩
    · -- the other way round
      have hqy : q = y := by
        by_contra hqy
        have hyq' : y' ≠ q := by
          rintro rfl
          -- then the loop would have two vertices
          obtain ⟨a, b, hab, h⟩ := hD.two x
          have hM : M = [] := by
            rcases nil_or_snoc M with h | ⟨M', c, rfl⟩
            · exact h
            · obtain rfl : c = y' := by simpa [getLast?_cons] using hq
              have := hm'.1
              grind
          subst hM
          have := hm'.2.1 y
          have := hxy.ne
          grind
        rcases hD.eq_or_eq hxy' hpq hyq' hxy with h | h
        · exact hyy h.symm
        · exact hqy h.symm
      subst hqy
      obtain ⟨M', hM'⟩ : ∃ M', y' :: M = M' ++ [q] := by
        rcases nil_or_snoc (y' :: M) with h | ⟨M', c, h⟩
        · simp at h
        · obtain rfl : c = q := by rw [h] at hq; simpa [getLast?_cons] using hq
          exact ⟨M', h⟩
      have hr : (x :: (y' :: M)) ~r (x :: q :: M'.reverse).reverse :=
        ⟨1, by rw [hM']; simp⟩
      have hc : (x :: q :: M'.reverse).IsChain D.Adj := by
        have h1 := isChain_reverse.mpr (hm'.2.2.imp fun _ _ h => SimpleGraph.Adj.symm h)
        rw [hM'] at h1
        have h1' : (q :: (M'.reverse ++ [x])).IsChain D.Adj := by simpa using h1
        have h2 : ((q :: M'.reverse) ++ [x]).IsChain D.Adj := h1'
        exact isChain_cons_cons.mpr ⟨hxy, (isChain_append.mp h2).1⟩
      have hn : (x :: q :: M'.reverse).Nodup := by
        have := hm'.1
        rw [hM'] at this
        grind
      have hL : (x :: q :: M'.reverse).length = (x :: q :: l).length := by
        have := hlen hm'
        rw [hM'] at this
        simpa using this
      have := hD.eq_of_chains hc hl.2.2 hn hl.1 (by simpa using hL)
      rw [← this]
      exact linked_of_isRotated_reverse (up hm) hjG (IsRotated.trans ⟨k, hk⟩ hr)

/-- **Theorem A**: a Hamiltonian path with at most two joints relative to a loop is linked to the
paths of the loop. No hypothesis on the graph. -/
theorem linked_of_joints_le_two (hD : IsLoop D) (hDG : D ≤ G) {l m : List V}
    (hl : IsHamPath G l) (hj : joints D l ≤ 2) (hm : IsHamPath D m) (hmj : EndsJoined D m) :
    Linked G l m := by
  obtain ⟨l', h, h0⟩ := hD.exists_linked hDG hl (by omega) (Or.inl hj)
  have hl' := h.isHamPath hl
  have := hD.linked_of_isHamPath hDG ⟨hl'.1, hl'.2.1, joints_eq_zero.mp h0⟩ hm hmj
  exact h.trans (this.symm ⟨hm.1, hm.2.1, hm.2.2.imp fun _ _ h => hDG h⟩)

/-- **Theorem B**: with three joints it is enough that every path linked to it has a crossing. -/
theorem linked_of_joints_le_three (hD : IsLoop D) (hDG : D ≤ G) {l m : List V}
    (hl : IsHamPath G l) (hj : joints D l ≤ 3) (hc : ∀ l', Linked G l l' → HasCrossing G l')
    (hm : IsHamPath D m) (hmj : EndsJoined D m) : Linked G l m := by
  obtain ⟨l', h, h0⟩ := hD.exists_linked hDG hl hj (Or.inr hc)
  have hl' := h.isHamPath hl
  have := hD.linked_of_isHamPath hDG ⟨hl'.1, hl'.2.1, joints_eq_zero.mp h0⟩ hm hmj
  exact h.trans (this.symm ⟨hm.1, hm.2.1, hm.2.2.imp fun _ _ h => hDG h⟩)

end IsLoop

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
    (h3 : 3 ≤ m.length) : ∃ D : SimpleGraph V, D ≤ G ∧ IsLoop D ∧
      (∀ e, e ∈ D.edgeSet ↔ e ∈ cycleEdges m) ∧ IsHamPath D m ∧ EndsJoined D m := by
  obtain ⟨u, p, hp, hpe⟩ := mem_hamCycles_iff.mp ⟨m, hm, hj, h3, rfl⟩
  have hadj : ∀ e, e ∈ p.toSubgraph.spanningCoe.edgeSet ↔ e ∈ cycleEdges m := by
    intro e
    rw [← mem_toFinset, ← hpe, mem_toFinset]
    induction e using Sym2.ind with | _ a b => ?_
    rw [mem_edgeSet, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hj
  have h0 := countP_cycleEdges (D := p.toSubgraph.spanningCoe) ha hb
  rw [countP_eq_zero.mpr fun e he => by simpa using (hadj e).mpr he] at h0
  have hch : m.IsChain p.toSubgraph.spanningCoe.Adj := joints_eq_zero.mp (by omega)
  have hba : p.toSubgraph.spanningCoe.Adj b a := off_eq_zero.mp (by omega)
  refine ⟨p.toSubgraph.spanningCoe, p.toSubgraph.spanningCoe_le, ⟨fun v => ?_, ?_⟩, hadj,
    ⟨hm.1, hm.2.1, hch⟩, ⟨a, b, ha, hb, hba.symm⟩⟩
  · have hv : v ∈ p.support := hp.mem_support v
    obtain ⟨x, y, hxy, h⟩ := Set.ncard_eq_two.mp (hp.isCycle.ncard_neighborSet_toSubgraph_eq_two hv)
    refine ⟨x, y, hxy, fun w => ?_⟩
    have := Set.ext_iff.mp h w
    simpa using this
  · rintro S ⟨v, hv⟩ hS w
    have go : ∀ (B : List V) (v : V), v ∈ S → (v :: B).IsChain p.toSubgraph.spanningCoe.Adj →
        ∀ w ∈ B, w ∈ S := by
      intro B
      induction B with
      | nil => simp
      | cons c B ih =>
        intro v hv h w hw
        have hc := hS v hv c (isChain_cons_cons.mp h).1
        rcases mem_cons.mp hw with rfl | hw
        · exact hc
        · exact ih c hc (isChain_cons_cons.mp h).2 w hw
    obtain ⟨A, B, hAB⟩ := append_of_mem (hm.2.1 v)
    have h2 := hm.2.1 w
    rw [hAB] at hch h2
    have h1 : (v :: A.reverse).IsChain p.toSubgraph.spanningCoe.Adj := by
      have hA : ((A ++ [v]) ++ B).IsChain p.toSubgraph.spanningCoe.Adj := by simpa using hch
      have := isChain_reverse.mpr (hA.left_of_append.imp
        fun _ _ h => SimpleGraph.Adj.symm h)
      rwa [reverse_append, reverse_singleton, singleton_append] at this
    rcases mem_append.mp h2 with h | h
    · exact go _ v hv h1 w (by simpa using h)
    · rcases mem_cons.mp h with rfl | h
      · exact hv
      · exact go _ v hv hch.right_of_append w h

/-- A Hamiltonian cycle with `k + 1` edges out of a loop is linked to a path with at most `k`
joints: leave out one of these edges. -/
theorem exists_linked_joints_le [DecidableEq V] {l : List V} {F : Finset (Sym2 V)} {k : ℕ}
    (hl : IsHamPath G l) (hj : EndsJoined G l) (h3 : 3 ≤ l.length)
    (hD : ∀ e, e ∈ D.edgeSet ↔ e ∈ F) (h : ((cycleEdges l).toFinset \ F).card ≤ k + 1) :
    ∃ l', Linked G l l' ∧ joints D l' ≤ k := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hj
  have hcount : joints D l + off D b a ≤ k + 1 := by
    rw [← countP_cycleEdges ha hb, countP_eq_length_filter,
      ← toFinset_card_of_nodup ((nodup_cycleEdges hl ⟨a, b, ha, hb, hab⟩ h3).filter _)]
    refine (Finset.card_le_card fun e he => ?_).trans h
    simp only [mem_toFinset, mem_filter, Finset.mem_sdiff, ← hD] at he ⊢
    simpa using he
  by_cases hba : D.Adj b a
  · rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
    · exact ⟨l, Relation.ReflTransGen.refl, by omega⟩
    obtain ⟨U, c, d, W, rfl, hU, hW, hcd⟩ := exists_joint h0
    obtain ⟨b', hb'⟩ := exists_last (l := W) (by rintro rfl; simp at hW)
    obtain ⟨a', ha'⟩ := exists_head (l := U) (by rintro rfl; simp at hU)
    obtain rfl : b' = b := by simpa [getLast?_append, hb'] using hb
    obtain rfl : a' = a := by simpa [head?_append, ha'] using ha
    refine ⟨W ++ U, linked_rot hl ha hb hab, ?_⟩
    rw [joints_append hU hW, off_eq_one hcd] at hcount
    rw [joints_append hb' ha', off_eq_zero.mpr hba]
    omega
  · rw [off_eq_one hba] at hcount
    exact ⟨l, Relation.ReflTransGen.refl, by omega⟩

/-- **Two Hamiltonian cycles that differ by at most three edges are linked**, in any graph. -/
theorem linked_of_card_sdiff_le_three [DecidableEq V] {l m : List V} (hl : IsHamPath G l)
    (hlj : EndsJoined G l) (hm : IsHamPath G m) (hmj : EndsJoined G m) (h3 : 3 ≤ l.length)
    (h : ((cycleEdges l).toFinset \ (cycleEdges m).toFinset).card ≤ 3) : Linked G l m := by
  have hlen : m.length = l.length :=
    ((perm_ext_iff_of_nodup hm.1 hl.1).mpr fun v => by simp [hm.2.1 v, hl.2.1 v]).length_eq
  obtain ⟨D, hDG, hD, hDe, hmD, hmjD⟩ := exists_isLoop hm hmj (by omega)
  obtain ⟨l', h1, h2⟩ := exists_linked_joints_le (k := 2) hl hlj h3 (by simpa using hDe) h
  exact h1.trans (hD.linked_of_joints_le_two hDG (h1.isHamPath hl) h2 hmD hmjD)

/-- **On a graph with the crossing property, two Hamiltonian cycles that differ by at most four
edges are linked.** -/
theorem CrossingProperty.linked_of_card_sdiff_le_four [DecidableEq V] (hG : CrossingProperty G)
    {l m : List V} (hl : IsHamPath G l) (hlj : EndsJoined G l) (hm : IsHamPath G m)
    (hmj : EndsJoined G m) (h3 : 3 ≤ l.length)
    (h : ((cycleEdges l).toFinset \ (cycleEdges m).toFinset).card ≤ 4) : Linked G l m := by
  have hlen : m.length = l.length :=
    ((perm_ext_iff_of_nodup hm.1 hl.1).mpr fun v => by simp [hm.2.1 v, hl.2.1 v]).length_eq
  obtain ⟨D, hDG, hD, hDe, hmD, hmjD⟩ := exists_isLoop hm hmj (by omega)
  obtain ⟨l', h1, h2⟩ := exists_linked_joints_le (k := 3) hl hlj h3 (by simpa using hDe) h
  have hl' := h1.isHamPath hl
  exact h1.trans (hD.linked_of_joints_le_three hDG hl' h2 (fun _ h => hG _ (h.isHamPath hl')) hmD
    hmjD)

/-- **One step between two cycles**: when one backbite takes a Hamiltonian path `w` to a path `c`
of a Hamiltonian cycle and another takes it to a path `c'` of a second one, every path of the
first cycle is linked to every path of the second, whichever way they are read. -/
theorem linked_of_common_backbite {w c c' l l' : List V} (hw : IsHamPath G w)
    (hc : BackbiteAt G w c) (hcj : EndsJoined G c) (hc' : BackbiteAt G w c')
    (hcj' : EndsJoined G c') (hl : c ~r l ∨ c ~r l.reverse) (hl' : c' ~r l' ∨ c' ~r l'.reverse) :
    Linked G l l' := by
  have h1 : Linked G w c := .single (Or.inl hc)
  have h2 : Linked G w c' := .single (Or.inl hc')
  have h3 : Linked G w l := h1.trans (hl.elim (linked_of_isRotated (h1.isHamPath hw) hcj)
    (linked_of_isRotated_reverse (h1.isHamPath hw) hcj))
  have h4 : Linked G w l' := h2.trans (hl'.elim (linked_of_isRotated (h2.isHamPath hw) hcj')
    (linked_of_isRotated_reverse (h2.isHamPath hw) hcj'))
  exact (h3.symm hw).trans h4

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
