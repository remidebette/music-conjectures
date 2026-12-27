module

public import MusicConjectures.Paths.BackbiteSpread

/-!
# Kazazi's conjecture: backbites and degree conditions

**On a graph where any two vertices that are not joined have degrees adding up to at least the
number of vertices, backbites link all Hamiltonian paths** (`backbiteLinked_of_ore`). So they do
when every vertex has at least half as many neighbours as there are vertices, which is A. Kazazi's
Conjecture 7.8 (`kazaziConjecture`, the statement `KazaziConjecture` of `Backbite`). The 12 notes on
hexagonal pads are a case (`backbiteLinked_hexNotes`): any row of the 12 notes that moves by thirds,
fourths and fifths becomes any other by keeping the beginning and reversing the ending, again and
again.

**Why.** Take away one edge at a time, from the complete graph down.

* `CrossingProperty.backbiteLinked_of_shadows`: let `G` have the crossing property and `J` be a
  graph with the same vertices and more edges whose Hamiltonian paths are all linked. If each
  Hamiltonian path of `J` has a *shadow*, a Hamiltonian path of `G` with at most two steps out of
  it, the Hamiltonian paths of `G` are all linked. Indeed the shadows of two neighbouring paths of
  `J` differ by at most `2 + 1 + 2 = 5` steps, and five are never too many
  (`CrossingProperty.linked_of_joints_steps_le_five`).
* `HasCrossing.exists_shadow`: when `J` is `G` with the edge `u v` added, a path of `J` with a
  crossing in `J` has a shadow: the crossing closes it into a cycle, which is opened at `u v`.
* `CrossingProperty.backbiteLinked_of_edge`: so, **between two graphs with the crossing property
  that differ by one edge**, if backbites link the paths of the larger, they link those of
  the smaller.

Ore's condition gives the crossing property (`crossingProperty_of_ore`) and is kept when edges are
added. On the complete graph every place of a path is a crossing (`backbiteLinked_top`).

**Beyond Ore's condition.** Whether the crossing property alone links all Hamiltonian paths is open.

* `CrossingProperty.backbiteLinked_of_full`: it is enough to know it for the *full* graphs
  (`CrossingFull`), those that lose the property whenever an edge is added. They are few on small
  numbers of vertices (`scripts/backbite_chain.cpp`).
* `CrossingProperty.backbiteLinked_of_sup_edge`: the larger graph need not have the crossing
  property when the degrees of `u` and `v` in `G` add up to at least the number of vertices
  (`exists_shadow`): the closure step holds under the crossing property.

## Sources

The conjecture is Conjecture 7.8, p. 9, of A. Kazazi, "Connectivity of the reconfiguration graph of
Hamiltonian paths", arXiv:2610.05068 (2026). The induction on the missing edges and the shadows
(there "exits") are those of Estereg, `kazazi-backbite-conjecture/proof/PROOF.md`, sections 2 to 4,
in https://github.com/Estereg/math-results, which reports a proof of both statements; there the step
between neighbouring paths is 3304 cases found by computer, which use crossings between other
vertices than the ends of a path. Ours: that step from the crossing property alone, by the tables of
`BackbiteJoints`, and the Lean proofs.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G J D : SimpleGraph V}

/-! ### The steps of a path as a set -/

/-- The steps of a list, as edges. -/
def stepList (l : List V) : List (Sym2 V) :=
  (l.zip l.tail).map fun p => s(p.1, p.2)

theorem stepList_cons_cons (a b : V) (l : List V) :
    stepList (a :: b :: l) = s(a, b) :: stepList (b :: l) := rfl

theorem length_stepList (l : List V) : (stepList l).length = l.length - 1 := by
  simp [stepList]

theorem mem_of_mem_stepList {a b : V} : ∀ {l : List V}, s(a, b) ∈ stepList l → a ∈ l ∧ b ∈ l
  | [], h => by simp [stepList] at h
  | [_], h => by simp [stepList] at h
  | c :: d :: l, h => by
    rw [stepList_cons_cons, mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have := mem_of_mem_stepList h
      exact ⟨mem_cons_of_mem _ this.1, mem_cons_of_mem _ this.2⟩

theorem nodup_stepList : ∀ {l : List V}, l.Nodup → (stepList l).Nodup
  | [], _ => by simp [stepList]
  | [_], _ => by simp [stepList]
  | a :: b :: l, h => by
    rw [stepList_cons_cons, nodup_cons]
    exact ⟨fun h' => (nodup_cons.mp h).1 (mem_of_mem_stepList h').1,
      nodup_stepList (nodup_cons.mp h).2⟩

theorem mem_stepList_iff {a b : V} : ∀ {l : List V},
    s(a, b) ∈ stepList l ↔ [a, b] <:+: l ∨ [b, a] <:+: l
  | [] => by simp [stepList]
  | [c] => by
    have : ∀ x y : V, ¬[x, y] <:+: [c] := fun x y h => by simpa using h.length_le
    simp [stepList, this]
  | c :: d :: l => by
    rw [stepList_cons_cons, mem_cons, mem_stepList_iff, infix_cons_iff (l₂ := d :: l),
      infix_cons_iff (l₂ := d :: l)]
    simp only [cons_prefix_cons, nil_prefix, and_true, Sym2.eq_iff]
    tauto

theorem mem_edgeSet_steps {l : List V} (hl : l.Nodup) (e : Sym2 V) :
    e ∈ (steps l).edgeSet ↔ e ∈ stepList l := by
  induction e using Sym2.ind with | _ a b => ?_
  rw [mem_edgeSet, mem_stepList_iff, steps, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp ?_
  rintro (h | h) rfl <;> simpa using h.sublist.nodup hl

open Classical in
/-- The joints of a path are its steps that are not edges of `D`. -/
theorem joints_eq_countP : ∀ l : List V,
    joints D l = (stepList l).countP fun e => e ∉ D.edgeSet
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [stepList_cons_cons, countP_cons, joints, joints_eq_countP (b :: l)]
    by_cases h : D.Adj a b <;> simp [off, h, add_comm]

open Classical in
/-- The steps of `l` that are not steps of `m`, counted in the sets of steps. -/
theorem joints_steps_eq_card {l m : List V} (hl : l.Nodup) (hm : m.Nodup) :
    joints (steps m) l = ((stepList l).toFinset \ (stepList m).toFinset).card := by
  rw [joints_eq_countP, countP_eq_length_filter,
    ← toFinset_card_of_nodup ((nodup_stepList hl).filter _)]
  congr 1
  ext e
  simp [mem_edgeSet_steps hm]

/-- Two Hamiltonian paths have as many steps out of each other. -/
theorem joints_steps_comm {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m) :
    joints (steps m) l = joints (steps l) m := by
  classical
  rw [joints_steps_eq_card hl.1 hm.1, joints_steps_eq_card hm.1 hl.1]
  refine Finset.card_sdiff_comm ?_
  rw [toFinset_card_of_nodup (nodup_stepList hl.1), toFinset_card_of_nodup (nodup_stepList hm.1),
    length_stepList, length_stepList, hl.length_eq hm]

/-- The steps out of a path add up along a chain of paths. -/
theorem joints_steps_triangle {l m k : List V} (hl : l.Nodup) (hm : m.Nodup) (hk : k.Nodup) :
    joints (steps k) l ≤ joints (steps m) l + joints (steps k) m := by
  classical
  rw [joints_steps_eq_card hl hk, joints_steps_eq_card hl hm, joints_steps_eq_card hm hk]
  refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_union, Finset.mem_sdiff] at he ⊢
  tauto

/-- A move changes at most one step. -/
theorem joints_steps_move {l l' : List V} (hl : IsHamPath G l) (h : Move G l l') :
    joints (steps l) l' ≤ 1 := by
  rcases h with ⟨j, -, -, -, rfl⟩ | rfl
  · have h1 := (joints_append_bounds (D := steps l) (l.take j).reverse (l.drop j)).2
    rw [joints_reverse, joints_steps_of_infix hl.1 (take_prefix j l).isInfix,
      joints_steps_of_infix hl.1 (drop_suffix j l).isInfix] at h1
    exact h1
  · rw [joints_reverse, joints_steps_of_infix hl.1 (infix_refl l)]
    omega

/-! ### From one graph to a smaller one -/

/-- **From a graph to a smaller one, by shadows.** Let `G` have the crossing property, and let all
Hamiltonian paths of `J` be linked in `J`. If every Hamiltonian path of `J` has a Hamiltonian path
of `G` with at most two steps out of it, all Hamiltonian paths of `G` are linked in `G`. -/
theorem CrossingProperty.backbiteLinked_of_shadows (hG : CrossingProperty G) (hGJ : G ≤ J)
    (hJ : BackbiteLinked J)
    (h : ∀ P, IsHamPath J P → ∃ Q, IsHamPath G Q ∧ joints (steps P) Q ≤ 2) :
    BackbiteLinked G := by
  intro l m hl hm
  have up : ∀ {l}, IsHamPath G l → IsHamPath J l := fun h =>
    ⟨h.1, h.2.1, h.2.2.imp fun _ _ hab => hGJ hab⟩
  have key : ∀ P, Linked J l P → ∀ Q, IsHamPath G Q → joints (steps P) Q ≤ 2 → Linked G l Q := by
    intro P hP
    induction hP with
    | refl => exact fun Q hQ h2 =>
        (hG.linked_of_joints_steps_le_five hQ hl (by omega)).symm hQ
    | @tail P P' hP hmove ih =>
      intro Q' hQ' h2'
      have hPJ := Linked.isHamPath hP (up hl)
      have hPJ' := hPJ.move hmove
      obtain ⟨Q, hQ, h2⟩ := h P hPJ
      have h1 := joints_steps_move hPJ hmove
      have h3 := joints_steps_comm (up hQ) hPJ
      have h4 := joints_steps_triangle hQ'.1 hPJ'.1 hPJ.1
      have h5 := joints_steps_triangle hQ'.1 hPJ.1 hQ.1
      exact (ih Q hQ h2).trans
        ((hG.linked_of_joints_steps_le_five hQ' hQ (by omega)).symm hQ')
  exact key m (hJ l m (up hl) (up hm)) m hm
    (by rw [joints_steps_of_infix hm.1 (infix_refl m)]; omega)

/-! ### One edge added -/

/-- Let `J` have no edges but those of `G` and `u v`. When a path of `J` takes the step `u v`
between its parts `U` and `W`, the steps of `U` and of `W` are edges of `G`. -/
theorem isChain_of_split {u v a b : V} (hJ : ∀ a b, J.Adj a b → G.Adj a b ∨ s(a, b) = s(u, v))
    {U W : List V} (hnd : (U ++ W).Nodup) (hc : (U ++ W).IsChain J.Adj)
    (ha : U.getLast? = some a) (hb : W.head? = some b) (he : s(a, b) = s(u, v)) :
    U.IsChain G.Adj ∧ W.IsChain G.Adj := by
  replace hc := isChain_append.mp hc
  replace hnd := nodup_append.mp hnd
  have haU := mem_of_getLast? ha
  have hbW := mem_of_head? hb
  constructor
  · refine isChain_iff_forall_rel_of_append_cons_cons.mpr ?_
    rintro x y U₁ U₂ rfl
    refine (hJ x y (isChain_iff_forall_rel_of_append_cons_cons.mp hc.1 rfl)).resolve_right ?_
    intro h
    have hb' : b ∈ U₁ ++ x :: y :: U₂ := by
      rcases Sym2.eq_iff.mp (h.trans he.symm) with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> simp
    exact hnd.2.2 b hb' b hbW rfl
  · refine isChain_iff_forall_rel_of_append_cons_cons.mpr ?_
    rintro x y W₁ W₂ rfl
    refine (hJ x y (isChain_iff_forall_rel_of_append_cons_cons.mp hc.2.1 rfl)).resolve_right ?_
    intro h
    have ha' : a ∈ W₁ ++ x :: y :: W₂ := by
      rcases Sym2.eq_iff.mp (h.trans he.symm) with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp
    exact hnd.2.2 a haU a ha' rfl

/-- A list without repeats that starts and ends at the same vertex has no other. -/
theorem eq_singleton_of_nodup {a : V} {l : List V} (hl : l.Nodup) (h : l.head? = some a)
    (h' : l.getLast? = some a) : l = [a] := by
  match l, h with
  | [_], rfl => rfl
  | _ :: b :: l, rfl =>
    rw [getLast?_cons_cons] at h'
    exact absurd (mem_of_getLast? h') (nodup_cons.mp hl).1

/-- **A shadow, by a crossing.** Let `J` have no edges but those of `G` and `u v`, and let `P` be a
Hamiltonian path of `J`, of three vertices or more, with a crossing in `J`. Then some Hamiltonian
path of `G` has at most two steps out of `P`: the crossing closes `P` into a cycle, which is opened
at `u v`. -/
theorem HasCrossing.exists_shadow {u v : V}
    (hJ : ∀ a b, J.Adj a b → G.Adj a b ∨ s(a, b) = s(u, v)) {P : List V} (hP : IsHamPath J P)
    (h3 : 3 ≤ P.length) (hx : HasCrossing J P) :
    ∃ Q, IsHamPath G Q ∧ joints (steps P) Q ≤ 2 := by
  obtain ⟨X, Y, rfl, hXY⟩ := hx.exists_cut
  have hL := hXY.linked.1.isHamPath hP
  obtain ⟨p, q, hp, hq, hpq⟩ := hXY.linked.2
  have h1 := (joints_append_bounds (D := steps (X ++ Y)) X.reverse Y).2
  rw [joints_reverse, joints_steps_of_infix hP.1 (prefix_append X Y).isInfix,
    joints_steps_of_infix hP.1 (suffix_append X Y).isInfix] at h1
  have hlen : (X.reverse ++ Y).length = (X ++ Y).length := by simp
  generalize X.reverse ++ Y = L at *
  rcases Nat.eq_zero_or_pos (joints G L) with h0 | h0
  · exact ⟨L, ⟨hL.1, hL.2.1, joints_eq_zero.mp h0⟩, by omega⟩
  obtain ⟨U, a, b, W, rfl, ha, hb, hab⟩ := exists_joint h0
  have he : s(a, b) = s(u, v) :=
    (hJ a b ((isChain_append.mp hL.2.2).2.2 a ha b hb)).resolve_left hab
  obtain ⟨hU, hW⟩ := isChain_of_split hJ hL.1 hL.2.2 ha hb he
  have hUp : U.head? = some p := by
    cases U with
    | nil => simp at ha
    | cons c U => simpa using hp
  have hWq : W.getLast? = some q := by
    obtain ⟨W, c, rfl⟩ := (eq_nil_or_concat W).resolve_left (by rintro rfl; simp at hb)
    simpa [← append_assoc] using hq
  have hnd := nodup_append.mp hL.1
  have hperm : W ++ U ~ U ++ W := perm_append_comm
  refine ⟨W ++ U, ⟨hperm.nodup_iff.mpr hL.1, fun v => hperm.mem_iff.mpr (hL.2.1 v),
    isChain_append.mpr ⟨hW, hU, fun q' hq' p' hp' => ?_⟩⟩, ?_⟩
  · obtain rfl : q = q' := by simpa [hWq] using hq'
    obtain rfl : p = p' := by simpa [hUp] using hp'
    refine ((hJ p q hpq).resolve_right fun h => ?_).symm
    -- otherwise the path has only two vertices
    rcases Sym2.eq_iff.mp (h.trans he.symm) with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · have e1 := eq_singleton_of_nodup hnd.1 hUp ha
      have e2 := eq_singleton_of_nodup hnd.2.1 hb hWq
      rw [e1, e2] at hlen
      simp at hlen h3
      omega
    · exact hnd.2.2 p (mem_of_head? hUp) p (mem_of_head? hb) rfl
  · have h4 := (joints_append_bounds (D := steps (X ++ Y)) U W).1
    have h5 := (joints_append_bounds (D := steps (X ++ Y)) W U).2
    omega

/-- **One edge at a time.** If `G`, and `G` with the edge `u v` added, both have the crossing
property, and backbites link all Hamiltonian paths of the larger graph, they link all those of
`G`. -/
theorem CrossingProperty.backbiteLinked_of_edge {u v : V} (hG : CrossingProperty G)
    (hJ : CrossingProperty (G ⊔ edge u v)) (h : BackbiteLinked (G ⊔ edge u v)) :
    BackbiteLinked G := by
  intro l m hl hm
  rcases Nat.lt_or_ge l.length 3 with h3 | h3
  · exact linked_of_length_le_two hl hm (by omega)
  have hl' : IsHamPath (G ⊔ edge u v) l :=
    ⟨hl.1, hl.2.1, hl.2.2.imp fun _ _ hab => Or.inl hab⟩
  refine hG.backbiteLinked_of_shadows le_sup_left h (fun P hP => ?_) l m hl hm
  refine (hJ P hP).exists_shadow (u := u) (v := v) (fun a b hab => ?_) hP
    (by rw [hP.length_eq hl']; exact h3)
  rw [sup_adj, edge_adj] at hab
  rcases hab with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact Or.inl h
  · exact Or.inr rfl
  · exact Or.inr Sym2.eq_swap

/-- The graph `G` with an edge added between two distinct vertices that are not joined is larger. -/
theorem lt_sup_edge {u v : V} (huv : u ≠ v) (hn : ¬G.Adj u v) : G < G ⊔ edge u v :=
  lt_of_le_not_ge le_sup_left fun hle =>
    hn (hle (Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)))

/-- `G` is **full** for the crossing property: it has the property, and loses it whenever an edge is
added between two distinct vertices that are not joined. -/
def CrossingFull (G : SimpleGraph V) : Prop :=
  CrossingProperty G ∧ ∀ u v, u ≠ v → ¬G.Adj u v → ¬CrossingProperty (G ⊔ edge u v)

/-- **Only the full graphs matter.** On a finite set of vertices, if backbites link all Hamiltonian
paths of every full graph that contains `G`, and `G` has the crossing property, they link all those
of `G`. -/
theorem CrossingProperty.backbiteLinked_of_full [Finite V] (hG : CrossingProperty G)
    (h : ∀ F : SimpleGraph V, G ≤ F → CrossingFull F → BackbiteLinked F) : BackbiteLinked G := by
  induction G using WellFoundedGT.induction with | _ G ih => ?_
  by_cases hF : CrossingFull G
  · exact h G le_rfl hF
  simp only [CrossingFull, hG, true_and, not_forall, not_not] at hF
  obtain ⟨u, v, huv, hn, hJ⟩ := hF
  exact hG.backbiteLinked_of_edge hJ
    (ih _ (lt_sup_edge huv hn) hJ fun F hF => h F (le_sup_left.trans hF))

/-! ### One edge added, by degrees -/

section Degrees

variable [Fintype V] [DecidableRel G.Adj]

/-- **The crossing count on any listing** of the vertices, each once: consecutive vertices need not
be joined. When the degrees of the first and the last vertex add up to at least the number of
vertices, there is a crossing (the count of Bondy and Chvátal,
`KnownResults/Combinatorics/Graph/OreCrossing.lean`, which does not use the steps of the path). -/
theorem hasCrossing_of_nodup {l : List V} (hnd : l.Nodup) (hmem : ∀ v, v ∈ l) (h0 : 0 < l.length)
    (hdeg : Fintype.card V ≤ G.degree l[0] + G.degree (l[l.length - 1]'(by omega))) :
    HasCrossing G l := by
  classical
  have hcard : Fintype.card V = l.length := by
    rw [← toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1; ext v; simp [hmem v]
  let A : Finset (Fin (l.length - 1)) := {i | G.Adj l[0] (l[i.1 + 1]'(by omega))}
  let B : Finset (Fin (l.length - 1)) :=
    {i | G.Adj (l[l.length - 1]'(by omega)) (l[i.1]'(by omega))}
  have hA : G.degree l[0] ≤ A.card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i => l[i.1 + 1]'(by omega)) fun w hw => ?_
    replace hw : G.Adj l[0] w := by simpa using hw
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (hmem w)
    obtain _ | j := j
    · simp at hw
    · exact ⟨⟨j, by omega⟩, by simpa [A] using hw, rfl⟩
  have hB : G.degree (l[l.length - 1]'(by omega)) ≤ B.card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i => l[i.1]'(by omega)) fun w hw => ?_
    replace hw : G.Adj (l[l.length - 1]'(by omega)) w := by simpa using hw
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (hmem w)
    have : j ≠ l.length - 1 := by rintro rfl; simp at hw
    exact ⟨⟨j, by omega⟩, by simpa [B] using hw, rfl⟩
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ A) (Finset.subset_univ B)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_inter, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i.1, by omega, hi.1, hi.2⟩

/-- **A shadow.** Let `J` have no edges but those of `G` and `u v`, and let the degrees of `u` and
`v` in `G` add up to at least the number of vertices. Then every Hamiltonian path of `J` has a
Hamiltonian path of `G` with at most two steps out of it. -/
theorem exists_shadow {u v : V} (hJ : ∀ a b, J.Adj a b → G.Adj a b ∨ s(a, b) = s(u, v))
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) {P : List V} (hP : IsHamPath J P) :
    ∃ Q, IsHamPath G Q ∧ joints (steps P) Q ≤ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (joints G P) with h0 | h0
  · exact ⟨P, ⟨hP.1, hP.2.1, joints_eq_zero.mp h0⟩, by
      rw [joints_steps_of_infix hP.1 (infix_refl P)]; omega⟩
  obtain ⟨U, a, b, W, rfl, ha, hb, hab⟩ := exists_joint h0
  have hc := isChain_append.mp hP.2.2
  have hbW := mem_of_head? hb
  have he : s(a, b) = s(u, v) := (hJ a b (hc.2.2 a ha b hb)).resolve_left hab
  have hd : Fintype.card V ≤ G.degree b + G.degree a := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨hU, hW⟩ := isChain_of_split hJ hP.1 hP.2.2 ha hb he
  have hUi : U <:+: U ++ W := (prefix_append U W).isInfix
  have hWi : W <:+: U ++ W := (suffix_append U W).isInfix
  -- a crossing of the listing `W ++ U`, whose ends are `b` and `a`
  have hperm : W ++ U ~ U ++ W := perm_append_comm
  have hlen : 0 < (W ++ U).length := length_pos_of_mem (mem_append_left U hbW)
  have e0 : (W ++ U)[0] = b := by
    have : (W ++ U).head? = some b := by simp [head?_append, hb]
    rw [head?_eq_getElem?, getElem?_eq_getElem hlen] at this
    simpa using this
  have e1 : (W ++ U)[(W ++ U).length - 1]'(by omega) = a := by
    have : (W ++ U).getLast? = some a := by simp [getLast?_append, ha]
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)] at this
    simpa using this
  obtain ⟨X, Y, e, hXY⟩ := (hasCrossing_of_nodup (G := G) (hperm.nodup_iff.mpr hP.1)
    (fun v => hperm.mem_iff.mpr (hP.2.1 v)) hlen (by rw [e0, e1]; exact hd)).exists_cut
  obtain ⟨x, x', y, y', hx, hx', hy, hy', hxy, hyx⟩ := hXY
  have hx0 : x = b := by
    have : (X ++ Y).head? = some x := by simp [head?_append, hx]
    rw [← e, head?_append, hb] at this
    simpa using this.symm
  have hy0 : y' = a := by
    have : (X ++ Y).getLast? = some y' := by simp [getLast?_append, hy']
    rw [← e, getLast?_append, ha] at this
    simpa using this.symm
  subst hx0 hy0
  have rev : ∀ {l : List V}, l.IsChain G.Adj → l.reverse.IsChain G.Adj := fun h =>
    isChain_reverse.mpr (h.imp fun _ _ h => h.symm)
  -- when the crossing is between `W` and `U`
  have whole : ∀ z, U.head? = some z → G.Adj x z →
      ∃ Q, IsHamPath G Q ∧ joints (steps (U ++ W)) Q ≤ 2 := by
    intro z hz hxz
    have hp : U.reverse ++ W ~ U ++ W := (reverse_perm U).append_right W
    refine ⟨U.reverse ++ W, ⟨hp.nodup_iff.mpr hP.1, fun v => hp.mem_iff.mpr (hP.2.1 v),
      isChain_append.mpr ⟨rev hU, hW, fun p hp q hq => ?_⟩⟩, ?_⟩
    · obtain rfl : z = p := by simpa [hz] using hp
      obtain rfl : x = q := by simpa [hb] using hq
      exact hxz.symm
    · have := (joints_append_bounds (D := steps (U ++ W)) U.reverse W).2
      rw [joints_reverse, joints_steps_of_infix hP.1 hUi, joints_steps_of_infix hP.1 hWi] at this
      omega
  rcases append_eq_append_iff.mp e with ⟨C, rfl, rfl⟩ | ⟨C, rfl, rfl⟩
  · -- the crossing cuts `U` in `C` and `Y`
    rcases eq_or_ne C [] with rfl | hC
    · exact whole y (by simpa using hy) hxy
    have hCx : C.getLast? = some x' := by
      obtain ⟨z, hz⟩ := exists_last hC
      simpa [getLast?_append, hz] using hx'
    have hcU := isChain_append.mp hU
    have hp : C ++ Y.reverse ++ W ~ C ++ Y ++ W :=
      ((reverse_perm Y).append_left C).append_right W
    refine ⟨C ++ Y.reverse ++ W,
      ⟨hp.nodup_iff.mpr hP.1, fun v => hp.mem_iff.mpr (hP.2.1 v), ?_⟩, ?_⟩
    · refine isChain_append.mpr ⟨isChain_append.mpr ⟨hcU.1, rev hcU.2.1, ?_⟩, hW, ?_⟩
      · intro p hp q hq
        obtain rfl : x' = p := by simpa [hCx] using hp
        obtain rfl : y' = q := by simpa [hy'] using hq
        exact hyx.symm
      · intro p hp q hq
        obtain rfl : y = p := by simpa [getLast?_append, hy] using hp
        obtain rfl : x = q := by simpa [hb] using hq
        exact hxy.symm
    · have h1 := (joints_append_bounds (D := steps (C ++ Y ++ W)) (C ++ Y.reverse) W).2
      have h2 := (joints_append_bounds (D := steps (C ++ Y ++ W)) C Y.reverse).2
      rw [joints_reverse, joints_steps_of_infix hP.1 ((prefix_append C Y).isInfix.trans hUi),
        joints_steps_of_infix hP.1 ((suffix_append C Y).isInfix.trans hUi)] at h2
      rw [joints_steps_of_infix hP.1 hWi] at h1
      omega
  · -- the crossing cuts `W` in `X` and `C`
    rcases eq_or_ne C [] with rfl | hC
    · exact whole y (by simpa using hy) hxy
    have hCy : C.head? = some y := by
      obtain ⟨z, hz⟩ := exists_head hC
      simpa [head?_append, hz] using hy
    have hcW := isChain_append.mp hW
    have hp : U ++ (X.reverse ++ C) ~ U ++ (X ++ C) :=
      ((reverse_perm X).append_right C).append_left U
    refine ⟨U ++ (X.reverse ++ C),
      ⟨hp.nodup_iff.mpr hP.1, fun v => hp.mem_iff.mpr (hP.2.1 v), ?_⟩, ?_⟩
    · refine isChain_append.mpr ⟨hU, isChain_append.mpr ⟨rev hcW.1, hcW.2.1, ?_⟩, ?_⟩
      · intro p hp q hq
        obtain rfl : x = p := by simpa [hx] using hp
        obtain rfl : y = q := by simpa [hCy] using hq
        exact hxy
      · intro p hp q hq
        obtain rfl : y' = p := by simpa [ha] using hp
        obtain rfl : x' = q := by simpa [head?_append, hx'] using hq
        exact hyx
    · have h1 := (joints_append_bounds (D := steps (U ++ (X ++ C))) U (X.reverse ++ C)).2
      have h2 := (joints_append_bounds (D := steps (U ++ (X ++ C))) X.reverse C).2
      rw [joints_reverse, joints_steps_of_infix hP.1 ((prefix_append X C).isInfix.trans hWi),
        joints_steps_of_infix hP.1 ((suffix_append X C).isInfix.trans hWi)] at h2
      rw [joints_steps_of_infix hP.1 hUi] at h1
      omega

/-- **The closure step under the crossing property.** Let `G` have the crossing property, and let
the degrees of `u` and `v` add up to at least the number of vertices. If backbites link all
Hamiltonian paths of `G` with the edge `u v` added, they link all those of `G`. -/
theorem CrossingProperty.backbiteLinked_of_sup_edge (hG : CrossingProperty G) {u v : V}
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) (h : BackbiteLinked (G ⊔ edge u v)) :
    BackbiteLinked G := by
  refine hG.backbiteLinked_of_shadows le_sup_left h fun P hP =>
    exists_shadow (fun a b hab => ?_) hdeg hP
  rw [sup_adj, edge_adj] at hab
  rcases hab with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact Or.inl h
  · exact Or.inr rfl
  · exact Or.inr Sym2.eq_swap

end Degrees

/-! ### The degree conditions -/

/-- Backbites link all Hamiltonian paths of the complete graph. -/
theorem backbiteLinked_top : BackbiteLinked (⊤ : SimpleGraph V) := by
  intro l m hl hm
  rcases Nat.lt_or_ge l.length 3 with h3 | h3
  · exact linked_of_length_le_two hl hm (by omega)
  refine backbiteLinked_of_far_crossings (fun k hk => ?_) l m hl hm
  have hlen := hk.length_eq hl
  have hne : ∀ i j (hi : i < k.length) (hj : j < k.length), i ≠ j → k[i] ≠ k[j] :=
    fun i j hi hj hij h => hij ((hk.1.getElem_inj_iff).mp h)
  exact ⟨0, k.length - 2, by omega, by omega, by omega,
    ⟨hne _ _ _ _ (by omega), hne _ _ _ _ (by omega)⟩,
    hne _ _ _ _ (by omega), hne _ _ _ _ (by omega)⟩

/-- **Ore's condition is enough**: when the degrees of any two distinct vertices that are not joined
add up to at least the number of vertices, backbites link all Hamiltonian paths. -/
theorem backbiteLinked_of_ore [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ u v, u ≠ v → ¬G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    BackbiteLinked G := by
  classical
  suffices key : ∀ G : SimpleGraph V,
      (∀ u v, u ≠ v → ¬G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) →
      BackbiteLinked G from key G fun u v huv hn => by convert h u v huv hn
  intro G
  induction G using WellFoundedGT.induction with | _ G ih => ?_
  intro hG
  by_cases htop : G = ⊤
  · exact htop ▸ backbiteLinked_top
  obtain ⟨u, v, huv, hn⟩ : ∃ u v, u ≠ v ∧ ¬G.Adj u v := by
    by_contra hc
    push Not at hc
    exact htop (eq_top_iff.mpr fun u v h => hc u v h)
  have : Nontrivial V := ⟨u, v, huv⟩
  have hJ : ∀ a b, a ≠ b → ¬(G ⊔ edge u v).Adj a b →
      Fintype.card V ≤ (G ⊔ edge u v).degree a + (G ⊔ edge u v).degree b := fun a b hab hnab =>
    (hG a b hab fun h => hnab (Or.inl h)).trans
      (Nat.add_le_add (by convert degree_le_of_le (le_sup_left (a := G) (b := edge u v)))
        (by convert degree_le_of_le (le_sup_left (a := G) (b := edge u v))))
  exact (crossingProperty_of_ore hG).backbiteLinked_of_edge (crossingProperty_of_ore hJ)
    (ih _ (lt_sup_edge huv hn) fun a b hab hn => by convert hJ a b hab hn)

/-- **Kazazi's Conjecture 7.8** (arXiv:2610.05068, p. 9): when every vertex has at least half as
many neighbours as there are vertices, backbites link all Hamiltonian paths. -/
theorem kazaziConjecture : KazaziConjecture := fun _ _ G _ h =>
  backbiteLinked_of_ore G fun u v _ _ => by have := h u; have := h v; omega

/-- **On the 12 notes of the hexagonal pads, backbites link all Hamiltonian paths**: each note has
six neighbours, half of 12. `BackbiteHex` proves the same by going through the paths. -/
theorem backbiteLinked_hexNotes : BackbiteLinked HexTours.hexNotes :=
  kazaziConjecture _ _ fun x => by rw [degree_hexNotes x, ZMod.card]

end Backbite
