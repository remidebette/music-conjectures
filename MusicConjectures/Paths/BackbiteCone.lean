module

public import MusicConjectures.Paths.BackbiteNear

/-!
# Backbites when one vertex is joined to all the others

A **centre** of a graph is a vertex `a` joined to all the others. The Hamiltonian cycles of the
graph are then the Hamiltonian paths of what is left without `a`, closed through `a`, and a backbite
of such a path is a backbite of the cycle opened next to `a`. So when the graph has the crossing
property, and backbites link the paths without the centre, they link those of the whole graph
(`CrossingProperty.backbiteLinked_of_centre`).

The crossing property is asked of the whole graph: it does not always pass to it from the graph
without the centre. For a **wheel**, a loop of any length and its centre, it holds
(`IsLoop.crossingProperty_wheel`), so backbites link all the Hamiltonian paths of a wheel of any
size (`IsLoop.backbiteLinked_wheel`).

Backbites and the question whether they link all paths: A. Kazazi, "Connectivity of the
reconfiguration graph of Hamiltonian paths", arXiv:2610.05068 (2026). The two theorems here
are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a : V}

/-- A cut that is a crossing gives a crossing. -/
theorem IsCrossing.hasCrossing {X Y : List V} (h : IsCrossing G X Y) : HasCrossing G (X ++ Y) := by
  obtain ⟨hX, hY⟩ := h.ne_nil
  obtain ⟨x, x', y, y', hx, hx', hy, hy', hxy, hyx⟩ := h
  have h1 := length_pos_iff.mpr hX
  have h2 := length_pos_iff.mpr hY
  rw [head?_eq_getElem?, getElem?_eq_some_iff] at hx hy
  rw [getLast?_eq_getElem?, getElem?_eq_some_iff] at hx' hy'
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  obtain ⟨_, rfl⟩ := hx'
  obtain ⟨_, rfl⟩ := hy'
  refine ⟨X.length - 1, by simp; omega, ?_, ?_⟩
  · simpa [getElem_append, h1, show X.length - 1 + 1 = X.length by omega] using hxy
  · simpa [getElem_append, h1, show ¬ X.length + Y.length - 1 < X.length by omega,
      show X.length + Y.length - 1 - X.length = Y.length - 1 by omega] using hyx

/-- A chain of vertices other than `a`, seen without `a`. -/
theorem exists_lift {Z : List V} (hZ : a ∉ Z) (h1 : Z.IsChain G.Adj) (h2 : Z.Nodup) :
    ∃ Z' : List {v // v ≠ a}, Z = Z'.map Subtype.val ∧
      Z'.IsChain (G.induce {v | v ≠ a}).Adj ∧ Z'.Nodup := by
  have hne : ∀ v ∈ Z, v ≠ a := by rintro v hv rfl; exact hZ hv
  refine ⟨Z.attachWith _ hne, by simp, ?_, Nodup.of_map Subtype.val (by simpa using h2)⟩
  rw [← attachWith_map_subtype_val hne] at h1
  exact (isChain_map Subtype.val).mp h1

/-- A path without the centre, continued to it, is a path of the whole graph. -/
theorem isHamPath_centre (ha : ∀ v, v ≠ a → G.Adj a v) {L : List {v // v ≠ a}}
    (hL : IsHamPath (G.induce {v | v ≠ a}) L) : IsHamPath G (L.map Subtype.val ++ [a]) := by
  refine ⟨?_, fun v => ?_, ?_⟩
  · rw [nodup_append']
    refine ⟨hL.1.map Subtype.val_injective, by simp, ?_⟩
    simp
  · by_cases h : v = a
    · simp [h]
    · exact mem_append_left _ (mem_map.mpr ⟨⟨v, h⟩, hL.2.1 _, rfl⟩)
  · refine isChain_append.mpr
      ⟨isChain_map_of_isChain Subtype.val (fun _ _ h => h) hL.2.2, by simp, ?_⟩
    intro x hx y hy
    obtain rfl : a = y := by simpa using hy
    obtain ⟨z, -, rfl⟩ := mem_map.mp (mem_of_getLast? hx)
    exact (ha _ z.2).symm

/-- A path of the whole graph that ends at the centre comes from a path without it. -/
theorem exists_isHamPath_centre {L : List V} (hL : IsHamPath G (L ++ [a])) :
    ∃ M : List {v // v ≠ a}, L = M.map Subtype.val ∧ IsHamPath (G.induce {v | v ≠ a}) M := by
  have hn := nodup_append'.mp hL.1
  obtain ⟨M, rfl, h1, h2⟩ :=
    exists_lift (a := a) (fun h => hn.2.2 h (by simp)) (isChain_append.mp hL.2.2).1 hn.1
  refine ⟨M, rfl, h2, fun v => ?_, h1⟩
  rcases mem_append.mp (hL.2.1 v.1) with h | h
  · exact (mem_map_of_injective Subtype.val_injective).mp h
  · exact absurd (mem_singleton.mp h) v.2

/-- The moves of a path without the centre are followed by the path continued to the centre. -/
theorem linked_centre (ha : ∀ v, v ≠ a → G.Adj a v) {L M : List {v // v ≠ a}}
    (hL : IsHamPath (G.induce {v | v ≠ a}) L) (h : Linked (G.induce {v | v ≠ a}) L M) :
    Linked G (L.map Subtype.val ++ [a]) (M.map Subtype.val ++ [a]) := by
  induction h with
  | refl => exact .refl
  | @tail M N hM hm ih =>
    refine ih.trans ?_
    have hM' := isHamPath_centre ha (Linked.isHamPath hM hL)
    rcases hm with ⟨j, hj2, hj, hadj, rfl⟩ | rfl
    · refine .single (Or.inl ⟨j, hj2, by simp; omega, ?_, ?_⟩)
      · simpa [getElem_append_left, hj, show 0 < M.length by omega] using hadj
      · rw [take_append_of_le_length (by simp; omega), drop_append_of_le_length (by simp; omega)]
        simp [map_take, map_drop]
    · rcases M with _ | ⟨x, M⟩
      · exact .refl
      have h1 := Linked.reverse (G := G) ((x :: M).map Subtype.val ++ [a])
      refine h1.trans ?_
      rw [reverse_append]
      refine (linked_rot (x := a) (y := x.1) (by simpa using h1.isHamPath hM') (by simp)
        (by simp [getLast?_cons]) (ha _ x.2)).trans ?_
      rw [map_reverse, reverse_singleton]
      exact .refl

/-- **A centre can be taken away.** Let `a` be joined to all the other vertices and `G` have the
crossing property. If backbites link all Hamiltonian paths of the graph without `a`, they link all
those of `G`. -/
theorem CrossingProperty.backbiteLinked_of_centre (hG : CrossingProperty G)
    (ha : ∀ v, v ≠ a → G.Adj a v) (h : BackbiteLinked (G.induce {v | v ≠ a})) :
    BackbiteLinked G := by
  refine (backbiteLinked_iff_endsJoined hG).mpr ?_
  have key : ∀ l, IsHamPath G l → EndsJoined G l → ∃ L : List {v // v ≠ a},
      IsHamPath (G.induce {v | v ≠ a}) L ∧ Linked G l (L.map Subtype.val ++ [a]) := by
    rintro l hl ⟨x, y, hx, hy, hxy⟩
    obtain ⟨U, W, rfl⟩ := append_of_mem (hl.2.1 a)
    have e : U ++ a :: W = (U ++ [a]) ++ W := by simp
    rw [e] at hl hx hy ⊢
    have h1 := linked_rot hl hx hy hxy
    rw [← append_assoc] at h1
    obtain ⟨L, h2, h3⟩ := exists_isHamPath_centre (h1.isHamPath hl)
    exact ⟨L, h3, h2 ▸ h1⟩
  intro l m hl hlj hm hmj
  obtain ⟨L, hL, h1⟩ := key l hl hlj
  obtain ⟨M, hM, h2⟩ := key m hm hmj
  exact (h1.trans (linked_centre ha hL (h L M hL hM))).trans (h2.symm hm)

/-- **Wheels have the crossing property**: a loop and a vertex joined to all of it. -/
theorem IsLoop.crossingProperty_wheel (hD : IsLoop (G.induce {v | v ≠ a}))
    (ha : ∀ v, v ≠ a → G.Adj a v) : CrossingProperty G := by
  intro l hl
  obtain ⟨X, Y, rfl⟩ := append_of_mem (hl.2.1 a)
  have hn := nodup_append'.mp hl.1
  have hYa := (nodup_cons.mp hn.2.1).1
  have hXa : a ∉ X := fun h => hn.2.2 h (by simp)
  have hc := isChain_append.mp hl.2.2
  obtain ⟨v₀⟩ := hD.connected.nonempty
  rcases eq_or_ne X [] with rfl | hX
  · have hY : Y ≠ [] := by
      rintro rfl
      exact v₀.2 (by simpa using hl.2.1 v₀.1)
    obtain ⟨t, ht⟩ := exists_last hY
    refine hasCrossing_of_endsJoined hl ⟨a, t, rfl, by simp [getLast?_cons, ht], ha t ?_⟩
    rintro rfl
    exact hYa (mem_of_getLast? ht)
  obtain ⟨s, hs⟩ := exists_head hX
  have hsa : s ≠ a := by rintro rfl; exact hXa (mem_of_head? hs)
  rcases eq_or_ne Y [] with rfl | hY
  · exact hasCrossing_of_endsJoined hl ⟨s, a, by simp [head?_append, hs], by simp, (ha s hsa).symm⟩
  obtain ⟨t, ht⟩ := exists_last hY
  obtain ⟨y, hy⟩ := exists_head hY
  have hta : t ≠ a := by rintro rfl; exact hYa (mem_of_getLast? ht)
  -- the two stretches, as lists of vertices of the loop
  obtain ⟨X', rfl, hX1, hX2⟩ := exists_lift hXa hc.1 hn.1
  obtain ⟨Y', rfl, hY1, hY2⟩ := exists_lift hYa (isChain_cons.mp hc.2.1).2 (nodup_cons.mp hn.2.1).2
  rw [head?_map, Option.map_eq_some_iff] at hs hy
  rw [getLast?_map, Option.map_eq_some_iff] at ht
  obtain ⟨s, hs, rfl⟩ := hs
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := ht
  have hdis : ∀ v ∈ X', v ∉ Y' := fun v h1 h2 =>
    hn.2.2 (mem_map_of_mem h1) (mem_cons_of_mem _ (mem_map_of_mem h2))
  have hall : ∀ v, v ∈ X' ∨ v ∈ Y' := fun v => by
    have := hl.2.1 v.1
    rcases mem_append.mp this with h | h
    · exact Or.inl ((mem_map_of_injective Subtype.val_injective).mp h)
    · exact Or.inr ((mem_map_of_injective Subtype.val_injective).mp
        ((mem_cons.mp h).resolve_left v.2))
  -- the loop leaves the first stretch at its first vertex, and enters the second at one of its ends
  obtain ⟨w, hw, hsw⟩ := hD.exists_next (T := X'.reverse) (y := s) (v := y)
    (isChain_reverse.mpr (hX1.imp fun _ _ h => h.symm)) (nodup_reverse.mpr hX2)
    (by rwa [getLast?_reverse]) (by
      rw [mem_reverse]
      exact fun h => hdis _ h (mem_of_head? hy))
  rw [mem_reverse] at hw
  have hsX := mem_of_head? hs
  rcases hD.end_of_adj hY1 hY2 ((hall w).resolve_left hw) (hdis s hsX) hsw.symm with h | h
  · have h1 : IsCrossing G (X'.map Subtype.val ++ [a]) (Y'.map Subtype.val) :=
      ⟨s.1, a, w.1, t.1, by rw [head?_append, head?_map, hs]; rfl, by simp,
        by rw [head?_map, h]; rfl, by rw [getLast?_map, ht]; rfl, hsw, (ha _ t.2).symm⟩
    rw [append_cons]
    exact h1.hasCrossing
  · refine hasCrossing_of_endsJoined hl ⟨s.1, w.1, by rw [head?_append, head?_map, hs]; rfl, ?_,
      hsw⟩
    rw [getLast?_append, getLast?_cons, getLast?_map, h]
    rfl

/-- **Wheels of any size**: backbites link all Hamiltonian paths of a loop with a centre. -/
theorem IsLoop.backbiteLinked_wheel (hD : IsLoop (G.induce {v | v ≠ a}))
    (ha : ∀ v, v ≠ a → G.Adj a v) : BackbiteLinked G :=
  (hD.crossingProperty_wheel ha).backbiteLinked_of_centre ha
    fun _ _ hl hm => hD.linked_of_isHamPath le_rfl hl hm

end Backbite
