module

public import MusicConjectures.Paths.TwoZigzags

/-!
# Short layers that one step fills alone

A step `a` makes `n` tours of `M` layers. If `n` is even and `M` odd, the steps of a layer may all
lead from one half of the tours to the other. Then the exchanges in the `M - 1` gaps between layers
cannot leave one tour, for a reason of parity. `ShortLayers.lean` and `TwoZigzags.lean` ask for a
step of the layer that is twice an element, which rules this out.

Here one exchange more is made, in the last gap, from the last layer back to the first
(`LastGap` in `ZigzagTours.lean`). It is made with a cycle that is the tour of one step `b`, as in
`OneEvenStep.lean`: this cycle passes the edge from `t` to `t + b` and its image by `s` in the same
direction, so it stays in one piece (`connected_around_wrap`). The exchange joins two tours. An odd
number is left, and the two other files do the rest.

If `n` is odd, no such exchange is needed. The tour of `b` rules out the two halves, and the two
other files are enough.

* `isHamiltonDecomposableInto_of_short_layers_wrap`: the statement on the layers, for an even `n`.
* **`isHamiltonDecomposableInto_of_filled_short_layers_group`**: a step `a` with `n` tours, 17 or
  more, or 15 or more if `M` is odd; a step `b` that generates a subgroup `H` alone, with `M`
  classes; and four other steps that split `H` into two Hamilton cycles. Twice `b` is no multiple of
  `a`. On each of the two cycles a place and its two neighbours are in three classes modulo `a`; or
  no step is a multiple of `a`, and the six are in `d` classes, with `n` at least `3 d`, and at
  least `5 d` if `n` or `M` is even. If `H` has 65 elements or more and `M ≥ 5`, or 29 or more and
  `M ≥ 11`, the graph of all eight splits into four Hamilton cycles.
* **`isHamiltonDecomposableInto_of_three_fill`**: the same for three steps that each generate `H`
  alone. Their tours are the three cycles, so it is enough that twice each of them is no multiple of
  `a`: they may all be in one class. Example: the steps 52, 51, 2703 and 5355 on 10 608 notes, where
  the three last are 51 modulo 52.

Examples of the second: the steps 46, 27, 81 and 135 on 4 968 notes. The multiples of 46
have 46 classes, and each of the three others generates the multiples of 27, 184 notes with 27
classes. And the steps 40, 51, 629 and 731 on 2 040 notes, where 51 + 629 and 731 - 51 are multiples
of 40.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

section short

variable {T : Type u} {m : ℕ} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {C : Fin 3 → SimpleGraph T} {s : T}

/-- **Short layers, with an exchange in the last gap**: `n` tours and `m + 1` layers, `n` and `m`
even, `n ≥ 16`. The layers have 65 places or more and `m ≥ 4`, or 29 or more and `m ≥ 10`. The first
cycle is the tour of a step `b`. -/
theorem isHamiltonDecomposableInto_of_short_layers_wrap {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (evenn : Even n) (n16 : 16 ≤ n)
    (even : Even m) (size : 65 ≤ Fintype.card T ∧ 4 ≤ m ∨ 29 ≤ Fintype.card T ∧ 10 ≤ m)
    (near : PathsBeside C s) {b : T}
    (top : AddSubgroup.zmultiples b = ⊤) (hb : C 1 = circulantGraph {b}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have cT : 3 ≤ Nat.card T := by rw [Nat.card_eq_fintype_card]; omega
  have R := isRun_nsmul top cT
  rw [← hb] at R
  have dir := dir_nsmul top cT
  -- the edge of the last gap, on two tours
  obtain ⟨l, -, hl⟩ := exists_labels s
  obtain ⟨u, v, w, u', v', w', F, ne⟩ := near l hl 1 2 1 0 b (by decide)
    (by simpa using R.adj_of_dir (dir 0))
  obtain ⟨e, σ, δ, W, S, L, k₄, e', inW, neW, cW, on, first⟩ :=
    exists_state_of_paths (m := m) (by decide) (by omega) hl F
  have uv := (four_ends l u v w u' v' w').1
  have shift : ∀ t, four l u v w u' v' w' (t + s) = four l u v w u' v' w' t := fun t =>
    glue_mono (glue_mono (glue_mono (glue_mono ((hl _ _).2 ⟨1, by simp⟩).symm)))
  generalize four l u v w u' v' w' = c at *
  have none₀ : ∀ i g, 2 ≤ g → e i g = none := fun i g hg => by
    by_contra h
    have := ((e' i g).1 h).2
    omega
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L.join S (r := 1) (g := m) le_rfl (fun i => none₀ i m (by omega))
    (by simpa using R.adj_of_dir (dir 0)) ne
  have c₁ := count_glue ne
  have low : ∀ i g, g ≠ m → LayerStages.put e 1 m 0 b i g = e i g := fun i g h => by
    simp [LayerStages.put, h]
  have he : ∀ i g, g ≠ m → (LayerStages.put e 1 m 0 b i g ≠ none ↔ i ≠ 0 ∧ g < 2) :=
    fun i g h => by
      rw [low i g h, e']
      omega
  have hl : LastGap C m s 0 (LayerStages.put e 1 m 0 b) := by
    obtain ⟨j, hj⟩ := even
    refine Or.inr ⟨by omega, 1, 0, b, by decide, by simp [LayerStages.put], fun i hi => ?_,
      ⟨_, _, R, by simpa using dir 0, by simpa only [zero_add, add_comm b s] using dir s⟩, _, _,
      (low 1 0 (by omega)).trans first, fun h => ?_⟩
    · simp [LayerStages.put, hi, none₀ i m (by omega)]
    · have h0 : c (0 + s) = c 0 := shift 0
      have hb := shift b
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
  have inW' : ∀ i g p q, g < 2 → LayerStages.put e 1 m 0 b i g = some (p, q) → p ∈ W ∧ q ∈ W :=
    fun i g p q hg h => inW i g p q (by rwa [low i g (by omega)] at h)
  have on' : ∀ t ∈ W, glue c 0 b t = glue c 0 b u ∨ glue c 0 b t = glue c 0 b u' := fun t ht =>
    (on t ht).imp (fun h => by simp only [glue, h]) fun h => by simp only [glue, h]
  obtain ⟨k, hk⟩ := evenn
  rcases size with ⟨size, m4⟩ | ⟨size, m10⟩
  · refine isHamiltonDecomposableInto_of_two_zigzags hC hd size S₁ L₁ (r := 0) (hi := fun _ => m)
      (fun _ => even) (fun _ => m4) (fun _ => le_rfl) (fun i g h => ?_) hl neW cW inW' on'
      (k := k - 7) (by omega) (Or.inl (by omega))
    rw [he i g h]
    omega
  · exact isHamiltonDecomposableInto_of_paths_odd hC hd size even m10 S₁ L₁ he hl neW cW inW' on'
      (k := k - 7) (by omega) (by omega)

end short

/-- **Short layers that one step fills alone**, from the layers to the group. The steps `L` split
`H` into the cycles `C 0` and `C 1`. On each of them, the two neighbours of a place are on two other
tours of `a`; or the steps are in few classes modulo `a`. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_filled_short_layers_group {A : Type u} [AddCommGroup A]
    [Finite A] {a b : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L)
    (hH : AddSubgroup.closure L = H) (hb : AddSubgroup.zmultiples b = H) (hbL : b ∉ L ∧ -b ∉ L)
    (hg : AddSubgroup.closure (insert a (insert b L)) = ⊤)
    (odd : Odd (AddSubgroup.zmultiples a).index ∨ Odd H.index)
    (many : 17 ≤ (AddSubgroup.zmultiples a).index ∨
      15 ≤ (AddSubgroup.zmultiples a).index ∧ Odd H.index)
    (size : 65 ≤ Nat.card H ∧ 5 ≤ H.index ∨ 29 ≤ Nat.card H ∧ 11 ≤ H.index)
    (twice : b + b ∉ AddSubgroup.zmultiples a) {C : Fin 2 → SimpleGraph H}
    (hC : PaperLib.SimpleGraph.IsHamiltonDecomposition (circulantGraph {t : H | (t : A) ∈ L}) C)
    (kind : (∀ r v x y, (C r).Adj v x → (C r).Adj v y → x ≠ y →
        ((v - x : H) : A) ∉ AddSubgroup.zmultiples a ∧
          ((x - y : H) : A) ∉ AddSubgroup.zmultiples a) ∨
      (∀ x ∈ L, -x ∈ L) ∧ ∃ D, FewClasses a H (insert b (insert (-b) L)) D ∧
        3 * D.card ≤ (AddSubgroup.zmultiples a).index ∧
          (Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index ∨
            5 * D.card ≤ (AddSubgroup.zmultiples a).index)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (insert b L))) 4 := by
  classical
  have := Fintype.ofFinite H
  refine isHamiltonDecomposableInto_of_filled_group h0 hH hb hbL hg (by omega) (by omega) hC
    fun m s b' D hm index hs hb' top D0 D1 hD hd => ?_
  have low : ∀ {x : H}, x ∈ AddSubgroup.zmultiples s → (x : A) ∈ AddSubgroup.zmultiples a := by
    rintro _ ⟨k, rfl⟩
    exact zsmul_mem hs k
  have b2 : b' + b' ∉ AddSubgroup.zmultiples s := fun h => twice (by simpa [hb'] using low h)
  have b1 : b' ∉ AddSubgroup.zmultiples s := fun h => b2 (add_mem h h)
  have spread : (∀ r v x y, (C r).Adj v x → (C r).Adj v y → x ≠ y →
        ((v - x : H) : A) ∉ AddSubgroup.zmultiples a ∧
          ((x - y : H) : A) ∉ AddSubgroup.zmultiples a) → Spread D s := fun far => by
    refine Fin.cases (fun v x y hx hy ne => ?_) fun r v x y hx hy ne => ?_
    · have step : ∀ {x}, (D 0).Adj v x → x = v + b' ∨ x = v - b' := fun {x} h => by
        rw [D0, circulantGraph_adj, Set.mem_singleton_iff, Set.mem_singleton_iff] at h
        rcases h.2 with h | h
        · exact Or.inr (by rw [← h, sub_sub_cancel])
        · exact Or.inl (by rw [← h, add_sub_cancel])
      have key : b' ∉ AddSubgroup.zmultiples s ∧ -b' ∉ AddSubgroup.zmultiples s ∧
          -(b' + b') ∉ AddSubgroup.zmultiples s := by
        rw [neg_mem_iff, neg_mem_iff]
        exact ⟨b1, b1, b2⟩
      rcases step hx with rfl | rfl <;> rcases step hy with rfl | rfl
      · exact absurd rfl ne
      · refine ⟨?_, ?_, ?_⟩
        · simpa using b1
        · simpa using b1
        · rwa [show v + b' - (v - b') = b' + b' by abel]
      · refine ⟨?_, ?_, ?_⟩
        · simpa using b1
        · simpa using b1
        · rw [show v - b' - (v + b') = -(b' + b') by abel]
          exact key.2.2
      · exact absurd rfl ne
    · rw [D1] at hx hy
      obtain ⟨h1, h2⟩ := far r v x y hx hy ne
      exact ⟨fun h => h1 (low h), fun h => (far r v y x hy hx ne.symm).1 (low h),
        fun h => h2 (low h)⟩
  -- two paths, and two beside an edge
  obtain ⟨paths, near⟩ : PathsFrom D s ∧
      (¬ (Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index) →
        16 ≤ (AddSubgroup.zmultiples a).index → PathsBeside D s) := by
    rcases kind with far | ⟨neg, E, F, d3, d5⟩
    · have deg : ∀ r v, ((D r).neighborSet v).encard = 2 := fun r =>
        (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
          (hD r)).2.2.1.2
      exact ⟨(spread far).pathsFrom deg (by omega),
        fun _ n16 => (spread far).pathsBeside deg (by omega)⟩
    · have top' : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
        rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff,
          Set.insert_subset_iff]
        exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a),
          AddSubgroup.mem_sup_right (hb ▸ AddSubgroup.mem_zmultiples b),
          fun t ht => AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
      obtain ⟨E', le, F'⟩ := F.few hs (fun x => mem_zmultiples_of_index top' hs index) (C := D)
        fun r t t' h => by
          have h := ((hD r).le h)
          rw [circulantGraph_adj] at h
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at h ⊢
          rcases h.2 with (h | h) | h | h
          · exact Or.inr (Or.inl (by rw [← h, ← AddSubgroup.coe_neg, neg_sub]))
          · exact Or.inr (Or.inr (by simpa using neg _ h))
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      refine ⟨F'.pathsFrom hD (by omega) (by omega), fun k _ => F'.pathsBeside hD ?_ (by omega)⟩
      have := d5.resolve_left k
      omega
  rw [hm, odd_even_succ.1] at near
  rw [hm, odd_even_succ.1] at odd many
  rcases Nat.even_or_odd (AddSubgroup.zmultiples a).index with evenn | oddn
  · -- one exchange more, in the last gap
    have evenm := odd.resolve_left (Nat.not_odd_iff_even.2 evenn)
    rw [Nat.card_eq_fintype_card, hm] at size
    have n16 : 16 ≤ (AddSubgroup.zmultiples a).index := by
      obtain ⟨k, hk⟩ := evenn
      omega
    have key := isHamiltonDecomposableInto_of_short_layers_wrap (C := fun r => D (Equiv.swap 0 1 r))
      (fun r => hD _) (fun r r' h => hd _ _ fun k => h ((Equiv.swap 0 1).injective k)) index evenn
      n16 evenm (by omega) ((near (fun h => Nat.not_odd_iff_even.2 evenn h.1) n16).perm
        (Equiv.swap 0 1).injective) top (by simpa using D0)
    rwa [(Equiv.swap (0 : Fin 3) 1).iSup_comp (g := D)] at key
  -- the tour of `b` has no colouring of the tours of `a` with two colours, since they are odd
  have free : ∀ ε : H → Bool, (∀ t, ε (t + s) = ε t) → ∃ r x y, (D r).Adj x y ∧ ε x = ε y := by
    intro ε hε
    by_contra no
    push Not at no
    have b0 : b' ≠ 0 := fun h => b1 (h ▸ zero_mem _)
    refine not_forall_flip (L := {b}) (H := H) (by rw [← AddSubgroup.zmultiples_eq_closure, hb])
      (fun h => ?_) (Or.inl (index ▸ oddn)) hε fun d hd t => ?_
    · rw [h, AddSubgroup.card_bot] at size
      omega
    · obtain rfl : d = b' := Subtype.ext (by rw [hb']; exact hd)
      refine Bool.eq_not.2 (no 0 _ _ ?_).symm
      rw [D0, circulantGraph_adj]
      exact ⟨by simpa using b0, by simp⟩
  rw [Nat.card_eq_fintype_card, hm] at size
  rcases Nat.even_or_odd m with evenm | oddm
  · rcases size with ⟨long, m5⟩ | ⟨long, m11⟩
    · exact isHamiltonDecomposableInto_of_five_layers hD hd index long
        (Or.inl ⟨oddn, evenm, by omega, by omega⟩) paths
        (fun h => absurd evenm (Nat.not_even_iff_odd.2 h)) (Or.inl ⟨oddn, evenm⟩)
    · exact isHamiltonDecomposableInto_of_short_layers hD hd index oddn (by omega) evenm (by omega)
        long paths
  · have n17 : 17 ≤ (AddSubgroup.zmultiples a).index :=
      many.resolve_right fun h => Nat.not_even_iff_odd.2 oddm h.2
    have near' := near (fun h => Nat.not_even_iff_odd.2 oddm h.2) (by omega)
    have m0 := oddm
    obtain ⟨k, hk⟩ := m0
    rcases size with ⟨long, m5⟩ | ⟨long, m11⟩
    · exact isHamiltonDecomposableInto_of_five_layers hD hd index long
        (Or.inr (Or.inr ⟨oddn, oddm, n17, by omega⟩)) paths (fun _ => near') (Or.inr free)
    · exact isHamiltonDecomposableInto_of_short_layers_even hD hd index long
        (Or.inl ⟨oddn, oddm, n17, by omega⟩) near' free

/-- Two steps that each generate the group, neither equal nor opposite: their tours are two
Hamilton cycles that split the graph. -/
theorem isHamiltonDecomposition_pair {H : Type*} [AddCommGroup H] [Finite H] {c d : H}
    (size : 3 ≤ Nat.card H) (hc : AddSubgroup.zmultiples c = ⊤)
    (hd : AddSubgroup.zmultiples d = ⊤) (ne : c ≠ d) (ne' : c ≠ -d) :
    PaperLib.SimpleGraph.IsHamiltonDecomposition (circulantGraph {c, d})
      ![circulantGraph {c}, circulantGraph {d}] := by
  have adj : ∀ t t' : H, (circulantGraph {c, d}).Adj t t' ↔
      (circulantGraph {c}).Adj t t' ∨ (circulantGraph {d}).Adj t t' := fun t t' => by
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have ham : ∀ {x : H}, AddSubgroup.zmultiples x = ⊤ →
      circulantGraph {x} ≤ circulantGraph {c, d} →
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {c, d})
        (circulantGraph {x}) := fun {x} hx le => by
    have x2 : x + x ≠ 0 := fun h => by
      have := addOrderOf_dvd_of_nsmul_eq_zero (x := x) (n := 2) (by rw [two_nsmul, h])
      rw [← Nat.card_zmultiples, hx, AddSubgroup.card_top] at this
      have := Nat.le_of_dvd two_pos this
      omega
    exact PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨le, ColourSwitch.circulantGraph_singleton_encard x2⟩,
        ColourSwitch.circulantGraph_singleton_connected hx⟩
  have dis : Disjoint (circulantGraph {c}) (circulantGraph {d}) := by
    rw [disjoint_left]
    intro t t' h h'
    simp only [circulantGraph_adj, Set.mem_singleton_iff] at h h'
    rcases h.2 with h | h <;> rcases h'.2 with h' | h'
    · exact ne (h.symm.trans h')
    · exact ne' (by rw [← h, ← h', neg_sub])
    · exact ne' (by rw [← h, ← h', neg_sub])
    · exact ne (h.symm.trans h')
  refine PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2
    ⟨Fin.forall_fin_two.2 ⟨ham hc fun t t' h => (adj t t').2 (Or.inl h),
      ham hd fun t t' h => (adj t t').2 (Or.inr h)⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> intro h
    exacts [absurd rfl h, dis, dis.symm, absurd rfl h]
  · ext t t'
    rw [iSup_adj, Fin.exists_fin_two, adj]
    rfl

/-- **Short layers, three steps that each fill them alone**. The three steps may be in one class
modulo `a`. -/
theorem isHamiltonDecomposableInto_of_three_fill {A : Type u} [AddCommGroup A] [Finite A]
    {a b c d : A} {H : AddSubgroup A} (hb : AddSubgroup.zmultiples b = H)
    (hc : AddSubgroup.zmultiples c = H) (hd : AddSubgroup.zmultiples d = H)
    (bc : b ≠ c ∧ b ≠ -c) (bd : b ≠ d ∧ b ≠ -d) (cd : c ≠ d ∧ c ≠ -d)
    (hg : AddSubgroup.closure {a, b, c, d} = ⊤)
    (odd : Odd (AddSubgroup.zmultiples a).index ∨ Odd H.index)
    (many : 17 ≤ (AddSubgroup.zmultiples a).index ∨
      15 ≤ (AddSubgroup.zmultiples a).index ∧ Odd H.index)
    (size : 65 ≤ Nat.card H ∧ 5 ≤ H.index ∨ 29 ≤ Nat.card H ∧ 11 ≤ H.index)
    (b2 : b + b ∉ AddSubgroup.zmultiples a) (c2 : c + c ∉ AddSubgroup.zmultiples a)
    (d2 : d + d ∉ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  have mc : c ∈ H := hc ▸ AddSubgroup.mem_zmultiples c
  have md : d ∈ H := hd ▸ AddSubgroup.mem_zmultiples d
  have top : ∀ {x : A} (hx : x ∈ H), AddSubgroup.zmultiples x = H →
      AddSubgroup.zmultiples (⟨x, hx⟩ : H) = ⊤ := fun {x} hx e => by
    refine eq_top_iff.2 fun t _ => ?_
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (e.ge t.2)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨j, Subtype.ext hj⟩
  have z : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples a → (0 : A) ≠ x := fun h e =>
    h (by rw [← e, add_zero]; exact zero_mem _)
  have set : {t : H | (t : A) ∈ ({c, d} : Set A)} = {⟨c, mc⟩, ⟨d, md⟩} := by
    ext t
    simp [Subtype.ext_iff]
  have dec := isHamiltonDecomposition_pair (c := (⟨c, mc⟩ : H)) (d := ⟨d, md⟩) (by omega)
    (top mc hc) (top md hd) (fun h => cd.1 (congrArg Subtype.val h))
    fun h => cd.2 (congrArg Subtype.val h)
  rw [← set] at dec
  -- on the tour of one step, the neighbours of a place differ by twice the step
  have far : ∀ {x : H}, (x : A) + x ∉ AddSubgroup.zmultiples a → ∀ v y y' : H,
      (circulantGraph {x}).Adj v y → (circulantGraph {x}).Adj v y' → y ≠ y' →
      ((v - y : H) : A) ∉ AddSubgroup.zmultiples a ∧
        ((y - y' : H) : A) ∉ AddSubgroup.zmultiples a := fun {x} x2 v y y' h h' ne => by
    have x1 : (x : A) ∉ AddSubgroup.zmultiples a := fun h => x2 (add_mem h h)
    have step : ∀ {y}, (circulantGraph {x}).Adj v y → y = v + x ∨ y = v - x := fun {y} h => by
      rw [circulantGraph_adj, Set.mem_singleton_iff, Set.mem_singleton_iff] at h
      rcases h.2 with h | h
      · exact Or.inr (by rw [← h, sub_sub_cancel])
      · exact Or.inl (by rw [← h, add_sub_cancel])
    rcases step h with rfl | rfl <;> rcases step h' with rfl | rfl
    · exact absurd rfl ne
    · refine ⟨by simpa using x1, ?_⟩
      rwa [show v + x - (v - x) = x + x by abel]
    · refine ⟨by simpa using x1, ?_⟩
      rw [show v - x - (v + x) = -(x + x) by abel, AddSubgroup.coe_neg, neg_mem_iff]
      exact x2
    · exact absurd rfl ne
  refine isHamiltonDecomposableInto_of_filled_short_layers_group (by simp [z c2, z d2]) ?_ hb ?_ hg
    odd many size b2 dec (Or.inl (Fin.forall_fin_two.2 ⟨far c2, far d2⟩))
  · refine le_antisymm ?_ (hc ▸ ?_)
    · rw [AddSubgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨mc, md⟩
    · exact (AddSubgroup.zmultiples_le).2 (AddSubgroup.subset_closure (by simp))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, neg_eq_iff_eq_neg]
    exact ⟨⟨bc.1, bd.1⟩, bc.2, bd.2⟩

end LayerStages
