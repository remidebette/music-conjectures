module

public import MusicConjectures.Paths.ZigzagTours

/-!
# Eleven layers or more, however short

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. In
`ZigzagTours.lean` one cycle joins the tours in the two first gaps between layers. The two other
cycles have to make an exchange in these gaps too, after that, so the layers need about `6 n`
elements. Here the two others go first, and layers of `n` elements are enough. No layer is shorter.

* Each of the two others makes its exchanges of the two first gaps at a path `u v w` of its own. All
  four join two tours.
* The first cycle cannot use the edges at these six places in the two first gaps. Its other edges
  leave the tours in eight groups at most. It joins these groups in the eight gaps that follow, one
  exchange in each.
* It joins all the tours that are left in the two first gaps, away from the six places
  (`isHamiltonDecomposableInto_of_zigzag_off`), and the other gaps are filled two at a time.
* If one of `n` and `M` is even, there are more exchanges before that, in the last gaps, and the
  first cycle makes one more at the end, at an edge whose two ends are passed in the same direction
  (`isHamiltonDecomposableInto_of_zigzag_late`). There is such an edge because the first of the
  exchanges in the last gaps is chosen for it (`exists_first_edge`).

* `Level.links`: one cycle joins groups of tours, one join in each gap.
* `count_groups`: the number of groups.
* `isHamiltonDecomposableInto_of_short_layers`, `isHamiltonDecomposableInto_of_short_layers_even`:
  the statements on the layers.
* **`isHamiltonDecomposableInto_of_short_layers_group`**: a step `a` with `n` tours, and six steps
  that generate a subgroup of 29 elements or more with `M` classes, and split it into three Hamilton
  cycles. The six are in six different classes modulo `a`, none of them that of 0. The graph of all
  eight splits into four Hamilton cycles if `n` and `M` are odd, `n ≥ 15` and `M ≥ 11`; if only `M`
  is even, `n ≥ 21` and `M ≥ 12`; if only `n` is even, `n ≥ 16`, `M ≥ 13` and one of the six is
  twice an element.

Example: the steps 31, 11, 22 and 33 on 341 notes. The multiples of 31 have 31 classes, and the
three other steps generate the 31 multiples of 11, which have 11 classes.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {m : ℕ}

section groups

variable [DecidableEq T]

/-- **The number of groups.** A closed run, with the steps at the places of `W` left out: the others
leave at most one group for each place of `W`, and those of the places of `W`. -/
theorem count_groups [Fintype T] {ok : ℕ → Bool} {c : T → T} {δ : T → Bool} {f : ℕ → T} {N : ℕ}
    {D : SimpleGraph T} (R : IsRun D f N) {W : Finset T} (ne : W.Nonempty)
    (hok : ∀ t, ok t = true ↔ f t ∉ W ∧ f (t + 1) ∉ W) :
    count (tree ok c δ f N).1 ≤ W.card + (W.image (tree ok c δ f N).1).card := by
  classical
  set L := (tree ok c δ f N).1 with hL
  let P := (((Finset.range N).filter fun t => f t ∈ W).image fun t => L (f (t + 1))) ∪ W.image L
  have cP : P.card ≤ W.card + (W.image L).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) _)
    refine Finset.card_le_card_of_injOn f (fun t ht => (Finset.mem_filter.1 ht).2) ?_
    intro i hi j hj h
    exact R.inj_lt (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) h
  have inW : ∀ {t}, t ∈ W → L t ∈ P := fun h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have next : ∀ {i}, i < N → L (f i) ∈ P → L (f (i + 1)) ∈ P := fun {i} hi h => by
    by_cases h1 : f i ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_image.2
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h1⟩, rfl⟩)
    by_cases h2 : f (i + 1) ∈ W
    · exact inW h2
    rwa [hL, ← tree_ok hi ((hok i).2 ⟨h1, h2⟩)]
  have from' : ∀ {i j}, i ≤ j → j ≤ N → L (f i) ∈ P → L (f j) ∈ P := fun {i j} hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun hj h => next (by omega) (ih (by omega) h)
  obtain ⟨w, hw⟩ := ne
  obtain ⟨i, -, hi, rfl⟩ := R.surj w
  have zero : L (f 0) ∈ P := R.closed ▸ from' hi le_rfl (inW hw)
  refine (Finset.card_le_card fun y hy => ?_).trans cP
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, -, hj, rfl⟩ := R.surj t
  exact from' (Nat.zero_le _) hj zero

end groups

section links

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}
  {r : Fin 3}

/-- **One cycle joins groups of tours**, `n` joins in the gaps from `g` on, which are empty. The
labels `d` are those of the groups. At the end no labels `D` see the groups apart if they do not see
the tours apart, nor the groups of the beginning, and if `n` is large enough. -/
theorem Level.links (conn : (C r).Connected) (n : ℕ) :
    ∀ {g : ℕ} {e : Fin 3 → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c d : T → T} {δ : T → Bool},
      State C m ∅ e σ → Level m ∅ s e σ c δ → g + n ≤ m →
      (∀ i j, g ≤ j → j < g + n → e i j = none) →
      n < count c → (∀ a b, c a = c b → d a = d b) → count d ≤ n + 1 →
      ∃ e' σ' c' δ', State C m ∅ e' σ' ∧ Level m ∅ s e' σ' c' δ' ∧ count c' + n = count c ∧
        (∀ i j, e' i j ≠ none ↔ e i j ≠ none ∨ i = r ∧ g ≤ j ∧ j < g + n) ∧
        (∀ i j, j < g ∨ g + n ≤ j → e' i j = e i j) ∧ (∀ a b, c a = c b → c' a = c' b) ∧
        ∀ D : T → T, (∀ a b, c' a = c' b → D a = D b) → (∀ a b, d a = d b → D a = D b) →
          ∀ a b, D a = D b := by
  induction n with
  | zero =>
    exact fun {g e σ c d δ} S L _ _ _ _ one => ⟨e, σ, c, δ, S, L, rfl,
      fun i j => ⟨Or.inl, fun h => h.resolve_right (by omega)⟩, fun _ _ _ => rfl,
      fun _ _ h => h, fun D _ h a b => h _ _ (count_le_one.1 one a b)⟩
  | succ n ih =>
    intro g e σ c d δ S L hg h0 card coarse groups
    -- an edge between two groups or, if there is one group only, between two tours
    obtain ⟨p, q, pq, ne, fewer⟩ : ∃ p q, (C r).Adj p q ∧ c p ≠ c q ∧
        count (glue d p q) ≤ n + 1 := by
      have edge : ∀ {c : T → T}, 1 < count c → ∃ p q, (C r).Adj p q ∧ c p ≠ c q := fun {c} h => by
        obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 h
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨p, q, pq, hp, hq⟩ := Four.exists_out (P := fun t => c t = c v)
          (conn.preconnected v w) rfl (Ne.symm xy)
        exact ⟨p, q, pq, fun k => hq (k.symm.trans hp)⟩
      by_cases h : 1 < count d
      · obtain ⟨p, q, pq, ne⟩ := edge h
        exact ⟨p, q, pq, fun k => ne (coarse _ _ k), by have := count_glue ne; omega⟩
      · obtain ⟨p, q, pq, ne⟩ := edge (c := c) (by omega)
        refine ⟨p, q, pq, ne, (count_le_one.2 fun a b => ?_).trans (by omega)⟩
        have := count_le_one.1 (not_lt.1 h)
        simp only [glue, this a q, this b q]
    obtain ⟨σ₁, δ₁, S₁, L₁⟩ :=
      L.join S (g := g) (by omega) (fun i => h0 i g le_rfl (by omega)) pq ne
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂, m₂, u₂⟩ := ih (g := g + 1) (d := glue d p q) S₁ L₁
      (by omega) (fun i j hj hj' => by
        simp only [LayerStages.put, show j ≠ g by omega, and_false, ite_false]
        exact h0 i j (by omega) (by omega)) (by have := count_glue ne; omega)
      (fun a b => glue_univ (fun a b h => by simp only [glue, coarse _ _ h]) (by simp [glue]))
      fewer
    have mono : ∀ a b, c a = c b → c₂ a = c₂ b := fun a b h => m₂ _ _ (by simp only [glue, h])
    refine ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, by have := count_glue ne; omega, fun i j => ?_,
      fun i j hj => ?_, mono, fun D h1 h2 => u₂ D h1 fun a b => glue_univ h2 ?_⟩
    · rw [f₂]
      by_cases h : i = r ∧ j = g
      · obtain ⟨rfl, rfl⟩ := h
        simp [LayerStages.put]
      · simp only [LayerStages.put, h, ite_false]
        constructor
        · rintro (h | h)
          exacts [Or.inl h, Or.inr (by omega)]
        · rintro (h' | h')
          · exact Or.inl h'
          · refine Or.inr ⟨h'.1, ?_, by omega⟩
            have : j ≠ g := fun k => h ⟨h'.1, k⟩
            omega
    · rw [z₂ i j (by omega)]
      simp [LayerStages.put, show j ≠ g by omega]
    · exact h1 _ _ (m₂ _ _ (by simp [glue]))

end links

section short

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- **Two cycles first**: each joins two tours in the first gap, and two in the second one, at a
path of its own. The six places are on two tours after that. The tours of the places of `P` are
still alone. -/
theorem exists_state_of_paths {r₁ r₂ : Fin 3} (r12 : r₁ ≠ r₂) (P : Finset T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (n10 : 3 * P.card + 10 ≤ n) (hm : 1 ≤ m)
    (far : ∀ r v a b, (C r).Adj v a → (C r).Adj v b → a ≠ b → v - a ∉ AddSubgroup.zmultiples s ∧
      v - b ∉ AddSubgroup.zmultiples s ∧ a - b ∉ AddSubgroup.zmultiples s) :
    ∃ e σ c δ, ∃ W : Finset T, State C m ∅ e σ ∧ Level m ∅ s e σ c δ ∧ count c + 4 = n ∧
      (∀ i g, e i g ≠ none ↔ (i = r₁ ∨ i = r₂) ∧ g < 2) ∧
        (∀ i g p q, e i g = some (p, q) → p ∈ W ∧ q ∈ W) ∧ W.Nonempty ∧ W.card ≤ 6 ∧
          (∃ u u', ∀ t ∈ W, c t = c u ∨ c t = c u') ∧
            ∀ p ∈ P, ∀ x, c p = c x → ∃ j : ℕ, x = p + j • s := by
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have lab : ∀ {t t'}, t - t' ∉ AddSubgroup.zmultiples s → l t ≠ l t' := fun {t t'} h e => by
    obtain ⟨k, rfl⟩ := (cls _ _).1 e
    refine h ?_
    rw [sub_add_cancel_left]
    exact neg_mem (nsmul_mem (AddSubgroup.mem_zmultiples s) k)
  -- a path on each of the two other cycles, on six different tours
  let F : Finset T → Finset T := fun Q => Finset.univ.filter fun t => ∃ x ∈ Q, l t = l x
  have cF : ∀ Q, (F Q).card ≤ Q.card * addOrderOf s := fun Q => by
    have sub : F Q ⊆ Q.biUnion fun x =>
        (Finset.range (addOrderOf s)).image fun k => x + k • s := fun t ht => by
      obtain ⟨x, hx, h⟩ := (Finset.mem_filter.1 ht).2
      obtain ⟨k, rfl⟩ := (cls _ _).1 h.symm
      exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨k % addOrderOf s,
        Finset.mem_range.2 (Nat.mod_lt _ (addOrderOf_pos s)), by simp [mod_addOrderOf_nsmul]⟩⟩
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ (addOrderOf s)
      fun x _ => Finset.card_image_le.trans (by simp))
  have outF : ∀ {Q t}, t ∉ F Q → ∀ x ∈ Q, l t ≠ l x := fun {Q t} h x hx k =>
    h (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, k⟩)
  have cT : addOrderOf s * n = Fintype.card T := by
    rw [← index, ← Nat.card_zmultiples, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  have room : ∀ Q : Finset T, Q.card ≤ P.card + 3 →
      3 * (F Q).card + (∅ : Finset T).card < Fintype.card T := fun Q hQ => by
    rw [← cT, Finset.card_empty, add_zero]
    have h1 := addOrderOf_pos s
    calc 3 * (F Q).card ≤ 3 * ((P.card + 3) * addOrderOf s) :=
          Nat.mul_le_mul_left _ ((cF Q).trans (Nat.mul_le_mul_right _ hQ))
      _ = addOrderOf s * (3 * P.card + 9) := by ring
      _ < addOrderOf s * n := Nat.mul_lt_mul_of_pos_left (by omega) h1
  obtain ⟨u, v, w, uv, vw, uw, Pu, Pv, Pw, -⟩ := exists_three (deg r₁) (F P) ∅
    (room P (by omega))
  obtain ⟨l1, l2, l3⟩ := far r₁ v u w uv.symm vw uw
  replace l1 := lab l1; replace l2 := lab l2; replace l3 := lab l3
  obtain ⟨u', v', w', uv', vw', uw', hu, hv, hw, -⟩ := exists_three (deg r₂)
    (F (P ∪ {u, v, w})) ∅ (room _ ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_le_three _)))
  obtain ⟨l4, l5, l6⟩ := far r₂ v' u' w' uv'.symm vw' uw'
  replace l4 := lab l4; replace l5 := lab l5; replace l6 := lab l6
  replace hu := outF hu; replace hv := outF hv; replace hw := outF hw
  obtain ⟨hu1, hu2, hu3⟩ := (⟨hu u (by simp), hu v (by simp), hu w (by simp)⟩ :
    l u' ≠ l u ∧ l u' ≠ l v ∧ l u' ≠ l w)
  obtain ⟨hv1, hv2, hv3⟩ := (⟨hv u (by simp), hv v (by simp), hv w (by simp)⟩ :
    l v' ≠ l u ∧ l v' ≠ l v ∧ l v' ≠ l w)
  obtain ⟨hw1, hw2, hw3⟩ := (⟨hw u (by simp), hw v (by simp), hw w (by simp)⟩ :
    l w' ≠ l u ∧ l w' ≠ l v ∧ l w' ≠ l w)
  have dif : ∀ {t t'}, l t ≠ l t' → t ≠ t' := fun h k => h (congrArg l k)
  -- the four joins
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := m) hs fun t t' => (cls t t').1
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := 0) (by omega) (fun _ => rfl) uv l1.symm
  have n1 : glue l u v v ≠ glue l u v w := by simp [glue, l2.symm, l3]
  obtain ⟨σ₂, δ₂, S₂, L₂⟩ := L₁.join S₁ (g := 1) (by omega) (fun i => by simp [put]) vw n1
  have n2 : glue (glue l u v) v w u' ≠ glue (glue l u v) v w v' := by
    simp [glue, l2.symm, hu2, hu3, hv2, hv3, l4.symm]
  obtain ⟨σ₃, δ₃, S₃, L₃⟩ := L₂.join_of S₂ (r := r₂) (g := 0) (by omega)
    (by simp [put, r12.symm])
    (fun i _ p' q' h => by
      rcases put_eq h with ⟨-, k, -⟩ | ⟨-, h⟩
      · omega
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨dif hu1, dif hu2, dif hv1, dif hv2⟩
      · cases h) uv' n2
  have n3 : glue (glue (glue l u v) v w) u' v' v' ≠ glue (glue (glue l u v) v w) u' v' w' := by
    simp [glue, l2.symm, hu2, hu3, hv2, hv3, hw2, hw3, l5.symm, l6]
  obtain ⟨σ₄, δ₄, S₄, L₄⟩ := L₃.join_of S₃ (r := r₂) (g := 1) (by omega)
    (by simp [put, r12.symm])
    (fun i hi p' q' h => by
      rcases put_eq h with ⟨-, k, -⟩ | ⟨-, h⟩
      · omega
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨dif hv2, dif hv3, dif hw2, dif hw3⟩
      rcases put_eq h with ⟨-, k, -⟩ | ⟨-, h⟩
      · omega
      · cases h) vw' n3
  have k1 := count_glue l1.symm
  have k2 := count_glue n1
  have k3 := count_glue n2
  have k4 := count_glue n3
  refine ⟨_, _, _, _, {u, v, w} ∪ {u', v', w'}, S₄, L₄, by omega, fun i g => ?_,
    fun i g p q h => ?_, ⟨u, by simp⟩, (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_le_three Finset.card_le_three), ⟨u, u', fun t ht => ?_⟩,
    fun p hp x h => ?_⟩
  · simp only [put_ne_none, ne_eq, not_true_eq_false, or_false]
    omega
  · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · simp
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · simp
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · simp
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · simp
    · cases h
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · left; simp [glue]
    · left; simp [glue]
    · exact Or.inr rfl
    · right; simp [glue]
    · right; simp [glue]
  · have away : ∀ {t Q}, t ∉ F Q → P ⊆ Q → l p ≠ l t := fun h k e => outF h p (k hp) e.symm
    have key : l p = l x := glue_apart (glue_apart (glue_apart (glue_apart (fun _ k => k)
      (away Pu subset_rfl) (away Pv subset_rfl)) (away Pv subset_rfl) (away Pw subset_rfl))
      (hu p (by simp [hp])).symm (hv p (by simp [hp])).symm) (hv p (by simp [hp])).symm
      (hw p (by simp [hp])).symm x h
    exact (cls _ _).1 key

/-- **Short layers**: `n` tours, `m + 1` layers of any size from 29 on, `n` odd and 15 or more, and
`m` even and 10 or more. The two neighbours of a place on a cycle are on two other tours. -/
theorem isHamiltonDecomposableInto_of_short_layers {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (odd : Odd n) (n15 : 15 ≤ n) (even : Even m)
    (m10 : 10 ≤ m) (size : 29 ≤ Fintype.card T)
    (far : ∀ r v a b, (C r).Adj v a → (C r).Adj v b → a ≠ b → v - a ∉ AddSubgroup.zmultiples s ∧
      v - b ∉ AddSubgroup.zmultiples s ∧ a - b ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r => (ham r).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r => (ham r).2.2.2
  obtain ⟨e₄, σ₄, c₄, δ₄, W, S₄, L₄, k₄, e₄', inW, neW, cW, ⟨u, u', two⟩, -⟩ :=
    exists_state_of_paths (m := m) (r₁ := 1) (r₂ := 2) (by decide) ∅ deg index
      (by rw [Finset.card_empty]; omega) (by omega) far
  -- the steps of the first cycle that are free
  obtain ⟨f, N, R⟩ := exists_isRun (hC 0)
  let ok : ℕ → Bool := fun t => decide (f t ∉ W ∧ f (t + 1) ∉ W)
  have hok : ∀ t, ok t = true ↔ f t ∉ W ∧ f (t + 1) ∉ W := fun t => by simp [ok]
  have groups : count (tree ok c₄ δ₄ f N).1 ≤ 8 := by
    have h1 := count_groups (c := c₄) (δ := δ₄) R (W := W) neW hok
    have h2 : W.image (tree ok c₄ δ₄ f N).1 ⊆
        {(tree ok c₄ δ₄ f N).1 u, (tree ok c₄ δ₄ f N).1 u'} := fun y hy => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (two t ht).imp tree_label tree_label
    have h3 := (Finset.card_le_card h2).trans Finset.card_le_two
    omega
  -- the first cycle joins the groups
  obtain ⟨e₅, σ₅, c₅, δ₅, S₅, L₅, k₅, f₅, z₅, m₅, u₅⟩ := L₄.links (r := 0) (conn 0) 8 (g := 2) S₄
    (by omega) (fun i j hj _ => by
      by_contra h
      have := ((e₄' i j).1 h).2
      omega) (by omega) (fun _ _ => tree_label) (groups.trans (by omega))
  obtain ⟨k, hk⟩ := odd
  refine isHamiltonDecomposableInto_of_zigzag_off hC hd S₅ L₅ (r := 0)
    (lo := fun i => if i = 0 then 10 else 2) (hi := fun _ => m) (fun i => ?_) (fun _ => even)
    (fun i => ?_) (by simp) (fun _ => le_rfl) (fun i g => ?_) (k := k - 6) (by omega)
    (Or.inr ⟨size, by simp, fun i => ?_⟩) R (ok := ok) (fun t _ ht i g p q hg h => ?_)
    (count_le_one.2 (u₅ _ (fun _ _ => tree_label) fun a b => ?_)) (Or.inl (by omega))
  · split_ifs <;> decide
  · split_ifs <;> omega
  · rw [f₅, e₄']
    by_cases h : i = 0
    · subst h
      simp only [true_and, ite_true, true_implies]
      omega
    · have : i = 1 ∨ i = 2 := by omega
      simp only [h, this, true_and, false_and, or_false, ite_false, false_implies, and_true]
      omega
  · split_ifs <;> omega
  · rw [z₅ i g (Or.inl hg)] at h
    obtain ⟨h1, h2⟩ := inW _ _ _ _ h
    obtain ⟨h3, h4⟩ := (hok t).1 ht
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  · intro h
    exact tree_univ (D := (tree ok c₅ δ₅ f N).1) (j := N) (fun a b h => tree_label (m₅ a b h))
      (fun t ht h => tree_ok (i := t) ht h.1) h

/-- **One more exchange**: the cycle `r` joins two tours in a gap that it has not used, away from
the edges of the others. -/
theorem Level.one_more {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool}
    (L : Level m ∅ s e σ c δ) (S : State C m ∅ e σ) {r : Fin 3} (conn : (C r).Connected)
    (deg : ∀ v, ((C r).neighborSet v).encard = 2) {g : ℕ} (hg : g ≤ m) (h0 : e r g = none)
    {F : Finset T} (hF : ∀ i p q, e i g = some (p, q) → p ∈ F ∧ q ∈ F)
    (many : 3 * F.card + 1 < count c) :
    ∃ p q σ' δ', c p ≠ c q ∧ State C m ∅ (put e r g p q) σ' ∧
      Level m ∅ s (put e r g p q) σ' (glue c p q) δ' := by
  obtain ⟨p, q, pq, ne, hp, hq⟩ := exists_edge_away conn deg F many
  obtain ⟨σ', δ', S', L'⟩ := L.join_of S hg h0 (fun i _ p' q' h => by
    obtain ⟨h1, h2⟩ := hF i p' q' h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction) pq ne
  exact ⟨p, q, σ', δ', ne, S', L'⟩

/-- **Short layers, the end.** The two other cycles have made their exchanges in the two first gaps,
with their ends in `W`, on two tours. Each cycle `i` has made its exchanges in the gaps from `hi i`
on, and they are such that the cycle `r` always has an edge whose ends are passed in the same
direction. The tours are `2 k + 8`. -/
theorem isHamiltonDecomposableInto_of_paths_made {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (size : 29 ≤ Fintype.card T)
    {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool}
    (S : State C m ∅ e σ) (L : Level m ∅ s e σ c δ) {r : Fin 3} {hi : Fin 3 → ℕ}
    (even : ∀ i, Even (hi i)) (h10 : ∀ i, 10 ≤ hi i) (le : ∀ i, hi i ≤ m)
    (he : ∀ i g, e i g ≠ none ↔ i ≠ r ∧ g < 2 ∨ hi i ≤ g ∧ g < m) {W : Finset T}
    (neW : W.Nonempty) (cW : W.card ≤ 6)
    (inW : ∀ i g p q, g < 2 → e i g = some (p, q) → p ∈ W ∧ q ∈ W) {u u' : T}
    (two : ∀ t ∈ W, c t = c u ∨ c t = c u') {k : ℕ} (k1 : 1 ≤ k) (card : count c = 2 * k + 8)
    (last : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) → ∃ a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have conn := (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
    (hC r)).2.2.2
  obtain ⟨f, N, R⟩ := exists_isRun (hC r)
  let ok : ℕ → Bool := fun t => decide (f t ∉ W ∧ f (t + 1) ∉ W)
  have hok : ∀ t, ok t = true ↔ f t ∉ W ∧ f (t + 1) ∉ W := fun t => by simp [ok]
  have groups : count (tree ok c δ f N).1 ≤ 8 := by
    have h1 := count_groups (c := c) (δ := δ) R (W := W) neW hok
    have h2 : W.image (tree ok c δ f N).1 ⊆ {(tree ok c δ f N).1 u, (tree ok c δ f N).1 u'} :=
      fun y hy => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (two t ht).imp tree_label tree_label
    have h3 := (Finset.card_le_card h2).trans Finset.card_le_two
    omega
  have hm := (h10 r).trans (le r)
  have free : ∀ i j, 2 ≤ j → j < 10 → e i j = none := fun i j h1 h2 => by
    by_contra h
    have := h10 i
    rcases (he i j).1 h with h | h <;> omega
  obtain ⟨e₅, σ₅, c₅, δ₅, S₅, L₅, k₅, f₅, z₅, m₅, u₅⟩ := L.links (r := r) conn 7 (g := 2) S
    (by omega) (fun i j h1 h2 => free i j h1 (by omega)) (by omega) (fun _ _ => tree_label) groups
  have old : ∀ i g p q, e i g = some (p, q) → e₅ i g = some (p, q) := fun i g p q h => by
    rw [z₅ i g (by
      by_contra k
      rw [free i g (by omega) (by omega)] at h
      cases h), h]
  refine isHamiltonDecomposableInto_of_zigzag_late hC hd S₅ L₅ (r := r)
    (lo := fun i => if i = r then 10 else 2) (hi := hi) (fun i => ?_) even (fun i => ?_) (by simp)
    le (g₀ := 9) (by omega) (by omega) (fun i => ?_) (fun i g => ?_) k1
    (Or.inr ⟨size, by simp, fun i => ?_⟩) R (ok := ok) (fun t _ ht i g p q hg h => ?_)
    (count_le_one.2 (u₅ _ (fun _ _ => tree_label) fun a b => ?_)) (by omega)
    fun ε h1 h2 => last ε h1 fun i g p q h => h2 i g p q (old i g p q h)
  · split_ifs <;> decide
  · have := h10 i
    split_ifs <;> omega
  · by_contra h
    rcases (f₅ i 9).1 h with h | h
    · exact h (free i 9 (by omega) (by omega))
    · omega
  · rw [f₅, he]
    have := h10 i
    by_cases h : i = r
    · simp only [h, ne_eq, not_true_eq_false, false_and, false_or, true_and, ite_true, true_implies]
      subst h
      omega
    · simp only [h, ne_eq, not_false_eq_true, true_and, false_and, or_false, ite_false,
        false_implies, and_true]
      omega
  · split_ifs <;> omega
  · rw [z₅ i g (Or.inl hg)] at h
    obtain ⟨h1, h2⟩ := inW _ _ _ _ hg h
    obtain ⟨h3, h4⟩ := (hok t).1 ht
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  · intro h
    exact tree_univ (D := (tree ok c₅ δ₅ f N).1) (j := N) (fun a b h => tree_label (m₅ a b h))
      (fun t ht h => tree_ok (i := t) ht h.1) h

/-- **Short layers, one even count**: `n` tours and `m + 1` layers of any size from 29 on. Either
both are odd numbers but `m`, `n ≥ 21` and `m ≥ 11`; or both are even but `m + 1`, `n ≥ 16` and
`m ≥ 12`. The three cycles have no common colouring of the tours with two colours. -/
theorem isHamiltonDecomposableInto_of_short_layers_even {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 29 ≤ Fintype.card T)
    (gaps : Odd n ∧ Odd m ∧ 21 ≤ n ∧ 11 ≤ m ∨ Even n ∧ Even m ∧ 16 ≤ n ∧ 12 ≤ m)
    (far : ∀ r v a b, (C r).Adj v a → (C r).Adj v b → a ≠ b → v - a ∉ AddSubgroup.zmultiples s ∧
      v - b ∉ AddSubgroup.zmultiples s ∧ a - b ∉ AddSubgroup.zmultiples s)
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r => (ham r).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r => (ham r).2.2.2
  have n16 : 16 ≤ n := by omega
  -- the first edge
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' :=
    fun ε h t t' => eq_of_label cls h
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  -- the third cycle, and the paths of the two that are not `r`
  obtain ⟨r₂, h1, h2, all⟩ : ∃ r₂ : Fin 3, r₂ ≠ r ∧ r₂ ≠ r' ∧ ∀ i, i ≠ r ↔ i = r' ∨ i = r₂ := by
    revert rr'
    clear pq last
    revert r r'
    decide
  obtain ⟨e₄, σ₄, c₄, δ₄, W, S₄, L₄, k₄, e₄', inW, neW, cW, ⟨u, u', on⟩, alone⟩ :=
    exists_state_of_paths (m := m) h2.symm {p, q} deg index
      (by have := Finset.card_le_two (a := p) (b := q); omega) (by omega) far
  have ne₄ : c₄ p ≠ c₄ q := fun h => ne ((cls p q).2 (alone p (by simp) q h))
  have hm : 11 ≤ m := by omega
  have none₄ : ∀ i g, 2 ≤ g → e₄ i g = none := fun i g hg => by
    by_contra h
    have := ((e₄' i g).1 h).2
    omega
  have c₅ := count_glue ne₄
  have cong : ∀ {c : T → T} {x y a b : T}, c a = c b → glue c x y a = glue c x y b :=
    fun h => by simp only [glue, h]
  have on₅ : ∀ {c' : T → T}, (∀ a b, c₄ a = c₄ b → c' a = c' b) →
      ∀ t ∈ W, c' t = c' u ∨ c' t = c' u' :=
    fun h t ht => (on t ht).imp (h _ _) (h _ _)
  have low : ∀ i g p' q', e₄ i g = some (p', q') → g < 2 := fun i g p' q' h => by
    by_contra k
    rw [none₄ i g (by omega)] at h
    cases h
  rcases gaps with ⟨⟨k, hk⟩, ⟨j, hj⟩, n21, m11⟩ | ⟨⟨k, hk⟩, ⟨j, hj⟩, -, m12⟩
  · -- the three cycles join in the last gap
    obtain ⟨σ₅, δ₅, S₅, L₅⟩ := L₄.join S₄ (r := r') (g := m - 1) (by omega)
      (fun i => none₄ i _ (by omega)) pq ne₄
    obtain ⟨p₁, q₁, σ₆, δ₆, ne₆, S₆, L₆⟩ := L₅.one_more S₅ (conn r₂) (deg r₂) (g := m - 1)
      (by omega) (by simp [put, h2, none₄ r₂ (m - 1) (by omega)]) (F := {p, q}) (fun i p' q' h => by
        rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · have := low _ _ _ _ h; omega)
      (by have := Finset.card_le_two (a := p) (b := q); omega)
    have c₆ := count_glue ne₆
    obtain ⟨p₂, q₂, σ₇, δ₇, ne₇, S₇, L₇⟩ := L₆.one_more S₆ (conn r) (deg r) (g := m - 1)
      (by omega) (by simp [put, h1.symm, rr'.symm, none₄ r (m - 1) (by omega)])
      (F := {p, q} ∪ {p₁, q₁}) (fun i p' q' h => by
        rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · have := low _ _ _ _ h; omega)
      (by
        have := Finset.card_union_le {p, q} {p₁, q₁}
        have := Finset.card_le_two (a := p) (b := q)
        have := Finset.card_le_two (a := p₁) (b := q₁)
        omega)
    have c₇ := count_glue ne₇
    refine isHamiltonDecomposableInto_of_paths_made hC hd size S₇ L₇ (r := r)
      (hi := fun _ => m - 1) (fun _ => ⟨j, by omega⟩) (fun _ => by omega) (fun _ => by omega)
      (fun i g => ?_) neW cW (fun i g p' q' hg h => ?_)
      (on₅ fun a b h => cong (cong (cong h))) (k := k - 7) (by omega) (by omega)
      fun ε h3 h4 => last ε h3 (h4 r' (m - 1) p q ?_)
    · have hi : i = r ∨ i = r' ∨ i = r₂ := by have := all i; tauto
      rw [put_ne_none, put_ne_none, put_ne_none, e₄', all]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr (Or.inr h))
        · have : g = m - 1 := by omega
          tauto
    · simp only [put, show g ≠ m - 1 by omega, and_false, ite_false] at h
      exact inW _ _ _ _ h
    · simp [put, rr', h2.symm]
  · -- one cycle joins in the two last gaps
    obtain ⟨σ₅, δ₅, S₅, L₅⟩ := L₄.join S₄ (r := r') (g := m - 2) (by omega)
      (fun i => none₄ i _ (by omega)) pq ne₄
    obtain ⟨p₁, q₁, σ₆, δ₆, ne₆, S₆, L₆⟩ := L₅.one_more S₅ (conn r') (deg r') (g := m - 1)
      (by omega) (by simp [put, show m - 1 ≠ m - 2 by omega, none₄ r' (m - 1) (by omega)])
      (F := ∅) (fun i p' q' h => by
        rcases put_eq h with ⟨-, h, -⟩ | ⟨-, h⟩
        · omega
        · have := low _ _ _ _ h; omega) (by rw [Finset.card_empty]; omega)
    have c₆ := count_glue ne₆
    refine isHamiltonDecomposableInto_of_paths_made hC hd size S₆ L₆ (r := r)
      (hi := fun i => if i = r' then m - 2 else m) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i g => ?_) neW cW (fun i g p' q' hg h => ?_)
      (on₅ fun a b h => cong (cong h)) (k := k - 7) (by omega) (by omega)
      fun ε h3 h4 => last ε h3 (h4 r' (m - 2) p q ?_)
    · split_ifs
      exacts [⟨j - 1, by omega⟩, ⟨j, hj⟩]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [put_ne_none, put_ne_none, e₄', all]
      split_ifs with h
      · simp only [h, true_and, true_or]
        omega
      · simp only [h, false_and, false_or]
        omega
    · simp only [put, show g ≠ m - 1 by omega, show g ≠ m - 2 by omega, and_false,
        ite_false] at h
      exact inW _ _ _ _ h
    · simp [put, show m - 2 ≠ m - 1 by omega]

end short

/-- **Short layers**, for a step `a` with `n` tours and six steps `L` that generate a subgroup and
split it into three Hamilton cycles. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_short_layers_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (gaps : Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index ∧
        15 ≤ (AddSubgroup.zmultiples a).index ∧ 11 ≤ H.index ∨
      Odd (AddSubgroup.zmultiples a).index ∧ Even H.index ∧
        21 ≤ (AddSubgroup.zmultiples a).index ∧ 12 ≤ H.index ∨
      Even (AddSubgroup.zmultiples a).index ∧ Odd H.index ∧
        16 ≤ (AddSubgroup.zmultiples a).index ∧ 13 ≤ H.index ∧ ∃ x, x + x ∈ L)
    (size : 29 ≤ Nat.card H)
    (out : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples a)
    (apart : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x - y ∉ AddSubgroup.zmultiples a)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  refine isHamiltonDecomposableInto_of_layers_group h0 hH hg (by omega) three
    fun m s C hm hs index h1 h2 h3 => ?_
  have adj : ∀ {r t t'}, (C r).Adj t t' → ((t' - t : H) : A) ∈ L := fun {r t t'} h => by
    have : (⨆ r, C r).Adj t t' := iSup_adj.2 ⟨r, h⟩
    rw [h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)] at this
    rcases this with h | h
    · simpa using neg _ h
    · exact h
  have low : ∀ {x : H}, x ∈ AddSubgroup.zmultiples s → (x : A) ∈ AddSubgroup.zmultiples a := by
    rintro _ ⟨k, rfl⟩
    exact zsmul_mem hs k
  have far : ∀ r v x y, (C r).Adj v x → (C r).Adj v y → x ≠ y →
      v - x ∉ AddSubgroup.zmultiples s ∧ v - y ∉ AddSubgroup.zmultiples s ∧
        x - y ∉ AddSubgroup.zmultiples s := fun r v x y hx hy ne => by
    refine ⟨fun h => out _ (neg _ (adj hx)) ?_, fun h => out _ (neg _ (adj hy)) ?_, fun h =>
      apart _ (adj hx) _ (adj hy) (fun k => ne ?_) ?_⟩
    · simpa using low h
    · simpa using low h
    · simpa using k
    · simpa using low h
  have size' : 29 ≤ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
  have free := exists_adj_same (s := s) h0 hH (by omega) h3
  rw [index, hm, odd_even_succ.1] at free
  rw [hm, odd_even_succ.1, odd_even_succ.2] at gaps
  rcases gaps with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
  · exact isHamiltonDecomposableInto_of_short_layers h1 h2 index a1 a3 a2 (by omega) size' far
  · exact isHamiltonDecomposableInto_of_short_layers_even h1 h2 index size'
      (Or.inl ⟨a1, a2, a3, by omega⟩) far (free (Or.inl a1))
  · exact isHamiltonDecomposableInto_of_short_layers_even h1 h2 index size'
      (Or.inr ⟨a1, a2, a3, by omega⟩) far (free (Or.inr ⟨a2, a5⟩))

end LayerStages
