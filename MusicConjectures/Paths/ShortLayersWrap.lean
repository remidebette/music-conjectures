module

public import MusicConjectures.Paths.TwoZigzags

/-!
# Short layers, and only one step with an even number of tours

A step `a` makes `n` tours of `M` layers, `n` even and `M` odd, and the steps of a layer all lead
from one half of the tours to the other. Then the exchanges in the `M - 1` gaps between layers
cannot leave one tour, for a reason of parity. `ShortLayers.lean` and `TwoZigzags.lean` ask for a
step of the layer that is twice an element, which rules this out.

Here one exchange more is made, in the last gap, from the last layer back to the first
(`LastGap` in `ZigzagTours.lean`). It is made with a cycle that is the tour of one step `b`, as in
`OneEvenStep.lean`: this cycle passes the edge from `t` to `t + b` and its image by `s` in the same
direction, so it stays in one piece (`connected_around_wrap`). The exchange joins two tours. An odd
number is left, and the two other files do the rest.

* `isHamiltonDecomposableInto_of_short_layers_wrap`: the statement on the layers.
* **`isHamiltonDecomposableInto_of_short_layers_wrap_group`**: a step `a` with `n ≥ 16` tours, `n`
  even; a step `b` that generates a subgroup `H` alone, with an odd number `M` of classes; and four
  other steps that split `H` into two Hamilton cycles. The six steps other than `a` and `-a` are in
  six classes modulo `a`, none of them that of 0. If `H` has 65 elements or more and `M ≥ 5`, or 29
  or more and `M ≥ 11`, the graph of all eight splits into four Hamilton cycles.

Example: the steps 46, 27, 81 and 135 on 4 968 notes. The multiples of 46 have 46 classes, and each
of the three others generates the multiples of 27, 184 notes with 27 classes.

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
    (far : ∀ r v a b, (C r).Adj v a → (C r).Adj v b → a ≠ b → v - a ∉ AddSubgroup.zmultiples s ∧
      v - b ∉ AddSubgroup.zmultiples s ∧ a - b ∉ AddSubgroup.zmultiples s) {b : T}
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
  have apart : (0 : T) - b ∉ AddSubgroup.zmultiples s := by
    have ab := R.adj_of_dir (dir 0)
    rw [zero_add] at ab
    obtain ⟨x, y, xy, h⟩ := Set.encard_eq_two.1 (deg 1 0)
    have hx : (C 1).Adj 0 x := by rw [← mem_neighborSet, h]; simp
    have hy : (C 1).Adj 0 y := by rw [← mem_neighborSet, h]; simp
    by_cases k : b = x
    · exact (far 1 0 b y ab hy (k ▸ xy)).1
    · exact (far 1 0 b x ab hx k).1
  have card := Finset.card_le_two (a := (0 : T)) (b := b)
  obtain ⟨_, _, _, uv, vw, uw, off⟩ := exists_path_away (s := s) (deg 1) (Q := {0, b}) (by omega)
  obtain ⟨e, σ, c, δ, W, S, L, k₄, e', inW, neW, cW, ⟨u, u', on⟩, alone, first⟩ :=
    exists_state_of_paths (m := m) (r₁ := 1) (r₂ := 2) (by decide) {0, b} deg index (by omega)
      (by omega) far uv vw uw off
  have ne : c 0 ≠ c b := fun h => apart (by
    obtain ⟨j, hj⟩ := alone 0 (by simp) b h
    rw [hj, zero_add, zero_sub]
    exact neg_mem (nsmul_mem (AddSubgroup.mem_zmultiples s) j))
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
    · have h0 := off 0 (by simp)
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [zero_add] at h <;> subst h
      exacts [h0.1 (by simp), h0.2.1 (by simp)]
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

/-- **Short layers and only one step with an even number of tours**, from the layers to the group.
See the head of the file. -/
theorem isHamiltonDecomposableInto_of_short_layers_wrap_group {A : Type u} [AddCommGroup A]
    [Finite A] {a b : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    (hH : AddSubgroup.closure L = H) (hb : AddSubgroup.zmultiples b = H) (hbL : b ∉ L ∧ -b ∉ L)
    (hg : AddSubgroup.closure (insert a (insert b L)) = ⊤)
    (evenn : Even (AddSubgroup.zmultiples a).index) (n16 : 16 ≤ (AddSubgroup.zmultiples a).index)
    (odd : Odd H.index)
    (size : 65 ≤ Nat.card H ∧ 5 ≤ H.index ∨ 29 ≤ Nat.card H ∧ 11 ≤ H.index)
    (out : ∀ x, x = b ∨ x = -b ∨ x ∈ L → x ∉ AddSubgroup.zmultiples a)
    (apart : ∀ x y, x = b ∨ x = -b ∨ x ∈ L → y = b ∨ y = -b ∨ y ∈ L → x ≠ y →
      x - y ∉ AddSubgroup.zmultiples a)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (insert b L))) 4 := by
  classical
  have := Fintype.ofFinite H
  refine isHamiltonDecomposableInto_of_filled_group h0 hH hb hbL hg (by omega) (by omega) two
    fun m s b' D hm index hs top D0 hD hd => ?_
  have adj : ∀ {r t t'}, (D r).Adj t t' →
      ((t' - t : H) : A) = b ∨ ((t' - t : H) : A) = -b ∨ ((t' - t : H) : A) ∈ L :=
    fun {r t t'} h => by
      have h := (hD r).le h
      simp only [circulantGraph_adj, Set.mem_ofPred_eq, Set.mem_insert_iff] at h
      rcases h.2 with (h | h) | (h | h)
      · exact Or.inr (Or.inl (by rw [← h, ← AddSubgroup.coe_neg, neg_sub]))
      · exact Or.inr (Or.inr (by simpa using neg _ h))
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have low : ∀ {x : H}, x ∈ AddSubgroup.zmultiples s → (x : A) ∈ AddSubgroup.zmultiples a := by
    rintro _ ⟨k, rfl⟩
    exact zsmul_mem hs k
  have far : ∀ r v x y, (D r).Adj v x → (D r).Adj v y → x ≠ y →
      v - x ∉ AddSubgroup.zmultiples s ∧ v - y ∉ AddSubgroup.zmultiples s ∧
        x - y ∉ AddSubgroup.zmultiples s := fun r v x y hx hy ne => by
    refine ⟨fun h => out _ (adj hx) ?_, fun h => out _ (adj hy) ?_, fun h =>
      apart _ _ (adj hx) (adj hy) (fun k => ne ?_) ?_⟩
    · simpa using low (neg_mem h)
    · simpa using low (neg_mem h)
    · simpa using k
    · simpa using low h
  rw [Nat.card_eq_fintype_card, hm] at size
  rw [hm, odd_even_succ.1] at odd
  have key := isHamiltonDecomposableInto_of_short_layers_wrap (C := fun r => D (Equiv.swap 0 1 r))
    (fun r => hD _) (fun r r' h => hd _ _ fun k => h ((Equiv.swap 0 1).injective k)) index evenn
    n16 odd (by omega) (fun r => far _) top (by simpa using D0)
  rwa [(Equiv.swap (0 : Fin 3) 1).iSup_comp (g := D)] at key

end LayerStages
