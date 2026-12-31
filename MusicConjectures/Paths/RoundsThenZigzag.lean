module

public import MusicConjectures.Paths.ZigzagTours

/-!
# Three cycles share the joins, then one cycle makes the last ones in a zigzag

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. The exchanges
between layers have to join the `n` tours. In `SharedGaps.lean` the three cycles make one join each
in every gap, and one cycle makes the last 12 or so, one in each gap: this asks for
`n + 27 ≤ 3 M`. In `ZigzagTours.lean` one cycle makes all the joins in two gaps, which asks for
layers of about `6 n` elements. Here the three cycles share the last `G` gaps, and one cycle makes
the `n - 3 G - 1` joins that are left in the two first gaps. So the layers need about `6 (n - 3 G)`
elements only.

* `LayerStages.isHamiltonDecomposableInto_of_rounds_zigzag`: the statement on the layers.
* **`LayerStages.isHamiltonDecomposableInto_of_rounds_zigzag_group`**: a step `a` with `n` tours;
  six steps that generate a subgroup of `h` elements with `M` classes and split it into three
  Hamilton cycles. Let `G` be a number of gaps, 1 or more and at most `M - 3`, even if `M` is odd
  and odd if `M` is even, with `3 G + 8 ≤ n` and `6 (n - 3 G) + 17 ≤ h`; 11 is enough in place of
  17 if `n - 3 G` is odd. Then the graph of all eight splits into four, if `n` is odd, or if `M` is
  odd and one of the six is twice an element.

Example: the steps 37, 74, 111 and 85 on 15 725 notes. The multiples of 85 have 85 classes, and the
three other steps generate the multiples of 37, which are 425 notes with 37 classes. Neither
`85 + 27 ≤ 3 · 37` nor `6 · 85 + 11 ≤ 425` holds, but `G = 24` gives `6 · 13 + 17 ≤ 425`.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

section start

variable {T : Type u} {m : ℕ} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {C : Fin 3 → SimpleGraph T} {s : T}

/-- **The tours joined by three cycles in the last `G` gaps, and by one cycle in the two first
gaps**, for `n` tours and `m + 1` layers. -/
theorem isHamiltonDecomposableInto_of_rounds_zigzag {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n g : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (g1 : 1 ≤ g) (room : g + 2 ≤ m)
    (even : Even (m - g)) (many : 3 * g + 8 ≤ n)
    (size : 6 * n + 17 ≤ Fintype.card T + 18 * g ∨
      Odd (n - 3 * g) ∧ 6 * n + 11 ≤ Fintype.card T + 18 * g)
    (free : Odd (n - 3 * g) ∨
      ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r => (ham r).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r => (ham r).2.2.2
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := m) hs fun t t' => (cls t t').1
  rcases Nat.even_or_odd (n - 3 * g) with ev | ⟨k, hk⟩
  swap
  · have size : 6 * n + 11 ≤ Fintype.card T + 18 * g := size.elim (by omega) And.right
    obtain ⟨e₁, σ₁, c₁, δ₁, S₁, L₁, k₁, f₁, -⟩ := L₀.rounds deg conn g (g := m - g) S₀ (by omega)
      (fun _ _ _ => rfl) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at k₁
    refine isHamiltonDecomposableInto_of_zigzag hC hd S₁ L₁ (hi := fun _ => m - g)
      (fun _ => even) (fun _ => by omega) (fun _ => by omega) (fun i j => ?_) (k := k) (by omega)
      (by omega) (by omega) (r := 0) (Or.inl (by omega))
    rw [f₁]
    simp only [ne_eq, not_true_eq_false, false_or]
    omega
  have size := size.resolve_right fun h => Nat.not_even_iff_odd.2 h.1 ev
  obtain ⟨k, hk⟩ := ev
  have free := free.resolve_left (Nat.not_odd_iff_even.2 ⟨k, hk⟩)
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' := by
    intro ε h t t' e
    obtain ⟨j, rfl⟩ := (cls _ _).1 e
    clear e
    induction j with
    | zero => simp
    | succ j ih => rw [ih, succ_nsmul, ← add_assoc, h]
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  have c₁ := count_glue ne
  -- the first of the last gaps: the cycle `r'`, then the two others
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := m - g) (by omega) (fun _ => rfl) pq ne
  have f₁ : ∀ i j, LayerStages.put (fun _ _ => none) r' (m - g) p q i j ≠ none ↔
      i = r' ∧ j = m - g := fun i j => by simp [LayerStages.put]
  obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.fill_gap deg conn S₁ (g := m - g) (by omega)
    (Finset.univ.erase r')
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, Fintype.card_fin]
        omega)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, Fintype.card_fin]
        omega) fun i hi => by
      by_contra h
      exact Finset.ne_of_mem_erase hi ((f₁ _ _).1 h).1
  rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, Fintype.card_fin] at k₂
  have g₂ : ∀ i j, e₂ i j ≠ none ↔ j = m - g := fun i j => by
    rw [f₂, f₁]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ← or_and_right, em, true_and]
  obtain ⟨e₃, σ₃, c₃, δ₃, S₃, L₃, k₃, f₃, z₃⟩ := L₂.rounds deg conn (g - 1) (g := m - g + 1) S₂
    (by omega) (fun i j hj => by
      by_contra h
      have := (g₂ i j).1 h
      omega) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at k₃
  have old : e₃ r' (m - g) = some (p, q) := by
    have h1 : LayerStages.put (fun _ _ => none) r' (m - g) p q r' (m - g) = some (p, q) := by
      simp [LayerStages.put]
    have h2 := z₂ r' (m - g) (by rw [h1]; simp)
    rw [z₃ _ _ (by rw [h2, h1]; simp), h2, h1]
  refine isHamiltonDecomposableInto_of_zigzag hC hd S₃ L₃ (hi := fun _ => m - g) (fun _ => even)
    (fun _ => by omega) (fun _ => by omega) (fun i j => ?_) (k := k) (by omega) (by omega)
    (by omega) (r := r) (Or.inr ⟨by omega, fun ε h1 h2 => last ε h1 (h2 r' (m - g) p q old)⟩)
  rw [f₃, g₂]
  omega

end start

/-- **Shared gaps, then a zigzag**: a step `a` with `n` tours, and six steps `L` that generate a
subgroup of `h` elements with `M` classes, and split it into three Hamilton cycles. See the head of
the file. -/
theorem isHamiltonDecomposableInto_of_rounds_zigzag_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) {g : ℕ} (g1 : 1 ≤ g) (room : g + 3 ≤ H.index)
    (odd : Odd (H.index - g)) (many : 3 * g + 8 ≤ (AddSubgroup.zmultiples a).index)
    (size : 6 * (AddSubgroup.zmultiples a).index + 17 ≤ Nat.card H + 18 * g ∨
      Odd ((AddSubgroup.zmultiples a).index - 3 * g) ∧
        6 * (AddSubgroup.zmultiples a).index + 11 ≤ Nat.card H + 18 * g)
    (par : Odd (AddSubgroup.zmultiples a).index ∨ Odd H.index ∧ ∃ x, x + x ∈ L)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s rfl
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  rw [Nat.card_eq_fintype_card] at size
  have key := isHamiltonDecomposableInto_of_rounds_zigzag (C := C) (m := m) h1
    (fun r r' h => h2 h) index g1 (by omega) (by rw [Nat.even_iff]; rw [Nat.odd_iff] at odd; omega)
    many size (Or.inr fun ε hε => ?_)
  · rwa [h3, ← hm] at key
  by_contra no
  push Not at no
  refine not_forall_flip hH (fun h => ?_) (s := s) ?_ hε fun d hd t => ?_
  · have : Fintype.card H = 1 := by
      rw [← Nat.card_eq_fintype_card, h, AddSubgroup.card_bot]
    omega
  · rw [index]
    exact par
  · have : (⨆ r, C r).Adj t (t + d) := by
      rw [h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
      exact Or.inr (by simpa using hd)
    obtain ⟨r, h⟩ := iSup_adj.1 this
    exact Bool.eq_not.2 (no r _ _ h).symm

end LayerStages
