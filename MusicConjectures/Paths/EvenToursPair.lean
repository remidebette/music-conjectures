module

public import MusicConjectures.Paths.OneEvenStep

/-!
# An even number of tours over an odd number of layers: a pair of edges is enough

A step `a` makes `n` tours over `M` layers, and each layer has three Hamilton cycles. If `n` is
even, `M` odd, and the layer has a colouring with two colours that every step of the layer changes
and that the first multiple `s` of `a` in the layer keeps, then one exchange in each gap between
two layers cannot leave one tour (`NoCommonColouring.lean` has the other case). One exchange more
is needed, from the last layer back to the first. `OneEvenStep.lean` makes it with a cycle that is
the tour of one step.

Here the cycle is any Hamilton cycle. What is asked is one edge `u v` of it that `s` moves to an
edge of the same cycle, passed the same way round, with `u` and `v` on two tours.

* `Level.joins_below`: one cycle joins tours in gaps that are empty; other gaps may be used.
* `exists_state_wrap_pair`: the exchanges. The first cycle joins two tours at `u v` in the last
  gap, then the others in the first gaps; the gaps that are left are filled two at a time.
* `isHamiltonDecomposableInto_of_even_pair`: the statement on the layers.
* **`isHamiltonDecomposableInto_of_even_pair_group`**: a step `a` with `n ≥ 4` tours, `n` even; six
  steps `L` that generate a subgroup `H` of 29 elements or more, with an odd number of classes,
  `n - 1` or more; three Hamilton cycles that share out the edges of `L` in `H`; and in the first
  one such an edge. Then the graph of all eight steps splits into four Hamilton cycles.

The statement does not say where such three cycles come from.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T}

section joins

variable {ι : Type*} [DecidableEq ι] [Fintype T] [DecidableEq T] {C : ι → SimpleGraph T} {r : ι}

/-- **One cycle joins `n` times**, in the gaps from `g` to `g + n - 1`, which are empty. What was
exchanged elsewhere stays, and each new edge goes from one tour to another. -/
theorem Level.joins_below (conn : (C r).Connected) (n : ℕ) :
    ∀ {g : ℕ} {e : ι → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool},
      State C m ∅ e σ → Level m ∅ s e σ c δ → g + n ≤ m →
      (∀ i j, g ≤ j → j < g + n → e i j = none) → n < count c →
      ∃ e' σ' c' δ', State C m ∅ e' σ' ∧ Level m ∅ s e' σ' c' δ' ∧
        count c' + n = count c ∧
        (∀ i j, e' i j ≠ none ↔ e i j ≠ none ∨ i = r ∧ g ≤ j ∧ j < g + n) ∧
        (∀ i j, e i j ≠ none → e' i j = e i j) ∧
        ∀ j p q, g ≤ j → j < g + n → e' r j = some (p, q) → c p ≠ c q := by
  induction n with
  | zero =>
    exact fun {g e σ c δ} S L _ _ _ =>
      ⟨e, σ, c, δ, S, L, rfl, fun i j => ⟨Or.inl, fun h => h.resolve_right (by omega)⟩,
        fun _ _ _ => rfl, fun j p q h h' => by omega⟩
  | succ n ih =>
    intro g e σ c δ S L hg h0 card
    obtain ⟨p, q, pq, ne⟩ := exists_cross (c := c) conn fun k => by
      have := count_le_one.2 k
      omega
    obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L.join S (g := g) (by omega)
      (fun i => h0 i g le_rfl (by omega)) pq ne
    have cg := count_glue ne
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, y₂, x₂⟩ := ih (g := g + 1) S₁ L₁ (by omega)
      (fun i j hj hj' => by
        simp only [LayerStages.put, show j ≠ g by omega, and_false, ite_false]
        exact h0 i j (by omega) (by omega)) (by omega)
    have at_g : e₂ r g = some (p, q) := by
      rw [y₂ r g (by simp [LayerStages.put])]
      simp [LayerStages.put]
    refine ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, by omega, fun i j => ?_, fun i j hj => ?_,
      fun j p' q' hj hj' h => ?_⟩
    · rw [f₂]
      by_cases k : i = r ∧ j = g
      · simp [LayerStages.put, k]
      · simp only [LayerStages.put, k, ite_false]
        refine or_congr_right (and_congr_right fun h => ?_)
        have : j ≠ g := fun h' => k ⟨h, h'⟩
        omega
    · have : ¬ (i = r ∧ j = g) := fun k => hj (k.1 ▸ k.2 ▸ h0 r g le_rfl (by omega))
      rw [y₂ i j (by simpa [LayerStages.put, this] using hj)]
      simp [LayerStages.put, this]
    · rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · rw [at_g] at h
        cases h
        exact ne
      · exact fun k => x₂ j p' q' lt (by omega) h (by simp only [glue, k])

end joins

/-! ### The exchanges -/

/-- **The exchanges, one of them in the last gap at a given edge.** There are `n ≥ 4` tours, `n`
even, and `m ≥ n - 2` gaps before the last, an even number too. The edge `u v` of the first cycle
goes from one tour to another. -/
theorem exists_state_wrap_pair [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 29 ≤ Fintype.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : (C 0).Connected) (n4 : 4 ≤ n)
    (evenn : Even n) (evenm : Even m) (hm : n ≤ m + 2) {u v : T} (uv : (C 0).Adj u v)
    (ne : ∀ k : ℕ, v ≠ u + k • s) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ (∀ r, ∀ g < m, e r g ≠ none) ∧
      e 0 m = some (u, v) ∧ (∀ r, r ≠ 0 → e r m = none) ∧
        ∀ p q, e 0 0 = some (p, q) → s(u + s, v + s) ≠ s(p, q) := by
  obtain ⟨h, rfl⟩ := evenn
  obtain ⟨j, rfl⟩ := evenm
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C (j + j) ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := j + j) hs fun t t' => (cls t t').1
  have ne' : l u ≠ l v := fun k => by
    obtain ⟨k', hk⟩ := (cls u v).1 k
    exact ne k' hk
  -- the join in the last gap
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (r := 0) (g := j + j) le_rfl (fun _ => rfl) uv ne'
  have c₁ := count_glue ne'
  -- the other joins, from the first gap on
  obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, y₂, x₂⟩ := L₁.joins_below conn (h + h - 2) (g := 0) S₁
    (by omega) (fun i g _ hg => by simp [LayerStages.put, show g ≠ j + j by omega]) (by omega)
  have o₂ := L₂.one (by omega)
  have f₂' : ∀ i g, e₂ i g ≠ none ↔ i = 0 ∧ (g = j + j ∨ g < h + h - 2) := fun i g => by
    rw [f₂]
    by_cases k : i = 0 ∧ g = j + j
    · simp [LayerStages.put, k]
    · simp only [LayerStages.put, k, ite_false, ne_eq, not_true_eq_false, false_or]
      omega
  have none₂ : ∀ i g, ¬ (i = 0 ∧ (g = j + j ∨ g < h + h - 2)) → e₂ i g = none := fun i g k => by
    by_contra k'
    exact k ((f₂' i g).1 k')
  have w₂ : e₂ 0 (j + j) = some (u, v) := by
    rw [y₂ 0 (j + j) (by simp [LayerStages.put])]
    simp [LayerStages.put]
  -- the gaps that are left, two at a time
  obtain ⟨e₃, σ₃, S₃, o₃, z₃, f₃, y₃⟩ := S₂.fill_run size (by simp) (deg 0) (j + 1 - h)
    (g := h + h - 2) o₂ (by omega) fun g _ _ => none₂ _ _ (by omega)
  obtain ⟨e₄, σ₄, S₄, o₄, z₄, f₄, y₄⟩ := S₃.fill_run size (by simp) (deg 1) j (g := 0) o₃
    (by omega) fun g _ _ => by
      rw [z₃ 1 (by decide)]
      exact none₂ _ _ (by simp)
  obtain ⟨e₅, σ₅, S₅, o₅, z₅, f₅, y₅⟩ := S₄.fill_run size (by simp) (deg 2) j (g := 0) o₄
    (by omega) fun g _ _ => by
      rw [z₄ 2 (by decide), z₃ 2 (by decide)]
      exact none₂ _ _ (by simp)
  have e0 : e₅ 0 = e₃ 0 := by rw [z₅ 0 (by decide), z₄ 0 (by decide)]
  have r1 : e₅ 1 = e₄ 1 := z₅ 1 (by decide)
  have keep : ∀ g, e₂ 0 g ≠ none → e₅ 0 g = e₂ 0 g := fun g k => by rw [e0, y₃ 0 g k]
  refine ⟨e₅, σ₅, S₅, o₅, fun r g hg => ?_, ?_, fun r hr => ?_, fun p q k k' => ?_⟩
  · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
    · rw [e0, f₃, f₂']
      simp only [true_and]
      omega
    · rw [r1, f₄]
      exact Or.inr ⟨by omega, by omega⟩
    · rw [f₅]
      exact Or.inr ⟨by omega, by omega⟩
  · rw [keep _ (by rw [w₂]; simp), w₂]
  · by_contra k
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    · rw [r1, ← ne_eq, f₄, z₃ 1 (by decide), f₂'] at k
      simp at k
      omega
    · rw [← ne_eq, f₅, z₄ 2 (by decide), z₃ 2 (by decide), f₂'] at k
      simp at k
      omega
  · rw [keep 0 ((f₂' 0 0).2 ⟨rfl, Or.inr (by omega)⟩)] at k
    have cross := x₂ 0 p q le_rfl (by omega) k
    have same : glue l u v (u + s) = glue l u v (v + s) :=
      by simp [glue, hs]
    rcases Sym2.eq_iff.1 k' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [cross same, cross same.symm]

/-- **An even number of tours over an odd number of layers, with a pair of edges**: `n ≥ 4` tours
and `m + 1` layers of 29 places or more, `n` and `m` even, `m ≥ n - 2`. The first cycle passes the
edge `u v` and its image by `s` the same way round, and `u`, `v` are on two tours. -/
theorem isHamiltonDecomposableInto_of_even_pair [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    {C : Fin 3 → SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (evenn : Even n) (n4 : 4 ≤ n) (evenm : Even m)
    (hm : n ≤ m + 2) (size : 29 ≤ Fintype.card T) {f : ℕ → T} {N : ℕ} {u v : T}
    (R : IsRun (C 0) f N) (d1 : Dir f N u v) (d2 : Dir f N (u + s) (v + s))
    (ne : ∀ k : ℕ, v ≠ u + k • s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have fac := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  obtain ⟨e, σ, S, o, full, w1, w2, first⟩ := exists_state_wrap_pair index size
    (fun r => (fac r).2.2.1.2) (fac 0).2.2.2 n4 evenn evenm hm (R.adj_of_dir d1) ne
  exact S.isHamiltonDecomposableInto_many_wrap hC hd (by omega) (Nat.even_iff.1 evenm) full w1 w2
    first o R d1 d2

/-! ### Groups -/

/-- **An even number of tours over an odd number of layers, with a pair of edges, from the layers to
the group.** The step `a` has `n ≥ 4` tours, `n` even. The steps `L` generate a subgroup `H` of 29
elements or more with an odd number of classes, `n - 1` or more, and the cycles `C` share out
their edges in `H`. The cycle `C 0` passes the edge `u v` and its image by the first multiple of
`a` in `H` the same way round, and `v - u` is no multiple of `a`. -/
theorem isHamiltonDecomposableInto_of_even_pair_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (even : Even (AddSubgroup.zmultiples a).index)
    (n4 : 4 ≤ (AddSubgroup.zmultiples a).index) (odd : Odd H.index)
    (le : (AddSubgroup.zmultiples a).index ≤ H.index + 1) (size : 29 ≤ Nat.card H)
    {C : Fin 3 → SimpleGraph H}
    (hC : PaperLib.SimpleGraph.IsHamiltonDecomposition (circulantGraph {t : H | (t : A) ∈ L}) C)
    {f : ℕ → H} {N : ℕ} {u v : H} (R : IsRun (C 0) f N) (d1 : Dir f N u v)
    (d2 : Dir f N (u + ⟨H.index • a, H.nsmul_index_mem a⟩) (v + ⟨H.index • a, H.nsmul_index_mem a⟩))
    (ne : ((v - u : H) : A) ∉ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  have gen : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index :=
    index_zmultiples_index_nsmul gen s rfl
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have key := isHamiltonDecomposableInto_of_even_pair (m := m) (s := s) h1 (fun r r' h => h2 h)
    index even n4 (by obtain ⟨x, hx⟩ := odd; exact ⟨x, by omega⟩) (by omega)
    (by rwa [← Nat.card_eq_fintype_card]) R d1 d2 fun k hk => ne (by
      rw [hk, add_sub_cancel_left, AddSubgroup.coe_nsmul]
      exact nsmul_mem (nsmul_mem (AddSubgroup.mem_zmultiples a) _) k)
  rwa [h3, ← hm] at key

end LayerStages
