module

public import KnownResults.Combinatorics.Graph.MergeCycles

/-!
# A cycle through a row of parts, in two strands

A row of disjoint parts of a graph. The first and the last part each have a path through all their vertices; each part
between them is covered by two disjoint paths, the two *strands*. If the ends match from one part to the next, all
of it closes up to one cycle.

* `SimpleGraph.PathOn.join`: two disjoint paths, joined by an edge.
* `SimpleGraph.exists_pathOn_strands`: the row without its last part is a path.
* **`SimpleGraph.exists_cycleOn_strands`**: the cycle through the row.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the Hamiltonian bicirculants", preprint,
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), Case 1 of the proof of Lemma 3.2, pp. 7–8, and "On the
hamiltonicity problem of bicirculants: a reduction to cyclic Haar graphs", preprint,
[arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Case 1 of the proof of Lemma 5.6, pp. 17–18. What is
common to their constructions is stated here for any graph.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {E F : Set (Sym2 V)} {x y x' y' : V}

/-- The same path, with another description of its vertices. -/
theorem PathOn.congr (h : PathOn G X E x y) (hXY : ∀ v, v ∈ Y ↔ v ∈ X) : PathOn G Y E x y := by
  rwa [Set.ext hXY]

/-- Two disjoint paths, joined by an edge from the end of the first to the start of the second. -/
theorem PathOn.join (h : PathOn G X E x y) (h' : PathOn G Y F x' y') (hXY : Disjoint X Y)
    (hy : G.Adj y x') : PathOn G (X ∪ Y) (E ∪ F ∪ {s(y, x')}) x y' := by
  obtain ⟨p, hp, hpX, hpE⟩ := h
  obtain ⟨q, hq, hqY, hqF⟩ := h'
  refine ⟨p.append (.cons hy q), ?_, fun v => ?_, fun e => ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp.support_nodup, by simpa using hq.support_nodup, ?_⟩
    rintro v hv w hw rfl
    exact Set.disjoint_left.1 hXY ((hpX _).1 hv) ((hqY _).1 (by simpa using hw))
  · simp only [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append, Set.mem_union, hpX, hqY]
  · simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff, hpE, hqF]
    tauto

variable {Z : ℕ → Set V} {a b a' b' : ℕ → V} {l : ℕ}

/-- **The row without its last part.** Part `j` is left at `a j` and `b j`, and part `j + 1` entered at `a' (j + 1)` and
`b' (j + 1)`. The edges of the first part and the joining edges are kept. -/
theorem exists_pathOn_strands {E₀ : Set (Sym2 V)} (hZ : ∀ i j, i < j → j ≤ l → Disjoint (Z i) (Z j))
    (h0 : PathOn G (Z 0) E₀ (a 0) (b 0))
    (hmid : ∀ j, 0 < j → j ≤ l → ∃ X Y E F, X ∪ Y = Z j ∧ Disjoint X Y ∧
      PathOn G X E (a' j) (a j) ∧ PathOn G Y F (b' j) (b j))
    (ha : ∀ j < l, G.Adj (a j) (a' (j + 1))) (hb : ∀ j < l, G.Adj (b j) (b' (j + 1))) :
    ∃ E, PathOn G {v | ∃ j ≤ l, v ∈ Z j} E (a l) (b l) ∧ E₀ ⊆ E ∧
      ∀ j < l, s(a j, a' (j + 1)) ∈ E ∧ s(b j, b' (j + 1)) ∈ E := by
  induction l with
  | zero =>
    have : {v | ∃ j ≤ 0, v ∈ Z j} = Z 0 := by ext v; simp
    exact ⟨E₀, this ▸ h0, subset_rfl, fun j hj => absurd hj (by omega)⟩
  | succ l ih =>
    obtain ⟨E, hE, hE0, hEj⟩ := ih (fun i j hij hj => hZ i j hij (by omega)) (fun j h1 h2 => hmid j h1 (by omega))
      (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    obtain ⟨X, Y, E1, E2, hXY, hdis, hX, hY⟩ := hmid (l + 1) (by omega) le_rfl
    have hD : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (X ∪ Y) := hXY ▸
      Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' =>
        Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
    obtain ⟨hD1, hD2⟩ := Set.disjoint_union_right.1 hD
    have h1 := hE.join hY hD2 (hb l (by omega))
    have h2 := hX.symm.join h1 (Set.disjoint_union_right.2 ⟨hD1.symm, hdis⟩) (ha l (by omega)).symm
    have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = X ∪ ({v | ∃ j ≤ l, v ∈ Z j} ∪ Y) := by
      rw [Set.union_left_comm, hXY]
      ext v
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases Nat.lt_or_ge l j with h | h
        · obtain rfl : j = l + 1 := by omega
          exact .inr hv
        · exact .inl ⟨j, h, hv⟩
      · rintro (⟨j, hj, hv⟩ | hv)
        · exact ⟨j, by omega, hv⟩
        · exact ⟨l + 1, le_rfl, hv⟩
    rw [← hun] at h2
    refine ⟨_, h2, fun e he => .inl (.inr (.inl (.inl (hE0 he)))), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j l with h | h
    · exact ⟨.inl (.inr (.inl (.inl (hEj j h).1))), .inl (.inr (.inl (.inl (hEj j h).2)))⟩
    · obtain rfl : j = l := by omega
      exact ⟨.inr Sym2.eq_swap, .inl (.inr (.inr rfl))⟩

/-- **A cycle through a row of parts.** The first and the last part each have a path through all their vertices, the
others are covered by two disjoint strands, and the ends match. The edges of the first and the last part, and the
joining edges, are kept. -/
theorem exists_cycleOn_strands {E₀ F : Set (Sym2 V)} (hZ : ∀ i j, i < j → j ≤ l + 1 → Disjoint (Z i) (Z j))
    (h0 : PathOn G (Z 0) E₀ (a 0) (b 0))
    (hmid : ∀ j, 0 < j → j ≤ l → ∃ X Y E F, X ∪ Y = Z j ∧ Disjoint X Y ∧
      PathOn G X E (a' j) (a j) ∧ PathOn G Y F (b' j) (b j))
    (hlast : PathOn G (Z (l + 1)) F (a' (l + 1)) (b' (l + 1)))
    (ha : ∀ j ≤ l, G.Adj (a j) (a' (j + 1))) (hb : ∀ j ≤ l, G.Adj (b j) (b' (j + 1)))
    (hne : a' (l + 1) ≠ b' (l + 1)) :
    ∃ E, CycleOn G {v | ∃ j ≤ l + 1, v ∈ Z j} E ∧ E₀ ⊆ E ∧ F ⊆ E ∧
      ∀ j ≤ l, s(a j, a' (j + 1)) ∈ E ∧ s(b j, b' (j + 1)) ∈ E := by
  obtain ⟨E, hE, hE0, hEj⟩ := exists_pathOn_strands (l := l) (fun i j hij hj => hZ i j hij (by omega)) h0 hmid
    (fun j hj => ha j hj.le) (fun j hj => hb j hj.le)
  have hD : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (Z (l + 1)) :=
    Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' => Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
  have hc := hE.cycleOn hlast hD (ha l le_rfl) (hb l le_rfl) (.inr hne)
  have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ Z j} ∪ Z (l + 1) := by
    ext v
    constructor
    · rintro ⟨j, hj, hv⟩
      rcases Nat.lt_or_ge l j with h | h
      · obtain rfl : j = l + 1 := by omega
        exact .inr hv
      · exact .inl ⟨j, h, hv⟩
    · rintro (⟨j, hj, hv⟩ | hv)
      · exact ⟨j, by omega, hv⟩
      · exact ⟨l + 1, le_rfl, hv⟩
  rw [← hun] at hc
  refine ⟨_, hc, fun e he => .inl (.inl (hE0 he)), fun e he => .inl (.inr he), fun j hj => ?_⟩
  rcases Nat.lt_or_ge j l with h | h
  · exact ⟨.inl (.inl (hEj j h).1), .inl (.inl (hEj j h).2)⟩
  · obtain rfl : j = l := by omega
    exact ⟨.inr (by simp), .inr (by simp)⟩

end SimpleGraph
