module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Merging two cycles across parallel edges

Two disjoint cycles, an edge `x y` of the first and an edge `x' y'` of the second, with `x` next to `x'` and `y`
next to `y'`: take the two edges off, and put `x x'` and `y y'` in. The result is one cycle through all the
vertices. The sets of vertices and of edges are recorded, so that the step can be repeated.

* `SimpleGraph.PathOn`, `SimpleGraph.CycleOn`: a path, a cycle, with a given set of vertices and of edges.
* `SimpleGraph.CycleOn.pathOn`: a cycle without one of its edges is a path.
* **`SimpleGraph.CycleOn.merge`**: the merged cycle.
* **`SimpleGraph.CycleOn.chain`**: a row of disjoint cycles, each with two marked edges, consecutive cycles
  being joined along the first marked edges or along the second, in turn.
* `SimpleGraph.CycleOn.isHamiltonian`: a cycle on all the vertices.

**Source.** The merge is folklore. The row is Case 1 of the proof of Lemma 3.3 of S. Bonvicini, T. Pisanski and
A. Žitnik, "On the Hamiltonian bicirculants", preprint, [arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1),
pp. 11–12, here one cycle at a time.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {E F : Set (Sym2 V)} {x y x' y' : V}

/-- A path from `x` to `y` with vertices `X` and edges `E`. -/
def PathOn (G : SimpleGraph V) (X : Set V) (E : Set (Sym2 V)) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ (∀ v, v ∈ p.support ↔ v ∈ X) ∧ ∀ e, e ∈ p.edges ↔ e ∈ E

/-- A cycle with vertices `X` and edges `E`. -/
def CycleOn (G : SimpleGraph V) (X : Set V) (E : Set (Sym2 V)) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (∀ w, w ∈ c.support ↔ w ∈ X) ∧ ∀ e, e ∈ c.edges ↔ e ∈ E

theorem PathOn.symm (h : PathOn G X E x y) : PathOn G X E y x := by
  obtain ⟨p, hp, hX, hE⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hX, by simpa using hE⟩

/-- Take off the edge that leaves `x` towards `y`. -/
private theorem pathOn_of_dart {v : V} (c : G.Walk v v) (hc : c.IsCycle) (hxy : G.Adj x y)
    (hd : (⟨(x, y), hxy⟩ : G.Dart) ∈ c.darts) :
    PathOn G {w | w ∈ c.support} ({e | e ∈ c.edges} \ {s(x, y)}) y x := by
  classical
  have hx : x ∈ c.support := c.dart_fst_mem_support_of_mem_darts hd
  have hc' := hc.rotate hx
  have hd' : (⟨(x, y), hxy⟩ : G.Dart) ∈ (c.rotate x hx).darts :=
    (c.rotate_darts x hx).mem_iff.2 hd
  have hs : ∀ w, w ∈ (c.rotate x hx).support ↔ w ∈ c.support := fun w => c.mem_support_rotate_iff x hx
  have he : ∀ e, e ∈ (c.rotate x hx).edges ↔ e ∈ c.edges := fun e => (c.rotate_edges x hx).mem_iff
  generalize c.rotate x hx = r at hc' hd' hs he
  cases r with
  | nil => simp at hd'
  | @cons _ w _ h p =>
    obtain ⟨hp, hnot⟩ := (Walk.cons_isCycle_iff p h).1 hc'
    have hw : w = y := by
      rw [Walk.darts_cons, List.mem_cons] at hd'
      rcases hd' with e | e
      · exact (congrArg (fun d : G.Dart => d.snd) e).symm
      · exfalso
        have h1 : x ∈ p.support.dropLast := by
          rw [← p.map_fst_darts]
          exact List.mem_map_of_mem (f := fun d : G.Dart => d.fst) e
        have h2 := hp.support_nodup
        rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support] at h2
        exact (List.nodup_append.1 h2).2.2 x h1 x (by simp) rfl
    subst hw
    refine ⟨p, hp, fun v => ?_, fun e => ?_⟩
    · rw [Set.mem_ofPred_eq, ← hs v, Walk.support_cons, List.mem_cons]
      exact ⟨.inr, fun h => h.elim (fun h => h ▸ p.end_mem_support) id⟩
    · rw [Set.mem_sdiff, Set.mem_ofPred_eq, ← he e, Walk.edges_cons, List.mem_cons, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨.inr h, fun e' => hnot (e' ▸ h)⟩, fun h => h.1.resolve_left h.2⟩

/-- A cycle without one of its edges is a path. -/
theorem CycleOn.pathOn (h : CycleOn G X E) (he : s(x, y) ∈ E) : PathOn G X (E \ {s(x, y)}) x y := by
  obtain ⟨v, c, hc, hX, hE⟩ := h
  obtain rfl : {w | w ∈ c.support} = X := Set.ext hX
  obtain rfl : {e | e ∈ c.edges} = E := Set.ext hE
  obtain ⟨⟨⟨a, b⟩, hab⟩, hd, hde⟩ := List.mem_map.1 (show s(x, y) ∈ c.edges from he)
  rcases Sym2.eq_iff.1 (show s(a, b) = s(x, y) from hde) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (pathOn_of_dart c hc hab hd).symm
  · rw [Sym2.eq_swap]
    exact pathOn_of_dart c hc hab hd

/-- Two disjoint paths, joined at both ends, form a cycle. -/
theorem PathOn.cycleOn (h : PathOn G X E x y) (h' : PathOn G Y F x' y') (hXY : Disjoint X Y)
    (hx : G.Adj x x') (hy : G.Adj y y') (hne : x ≠ y ∨ x' ≠ y') :
    CycleOn G (X ∪ Y) (E ∪ F ∪ {s(x, x'), s(y, y')}) := by
  obtain ⟨p, hp, hpX, hpE⟩ := h
  obtain ⟨q, hq, hqY, hqF⟩ := h'
  have hdis : ∀ {v}, v ∈ p.support → v ∈ q.support → False := fun hv hv' =>
    Set.disjoint_left.1 hXY ((hpX _).1 hv) ((hqY _).1 hv')
  have hr : (p.append (.cons hy q.reverse)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp.support_nodup, by simpa using hq.support_nodup, ?_⟩
    rintro v hv w hw rfl
    exact hdis hv (by simpa using hw)
  refine ⟨x', .cons hx.symm (p.append (.cons hy q.reverse)), (Walk.cons_isCycle_iff _ _).2 ⟨hr, ?_⟩,
    fun v => ?_, fun e => ?_⟩
  · rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append, List.mem_cons,
      List.mem_reverse]
    rintro (h | h | h)
    · exact hdis (p.fst_mem_support_of_mem_edges h) q.start_mem_support
    · rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · exact hdis p.end_mem_support q.start_mem_support
      · exact hne.elim (fun h => h h2) fun h => h h1
    · exact hdis p.start_mem_support (q.snd_mem_support_of_mem_edges h)
  · have := q.start_mem_support
    simp only [Walk.support_cons, Walk.support_append, List.mem_cons, List.mem_append, List.tail_cons,
      Walk.support_reverse, List.mem_reverse, Set.mem_union, ← hpX, ← hqY]
    exact ⟨fun h => h.elim (fun h => .inr (h ▸ this)) id, .inr⟩
  · simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_reverse, List.mem_cons, List.mem_append,
      List.mem_reverse, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, hpE, hqF,
      Sym2.eq_swap (a := x') (b := x)]
    tauto

/-- **Two disjoint cycles merge across a pair of parallel edges.** -/
theorem CycleOn.merge (h : CycleOn G X E) (h' : CycleOn G Y F) (hXY : Disjoint X Y) (he : s(x, y) ∈ E)
    (he' : s(x', y') ∈ F) (hx : G.Adj x x') (hy : G.Adj y y') :
    CycleOn G (X ∪ Y) (E \ {s(x, y)} ∪ F \ {s(x', y')} ∪ {s(x, x'), s(y, y')}) := by
  refine (h.pathOn he).cycleOn (h'.pathOn he') hXY hx hy (.inl ?_)
  rintro rfl
  obtain ⟨_, c, -, -, hE⟩ := h
  exact G.irrefl (c.adj_of_mem_edges ((hE _).2 he))

/-- **A row of disjoint cycles.** The cycle `j` has two different marked edges `e 0 j` and `e 1 j`; the cycles `j` and
`j + 1` are joined along the edges of index `j % 2`. The merged cycle keeps every edge that is not
marked, the second marked edge of the last cycle, and has the joining edges. -/
theorem CycleOn.chain {Z : ℕ → Set V} {D : ℕ → Set (Sym2 V)} {a b : ℕ → ℕ → V} {l : ℕ}
    (hc : ∀ j ≤ l, CycleOn G (Z j) (D j)) (hZ : ∀ i j, i < j → j ≤ l → Disjoint (Z i) (Z j))
    (hab : ∀ i < 2, ∀ j ≤ l, s(a i j, b i j) ∈ D j) (hne : ∀ j ≤ l, s(a 0 j, b 0 j) ≠ s(a 1 j, b 1 j))
    (ha : ∀ j < l, G.Adj (a (j % 2) j) (a (j % 2) (j + 1)))
    (hb : ∀ j < l, G.Adj (b (j % 2) j) (b (j % 2) (j + 1))) :
    ∃ E, CycleOn G {v | ∃ j ≤ l, v ∈ Z j} E ∧
      (∀ j ≤ l, ∀ e ∈ D j, e ≠ s(a 0 j, b 0 j) → e ≠ s(a 1 j, b 1 j) → e ∈ E) ∧
      s(a (l % 2) l, b (l % 2) l) ∈ E ∧
      ∀ j < l, s(a (j % 2) j, a (j % 2) (j + 1)) ∈ E ∧ s(b (j % 2) j, b (j % 2) (j + 1)) ∈ E := by
  induction l with
  | zero =>
    refine ⟨D 0, ?_, fun j hj e he _ _ => ?_, hab 0 (by omega) 0 le_rfl, fun j hj => absurd hj (by omega)⟩
    · have : {v | ∃ j ≤ 0, v ∈ Z j} = Z 0 := by ext v; simp
      rw [this]
      exact hc 0 le_rfl
    · obtain rfl : j = 0 := by omega
      exact he
  | succ l ih =>
    obtain ⟨E, hE, hkeep, hlast, hjoin⟩ := ih (fun j hj => hc j (by omega))
      (fun i j hij hj => hZ i j hij (by omega)) (fun i hi j hj => hab i hi j (by omega))
      (fun j hj => hne j (by omega)) (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    have hdis : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (Z (l + 1)) :=
      Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' =>
        Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
    have hsupp : ∀ {e : Sym2 V} {v : V}, e ∈ D (l + 1) → v ∈ e → v ∈ Z (l + 1) := by
      obtain ⟨_, c, -, hX, hD⟩ := hc (l + 1) le_rfl
      exact fun he hv => (hX _).1 (Walk.mem_support_of_mem_edges ((hD _).2 he) hv)
    have hsupp' : ∀ {j : ℕ}, j ≤ l → ∀ {e : Sym2 V} {v : V}, e ∈ D j → v ∈ e → v ∈ Z j := by
      intro j hj
      obtain ⟨_, c, -, hX, hD⟩ := hc j (by omega)
      exact fun he hv => (hX _).1 (Walk.mem_support_of_mem_edges ((hD _).2 he) hv)
    have hl2 : l % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm := hE.merge (hc (l + 1) le_rfl) hdis hlast (hab (l % 2) hl2 (l + 1) le_rfl) (ha l (by omega))
      (hb l (by omega))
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
    rw [hun]
    refine ⟨_, hm, ?_, ?_, ?_⟩
    · intro j hj e he h0 h1
      rcases Nat.lt_or_ge l j with h | h
      · obtain rfl : j = l + 1 := by omega
        refine .inl (.inr ⟨he, ?_⟩)
        rintro rfl
        rcases Nat.mod_two_eq_zero_or_one l with h' | h' <;> simp [h'] at h0 h1
      · refine .inl (.inl ⟨hkeep j h e he h0 h1, ?_⟩)
        rintro rfl
        have hv : a (l % 2) l ∈ Z j := hsupp' h he (by simp)
        have hv' : a (l % 2) l ∈ Z l := hsupp' le_rfl (hab _ hl2 l (by omega)) (by simp)
        rcases Nat.lt_or_ge j l with h2 | h2
        · exact Set.disjoint_left.1 (hZ j l h2 (by omega)) hv hv'
        · obtain rfl : j = l := by omega
          rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;> simp [h'] at h0 h1
    · refine .inl (.inr ⟨hab _ (Nat.mod_lt _ (by omega)) _ le_rfl, fun h => ?_⟩)
      have := hne (l + 1) le_rfl
      rcases Nat.mod_two_eq_zero_or_one l with h' | h'
      · rw [h', show (l + 1) % 2 = 1 by omega] at h
        exact this h.symm
      · rw [h', show (l + 1) % 2 = 0 by omega] at h
        exact this h
    · intro j hj
      rcases Nat.lt_or_ge j l with h | h
      · obtain ⟨h1, h2⟩ := hjoin j h
        have hz : ∀ i < 2, a i j ∈ Z j ∧ b i j ∈ Z j := fun i hi =>
          ⟨hsupp' h.le (hab i hi j (by omega)) (by simp), hsupp' h.le (hab i hi j (by omega)) (by simp)⟩
        have hz' := hab (l % 2) hl2 l (by omega)
        have hj2 : j % 2 < 2 := Nat.mod_lt _ (by omega)
        have key : ∀ {v w : V}, v ∈ Z j → s(v, w) ≠ s(a (l % 2) l, b (l % 2) l) := by
          intro v w hv he
          have : v ∈ Z l := hsupp' le_rfl hz' (he ▸ Sym2.mem_mk_left v w)
          exact Set.disjoint_left.1 (hZ j l h (by omega)) hv this
        exact ⟨.inl (.inl ⟨h1, key (hz _ hj2).1⟩), .inl (.inl ⟨h2, key (hz _ hj2).2⟩)⟩
      · obtain rfl : j = l := by omega
        exact ⟨.inr (by simp), .inr (by simp)⟩

/-- A cycle on all the vertices is a Hamilton cycle. -/
theorem CycleOn.isHamiltonian [Fintype V] [DecidableEq V] (h : CycleOn G Set.univ E) : G.IsHamiltonian := by
  obtain ⟨v, c, hc, hX, -⟩ := h
  exact ((Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support).2
    ⟨hc, fun w => (hX w).2 trivial⟩).isHamiltonian

end SimpleGraph
