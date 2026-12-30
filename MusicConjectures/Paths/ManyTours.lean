module

public import MusicConjectures.Paths.StepSetLayers

/-!
# Layers with any number of tours

`LayerStages.lean` joins layers that hold two Hamilton cycles each. Here a layer holds `k` cycles
without a common edge, and the number of layers is odd. The steps that go up from layer to layer
are already one cycle. In every gap between two layers each of the `k` cycles gives an edge on both
sides, and takes two of the steps up: then its copies are one cycle.

* `isHamiltonDecomposableInto_of_exchange`: the exchanges with all `k` cycles at once; if each
  colour is in one piece afterwards, there are `k + 1` Hamilton cycles.
* `HasPaths`: each cycle has two edges in a row such that the `k` pieces share no place, and none
  has its middle on an edge given beforehand.
* `HasPaths.fill`: the gaps are filled two at a time. By `Strands.one_or_one`, one of the two orders
  of the two edges keeps the steps up in one piece.
* `hasPaths_three`: three cycles on 19 places or more have such edges. The number 19 comes from
  the way of choosing them: a place taken rules out three middles at most, and the last cycle has
  to avoid six places.
* **`isHamiltonDecomposableInto_of_layers_three`**: a step `a`, and steps `L` that generate a
  subgroup of odd index 3 or more with 19 elements or more, whose graph splits into three Hamilton
  cycles. If `a` alone goes all round, the graph of `L` and `a` splits into four.

This way of joining an odd number of layers, with three paths of two edges and at least 19 places,
is in P. Wu and Q. Peng, *Hamilton decompositions of abelian Cayley graphs in all even valencies*
(preprint of December 2026, not refereed; we know of no confirmation of it), proof of Theorem 5.1
p. 13. The proof here is our own and does not rest on that preprint. For two cycles the method is
that of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant graphs*, Graphs Combin. 22
(2006) 331–340, Lemma 3.1 pp. 336–339.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

/-! ### Exchanges with several cycles at once -/

section exchange

variable {V : Type*} [Finite V] {k : ℕ} {G S : SimpleGraph V} {A g t : Fin k → SimpleGraph V}

omit [Finite V] in
theorem iSup_mem_insert {ι : Type*} [DecidableEq ι] (f : ι → SimpleGraph V) (a : ι) (R : Finset ι) :
    ⨆ r ∈ insert a R, f r = f a ⊔ ⨆ r ∈ R, f r := by
  ext v w
  simp [iSup_adj]

/-- What is left of `S` still has two neighbours everywhere. -/
theorem encard_exchange_iSup (hS : ∀ v, (S.neighborSet v).encard = 2)
    (dA : ∀ r r', r ≠ r' → Disjoint (A r) (A r')) (dS : ∀ r, Disjoint (A r) S)
    (hg : ∀ r, g r ≤ A r) (ht : ∀ r, t r ≤ S) (dt : ∀ r r', r ≠ r' → Disjoint (t r) (t r'))
    (e : ∀ r v, ((g r).neighborSet v).encard = ((t r).neighborSet v).encard) (R : Finset (Fin k))
    (v : V) : (((S \ ⨆ r ∈ R, t r) ⊔ ⨆ r ∈ R, g r).neighborSet v).encard = 2 := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using hS v
  | insert a R ha ih =>
    have h1 : t a ≤ (S \ ⨆ r ∈ R, t r) ⊔ ⨆ r ∈ R, g r := fun v w h => by
      refine Or.inl ⟨ht a h, fun h' => ?_⟩
      simp only [iSup_adj] at h'
      obtain ⟨r, hr, h'⟩ := h'
      exact disjoint_left.1 (dt a r (by rintro rfl; exact ha hr)) v w h h'
    have h2 : Disjoint ((S \ ⨆ r ∈ R, t r) ⊔ ⨆ r ∈ R, g r) (A a) := by
      rw [disjoint_left]
      rintro v w (h | h) h'
      · exact disjoint_left.1 (dS a) v w h' h.1
      · simp only [iSup_adj] at h
        obtain ⟨r, hr, h⟩ := h
        exact disjoint_left.1 (dA r a (by rintro rfl; exact ha hr)) v w (hg r h) h'
    have h3 : (S \ ⨆ r ∈ insert a R, t r) ⊔ ⨆ r ∈ insert a R, g r =
        ((S \ ⨆ r ∈ R, t r) ⊔ ⨆ r ∈ R, g r) \ t a ⊔ g a := by
      rw [iSup_mem_insert, iSup_mem_insert]
      ext v w
      have h4 : (⨆ r ∈ R, g r).Adj v w → ¬ (t a).Adj v w := fun h h' => by
        simp only [iSup_adj] at h
        obtain ⟨r, -, h⟩ := h
        exact disjoint_left.1 (dS r) v w (hg r h) (ht a h')
      simp only [sup_adj, sdiff_adj]
      tauto
    rw [h3, encard_exchange h2 h1 (hg a) v (e a v).symm, ih]

/-- **Exchanges with `k` cycles at once.** The graph `A r` gives the edges `g r` to `S` and takes
the edges `t r` of `S`. If all `k + 1` graphs are connected afterwards, they are Hamilton cycles.
-/
theorem isHamiltonDecomposableInto_of_exchange (hS : ∀ v, (S.neighborSet v).encard = 2)
    (hA : ∀ r v, ((A r).neighborSet v).encard = 2)
    (dA : ∀ r r', r ≠ r' → Disjoint (A r) (A r')) (dS : ∀ r, Disjoint (A r) S)
    (hg : ∀ r, g r ≤ A r) (ht : ∀ r, t r ≤ S) (dt : ∀ r r', r ≠ r' → Disjoint (t r) (t r'))
    (e : ∀ r v, ((g r).neighborSet v).encard = ((t r).neighborSet v).encard)
    (U : ∀ v w, G.Adj v w ↔ (∃ r, (A r).Adj v w) ∨ S.Adj v w)
    (cA : ∀ r, (A r \ g r ⊔ t r).Connected) (cS : ((S \ ⨆ r, t r) ⊔ ⨆ r, g r).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G (k + 1) := by
  have := cS.nonempty
  have ham : ∀ {K : SimpleGraph V}, K ≤ G → (∀ v, (K.neighborSet v).encard = 2) → K.Connected →
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G K := fun h1 h2 h3 =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  have dA' := fun {r r'} (h : r ≠ r') v w => disjoint_left.1 (dA r r' h) v w
  have dS' := fun r v w => disjoint_left.1 (dS r) v w
  have dt' := fun {r r'} (h : r ≠ r') v w => disjoint_left.1 (dt r r' h) v w
  have key : ∀ r, Disjoint ((S \ ⨆ r, t r) ⊔ ⨆ r, g r) (A r \ g r ⊔ t r) := fun r => by
    rw [disjoint_left]
    intro v w h h'
    simp only [sup_adj, sdiff_adj, iSup_adj, not_exists] at h h'
    rcases h with ⟨h1, h2⟩ | ⟨r', h1⟩ <;> rcases h' with ⟨h3, h4⟩ | h3
    · exact dS' r v w h3 h1
    · exact h2 r h3
    · by_cases hr : r' = r
      · subst hr; exact h4 h1
      · exact dA' hr v w (hg r' h1) h3
    · exact dS' r' v w (hg r' h1) (ht r h3)
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2
    ⟨Fin.cons ((S \ ⨆ r, t r) ⊔ ⨆ r, g r) fun r => A r \ g r ⊔ t r,
      PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨?_, ?_, ?_⟩⟩
  · refine Fin.cases ?_ fun r => ?_
    · refine ham (fun v w h => (U v w).2 ?_) (fun v => ?_) cS
      · simp only [Fin.cons_zero, sup_adj, sdiff_adj, iSup_adj] at h
        rcases h with h | ⟨r, h⟩
        exacts [Or.inr h.1, Or.inl ⟨r, hg r h⟩]
      · simpa using encard_exchange_iSup hS dA dS hg ht dt e Finset.univ v
    · refine ham (fun v w h => (U v w).2 ?_) (fun v => ?_) (cA r)
      · rcases h with h | h
        exacts [Or.inl ⟨r, h.1⟩, Or.inr (ht r h)]
      · exact (encard_exchange (dS r) (hg r) (ht r) v (e r v)).trans (hA r v)
  · intro i j
    refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun r' => ?_) j <;> intro h
    · exact absurd rfl h
    · exact key r'
    · exact (key r).symm
    · have hr : r ≠ r' := fun k => h (by rw [k])
      simp only [Fin.cons_succ]
      rw [disjoint_left]
      rintro v w (h1 | h1) (h2 | h2)
      · exact dA' hr v w h1.1 h2.1
      · exact dS' r v w h1.1 (ht r' h2)
      · exact dS' r' v w h2.1 (ht r h1)
      · exact dt' hr v w h1 h2
  · ext v w
    rw [U]
    simp only [iSup_adj, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, sup_adj, sdiff_adj]
    constructor
    · rintro ((h | ⟨r, h⟩) | ⟨r, h | h⟩)
      exacts [Or.inr h.1, Or.inl ⟨r, hg r h⟩, Or.inl ⟨r, h.1⟩, Or.inr (ht r h)]
    · rintro (⟨r, h⟩ | h)
      · by_cases h' : (g r).Adj v w
        exacts [Or.inl (Or.inr ⟨r, h'⟩), Or.inr ⟨r, Or.inl ⟨h, h'⟩⟩]
      · by_cases h' : ∃ r, (t r).Adj v w
        · obtain ⟨r, h'⟩ := h'; exact Or.inr ⟨r, Or.inr h'⟩
        · exact Or.inl (Or.inl ⟨h, h'⟩)

end exchange

variable {T : Type u} [AddCommGroup T] {m : ℕ} {B : Finset T}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T}

/-! ### All exchanges made -/

omit [AddCommGroup T] in
/-- The edges exchanged, as functions of the gap. If there is one gap only, what comes after it is
not used: there, two edges of the cycle with a common end take turns. -/
theorem State.exists_edges_of_pos {ι : Type*} {C : ι → SimpleGraph T} {e : ι → ℕ → Option (T × T)}
    (S : State C m B e σ) (hC : ∀ r v, ((C r).neighborSet v).encard = 2) (hm : 1 ≤ m)
    (full : ∀ r, ∀ g < m, e r g ≠ none) :
    ∃ p q : ι → ℕ → T, (∀ r, ∀ g < m, e r g = some (p r g, q r g)) ∧
      (∀ r g, (C r).Adj (p r g) (q r g)) ∧
      (∀ r g, s(p r g, q r g) ≠ s(p r (g + 1), q r (g + 1))) ∧
      ∀ r r', r ≠ r' → ∀ g < m, p r g ≠ p r' g ∧ p r g ≠ q r' g ∧ q r g ≠ p r' g ∧
        q r g ≠ q r' g := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · obtain rfl : m = 1 := by omega
    have ex : ∀ r, ∃ p q w, e r 0 = some (p, q) ∧ (C r).Adj p w ∧ q ≠ w := fun r => by
      obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (full r 0 (by omega))
      obtain ⟨y, z, hyz, hp⟩ := Set.encard_eq_two.1 (hC r p)
      have py : (C r).Adj p y := by rw [← mem_neighborSet, hp]; simp
      have pz : (C r).Adj p z := by rw [← mem_neighborSet, hp]; simp
      by_cases k : q = y
      exacts [⟨p, q, z, h, pz, k ▸ hyz⟩, ⟨p, q, y, h, py, k⟩]
    choose p q w h1 h3 h4 using ex
    refine ⟨fun r _ => p r, fun r g => if g % 2 = 0 then q r else w r, fun r g hg => ?_,
      fun r g => ?_, fun r g => ?_, fun r r' hr g hg => ?_⟩
    · obtain rfl : g = 0 := by omega
      simpa using h1 r
    · dsimp only
      split_ifs
      exacts [S.adj (h1 r), h3 r]
    · simp only [ne_eq, Sym2.congr_right]
      have := h4 r
      split_ifs <;> first | omega | tauto
    · obtain rfl : g = 0 := by omega
      simpa using S.apart hr (h1 r) (h1 r')
  · obtain ⟨p, q, h1, h3, h4, h5⟩ := S.exists_edges_of_two_le h2 full
    exact ⟨p, q, h1, h3, h4, fun r r' h g _ => h5 r r' h g⟩

/-- **All exchanges made, one steep tour**: `k + 1` Hamilton cycles. -/
theorem State.isHamiltonDecomposableInto_many [Finite T] {k : ℕ} {G : SimpleGraph T}
    {C : Fin k → SimpleGraph T} {e : Fin k → ℕ → Option (T × T)} (S : State C m B e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 1 ≤ m) (hs : s ≠ 0 ∨ 2 ≤ m)
    (full : ∀ r, ∀ g < m, e r g ≠ none) (hw : ∀ r, e r m = none) (h1 : One (up m s) σ) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) (k + 1) := by
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  obtain ⟨p, q, at', adj, turn, apart⟩ := S.exists_edges_of_pos deg hm full
  have hx : 2 ≤ m + 1 := by omega
  have ne : ∀ r g, p r g ≠ q r g := fun r g => (adj r g).ne
  have val : ∀ {g} (hg : g ≤ m) (t : T), pt m g t = (⟨g, Nat.lt_succ_of_le hg⟩, t) := fun hg t =>
    Prod.ext (Fin.ext (by simp [pt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hg)])) rfl
  refine isHamiltonDecomposableInto_of_exchange (S := steep (Equiv.addRight s) (m + 1))
    (A := fun r => flat (C r) (m + 1))
    (g := fun r => given (p r) (q r) (ne r) (m + 1)) (t := fun r => taken (p r) (q r) (m + 1))
    (encard_steep (τ := Equiv.addRight s)
      (hs.imp (fun h t h' => h (by simpa using h')) (by omega)) hx)
    (fun r v => ?_) (fun r r' h => ?_)
    (fun r => disjoint_flat_steep hx) (fun r => given_le (adj r)) (fun r => taken_le hx)
    (fun r r' h => ?_) (fun r => encard_given_eq_taken (turn r)) (fun v w => ?_)
    (fun r => connected_joined (hC r) hx (adj r)) ?_
  · rw [encard_flat]
    exact deg r v.2
  · rw [disjoint_left]
    exact fun v w h1 h2 => disjoint_left.1 (hd r r' h) _ _ h1.2 h2.2
  · rw [disjoint_left]
    rintro v w ⟨-, g, hg, h3, h4⟩ ⟨-, g', -, h3', h4'⟩
    obtain rfl : g = g' := by omega
    have := apart r r' h g (by omega)
    grind
  · simp only [flat, sup_adj, iSup_adj, exists_and_left]
  · set K := (steep (Equiv.addRight s) (m + 1) \ ⨆ r, taken (p r) (q r) (m + 1)) ⊔
      ⨆ r, given (p r) (q r) (ne r) (m + 1)
    have giv : ∀ r, ∀ g < m, ∀ i, i = g ∨ i = g + 1 →
        K.connectedComponentMk (pt m i (p r g)) = K.connectedComponentMk (pt m i (q r g)) := by
      intro r g hg i hi
      refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_))
      rw [iSup_adj, val (by omega), val (by omega)]
      exact ⟨r, rfl, g, by omega, hi, Or.inl ⟨rfl, rfl⟩⟩
    have all : ∀ i ≤ m, ∀ t,
        K.connectedComponentMk (pt m i t) = K.connectedComponentMk (pt m 0 0) :=
      fun i hi t => by
      refine S.const h1 (fun g t => K.connectedComponentMk (pt m g t)) (fun g hg t ht => ?_)
        (fun r g hg p' q' h => ?_) (fun t _ => ?_) (fun r p' q' h => by rw [hw] at h; cases h) hi t
      · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨?_, ?_⟩))
        · rw [val (by omega), val (by omega)]
          exact steep_adj_of_up hx (Or.inl ⟨rfl, rfl⟩)
        · rw [iSup_adj, val (by omega), val (by omega)]
          rintro ⟨r, -, g', -, h3, h4⟩
          simp only at h3 h4
          obtain rfl : g' = g := by omega
          have := ht r _ _ (at' r _ hg)
          tauto
      · rw [at' r g hg] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨giv r g hg g (Or.inl rfl), giv r g hg (g + 1) (Or.inr rfl)⟩
      · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨?_, ?_⟩))
        · rw [val le_rfl, val (by omega)]
          exact steep_adj_of_up hx (Or.inr ⟨rfl, rfl, rfl⟩)
        · rw [iSup_adj, val le_rfl, val (by omega)]
          rintro ⟨r, h2, g', -, h3, -⟩
          simp only at h2 h3
          rcases hs with hs | hs
          exacts [hs (by simpa using h2), by omega]
    have one : ∀ v, K.connectedComponentMk v = K.connectedComponentMk (pt m 0 0) := fun v => by
      obtain ⟨g, hg, t, rfl⟩ := exists_pt v
      exact all g hg t
    exact (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ((one v).trans (one w).symm),
      ⟨pt m 0 0⟩⟩

/-! ### Filling two gaps for all cycles -/

section fill

variable {ι : Type*} {C : ι → SimpleGraph T} {e : ι → ℕ → Option (T × T)}

omit [AddCommGroup T] in
/-- Each cycle has two edges in a row, `a r`, `b r`, `c r`, so that two cycles share no place, and
the middle `b r` is not on the edge `E r` of the cycle, if there is one. -/
def HasPaths [DecidableEq T] (C : ι → SimpleGraph T) : Prop :=
  ∀ E : ι → Option (T × T), (∀ r p q, E r = some (p, q) → (C r).Adj p q) →
    ∃ a b c : ι → T, (∀ r, (C r).Adj (a r) (b r) ∧ (C r).Adj (b r) (c r) ∧ a r ≠ c r ∧
      b r ∉ ends (E r)) ∧
      ∀ r r', r ≠ r' → ∀ x ∈ [a r, b r, c r], x ∉ [a r', b r', c r']

/-- Two more gaps are filled for all cycles. -/
theorem HasPaths.step [Fintype ι] [DecidableEq ι] [Finite T] [DecidableEq T] (H : HasPaths C)
    (S : State C m ∅ e σ) (h1 : One (up m s) σ) {g : ℕ} (hg : g + 1 < m)
    (he : ∀ r g', e r g' ≠ none ↔ g' < g) :
    ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧ ∀ r g', e' r g' ≠ none ↔ g' < g + 2 := by
  have no : ∀ r g', g ≤ g' → e r g' = none := fun r g' h => by
    by_contra h'
    have := (he r g').1 h'
    omega
  obtain ⟨a, b, c, h2, h3⟩ := H (fun r => if g = 0 then none else e r (g - 1)) fun r p q h => by
    split_ifs at h
    exact S.adj h
  -- the cycles of `R` are done
  suffices key : ∀ R : Finset ι, ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧
      (∀ r g', ¬ (r ∈ R ∧ (g' = g ∨ g' = g + 1)) → e' r g' = e r g') ∧
      ∀ r ∈ R, ∀ g', g' = g ∨ g' = g + 1 → ∃ p ∈ [a r, b r, c r], ∃ q ∈ [a r, b r, c r],
        e' r g' = some (p, q) by
    obtain ⟨e', σ', S', h1', k1, k2⟩ := key Finset.univ
    refine ⟨e', σ', S', h1', fun r g' => ?_⟩
    by_cases h : g' = g ∨ g' = g + 1
    · obtain ⟨p, -, q, -, h4⟩ := k2 r (Finset.mem_univ r) g' h
      rw [h4]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
      omega
    · rw [k1 r g' (by tauto), he]
      omega
  intro R
  induction R using Finset.induction_on with
  | empty => exact ⟨e, σ, S, h1, fun _ _ _ => rfl, by simp⟩
  | insert r R hr ih =>
    obtain ⟨e₁, σ₁, S₁, o₁, k1, k2⟩ := ih
    obtain ⟨hab, hbc, hac, hb⟩ := h2 r
    obtain ⟨u, w, huw, σ₂, S₂, o₂⟩ := S₁.pair_at o₁ hg
      (by rw [k1 r g (by tauto), no r g le_rfl]) (by rw [k1 r _ (by tauto), no r _ (by omega)])
      hab hbc hac (fun x hx g' hg' r' hr' p q h => by
        by_cases h4 : r' ∈ R
        · obtain ⟨p', hp, q', hq, h5⟩ := k2 r' h4 g' hg'
          rw [h5] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := h3 r r' hr'.symm x hx
          exact ⟨fun h => this (h ▸ hp), fun h => this (h ▸ hq)⟩
        · rw [k1 r' g' (by tauto), no r' g' (by omega)] at h; cases h)
      (fun g' p q hg' h => by
        rw [k1 r g' (by tauto)] at h
        rcases hg' with rfl | rfl
        · rw [no r _ (by omega)] at h; cases h
        · have : b r ≠ p ∧ b r ≠ q := by simpa [ends, h] using hb
          constructor <;> intro h' <;> rcases Sym2.eq_iff.1 h' with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> tauto)
      (by simp)
    refine ⟨_, σ₂, S₂, o₂, fun r' g' h => ?_, fun r' h' g' hg' => ?_⟩
    · rw [Finset.mem_insert] at h
      rw [← k1 r' g' (by tauto)]
      unfold LayerStages.put
      grind
    · by_cases h4 : r' = r
      · subst h4
        have hu : u ∈ [a r', b r', c r'] := by rcases huw with h | h <;> simp [h.1]
        have hw : w ∈ [a r', b r', c r'] := by rcases huw with h | h <;> simp [h.2]
        rcases hg' with rfl | rfl
        · exact ⟨u, hu, b r', by simp, by simp [LayerStages.put]⟩
        · exact ⟨b r', by simp, w, hw, by simp [LayerStages.put]⟩
      · obtain ⟨p, hp, q, hq, h5⟩ := k2 r' (Finset.mem_of_mem_insert_of_ne h' h4) g' hg'
        exact ⟨p, hp, q, hq, by simpa [LayerStages.put, h4] using h5⟩

/-- At the start the steps up are one tour, if `s` goes to every place. -/
theorem one_start (hs : ∀ t t' : T, ∃ k : ℕ, t' = t + k • s) :
    One (up m s) fun a => (a.1, !a.2) := by
  rintro P hP ⟨a, β⟩ ⟨a', β'⟩
  obtain ⟨g₁, h1, t, rfl⟩ := exists_pt a
  obtain ⟨g₂, h2, t', rfl⟩ := exists_pt a'
  exact (Level.start (ι := Bool) (m := m) (c := fun _ => (0 : T)) (fun _ => rfl)
    fun t t' _ => hs t t').same hP
    _ _ h1 h2 rfl

/-- **An even number of gaps is filled** for all cycles, after the first `g`, and the steps up stay
one tour. -/
theorem HasPaths.fill [Fintype ι] [Finite T] [DecidableEq T] (H : HasPaths C) {g : ℕ}
    (S : State C m ∅ e σ) (h1 : One (up m s) σ) (he : ∀ r g', e r g' ≠ none ↔ g' < g) (n : ℕ)
    (hn : g + 2 * n ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g', e r g' ≠ none ↔ g' < g + 2 * n := by
  classical
  induction n with
  | zero => exact ⟨e, σ, S, h1, he⟩
  | succ n ih =>
    obtain ⟨e, σ, S, h1, he⟩ := ih (by omega)
    exact H.step (g := g + 2 * n) S h1 (by omega) he

end fill

/-- **An odd number of layers**, with `k` cycles in each and one steep tour: `k + 1` Hamilton
cycles. -/
theorem HasPaths.isHamiltonDecomposableInto [Finite T] [DecidableEq T] {k : ℕ} {G : SimpleGraph T}
    {C : Fin k → SimpleGraph T} (H : HasPaths C)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {x : ℕ} (hx : 3 ≤ x) (odd : Odd x)
    (hs : ∀ t t' : T, ∃ k : ℕ, t' = t + k • s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) x ⊔ steep (Equiv.addRight s) x) (k + 1) := by
  obtain ⟨n, rfl⟩ := odd
  obtain ⟨e, σ, S, h1, he⟩ := H.fill (m := 2 * n) (g := 0) State.start
    (one_start hs) (by simp) n (by omega)
  exact S.isHamiltonDecomposableInto_many hC hd (by omega) (Or.inr (by omega))
    (fun r g hg => (he r g).2 (by omega))
    (fun r => by by_contra h; have := (he r _).1 h; omega) h1

/-! ### Three cycles on 19 places or more -/

omit [AddCommGroup T] in
/-- **Three cycles on 19 places or more** have the paths. The first path goes through an end of the
edge that the third one has to avoid, so that the two ends of that edge are ruled out already. -/
theorem hasPaths_three [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T}
    (hC : ∀ r v, ((C r).neighborSet v).encard = 2) (hT : 19 ≤ Fintype.card T) : HasPaths C := by
  intro E hE
  have two := fun r => card_ends (E r)
  -- the first path meets the edge `E 2`
  obtain ⟨a₀, b₀, c₀, h1, h2, h3, h4, h5⟩ : ∃ a b c, (C 0).Adj a b ∧ (C 0).Adj b c ∧ a ≠ c ∧
      b ∉ ends (E 0) ∧ ∀ p q, E 2 = some (p, q) → p ∈ ({a, b, c} : Finset T) := by
    rcases h : E 2 with _ | ⟨p, q⟩
    · obtain ⟨a, b, c, h1, h2, h3, -, -, -, h4, -⟩ := exists_three (hC 0) ∅ (ends (E 0))
        (by have := two 0; simp only [Finset.card_empty]; omega)
      exact ⟨a, b, c, h1, h2, h3, h4, by simp⟩
    · -- `p` and its two neighbours are three possible middles
      obtain ⟨x, y, hxy, hp⟩ := Set.encard_eq_two.1 (hC 0 p)
      have px : (C 0).Adj p x := by rw [← mem_neighborSet, hp]; simp
      have py : (C 0).Adj p y := by rw [← mem_neighborSet, hp]; simp
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ ({p, x, y} : Finset T), b ∉ ends (E 0) := by
        refine Finset.exists_mem_notMem_of_card_lt_card ?_
        have := two 0
        rw [Finset.card_eq_three.2 ⟨p, x, y, px.ne, py.ne, hxy, rfl⟩]
        omega
      have side : ∀ z, (C 0).Adj p z → ∃ c, (C 0).Adj z c ∧ p ≠ c := fun z hz => by
        obtain ⟨u, w, huw, hz'⟩ := Set.encard_eq_two.1 (hC 0 z)
        have zu : (C 0).Adj z u := by rw [← mem_neighborSet, hz']; simp
        have zw : (C 0).Adj z w := by rw [← mem_neighborSet, hz']; simp
        by_cases h : p = u
        exacts [⟨w, zw, fun h' => huw (h.symm.trans h')⟩, ⟨u, zu, h⟩]
      have fin : ∀ p' q', some (p, q) = some (p', q') → p' = p := fun p' q' h' => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h'; exact h'.1.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨x, b, y, px.symm, py, hxy, hb', fun p' q' h' => by simp [fin p' q' h']⟩
      · obtain ⟨c, hc, hpc⟩ := side b px
        exact ⟨p, b, c, px, hc, hpc, hb', fun p' q' h' => by simp [fin p' q' h']⟩
      · obtain ⟨c, hc, hpc⟩ := side b py
        exact ⟨p, b, c, py, hc, hpc, hb', fun p' q' h' => by simp [fin p' q' h']⟩
  have F0 : ({a₀, b₀, c₀} : Finset T).card ≤ 3 := Finset.card_le_three
  obtain ⟨a₁, b₁, c₁, k1, k2, k3, k4, k5, k6, k7, -⟩ := exists_three (hC 1) {a₀, b₀, c₀}
    (ends (E 1)) (by have := two 1; omega)
  have F1 : ({a₁, b₁, c₁} : Finset T).card ≤ 3 := Finset.card_le_three
  obtain ⟨a₂, b₂, c₂, l1, l2, l3, l4, l5, l6, -, l7⟩ := exists_three (hC 2)
    ({a₀, b₀, c₀} ∪ {a₁, b₁, c₁}) ∅
    (by have := Finset.card_union_le {a₀, b₀, c₀} {a₁, b₁, c₁}
        simp only [Finset.card_empty]
        omega)
  have l8 : b₂ ∉ ends (E 2) := by
    rcases h : E 2 with _ | ⟨p, q⟩
    · simp [ends]
    · have hp := h5 p q h
      have hpq := hE 2 p q h
      simp only [ends, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro rfl
        exact l5 (Finset.mem_union_left _ hp)
      · rintro rfl
        rcases l7 p hpq.symm with rfl | rfl
        exacts [l4 (Finset.mem_union_left _ hp), l6 (Finset.mem_union_left _ hp)]
  refine ⟨![a₀, a₁, a₂], ![b₀, b₁, b₂], ![c₀, c₁, c₂], ?_, ?_⟩
  · intro r
    fin_cases r
    exacts [⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k7⟩, ⟨l1, l2, l3, l8⟩]
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      at k4 k5 k6 l4 l5 l6
    have d₁ : ∀ x ∈ [a₀, b₀, c₀], x ∉ [a₁, b₁, c₁] := by simp; grind
    have d₂ : ∀ x ∈ [a₀, b₀, c₀], x ∉ [a₂, b₂, c₂] := by simp; grind
    have d₃ : ∀ x ∈ [a₁, b₁, c₁], x ∉ [a₂, b₂, c₂] := by simp; grind
    intro r r' hr x hx hx'
    fin_cases r <;> fin_cases r' <;> first
      | exact absurd rfl hr
      | exact d₁ x hx hx'
      | exact d₁ x hx' hx
      | exact d₂ x hx hx'
      | exact d₂ x hx' hx
      | exact d₃ x hx hx'
      | exact d₃ x hx' hx

/-! ### Groups -/

variable {A : Type u} [AddCommGroup A]

/-- If `a` generates the group, the first multiple of `a` in a subgroup generates the subgroup. -/
theorem zmultiples_index_nsmul [Finite A] {a : A} {H : AddSubgroup A}
    (ha : AddSubgroup.zmultiples a = ⊤) (s : H) (hs : (s : A) = H.index • a) :
    AddSubgroup.zmultiples s = ⊤ := by
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h5 : addOrderOf (s : A) = addOrderOf a / H.index := by
    rw [hs]
    exact addOrderOf_nsmul_of_dvd h0 (by
      rw [addOrderOf_eq_card_of_zmultiples_eq_top ha]; exact H.index_dvd_card)
  refine AddSubgroup.eq_top_of_card_eq _ ?_
  rw [Nat.card_zmultiples, ← AddSubgroup.addOrderOf_coe, h5,
    addOrderOf_eq_card_of_zmultiples_eq_top ha, ← H.index_mul_card,
    Nat.mul_div_cancel_left _ (by omega)]

/-- **Layers with three cycles**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_three [Finite A] {a : A} {L : Set A}
    {H : AddSubgroup A} (h0 : (0 : A) ∉ L) (hH : AddSubgroup.closure L = H)
    (ha : AddSubgroup.zmultiples a = ⊤) (odd : Odd H.index) (hx : 3 ≤ H.index)
    (hN : 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  have hg : AddSubgroup.closure (insert a L) = ⊤ := by
    rw [eq_top_iff, ← ha, AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.closure_mono (by simp)
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have hs : ∀ t t' : H, ∃ k : ℕ, t' = t + k • s := fun t t' => by
    obtain ⟨k, hk⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 (mem_multiples_iff_mem_zmultiples.2
      (zmultiples_index_nsmul ha s rfl ▸ AddSubgroup.mem_top (t' - t)))
    exact ⟨k, by rw [hk]; abel⟩
  have := (hasPaths_three (fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (h1 r)).2.2.1.2 v) (by rwa [← Nat.card_eq_fintype_card])).isHamiltonDecomposableInto h1
    (fun r r' h => h2 h) hx odd hs
  rwa [h3] at this

end LayerStages
