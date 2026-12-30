module

public import MusicConjectures.Paths.SharedGaps
public import MusicConjectures.Paths.FreeSquares
public import MusicConjectures.Paths.ThreeTours

/-!
# Two steps that lead to the same layer

A step `x` and a set `L` of steps: the subgroup `H` that `L` generates cuts the group into layers,
and `x` leads from each layer to the next. In the other files on layers, `L` holds all the steps but
`x`. Here two steps `x 0` and `x 1` lead to the same layer, and `L` holds four steps, that is two
steps and their opposites. They give two Hamilton cycles on `H`, the *flat* cycles.

The notes that a step `x j` leads through, up and up, are its *tours*: there is one tour for each
class of the multiples of `x j`. To make one cycle of them, take a flat cycle, an edge of it on a
layer, and the same edge on the next layer, and exchange them with the two steps `x j` between their
ends. Each flat cycle does so once in each gap between two layers. The gaps are shared: in the first
`μ 0` the exchanges are made with `x 0`, in the others with `x 1`.

* `State.fill_rest`, `exists_state_of_fits`: the tours of one step become one in its `μ j` gaps, and
  all these gaps are used (`LayerStages.Fits`).
* `exists_edges_of_windows`: the two lists of edges are put one after the other.
* `State.connected_window`: a step is not exchanged outside its gaps, and leads back to them.
* `isHamiltonDecomposableInto_of_two_families`: exchanges between two families of graphs.
* **`isHamiltonDecomposableInto_of_two_up`**: the graph of `L`, `x 0` and `x 1` splits into four
  Hamilton cycles, if the gaps can be shared so that both steps fit.

Two steps with `n` and `n'` tours fit if `H` has `n + n' + 7` classes or more (`exists_fits`).
If the two flat cycles make joins in the same gaps (`SharedGaps.lean`), half of `n + n' + 38` is
enough.
Example: the steps 3, 87, 14 and 28 on 630 notes. The steps 14 and 28 generate the multiples of 14,
with 14 classes; 87 - 3 is one of them; and the steps 3 and 87 have 3 classes each.
`EightNeighboursShared.lean` has the version for eight steps on a note clock.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

/-! ### Exchanges between two families of graphs -/

section exchange

variable {V : Type*} [Finite V] {k l : ℕ} {G : SimpleGraph V} {S : Fin l → SimpleGraph V}
  {A : Fin k → SimpleGraph V} {g t : Fin l → Fin k → SimpleGraph V}

/-- **Exchanges between two families.** `A r` gives the edges `g j r` to `S j` and takes the edges
`t j r` of `S j`. If all the graphs are connected afterwards, they are Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_families (hS : ∀ j v, ((S j).neighborSet v).encard = 2)
    (hA : ∀ r v, ((A r).neighborSet v).encard = 2)
    (dS : ∀ j j', j ≠ j' → Disjoint (S j) (S j')) (dA : ∀ r r', r ≠ r' → Disjoint (A r) (A r'))
    (dAS : ∀ r j, Disjoint (A r) (S j)) (hg : ∀ j r, g j r ≤ A r) (ht : ∀ j r, t j r ≤ S j)
    (dg : ∀ r j j', j ≠ j' → Disjoint (g j r) (g j' r))
    (dt : ∀ j r r', r ≠ r' → Disjoint (t j r) (t j r'))
    (e : ∀ j r v, ((g j r).neighborSet v).encard = ((t j r).neighborSet v).encard)
    (U : ∀ v w, G.Adj v w ↔ (∃ r, (A r).Adj v w) ∨ ∃ j, (S j).Adj v w)
    (cA : ∀ r, ((A r \ ⨆ j, g j r) ⊔ ⨆ j, t j r).Connected)
    (cS : ∀ j, ((S j \ ⨆ r, t j r) ⊔ ⨆ r, g j r).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G (l + k) := by
  have ham : ∀ {K : SimpleGraph V}, K ≤ G → (∀ v, (K.neighborSet v).encard = 2) → K.Connected →
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G K := fun h1 h2 h3 => by
    have := h3.nonempty
    exact PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  have dA' := fun {r r'} (h : r ≠ r') v w => disjoint_left.1 (dA r r' h) v w
  have dS' := fun {j j'} (h : j ≠ j') v w => disjoint_left.1 (dS j j' h) v w
  have dAS' := fun r j v w => disjoint_left.1 (dAS r j) v w
  have dg' := fun r {j j'} (h : j ≠ j') v w => disjoint_left.1 (dg r j j' h) v w
  have dt' := fun j {r r'} (h : r ≠ r') v w => disjoint_left.1 (dt j r r' h) v w
  have mixed : ∀ j r, Disjoint ((S j \ ⨆ r, t j r) ⊔ ⨆ r, g j r)
      ((A r \ ⨆ j, g j r) ⊔ ⨆ j, t j r) := fun j r => by
    rw [disjoint_left]
    intro v w h h'
    simp only [sup_adj, sdiff_adj, iSup_adj, not_exists] at h h'
    rcases h with ⟨h1, h2⟩ | ⟨r', h1⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨j', h3⟩
    · exact dAS' r j v w h3 h1
    · by_cases hj : j' = j
      · subst hj; exact h2 r h3
      · exact dS' hj v w (ht j' r h3) h1
    · by_cases hr : r' = r
      · subst hr; exact h4 j h1
      · exact dA' hr v w (hg j r' h1) h3
    · exact dAS' r' j' v w (hg j r' h1) (ht j' r h3)
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2
    ⟨Fin.addCases (motive := fun _ => SimpleGraph V)
      (fun j => (S j \ ⨆ r, t j r) ⊔ ⨆ r, g j r) fun r => (A r \ ⨆ j, g j r) ⊔ ⨆ j, t j r,
      PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨?_, ?_, ?_⟩⟩
  · refine Fin.addCases (fun j => ?_) fun r => ?_
    · rw [Fin.addCases_left]
      refine ham (fun v w h => (U v w).2 ?_) (fun v => ?_) (cS j)
      · simp only [sup_adj, sdiff_adj, iSup_adj] at h
        rcases h with h | ⟨r, h⟩
        exacts [Or.inr ⟨j, h.1⟩, Or.inl ⟨r, hg j r h⟩]
      · simpa using encard_exchange_iSup (hS j) dA (fun r => dAS r j) (hg j) (ht j) (dt j) (e j)
          Finset.univ v
    · rw [Fin.addCases_right]
      refine ham (fun v w h => (U v w).2 ?_) (fun v => ?_) (cA r)
      · simp only [sup_adj, sdiff_adj, iSup_adj] at h
        rcases h with h | ⟨j, h⟩
        exacts [Or.inl ⟨r, h.1⟩, Or.inr ⟨j, ht j r h⟩]
      · simpa using encard_exchange_iSup (hA r) dS (fun j => (dAS r j).symm) (fun j => ht j r)
          (fun j => hg j r) (dg r) (fun j v => (e j r v).symm) Finset.univ v
  · intro i i'
    refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;>
      refine Fin.addCases (fun j' => ?_) (fun r' => ?_) i' <;> intro h
    · have hj : j ≠ j' := fun k => h (by rw [k])
      simp only [Fin.addCases_left]
      rw [disjoint_left]
      intro v w h h'
      simp only [sup_adj, sdiff_adj, iSup_adj] at h h'
      rcases h with ⟨h1, -⟩ | ⟨r, h1⟩ <;> rcases h' with ⟨h2, -⟩ | ⟨r', h2⟩
      · exact dS' hj v w h1 h2
      · exact dAS' r' j v w (hg j' r' h2) h1
      · exact dAS' r j' v w (hg j r h1) h2
      · by_cases hr : r = r'
        · subst hr; exact dg' r hj v w h1 h2
        · exact dA' hr v w (hg j r h1) (hg j' r' h2)
    · simp only [Fin.addCases_left, Fin.addCases_right]
      exact mixed j r'
    · simp only [Fin.addCases_left, Fin.addCases_right]
      exact (mixed j' r).symm
    · have hr : r ≠ r' := fun k => h (by rw [k])
      simp only [Fin.addCases_right]
      rw [disjoint_left]
      intro v w h h'
      simp only [sup_adj, sdiff_adj, iSup_adj] at h h'
      rcases h with ⟨h1, -⟩ | ⟨j, h1⟩ <;> rcases h' with ⟨h2, -⟩ | ⟨j', h2⟩
      · exact dA' hr v w h1 h2
      · exact dAS' r j' v w h1 (ht j' r' h2)
      · exact dAS' r' j v w h2 (ht j r h1)
      · by_cases hj : j = j'
        · subst hj; exact dt' j hr v w h1 h2
        · exact dS' hj v w (ht j r h1) (ht j' r' h2)
  · ext v w
    rw [U]
    simp only [iSup_adj]
    constructor
    · rintro ⟨i, h⟩
      revert h
      refine Fin.addCases (fun j => ?_) (fun r => ?_) i <;> intro h
      · simp only [Fin.addCases_left, sup_adj, sdiff_adj, iSup_adj] at h
        rcases h with h | ⟨r, h⟩
        exacts [Or.inr ⟨j, h.1⟩, Or.inl ⟨r, hg j r h⟩]
      · simp only [Fin.addCases_right, sup_adj, sdiff_adj, iSup_adj] at h
        rcases h with h | ⟨j, h⟩
        exacts [Or.inl ⟨r, h.1⟩, Or.inr ⟨j, ht j r h⟩]
    · rintro (⟨r, h⟩ | ⟨j, h⟩)
      · by_cases h' : ∃ j, (g j r).Adj v w
        · obtain ⟨j, h'⟩ := h'
          refine ⟨Fin.castAdd k j, ?_⟩
          simp only [Fin.addCases_left, sup_adj, iSup_adj]
          exact Or.inr ⟨r, h'⟩
        · refine ⟨Fin.natAdd l r, ?_⟩
          simp only [Fin.addCases_right, sup_adj, sdiff_adj, iSup_adj]
          exact Or.inl ⟨h, h'⟩
      · by_cases h' : ∃ r, (t j r).Adj v w
        · obtain ⟨r, h'⟩ := h'
          refine ⟨Fin.natAdd l r, ?_⟩
          simp only [Fin.addCases_right, sup_adj, iSup_adj]
          exact Or.inr ⟨j, h'⟩
        · refine ⟨Fin.castAdd k j, ?_⟩
          simp only [Fin.addCases_left, sup_adj, sdiff_adj, iSup_adj]
          exact Or.inl ⟨h, h'⟩

end exchange

/-! ### The gaps of one of the two steps -/

section windows

variable {T : Type*} {x : ℕ} {W : ℕ → Prop} {p q : ℕ → T}

/-- The edges `p g, q g` on the two layers next to the gap `g`, for the gaps in `W`. -/
def rungs (W : ℕ → Prop) (p q : ℕ → T) (hpq : ∀ g, p g ≠ q g) (x : ℕ) :
    SimpleGraph (Fin x × T) where
  Adj v w := v.1 = w.1 ∧ ∃ g, W g ∧ g + 1 < x ∧ (v.1.val = g ∨ v.1.val = g + 1) ∧
    (v.2 = p g ∧ w.2 = q g ∨ v.2 = q g ∧ w.2 = p g)
  symm := ⟨by rintro v w ⟨h, g, h0, h1, h2, h3⟩; exact ⟨h.symm, g, h0, h1, h ▸ h2, by tauto⟩⟩
  loopless := ⟨by
    rintro v ⟨-, g, -, -, -, h | h⟩
    · exact hpq g (h.1.symm.trans h.2)
    · exact hpq g (h.2.symm.trans h.1)⟩

/-- The steps up from `p g` and `q g` in the gap `g`, for the gaps in `W`. -/
def rails (W : ℕ → Prop) (p q : ℕ → T) (x : ℕ) : SimpleGraph (Fin x × T) where
  Adj v w := v.2 = w.2 ∧ ∃ g, W g ∧ g + 1 < x ∧
    (v.1.val = g ∧ w.1.val = g + 1 ∨ v.1.val = g + 1 ∧ w.1.val = g) ∧ (v.2 = p g ∨ v.2 = q g)
  symm := ⟨by rintro v w ⟨h, g, h0, h1, h2, h3⟩; exact ⟨h.symm, g, h0, h1, by tauto, h ▸ h3⟩⟩
  loopless := ⟨by rintro v ⟨-, g, -, -, h, -⟩; omega⟩

variable {hpq : ∀ g, p g ≠ q g}

theorem encard_rungs_eq_rails (hne : ∀ g, s(p g, q g) ≠ s(p (g + 1), q (g + 1)))
    (v : Fin x × T) : ((rungs W p q hpq x).neighborSet v).encard =
      ((rails W p q x).neighborSet v).encard := by
  classical
  obtain ⟨i, t⟩ := v
  set D : Set ℕ := {g | W g ∧ g + 1 < x ∧ (i.val = g ∨ i.val = g + 1) ∧ (t = p g ∨ t = q g)}
  have h1 : (rungs W p q hpq x).neighborSet (i, t) =
      (fun g => (i, if t = p g then q g else p g)) '' D := by
    ext ⟨j, s⟩
    simp only [mem_neighborSet, rungs, Set.mem_image, Prod.mk.injEq, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, g, h0, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨g, ⟨h0, h1, h2, Or.inl rfl⟩, rfl, by simp⟩
      · exact ⟨g, ⟨h0, h1, h2, Or.inr rfl⟩, rfl, by simp [(hpq g).symm]⟩
    · rintro ⟨g, ⟨h0, h1, h2, h3⟩, rfl, rfl⟩
      refine ⟨rfl, g, h0, h1, h2, ?_⟩
      split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h3.resolve_left h, rfl⟩
  have h2 : D = (fun w : Fin x × T => min i.val w.1.val) '' (rails W p q x).neighborSet (i, t) := by
    ext g
    simp only [mem_neighborSet, rails, Set.mem_image, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2 | h2, h3⟩
      · exact ⟨(⟨g + 1, h1⟩, t), ⟨rfl, g, h0, h1, Or.inl ⟨h2, rfl⟩, h3⟩, by simp; omega⟩
      · exact ⟨(⟨g, by omega⟩, t), ⟨rfl, g, h0, h1, Or.inr ⟨h2, rfl⟩, h3⟩, by simp; omega⟩
    · rintro ⟨w, ⟨-, g', h0, h1, h2, h3⟩, rfl⟩
      have : min i.val w.1.val = g' := by omega
      rw [this]
      exact ⟨h0, h1, by omega, h3⟩
  rw [h1, Set.InjOn.encard_image, h2, Set.InjOn.encard_image]
  · rintro ⟨j, s⟩ ⟨rfl, g, -, h1, h2, -⟩ ⟨j', s'⟩ ⟨rfl, g', -, h1', h2', -⟩ h
    simp only at h h2 h2'
    ext
    · simp only; omega
    · rfl
  · rintro g ⟨-, h1, h2, h3⟩ g' ⟨-, h1', h2', h3'⟩ h
    simp only [Prod.mk.injEq, true_and] at h
    have key : ∀ g, (t = p g ∨ t = q g) → s(p g, q g) = s(t, if t = p g then q g else p g) := by
      intro g hg
      split_ifs with h
      · rw [h]
      · rw [hg.resolve_left h, Sym2.eq_swap]
    have e : s(p g, q g) = s(p g', q g') := by rw [key g h3, key g' h3', h]
    by_contra hgg
    obtain h4 | h4 : g' = g + 1 ∨ g = g' + 1 := by omega
    · subst h4; exact hne g e
    · subst h4; exact hne g' e.symm

end windows

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T}

/-- **One tour outside its window too.** The exchanges are made in the gaps from `lo` to `lo + μ`.
Outside, the steps up lead from the last layer of the window back to the first, moved by `s`. -/
theorem State.connected_window {ι : Type*} {C : ι → SimpleGraph T} {μ lo : ℕ}
    {e : ι → ℕ → Option (T × T)} {σ : (Fin (μ + 1) × T) × Bool → (Fin (μ + 1) × T) × Bool}
    (S : State C μ ∅ e σ) (h1 : One (up μ s) σ) (top : ∀ r, e r μ = none)
    {K : SimpleGraph (Fin (m + 1) × T)}
    (vert : ∀ g < μ, ∀ t, (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) →
      K.Reachable (pt m (lo + g) t) (pt m (lo + (g + 1)) t))
    (rung : ∀ r g p q, g < μ → e r g = some (p, q) → ∀ i, i = g ∨ i = g + 1 →
      K.Reachable (pt m (lo + i) p) (pt m (lo + i) q))
    (wrap : ∀ t, K.Reachable (pt m (lo + μ) t) (pt m lo (t + s)))
    (out : ∀ g ≤ m, ∀ t, ∃ i ≤ μ, ∃ t', K.Reachable (pt m g t) (pt m (lo + i) t')) :
    K.Connected := by
  have all : ∀ i ≤ μ, ∀ t, K.connectedComponentMk (pt m (lo + i) t) =
      K.connectedComponentMk (pt m (lo + 0) 0) := fun i hi t =>
    S.const h1 (fun g t => K.connectedComponentMk (pt m (lo + g) t))
      (fun g hg t ht => ConnectedComponent.sound (vert g hg t ht))
      (fun r g hg p q h => ⟨ConnectedComponent.sound (rung r g p q hg h g (Or.inl rfl)),
        ConnectedComponent.sound (rung r g p q hg h (g + 1) (Or.inr rfl))⟩)
      (fun t _ => ConnectedComponent.sound (wrap t))
      (fun r p q h => by rw [top] at h; cases h) hi t
  have one : ∀ v, K.connectedComponentMk v = K.connectedComponentMk (pt m (lo + 0) 0) := fun v => by
    obtain ⟨g, hg, t, rfl⟩ := exists_pt v
    obtain ⟨i, hi, t', h⟩ := out g hg t
    exact (ConnectedComponent.sound h).trans (all i hi t')
  exact (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ((one v).trans (one w).symm),
    ⟨pt m 0 0⟩⟩

/-! ### All the gaps of one step -/

section fill

variable {C : Fin 2 → SimpleGraph T}

/-- **The rest is filled**: one cycle is exchanged in the gaps from 2 to `c`, the other in those
from `a` to `b`, and the gaps that are left come in pairs. The first edge of each cycle has an end
outside the places `E` given for it. -/
theorem State.fill_rest [Fintype T] [DecidableEq T] (size : 29 ≤ Fintype.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) {e : Fin 2 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (h1 : One (up m s) σ) {r r' : Fin 2} (rr' : r' ≠ r) {a b c : ℕ} (c2 : 2 ≤ c) (cm : c ≤ m)
    (a2 : 2 ≤ a) (ab : a ≤ b) (bm : b ≤ m) (ea : Even a) (eb : Even (m - b)) (ec : Even (m - c))
    (he : ∀ i j, e i j ≠ none ↔ i = r' ∧ 2 ≤ j ∧ j < c ∨ i = r ∧ a ≤ j ∧ j < b)
    {E : Fin 2 → Finset T} (cE : ∀ r, (E r).card ≤ 2) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ (∀ r g, e r g ≠ none ↔ g < m) ∧
      ∀ r p q, e r 0 = some (p, q) → q ∉ E r := by
  have all : ∀ i, i = r ∨ i = r' := fun i => by omega
  have no : ∀ i j, ¬ (i = r' ∧ 2 ≤ j ∧ j < c ∨ i = r ∧ a ≤ j ∧ j < b) → e i j = none :=
    fun i j h => by
      by_contra k
      exact h ((he i j).1 k)
  obtain ⟨u, hu⟩ := ea
  obtain ⟨v, hv⟩ := eb
  obtain ⟨w, hw⟩ := ec
  obtain ⟨e₁, σ₁, S₁, o₁, z₁, f₁, -⟩ := S.fill_run size (by simp) (deg r') w (g := c) h1 (by omega)
    fun j j1 j2 => no _ _ (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [by omega, rr' h])
  obtain ⟨e₂, σ₂, S₂, o₂, z₂, f₂, -⟩ := S₁.fill_run size (by simp) (deg r) v (g := b) o₁ (by omega)
    fun j j1 j2 => by
      rw [z₁ _ rr'.symm]
      exact no _ _ (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [rr' h.symm, by omega])
  obtain ⟨e₃, σ₃, S₃, o₃, z₃, f₃, -⟩ := S₂.fill_run size (by simp) (deg r) (u - 1) (g := 2) o₂
    (by omega) fun j j1 j2 => by
      by_contra k
      rcases (f₂ j).1 k with k | k
      · rw [z₁ _ rr'.symm] at k
        rcases (he _ _).1 k with ⟨h, -⟩ | ⟨-, h⟩
        exacts [rr' h.symm, by omega]
      · omega
  -- the first two gaps
  have first : ∀ {i : Fin 2} {e : Fin 2 → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}, State C m ∅ e σ →
      One (up m s) σ → (∀ j < 2, e i j = none) → ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧
        (∀ i', i' ≠ i → e' i' = e i') ∧ (∀ j, e' i j ≠ none ↔ e i j ≠ none ∨ j = 0 ∨ j = 0 + 1) ∧
          ∀ p q, e' i 0 = some (p, q) → q ∉ E i := by
    intro i e σ S o h
    obtain ⟨e', σ', S', o', z, f, k, -⟩ := S.fill_next size (by simp) (deg i) o (g := 0) (by omega)
      (h _ (by omega)) (h _ (by omega)) (E := E i ∪ ends (e i 2))
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (cE i) (card_ends _)))
      (by rintro j (rfl | h); exacts [Finset.subset_union_right, by omega])
    exact ⟨e', σ', S', o', z, f, fun p q h h' => k p q h (Finset.mem_union_left _ h')⟩
  obtain ⟨e₄, σ₄, S₄, o₄, z₄, f₄, k₄⟩ := first (i := r) S₃ o₃ fun j hj => by
    by_contra k
    rcases (f₃ j).1 k with k | k
    · rcases (f₂ j).1 k with k | k
      · rw [z₁ _ rr'.symm] at k
        rcases (he _ _).1 k with ⟨h, -⟩ | ⟨-, h⟩
        exacts [rr' h.symm, by omega]
      · omega
    · omega
  obtain ⟨e₅, σ₅, S₅, o₅, z₅, f₅, k₅⟩ := first (i := r') S₄ o₄ fun j hj => by
    rw [z₄ _ rr', z₃ _ rr', z₂ _ rr']
    by_contra k
    rcases (f₁ j).1 k with k | k
    · rcases (he _ _).1 k with ⟨-, h⟩ | ⟨h, -⟩
      exacts [by omega, rr' h]
    · omega
  refine ⟨e₅, σ₅, S₅, o₅, fun i j => ?_, fun i p q h => ?_⟩
  · rcases all i with rfl | rfl
    · rw [z₅ _ rr'.symm, f₄, f₃, f₂, z₁ _ rr'.symm, he]
      simp only [rr'.symm, false_and, true_and, false_or]
      omega
    · rw [f₅, z₄ _ rr', z₃ _ rr', z₂ _ rr', f₁, he]
      simp only [rr', false_and, true_and, or_false]
      omega
  · rcases all i with rfl | rfl
    · rw [z₅ _ rr'.symm] at h
      exact k₄ p q h
    · exact k₅ p q h

/-- `n` tours can be joined in `m` gaps that are all filled. -/
def Fits (n m : ℕ) : Prop :=
  Odd n ∧ 3 ≤ n ∧ Odd m ∧ n + 2 ≤ m ∨ Even n ∧ 2 ≤ n ∧ Odd m ∧ n + 3 ≤ m ∨
    Odd n ∧ 3 ≤ n ∧ Even m ∧ n + 1 ≤ m ∨ 13 ≤ n ∧ n + 14 ≤ 2 * m

/-- Two steps share `M - 1` gaps, if there is room for both. -/
theorem exists_fits {n n' M : ℕ} (h : 2 ≤ n) (h' : 2 ≤ n')
    (room : n + n' + 7 ≤ M ∨ n + n' + 38 ≤ 2 * M) (par : Even M → Odd n ∧ Odd n') :
    ∃ k k', Fits n k ∧ Fits n' k' ∧ k + k' + 1 = M := by
  have least : ∀ {n}, 2 ≤ n → ∃ k, Fits n k ∧ k ≤ n + 3 := fun {n} h => by
    rcases Nat.even_or_odd n with e | ⟨a, ha⟩
    · exact ⟨n + 3, Or.inr (Or.inl ⟨e, h, e.add_odd (by decide), le_rfl⟩), le_rfl⟩
    · exact ⟨n + 1, Or.inr (Or.inr (Or.inl ⟨⟨a, ha⟩, by omega, ⟨a + 1, by omega⟩, le_rfl⟩)),
        by omega⟩
  rcases Nat.lt_or_ge (n + n' + 6) M with r | r
  · rcases Nat.even_or_odd M with eM | oM
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := par eM
      obtain ⟨c, hc⟩ := eM
      exact ⟨n + 1, M - 2 - n, Or.inr (Or.inr (Or.inl ⟨⟨a, ha⟩, by omega, ⟨a + 1, by omega⟩,
        le_rfl⟩)), Or.inl ⟨⟨b, hb⟩, by omega, ⟨c - a - 2, by omega⟩, by omega⟩, by omega⟩
    · obtain ⟨c, hc⟩ := oM
      rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨n + 3, M - 4 - n, Or.inr (Or.inl ⟨⟨a, ha⟩, h, ⟨a + 1, by omega⟩, le_rfl⟩), ?_,
          by omega⟩
        rcases Nat.even_or_odd n' with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact Or.inr (Or.inl ⟨⟨b, hb⟩, h', ⟨c - a - 2, by omega⟩, by omega⟩)
        · exact Or.inl ⟨⟨b, hb⟩, by omega, ⟨c - a - 2, by omega⟩, by omega⟩
      · rcases Nat.even_or_odd n' with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨n + 2, M - 3 - n, Or.inl ⟨⟨a, ha⟩, by omega, ⟨a + 1, by omega⟩, le_rfl⟩,
            Or.inr (Or.inl ⟨⟨b, hb⟩, h', ⟨c - a - 2, by omega⟩, by omega⟩), by omega⟩
        · exact ⟨n + 1, M - 2 - n,
            Or.inr (Or.inr (Or.inl ⟨⟨a, ha⟩, by omega, ⟨a + 1, by omega⟩, le_rfl⟩)),
            Or.inr (Or.inr (Or.inl ⟨⟨b, hb⟩, by omega, ⟨c - a - 1, by omega⟩, by omega⟩)),
            by omega⟩
  · -- few classes: two joins in a gap for the steps with many tours
    have room := room.resolve_left (by omega)
    have two : ∀ {n k}, 13 ≤ n → n + 14 ≤ 2 * k → Fits n k := fun h h' =>
      Or.inr (Or.inr (Or.inr ⟨h, h'⟩))
    rcases Nat.lt_or_ge n 13 with h1 | h1
    · obtain ⟨k, hk, le⟩ := least h
      exact ⟨k, M - 1 - k, hk, two (by omega) (by omega), by omega⟩
    · rcases Nat.lt_or_ge n' 13 with h2 | h2
      · obtain ⟨k, hk, le⟩ := least h'
        exact ⟨M - 1 - k, k, two h1 (by omega), hk, by omega⟩
      · exact ⟨(n + 15) / 2, M - 1 - (n + 15) / 2, two h1 (by omega), two h2 (by omega), by omega⟩

/-- **All the gaps filled**, with two cycles, and the first edge of each with an end outside the
places `E` given for it. -/
theorem exists_state_of_fits [Finite T] [DecidableEq T] {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 29 ≤ Nat.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected)
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b)
    (fits : Fits n m) {E : Fin 2 → Finset T} (cE : ∀ r, (E r).card ≤ 2) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ (∀ r g, e r g ≠ none ↔ g < m) ∧
      ∀ r p q, e r 0 = some (p, q) → q ∉ E r := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at size
  obtain fits | ⟨n13, room⟩ : (Odd n ∧ 3 ≤ n ∧ Odd m ∧ n + 2 ≤ m ∨
      Even n ∧ 2 ≤ n ∧ Odd m ∧ n + 3 ≤ m ∨ Odd n ∧ 3 ≤ n ∧ Even m ∧ n + 1 ≤ m) ∨
        13 ≤ n ∧ n + 14 ≤ 2 * m := by
    unfold Fits at fits
    tauto
  swap
  · -- the two cycles join in the same gaps
    obtain ⟨G, R, still, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ G R still, still ≤ 1 ∧ 1 ≤ G ∧
        n + still = 2 * G + R + 1 ∧ 2 * G + 6 * 2 ≤ n + 4 ∧ 2 + G + R ≤ m ∧
          (m - (2 + G)) % 2 = 0 ∧ (m - (2 + G + R)) % 2 = 0 := by
      obtain ⟨still, h1, h2⟩ : ∃ still, still ≤ 1 ∧ (n + still) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        exacts [⟨1, le_rfl, by omega⟩, ⟨0, by omega, by omega⟩]
      rcases Nat.mod_two_eq_zero_or_one ((n + still - 9) / 2 + m) with h | h
      · exact ⟨(n + still - 9) / 2, 8, still, h1, by omega, by omega, by omega, by omega,
          by omega, by omega⟩
      · exact ⟨(n + still - 11) / 2, 10, still, h1, by omega, by omega, by omega, by omega,
          by omega, by omega⟩
    obtain ⟨e, σ, S, o, r, f⟩ := exists_state_of_rounds deg conn (m := m) (g := 2) (G := G)
      (R := R) index free h1 h2 (by simpa using h3) (by simpa using h4) h5
    obtain ⟨r', rr'⟩ := exists_ne r
    refine S.fill_rest size deg o rr' (a := 2) (b := 2 + G + R) (c := 2 + G) (by omega) (by omega)
      le_rfl (by omega) h5 (by decide) (Nat.even_iff.2 h7) (Nat.even_iff.2 h6) (fun i j => ?_) cE
    rw [f]
    by_cases h : i = r
    · subst h
      simp only [rr'.symm, false_and, true_and, false_or]
      omega
    · have : i = r' := by omega
      simp [this, rr']
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 2) (m := m) hs fun t t' => (cls t t').1
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' := by
    intro ε h t t' e
    obtain ⟨j, rfl⟩ := (cls _ _).1 e
    clear e
    induction j with
    | zero => simp
    | succ j ih => rw [ih, succ_nsmul, ← add_assoc, h]
  have n2 : 2 ≤ n := by rcases fits with h | h | h <;> omega
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  -- one join by the cycle `r'`, all the others by the cycle `r`
  have start : 5 ≤ m → ∃ σ₁ δ₁, State C m ∅ (LayerStages.put (fun _ _ => none) r' 2 p q) σ₁ ∧
      Level m ∅ s (LayerStages.put (fun _ _ => none) r' 2 p q) σ₁ (glue l p q) δ₁ := fun m5 =>
    L₀.join S₀ (g := 2) (by omega) (fun _ => rfl) pq ne
  have c₁ := count_glue ne
  have f₁ : ∀ i j, (if i = r' ∧ j = 2 then some (p, q) else none) ≠ none ↔ i = r' ∧ j = 2 :=
    fun i j => by simp
  have joined : 5 ≤ m → n + 2 ≤ m → ∃ e σ c δ, State C m ∅ e σ ∧ Level m ∅ s e σ c δ ∧
      count c ≤ 1 ∧ e r' 2 = some (p, q) ∧
        ∀ i j, e i j ≠ none ↔ i = r' ∧ j = 2 ∨ i = r ∧ 4 ≤ j ∧ j < 4 + (n - 2) := by
    intro m5 hm
    obtain ⟨σ₁, δ₁, S₁, L₁⟩ := start m5
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.joins (conn r) (n - 2) (g := 4) S₁ (by omega)
      (fun i j hj => by simp [LayerStages.put, show j ≠ 2 by omega]) (by omega)
    refine ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, by omega, ?_, fun i j => ?_⟩
    · rw [z₂ _ _ (by omega)]
      simp [LayerStages.put]
    · rw [f₂, LayerStages.put, f₁]
  rcases fits with ⟨⟨h, hn⟩, n3, ⟨x, hx⟩, le⟩ | ⟨⟨h, hn⟩, -, ⟨x, hx⟩, le⟩ |
    ⟨⟨h, hn⟩, n3, ⟨x, hx⟩, le⟩
  · obtain ⟨e, σ, c, δ, S, L, one, -, f⟩ := joined (by omega) (by omega)
    exact S.fill_rest size deg (L.one one) rr' (a := 4) (b := 4 + (n - 2)) (c := 3) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by decide) ⟨x - h - 1, by omega⟩
      ⟨x - 1, by omega⟩ (fun i j => (f i j).trans (by
        refine or_congr_left (and_congr_right fun _ => ?_)
        omega)) cE
  · obtain ⟨e, σ, c, δ, S, L, one, old, f⟩ := joined (by omega) (by omega)
    obtain ⟨a, b, ab, hab⟩ := last δ L.dir (L.entry old).2
    have h0 : ∀ i, e i (4 + (n - 2)) = none := fun i => by
      by_contra k
      rcases (f _ _).1 k with ⟨-, k⟩ | ⟨-, k⟩ <;> omega
    obtain ⟨σ₄, S₄, o₄⟩ := L.still (r := r) (g := 4 + (n - 2)) S (by omega) h0 one ab hab
    refine S₄.fill_rest size deg o₄ rr' (a := 4) (b := 4 + (n - 1)) (c := 3) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by decide) ⟨x - h - 1, by omega⟩
      ⟨x - 1, by omega⟩ (fun i j => ?_) cE
    by_cases k : i = r ∧ j = 4 + (n - 2)
    · simp only [LayerStages.put, k, and_self, ite_true]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff, true_and]
      omega
    · simp only [LayerStages.put, k, ite_false, f]
      refine or_congr (and_congr_right fun _ => by omega) (and_congr_right fun h => ?_)
      have : j ≠ 4 + (n - 2) := fun h' => k ⟨h, h'⟩
      omega
  · obtain ⟨e, σ, c, δ, S, L, one, f, -⟩ := L₀.joins (conn r) (n - 1) (g := 2) S₀ (by omega)
      (fun _ _ _ => rfl) (by omega)
    exact S.fill_rest size deg (L.one (by omega)) rr' (a := 2) (b := 2 + (n - 1)) (c := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) ⟨x - h - 1, by omega⟩
      ⟨x - 1, by omega⟩ (fun i j => (f i j).trans (by
        simp only [ne_eq, not_true_eq_false, false_or]
        exact ⟨Or.inr, fun h => h.resolve_left (by omega)⟩)) cE

end fill

/-- **One list of edges for both windows.** The tours of the step `j` are joined in `μ j` gaps, by
edges that can be chosen away from two given places at the start. The two lists are put one after
the other. -/
theorem exists_edges_of_windows [DecidableEq T] {C : Fin 2 → SimpleGraph T} {s : Fin 2 → T}
    {μ : Fin 2 → ℕ} (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (b0 : 1 ≤ μ 0) (b1 : 1 ≤ μ 1)
    (state : ∀ j (E : Fin 2 → Finset T), (∀ r, (E r).card ≤ 2) → ∃ e σ, State C (μ j) ∅ e σ ∧
      One (up (μ j) (s j)) σ ∧ (∀ r g, e r g ≠ none ↔ g < μ j) ∧
        ∀ r p q, e r 0 = some (p, q) → q ∉ E r) :
    ∃ p q : Fin 2 → ℕ → T, (∀ r g, (C r).Adj (p r g) (q r g)) ∧
      (∀ r g, s(p r g, q r g) ≠ s(p r (g + 1), q r (g + 1))) ∧
      (∀ r r', r ≠ r' → ∀ g < μ 0 + μ 1, p r g ≠ p r' g ∧ p r g ≠ q r' g ∧ q r g ≠ p r' g ∧
        q r g ≠ q r' g) ∧
      ∀ j, ∃ e σ, State C (μ j) ∅ e σ ∧ One (up (μ j) (s j)) σ ∧
        (∀ r, ∀ g < μ j, e r g =
          some (p r ((![0, μ 0] : Fin 2 → ℕ) j + g), q r ((![0, μ 0] : Fin 2 → ℕ) j + g))) ∧
          ∀ r, e r (μ j) = none := by
  obtain ⟨e₀, σ₀, S₀, o₀, f₀, -⟩ := state 0 (fun _ => ∅) (by simp)
  obtain ⟨p₀, q₀, a₀, d₀, t₀, n₀⟩ := S₀.exists_edges_of_pos deg (by omega) fun r g h => (f₀ r g).2 h
  obtain ⟨e₁, σ₁, S₁, o₁, f₁, k₁⟩ := state 1 (fun r => ends (e₀ r (μ 0 - 1)))
    fun r => card_ends _
  obtain ⟨p₁, q₁, a₁, d₁, t₁, n₁⟩ := S₁.exists_edges_of_pos deg (by omega) fun r g h => (f₁ r g).2 h
  -- one list of edges for each cycle
  let p : Fin 2 → ℕ → T := fun r g => if g < μ 0 then p₀ r g else p₁ r (g - μ 0)
  let q : Fin 2 → ℕ → T := fun r g => if g < μ 0 then q₀ r g else q₁ r (g - μ 0)
  have low : ∀ r g, g < μ 0 → p r g = p₀ r g ∧ q r g = q₀ r g := fun r g h => by simp [p, q, h]
  have high : ∀ r g, p r (μ 0 + g) = p₁ r g ∧ q r (μ 0 + g) = q₁ r g := fun r g => by simp [p, q]
  have adj : ∀ r g, (C r).Adj (p r g) (q r g) := fun r g => by
    rcases Nat.lt_or_ge g (μ 0) with h | h
    · rw [(low r g h).1, (low r g h).2]; exact d₀ r g
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [(high r g).1, (high r g).2]; exact d₁ r g
  have turn : ∀ r g, s(p r g, q r g) ≠ s(p r (g + 1), q r (g + 1)) := fun r g => by
    rcases Nat.lt_or_ge g (μ 0) with h | h
    · rw [(low r g h).1, (low r g h).2]
      rcases Nat.lt_or_ge (g + 1) (μ 0) with h' | h'
      · rw [(low r _ h').1, (low r _ h').2]; exact t₀ r g
      · obtain rfl : μ 0 - 1 = g := by omega
        rw [show μ 0 - 1 + 1 = μ 0 + 0 by omega, (high r 0).1, (high r 0).2]
        have := k₁ r _ _ (a₁ r 0 (by omega))
        rw [a₀ r _ (by omega)] at this
        simp only [ends, Finset.mem_insert, Finset.mem_singleton, not_or] at this
        intro k
        rcases Sym2.eq_iff.1 k with ⟨k, k'⟩ | ⟨k, k'⟩
        exacts [this.2 k'.symm, this.1 k.symm]
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_assoc, (high r g).1, (high r g).2, (high r _).1, (high r _).2]; exact t₁ r g
  have apart : ∀ r r', r ≠ r' → ∀ g < μ 0 + μ 1, p r g ≠ p r' g ∧ p r g ≠ q r' g ∧ q r g ≠ p r' g ∧
      q r g ≠ q r' g := fun r r' h g hg => by
    rcases Nat.lt_or_ge g (μ 0) with h' | h'
    · rw [(low r g h').1, (low r g h').2, (low r' g h').1, (low r' g h').2]; exact n₀ r r' h g h'
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [(high r g).1, (high r g).2, (high r' g).1, (high r' g).2]; exact n₁ r r' h g (by omega)
  refine ⟨p, q, adj, turn, apart, Fin.forall_fin_two.2
    ⟨⟨e₀, σ₀, S₀, o₀, fun r g hg => ?_, fun r => ?_⟩,
    ⟨e₁, σ₁, S₁, o₁, fun r g hg => ?_, fun r => ?_⟩⟩⟩
  · simp only [Matrix.cons_val_zero, zero_add]
    rw [(low r g hg).1, (low r g hg).2, a₀ r g hg]
  · by_contra k
    exact lt_irrefl _ ((f₀ r _).1 k)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [(high r g).1, (high r g).2, a₁ r g hg]
  · by_contra k
    exact lt_irrefl _ ((f₁ r _).1 k)

/-! ### Places on the layers -/

section places

variable {A : Type u} [AddCommGroup A] {H : AddSubgroup A} {x : Fin 2 → A} {μ : ℕ}

/-- The first place of the layer `g`: up by `x 0` as far as the layer `μ`, then by `x 1`. -/
def foot (x : Fin 2 → A) (μ g : ℕ) : A := g • x 0 + (g - μ) • (x 1 - x 0)

/-- The place `t` on the layer `g`. -/
def spot (H : AddSubgroup A) (x : Fin 2 → A) (μ m : ℕ) (v : Fin (m + 1) × H) : A :=
  foot x μ v.1 + v.2

theorem foot_succ_low {g : ℕ} (h : g < μ) : foot x μ (g + 1) = foot x μ g + x 0 := by
  rw [foot, foot, show g + 1 - μ = 0 by omega, show g - μ = 0 by omega, succ_nsmul]
  abel

theorem foot_succ_high {g : ℕ} (h : μ ≤ g) : foot x μ (g + 1) = foot x μ g + x 1 := by
  rw [foot, foot, show g + 1 - μ = (g - μ) + 1 by omega, succ_nsmul, succ_nsmul]
  abel

theorem foot_low {g : ℕ} (h : g ≤ μ) : foot x μ g = g • x 0 := by
  rw [foot, show g - μ = 0 by omega, zero_smul, add_zero]

theorem foot_high (g : ℕ) : foot x μ (μ + g) = foot x μ μ + g • x 1 := by
  induction g with
  | zero => simp
  | succ g ih => rw [← add_assoc, foot_succ_high (by omega), ih, succ_nsmul, add_assoc]

variable (same : x 1 - x 0 ∈ H)

include same in
theorem mk_step (j : Fin 2) : (x j : A ⧸ H) = x 0 := by
  fin_cases j
  · rfl
  · exact ((QuotientAddGroup.eq (s := H)).2 (by rwa [neg_add_eq_sub])).symm

include same in
theorem mk_spot (v : Fin (m + 1) × H) :
    ((spot H x μ m v : A) : A ⧸ H) = v.1.val • (x 0 : A ⧸ H) := by
  rw [spot, foot, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff (v.2 : A)).2 v.2.2,
    (QuotientAddGroup.eq_zero_iff _).2 (H.nsmul_mem same _), add_zero, add_zero,
    QuotientAddGroup.mk_nsmul]

variable (order : addOrderOf (x 0 : A ⧸ H) = m + 1)

include same order in
/-- `i` steps `x j` lead `i` layers up. -/
theorem layer_eq {v w : Fin (m + 1) × H} {j : Fin 2} {i : ℕ} {h : A} (hh : h ∈ H)
    (e : spot H x μ m w = spot H x μ m v + i • x j + h) :
    w.1.val = (v.1.val + i) % (m + 1) := by
  have e' := congrArg (QuotientAddGroup.mk (s := H)) e
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff h).2 hh,
    add_zero, mk_spot same, mk_spot same, QuotientAddGroup.mk_nsmul, mk_step same j, ← add_nsmul,
    nsmul_inj_mod, order] at e'
  rw [← Nat.mod_eq_of_lt w.1.2]
  exact e'

include same order in
theorem spot_injective : Function.Injective (spot H x μ m) := by
  intro v w e
  have h := layer_eq (j := 0) (i := 0) same order (v := w) (w := v) H.zero_mem (by simpa using e)
  rw [add_zero, Nat.mod_eq_of_lt w.1.2] at h
  have h' : v.1 = w.1 := Fin.ext h
  rw [spot, spot, h', add_right_inj] at e
  exact Prod.ext h' (Subtype.ext e)

include same order in
theorem spot_surjective [Finite A] (top : AddSubgroup.zmultiples (x 0 : A ⧸ H) = ⊤) :
    Function.Surjective (spot H x μ m) := by
  intro a
  obtain ⟨k, hk⟩ := (AddSubmonoid.mem_multiples_iff _ _).1
    (mem_multiples_iff_mem_zmultiples.2 (top ▸ AddSubgroup.mem_top (a : A ⧸ H)))
  let g : Fin (m + 1) := ⟨k % (m + 1), Nat.mod_lt _ (by omega)⟩
  have h : a - foot x μ g ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
    have := mk_spot (μ := μ) same ((g, 0) : Fin (m + 1) × H)
    rw [spot, ZeroMemClass.coe_zero, add_zero] at this
    rw [this, ← hk]
    change _ = (k % (m + 1)) • _
    rw [← order, mod_addOrderOf_nsmul]
  exact ⟨(g, ⟨_, h⟩), by simp [spot]⟩

include same order in
/-- **Outside its window** the step `x j` is not exchanged, and leads on. -/
theorem exists_reachable (surj : Function.Surjective (spot H x μ m))
    {K : SimpleGraph (Fin (m + 1) × H)} {W : ℕ → Prop} {j : Fin 2}
    (step : ∀ v w, ¬ W v.1.val → spot H x μ m w = spot H x μ m v + x j → K.Adj v w)
    (v : Fin (m + 1) × H) (i : ℕ) (out : ∀ i' < i, ¬ W ((v.1.val + i') % (m + 1))) :
    ∃ w, K.Reachable v w ∧ spot H x μ m w = spot H x μ m v + i • x j := by
  induction i with
  | zero => exact ⟨v, .rfl, by simp⟩
  | succ i ih =>
    obtain ⟨w, h1, h2⟩ := ih fun i' h => out i' (by omega)
    obtain ⟨w', h3⟩ := surj (spot H x μ m w + x j)
    refine ⟨w', h1.trans (step w w' ?_ h3).reachable, by rw [h3, h2, succ_nsmul, add_assoc]⟩
    rw [layer_eq (j := j) (i := i) (v := v) same order H.zero_mem (by rw [h2, add_zero])]
    exact out i (by omega)

end places

/-! ### The theorem -/

/-- **Two steps that lead to the same layer.** The steps `L` generate the subgroup `H` and give two
Hamilton cycles on it; `x 0` and `x 1` are in the same class of `H`. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_two_up {A : Type u} [AddCommGroup A] [Finite A] {L : Set A}
    {H : AddSubgroup A} {x : Fin 2 → A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (gen : AddSubgroup.closure (insert (x 0) L) = ⊤) (same : x 1 - x 0 ∈ H) (ne : x 1 ≠ x 0)
    (size : 29 ≤ Nat.card H)
    (free : ∀ j, Odd (AddSubgroup.zmultiples (x j)).index ∨ Odd H.index ∧ ∃ z, z + z ∈ L)
    {μ : Fin 2 → ℕ} (fits : ∀ j, Fits (AddSubgroup.zmultiples (x j)).index (μ j))
    (sum : μ 0 + μ 1 + 1 = H.index)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph (insert (x 0) (insert (x 1) L))) 4 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = μ 0 + μ 1 := ⟨_, rfl⟩
  have big : ∀ j, 3 ≤ μ j := fun j => by rcases fits j with h | h | h | h <;> omega
  have b0 := big 0
  have b1 := big 1
  have mk := mk_step same
  have sup : AddSubgroup.zmultiples (x 0) ⊔ H = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  have top := zmultiples_mk_eq_top sup
  have order : addOrderOf (x 0 : A ⧸ H) = m + 1 := by
    rw [addOrderOf_eq_card_of_zmultiples_eq_top top, hm, sum]
    rfl
  have sup' : ∀ j, AddSubgroup.zmultiples (x j) ⊔ H = ⊤ := fun j => by
    rw [eq_top_iff, ← sup, sup_le_iff, AddSubgroup.zmultiples_le]
    refine ⟨?_, le_sup_right⟩
    have h : x 0 - x j ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, mk j, sub_self]
    have := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (T := H)
      (AddSubgroup.mem_zmultiples (x j))) (AddSubgroup.mem_sup_right h)
    rwa [add_sub_cancel] at this
  -- the subgroup has two cycles
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 two
  obtain ⟨c1, c2, c3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (c1 r)).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (c1 r)).2.2.2
  have edge : ∀ t t', (∃ r, (C r).Adj t t') ↔ t ≠ t' ∧ ((t - t' : A) ∈ L ∨ (t' - t : A) ∈ L) :=
    fun t t' => by
    rw [← iSup_adj, c3, circulantGraph_adj]
    simp
  -- the tours of each step, joined in its window
  let s : Fin 2 → H := fun j => ⟨H.index • x j, H.nsmul_index_mem _⟩
  have state : ∀ j (E : Fin 2 → Finset H), (∀ r, (E r).card ≤ 2) → ∃ e σ, State C (μ j) ∅ e σ ∧
      One (up (μ j) (s j)) σ ∧ (∀ r g, e r g ≠ none ↔ g < μ j) ∧
        ∀ r p q, e r 0 = some (p, q) → q ∉ E r := fun j E cE => by
    refine exists_state_of_fits rfl size deg conn (fun ε hε => ?_)
      (by rw [index_zmultiples_index_nsmul (sup' j) (s j) rfl]; exact fits j) cE
    by_contra no
    push Not at no
    refine not_forall_flip hH (fun h => ?_)
      ((free j).imp_left fun h => by rwa [index_zmultiples_index_nsmul (sup' j) (s j) rfl]) hε
      fun d hd t => ?_
    · rw [h, AddSubgroup.card_bot] at size
      omega
    · obtain ⟨r, h⟩ := (edge t (t + d)).2 ⟨fun h => h0 (by
        have : d = 0 := by simpa using h.symm
        simpa [this] using hd), Or.inr (by simpa using hd)⟩
      exact Bool.eq_not.2 (no r _ _ h).symm
  obtain ⟨p, q, adj, turn, apart, win⟩ := exists_edges_of_windows deg (by omega) (by omega) state
  rw [← hm] at apart
  have pq : ∀ r g, p r g ≠ q r g := fun r g => (adj r g).ne
  -- the windows
  let lo : Fin 2 → ℕ := ![0, μ 0]
  let W : Fin 2 → ℕ → Prop := fun j g => lo j ≤ g ∧ g < lo j + μ j
  have fin2 : ∀ {P : Fin 2 → Prop}, P 0 → P 1 → ∀ j, P j := fun h h' => Fin.forall_fin_two.2 ⟨h, h'⟩
  have loμ : ∀ j, lo j + μ j ≤ m := fin2 (by simp [lo]; omega) (by simp [lo]; omega)
  have WW : ∀ j j' g, W j g → W j' g → j = j' := by
    simp only [Fin.forall_fin_two, W, lo, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨fun _ _ _ => trivial, fun g h h' => ?_⟩, fun g h h' => ?_,
      fun _ _ _ => trivial⟩ <;> omega
  have Wex : ∀ g < m, ∃ j, W j g := fun g hg => by
    rcases Nat.lt_or_ge g (μ 0) with h | h
    exacts [⟨0, by simp [lo], by simpa [lo] using h⟩,
      ⟨1, by simpa [lo] using h, by simp [lo]; omega⟩]
  have baseW : ∀ j g, W j g → foot x (μ 0) (g + 1) = foot x (μ 0) g + x j := fin2
    (fun g h => foot_succ_low (by simpa [W, lo] using h))
    (fun g h => foot_succ_high (by simpa [W, lo] using h.1))
  have baseH : ∀ j, foot x (μ 0) (lo j + μ j) = foot x (μ 0) (lo j) + μ j • x j := fin2
    (by simp only [lo, Matrix.cons_val_zero, zero_add]; rw [foot_low le_rfl]; simp [foot])
    (by simp only [lo, Matrix.cons_val_one, Matrix.cons_val_zero]; exact foot_high _)
  let f := spot H x (μ 0) m
  have inj : Function.Injective f := spot_injective same order
  have surj : Function.Surjective f := spot_surjective same order top
  have notH : ∀ j, x j ∉ H := fun j h => by
    rw [← QuotientAddGroup.eq_zero_iff, mk, ← AddMonoid.addOrderOf_eq_one_iff, order] at h
    omega
  have x2 : ∀ i j, x i + x j ≠ 0 := fun i j h => by
    have := congrArg (QuotientAddGroup.mk (s := H)) h
    rw [QuotientAddGroup.mk_add, mk, mk j, ← two_nsmul, QuotientAddGroup.mk_zero] at this
    have := Nat.le_of_dvd two_pos (order ▸ addOrderOf_dvd_of_nsmul_eq_zero this)
    omega
  have x0 : ∀ j, x j ≠ 0 := fun j h => notH j (h ▸ H.zero_mem)
  have xx : ∀ i j, i ≠ j → x i ≠ x j := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨fun h => absurd rfl h, fun _ => ne.symm⟩, fun _ => ne, fun h => absurd rfl h⟩
  let S : Fin 2 → SimpleGraph (Fin (m + 1) × H) := fun j => (circulantGraph {x j}).comap f
  have Sadj : ∀ j v w, (S j).Adj v w ↔ f w = f v + x j ∨ f w = f v - x j := fun j v w =>
    LiftedTours.step_adj (x0 j)
  -- a step in the window leads straight up
  have straight : ∀ j g, W j g → ∀ t, (S j).Adj (pt m g t) (pt m (g + 1) t) := fun j g h t => by
    have := loμ j
    refine (Sadj _ _ _).2 (Or.inl ?_)
    simp only [f, spot, pt, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by have := h.2; omega), Nat.mod_eq_of_lt (by have := h.2; omega),
      baseW j g h]
    abel
  have eta : ∀ v : Fin (m + 1) × H, v = pt m v.1.val v.2 := fun v => by simp [pt]
  let gg : Fin 2 → Fin 2 → SimpleGraph (Fin (m + 1) × H) := fun j r =>
    rungs (W j) (p r) (q r) (pq r) (m + 1)
  let tt : Fin 2 → Fin 2 → SimpleGraph (Fin (m + 1) × H) := fun j r =>
    rails (W j) (p r) (q r) (m + 1)
  have ht : ∀ j r, tt j r ≤ S j := by
    rintro j r v w ⟨h1, g, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩, -⟩
    · rw [eta v, eta w, h4, h5, h1]; exact straight j g h2 _
    · rw [eta v, eta w, h4, h5, h1]; exact (straight j g h2 _).symm
  have key := isHamiltonDecomposableInto_of_two_families (S := S) (A := fun r => flat (C r) (m + 1))
    (g := gg) (t := tt)
    (G := (circulantGraph (insert (x 0) (insert (x 1) L))).comap f)
    (fun j v => ?_) (fun r v => ?_) (fun i j h => ?_) (fun r r' h => ?_) (fun r j => ?_)
    (fun j r => ?_) ht (fun r j j' h => ?_) (fun j r r' h => ?_)
    (fun j r => encard_rungs_eq_rails (turn r)) (fun v w => ?_) (fun r => ?_) (fun j => ?_)
  · exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff
      (SimpleGraph.Iso.comap (Equiv.ofBijective f ⟨inj, surj⟩) _)).1 key
  · have := FreeSquares.encard_step (x2 j j) (f v)
    rw [← this, show (circulantGraph {x j}).neighborSet (f v) = f '' (S j).neighborSet v from ?_,
      inj.encard_image]
    ext a
    obtain ⟨w, rfl⟩ := surj a
    simp [inj.eq_iff, S]
  · rw [encard_flat]
    exact deg r v.2
  · rw [disjoint_left]
    intro v w h1 h2
    rcases (Sadj _ _ _).1 h1 with h1 | h1 <;> rcases (Sadj _ _ _).1 h2 with h2 | h2 <;>
      rw [h1] at h2
    · exact xx i j h (add_left_cancel h2)
    · exact x2 i j (by rw [← sub_eq_zero] at h2; rw [← h2]; abel)
    · exact x2 i j (by rw [eq_comm, ← sub_eq_zero] at h2; rw [← h2]; abel)
    · exact xx i j h (sub_right_injective h2)
  · rw [disjoint_left]
    exact fun v w h1 h2 => disjoint_left.1 (c2 h) _ _ h1.2 h2.2
  · rw [disjoint_left]
    rintro v w ⟨h1, -⟩ h2
    refine notH j ?_
    rcases (Sadj _ _ _).1 h2 with h2 | h2 <;> simp only [f, spot, h1] at h2
    · rw [show x j = (w.2 : A) - v.2 by
        rw [add_assoc, add_right_inj] at h2; rw [h2]; abel]
      exact H.sub_mem w.2.2 v.2.2
    · rw [show x j = (v.2 : A) - w.2 by
        rw [add_sub_assoc, add_right_inj] at h2; rw [h2]; abel]
      exact H.sub_mem v.2.2 w.2.2
  · rintro v w ⟨h1, g, -, -, -, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨h1, h2 ▸ h3 ▸ adj r g⟩
    · exact ⟨h1, h2 ▸ h3 ▸ (adj r g).symm⟩
  · rw [disjoint_left]
    rintro v w ⟨-, g, h1, -, h2, h3⟩ ⟨-, g', h1', -, h2', h3'⟩
    have e : s(p r g, q r g) = s(p r g', q r g') := by
      rw [show s(p r g, q r g) = s(v.2, w.2) from ?_, show s(p r g', q r g') = s(v.2, w.2) from ?_]
      · rcases h3' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        exact Sym2.eq_swap
      · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        exact Sym2.eq_swap
    obtain k | k | k : g = g' ∨ g' = g + 1 ∨ g = g' + 1 := by omega
    · exact h (WW j j' g h1 (k ▸ h1'))
    · exact turn r g (k ▸ e)
    · exact turn r g' (k ▸ e.symm)
  · rw [disjoint_left]
    rintro v w ⟨-, g, -, hg, h3, h4⟩ ⟨-, g', -, -, h3', h4'⟩
    obtain rfl : g = g' := by omega
    have := apart r r' h g (by omega)
    grind
  · rw [comap_adj, circulantGraph_adj, inj.eq_iff]
    simp only [Set.mem_insert_iff, flat, exists_and_left, edge, Sadj, Fin.exists_fin_two]
    have h1 : v ≠ w ∧ (f v - f w ∈ L ∨ f w - f v ∈ L) ↔
        v.1 = w.1 ∧ v.2 ≠ w.2 ∧ ((v.2 - w.2 : A) ∈ L ∨ (w.2 - v.2 : A) ∈ L) := by
      have eqs : v.1 = w.1 → f v - f w = v.2 - w.2 ∧ f w - f v = w.2 - v.2 := fun h => by
        simp only [f, spot, h, add_sub_add_left_eq_sub, and_self]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : f v - f w ∈ H := by
          subst hH
          rcases h2 with h2 | h2
          exacts [AddSubgroup.subset_closure h2,
            (AddSubgroup.sub_mem_comm_iff _).1 (AddSubgroup.subset_closure h2)]
        have h4 := layer_eq (j := 0) (i := 0) same order (v := w) (w := v) h3
          (by rw [zero_smul, add_zero, add_sub_cancel])
        rw [add_zero, Nat.mod_eq_of_lt w.1.2] at h4
        have h4 : v.1 = w.1 := Fin.ext h4
        rw [(eqs h4).1, (eqs h4).2] at h2
        exact ⟨h4, fun h => h1 (Prod.ext h4 h), h2⟩
      · rintro ⟨h1, h2, h3⟩
        rw [(eqs h1).1, (eqs h1).2]
        exact ⟨fun h => h2 (h ▸ rfl), h3⟩
    have h2 : ∀ j, f v - f w = x j ∨ f w - f v = x j ↔ f w = f v + x j ∨ f w = f v - x j := by
      intro j
      rw [or_comm, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm (a := f v)]
    have h3 : ∀ j, (f v - f w = x j ∨ f w - f v = x j) → v ≠ w := by
      rintro j h rfl
      rw [sub_self, or_self] at h
      exact x0 j h.symm
    rw [← h1, ← h2, ← h2]
    constructor
    · rintro ⟨h, k⟩
      rcases k with (k | k | k) | k | k | k
      exacts [Or.inr (Or.inl (Or.inl k)), Or.inr (Or.inr (Or.inl k)), Or.inl ⟨h, Or.inl k⟩,
        Or.inr (Or.inl (Or.inr k)), Or.inr (Or.inr (Or.inr k)), Or.inl ⟨h, Or.inr k⟩]
    · rintro (⟨h, k⟩ | k | k)
      · exact ⟨h, k.imp (fun k => Or.inr (Or.inr k)) fun k => Or.inr (Or.inr k)⟩
      · exact ⟨h3 0 k, k.imp Or.inl Or.inl⟩
      · exact ⟨h3 1 k, k.imp (fun k => Or.inr (Or.inl k)) fun k => Or.inr (Or.inl k)⟩
  · have e1 : ⨆ j, gg j r = given (p r) (q r) (pq r) (m + 1) := by
      ext v w
      rw [iSup_adj]
      constructor
      · rintro ⟨j, h, g, -, h'⟩
        exact ⟨h, g, h'⟩
      · rintro ⟨h, g, h1, h'⟩
        obtain ⟨j, hj⟩ := Wex g (by omega)
        exact ⟨j, h, g, hj, h1, h'⟩
    have e2 : ⨆ j, tt j r = taken (p r) (q r) (m + 1) := by
      ext v w
      rw [iSup_adj]
      constructor
      · rintro ⟨j, h, g, -, h'⟩
        exact ⟨h, g, h'⟩
      · rintro ⟨h, g, h1, h'⟩
        obtain ⟨j, hj⟩ := Wex g (by omega)
        exact ⟨j, h, g, hj, h1, h'⟩
    rw [e1, e2]
    exact connected_joined (c1 r) (by omega) (adj r)
  · -- the tours of the step `x j`
    set K := (S j \ ⨆ r, tt j r) ⊔ ⨆ r, gg j r
    obtain ⟨e, σ, S', o, at', none⟩ := win j
    have lj := loμ j
    have bj := big j
    have val : ∀ {g} (_ : g ≤ m) (t : H), (pt m g t).1.val = g := fun hg t => by
      simp [pt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hg)]
    have step : ∀ v w, ¬ W j v.1.val → f w = f v + x j → K.Adj v w := fun v w h e => by
      refine Or.inl ⟨(Sadj _ _ _).2 (Or.inl e), ?_⟩
      rw [iSup_adj]
      rintro ⟨r, -, g, h1, h2, h3, -⟩
      have h4 := layer_eq (j := j) (i := 1) same order (v := v) (w := w) H.zero_mem
        (by rw [one_smul, add_zero]; exact e)
      rcases h3 with ⟨h3, -⟩ | ⟨h3, h3'⟩
      · exact h (h3 ▸ h1)
      · rcases Nat.lt_or_ge (v.1.val + 1) (m + 1) with h5 | h5
        · rw [Nat.mod_eq_of_lt h5] at h4
          omega
        · rw [show v.1.val + 1 = m + 1 by omega, Nat.mod_self] at h4
          omega
    have chain := exists_reachable same order surj step
    refine S'.connected_window (lo := lo j) o none (fun g hg t ht => ?_)
      (fun r g p' q' hg h i hi => ?_) (fun t => ?_) fun g hg t => ?_
    · refine Adj.reachable (Or.inl ⟨straight j _ ⟨by omega, by omega⟩ t, ?_⟩)
      rw [iSup_adj]
      rintro ⟨r, -, g', -, -, h3, h4⟩
      rw [← add_assoc, val (by omega), val (by omega)] at h3
      obtain rfl : g' = lo j + g := by omega
      have := ht r _ _ (at' r _ hg)
      simp only [pt] at h4
      tauto
    · rw [at' r g hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine Adj.reachable (Or.inr ?_)
      rw [iSup_adj]
      exact ⟨r, rfl, lo j + g, ⟨by omega, by omega⟩, by omega, by rw [val (by omega)]; omega,
        Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨w, h1, h2⟩ := chain (pt m (lo j + μ j) t) (m + 1 - μ j) fun i hi h => by
        rw [val (by omega)] at h
        rcases Nat.lt_or_ge (lo j + μ j + i) (m + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h
          have := h.2
          omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
          have := h.1
          omega
      rwa [show pt m (lo j) (t + s j) = w from inj ?_]
      change spot H x (μ 0) m _ = spot H x (μ 0) m w
      rw [h2]
      simp only [spot]
      rw [val (by omega), val (by omega), baseH]
      simp only [pt, AddSubgroup.coe_add, s]
      rw [← sum, ← hm, show (m + 1) • x j = μ j • x j + (m + 1 - μ j) • x j by
        rw [← add_nsmul]; congr 1; omega]
      abel
    · -- from any layer the steps lead to the window
      by_cases h : lo j ≤ g ∧ g ≤ lo j + μ j
      · exact ⟨g - lo j, by omega, t, by rw [show lo j + (g - lo j) = g by omega]⟩
      · obtain ⟨i, hi, no⟩ : ∃ i, (g + i) % (m + 1) = lo j ∧
            ∀ i' < i, ¬ W j ((g + i') % (m + 1)) := by
          rcases Nat.lt_or_ge g (lo j) with h' | h'
          · refine ⟨lo j - g, ?_, fun i' hi h => ?_⟩
            · rw [show g + (lo j - g) = lo j by omega, Nat.mod_eq_of_lt (by omega)]
            · rw [Nat.mod_eq_of_lt (by omega)] at h
              have := h.1
              omega
          · refine ⟨m + 1 + lo j - g, ?_, fun i' hi h => ?_⟩
            · rw [show g + (m + 1 + lo j - g) = lo j + (m + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            · rcases Nat.lt_or_ge (g + i') (m + 1) with h1 | h1
              · rw [Nat.mod_eq_of_lt h1] at h
                have := h.2
                omega
              · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
                have := h.1
                omega
        obtain ⟨w, h1, h2⟩ := chain (pt m g t) i (by rwa [val hg])
        have h3 := layer_eq same order H.zero_mem (by rw [add_zero]; exact h2)
        rw [val hg, hi] at h3
        refine ⟨0, by omega, w.2, ?_⟩
        rwa [add_zero, ← h3, ← eta]

end LayerStages
