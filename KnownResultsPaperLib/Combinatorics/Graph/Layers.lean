module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic

/-!
# Joining layers of Hamilton cycles

Take two Hamilton cycles without a common edge on the same places, copy them on `x` layers, and
add the steps that go up from layer to layer; from the last layer they lead back to the first,
moved by `s`. These steps are the *steep* colour. In every gap between two layers, exchange two
steep steps with an edge of one cycle, and two more with an edge of the other, on both sides of
the gap.

* `connected_joined`: the copies of each cycle become one cycle.
* `Joined.all_five`: with the edges of a W-path (`WPath.lean`), taken in turn in the even and the
  odd gaps, the steep colour stays one cycle, for every number of layers.
* **`isHamiltonDecomposableInto`**: the whole graph then splits into three Hamilton cycles.

This is the construction of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant
graphs*, Graphs Combin. 22 (2006) 331–340, Lemma 3.1 pp. 336–339 and Figures 6 and 7. The proof
that the steep colour stays one cycle follows the components layer by layer instead of listing the
cycle.
-/

@[expose] public section

namespace Layers

open SimpleGraph

/-! ### Exchanging edges between two graphs -/

section exchange

variable {V : Type*} {G K L M : SimpleGraph V}

theorem encard_exchange [Finite V] (hGK : Disjoint G K) (hL : L ≤ G) (hM : M ≤ K) (v : V)
    (hd : (L.neighborSet v).encard = (M.neighborSet v).encard) :
    ((G \ L ⊔ M).neighborSet v).encard = (G.neighborSet v).encard := by
  have h1 : (G \ L ⊔ M).neighborSet v = (G.neighborSet v \ L.neighborSet v) ∪ M.neighborSet v := by
    ext w; simp [mem_neighborSet]
  have h2 : Disjoint (G.neighborSet v \ L.neighborSet v) (M.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    exact (disjoint_left.1 hGK) v w hw.1 (hM hw')
  rw [h1, Set.encard_union_eq h2, ← hd]
  exact Set.encard_sdiff_add_encard_of_subset fun w hw => hL hw

theorem disjoint_exchange (hGK : Disjoint G K) (hL : L ≤ G) (hM : M ≤ K) :
    Disjoint (G \ L ⊔ M) (K \ M ⊔ L) := by
  rw [disjoint_left] at hGK ⊢
  intro x y h1 h2
  simp only [sup_adj, sdiff_adj] at h1 h2
  have := hGK x y
  have := @hL x y
  have := @hM x y
  tauto

theorem sup_exchange (hL : L ≤ G) (hM : M ≤ K) : (G \ L ⊔ M) ⊔ (K \ M ⊔ L) = G ⊔ K := by
  ext x y
  simp only [sup_adj, sdiff_adj]
  have := @hL x y
  have := @hM x y
  tauto

end exchange

/-! ### A cycle with one or two edges taken out -/

section cycle

variable {T : Type*} {G C : SimpleGraph T}

theorem connected_deleteEdge (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C) {u v : T}
    (h : C.Adj u v) : (C.deleteEdges {s(u, v)}).Connected := by
  classical
  obtain ⟨-, w, p, hp, hadj⟩ := PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff.1 hC
  refine hC.connected.preconnected.connected_deleteEdges_of_not_isBridge ?_
  rw [isBridge_iff_forall_cycle_notMem]
  · intro h'
    exact h' p hp.isCycle ((hadj u v).1 h)
  · exact h

/-- Without the edge from `u` to `v`, every vertex still reaches `u` or `v`. -/
theorem reachable_end {K : SimpleGraph T} (hK : K.Connected) (u v t : T) :
    (K.deleteEdges {s(u, v)}).Reachable t u ∨ (K.deleteEdges {s(u, v)}).Reachable t v := by
  obtain ⟨p⟩ := hK.preconnected t u
  induction p with
  | nil => exact Or.inl .rfl
  | @cons x y z h p ih =>
    by_cases he : s(x, y) = s(z, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl .rfl
      · exact Or.inr .rfl
    · have h' : (K.deleteEdges {s(z, v)}).Adj x y := by
        rw [deleteEdges_adj]; exact ⟨h, by simpa using he⟩
      exact ih.imp h'.reachable.trans h'.reachable.trans

end cycle

/-! ### Layers -/

section layers

variable {T : Type*} {x : ℕ}

/-- The graph `C` on each of the `x` layers. -/
def flat (C : SimpleGraph T) (x : ℕ) : SimpleGraph (Fin x × T) where
  Adj v w := v.1 = w.1 ∧ C.Adj v.2 w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => C.loopless.irrefl _ h.2⟩

/-- One step up through the layers; from the last layer back to the first, moved by `τ`. -/
def Up (τ : Equiv.Perm T) (v w : Fin x × T) : Prop :=
  (v.1.val + 1 = w.1.val ∧ v.2 = w.2) ∨ (v.1.val + 1 = x ∧ w.1.val = 0 ∧ w.2 = τ v.2)

/-- The steps up and down. -/
def steep (τ : Equiv.Perm T) (x : ℕ) : SimpleGraph (Fin x × T) :=
  fromRel (Up τ)

/-- The edges given away: `p g, q g` on the two layers `g` and `g + 1`, for each gap `g`. -/
def given (p q : ℕ → T) (hpq : ∀ g, p g ≠ q g) (x : ℕ) : SimpleGraph (Fin x × T) where
  Adj v w := v.1 = w.1 ∧ ∃ g, g + 1 < x ∧ (v.1.val = g ∨ v.1.val = g + 1) ∧
    (v.2 = p g ∧ w.2 = q g ∨ v.2 = q g ∧ w.2 = p g)
  symm := ⟨by rintro v w ⟨h, g, h1, h2, h3⟩; exact ⟨h.symm, g, h1, h ▸ h2, by tauto⟩⟩
  loopless := ⟨by
    rintro v ⟨-, g, -, -, h | h⟩
    · exact hpq g (h.1.symm.trans h.2)
    · exact hpq g (h.2.symm.trans h.1)⟩

/-- The edges taken: the steps up from `p g` and `q g` in the gap `g`. -/
def taken (p q : ℕ → T) (x : ℕ) : SimpleGraph (Fin x × T) where
  Adj v w := v.2 = w.2 ∧ ∃ g, g + 1 < x ∧
    (v.1.val = g ∧ w.1.val = g + 1 ∨ v.1.val = g + 1 ∧ w.1.val = g) ∧ (v.2 = p g ∨ v.2 = q g)
  symm := ⟨by rintro v w ⟨h, g, h1, h2, h3⟩; exact ⟨h.symm, g, h1, by tauto, h ▸ h3⟩⟩
  loopless := ⟨by rintro v ⟨-, g, -, h, -⟩; omega⟩

variable {p q : ℕ → T} {hpq : ∀ g, p g ≠ q g}

theorem encard_given_eq_taken (hne : ∀ g, s(p g, q g) ≠ s(p (g + 1), q (g + 1)))
    (v : Fin x × T) :
    ((given p q hpq x).neighborSet v).encard = ((taken p q x).neighborSet v).encard := by
  classical
  obtain ⟨i, t⟩ := v
  set D : Set ℕ := {g | g + 1 < x ∧ (i.val = g ∨ i.val = g + 1) ∧ (t = p g ∨ t = q g)}
  have h1 : (given p q hpq x).neighborSet (i, t) =
      (fun g => (i, if t = p g then q g else p g)) '' D := by
    ext ⟨j, s⟩
    simp only [mem_neighborSet, given, Set.mem_image, Prod.mk.injEq, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, g, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨g, ⟨h1, h2, Or.inl rfl⟩, rfl, by simp⟩
      · exact ⟨g, ⟨h1, h2, Or.inr rfl⟩, rfl, by simp [(hpq g).symm]⟩
    · rintro ⟨g, ⟨h1, h2, h3⟩, rfl, rfl⟩
      refine ⟨rfl, g, h1, h2, ?_⟩
      split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h3.resolve_left h, rfl⟩
  have h2 : D = (fun w : Fin x × T => min i.val w.1.val) '' (taken p q x).neighborSet (i, t) := by
    ext g
    simp only [mem_neighborSet, taken, Set.mem_image, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2 | h2, h3⟩
      · exact ⟨(⟨g + 1, h1⟩, t), ⟨rfl, g, h1, Or.inl ⟨h2, rfl⟩, h3⟩, by simp; omega⟩
      · exact ⟨(⟨g, by omega⟩, t), ⟨rfl, g, h1, Or.inr ⟨h2, rfl⟩, h3⟩, by simp; omega⟩
    · rintro ⟨w, ⟨-, g', h1, h2, h3⟩, rfl⟩
      have : min i.val w.1.val = g' := by omega
      rw [this]
      exact ⟨h1, by omega, h3⟩
  rw [h1, Set.InjOn.encard_image, h2, Set.InjOn.encard_image]
  · rintro ⟨j, s⟩ ⟨rfl, g, h1, h2, -⟩ ⟨j', s'⟩ ⟨rfl, g', h1', h2', -⟩ h
    simp only at h h2 h2'
    ext
    · simp only; omega
    · rfl
  · rintro g ⟨h1, h2, h3⟩ g' ⟨h1', h2', h3'⟩ h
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

theorem given_le {C : SimpleGraph T} (h : ∀ g, C.Adj (p g) (q g)) :
    given p q hpq x ≤ flat C x := by
  rintro v w ⟨h1, g, -, -, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact ⟨h1, by rw [h2, h3]; exact h g⟩
  · exact ⟨h1, by rw [h2, h3]; exact (h g).symm⟩

theorem steep_adj_of_up {τ : Equiv.Perm T} (hx : 2 ≤ x) {v w : Fin x × T} (h : Up τ v w) :
    (steep τ x).Adj v w := by
  rw [steep, fromRel_adj]
  refine ⟨?_, Or.inl h⟩
  rintro rfl
  rcases h with h | h <;> omega

theorem taken_le {τ : Equiv.Perm T} (hx : 2 ≤ x) : taken p q x ≤ steep τ x := by
  rintro v w ⟨h1, g, -, ⟨h2, h3⟩ | ⟨h2, h3⟩, -⟩
  · exact steep_adj_of_up hx (Or.inl ⟨by omega, h1⟩)
  · exact (steep_adj_of_up hx (Or.inl ⟨by omega, h1.symm⟩)).symm

theorem disjoint_flat_steep {C : SimpleGraph T} {τ : Equiv.Perm T} (hx : 2 ≤ x) :
    Disjoint (flat C x) (steep τ x) := by
  rw [disjoint_left]
  rintro v w ⟨h1, -⟩ h
  rw [steep, fromRel_adj] at h
  have := congrArg Fin.val h1
  rcases h with ⟨-, (h | h) | (h | h)⟩ <;> omega

theorem encard_flat {C : SimpleGraph T} (v : Fin x × T) :
    ((flat C x).neighborSet v).encard = (C.neighborSet v.2).encard := by
  have : (flat C x).neighborSet v = (fun s => (v.1, s)) '' C.neighborSet v.2 := by
    ext ⟨j, s⟩
    simp only [mem_neighborSet, flat, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨s, h2, h1, rfl⟩
    · rintro ⟨s', h2, h1, rfl⟩; exact ⟨h1, h2⟩
  rw [this, Set.InjOn.encard_image fun a _ b _ h => (Prod.mk.inj h).2]

theorem encard_steep {τ : Equiv.Perm T} (hτ : (∀ t, τ t ≠ t) ∨ 3 ≤ x) (hx : 2 ≤ x) (v : Fin x × T) :
    ((steep τ x).neighborSet v).encard = 2 := by
  obtain ⟨⟨i, hi⟩, t⟩ := v
  have key : ∀ u w : Fin x × T, u ≠ w → (∀ y, (steep τ x).Adj (⟨i, hi⟩, t) y ↔ y = u ∨ y = w) →
      ((steep τ x).neighborSet (⟨i, hi⟩, t)).encard = 2 := fun u w huw hy => by
    rw [show (steep τ x).neighborSet (⟨i, hi⟩, t) = {u, w} from Set.ext fun y => hy y,
      Set.encard_pair huw]
  have up : ∀ j (hj : j < x) s, Up τ (⟨i, hi⟩, t) (⟨j, hj⟩, s) ↔
      (i + 1 = j ∧ t = s) ∨ (i + 1 = x ∧ j = 0 ∧ s = τ t) := fun _ _ _ => Iff.rfl
  have dn : ∀ j (hj : j < x) s, Up τ (⟨j, hj⟩, s) (⟨i, hi⟩, t) ↔
      (j + 1 = i ∧ s = t) ∨ (j + 1 = x ∧ i = 0 ∧ t = τ s) := fun _ _ _ => Iff.rfl
  have sw : ∀ s, t = τ s ↔ s = τ.symm t := fun s => by rw [Equiv.eq_symm_apply, eq_comm]
  rcases Nat.eq_zero_or_pos i with h0 | h0 <;> rcases Nat.lt_or_ge (i + 1) x with h1 | h1
  · refine key (⟨i + 1, h1⟩, t) (⟨x - 1, by omega⟩, τ.symm t) ?_ ?_
    · intro h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      have := congrArg Fin.val h2
      simp only at this
      exact hτ.elim (fun k => k t (τ.symm.injective (by rw [Equiv.symm_apply_apply, ← h3])))
        (by omega)
    · rintro ⟨⟨j, hj⟩, s⟩
      rw [steep, fromRel_adj, up, dn, sw]
      simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq]
      grind
  · omega
  · refine key (⟨i + 1, h1⟩, t) (⟨i - 1, by omega⟩, t) ?_ ?_
    · intro h
      have := congrArg Fin.val (Prod.mk.inj h).1
      simp at this; omega
    · rintro ⟨⟨j, hj⟩, s⟩
      rw [steep, fromRel_adj, up, dn, sw]
      simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq]
      grind
  · refine key (⟨0, by omega⟩, τ t) (⟨i - 1, by omega⟩, t) ?_ ?_
    · intro h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      have := congrArg Fin.val h2
      simp only at this
      exact hτ.elim (fun k => k t h3) (by omega)
    · rintro ⟨⟨j, hj⟩, s⟩
      rw [steep, fromRel_adj, up, dn, sw]
      simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq]
      grind

/-- One colour: the copies of a Hamilton cycle, joined by one exchange in each gap. -/
theorem connected_joined {G C : SimpleGraph T}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C) (hx : 2 ≤ x)
    (hadj : ∀ g, C.Adj (p g) (q g)) :
    (flat C x \ given p q hpq x ⊔ taken p q x).Connected := by
  set J := flat C x \ given p q hpq x ⊔ taken p q x
  -- the edges kept on layer `i`
  have kept : ∀ (i : ℕ) (hi : i < x) (K : SimpleGraph T), K ≤ C →
      (∀ t s, K.Adj t s → (∀ g, g + 1 < x → (i = g ∨ i = g + 1) → s(t, s) ≠ s(p g, q g))) →
      ∀ t s, K.Reachable t s → J.Reachable (⟨i, hi⟩, t) (⟨i, hi⟩, s) := by
    intro i hi K hK h t s hts
    obtain ⟨w⟩ := hts
    induction w with
    | nil => exact .rfl
    | cons h' _ ih =>
      refine (Adj.reachable ?_).trans ih
      refine Or.inl ⟨⟨rfl, hK h'⟩, ?_⟩
      rintro ⟨-, g, h1, h2, h3⟩
      exact h _ _ h' g h1 h2 (Sym2.eq_iff.2 h3)
  have base : ∀ t s, J.Reachable (⟨0, by omega⟩, t) (⟨0, by omega⟩, s) := fun t s => by
    refine kept 0 (by omega) _ (deleteEdges_le {s(p 0, q 0)}) ?_ t s
      ((connected_deleteEdge hC (hadj 0)).preconnected t s)
    intro t s h g h1 h2
    obtain rfl : g = 0 := by omega
    rw [deleteEdges_adj] at h; simpa using h.2
  have o : T := p 0
  have all : ∀ i (hi : i < x) t, J.Reachable (⟨i, hi⟩, t) (⟨0, by omega⟩, o) := by
    intro i
    induction i with
    | zero => intro _ t; exact base t o
    | succ i ih =>
      intro hi t
      have h1 := reachable_end (connected_deleteEdge hC (hadj (i + 1))) (p i) (q i) t
      have step : ∀ t, t = p i ∨ t = q i → J.Reachable (⟨i + 1, hi⟩, t) (⟨0, by omega⟩, o) :=
        fun t ht => (Adj.reachable (Or.inr ⟨rfl, i, hi, Or.inr ⟨rfl, rfl⟩, ht⟩)).trans
          (ih (by omega) t)
      have k := kept (i + 1) hi _
        ((deleteEdges_le {s(p i, q i)}).trans (deleteEdges_le (G := C) {s(p (i + 1), q (i + 1))}))
        (by
          intro t s h g h1 h2
          rw [deleteEdges_adj, deleteEdges_adj] at h
          obtain rfl | rfl : g = i ∨ g = i + 1 := by omega
          · simpa using h.2
          · simpa using h.1.2)
      rcases h1 with h1 | h1
      · exact (k _ _ h1).trans (step _ (Or.inl rfl))
      · exact (k _ _ h1).trans (step _ (Or.inr rfl))
  exact (connected_iff _).2 ⟨fun v w => (all v.1 v.1.2 v.2).trans (all w.1 w.1.2 w.2).symm,
    ⟨(⟨0, by omega⟩, o)⟩⟩

end layers

/-! ### The steep colour is one cycle: the combinatorial core -/

section core

variable {T α : Type*} [AddCommGroup T] {F : ℕ → T → α} {x : ℕ} {s : T} {p₁ q₁ p₂ q₂ : ℕ → T}

/-- `u` in the gaps with an even number, `v` in the others. -/
def alt {T : Type*} (u v : T) (g : ℕ) : T := if g % 2 = 0 then u else v

/-- What the components `F i t` of the steep colour satisfy: `t` is a place in the layer `i`. In
the gap `g` the steps up from four places are taken away, and the four are joined in pairs on both
sides of the gap. -/
structure Joined (F : ℕ → T → α) (x : ℕ) (s : T) (p₁ q₁ p₂ q₂ : ℕ → T) : Prop where
  vert : ∀ g, g + 1 < x → ∀ t, t ≠ p₁ g → t ≠ q₁ g → t ≠ p₂ g → t ≠ q₂ g → F g t = F (g + 1) t
  one : ∀ g, g + 1 < x → F g (p₁ g) = F g (q₁ g)
  one' : ∀ g, g + 1 < x → F (g + 1) (p₁ g) = F (g + 1) (q₁ g)
  two : ∀ g, g + 1 < x → F g (p₂ g) = F g (q₂ g)
  two' : ∀ g, g + 1 < x → F (g + 1) (p₂ g) = F (g + 1) (q₂ g)
  wrap : ∀ t, F (x - 1) t = F 0 (t + s)

variable (J : Joined F x s p₁ q₁ p₂ q₂) {Z : Set T}
  (hZ : ∀ g, p₁ g ∈ Z ∧ q₁ g ∈ Z ∧ p₂ g ∈ Z ∧ q₂ g ∈ Z)
include J hZ

/-- A place that is never cut keeps its component through all the layers. -/
theorem Joined.through {t : T} (ht : t ∉ Z) (i : ℕ) (hi : i < x) : F i t = F 0 t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hZ i
    rw [← ih (by omega), J.vert i hi t] <;> rintro rfl <;> contradiction

/-- From the last layer back to the first, over places that are never cut. -/
theorem Joined.arc (hx : 0 < x) (t : T) (n : ℕ) (hn : ∀ m, 0 < m → m < n + 1 → t + m • s ∉ Z) :
    F (x - 1) t = F 0 (t + (n + 1) • s) := by
  induction n with
  | zero => simpa using J.wrap t
  | succ n ih =>
    rw [ih fun m h1 h2 => hn m h1 (by omega),
      ← J.through hZ (hn (n + 1) (by omega) (by omega)) (x - 1) (by omega), J.wrap, add_assoc,
      ← succ_nsmul]

theorem Joined.all_of (hx : 0 < x) {M : α} {o : T} (ho : o ∈ Z) (hs : ∀ t, ∃ k : ℕ, t = o + k • s)
    (h : ∀ z ∈ Z, ∀ i < x, F i z = M) (i : ℕ) (hi : i < x) (t : T) : F i t = M := by
  have key : ∀ k : ℕ, F 0 (o + k • s) = M ∧ F (x - 1) (o + k • s) = M := by
    intro k
    induction k with
    | zero => simpa using ⟨h o ho 0 hx, h o ho (x - 1) (by omega)⟩
    | succ k ih =>
      by_cases hz : o + (k + 1) • s ∈ Z
      · exact ⟨h _ hz 0 hx, h _ hz (x - 1) (by omega)⟩
      · have h1 : F 0 (o + (k + 1) • s) = M := by rw [← ih.2, J.wrap, add_assoc, ← succ_nsmul]
        exact ⟨h1, by rw [J.through hZ hz _ (by omega), h1]⟩
  by_cases hz : t ∈ Z
  · exact h t hz i hi
  · obtain ⟨k, rfl⟩ := hs t
    rw [J.through hZ hz i hi, (key k).1]

omit J hZ

/-- Dean's five places in a row, `d, e, c, a, b`: going round by `s`, one meets them in this
order. The cuts are `c d` and `a b` in the even gaps, `c b` and `d e` in the odd ones. -/
theorem Joined.all_five {d e c a b : T} (hx : 2 ≤ x)
    (J : Joined F x s (alt c c) (alt d b) (alt a d) (alt b e))
    (hd : [d, e, c, a, b].Nodup) (hs : ∀ t, ∃ k : ℕ, t = d + k • s)
    (hde : F (x - 1) d = F 0 e) (hec : F (x - 1) e = F 0 c) (hca : F (x - 1) c = F 0 a)
    (hab : F (x - 1) a = F 0 b) (hbd : F (x - 1) b = F 0 d) (i : ℕ) (hi : i < x) (t : T) :
    F i t = F 0 e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7⟩, ⟨d8, d9⟩, d10⟩ := hd
  have ev : ∀ g, g + 1 < x → g % 2 = 0 → F g c = F g d ∧ F (g + 1) c = F (g + 1) d ∧
      F g a = F g b ∧ F (g + 1) a = F (g + 1) b ∧ F g e = F (g + 1) e := fun g hg h => by
    have h1 := J.one g hg
    have h2 := J.one' g hg
    have h3 := J.two g hg
    have h4 := J.two' g hg
    have h5 := J.vert g hg e
    simp only [alt, h, ite_true] at h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5 d5 (Ne.symm d1) d6 d7⟩
  have od : ∀ g, g + 1 < x → g % 2 = 1 → F g c = F g b ∧ F (g + 1) c = F (g + 1) b ∧
      F g d = F g e ∧ F (g + 1) d = F (g + 1) e ∧ F g a = F (g + 1) a := fun g hg h => by
    have h1 := J.one g hg
    have h2 := J.one' g hg
    have h3 := J.two g hg
    have h4 := J.two' g hg
    have h5 := J.vert g hg a
    simp only [alt, h, one_ne_zero, ite_false] at h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5 (Ne.symm d8) d10 (Ne.symm d3) (Ne.symm d6)⟩
  have link : ∀ i, i + 2 < x → F (i + 1) d = F (i + 1) e ∧ F (i + 1) c = F (i + 1) e ∧
      F (i + 1) a = F (i + 1) e ∧ F (i + 1) b = F (i + 1) e := fun i hi => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h1 := ev i (by omega) h
      have h2 := od (i + 1) (by omega) (by omega)
      grind
    · have h1 := od i (by omega) h
      have h2 := ev (i + 1) (by omega) (by omega)
      grind
  have mid : ∀ i, i + 1 < x → (i % 2 = 0 → F (i + 1) e = F 0 e) ∧
      (i % 2 = 1 → F (i + 1) a = F 0 e) := by
    intro i
    induction i with
    | zero => exact fun hi => ⟨fun _ => (ev 0 hi rfl).2.2.2.2.symm, by omega⟩
    | succ i ih =>
      intro hi
      have l := link i (by omega)
      have ih := ih (by omega)
      constructor
      · intro h
        have := (ev (i + 1) hi h).2.2.2.2
        have := ih.2 (by omega)
        grind
      · intro h
        have := (od (i + 1) hi h).2.2.2.2
        have := ih.1 (by omega)
        grind
  -- the places on the first and on the last layer
  have ends : (F 0 d = F 0 e ∧ F 0 c = F 0 e ∧ F 0 a = F 0 e ∧ F 0 b = F 0 e) ∧
      F (x - 1) d = F 0 e ∧ F (x - 1) e = F 0 e ∧ F (x - 1) c = F 0 e ∧ F (x - 1) a = F 0 e ∧
        F (x - 1) b = F 0 e := by
    obtain ⟨X, rfl⟩ : ∃ X, x = X + 2 := ⟨x - 2, by omega⟩
    have h0 := ev 0 (by omega) rfl
    have m := mid X (by omega)
    simp only [show X + 2 - 1 = X + 1 by omega] at *
    rcases Nat.mod_two_eq_zero_or_one X with h | h
    · have h1 := ev X (by omega) h
      have := m.1 h
      grind
    · have h1 := od X (by omega) h
      have := m.2 h
      grind
  refine J.all_of (Z := {d, e, c, a, b}) ?_ (by omega) (o := d) (by simp) hs ?_ i hi t
  · intro g; simp only [alt]; split_ifs <;> simp
  · intro z hz i hi
    have all : F i d = F 0 e ∧ F i e = F 0 e ∧ F i c = F 0 e ∧ F i a = F 0 e ∧ F i b = F 0 e := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact ⟨ends.1.1, rfl, ends.1.2.1, ends.1.2.2.1, ends.1.2.2.2⟩
      rcases Nat.lt_or_ge (i + 1) x with h1 | h1
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have l := link j (by omega)
        have m := mid j (by omega)
        rcases Nat.mod_two_eq_zero_or_one j with h | h
        · have := m.1 h; grind
        · have := m.2 h; grind
      · obtain rfl : i = x - 1 := by omega
        exact ends.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [all.1, all.2.1, all.2.2.1, all.2.2.2.1, all.2.2.2.2]

end core

/-! ### The three colours -/

section three

universe u

variable {T : Type u} [AddCommGroup T] {x : ℕ} {s : T} {p₁ q₁ p₂ q₂ : ℕ → T}
  {h₁ : ∀ g, p₁ g ≠ q₁ g} {h₂ : ∀ g, p₂ g ≠ q₂ g}

/-- The steep colour after the exchanges with the two others. -/
def steep' (s : T) (x : ℕ) (h₁ : ∀ g, p₁ g ≠ q₁ g) (h₂ : ∀ g, p₂ g ≠ q₂ g) :
    SimpleGraph (Fin x × T) :=
  (steep (Equiv.addRight s) x \ taken p₁ q₁ x ⊔ given p₁ q₁ h₁ x) \ taken p₂ q₂ x ⊔
    given p₂ q₂ h₂ x

/-- A step up that is not taken stays in the steep colour. -/
theorem steep'_vert (hx : 2 ≤ x) {g : ℕ} (hg : g + 1 < x) {t : T} (t1 : t ≠ p₁ g) (t2 : t ≠ q₁ g)
    (t3 : t ≠ p₂ g) (t4 : t ≠ q₂ g) :
    (steep' s x h₁ h₂).Adj (⟨g, by omega⟩, t) (⟨g + 1, hg⟩, t) := by
  have ht : ∀ {p q : ℕ → T}, t ≠ p g → t ≠ q g →
      ¬ (taken p q x).Adj (⟨g, by omega⟩, t) (⟨g + 1, hg⟩, t) := by
    rintro p q h1 h2 ⟨-, g', -, h3, h4⟩
    simp only at h3 h4
    obtain rfl : g' = g := by omega
    tauto
  exact Or.inl ⟨Or.inl ⟨steep_adj_of_up hx (Or.inl ⟨rfl, rfl⟩), ht t1 t2⟩, ht t3 t4⟩

/-- The edge given by the first cycle in the gap `g`, on both sides of the gap. -/
theorem steep'_one {g i : ℕ} (hg : g + 1 < x) (hi : i < x) (h : i = g ∨ i = g + 1) :
    (steep' s x h₁ h₂).Adj (⟨i, hi⟩, p₁ g) (⟨i, hi⟩, q₁ g) :=
  Or.inl ⟨Or.inr ⟨rfl, g, hg, h, Or.inl ⟨rfl, rfl⟩⟩, fun h => h₁ g h.1⟩

/-- The edge given by the second cycle in the gap `g`, on both sides of the gap. -/
theorem steep'_two {g i : ℕ} (hg : g + 1 < x) (hi : i < x) (h : i = g ∨ i = g + 1) :
    (steep' s x h₁ h₂).Adj (⟨i, hi⟩, p₂ g) (⟨i, hi⟩, q₂ g) :=
  Or.inr ⟨rfl, g, hg, h, Or.inl ⟨rfl, rfl⟩⟩

/-- The steps from the last layer back to the first are not taken. -/
theorem steep'_wrap (hx : 2 ≤ x) (hs : s ≠ 0 ∨ 3 ≤ x) (t : T) :
    (steep' s x h₁ h₂).Adj (⟨x - 1, by omega⟩, t) (⟨0, by omega⟩, t + s) := by
  have ht : ∀ {p q : ℕ → T}, ¬ (taken p q x).Adj (⟨x - 1, by omega⟩, t) (⟨0, by omega⟩, t + s) :=
    fun ⟨h, g, _, h', _⟩ => hs.elim (fun k => k (by simpa using h)) fun k => by
      simp only at h'; omega
  exact Or.inl ⟨Or.inl ⟨steep_adj_of_up hx (Or.inr ⟨by simp only; omega, rfl, rfl⟩), ht⟩, ht⟩

/-- The components of the steep colour satisfy `Joined`. -/
theorem joined (hx : 2 ≤ x) (hs : s ≠ 0 ∨ 3 ≤ x) : Joined (fun i t => if h : i < x then
    (steep' s x h₁ h₂).connectedComponentMk (⟨i, h⟩, t) else
      (steep' s x h₁ h₂).connectedComponentMk (⟨0, by omega⟩, t)) x s p₁ q₁ p₂ q₂ where
  vert g hg t t1 t2 t3 t4 := by
    simp only [hg, show g < x by omega, dite_true]
    exact ConnectedComponent.sound (steep'_vert hx hg t1 t2 t3 t4).reachable
  one g hg := by
    simp only [show g < x by omega, dite_true]
    exact ConnectedComponent.sound (steep'_one hg _ (Or.inl rfl)).reachable
  one' g hg := by
    simp only [hg, dite_true]
    exact ConnectedComponent.sound (steep'_one hg _ (Or.inr rfl)).reachable
  two g hg := by
    simp only [show g < x by omega, dite_true]
    exact ConnectedComponent.sound (steep'_two hg _ (Or.inl rfl)).reachable
  two' g hg := by
    simp only [hg, dite_true]
    exact ConnectedComponent.sound (steep'_two hg _ (Or.inr rfl)).reachable
  wrap t := by
    simp only [show x - 1 < x by omega, show 0 < x by omega, dite_true]
    exact ConnectedComponent.sound (steep'_wrap hx hs t).reachable

/-- If the components of the steep colour are all one, it is connected. -/
theorem steep'_connected (hx : 2 ≤ x) (hs : s ≠ 0 ∨ 3 ≤ x)
    (key : ∀ {α : Type u} (F : ℕ → T → α), Joined F x s p₁ q₁ p₂ q₂ →
      ∃ M, ∀ i < x, ∀ t, F i t = M) : (steep' s x h₁ h₂).Connected := by
  obtain ⟨M, hM⟩ := key _ (joined (h₁ := h₁) (h₂ := h₂) hx hs)
  have h : ∀ v, (steep' s x h₁ h₂).connectedComponentMk v = M := fun v => by
    have := hM v.1 v.1.2 v.2
    simpa only [v.1.2, dite_true] using this
  exact (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ((h v).trans (h w).symm),
    ⟨(⟨0, by omega⟩, 0)⟩⟩

/-- The exchanges seen on one edge: `A`, `B`, `S` are the three colours, `g`, `h` what the first two
give, `t`, `u` what they take. -/
theorem exchange_edge {A B S g h t u : Prop} (hg : g → A) (hh : h → B) (ht : t → S) (hu : u → S)
    (htu : ¬ (t ∧ u)) (hAB : ¬ (A ∧ B)) (hAS : ¬ (A ∧ S)) (hBS : ¬ (B ∧ S)) :
    ((A ∧ ¬ g ∨ t) → ¬ (B ∧ ¬ h ∨ u)) ∧ ((A ∧ ¬ g ∨ t) → ¬ ((S ∧ ¬ t ∨ g) ∧ ¬ u ∨ h)) ∧
      ((B ∧ ¬ h ∨ u) → ¬ ((S ∧ ¬ t ∨ g) ∧ ¬ u ∨ h)) ∧
      (((A ∧ ¬ g ∨ t) ∨ (B ∧ ¬ h ∨ u) ∨ ((S ∧ ¬ t ∨ g) ∧ ¬ u ∨ h)) ↔ A ∨ B ∨ S) := by
  by_cases A <;> by_cases B <;> by_cases S <;> simp_all <;> grind

/-- Three graphs of degree two without a common edge, each connected, are three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_three {V : Type*} [Finite V] [Nonempty V]
    {G K₁ K₂ K₃ : SimpleGraph V} (e₁ : ∀ v, (K₁.neighborSet v).encard = 2)
    (e₂ : ∀ v, (K₂.neighborSet v).encard = 2) (e₃ : ∀ v, (K₃.neighborSet v).encard = 2)
    (D12 : Disjoint K₁ K₂) (D13 : Disjoint K₁ K₃) (D23 : Disjoint K₂ K₃)
    (U : ∀ v w, (K₁.Adj v w ∨ K₂.Adj v w ∨ K₃.Adj v w) ↔ G.Adj v w) (c₁ : K₁.Connected)
    (c₂ : K₂.Connected) (c₃ : K₃.Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have ham : ∀ {K : SimpleGraph V}, K ≤ G → (∀ v, (K.neighborSet v).encard = 2) → K.Connected →
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G K := fun h1 h2 h3 =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2
    ⟨![K₁, K₂, K₃], PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact ham (fun v w h => (U v w).1 (Or.inl h)) e₁ c₁
    · exact ham (fun v w h => (U v w).1 (Or.inr (Or.inl h))) e₂ c₂
    · exact ham (fun v w h => (U v w).1 (Or.inr (Or.inr h))) e₃ c₃
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact D12
      | exact D13
      | exact D23
      | exact D12.symm
      | exact D13.symm
      | exact D23.symm
  · ext v w
    rw [← U v w]
    simp only [iSup_adj, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    exact Iff.rfl

/-- The three colours after the exchanges: every place has two neighbours in each, no edge is in
two of them, and together they are the whole graph. -/
theorem colours [Finite T] {G C₁ C₂ : SimpleGraph T}
    (hC₁ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C₁)
    (hC₂ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C₂) (hd : Disjoint C₁ C₂)
    (hx : 2 ≤ x) (hs : s ≠ 0 ∨ 3 ≤ x) (a₁ : ∀ g, C₁.Adj (p₁ g) (q₁ g))
    (a₂ : ∀ g, C₂.Adj (p₂ g) (q₂ g))
    (n₁ : ∀ g, s(p₁ g, q₁ g) ≠ s(p₁ (g + 1), q₁ (g + 1)))
    (n₂ : ∀ g, s(p₂ g, q₂ g) ≠ s(p₂ (g + 1), q₂ (g + 1)))
    (n : ∀ g, p₁ g ≠ p₂ g ∧ p₁ g ≠ q₂ g ∧ q₁ g ≠ p₂ g ∧ q₁ g ≠ q₂ g) :
    ((∀ v, ((flat C₁ x \ given p₁ q₁ h₁ x ⊔ taken p₁ q₁ x).neighborSet v).encard = 2) ∧
      (∀ v, ((flat C₂ x \ given p₂ q₂ h₂ x ⊔ taken p₂ q₂ x).neighborSet v).encard = 2) ∧
      ∀ v, ((steep' s x h₁ h₂).neighborSet v).encard = 2) ∧
    (Disjoint (flat C₁ x \ given p₁ q₁ h₁ x ⊔ taken p₁ q₁ x)
        (flat C₂ x \ given p₂ q₂ h₂ x ⊔ taken p₂ q₂ x) ∧
      Disjoint (flat C₁ x \ given p₁ q₁ h₁ x ⊔ taken p₁ q₁ x) (steep' s x h₁ h₂) ∧
      Disjoint (flat C₂ x \ given p₂ q₂ h₂ x ⊔ taken p₂ q₂ x) (steep' s x h₁ h₂)) ∧
    ∀ v w, ((flat C₁ x \ given p₁ q₁ h₁ x ⊔ taken p₁ q₁ x).Adj v w ∨
      (flat C₂ x \ given p₂ q₂ h₂ x ⊔ taken p₂ q₂ x).Adj v w ∨ (steep' s x h₁ h₂).Adj v w) ↔
        (flat (C₁ ⊔ C₂) x ⊔ steep (Equiv.addRight s) x).Adj v w := by
  set S := steep (Equiv.addRight s) x
  have e : ∀ {C}, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C →
      ∀ v : Fin x × T, ((flat C x).neighborSet v).encard = 2 := fun hC v => by
    rw [encard_flat]
    exact (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      hC).2.2.1.2 v.2
  have eS : ∀ v, (S.neighborSet v).encard = 2 :=
    encard_steep (hs.imp_left fun h t h' => h (by simpa using h')) hx
  have dS : ∀ C, Disjoint (flat C x) S := fun C => disjoint_flat_steep hx
  have d12 : Disjoint (flat C₁ x) (flat C₂ x) := by
    rw [disjoint_left] at hd ⊢
    exact fun v w h h' => hd _ _ h.2 h'.2
  have g1 := given_le (hpq := h₁) (x := x) a₁
  have g2 := given_le (hpq := h₂) (x := x) a₂
  have t1 : taken p₁ q₁ x ≤ S := taken_le hx
  have t2 : taken p₂ q₂ x ≤ S := taken_le hx
  have t12 : Disjoint (taken p₁ q₁ x) (taken p₂ q₂ x) := by
    rw [disjoint_left]
    rintro v w ⟨-, g, -, h3, h4⟩ ⟨-, g', -, h3', h4'⟩
    obtain rfl : g = g' := by omega
    obtain ⟨m1, m2, m3, m4⟩ := n g
    rcases h4 with h | h <;> rcases h4' with h' | h' <;> rw [h] at h' <;> contradiction
  have t2' : taken p₂ q₂ x ≤ S \ taken p₁ q₁ x ⊔ given p₁ q₁ h₁ x := fun v w h =>
    Or.inl ⟨t2 h, fun h' => (disjoint_left.1 t12) v w h' h⟩
  have d' : Disjoint (S \ taken p₁ q₁ x ⊔ given p₁ q₁ h₁ x) (flat C₂ x) := by
    rw [disjoint_left]
    rintro v w (h | h) h'
    · exact (disjoint_left.1 (dS C₂)) v w h' h.1
    · exact (disjoint_left.1 d12) v w (g1 h) h'
  have hG : ∀ v w, (flat (C₁ ⊔ C₂) x ⊔ S).Adj v w ↔
      (flat C₁ x).Adj v w ∨ (flat C₂ x).Adj v w ∨ S.Adj v w := fun v w => by
    simp only [flat, sup_adj]; tauto
  have pt := fun v w => exchange_edge (@g1 v w) (@g2 v w) (@t1 v w) (@t2 v w)
    (fun h => (disjoint_left.1 t12) v w h.1 h.2) (fun h => (disjoint_left.1 d12) v w h.1 h.2)
    (fun h => (disjoint_left.1 (dS C₁)) v w h.1 h.2)
    (fun h => (disjoint_left.1 (dS C₂)) v w h.1 h.2)
  have D12 : Disjoint (flat C₁ x \ given p₁ q₁ h₁ x ⊔ taken p₁ q₁ x)
      (flat C₂ x \ given p₂ q₂ h₂ x ⊔ taken p₂ q₂ x) :=
    disjoint_left.2 fun v w => (pt v w).1
  have D13 : Disjoint (flat C₁ x \ given p₁ q₁ h₁ x ⊔ taken p₁ q₁ x) (steep' s x h₁ h₂) :=
    disjoint_left.2 fun v w => (pt v w).2.1
  have D23 : Disjoint (flat C₂ x \ given p₂ q₂ h₂ x ⊔ taken p₂ q₂ x) (steep' s x h₁ h₂) :=
    disjoint_left.2 fun v w => (pt v w).2.2.1
  have U := fun v w => (pt v w).2.2.2.trans (hG v w).symm
  exact ⟨⟨fun v => (encard_exchange (dS C₁) g1 t1 v (encard_given_eq_taken n₁ v)).trans (e hC₁ v),
      fun v => (encard_exchange (dS C₂) g2 t2 v (encard_given_eq_taken n₂ v)).trans (e hC₂ v),
      fun v => ((encard_exchange d' t2' g2 v (encard_given_eq_taken n₂ v).symm).trans
        (encard_exchange (dS C₁).symm t1 g1 v (encard_given_eq_taken n₁ v).symm)).trans (eS v)⟩,
    ⟨D12, D13, D23⟩, U⟩

/-- **Joining the layers.** Two Hamilton cycles `C₁`, `C₂` without a common edge on `T`, copied on
`x` layers, and the steps up through the layers: if the exchanges at `p₁ q₁` (first cycle) and
`p₂ q₂` (second) leave the steep colour in one piece, there are three Hamilton cycles. -/
theorem isHamiltonDecomposableInto [Finite T] {G C₁ C₂ : SimpleGraph T}
    (hC₁ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C₁)
    (hC₂ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C₂) (hd : Disjoint C₁ C₂)
    (hx : 2 ≤ x) (hs : s ≠ 0 ∨ 3 ≤ x) (a₁ : ∀ g, C₁.Adj (p₁ g) (q₁ g))
    (a₂ : ∀ g, C₂.Adj (p₂ g) (q₂ g))
    (n₁ : ∀ g, s(p₁ g, q₁ g) ≠ s(p₁ (g + 1), q₁ (g + 1)))
    (n₂ : ∀ g, s(p₂ g, q₂ g) ≠ s(p₂ (g + 1), q₂ (g + 1)))
    (n : ∀ g, p₁ g ≠ p₂ g ∧ p₁ g ≠ q₂ g ∧ q₁ g ≠ p₂ g ∧ q₁ g ≠ q₂ g)
    (key : ∀ {α : Type u} (F : ℕ → T → α), Joined F x s p₁ q₁ p₂ q₂ →
      ∃ M, ∀ i < x, ∀ t, F i t = M) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C₁ ⊔ C₂) x ⊔ steep (Equiv.addRight s) x) 3 := by
  have h₁ : ∀ g, p₁ g ≠ q₁ g := fun g => (a₁ g).ne
  have h₂ : ∀ g, p₂ g ≠ q₂ g := fun g => (a₂ g).ne
  obtain ⟨⟨e₁, e₂, e₃⟩, ⟨D12, D13, D23⟩, U⟩ :=
    colours (h₁ := h₁) (h₂ := h₂) hC₁ hC₂ hd hx hs a₁ a₂ n₁ n₂ n
  have : Nonempty (Fin x × T) := ⟨(⟨0, by omega⟩, 0)⟩
  exact isHamiltonDecomposableInto_three e₁ e₂ e₃ D12 D13 D23 U (connected_joined hC₁ hx a₁)
    (connected_joined hC₂ hx a₂) (steep'_connected hx hs key)

end three

end Layers
