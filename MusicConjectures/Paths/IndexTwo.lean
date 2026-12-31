module

public import MusicConjectures.Paths.WrapLayers

/-!
# A step of index two: one exchange

Three steps `s`, `a`, `b` in a finite commutative group. The step `s` alone makes two tours, and
`a` and `b` generate the group. Two Hamilton cycles share out the edges of `a` and `b`
(`FourNeighbours.lean`). If one of them passes an edge from one tour of `s` to the other, and `s`
moves this edge to one passed the same way round (`HasCross`), then one exchange joins the two tours
of `s` and leaves the cycle in one piece: `HasCross.isHamiltonDecomposableInto`.

When `a` and `b` both lead from one tour of `s` to the other, every edge does, and
`ColumnTours.exists_hasPair` gives such a pair: `hasCross_of_both`. `IndexTwoColumns.lean` and
`IndexTwoRows.lean` treat the case where only one of them does.

The case of Alspach's conjecture (Research problem 59, Discrete Math. 50 (1984) 115) is a theorem of
E. E. Westlund, *Hamilton decompositions of certain 6-regular Cayley graphs on Abelian groups with
a cyclic subgroup of index two*, Discrete Math. 312 (2012) 3228–3235, Main result p. 3229. An
exchange between two edges of the same direction is used there too (Remark 2.4 p. 3229 and
Definition 2.13 p. 3232); the choice of the two cycles and of the edges is ours.
-/

@[expose] public section

namespace TourDirection

open SimpleGraph

variable {T : Type*} {C : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun C f N) {x y z : T}
include R

/-- The run comes into `y` from `x` exactly if it goes on to `z`, the other neighbour. -/
theorem IsRun.through (h1 : C.Adj x y) (h2 : C.Adj y z) (hne : x ≠ z) :
    Dir f N x y ↔ Dir f N y z := by
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    rcases R.dir_or h2 with h | ⟨k, hk, rfl, h⟩
    · exact h
    · have := R.inj (by omega) (by omega) (by omega) (by omega) h
      exact absurd (by rw [Nat.succ_injective this]) hne
  · rintro ⟨i, hi, rfl, rfl⟩
    rcases R.dir_or h1 with h | ⟨k, hk, h, rfl⟩
    · exact h
    · have : k = i := by
        rcases Nat.eq_zero_or_pos k with rfl | k0 <;> rcases Nat.eq_zero_or_pos i with rfl | i0
        · rfl
        · rw [← R.closed] at h
          have := R.inj (by omega) le_rfl i0 hi.le h; omega
        · rw [← R.closed] at h
          have := R.inj k0 hk.le (by omega) le_rfl h; omega
        · exact R.inj k0 hk.le i0 hi.le h
      exact absurd (by rw [this]) hne

theorem IsRun.flip (h : C.Adj x y) : Dir f N y x ↔ ¬ Dir f N x y := by
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩ ⟨j, hj, h1, h2⟩
    obtain rfl := R.edge hi hj (by rw [h1, h2]; exact Sym2.eq_swap)
    exact h.ne h1.symm
  · intro h'
    exact (R.dir_or h).resolve_left h'

end TourDirection

namespace IndexTwo

open SimpleGraph ColourSwitch TourDirection ColumnTours LayerStages

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A} {φ : A →+ ZMod 2}

/-- Two Hamilton cycles that share out the edges of the steps `a` and `b`, and in the first an edge
that `φ` tells apart and that `s` moves to one passed the same way round. -/
def HasCross (a b s : A) (φ : A →+ ZMod 2) : Prop :=
  ∃ C : Bool → SimpleGraph A,
    (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) (C r)) ∧
    Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {a, b} ∧
    ∃ f N u v, IsRun (C false) f N ∧ Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v

theorem HasCross.symm (h : HasCross a b s φ) : HasCross b a s φ := by
  unfold HasCross at h ⊢
  rwa [Set.pair_comm]

theorem hasCross_of_switched [Finite A] {S : Set A} (st : Steps a b) (hS : Valid a b S)
    (h1 : (switched a b S).Connected) (h2 : (switched b a S).Connected)
    (h : ∀ f N, IsRun (switched a b S) f N →
      ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v) : HasCross a b s φ := by
  have e := sup_switched (S := S) st
  have key : ∀ {K}, K ≤ circulantGraph {a, b} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  have k1 := key (e ▸ le_sup_left) (encard_neighborSet st hS) h1
  have k2 := key (e ▸ le_sup_right) (encard_neighborSet st.symm hS.symm) h2
  obtain ⟨f, N, R⟩ := exists_isRun k1
  obtain ⟨u, v, h⟩ := h f N R
  refine ⟨fun r => bif r then switched b a S else switched a b S, ?_, disjoint_switched st, e, f, N,
    u, v, R, h⟩
  rintro (_ | _)
  exacts [k1, k2]

/-- If no edge of the step `t` moves to one passed the same way round, `s` turns them all. -/
theorem exists_dir_of_not_alt {C : SimpleGraph A} {f : ℕ → A} {N : ℕ} (R : IsRun C f N) {t : A}
    (ht : φ t = 1) (h : ¬ ∀ x, C.Adj x (x + t) → C.Adj (x + s) (x + s + t) →
      (Dir f N (x + s) (x + s + t) ↔ ¬ Dir f N x (x + t))) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + s) (v + s) ∧ φ u ≠ φ v := by
  push Not at h
  obtain ⟨x, h1, h2, h3⟩ := h
  have two : ∀ z : ZMod 2, z ≠ z + 1 := by decide
  have ne : φ x ≠ φ (x + t) := by rw [map_add, ht]; exact two _
  by_cases d : Dir f N x (x + t)
  · refine ⟨x, x + t, d, ?_, ne⟩
    rw [add_right_comm]; tauto
  · refine ⟨x + t, x, (R.flip h1).2 d, ?_, ne.symm⟩
    rw [add_right_comm]
    exact (R.flip h2).2 (by tauto)

/-- **One exchange.** The multiples of `s` are the elements that `φ` sends to 0. The edges are
shared out by three connected graphs of degree two, and the last one has all steps `s` but two. -/
theorem HasCross.exists_tours [Finite A] (h : HasCross a b s φ)
    (φs : φ s = 0) (hs : ∀ x, φ x = 0 → x ∈ AddSubgroup.zmultiples s) (hs2 : s + s ≠ 0)
    (h1 : s ≠ a) (h2 : s ≠ b) (h3 : s + a ≠ 0) (h4 : s + b ≠ 0) :
    ∃ K₁ K₂ K₃ : SimpleGraph A, ∃ u v, ((∀ x, (K₁.neighborSet x).encard = 2) ∧
      (∀ x, (K₂.neighborSet x).encard = 2) ∧ ∀ x, (K₃.neighborSet x).encard = 2) ∧
      (Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃) ∧
      (∀ x y, (K₁.Adj x y ∨ K₂.Adj x y ∨ K₃.Adj x y) ↔ (circulantGraph {s, a, b}).Adj x y) ∧
      (K₁.Connected ∧ K₂.Connected ∧ K₃.Connected) ∧
      ∀ x, x ≠ u → x ≠ v → K₃.Adj x (x + s) := by
  obtain ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2, huv⟩ := h
  have deg : ∀ r x, ((C r).neighborSet x).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have s0 : s ≠ 0 := by rintro rfl; simp at hs2
  have K : ∀ {x y}, (circulantGraph {s}).Adj x y ↔ y = x + s ∨ y = x - s := fun {x y} => by
    rw [circulantGraph_adj]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · right; rw [← h]; abel
      · left; rw [← h]; abel
    · rintro (rfl | rfl)
      · exact ⟨by simpa using s0, Or.inr (by abel)⟩
      · exact ⟨fun h => s0 (sub_eq_self.1 h.symm), Or.inl (by abel)⟩
  have dis : ∀ r, Disjoint (C r) (circulantGraph {s}) := fun r => by
    rw [disjoint_left]
    intro x y h h'
    have h : (circulantGraph {a, b}).Adj x y := by
      rw [← hsup]; cases r <;> simp [h]
    rw [circulantGraph_adj] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases K.1 h' with rfl | rfl
    · rw [show x - (x + s) = -s by abel, show x + s - x = s by abel, neg_eq_iff_add_eq_zero,
        neg_eq_iff_add_eq_zero] at h
      tauto
    · rw [show x - (x - s) = s by abel, show x - s - x = -s by abel, neg_eq_iff_add_eq_zero,
        neg_eq_iff_add_eq_zero] at h
      tauto
  have us : φ (u + s) = φ u := by simp [φs]
  have vs : φ (v + s) = φ v := by simp [φs]
  have deg3 : ∀ x, ((circulantGraph {s}).neighborSet x).encard = 2 := fun x => by
    rw [show (circulantGraph {s}).neighborSet x = {x + s, x - s} from Set.ext fun y => K,
      Set.encard_pair]
    intro h
    rw [eq_sub_iff_add_eq, add_assoc, add_eq_left] at h
    exact hs2 h
  have U : ∀ x y, ((C false).Adj x y ∨ (C true).Adj x y ∨ (circulantGraph {s}).Adj x y) ↔
      (circulantGraph {s, a, b}).Adj x y := fun x y => by
    rw [← or_assoc, ← sup_adj, hsup, circulantGraph_adj, circulantGraph_adj, circulantGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨k1, k3, k12, k13, k23, kU⟩ := square_exchange (deg false) deg3 hd (dis false) (dis true) U
    (R.adj_of_dir d1) (R.adj_of_dir d2) (K.2 (Or.inl rfl)) (K.2 (Or.inl rfl))
    (fun h => huv (by rw [← vs, ← h])) (fun h => huv (by rw [← us, ← h]))
  refine ⟨_, _, _, u, v, ⟨k1, deg true, k3⟩, ⟨k12, k13, k23⟩, kU, ⟨?_,
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC true)).2.2.2, ?_⟩, fun x xu xv => Or.inl ⟨K.2 (Or.inl rfl), fun h' => ?_⟩⟩
  · -- the cycle stays in one piece
    set G := C false \ sq u v (u + s) (v + s) ⊔ sq u (u + s) v (v + s)
    have flat : ∀ t t', (C false).Adj t t' → s(t, t') ≠ s(u, v) → s(t, t') ≠ s(u + s, v + s) →
        G.connectedComponentMk t = G.connectedComponentMk t' := fun t t' h n1 n2 =>
      ConnectedComponent.sound (Adj.reachable (Or.inl ⟨h, fun h' => by
        rcases (sq_adj.1 h').1 with h' | h'
        exacts [n1 h', n2 h']⟩))
    have e1 : G.connectedComponentMk u = G.connectedComponentMk (u + s) :=
      ConnectedComponent.sound (Adj.reachable (Or.inr (sq_adj.2 ⟨Or.inl rfl, by simpa using s0⟩)))
    have p1 := R.piece d1 d2 flat
    have := R.on_piece d1 d2 flat
    have e2 : G.connectedComponentMk v = G.connectedComponentMk (v + s) :=
      ConnectedComponent.sound (Adj.reachable (Or.inr (sq_adj.2 ⟨Or.inr rfl, by simpa using s0⟩)))
    exact (connected_iff _).2 ⟨fun x y => ConnectedComponent.exact (by
      rcases this x with h | h <;> rcases this y with h' | h' <;> rw [h, h'] <;> simp [e2]), ⟨0⟩⟩
  · -- the two tours of `s` become one
    set G := circulantGraph {s} \ sq u (u + s) v (v + s) ⊔ sq u v (u + s) (v + s)
    have hL : 0 < (addOrderOf s : ℤ) := by exact_mod_cast addOrderOf_pos s
    have tour : ∀ p q, (p = u ∧ q = v ∨ p = v ∧ q = u) → ∀ j : ℤ,
        G.connectedComponentMk (p + s) = G.connectedComponentMk (p + j • s) := by
      intro p q hpq j
      have h := two_cuts (g := fun j : ℤ => G.connectedComponentMk (p + j • s))
        (L := (addOrderOf s : ℤ)) (fun j => by simp [add_smul, addOrderOf_nsmul_eq_zero]) hL
        (x := 0) (y := j) (fun i h0 _ => ?_)
      · simpa using h
      · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨K.2 (Or.inl ?_), fun h' => ?_⟩))
        · rw [add_smul, one_smul, add_assoc]
        have hne : p + i • s ≠ p := fun h => h0 (by
          rw [sub_zero]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 (by simpa using h))
        have h2 : φ p ≠ φ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm]
        have e1 : φ (p + i • s) = φ p := by simp [φs]
        have e2 : p + (i + 1) • s = p + i • s + s := by rw [add_smul, one_smul, add_assoc]
        have n1 : ∀ x y, φ x ≠ φ p → s(p + i • s, p + (i + 1) • s) ≠ s(x, y) := fun x y h h' => by
          rcases Sym2.eq_iff.1 h' with ⟨h', -⟩ | ⟨-, h'⟩
          · exact h (by rw [← h', e1])
          · exact h (by rw [← h', e2, map_add, φs, add_zero, e1])
        have n2 : s(p + i • s, p + (i + 1) • s) ≠ s(p, p + s) := fun h' => by
          rcases Sym2.eq_iff.1 h' with ⟨h', -⟩ | ⟨h', h''⟩
          · exact hne h'
          · rw [e2, h', add_assoc] at h''
            exact hs2 (by simpa using h'')
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases (sq_adj.1 h').1 with h' | h'
        exacts [n2 h', n1 _ _ h2.symm h', n1 _ _ h2.symm h', n2 h']
    have join : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable
        (Or.inr (sq_adj.2 ⟨Or.inl rfl, fun h => huv (by rw [h])⟩)))
    have tu := tour u v (Or.inl ⟨rfl, rfl⟩)
    have tv := tour v u (Or.inr ⟨rfl, rfl⟩)
    have all : ∀ x, G.connectedComponentMk x = G.connectedComponentMk u := fun x => by
      have two : ∀ p q r : ZMod 2, p ≠ q → r - p = 0 ∨ r - q = 0 := by decide
      rcases two _ _ (φ x) huv with h | h <;> rw [← map_sub] at h <;>
        obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (hs _ h)
      · rw [show x = u + j • s by rw [hj]; abel, ← tu j, tu 0]; simp
      · rw [show x = v + j • s by rw [hj]; abel, ← tv j, tv 0, join]; simp
    exact (connected_iff _).2 ⟨fun x y => ConnectedComponent.exact ((all x).trans (all y).symm),
      ⟨0⟩⟩
  · -- the steps `s` that are missing start at `u` and at `v`
    have key : ∀ {z}, x ≠ z → s(x, x + s) ≠ s(z, z + s) := fun {z} hz h => by
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hz h
      · rw [h, add_assoc] at h'
        exact hs2 (by simpa using h')
    rcases (sq_adj.1 h').1 with h | h
    exacts [key xu h, key xv h]

/-- So the graph of the three steps splits into three Hamilton cycles. -/
theorem HasCross.isHamiltonDecomposableInto [Finite A] (h : HasCross a b s φ)
    (φs : φ s = 0) (hs : ∀ x, φ x = 0 → x ∈ AddSubgroup.zmultiples s) (hs2 : s + s ≠ 0)
    (h1 : s ≠ a) (h2 : s ≠ b) (h3 : s + a ≠ 0) (h4 : s + b ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 3 :=
  let ⟨_, _, _, _, _, ⟨e₁, e₂, e₃⟩, ⟨d₁₂, d₁₃, d₂₃⟩, U, ⟨c₁, c₂, c₃⟩, _⟩ :=
    h.exists_tours φs hs hs2 h1 h2 h3 h4
  Layers.isHamiltonDecomposableInto_three e₁ e₂ e₃ d₁₂ d₁₃ d₂₃ U c₁ c₂ c₃

/-- Both steps lead from one tour of `s` to the other. -/
theorem hasCross_of_both [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤)
    (oa : Odd (AddSubgroup.zmultiples a).index) (ob : Odd (AddSubgroup.zmultiples b).index)
    (ha : φ a = 1) (hb : φ b = 1) (s : A) : HasCross a b s φ := by
  obtain ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2⟩ := exists_hasPair st hab oa ob ha hb s
  refine ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2, fun h => ?_⟩
  have h' : (circulantGraph {a, b}).Adj u v := hsup ▸ Or.inl (R.adj_of_dir d1)
  rw [circulantGraph_adj] at h'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
  have e1 : φ (u - v) = 0 := by rw [map_sub, h, sub_self]
  have e2 : φ (v - u) = 0 := by rw [map_sub, h, sub_self]
  rcases h'.2 with (h | h) | (h | h) <;> simp_all

end IndexTwo
