module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import KnownResultsPaperLib.Combinatorics.Graph.ColourSwitch

/-!
# Trading the edges of a square between two colours

The edges of a finite graph are coloured, and each colour has two edges at every vertex: it is a
set of closed tours. Four vertices make a square with two edges of one colour, `x y` and `z w`, and
two of another, `x z` and `y w`. The two colours trade these edges.

* `Fair.trade`: each colour still has two edges at every vertex.
* `Square.merge`: if the two edges of a colour are on two tours, the trade joins them.
* `isHamiltonDecomposableInto`: if each colour is one tour, the colours are Hamilton cycles that
  share the edges out.

That a colour is one tour is said with functions to `Bool`: one that does not change along the edges
of the colour is the same everywhere (`One`). Trades of this kind are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace EdgeColours

open SimpleGraph

variable {V ι : Type*} {G : SimpleGraph V} {κ : Sym2 V → ι} {p q : ι} {x y z w : V}

/-- The edges of one colour. -/
def part (G : SimpleGraph V) (κ : Sym2 V → ι) (i : ι) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ κ s(v, w) = i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Each colour has two edges at every vertex. -/
def Fair (G : SimpleGraph V) (κ : Sym2 V → ι) : Prop :=
  ∀ i v, ((part G κ i).neighborSet v).encard = 2

/-- The colour `i` is in one piece. -/
def One (G : SimpleGraph V) (κ : Sym2 V → ι) (i : ι) : Prop :=
  ∀ β : V → Bool, (∀ v w, (part G κ i).Adj v w → β v = β w) → ∀ v w, β v = β w

/-- Graphs that share the edges out are the colours of a colouring. -/
theorem exists_colour (i₀ : ι) {H : ι → SimpleGraph V}
    (disj : Pairwise fun i j => Disjoint (H i) (H j)) (sup : ⨆ i, H i = G) : ∃ κ : Sym2 V → ι, ∀ i, part G κ i = H i := by
  classical
  refine ⟨fun e => if h : ∃ i, e ∈ (H i).edgeSet then h.choose else i₀, fun i => ?_⟩
  have adj : ∀ v w, G.Adj v w ↔ ∃ i, (H i).Adj v w := fun v w => by rw [← sup, iSup_adj]
  ext v w
  simp only [part, adj]
  constructor
  · rintro ⟨h, h'⟩
    have h0 : ∃ i, s(v, w) ∈ (H i).edgeSet := h
    rw [dite_eq_left h0] at h'
    exact h' ▸ h0.choose_spec
  · intro h
    have h0 : ∃ i, s(v, w) ∈ (H i).edgeSet := ⟨i, h⟩
    refine ⟨⟨i, h⟩, ?_⟩
    rw [dite_eq_left h0]
    by_contra ne
    exact disjoint_left.1 (disj ne) _ _ h0.choose_spec h

/-- A square: `x y` and `z w` have the colour `p`, `x z` and `y w` the colour `q`. -/
structure Square (G : SimpleGraph V) (κ : Sym2 V → ι) (p q : ι) (x y z w : V) : Prop where
  xy : (part G κ p).Adj x y
  zw : (part G κ p).Adj z w
  xz : (part G κ q).Adj x z
  yw : (part G κ q).Adj y w
  xw : x ≠ w
  yz : y ≠ z

/-- The two colours of a square trade its edges. -/
def trade [DecidableEq V] (κ : Sym2 V → ι) (p q : ι) (x y z w : V) : Sym2 V → ι := fun e =>
  if e = s(x, y) ∨ e = s(z, w) then q else if e = s(x, z) ∨ e = s(y, w) then p else κ e

theorem Square.symm (S : Square G κ p q x y z w) : Square G κ q p x z y w :=
  ⟨S.xz, S.yw, S.xy, S.zw, S.xw, S.yz.symm⟩

theorem Square.flip (S : Square G κ p q x y z w) : Square G κ p q y x w z :=
  ⟨S.xy.symm, S.zw.symm, S.yw, S.xz, S.yz, S.xw⟩

theorem Square.turn (S : Square G κ p q x y z w) : Square G κ p q z w x y :=
  ⟨S.zw, S.xy, S.xz.symm, S.yw.symm, S.yz.symm, S.xw.symm⟩

variable [DecidableEq V]

theorem Square.trade_symm (S : Square G κ p q x y z w) :
    trade κ p q x y z w = trade κ q p x z y w := by
  have h1 := S.xy.ne; have h2 := S.zw.ne; have h3 := S.xz.ne; have h4 := S.yw.ne
  have h5 := S.xw; have h6 := S.yz
  funext e
  by_cases a : e = s(x, y) ∨ e = s(z, w) <;> by_cases b : e = s(x, z) ∨ e = s(y, w)
  · exfalso
    rcases a with rfl | rfl <;> rcases b with b | b <;> rw [Sym2.eq_iff] at b <;> tauto
  all_goals simp [trade, a, b]

theorem trade_flip : trade κ p q x y z w = trade κ p q y x w z := by
  funext e
  simp only [trade, Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := w) (b := z), or_comm
    (a := e = s(y, w))]

theorem trade_turn : trade κ p q x y z w = trade κ p q z w x y := by
  funext e
  simp only [trade, Sym2.eq_swap (a := z) (b := x), Sym2.eq_swap (a := w) (b := y), or_comm
    (a := e = s(z, w))]

/-- The colour `p` after the trade. -/
theorem Square.part_trade (S : Square G κ p q x y z w) (hpq : p ≠ q) {v u : V} :
    (part G (trade κ p q x y z w) p).Adj v u ↔
      ((part G κ p).Adj v u ∧ s(v, u) ≠ s(x, y) ∧ s(v, u) ≠ s(z, w)) ∨
        s(v, u) = s(x, z) ∨ s(v, u) = s(y, w) := by
  have h1 := S.xy.ne; have h2 := S.zw.ne; have h3 := S.xz.ne; have h4 := S.yw.ne
  have h5 := S.xw; have h6 := S.yz
  by_cases a : s(v, u) = s(x, y) ∨ s(v, u) = s(z, w)
  · have b : ¬ (s(v, u) = s(x, z) ∨ s(v, u) = s(y, w)) := by
      rintro b
      rcases a with a | a <;> rw [a] at b <;> rcases b with b | b <;> rw [Sym2.eq_iff] at b <;>
        tauto
    simp only [part, trade, a, ite_true, hpq.symm, and_false, b, or_false, false_iff]
    tauto
  · by_cases b : s(v, u) = s(x, z) ∨ s(v, u) = s(y, w)
    · have : G.Adj v u := by
        rcases b with b | b <;> rcases Sym2.eq_iff.1 b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [S.xz.1, S.xz.1.symm, S.yw.1, S.yw.1.symm]
      simp only [part, trade, a, b, ite_true, ite_false, this, and_true, or_true]
    · simp only [part, trade, a, b, ite_false, or_false]
      tauto

theorem part_trade_other {i : ι} (hp : i ≠ p) (hq : i ≠ q) (S : Square G κ p q x y z w) :
    part G (trade κ p q x y z w) i = part G κ i := by
  ext v u
  have edge : ∀ {a b : V} {j : ι}, (part G κ j).Adj a b → s(v, u) = s(a, b) →
      κ s(v, u) = j := fun h e => e ▸ h.2
  by_cases a : s(v, u) = s(x, y) ∨ s(v, u) = s(z, w)
  · have k : κ s(v, u) = p := a.elim (edge S.xy) (edge S.zw)
    simp only [part, trade, a, ite_true, k, hq.symm, hp.symm, and_false]
  · by_cases b : s(v, u) = s(x, z) ∨ s(v, u) = s(y, w)
    · have k : κ s(v, u) = q := b.elim (edge S.xz) (edge S.yw)
      simp only [part, trade, a, b, ite_true, ite_false, k, hq.symm, hp.symm, and_false]
    · simp only [part, trade, a, b, ite_false]

/-- At a corner, one neighbour replaces another. -/
theorem Square.corner (S : Square G κ p q x y z w) (hpq : p ≠ q) (h : Fair G κ) :
    ((part G (trade κ p q x y z w) p).neighborSet x).encard = 2 := by
  have h1 := S.xy.ne; have h2 := S.zw.ne; have h3 := S.xz.ne; have h4 := S.yw.ne
  have h5 := S.xw; have h6 := S.yz
  have e : (part G (trade κ p q x y z w) p).neighborSet x =
      insert z ((part G κ p).neighborSet x \ {y}) := by
    ext n
    simp only [mem_neighborSet, S.part_trade hpq, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
    grind
  have hz : z ∉ (part G κ p).neighborSet x := fun k => hpq (k.2.symm.trans S.xz.2)
  have hy : y ∈ (part G κ p).neighborSet x := S.xy
  rw [e, Set.encard_exchange hz hy, h]

theorem Square.fair_left (S : Square G κ p q x y z w) (hpq : p ≠ q) (h : Fair G κ) (v : V) :
    ((part G (trade κ p q x y z w) p).neighborSet v).encard = 2 := by
  by_cases a : v = x
  · rw [a]; exact S.corner hpq h
  by_cases b : v = y
  · rw [b, trade_flip]; exact S.flip.corner hpq h
  by_cases c : v = z
  · rw [c, trade_turn]; exact S.turn.corner hpq h
  by_cases d : v = w
  · rw [d, trade_turn, trade_flip]; exact S.turn.flip.corner hpq h
  rw [← h p v]
  congr 1
  ext n
  simp only [mem_neighborSet, S.part_trade hpq, Sym2.eq_iff, ne_eq, a, b, c, d]
  tauto

/-- **A trade keeps two edges of each colour at every vertex.** -/
theorem Fair.trade (h : Fair G κ) (S : Square G κ p q x y z w) (hpq : p ≠ q) :
    Fair G (trade κ p q x y z w) := by
  intro i v
  by_cases a : i = p
  · rw [a]; exact S.fair_left hpq h v
  by_cases b : i = q
  · rw [b, S.trade_symm]; exact S.symm.fair_left hpq.symm h v
  · rw [part_trade_other a b S]; exact h i v

omit [DecidableEq V] in
/-- Without one of its edges, a closed tour still joins the two ends of that edge. -/
theorem bridge [Finite V] {X : SimpleGraph V} (deg : ∀ v, (X.neighborSet v).encard = 2)
    (h : X.Adj x z) {γ : V → Bool}
    (hγ : ∀ v w, X.Adj v w → s(v, w) ≠ s(x, z) → γ v = γ w) : γ x = γ z := by
  classical
  have := Fintype.ofFinite V
  by_contra ne
  wlog hx : γ x = true generalizing x z
  · exact this h.symm (fun v w h' k => hγ v w h' (by rwa [Sym2.eq_swap (a := x)]))
      (fun h' => ne h'.symm) (by cases h1 : γ x <;> cases h2 : γ z <;> simp_all)
  have hz : γ z = false := by cases h2 : γ z <;> simp_all
  -- the part of the graph where `γ` is true
  let Y : SimpleGraph V :=
    { Adj := fun v w => X.Adj v w ∧ γ v = true ∧ γ w = true
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have d : ∀ v, (Y.degree v : ℕ∞) = (Y.neighborSet v).encard := fun v => by
    rw [← Set.coe_fintypeCard, card_neighborSet_eq_degree]
  have dx : Y.degree x = 1 := by
    have e : insert z (Y.neighborSet x) = X.neighborSet x := by
      ext n
      simp only [Set.mem_insert_iff, mem_neighborSet, Y]
      constructor
      · rintro (rfl | h'); exacts [h, h'.1]
      · intro h'
        by_cases k : n = z
        · exact Or.inl k
        · exact Or.inr ⟨h', hx, (hγ x n h' (fun k' => k (Sym2.congr_right.1 k'))).symm.trans hx⟩
    have k : z ∉ Y.neighborSet x := fun k => by have := k.2.2; simp [hz] at this
    have := deg x
    rw [← e, Set.encard_insert_of_notMem k, ← d] at this
    have : Y.degree x + 1 = 2 := by exact_mod_cast this
    omega
  obtain ⟨v, hv, odd⟩ := Y.exists_ne_odd_degree_of_exists_odd_degree x (by rw [dx]; exact odd_one)
  have dv : Y.degree v = 0 ∨ Y.degree v = 2 := by
    by_cases t : γ v = true
    · right
      have e : Y.neighborSet v = X.neighborSet v := by
        ext n
        simp only [mem_neighborSet, Y]
        refine ⟨fun h' => h'.1, fun h' => ⟨h', t, (hγ v n h' fun k => ?_).symm.trans t⟩⟩
        rcases Sym2.eq_iff.1 k with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hv rfl, by simp [hz] at t]
      have := (d v).trans ((congrArg Set.encard e).trans (deg v))
      exact_mod_cast this
    · left
      have e : Y.neighborSet v = ∅ := Set.eq_empty_of_forall_notMem fun n h' => t h'.2.1
      have := (d v).trans ((congrArg Set.encard e).trans Set.encard_empty)
      exact_mod_cast this
  rcases dv with h' | h' <;> rw [h'] at odd <;> revert odd <;> decide

/-- **A trade joins two tours.** `Z` tells the two tours apart. What does not change along the edges
of the colour after the trade did not change along those before. -/
theorem Square.merge [Finite V] (S : Square G κ p q x y z w) (hpq : p ≠ q) (h : Fair G κ)
    {Z : V → Bool} (hZ : ∀ v u, (part G κ q).Adj v u → Z v = Z u) (sep : Z x ≠ Z y)
    {β : V → Bool} (hβ : ∀ v u, (part G (trade κ p q x y z w) q).Adj v u → β v = β u) :
    ∀ v u, (part G κ q).Adj v u → β v = β u := by
  rw [S.trade_symm] at hβ
  have old : ∀ v u, (part G κ q).Adj v u → s(v, u) ≠ s(x, z) → s(v, u) ≠ s(y, w) → β v = β u :=
    fun v u h' a b => hβ v u ((S.symm.part_trade hpq.symm).2 (Or.inl ⟨h', a, b⟩))
  have e1 : β x = β y := hβ _ _ ((S.symm.part_trade hpq.symm).2 (Or.inr (Or.inl rfl)))
  have e2 : β z = β w := hβ _ _ ((S.symm.part_trade hpq.symm).2 (Or.inr (Or.inr rfl)))
  have key : β x = β z := by
    have := bridge (h q) S.xz (γ := fun v => β v && (Z v == Z x)) fun v u h' a => by
      by_cases b : s(v, u) = s(y, w)
      · have zy : (Z y == Z x) = false := by simpa using sep.symm
        have zw : (Z w == Z x) = false := by rw [← hZ _ _ S.yw]; exact zy
        rcases Sym2.eq_iff.1 b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zy, zw]
      · simp only [old v u h' a b, hZ v u h']
    simpa [← hZ _ _ S.xz] using this
  intro v u h'
  by_cases a : s(v, u) = s(x, z)
  · rcases Sym2.eq_iff.1 a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key, key.symm]
  by_cases b : s(v, u) = s(y, w)
  · have : β y = β w := by rw [← e1, key, e2]
    rcases Sym2.eq_iff.1 b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this, this.symm]
  exact old v u h' a b

omit [DecidableEq V] in
/-- **Colours that are one tour each** are Hamilton cycles that share the edges out. -/
theorem isHamiltonDecomposableInto [Finite V] [Nonempty V] {n : ℕ} {κ : Sym2 V → Fin n}
    (h : Fair G κ) (one : ∀ i, One G κ i) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G n := by
  have conn : ∀ i, (part G κ i).Connected := fun i => by
    refine (connected_iff _).2 ⟨fun v w => ?_, inferInstance⟩
    classical
    have := one i (fun a => decide ((part G κ i).Reachable v a)) (fun a b hab =>
      decide_eq_decide.2 ⟨fun h' => h'.trans hab.reachable, fun h' => h'.trans hab.symm.reachable⟩)
      v w
    exact (decide_eq_decide.1 this).1 (Reachable.refl v)
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2 ⟨part G κ,
    PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨fun i =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨‹_›, inferInstance, ⟨fun _ _ h' => h'.1, h i⟩, conn i⟩, fun i j hij => ?_, ?_⟩⟩
  · refine disjoint_left.2 ?_
    exact fun v w h1 h2 => hij (h1.2.symm.trans h2.2)
  · ext v w
    simp [iSup_adj, part]

end EdgeColours
