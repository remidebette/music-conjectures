module

public import MusicConjectures.Paths.LiftedEvenIndex
public import MusicConjectures.Paths.LiftedZigzag
public import MusicConjectures.Paths.SingleSwitchRows

/-!
# Two bundles with even shifts, and one square switched at a single height

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of even order `m ≥ 4`, an even number
`d ≥ 6` of classes, and both shifts even. When the graph of the classes is bipartite,
exchanges of squares with `s` alone cannot leave three closed tours, by parity (a whole gap given
away by one tour can: `LiftedParallel.lean`). Here the two bundles also exchange the edges of one
square, at one height only. This square has two edges of each bundle, and the second
bundle passes its two edges the same way.

* `isHamiltonDecomposableInto_of_switch`: then the two bundles and the step `s` split into three
  Hamilton cycles. The tours are read from a corner of the square (`SingleSwitchRows.lean`).

The exchange of a whole gap is that of J. Liu, J. Combin. Theory Ser. B 88 (2003), quoted by
E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.9 p. 121. The single square is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

section pairs

variable {V : Type*}

/-- Two edges. -/
def twoEdges (a b u z : V) : SimpleGraph V := fromEdgeSet {s(a, b), s(u, z)}

theorem twoEdges_adj {a b u z x y : V} (h1 : a ≠ b) (h2 : u ≠ z) :
    (twoEdges a b u z).Adj x y ↔ s(x, y) = s(a, b) ∨ s(x, y) = s(u, z) := by
  rw [twoEdges, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine and_iff_left_of_imp ?_
  rintro h rfl
  rcases h with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  exacts [h1 (h3.symm.trans h4), h1 (h4.symm.trans h3), h2 (h3.symm.trans h4),
    h2 (h4.symm.trans h3)]

open Classical in
/-- Each of the four ends has one neighbour. -/
theorem encard_twoEdges {a b u z : V} (h1 : a ≠ b) (h2 : u ≠ z) (h3 : a ≠ u) (h4 : a ≠ z)
    (h5 : b ≠ u) (h6 : b ≠ z) (v : V) : ((twoEdges a b u z).neighborSet v).encard =
      if v = a ∨ v = b ∨ v = u ∨ v = z then 1 else 0 := by
  have key : ∀ w, (∀ y, (twoEdges a b u z).Adj v y ↔ y = w) →
      ((twoEdges a b u z).neighborSet v).encard = 1 := fun w h => by
    rw [show (twoEdges a b u z).neighborSet v = {w} from Set.ext h, Set.encard_singleton]
  have adj := fun y => twoEdges_adj (x := v) (y := y) h1 h2
  simp only [Sym2.eq_iff] at adj
  split_ifs with h
  · rcases h with rfl | rfl | rfl | rfl
    · exact key b fun y => by rw [adj]; tauto
    · exact key a fun y => by rw [adj]; have := h1.symm; tauto
    · exact key z fun y => by rw [adj]; have := h3.symm; have := h5.symm; tauto
    · exact key u fun y => by
        rw [adj]; have := h2.symm; have := h4.symm; have := h6.symm; tauto
  · rw [show (twoEdges a b u z).neighborSet v = ∅ from Set.ext fun y => by
      rw [mem_neighborSet, adj]; simp only [Set.mem_empty_iff_false]; tauto, Set.encard_empty]

theorem component_sup {K L : SimpleGraph V} {x y : V} (h : L.Adj x y) :
    (K ⊔ L).connectedComponentMk x = (K ⊔ L).connectedComponentMk y :=
  ConnectedComponent.sound (Adj.reachable (Or.inr h))

end pairs

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

theorem Tour.pt_inj (T : Tour s m d p c) {g g' : ℕ} {y y' : ℤ} (h1 : g < d) (h2 : g' < d)
    (h : pt s p g y = pt s p g' y') : g = g' ∧ (m : ℤ) ∣ y - y' := by
  have h4 := small (T.inj h) (by omega) (by omega)
  obtain rfl : g = g' := by omega
  exact ⟨rfl, T.pt_eq.1 h⟩

/-- Two edges of the tour that are the same are at the same place. -/
theorem Tour.edge_inj (T : Tour s m d p c) {g g' : ℕ} {y y' : ℤ} (h1 : g + 1 < d) (h2 : g' + 1 < d)
    (h : s(pt s p g y, pt s p (g + 1 : ℕ) y) = s(pt s p g' y', pt s p (g' + 1 : ℕ) y')) :
    g = g' ∧ (m : ℤ) ∣ y - y' := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
  · exact T.pt_inj (by omega) (by omega) h
  · have := (T.pt_inj (by omega) (by omega) h).1
    have := (T.pt_inj (by omega) (by omega) h').1
    omega

theorem Tour.edge_ne (T : Tour s m d p c) {g g' : ℕ} {y y' : ℤ} (h1 : g < d) (h2 : g' + 1 < d) :
    s(pt s p g y, pt s p g (y + 1)) ≠ s(pt s p g' y', pt s p (g' + 1 : ℕ) y') := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩
  · have := (T.pt_inj (by omega) (by omega) h).1
    have := (T.pt_inj (by omega) (by omega) h').1
    omega
  · have := (T.pt_inj (by omega) (by omega) h).1
    have := (T.pt_inj (by omega) (by omega) h').1
    omega

/-- A bundle with one gap given away, whose edges at the places `(i, y)` and `(k, η)` are then
exchanged for two others, is one tour if its rows are joined. -/
theorem Exchanges.connected_of_switch {B : ℕ → ℤ → Prop} (P : Exchanges m d B)
    (T : Tour s m d p c) (hd : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m) {i k : ℕ} {z η : ℤ}
    (hi : i + 1 < d) (hk : k + 1 < d) {a b u w a' b' u' w' : A} (n1 : a ≠ b) (n2 : u ≠ w)
    (n3 : a' ≠ b') (n4 : u' ≠ w')
    (e1 : s(a, b) = s(pt s p i z, pt s p (i + 1 : ℕ) z))
    (e2 : s(u, w) = s(pt s p k η, pt s p (k + 1 : ℕ) η))
    (rows : ∀ {α : Type v} {β : ℕ → ℤ → α} {F : A → α}, (∀ g y, β g y = F (pt s p g y)) →
      F a' = F b' → F u' = F w' →
      (∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y') →
      (∀ g < d - 1, ∀ y, ¬ B g y → ¬ B g (y - 1) →
        ¬ (g = i ∧ (m : ℤ) ∣ y - z ∨ g = k ∧ (m : ℤ) ∣ y - η) → β g y = β (g + 1) y) →
      (∀ g < d - 1, ∀ y, B g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1)) →
      (∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1)) →
      (∀ y : ℤ, y % 2 = 0 → β (d - 1) y = β (d - 1) (y + 1)) →
      ∀ g ≤ d - 1, ∀ y, β g y = β 0 0) :
    ((graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))) \ twoEdges a b u w ⊔
        twoEdges a' b' u' w').Connected := by
  set G := (graph s p \ across s p (squares d c (gives d B)) ⊔
    along s p (squares d c (takes d B))) \ twoEdges a b u w ⊔ twoEdges a' b' u' w'
  have post : ∀ g < d, ∀ y, takes d B g y →
      G.connectedComponentMk (pt s p g y) = G.connectedComponentMk (pt s p g (y + 1)) :=
    fun g hg y h => ConnectedComponent.sound (Adj.reachable (Or.inl
      ⟨P.post T hd hm h4 hg h, fun h' => by
        rw [twoEdges_adj n1 n2, e1, e2] at h'
        exact h'.elim (T.edge_ne hg hi) (T.edge_ne hg hk)⟩))
  have key := rows (β := fun g y => G.connectedComponentMk (pt s p g y))
    (F := G.connectedComponentMk) (fun _ _ => rfl)
    (component_sup ((twoEdges_adj n3 n4).2 (Or.inl rfl)))
    (component_sup ((twoEdges_adj n3 n4).2 (Or.inr rfl)))
    (fun g y y' h' => by simp only [T.pt_eq.2 h'])
    (fun g hg y h1 h2 h3 => ConnectedComponent.sound (Adj.reachable (Or.inl
      ⟨P.rung T hd (by omega) h1 h2, fun h' => by
        rw [twoEdges_adj n1 n2, e1, e2] at h'
        exact h3 (h'.imp (T.edge_inj (by omega) hi) (T.edge_inj (by omega) hk))⟩)))
    (fun g hg y h => ⟨post g (by omega) y (Or.inr (Or.inr (Or.inl h))),
      post (g + 1) (by omega) y (Or.inr (Or.inr (Or.inr ⟨by omega, by simpa using h⟩)))⟩)
    (fun y h => post 0 (by omega) y (Or.inl ⟨rfl, h⟩))
    (fun y h => post (d - 1) (by omega) y (Or.inr (Or.inl ⟨by omega, h⟩)))
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj x
  obtain ⟨i', z', rfl⟩ := T.surj y
  have low : ∀ i : ℤ, (i % d).toNat ≤ d - 1 := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((key _ (low i) _).trans (key _ (low i') _).symm)

theorem exchanges_beside {X : ℕ} {h : ℤ} (hd : d % 2 = 0) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (eh : h % 2 = 0) (X2 : 2 ≤ X) (Xd : X + 1 < d) : Exchanges m d (beside m (d - 1) X h) := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g y y' h1 h2
    exact ⟨h2.1, by convert Int.dvd_sub h2.2 h1 using 1; ring⟩
  · intro g y h1
    have := h1.1
    omega
  · intro g y h1 h2
    have := small (Int.dvd_sub h2.2 h1.2) (by omega) (by omega)
    omega
  · rintro g y ⟨⟨a1, a2, a3⟩, h1⟩ ⟨⟨b1, b2, b3⟩, h2⟩
    have h3 := h2m.trans (Int.dvd_sub h2 h1)
    unfold sideHeight at h3
    split_ifs at h3 <;> omega
  · rintro y ⟨⟨a1, a2, a3⟩, h1⟩
    have h3 := h2m.trans h1
    unfold sideHeight at h3
    split_ifs at h3 <;> omega

/-- The first bundle, with one square switched. -/
theorem connected_first (T : Tour s m d p c) (hd : d % 2 = 0) (hd3 : 3 ≤ d) (hm : m % 2 = 0)
    (h4 : 4 ≤ m) {X j : ℕ} {h ζ : ℤ} (eh : h % 2 = 0) (X2 : 2 ≤ X) (Xd : X + 1 < d) (j2 : 2 ≤ j)
    (jd : j + 1 < d) {a a' u x : A} (ha : pt s p (0 : ℕ) 0 = a) (ha' : pt s p (1 : ℕ) 0 = a')
    (hp : u = pt s p j ζ ∧ x = pt s p (j + 1 : ℕ) ζ ∨
      u = pt s p (j + 1 : ℕ) ζ ∧ x = pt s p j ζ)
    (n1 : a ≠ a') (n2 : u ≠ x) (n3 : a ≠ u) (n6 : a' ≠ x)
    (e1 : s(a, a') = s(pt s p (0 : ℕ) 0, pt s p (0 + 1 : ℕ) 0))
    (e2 : s(u, x) = s(pt s p j ζ, pt s p (j + 1 : ℕ) ζ)) :
    ((graph s p \ across s p (squares d c (gives d (beside m (d - 1) X h))) ⊔
      along s p (squares d c (takes d (beside m (d - 1) X h)))) \ twoEdges a a' u x ⊔
        twoEdges a u a' x).Connected := by
  refine (exchanges_beside hd hm h4 eh X2 Xd).connected_of_switch T hd3 hm h4 (by omega) jd n1 n2
    n3 n6 e1 e2 fun {α β F} hβ l1 l2 per straight turn left right => ?_
  refine switch_rows (j := j) (ζ := ζ) hm h4 eh (by omega) X2 (by omega) j2 (by omega) per
    (fun g hg y h1 h2 h3 => straight g hg y h1 h2 (by simpa using h3)) turn left right ?_
  rw [hβ, hβ, hβ, hβ, ha, ha', l1, l2]
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg F h1, congrArg F h2⟩
  · exact Or.inr ⟨congrArg F h1, congrArg F h2⟩

/-- The second bundle, with one square switched. -/
theorem connected_second (T : Tour s m d q c') (hd3 : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    {k : ℕ} {η : ℤ} (kd : k + 2 < d) {a a' u x : A} (ha : pt s q (d - 1 : ℕ) 0 = a)
    (hu : pt s q (d - 2 : ℕ) 0 = u)
    (hq : η % 2 = 0 ∧ a' = pt s q (k + 1 : ℕ) η ∧ x = pt s q k η ∨
      η % 2 = 1 ∧ a' = pt s q k η ∧ x = pt s q (k + 1 : ℕ) η)
    (n1 : a ≠ a') (n2 : u ≠ x) (n3 : a ≠ u) (n6 : a' ≠ x)
    (e3 : s(a, u) = s(pt s q (d - 2 : ℕ) 0, pt s q (d - 2 + 1 : ℕ) 0))
    (e4 : s(a', x) = s(pt s q k η, pt s q (k + 1 : ℕ) η)) :
    ((graph s q \ across s q (squares d c' (gives d fun _ _ => False)) ⊔
      along s q (squares d c' (takes d fun _ _ => False))) \ twoEdges a u a' x ⊔
        twoEdges a a' u x).Connected := by
  refine singles_none.toExchanges.connected_of_switch T hd3 hm h4 (by omega) (by omega) n3 n6
    n1 n2 e3 e4 fun {α β F} hβ l1 l2 per straight turn left right => ?_
  refine switch_snake (k := k) (η := η) hm h4 (by omega) per
    (fun g hg y h1 => straight g hg y id id fun h2 => h1 (h2.imp_left fun h2 =>
      ⟨by omega, by simpa using h2.2⟩)) left right ?_
  rw [show d - 1 - 1 = d - 2 by omega, hβ, hβ, hβ, hβ, ha, hu, l1, l2]
  rcases hq with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0, congrArg F h1, congrArg F h2⟩
  · exact Or.inr ⟨h0, congrArg F h1, congrArg F h2⟩

/-- **One square at a single height.** The square has the corners `p 0 = q (d - 1)`, `p 1`,
`q (d - 2)` and `x`. The first tour joins `p 0` to `p 1`, and `q (d - 2)` to `x` at the height `ζ`
of its gap `j`. The second joins `q (d - 2)` to `q (d - 1)`, and `x` to `p 1` at the height `η` of
its gap `k`, the same way: forward if `η` is even, backward if it is odd. The next edge of the
second tour goes to the column `X` of the first, `b` higher, and `X + b` is odd. -/
theorem isHamiltonDecomposableInto_of_switch [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : d % 2 = 0) (hd6 : 6 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {X j k : ℕ} {b ζ η : ℤ} {x : A}
    (X2 : 2 ≤ X) (Xd : X + 1 < d) (q0 : ∀ y, pt s q (d - 1 : ℕ) y = pt s p (0 : ℕ) y)
    (qX : ∀ y, pt s q (0 : ℕ) y = pt s p X (y + b)) (oX : (X + b) % 2 = 1)
    (j2 : 2 ≤ j) (jd : j + 1 < d) (kd : k + 2 < d)
    (hp : pt s q (d - 2 : ℕ) 0 = pt s p j ζ ∧ x = pt s p (j + 1 : ℕ) ζ ∨
      pt s q (d - 2 : ℕ) 0 = pt s p (j + 1 : ℕ) ζ ∧ x = pt s p j ζ)
    (hq : η % 2 = 0 ∧ pt s p (1 : ℕ) 0 = pt s q (k + 1 : ℕ) η ∧ x = pt s q k η ∨
      η % 2 = 1 ∧ pt s p (1 : ℕ) 0 = pt s q k η ∧ x = pt s q (k + 1 : ℕ) η) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  classical
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  -- the heights of the exchanges, away from the edge at the height `ζ`
  obtain ⟨h, eh, hj⟩ : ∃ h : ℤ, h % 2 = 0 ∧ ¬ beside m (d - 1) X h j ζ ∧
      ¬ beside m (d - 1) X h j (ζ - 1) := by
    have j1 : j ≠ 1 := by omega
    by_cases hU : j < X ∧ j % 2 = 0 ∨ X < j ∧ j % 2 = 1
    · refine ⟨2 * (ζ / 2) + 2, by omega, ?_, ?_⟩ <;> rintro ⟨-, h⟩ <;>
        simp only [sideHeight, hU, j1, ite_true, ite_false] at h <;>
        have := small h (by omega) (by omega) <;> omega
    · refine ⟨2 * ((ζ - 1) / 2) + 2, by omega, ?_, ?_⟩ <;> rintro ⟨-, h⟩ <;>
        simp only [sideHeight, hU, j1, ite_false] at h <;>
        have := small h (by omega) (by omega) <;> omega
  have S := exchanges_beside hd hm h4 eh X2 Xd
  have S' : Exchanges m d fun _ _ => False := singles_none.toExchanges
  obtain ⟨a, ha⟩ : ∃ a, pt s p (0 : ℕ) 0 = a := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', pt s p (1 : ℕ) 0 = a' := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, pt s q (d - 2 : ℕ) 0 = u := ⟨_, rfl⟩
  have hqa : pt s q (d - 1 : ℕ) 0 = a := (q0 0).trans ha
  rw [hu] at hp
  rw [ha'] at hq
  -- the four corners are different
  have ne_p : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → g ≠ g' → pt s p g y ≠ pt s p g' y' :=
    fun h1 h2 h3 h => h3 (T.pt_inj h1 h2 h).1
  have ne_q : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → g ≠ g' → pt s q g y ≠ pt s q g' y' :=
    fun h1 h2 h3 h => h3 (T'.pt_inj h1 h2 h).1
  have n1 : a ≠ a' := by rw [← ha, ← ha']; exact ne_p (by omega) (by omega) (by omega)
  have n2 : u ≠ x := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      exact ne_p (by omega) (by omega) (by omega)
  have n3 : a ≠ u := by rw [← hqa, ← hu]; exact ne_q (by omega) (by omega) (by omega)
  have n4 : a ≠ x := by
    rcases hp with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [← ha, h2] <;>
      exact ne_p (by omega) (by omega) (by omega)
  have n5 : a' ≠ u := by
    rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [← ha', h1] <;>
      exact ne_p (by omega) (by omega) (by omega)
  have n6 : a' ≠ x := by
    rcases hq with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2] <;>
      exact ne_q (by omega) (by omega) (by omega)
  -- the two edges of each tour
  have e1 : s(a, a') = s(pt s p (0 : ℕ) 0, pt s p (0 + 1 : ℕ) 0) := by rw [ha, zero_add, ha']
  have e2 : s(u, x) = s(pt s p j ζ, pt s p (j + 1 : ℕ) ζ) := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact Sym2.eq_swap
  have e3 : s(a, u) = s(pt s q (d - 2 : ℕ) 0, pt s q (d - 2 + 1 : ℕ) 0) := by
    rw [show d - 2 + 1 = d - 1 by omega, hqa, hu]; exact Sym2.eq_swap
  have e4 : s(a', x) = s(pt s q k η, pt s q (k + 1 : ℕ) η) := by
    rcases hq with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    exact Sym2.eq_swap
  have sub : ∀ {K : SimpleGraph A} {x x' y y' : A}, x ≠ x' → y ≠ y' → K.Adj x x' → K.Adj y y' →
      twoEdges x x' y y' ≤ K := fun h1 h2 h3 h4 z w h => by
    rcases (twoEdges_adj h1 h2).1 h with h | h
    · rwa [← mem_edgeSet, h, mem_edgeSet]
    · rwa [← mem_edgeSet, h, mem_edgeSet]
  have adj_of : ∀ {K : SimpleGraph A} {x x' y y' : A}, s(x, x') = s(y, y') → K.Adj y y' →
      K.Adj x x' := fun h1 h2 => by rwa [← mem_edgeSet, h1, mem_edgeSet]
  have none0 : ∀ y, ¬ beside m (d - 1) X h 0 y := fun y h' => by have := h'.1.1; omega
  refine isHamiltonDecomposableInto_of_rows_columns_switch T T' (by omega) hm h4 D hG (by omega) Xd
    q0 qX S (R₂ := twoEdges a a' u x) (P₂ := twoEdges a u a' x) ?_ ?_ (fun v => ?_) ?_ ?_
    (fun y hy => ?_) fun {α ρ} per rung vert zN zX => ?_
  · exact sub n1 n2 (adj_of e1 (S.rung T (by omega) (by omega) (none0 _) (none0 _)))
      (adj_of e2 (S.rung T (by omega) jd hj.1 hj.2))
  · exact sub n3 n6 (adj_of e3 (S'.rung T' (by omega) (by omega) id id))
      (adj_of e4 (S'.rung T' (by omega) (by omega) id id))
  · rw [encard_twoEdges n1 n2 n3 n4 n5 n6, encard_twoEdges n3 n6 n1 n4 n5.symm n2]
    refine if_congr ?_ rfl rfl
    tauto
  · exact connected_first T hd (by omega) hm h4 eh X2 Xd j2 jd ha ha' hp n1 n2 n3 n6 e1 e2
  · exact connected_second T' (by omega) hm h4 kd hqa hu hq n1 n2 n3 n6 e3 e4
  · rcases hy with ⟨h1, -⟩ | ⟨⟨a1, a2, a3⟩, h1⟩
    · exact absurd rfl h1.2.2
    · have h1 := h2m.trans h1
      unfold sideHeight at h1
      split_ifs at h1 <;> omega
  · refine zigzag_columns (r := sideHeight X h) (c := c) (w := c' + b) (by omega) (by omega)
      (show X < d - 1 by omega) per (fun g h1 h2 h3 => ?_)
      (fun g h1 h2 h3 y h5 h6 => vert g (by omega) y ?_ (by omega)) zN zX
      (fun y h1 h2 => vert (d - 1) (by omega) y ?_ (by omega))
      fun y h1 h2 => vert X (by omega) y ?_ (by omega)
    · have h' : beside m (d - 1) X h g (sideHeight X h g) := ⟨⟨h1, h2, h3⟩, by simp⟩
      exact ⟨rung g (by omega) _ (by omega) (Or.inr (Or.inl h')),
        rung g (by omega) _ (by omega) (Or.inr (Or.inr (by simpa using h')))⟩
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | h' | ⟨-, h'⟩)
      exacts [by omega, by omega, h5 h'.2, h6 (by have := h'.1; omega)
        (by have := h'.1; omega) h'.2]
    · rintro (⟨h', -⟩ | ⟨-, h'⟩ | h' | ⟨-, h'⟩)
      exacts [by omega, by omega, by have := h'.1; omega, h2 (by have := h'.1; omega) h'.2]
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | h' | ⟨-, h'⟩)
      exacts [by omega, by omega, h'.1.2.2 rfl, h2 (by have := h'.1; omega) h'.2]

end LiftedTours
