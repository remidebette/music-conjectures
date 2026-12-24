module

public import MusicConjectures.Paths.LiftedSameClass
public import MusicConjectures.Paths.LiftedSwitchGroup

/-!
# Two steps in the same class modulo the third, even shifts

Three steps `s`, `r`, `t`, with `t = r + l s`, and `s` of even order and of even index `d ≥ 4`. The
two tours `0, r, 2 r, …` and `0, t, 2 t, …` go through the classes in the same order
(`LiftedSameClass.lean`). Here their shifts are even, and so is `l`.

* `same_rows`: the first tour gives its last gap, and one exchange with `s` in each of the gaps 2 to
  `d - 2`, at the heights 1 and 0 in turn. The first of them has no partner and cuts off a closed
  tour of six places. The square of `r` and `t` from the class 1 to the class 3, at the height 1
  only, joins it to the rest.
* `same_snake`: the second tour gives the gap between the classes 0 and 1. It passes the two edges
  of that square the same way, since `l` is even, and stays one tour.
* **`LiftedTours.isHamiltonDecomposableInto_of_same_class_even`**: any finite commutative group.

When the shifts are odd, `LiftedSameClass.lean` applies. The preprint of Q. Peng and P. Wu (December
2026, zenodo.25071137), unconfirmed, claims both.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

section rows

variable {α : Type*}

/-- A single exchange in each of the gaps from 2 to `N - 1`, at the heights 1 and 0 in turn. -/
def turnabout (m N : ℕ) (g : ℕ) (y : ℤ) : Prop :=
  (2 ≤ g ∧ g < N) ∧ (m : ℤ) ∣ y - (if g % 2 = 0 then 1 else 0)

/-- **The first bundle.** -/
theorem same_rows {β : ℕ → ℤ → α} {m N : ℕ} {l : ℤ} (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (oN : N % 2 = 1) (N3 : 3 ≤ N)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (straight : ∀ g < N, ∀ y, ¬ turnabout m N g y → ¬ turnabout m N g (y - 1) →
      ¬ (g = 1 ∧ (m : ℤ) ∣ y - 1 ∨ g = 2 ∧ (m : ℤ) ∣ y - (1 + l)) → β g y = β (g + 1) y)
    (turn : ∀ g < N, ∀ y, turnabout m N g y →
      β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1))
    (l1 : β 1 1 = β 2 (1 + l)) (l2 : β 2 1 = β 3 (1 + l)) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have two : ∀ y, turnabout m N 2 y ↔ (m : ℤ) ∣ y - 1 := fun y => by
    simp only [turnabout, show 2 % 2 = 0 from rfl, ite_true]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have low : ∀ g < 2, ∀ y, ¬ turnabout m N g y := fun g hg y h => by have := h.1.1; omega
  have nd : ∀ {z : ℤ}, z ≠ 0 → -m < z → z < m → ¬ (m : ℤ) ∣ z := fun h a b h' =>
    h (small h' a b)
  -- the closed tour of six places
  have t2 := turn 2 (by omega) 1 ((two _).2 (by simp))
  have a0 := left 1 rfl
  have s0 : ∀ y, β 0 y = β 1 y := fun y =>
    straight 0 (by omega) y (low 0 (by omega) _) (low 0 (by omega) _) (by omega)
  have s1 : ∀ y, ¬ (m : ℤ) ∣ y - 1 → β 1 y = β 2 y := fun y h =>
    straight 1 (by omega) y (low 1 (by omega) _) (low 1 (by omega) _) (by
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      exacts [h h', by omega])
  norm_num at t2 a0
  have six : β 1 1 = β 2 1 := by
    rw [t2.1, ← s1 2 (nd (by omega) (by omega) (by omega)), ← s0, ← s0, a0]
  have heal : β 2 (1 + l) = β 3 (1 + l) := by rw [← l1, six, l2]
  have s2 : ∀ y, ¬ (m : ℤ) ∣ y - 1 → ¬ (m : ℤ) ∣ y - 2 → β 2 y = β 3 y := fun y a b => by
    by_cases h : (m : ℤ) ∣ y - (1 + l)
    · rw [per 2 _ _ h, per 3 _ _ h, heal]
    · refine straight 2 (by omega) y (by rwa [two]) ?_ (by
        rintro (⟨h', -⟩ | ⟨-, h'⟩)
        exacts [by omega, h h'])
      rwa [two, show y - 1 - 1 = y - 2 by ring]
  -- from the column 3 on
  have key := zigzag_rows (β := fun g y => β (g + 3) y) (m := m) (N := N - 3)
    (S := fun g y => turnabout m N (g + 3) y)
    (st := fun g => if g % 2 = 1 then some 0 else none) hm h4
    (fun g y y' h' => per _ _ _ h') (by simp) (ite_eq_right (by omega)) (fun g hg => ?tr)
    (fun g hg y a b => straight (g + 3) (by omega) _ a b (by omega))
    (fun g hg y a => turn (g + 3) (by omega) _ a)
    (fun y oy => ?left) (fun y oy => ?right)
  case left =>
    simp only [zero_add]
    by_cases a : (m : ℤ) ∣ y - 1
    · rw [per 3 _ _ a, per 3 (y + 1) 2 (by convert a using 1; ring)]; exact t2.2
    · have b : ¬ (m : ℤ) ∣ y - 2 := fun h => by have := h2m.trans h; omega
      have a' : ¬ (m : ℤ) ∣ y + 1 - 1 := fun h => by have := h2m.trans h; omega
      have b' : ¬ (m : ℤ) ∣ y + 1 - 2 := by rwa [show y + 1 - 2 = y - 1 by ring]
      rw [← s2 y a b, ← s2 _ a' b', ← s1 y a, ← s1 _ a', ← s0, ← s0]
      exact left y oy
  case right =>
    simp only [show N - 3 + 3 = N by omega]
    exact right y oy
  case tr =>
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      refine Trans.first 0 (by omega) fun y => ?_
      simp only [turnabout, show ¬ (g + 3) % 2 = 0 by omega, ite_false]
      rw [show y - (0 + 2 * ((0 : ℕ) : ℤ)) = y - 0 by push_cast; ring]
      exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      refine Trans.second 0 (by omega) fun y => ?_
      simp only [turnabout, show (g + 3) % 2 = 0 by omega, ite_true]
      rw [show y - (0 + 2 * ((0 : ℕ) : ℤ) + 1) = y - 1 by push_cast; ring]
      exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
  have high : ∀ g, 3 ≤ g → g ≤ N → ∀ y, β g y = β 3 0 := fun g g1 g2 y => by
    have := key (g - 3) (by omega) y
    simpa [show g - 3 + 3 = g by omega] using this
  have h3 := fun y => high 3 le_rfl (by omega) y
  have c2 : ∀ y, β 2 y = β 3 0 := fun y => by
    by_cases a : (m : ℤ) ∣ y - 1
    · rw [per 2 _ _ a, l2, h3]
    by_cases b : (m : ℤ) ∣ y - 2
    · rw [per 2 _ _ b, ← t2.1, l2, h3]
    · rw [s2 y a b, h3]
  have c1 : ∀ y, β 1 y = β 3 0 := fun y => by
    by_cases a : (m : ℤ) ∣ y - 1
    · rw [per 1 _ _ a, l1, c2]
    · rw [s1 y a, c2]
  have all : ∀ g ≤ N, ∀ y, β g y = β 3 0 := by
    intro g hg y
    obtain rfl | rfl | rfl | h : g = 0 ∨ g = 1 ∨ g = 2 ∨ 3 ≤ g := by omega
    exacts [by rw [s0, c1], c1 y, c2 y, high g h hg y]
  intro g hg y
  rw [all g hg, all 0 (by omega)]

/-- **The second bundle.** The edges at the odd heights `z` of the gap 0 and `η` of the gap 1 are
taken out, and their ends are joined crosswise. -/
theorem same_snake {β : ℕ → ℤ → α} {m N : ℕ} {z η : ℤ} (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (N3 : 3 ≤ N) (oz : z % 2 = 1) (oη : η % 2 = 1)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (straight : ∀ g < N, ∀ y, ¬ (g = 0 ∧ (m : ℤ) ∣ y - z ∨ g = 1 ∧ (m : ℤ) ∣ y - η) →
      β g y = β (g + 1) y)
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1))
    (l1 : β 0 z = β 1 η) (l2 : β 1 z = β 2 η) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  -- read from the other end, `z` higher
  have key := switch_snake (β := fun g y => β (N - g) (y + z)) (m := m) (N := N) (k := N - 2)
    (η := η - z) hm h4 (by omega) (fun g y y' h => per _ _ _ (by convert h using 1; ring))
    (fun g hg y h => ?_) (fun y oy => ?_) (fun y oy => ?_) (Or.inl ⟨by omega, ?_, ?_⟩)
  · intro g hg y
    have all : ∀ g ≤ N, ∀ y, β g y = β N z := fun g hg y => by
      have := key (N - g) (by omega) (y - z)
      simpa [show N - (N - g) = g by omega] using this
    rw [all g hg, all 0 (by omega)]
  · have := straight (N - (g + 1)) (by omega) (y + z) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h (Or.inl ⟨by omega, by simpa using h2⟩)
      · exact h (Or.inr ⟨by omega, by convert h2 using 1; ring⟩))
    rw [show N - (g + 1) + 1 = N - g by omega] at this
    exact this.symm
  · have := right (y + z) (by omega)
    simp only [tsub_zero]
    rw [this]; congr 1; ring
  · have := left (y + z) (by omega)
    simp only [tsub_self]
    rw [this]; congr 1; ring
  · simp only [tsub_self, zero_add, sub_add_cancel, show N - (N - 2 + 1) = 1 by omega]
    exact l1
  · simp only [zero_add, sub_add_cancel, show N - (N - 1) = 1 by omega,
      show N - (N - 2) = 2 by omega]
    exact l2

end rows

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

theorem exchanges_turnabout (hd : d % 2 = 0) (h4 : 4 ≤ m) (hm : m % 2 = 0) :
    Exchanges m d (turnabout m (d - 1)) := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g y y' h1 h2
    exact ⟨h2.1, by convert Int.dvd_sub h2.2 h1 using 1; ring⟩
  · intro g y h
    have := h.1; omega
  · intro g y h1 h2
    have := small (Int.dvd_sub h2.2 h1.2) (by omega) (by omega)
    omega
  · rintro g y ⟨-, h1⟩ ⟨-, h2⟩
    have h3 := h2m.trans (Int.dvd_sub h2 h1)
    split_ifs at h3 <;> omega
  · rintro y ⟨h, h1⟩
    have h3 := h2m.trans h1
    rw [ite_eq_left (by omega)] at h3
    omega

/-- **Two tours through the classes in the same order**, even shifts. The class 0 of the first is
the last of the second, and one step along the second goes `l` higher than along the first. -/
theorem isHamiltonDecomposableInto_of_same_order_even [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hd4 : 4 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q))
    {G : SimpleGraph A} (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {b l : ℤ}
    (eb : b % 2 = 0) (el : l % 2 = 0) (hl : ¬ (m : ℤ) ∣ l)
    (q0 : ∀ y, pt s q (d - 1 : ℕ) y = pt s p (0 : ℕ) y)
    (q1 : ∀ y, pt s q (0 : ℕ) y = pt s p (1 : ℕ) (y + b))
    (q2 : ∀ y, pt s q (1 : ℕ) y = pt s p (2 : ℕ) (y + b + l))
    (q3 : ∀ y, pt s q (2 : ℕ) y = pt s p (3 : ℕ) (y + b + 2 * l)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  classical
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have S := exchanges_turnabout hd h4 hm
  have S' : Exchanges m d fun _ _ => False := singles_none.toExchanges
  -- the corners
  obtain ⟨u, hu⟩ : ∃ u, pt s p (1 : ℕ) 1 = u := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', pt s p (2 : ℕ) 1 = u' := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, pt s p (2 : ℕ) (1 + l) = x := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', pt s p (3 : ℕ) (1 + l) = x' := ⟨_, rfl⟩
  have ne_p : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → g ≠ g' → pt s p g y ≠ pt s p g' y' :=
    fun h1 h2 h3 h => h3 (T.pt_inj h1 h2 h).1
  have n1 : u ≠ u' := by rw [← hu, ← hu']; exact ne_p (by omega) (by omega) (by omega)
  have n2 : x ≠ x' := by rw [← hx, ← hx']; exact ne_p (by omega) (by omega) (by omega)
  have n3 : u ≠ x := by rw [← hu, ← hx]; exact ne_p (by omega) (by omega) (by omega)
  have n4 : u ≠ x' := by rw [← hu, ← hx']; exact ne_p (by omega) (by omega) (by omega)
  have n5 : u' ≠ x := by
    rw [← hu', ← hx]
    intro h
    have := (T.pt_eq.1 h)
    exact hl (by rw [← Int.dvd_neg]; convert this using 1; ring)
  have n6 : u' ≠ x' := by rw [← hu', ← hx']; exact ne_p (by omega) (by omega) (by omega)
  -- the edges
  have e1 : s(u, u') = s(pt s p (1 : ℕ) 1, pt s p (1 + 1 : ℕ) 1) := by rw [hu, hu']
  have e2 : s(x, x') = s(pt s p (2 : ℕ) (1 + l), pt s p (2 + 1 : ℕ) (1 + l)) := by rw [hx, hx']
  have b0 : pt s q (0 : ℕ) (1 - b) = u := by rw [q1, sub_add_cancel, hu]
  have b1 : pt s q (1 : ℕ) (1 - b) = x := by rw [q2, sub_add_cancel, hx]
  have b2 : pt s q (1 : ℕ) (1 - b - l) = u' := by
    rw [q2, show 1 - b - l + b + l = 1 by ring, hu']
  have b3 : pt s q (2 : ℕ) (1 - b - l) = x' := by
    rw [q3, show 1 - b - l + b + 2 * l = 1 + l by ring, hx']
  have e3 : s(u, x) = s(pt s q (0 : ℕ) (1 - b), pt s q (0 + 1 : ℕ) (1 - b)) := by
    rw [b0, zero_add, b1]
  have e4 : s(u', x') = s(pt s q (1 : ℕ) (1 - b - l), pt s q (1 + 1 : ℕ) (1 - b - l)) := by
    rw [b2, b3]
  have sub : ∀ {K : SimpleGraph A} {x x' y y' : A}, x ≠ x' → y ≠ y' → K.Adj x x' → K.Adj y y' →
      twoEdges x x' y y' ≤ K := fun h1 h2 h3 h4 z w h => by
    rcases (twoEdges_adj h1 h2).1 h with h | h
    · rwa [← mem_edgeSet, h, mem_edgeSet]
    · rwa [← mem_edgeSet, h, mem_edgeSet]
  have adj_of : ∀ {K : SimpleGraph A} {x x' y y' : A}, s(x, x') = s(y, y') → K.Adj y y' →
      K.Adj x x' := fun h1 h2 => by rwa [← mem_edgeSet, h1, mem_edgeSet]
  have low : ∀ g < 2, ∀ y, ¬ turnabout m (d - 1) g y := fun g hg y h => by
    have := h.1.1; omega
  have off : ¬ turnabout m (d - 1) 2 (1 + l) ∧ ¬ turnabout m (d - 1) 2 (1 + l - 1) := by
    constructor <;> rintro ⟨-, h⟩ <;> rw [ite_eq_left rfl] at h
    · exact hl (by simpa using h)
    · have := h2m.trans h; omega
  refine isHamiltonDecomposableInto_of_rows_columns_switch T T' (by omega) hm h4 D hG (X := 1)
    le_rfl (by omega) q0 q1 S (R₂ := twoEdges u u' x x') (P₂ := twoEdges u x u' x') ?_ ?_
    (fun v => ?_) ?_ ?_ (fun y hy => ?_) fun {α ρ} per rung vert zN zX => ?_
  · exact sub n1 n2 (adj_of e1 (S.rung T (by omega) (by omega) (low 1 (by omega) _)
      (low 1 (by omega) _))) (adj_of e2 (S.rung T (by omega) (by omega) off.1 off.2))
  · exact sub n3 n6 (adj_of e3 (S'.rung T' (by omega) (by omega) id id))
      (adj_of e4 (S'.rung T' (by omega) (by omega) id id))
  · rw [encard_twoEdges n1 n2 n3 n4 n5 n6, encard_twoEdges n3 n6 n1 n4 n5.symm n2]
    refine if_congr ?_ rfl rfl
    tauto
  · refine S.connected_of_switch T (by omega) hm h4 (by omega) (by omega) n1 n2 n3 n6 e1 e2
      fun {α β F} hβ l1 l2 per straight turn left right => ?_
    refine same_rows (l := l) hm h4 (by omega) (by omega) per straight turn left right ?_ ?_
    · rw [hβ, hβ, hu, hx, l1]
    · rw [hβ, hβ, hu', hx', l2]
  · refine S'.connected_of_switch T' (by omega) hm h4 (by omega) (by omega) n3 n6 n1 n2 e3 e4
      fun {α β F} hβ l1 l2 per straight turn left right => ?_
    refine same_snake (z := 1 - b) (η := 1 - b - l) hm h4 (by omega) (by omega) (by omega) per
      (fun g hg y h => straight g hg y id id h) left right ?_ ?_
    · rw [hβ, hβ, b0, b2, l1]
    · rw [hβ, hβ, b1, b3, l2]
  · rcases hy with h | h
    · exact absurd h (low 1 (by omega) _)
    · exact absurd h (low 0 (by omega) _)
  · refine zigzag_columns (r := fun g => if g % 2 = 0 then 1 else 0) (c := c) (w := c' + b)
      (by omega) le_rfl (show 1 < d - 1 by omega) per (fun g h1 h2 h3 => ?_)
      (fun g h1 h2 h3 y h5 h6 => vert g (by omega) y ?_ (by omega)) zN zX
      (fun y h1 h2 => vert (d - 1) (by omega) y ?_ (by omega))
      fun y h1 h2 => vert 1 (by omega) y ?_ (by omega)
    · have h' : turnabout m (d - 1) g (if g % 2 = 0 then 1 else 0) := ⟨⟨by omega, h2⟩, by simp⟩
      exact ⟨rung g (by omega) _ (by omega) (Or.inr (Or.inl h')),
        rung g (by omega) _ (by omega) (Or.inr (Or.inr (by simpa using h')))⟩
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | h' | ⟨-, h'⟩)
      exacts [by omega, by omega, h5 h'.2, h6 (by omega) (by have := h'.1; omega) h'.2]
    · rintro (⟨h', -⟩ | ⟨-, h'⟩ | h' | ⟨-, h'⟩)
      exacts [by omega, by omega, by have := h'.1; omega, h2 (by omega) h'.2]
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | h' | ⟨-, h'⟩)
      exacts [by omega, by omega, low 1 (by omega) _ h', low 0 (by omega) _ h']

theorem closure_neg_right (s r t : A) :
    AddSubgroup.closure {s, r, -t} = AddSubgroup.closure {s, r, t} := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_) <;>
    rintro x (rfl | rfl | rfl)
  · exact AddSubgroup.subset_closure (by simp)
  · exact AddSubgroup.subset_closure (by simp)
  · exact neg_mem (AddSubgroup.subset_closure (by simp))
  · exact AddSubgroup.subset_closure (by simp)
  · exact AddSubgroup.subset_closure (by simp)
  · have := AddSubgroup.subset_closure (k := {s, r, -x}) (show -x ∈ _ by simp)
    simpa using neg_mem this

/-- **Two steps in the same class modulo the third, even shifts**, in any finite commutative group:
`s` has even order `≥ 4` and even index `d ≥ 4`, `d r` is an even multiple of `s`, and so is
`r - t`. -/
theorem isHamiltonDecomposableInto_of_same_class_even [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d4 : 4 ≤ (AddSubgroup.zmultiples s).index)
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (h1 : r ≠ t) (h2 : r + t ≠ 0) {z c : ℤ} (hz : z • s = r - t) (ez : z % 2 = 0)
    (hc : (AddSubgroup.zmultiples s).index • r = c • s) (ec : c % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨c₁, c', T, T', D, hG⟩ :=
    exists_same_class_tours gen (by omega) r2 t2 h1 h2 ⟨z, hz⟩
  have eT := T.shift 0
  have eT' := T'.shift 0
  simp only [zero_add, zero_smul, natCast_zsmul] at eT eT'
  have h2m : (2 : ℤ) ∣ addOrderOf s := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have two : ∀ {x y : ℤ}, x • s = y • s → (2 : ℤ) ∣ x - y := fun {x y} h =>
    h2m.trans ((T.order _).1 (by rw [sub_smul, h, sub_self]))
  have e1 : c₁ % 2 = 0 := by have := two (eT.symm.trans hc); omega
  have e2 : c' % 2 = 0 := by
    have h3 := two ((smul_of_same_class hz eT').symm.trans hc)
    have h5 : (((AddSubgroup.zmultiples s).index : ℤ) * z) % 2 = 0 := by
      rw [Int.mul_emod, ez]; simp
    omega
  have ht : t = r + (-z) • s := by rw [neg_smul, hz]; abel
  -- the second tour, from its place 1 on and `c'` lower
  obtain ⟨T₂, G₂⟩ := T'.read (Or.inl rfl) 1 (-c')
  rw [← G₂] at D hG
  refine isHamiltonDecomposableInto_of_same_order_even T T₂ hd d4 hm h4 e1 (by omega) D hG
    (b := -z - c') (l := -z) (by omega) (by omega) (fun h => h1 ?_) (fun y => ?_) (fun y => ?_)
    (fun y => ?_) fun y => ?_
  · have h3 := (T.order _).2 h
    rw [ht, h3, add_zero]
  · simp only [pt]
    rw [show 1 * (((AddSubgroup.zmultiples s).index - 1 : ℕ) : ℤ) + 1 =
      (AddSubgroup.zmultiples s).index by omega, natCast_zsmul, eT']
    push_cast
    module
  all_goals
    simp only [pt]
    rw [ht]
    push_cast
    module

/-- The same when `r + t` is an even multiple of `s`. -/
theorem isHamiltonDecomposableInto_of_opposite_class_even [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d4 : 4 ≤ (AddSubgroup.zmultiples s).index)
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (h1 : r ≠ t) (h2 : r + t ≠ 0) {z c : ℤ} (hz : z • s = r + t) (ez : z % 2 = 0)
    (hc : (AddSubgroup.zmultiples s).index • r = c • s) (ec : c % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  rw [circulantGraph_neg_right]
  refine isHamiltonDecomposableInto_of_same_class_even
    ((closure_neg_right s r t).trans gen) hd d4 hm h4 r2
    (fun h => t2 (by rw [← neg_eq_zero, neg_add, h])) (fun h => h2 (by rw [h]; abel))
    (fun h => h1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)) (by rw [hz]; abel) ez hc ec

end LiftedTours
