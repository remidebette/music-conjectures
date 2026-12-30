module

public import MusicConjectures.Paths.BlockRows
public import MusicConjectures.Paths.LiftedZigzag

/-!
# One bundle with an even shift, the other with an odd number of tours

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of even order `m`, a number `d ≥ 5` of
classes. The first makes a bundle of `2 k + 1 ≥ 3` closed tours, the shift of the second is even.
The second gives away all the edges of one gap (`LiftedZigzag.lean`). The first makes the exchanges
of a block in two gaps, and single exchanges in all the others but two: an odd number of them when
`d` is odd (`BlockRows.lean`), and pairs of them when `d` is even (`LiftedRows.lean`).

* `isHamiltonDecomposableInto_of_even_shift`: the two bundles and the step `s` split into three
  Hamilton cycles. Counting parities round the second tour gives the edge where it is cut.

Westlund (Discrete Math. 331 (2014) 117–132, Lemmas 7.2–7.7) also treats an odd number of classes;
the choice of the edge and of the exchanges is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d k u Y : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- A bundle and its exchanges are connected if every labelling of the grid that agrees with them is
constant. -/
theorem connected_of_labels (T : Tour s m d p c) {B : ℕ → ℤ → Prop} (H : Heights m d c B)
    (hd : 3 ≤ d) (hm : 3 ≤ m)
    (key : ∀ {α : Type v} (β : ℕ → ℤ → α), (∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y') →
      (∀ y, β d y = β 0 (y + c)) →
      (∀ g < d, ∀ y, ¬ B g y → ¬ B g (y - 1) → β g y = β (g + 1) y) →
      (∀ g < d, ∀ y, B g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1)) →
      ∀ g ≤ d, ∀ y, β g y = β 1 0) :
    (graph s p \ rungs s p (squares d c B) ⊔ posts s p (squares d c B)).Connected := by
  set G := graph s p \ rungs s p (squares d c B) ⊔ posts s p (squares d c B)
  have key := key (fun g y => G.connectedComponentMk (pt s p g y))
    (fun g y y' h' => by rw [T.pt_eq.2 h'])
    (fun y => by
      have := T.pt_shift 1 0 y
      rw [zero_add, one_mul, one_mul] at this
      rw [this]; rfl)
    (fun g hg y h1 h2 => ConnectedComponent.sound (Adj.reachable (Or.inl
      ⟨by push_cast; exact (graph_adj T hd).2 (Or.inl rfl), fun h' => by
        push_cast at h'
        rw [rung_iff T H hd, squares_nat hg, squares_nat hg] at h'
        tauto⟩)))
    (fun g hg y h1 => by
      have h2 := (squares_nat (c := c) hg y).2 h1
      constructor <;> refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_)) <;>
        rw [post_iff T H hd hm]
      · exact Or.inl h2
      · refine Or.inr ?_
        push_cast
        rwa [add_sub_cancel_right])
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj x
  obtain ⟨i', z', rfl⟩ := T.surj y
  have low : ∀ i : ℤ, (i % d).toNat ≤ d := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((key _ (low i) _).trans (key _ (low i') _).symm)

/-- The height of the single exchange in the gap `g`, `u` or `u + 1`. -/
def rW (u Y g : ℕ) : ℤ := u + if g < Y ∧ g % 2 = 0 ∨ Y ≤ g ∧ g % 2 = 1 then 0 else 1

/-- The state before the gap `g`. -/
def stW (d Y g : ℕ) : Option ℕ :=
  if g < Y ∧ g % 2 = 1 ∨ Y ≤ g ∧ g % 2 = 0 ∨ g = d then some 0 else none

/-- The heights of the first bundle: a block in the gaps 0 and 1, and single exchanges in every
other gap but `Y - 1` and `d - 1`. -/
def blockB (m d k u Y g : ℕ) (y : ℤ) : Prop :=
  g = 0 ∧ Ev m k y ∨ g = 1 ∧ Od m k y ∨ (2 ≤ g ∧ g + 1 < d ∧ g + 1 ≠ Y) ∧ (m : ℤ) ∣ y - rW u Y g

theorem rW_cases (u Y g : ℕ) : rW u Y g = u ∨ rW u Y g = u + 1 := by
  unfold rW; split_ifs
  exacts [Or.inl (add_zero _), Or.inr rfl]

theorem heights_blockB (hd : 5 ≤ d) (hm : 2 * (2 * k + 1) ≤ m) (hu : u = 0 ∧ 3 ≤ Y ∨ u = 2 * k) :
    Heights m d c (blockB m d k u Y) where
  per g y y' h h' := by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.per h⟩
    · exact Or.inr (Or.inl ⟨h1, h2.per h⟩)
    · exact Or.inr (Or.inr ⟨h1, by convert Int.dvd_sub h2 h using 1; ring⟩)
  up g _ y := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    any_goals omega
    · exact ev_up (by omega) h2 h4
    · exact od_up (by omega) h2 h4
    · have := small (Int.dvd_sub h4 h2) (by omega) (by omega); omega
  side g _ y := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    any_goals omega
    · exact ev_od (by omega) h2 h4
    · obtain ⟨i, hi, h2⟩ := h2
      have h5 := Int.dvd_sub h2 h4
      have := rW_cases u Y (g + 1)
      have h6 : u = 0 → rW u Y (g + 1) = 0 := fun h0 => by
        rw [rW, ite_eq_left (by omega), h0]; rfl
      have := small h5 (by omega) (by omega)
      omega
    · have h5 := Int.dvd_sub h4 h2
      unfold rW at h5
      have := small h5 (by split_ifs <;> omega) (by split_ifs <;> omega)
      split_ifs at this <;> omega
  wrap y := by
    rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩) <;> omega

include p in
/-- **The first bundle is one tour.** -/
theorem connected_blockB (T : Tour s m d p c) (hd : d % 2 = 1) (hd5 : 5 ≤ d) (hk : 1 ≤ k)
    (hg : Int.gcd c m = 2 * k + 1) (hm : 2 * (2 * k + 1) ≤ m) (Y3 : 3 ≤ Y) (Yd : Y < d) :
    (graph s p \ rungs s p (squares d c (blockB m d k (2 * k) Y)) ⊔
      posts s p (squares d c (blockB m d k (2 * k) Y))).Connected := by
  refine connected_of_labels T (heights_blockB hd5 hm (Or.inr rfl)) (by omega) (by omega)
    fun β per wrap straight turn => ?_
  have later : ∀ g, 2 ≤ g → ∀ y, blockB m d k (2 * k) Y g y ↔
      (g + 1 < d ∧ g + 1 ≠ Y) ∧ (m : ℤ) ∣ y - rW (2 * k) Y g := by
    intro g h1 y
    constructor
    · rintro (⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, h3⟩)
      exacts [by omega, by omega, ⟨h2.2, h3⟩]
    · exact fun h => Or.inr (Or.inr ⟨⟨h1, h.1⟩, h.2⟩)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = if Y = 3 then 3 else 2 := ⟨_, rfl⟩
  have g2 : 2 ≤ g₀ := by rw [hg₀]; split_ifs <;> omega
  have g3 : g₀ + 1 < d ∧ g₀ + 1 ≠ Y ∧ (g₀ = 3 ∧ Y = 3 ∨ g₀ = 2 ∧ 3 < Y) := by
    split_ifs at hg₀ <;> omega
  refine rows_odd_const β (blockB m d k (2 * k) Y) hk hg hm per wrap straight turn (g₀ := g₀)
    (st := stW d Y) (fun y => ?_) (fun y => ?_) g2 (by omega) (fun g h1 h2 y h => ?_) (fun y => ?_)
    (ite_eq_left (by omega)) (ite_eq_left (by omega)) fun g h1 h2 => ?_
  · constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      exacts [h, by omega, by omega]
    · exact fun h => Or.inl ⟨rfl, h⟩
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      exacts [by omega, h, by omega]
    · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
  · have := ((later g h1 y).1 h).1
    omega
  · rw [later _ g2, rW, ite_eq_left (by omega), add_zero]
    push_cast
    exact ⟨And.right, fun h => ⟨⟨g3.1, g3.2.1⟩, h⟩⟩
  · by_cases hU : g + 1 < d ∧ g + 1 ≠ Y
    · by_cases h3 : g < Y ∧ g % 2 = 0 ∨ Y ≤ g ∧ g % 2 = 1
      · rw [show stW d Y g = none from ite_eq_right (by omega),
          show stW d Y (g + 1) = some 0 from ite_eq_left (by omega)]
        refine Trans.first 0 (by omega) fun y => ?_
        rw [later g (by omega), rW, ite_eq_left h3]
        simp [hU]
      · rw [show stW d Y g = some 0 from ite_eq_left (by omega),
          show stW d Y (g + 1) = none from ite_eq_right (by omega)]
        refine Trans.second 0 (by omega) fun y => ?_
        rw [later g (by omega), rW, ite_eq_right h3]
        simp [hU]
    · have h3 : stW d Y (g + 1) = stW d Y g := by
        by_cases h4 : g < Y ∧ g % 2 = 1 ∨ Y ≤ g ∧ g % 2 = 0 ∨ g = d
        · exact (ite_eq_left (by omega)).trans (ite_eq_left h4).symm
        · exact (ite_eq_right (by omega)).trans (ite_eq_right h4).symm
      rw [h3]
      exact Trans.idle _ fun y h => hU ((later g (by omega) y).1 h).1

include p in
/-- **The first bundle is one tour**, on an even number of classes. -/
theorem connected_blockB_even (T : Tour s m d p c) (hd : d % 2 = 0) (hd5 : 5 ≤ d) (hk : 1 ≤ k)
    (hg : Int.gcd c m = 2 * k + 1) (hm : 2 * (2 * k + 1) ≤ m) (Y3 : 3 ≤ Y) (Yd : Y < d) :
    (graph s p \ rungs s p (squares d c (blockB m d k 0 Y)) ⊔
      posts s p (squares d c (blockB m d k 0 Y))).Connected := by
  have later : ∀ g, 2 ≤ g → ∀ y, blockB m d k 0 Y g y ↔
      (g + 1 < d ∧ g + 1 ≠ Y) ∧ (m : ℤ) ∣ y - rW 0 Y g := by
    intro g h1 y
    constructor
    · rintro (⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, h3⟩)
      exacts [by omega, by omega, ⟨h2.2, h3⟩]
    · exact fun h => Or.inr (Or.inr ⟨⟨h1, h.1⟩, h.2⟩)
  refine connected_row T (heights_blockB hd5 hm (Or.inl ⟨rfl, Y3⟩)) (by omega) (by omega) hk hg
    (h := 0) (fun y => ?_) (fun y => ?_) (by simp)
    (st := fun g => if g < Y ∧ g % 2 = 1 ∨ Y ≤ g ∧ g % 2 = 0 ∧ g ≠ d then some 0
      else none) (ite_eq_right (by omega)) (ite_eq_right (by omega)) fun g h1 h2 => ?_
  · constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      exacts [h, by omega, by omega]
    · exact fun h => Or.inl ⟨rfl, h⟩
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      exacts [by omega, h, by omega]
    · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
  · by_cases hU : g + 1 < d ∧ g + 1 ≠ Y
    · by_cases h3 : g < Y ∧ g % 2 = 0 ∨ Y ≤ g ∧ g % 2 = 1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        refine Trans.first 0 (by omega) fun y => ?_
        rw [later g h1, rW, ite_eq_left h3]
        simp [hU]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        refine Trans.second 0 (by omega) fun y => ?_
        rw [later g h1, rW, ite_eq_right h3]
        simp [hU]
    · by_cases h3 : g < Y ∧ g % 2 = 1 ∨ Y ≤ g ∧ g % 2 = 0 ∧ g ≠ d
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
        exact Trans.idle _ fun y h => hU ((later g h1 y).1 h).1
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
        exact Trans.idle _ fun y h => hU ((later g h1 y).1 h).1

/-- **Joining, the first tour well read.** The second tour gives away its last gap, from the column
`Y` of the first to its column 0. -/
theorem isHamiltonDecomposableInto_of_block [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd5 : 5 ≤ d) (hm : m % 2 = 0) (m0 : 0 < m) (hk : 1 ≤ k)
    (hg : Int.gcd c m = 2 * k + 1) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) {G :
        SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {b : ℤ} (Y3 : 3 ≤ Y) (Yd : Y < d)
    (q0 : ∀ y, pt s q (0 : ℕ) y = pt s p (0 : ℕ) y)
    (qY : ∀ y, pt s q (d - 1 : ℕ) y = pt s p Y (y + b)) (par : (Y + b) % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have hm2 : 2 * (2 * k + 1) ≤ m := by
    obtain ⟨e, he⟩ : 2 * k + 1 ∣ m := by rw [← hg]; exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
    have h1 : e ≠ 0 := by rintro rfl; omega
    have h2 : e ≠ 1 := by rintro rfl; omega
    rw [he, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hm3 : 3 ≤ m := by omega
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  obtain ⟨u, hu, u2, con⟩ : ∃ u, (u = 0 ∧ 3 ≤ Y ∨ u = 2 * k) ∧ u % 2 = 0 ∧
      (graph s p \ rungs s p (squares d c (blockB m d k u Y)) ⊔
        posts s p (squares d c (blockB m d k u Y))).Connected := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exact ⟨0, Or.inl ⟨rfl, Y3⟩, rfl, connected_blockB_even T h hd5 hk hg hm2 Y3 Yd⟩
    · exact ⟨2 * k, Or.inr rfl, by omega, connected_blockB T h hd5 hk hg hm2 Y3 Yd⟩
  have H : Heights m d c (blockB m d k u Y) := heights_blockB hd5 hm2 hu
  have S' : Singles m d (fun _ _ => False) fun _ => none := singles_none
  set S := squares d c (blockB m d k u Y)
  set R' := across s q (squares d c' (gives d fun _ _ => False))
  set P' := along s q (squares d c' (takes d fun _ _ => False))
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- the edges of `s` that each tour takes, seen in the first
  have own : ∀ g < d, ∀ y, (posts s p S).Adj (pt s p g y) (pt s p g (y + 1)) →
      blockB m d k u Y g y ∨ 1 ≤ g ∧ blockB m d k u Y (g - 1) y := by
    intro g hg y h
    rw [post_iff T H (by omega) hm3] at h
    rcases h with h | h
    · exact Or.inl ((squares_nat hg y).1 h)
    rcases Nat.eq_zero_or_pos g with rfl | h1
    · rw [squares_pred (by omega)] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    · rw [show (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) by omega, squares_nat (by omega)] at h
      exact Or.inr ⟨h1, h⟩
  have other : ∀ g < d, ∀ y, P'.Adj (pt s p g y) (pt s p g (y + 1)) →
      g = 0 ∧ y % 2 = 1 ∨ g = Y ∧ (y - b) % 2 = 0 := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨g', hg', y', h1, h2⟩ := takes_of_adj T' (S'.takes_per hm) (by omega) hm3 h
    rcases h2 with ⟨rfl, h2⟩ | ⟨h3, h2⟩ | h2 | ⟨-, h2⟩
    · rw [q0] at h1
      obtain ⟨rfl, h3⟩ := col hg (by omega) h1
      have := h2m.trans h3
      exact Or.inl ⟨rfl, by omega⟩
    · obtain rfl : g' = d - 1 := by omega
      rw [qY] at h1
      obtain ⟨rfl, h3⟩ := col hg (by omega) h1
      have := h2m.trans h3
      exact Or.inr ⟨rfl, by omega⟩
    · exact h2.elim
    · exact h2.elim
  have lP : posts s p S ≤ circulantGraph {s} := posts_le T hm3
  have lP' : P' ≤ circulantGraph {s} := along_le T' hm3
  have even_ev : ∀ {y : ℤ}, Ev m k y → y % 2 = 0 := by
    rintro y ⟨i, -, h⟩; have := h2m.trans h; omega
  have odd_od : ∀ {y : ℤ}, Od m k y → y % 2 = 1 := by
    rintro y ⟨i, -, h⟩; have := h2m.trans h; omega
  have meet : ∀ v, (posts s p S).Adj v (v + s) → ¬ P'.Adj v (v + s) := by
    intro v h1 h2
    obtain ⟨i, y, rfl⟩ := T.surj v
    rw [T.pt_mod (by omega) i y, pt_add] at h1 h2
    have hg : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    generalize (i % d).toNat = g at *
    generalize y + i / d * c = z at *
    have h1 := own g hg z h1
    rcases other g hg z h2 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · rcases h1 with (⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩) | ⟨h1, -⟩
      exacts [by have := even_ev h1; omega, by omega, by omega, by omega]
    · rcases h1 with (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩) | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩
      any_goals omega
      have h1 := h2m.trans h1
      unfold rW at h1
      split_ifs at h1 <;> omega
  have D' : Disjoint (posts s p S) P' := by
    rw [disjoint_left]
    intro v v' h1 h2
    rcases (step_adj (T.step_ne hm3)).1 (lP h1) with rfl | rfl
    · exact meet v h1 h2
    · refine meet (v - s) ?_ ?_ <;> rw [sub_add_cancel]
      exacts [h1.symm, h2.symm]
  refine isHamiltonDecomposableInto_of_exchanges T T' (by omega) hm3 (R := rungs s p S)
    (P := posts s p S) (R' := R') (P' := P') rungs_le lP across_le lP'
    ((cut_squares T H (by omega)).encard_eq T (by omega) hm3)
    (encard_across T' S'.gives_per (S'.takes_per hm) (by omega) hm3 (S'.deg (by omega))) D hG D'
    con (S'.connected T' (by omega) hm (by omega)) ?_
  -- the columns
  set K := (circulantGraph {s} \ posts s p S ⊔ rungs s p S) \ P' ⊔ R'
  let ρ : ℕ → ℤ → K.ConnectedComponent := fun g y => K.connectedComponentMk (pt s p g y)
  have per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y' := fun g y y' h' => by
    simp only [ρ]; rw [T.pt_eq.2 h']
  have link : ∀ g < d, ∀ y, blockB m d k u Y g y →
      ρ g y = ρ (g + 1) y ∧ ρ g (y + 1) = ρ (g + 1) (y + 1) := by
    intro g hg y hy
    have hy := (squares_nat (c := c) hg y).2 hy
    have go : ∀ z, (rungs s p S).Adj (pt s p g z) (pt s p (g + 1) z) → ρ g z = ρ (g + 1) z := by
      intro z hz
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inr ?_, fun h' => ?_⟩))
      · push_cast; exact hz
      · refine disjoint_left.1 (disjoint_step T (by omega) hm3) _ _ (rungs_le hz) ?_
        have := lP' h'
        push_cast at this; exact this
    exact ⟨go y ((rung_iff T H (by omega)).2 (Or.inl hy)),
      go (y + 1) ((rung_iff T H (by omega)).2 (Or.inr (by rwa [add_sub_cancel_right])))⟩
  have vert : ∀ g < d, ∀ y, ¬ (blockB m d k u Y g y ∨ 1 ≤ g ∧ blockB m d k u Y (g - 1) y) →
      ¬ (g = 0 ∧ y % 2 = 1 ∨ g = Y ∧ (y - b) % 2 = 0) → ρ g y = ρ g (y + 1) := by
    intro g hg y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, fun h' =>
      h1 (own g hg y h')⟩, fun h' => h2 (other g hg y h')⟩))
    rw [step_adj (T.step_ne hm3), pt_add]
    exact Or.inl rfl
  have single : ∀ g, 2 ≤ g → g + 1 < d → g + 1 ≠ Y → blockB m d k u Y g (rW u Y g) :=
    fun g h1 h2 h3 => Or.inr (Or.inr ⟨⟨h1, h2, h3⟩, by simp⟩)
  have free : ∀ g, 2 ≤ g → g < d → ∀ y, (g + 1 < d → g + 1 ≠ Y → ¬ (m : ℤ) ∣ y - rW u Y g) →
      (3 ≤ g → g ≠ Y → ¬ (m : ℤ) ∣ y - rW u Y (g - 1)) → (g = 2 → ¬ Od m k y) →
      ¬ (blockB m d k u Y g y ∨ 1 ≤ g ∧ blockB m d k u Y (g - 1) y) := by
    intro g h1 h2 y h3 h4 h5
    rintro ((⟨h6, -⟩ | ⟨h6, -⟩ | ⟨h6, h7⟩) | ⟨-, ⟨h6, -⟩ | ⟨h6, h7⟩ | ⟨h6, h7⟩⟩)
    · omega
    · omega
    · exact h3 h6.2.1 h6.2.2 h7
    · omega
    · exact h5 (by omega) h7
    · exact h4 (by omega) (by omega) h7
  obtain ⟨a1, a2⟩ := chain_down (by omega) per (r := rW u Y) (lo := 2) (hi := Y - 1)
    (fun g h1 h2 => link g (by omega) _ (single g h1 (by omega) (by omega)))
    (fun g h1 h2 y h3 h4 => vert g (by omega) y (free g (by omega) (by omega) y
      (fun _ h5 => h4 (by omega)) (fun _ _ => h3) (by omega)) (by omega))
  obtain ⟨b1, b2⟩ := chain_down (by omega) per (r := rW u Y) (lo := Y) (hi := d - 1)
    (fun g h1 h2 => link g (by omega) _ (single g (by omega) (by omega) (by omega)))
    (fun g h1 h2 y h3 h4 => vert g (by omega) y (free g (by omega) (by omega) y
      (fun h5 _ => h4 (by omega)) (fun _ _ => h3) (by omega)) (by omega))
  -- the column 0 is joined whole to the column `Y`
  have over : ∀ y, ρ Y (y + b) = ρ 0 (y + c') := by
    intro y
    have h1 : R'.Adj (pt s q (d - 1 : ℕ) y) (pt s q ((d - 1 : ℕ) + 1) y) :=
      (across_adj T' S'.gives_per (by omega)).2
        (Or.inl ⟨(squares_nat (by omega) y).2 (Or.inl (by omega)), rfl⟩)
    have h2 : K.connectedComponentMk (pt s q (d - 1 : ℕ) y) =
        K.connectedComponentMk (pt s q ((d - 1 : ℕ) + 1) y) :=
      ConnectedComponent.sound (Adj.reachable (Or.inr h1))
    have := T'.pt_shift 1 0 y
    rw [zero_add, one_mul, one_mul] at this
    have h3 := q0 (y + c')
    push_cast at h3
    rw [qY, show ((d - 1 : ℕ) : ℤ) + 1 = d by omega, this, h3] at h2
    exact h2
  have left : ∀ y, ¬ Ev m k y → ρ 0 y = ρ 0 (y + 1) := by
    intro y hy
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · refine vert 0 (by omega) y ?_ (by omega)
      rintro ((⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩) | ⟨h1, -⟩)
      exacts [hy h1, by omega, by omega, by omega]
    · have e1 := over (y - c')
      have e2 := over (y - c' + 1)
      rw [sub_add_cancel] at e1
      rw [show y - c' + 1 + c' = y + 1 by ring] at e2
      rw [← e1, ← e2, add_right_comm]
      by_cases h1 : Y < d - 1 ∧ (m : ℤ) ∣ y - c' + b - rW u Y Y
      · exact b1 h1.1 _ h1.2
      · exact vert Y Yd _ (free Y (by omega) Yd _ (fun h2 _ h3 => h1 ⟨by omega, h3⟩)
          (fun _ h2 => absurd rfl h2) (by omega)) (by omega)
  have B : Block m k (ρ 0) (ρ 1) (ρ 2) := {
    pos := hk
    lt := by omega
    pa := per 0
    pb := per 1
    pe := per 2
    ab := fun y hy => link 0 (by omega) y (Or.inl ⟨rfl, hy⟩)
    be := fun y hy => link 1 (by omega) y (Or.inr (Or.inl ⟨rfl, hy⟩))
    mid := fun y h1 h2 => vert 1 (by omega) y (by
      rintro ((⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩) | ⟨-, ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩)
      exacts [by omega, h2 h, by omega, h1 h, by omega, by omega]) (by omega) }
  have right : ∀ y, ρ 2 y = ρ 2 (y + 1) := by
    intro y
    by_cases h1 : Od m k y
    · exact B.fwd left y h1
    by_cases h2 : 2 < Y - 1 ∧ (m : ℤ) ∣ y - rW u Y 2
    · exact a1 h2.1 _ h2.2
    · exact vert 2 (by omega) y (free 2 le_rfl (by omega) y (fun _ h3 h4 => h2 ⟨by omega, h4⟩)
        (by omega) fun _ => h1) (by omega)
  have c2 : ∀ y, ρ 2 y = ρ 2 0 := fun y =>
    column_const (by omega) (per 2) (x := 0) (fun y _ => right y) y 0
  obtain ⟨c0, c1⟩ := B.all_of_right left c2
  have cY : ∀ y, ρ Y y = ρ 2 0 := fun y => by
    have := over (y - b)
    rw [sub_add_cancel] at this
    rw [this, c0]
  have final : ∀ g < d, ∀ y, ρ g y = ρ 2 0 := by
    intro g hg y
    rcases Nat.lt_or_ge g 2 with h1 | h1
    · interval_cases g
      exacts [c0 y, c1 y]
    rcases Nat.lt_or_ge g Y with h2 | h2
    · exact a2 _ c2 g h1 (by omega) y
    · exact b2 _ cY g h2 (by omega) y
  refine (connected_iff _).2 ⟨fun v v' => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj v
  obtain ⟨i', z', rfl⟩ := T.surj v'
  have low : ∀ i : ℤ, (i % d).toNat < d := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((final _ (low i) _).trans (final _ (low i') _).symm)

end LiftedTours
