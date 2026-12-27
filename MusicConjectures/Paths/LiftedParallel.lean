module

public import MusicConjectures.Paths.LiftedOddRing
public import MusicConjectures.Paths.ParallelColumns

/-!
# A step of even order and even index: two bundles with even shifts

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of even order `m ≥ 4`, an even number `d` of
classes, both shifts even, and every edge of the second tour between places of the first of
different parity: the graph of the classes is bipartite. This is the case that `LiftedOddRing.lean`
leaves.

* The first tour gives its last gap away whole, and makes pairs of exchanges in the others.
* The second makes a block of exchanges about a class `Q`, that it passes from a class `P` to a
  class `R`. Read from the class `X` beside `P`, the first tour meets `X, P, Q, R` in this order.
* One more exchange joins `X` to the class `Y` after it on the second tour.

Main results.

* `isHamiltonDecomposableInto_of_layout_parallel`: with such exchanges, three Hamilton cycles.
* `isHamiltonDecomposableInto_of_odd_edges`: they always exist.
* **`isHamiltonDecomposableInto_of_even_order_index`**, in any finite commutative group: the steps `s`,
  `r`, `t` generate it, `s` has even order and even index 8 or more, and `r`, `-r`, `t`, `-t` are
  different modulo `s`. If the order of `s` is 6 or more, or some homomorphism to `ZMod 2` sends `s`
  to 0 and `r` and `t` to 1, the graph of the three steps splits into three Hamilton cycles.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119. The gap
given away whole beside ordinary exchanges of the other tour is the method of J. Liu, J. Combin.
Theory Ser. B 88 (2003) 305–321, Lemma 3.18, quoted there, Theorem 5.9 p. 123, with an exchange
between two columns that run the same way, as there. The choice of the exchanges and the proof by a
signed sum (`ParallelColumns.lean`) are ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- The gap of the second tour where the exchange at the height `j` is made. -/
def gapOf (k σ n j : ℕ) : ℕ := if j = 2 * k then n else if j % 2 = σ then 0 else 1

/-- The exchanges of the second tour: one at each height up to `2 k`. -/
def chain (m k σ n g : ℕ) (y : ℤ) : Prop :=
  ∃ j : ℕ, j + 1 < 2 * k + 2 ∧ gapOf k σ n j = g ∧ (m : ℤ) ∣ y - j

theorem heights_chain {k σ n : ℕ} (hσ : σ < 2) (hk : 2 * k + 2 ≤ m) (n2 : 2 ≤ n) (nd : n + 1 < d) :
    Heights m d c' (chain m k σ n) where
  per g y y' h := fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, by convert Int.dvd_sub h3 h using 1; ring⟩
  up g _ y := by
    rintro ⟨j, h1, h2, h3⟩ ⟨j', h1', h2', h3'⟩
    have := small (Int.dvd_sub h3' h3) (by omega) (by omega)
    unfold gapOf at h2 h2'
    split_ifs at h2 h2' <;> omega
  side g _ y := by
    rintro ⟨j, h1, h2, h3⟩ ⟨j', h1', h2', h3'⟩
    have := small (Int.dvd_sub h3' h3) (by omega) (by omega)
    obtain rfl : j = j' := by omega
    omega
  wrap y := by
    rintro ⟨j, h1, h2, h3⟩
    unfold gapOf at h2
    split_ifs at h2 <;> omega

/-- **Two bundles with exchanges that fit.** -/
theorem isHamiltonDecomposableInto_of_layout_parallel [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hm : m % 2 = 0) (h4 : 4 ≤ m) (hc : c % 2 = 0)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {k σ n Q R Y : ℕ} {h₀ h₁ h₂ h₃ : ℤ}
    (hg : Int.gcd c' m = 2 * k + 2) (hσ : σ < 2) (n3 : 3 ≤ n) (nd : n + 1 < d) (hQ : Q % 2 = 0)
    (Q0 : 0 < Q) (hR : R % 2 = 1) (QR : Q < R) (Rd : R < d) (hY : Y % 2 = 1) (Y1 : 1 < Y)
    (Yd : Y + 1 < d) (YR : Y ≠ R)
    (q0 : ∀ y, pt s q (0 : ℕ) y = pt s p (1 : ℕ) (h₀ + y))
    (q1 : ∀ y, pt s q (1 : ℕ) y = pt s p Q (h₁ + y))
    (q2 : ∀ y, pt s q (2 : ℕ) y = pt s p R (h₂ + y))
    (qn : ∀ y, pt s q n y = pt s p (0 : ℕ) y)
    (qY : ∀ y, pt s q (n + 1 : ℕ) y = pt s p Y (h₃ + y))
    {B : ℕ → ℤ → Prop} (S : Exchanges m d B)
    (pairs : ∀ j, j % 2 = 1 → j + 2 ≤ d - 1 → Paired m B j)
    (one : ∀ g, 1 ≤ g → g < d - 1 →
      1 ≤ k ∧ (g + 1 = Q ∨ g = Q) ∨ ∃ r, ∀ y, B g y ↔ (m : ℤ) ∣ y - r)
    (iso : 1 ≤ k → ∀ y, ¬ B (Q - 1) y ∧ ¬ B Q y)
    (free : ∀ g y, Other m k σ Q R Y h₀ h₁ h₂ h₃ g y → ¬ B g y ∧ (1 ≤ g → ¬ B (g - 1) y))
    (lastR : ∀ y, Blk m k (1 - σ) (y - h₂) → y % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have hk : 2 * k + 2 ≤ m := Nat.le_of_dvd (by omega) (by
    rw [← hg]; exact_mod_cast Int.gcd_dvd_right c' (m : ℤ))
  have hm3 : 3 ≤ m := by omega
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have H : Heights m d c' (chain m k σ n) := heights_chain hσ hk (by omega) nd
  have B0 : ∀ y, ¬ B 0 y := fun y h => by have := S.supp 0 y h; omega
  have BN : ∀ y, ¬ B (d - 1) y := fun y h => by have := S.supp _ y h; omega
  set S' := squares d c' (chain m k σ n)
  set P := along s p (squares d c (takes d B))
  set R₁ := across s p (squares d c (gives d B))
  have lP : P ≤ circulantGraph {s} := along_le T hm3
  have lP' : posts s q S' ≤ circulantGraph {s} := posts_le T' hm3
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- the edges of `s` that each tour takes, seen in the first
  have own : ∀ g < d, ∀ y, P.Adj (pt s p g y) (pt s p g (y + 1)) → takes d B g y := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨g', hg', y', h1, h2⟩ := takes_of_adj T (S.takes_per hm) (by omega) hm3 h
    obtain ⟨rfl, h3⟩ := col hg hg' h1
    exact S.takes_per hm _ _ _ (by rw [← Int.dvd_neg, neg_sub]; exact h3) h2
  have other : ∀ g < d, ∀ y, (posts s q S').Adj (pt s p g y) (pt s p g (y + 1)) →
      Other m k σ Q R Y h₀ h₁ h₂ h₃ g y := by
    intro g hg y h
    obtain ⟨i, z, hz⟩ := T'.surj (pt s p g y)
    rw [T'.pt_mod (by omega) i z] at hz
    have hi : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    generalize (i % d).toNat = i at *
    generalize z + _ = z at *
    rw [← pt_add, hz, pt_add, post_iff T' H (by omega) hm3] at h
    -- the place of the exchange, and the end of it where we are
    obtain ⟨j, h1, h2, h3⟩ : ∃ j : ℕ, j + 1 < 2 * k + 2 ∧
        (gapOf k σ n j = i ∨ gapOf k σ n j + 1 = i) ∧ (m : ℤ) ∣ z - j := by
      rcases h with h | h
      · obtain ⟨j, h1, h2, h3⟩ := (squares_nat hi z).1 h
        exact ⟨j, h1, Or.inl h2, h3⟩
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · rw [squares_pred (by omega)] at h
        obtain ⟨j, h1, h2, h3⟩ := h
        unfold gapOf at h2
        split_ifs at h2 <;> omega
      · rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, squares_nat (by omega)] at h
        obtain ⟨j, h1, h2, h3⟩ := h
        exact ⟨j, h1, Or.inr (by omega), h3⟩
    have at_ : ∀ {g' : ℕ} {t : ℤ}, g' < d → pt s p g y = pt s p g' (t + z) →
        g = g' ∧ (m : ℤ) ∣ y - t - j := fun {g' t} h4 h5 => by
      obtain ⟨h6, h7⟩ := col hg h4 h5
      exact ⟨h6, by convert Int.dvd_add h7 h3 using 1; ring⟩
    unfold gapOf at h2
    split_ifs at h2 with e1 e2
    · subst e1
      rcases h2 with rfl | rfl
      · rw [qn, ← zero_add z] at hz
        obtain ⟨h5, h6⟩ := at_ (by omega) hz
        exact Or.inl ⟨h5, by push_cast at h6; rwa [sub_zero] at h6⟩
      · rw [qY] at hz
        obtain ⟨h5, h6⟩ := at_ (by omega) hz
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, by push_cast at h6; rwa [sub_sub] at h6⟩)))
    · have bl : ∀ {t : ℤ}, (m : ℤ) ∣ y - t - j → Blk m k σ (y - t) := fun h =>
        ⟨j, by omega, e2, h⟩
      rcases h2 with rfl | rfl
      · rw [q0] at hz
        obtain ⟨h5, h6⟩ := at_ (by omega) hz
        exact Or.inr (Or.inl ⟨h5, bl h6⟩)
      · rw [zero_add, q1] at hz
        obtain ⟨h5, h6⟩ := at_ (by omega) hz
        exact Or.inr (Or.inr (Or.inl ⟨h5, Or.inl (bl h6)⟩))
    · have bl : ∀ {t : ℤ}, (m : ℤ) ∣ y - t - j → Blk m k (1 - σ) (y - t) := fun h =>
        ⟨j, by omega, by omega, h⟩
      rcases h2 with rfl | rfl
      · rw [q1] at hz
        obtain ⟨h5, h6⟩ := at_ (by omega) hz
        exact Or.inr (Or.inr (Or.inl ⟨h5, Or.inr (bl h6)⟩))
      · rw [one_add_one_eq_two, q2] at hz
        obtain ⟨h5, h6⟩ := at_ Rd hz
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, bl h6⟩)))
  have clash : ∀ g < d, ∀ y, takes d B g y → ¬ Other m k σ Q R Y h₀ h₁ h₂ h₃ g y := by
    intro g hg y h h'
    have hf := free g y h'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨h1, h⟩
    · rcases h' with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · have := h2m.trans h; omega
      all_goals omega
    · rcases h' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      any_goals omega
      have := lastR y h; omega
    · exact hf.1 h
    · exact hf.2 h1 h
  have meet : ∀ v, P.Adj v (v + s) → ¬ (posts s q S').Adj v (v + s) := by
    intro v h1 h2
    obtain ⟨i, y, rfl⟩ := T.surj v
    rw [T.pt_mod (by omega) i y, pt_add] at h1 h2
    have hg : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    exact clash _ hg _ (own _ hg _ h1) (other _ hg _ h2)
  have D' : Disjoint P (posts s q S') := by
    rw [disjoint_left]
    intro v v' h1 h2
    rcases (step_adj (T.step_ne hm3)).1 (lP h1) with rfl | rfl
    · exact meet v h1 h2
    · refine meet (v - s) ?_ ?_ <;> rw [sub_add_cancel]
      exacts [h1.symm, h2.symm]
  refine isHamiltonDecomposableInto_of_exchanges T T' (by omega) hm3 (R := R₁) (P := P)
    (R' := rungs s q S') (P' := posts s q S') across_le lP rungs_le lP'
    (encard_across T S.gives_per (S.takes_per hm) (by omega) hm3 (S.deg (by omega)))
    ((cut_squares T' H (by omega)).encard_eq T' (by omega) hm3) D hG D'
    (S.connected_of_rows T (by omega) hm h4 fun {α β} per straight turn left right =>
      pairs_rows hm h4 (by omega) per B0 pairs straight turn left right)
    (connected_of_labels T' H (by omega) hm3 fun {α} β per wrap straight turn g gd y => ?_) ?_
  · have key := chain_rows (gp := gapOf k σ n) (by omega) hg per wrap (fun _ _ => Iff.rfl)
      (fun j hj => by unfold gapOf; split_ifs <;> omega) straight turn
    rw [key g gd, key 1 (by omega)]
  -- the columns
  set K := (circulantGraph {s} \ P ⊔ R₁) \ posts s q S' ⊔ rungs s q S'
  let ρ : ℕ → ℤ → K.ConnectedComponent := fun g y => K.connectedComponentMk (pt s p g y)
  have go : ∀ {v w}, R₁.Adj v w → K.connectedComponentMk v = K.connectedComponentMk w :=
    fun {v w} h => ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inr h, fun h' =>
      disjoint_left.1 (disjoint_step T (by omega) hm3) _ _ (across_le h) (lP' h')⟩))
  have rung : ∀ g < d, ∀ y, gives d B g y → ρ g y = ρ (g + 1) y := by
    intro g hg y h
    have := go ((across_adj T S.gives_per (by omega)).2
      (Or.inl ⟨(squares_nat (c := c) hg y).2 h, rfl⟩))
    simp only [ρ]; push_cast; exact this
  have vert : ∀ g < d, ∀ y, ¬ takes d B g y → ¬ Other m k σ Q R Y h₀ h₁ h₂ h₃ g y →
      ρ g y = ρ g (y + 1) := by
    intro g hg y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, fun h' =>
      h1 (own g hg y h')⟩, fun h' => h2 (other g hg y h')⟩))
    rw [step_adj (T.step_ne hm3), pt_add]
    exact Or.inl rfl
  have link' : ∀ g < d, ∀ y, chain m k σ n g y →
      K.connectedComponentMk (pt s q g y) = K.connectedComponentMk (pt s q (g + 1 : ℕ) y) ∧
      K.connectedComponentMk (pt s q g (y + 1)) =
        K.connectedComponentMk (pt s q (g + 1 : ℕ) (y + 1)) := by
    intro g hg y hy
    have hy := (squares_nat (c := c') hg y).2 hy
    push_cast
    exact ⟨ConnectedComponent.sound (Adj.reachable (Or.inr
        ((rung_iff T' H (by omega)).2 (Or.inl hy)))),
      ConnectedComponent.sound (Adj.reachable (Or.inr
        ((rung_iff T' H (by omega)).2 (Or.inr (by rwa [add_sub_cancel_right])))))⟩
  have G₀ : Grid m k σ (d - 1) Q R Y h₀ h₁ h₂ h₃ c B ρ :=
    { hm := by omega, kk := by omega, hσ := hσ, hN := by omega, hQ := hQ, Q0 := Q0, hR := hR,
      QR := QR, RN := by omega, hY := hY, Y1 := Y1, YN := by omega, YR := YR, hc := hc, m2 := hm,
      perB := S.per, B0 := B0, BN := BN, side := S.side, one := one, iso := iso
      free := free, lastR := fun _ => lastR
      per := fun g y y' h => by simp only [ρ]; rw [T.pt_eq.2 h]
      link := fun g h1 y h => ⟨rung g (by omega) y (Or.inr (Or.inl h)),
        rung g (by omega) _ (Or.inr (Or.inr (by rwa [add_sub_cancel_right])))⟩
      last := fun y h => S.last y (by rwa [show d - 2 = d - 1 - 1 by omega])
      vert := fun g h1 h2 y b1 b2 b3 => vert g (by omega) y (by
        rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
        exacts [by omega, by omega, b1 h, b2 h]) b3
      vertN := fun y h1 b2 b3 => vert _ (by omega) y (by
        rintro (⟨h, -⟩ | ⟨-, h⟩ | h | ⟨-, h⟩)
        exacts [by omega, by omega, BN y h, b2 h]) b3
      vert0 := fun y h1 h2 => vert 0 (by omega) y (by
        rintro (⟨-, h⟩ | ⟨h, -⟩ | h | ⟨h, -⟩)
        exacts [by omega, by omega, B0 y h, by omega]) (by
        rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        exacts [h2 h, by omega, by omega, by omega, by omega])
      zig := fun y => by
        rw [rung (d - 1) (by omega) y (Or.inl (by omega)), Nat.sub_add_cancel (by omega)]
        have := T.pt_shift 1 0 y
        rw [zero_add, one_mul, one_mul] at this
        simp only [ρ]; rw [this]; rfl
      blk0 := fun y ⟨j, h1, h2, h3⟩ => by
        have := link' 0 (by omega) y ⟨j, by omega, by
          rw [gapOf, ite_eq_right (by omega), ite_eq_left h2], h3⟩
        rw [q0, q0, q1, q1] at this
        simpa only [add_assoc] using this
      blk1 := fun y ⟨j, h1, h2, h3⟩ => by
        have := link' 1 (by omega) y ⟨j, by omega, by
          rw [gapOf, ite_eq_right (by omega), ite_eq_right (by omega)], h3⟩
        rw [q1, q1, one_add_one_eq_two, q2, q2] at this
        simpa only [add_assoc] using this
      lone := by
        have := link' n (by omega) (2 * k) ⟨2 * k, by omega, ite_eq_left rfl, by simp⟩
        rw [qn, qn, qY, qY] at this
        simpa only [add_assoc] using this }
  refine (connected_iff _).2 ⟨fun v v' => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj v
  obtain ⟨i', z', rfl⟩ := T.surj v'
  have low : ∀ i : ℤ, (i % d).toNat ≤ d - 1 := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((G₀.const' (low i) _).trans (G₀.const' (low i') _).symm)

/-! ### The heights -/

/-- A height of the wished parity off a half of the block. -/
theorem exists_off_blk {k τ π : ℕ} (hm : m % 2 = 0) (hk : 2 * k + 2 ≤ m) (hτ : τ < 2)
    (hπ : π < 2) (h : ℤ) : ∃ x : ℤ, x % 2 = π ∧ ¬ Blk m k τ (x - h) := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  by_cases e : (h + 2 * k + τ) % 2 = π
  · refine ⟨_, e, ?_⟩
    rintro ⟨j, h1, h2, h3⟩
    have := small h3 (by omega) (by omega)
    omega
  · refine ⟨h + 2 * k + τ + 1, by omega, ?_⟩
    rintro ⟨j, h1, h2, h3⟩
    have := h2m.trans h3
    omega

/-- One of the two heights beside `x` is not `z`. -/
theorem exists_beside (h4 : 4 ≤ m) (x z : ℤ) :
    ∃ x' : ℤ, (x' = x + 1 ∨ x' = x - 1) ∧ ¬ (m : ℤ) ∣ x' - z := by
  by_cases h : (m : ℤ) ∣ x + 1 - z
  · refine ⟨x - 1, Or.inr rfl, fun h' => ?_⟩
    have := small (Int.dvd_sub h h') (by omega) (by omega)
    omega
  · exact ⟨x + 1, Or.inl rfl, h⟩

/-- **The heights can be chosen**, for bundles read from the class `X`. -/
theorem isHamiltonDecomposableInto_of_places [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hm : m % 2 = 0) (h4 : 4 ≤ m) (hc : c % 2 = 0)
    (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {n Q R Y : ℕ} {h₀ h₁ h₂ h₃ : ℤ}
    (n3 : 3 ≤ n) (nd : n + 1 < d) (hQ : Q % 2 = 0)
    (Q0 : 0 < Q) (hR : R % 2 = 1) (QR : Q < R) (Rd : R < d) (hY : Y % 2 = 1) (Y1 : 1 < Y)
    (Yd : Y + 1 < d) (YR : Y ≠ R)
    (q0 : ∀ y, pt s q (0 : ℕ) y = pt s p (1 : ℕ) (h₀ + y))
    (q1 : ∀ y, pt s q (1 : ℕ) y = pt s p Q (h₁ + y))
    (q2 : ∀ y, pt s q (2 : ℕ) y = pt s p R (h₂ + y))
    (qn : ∀ y, pt s q n y = pt s p (0 : ℕ) y)
    (qY : ∀ y, pt s q (n + 1 : ℕ) y = pt s p Y (h₃ + y)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  obtain ⟨k, hg⟩ : ∃ k, Int.gcd c' m = 2 * k + 2 := by
    have h1 : 2 ∣ Int.gcd c' m := by
      exact_mod_cast Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hc') h2m
    have h2 : Int.gcd c' m ≠ 0 := fun h => by
      have := (Int.gcd_eq_zero_iff.1 h).2; omega
    exact ⟨Int.gcd c' m / 2 - 1, by omega⟩
  have hk : 2 * k + 2 ≤ m := Nat.le_of_dvd (by omega) (by
    rw [← hg]; exact_mod_cast Int.gcd_dvd_right c' (m : ℤ))
  obtain ⟨σ, hσ, e2⟩ : ∃ σ : ℕ, σ < 2 ∧ (σ : ℤ) = h₂ % 2 := ⟨(h₂ % 2).toNat, by omega, by omega⟩
  have oddR : ∀ y, Blk m k (1 - σ) (y - h₂) → y % 2 = 1 := by
    rintro y ⟨j, h1, h2, h3⟩
    have := h2m.trans h3
    omega
  -- the two heights of each pair
  have pick : ∀ j : ℕ, ∃ a b : ℤ, (1 ≤ k → j + 1 ≠ Q) → a % 2 = 0 ∧ (b = a + 1 ∨ b = a - 1) ∧
      (j = 1 → ¬ Blk m k σ (a - h₀)) ∧ (j = Y → ¬ (m : ℤ) ∣ a - (h₃ + 2 * k)) ∧
      (j + 2 = R → ¬ Blk m k (1 - σ) (b - h₂)) ∧
      (j + 2 = Y → ¬ (m : ℤ) ∣ b - (h₃ + 2 * k)) := by
    intro j
    by_cases j1 : j = 1
    · obtain ⟨a, ha, ha'⟩ := exists_off_blk (π := 0) hm hk hσ (by omega) h₀
      obtain ⟨b, hb, hb'⟩ := exists_beside h4 a (h₃ + 2 * k)
      refine ⟨a, b, fun hj => ⟨by exact_mod_cast ha, hb, fun _ => ha', by omega, ?_,
        fun _ => hb'⟩⟩
      rintro h ⟨i, h1, -⟩
      have := hj (by omega)
      omega
    by_cases jR : j + 2 = R
    · obtain ⟨b, hb, hb'⟩ := exists_off_blk (τ := 1 - σ) (π := 1) hm hk (by omega) (by omega) h₂
      obtain ⟨a, ha, ha'⟩ := exists_beside h4 b (h₃ + 2 * k)
      exact ⟨a, b, fun _ => ⟨by push_cast at hb; omega, by omega, fun h => absurd h j1,
        fun _ => ha', fun _ => hb', by omega⟩⟩
    by_cases jY : j = Y
    · obtain ⟨a, ha, ha'⟩ := exists_beside h4 1 (h₃ + 2 * k)
      exact ⟨a, 1, fun _ => ⟨by omega, by omega, fun h => absurd h j1, fun _ => ha',
        fun h => absurd h jR, by omega⟩⟩
    · obtain ⟨b, hb, hb'⟩ := exists_beside h4 0 (h₃ + 2 * k)
      exact ⟨0, b, fun _ => ⟨rfl, hb, fun h => absurd h j1, fun h => absurd h jY,
        fun h => absurd h jR, fun _ => hb'⟩⟩
  choose a b hab using pick
  let B : ℕ → ℤ → Prop := fun g y => ∃ j, (j % 2 = 1 ∧ j + 2 ≤ d - 1 ∧ (1 ≤ k → j + 1 ≠ Q)) ∧
    (g = j ∧ (m : ℤ) ∣ y - a j ∨ g = j + 1 ∧ (m : ℤ) ∣ y - b j)
  have Bo : ∀ g y, g % 2 = 1 → (B g y ↔ (g + 2 ≤ d - 1 ∧ (1 ≤ k → g + 1 ≠ Q)) ∧
      (m : ℤ) ∣ y - a g) := by
    intro g y h
    constructor
    · rintro ⟨j, h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      exacts [⟨h1.2, h2⟩, by omega]
    · exact fun h1 => ⟨g, ⟨h, h1.1⟩, Or.inl ⟨rfl, h1.2⟩⟩
  have Be : ∀ j y, j % 2 = 1 → (B (j + 1) y ↔ (j + 2 ≤ d - 1 ∧ (1 ≤ k → j + 1 ≠ Q)) ∧
      (m : ℤ) ∣ y - b j) := by
    intro g y h
    constructor
    · rintro ⟨j, h1, ⟨h3, h2⟩ | ⟨h3, h2⟩⟩
      · omega
      · obtain rfl : g = j := by omega
        exact ⟨h1.2, h2⟩
    · exact fun h1 => ⟨g, ⟨h, h1.1⟩, Or.inr ⟨rfl, h1.2⟩⟩
  have B0 : ∀ y, ¬ B 0 y := by rintro y ⟨j, h1, h2 | h2⟩ <;> omega
  -- the parity of the heights
  have even : ∀ g y, g % 2 = 1 → B g y → y % 2 = 0 := by
    intro g y h h'
    obtain ⟨h1, h2⟩ := (Bo g y h).1 h'
    have := (hab g h1.2).1
    have := h2m.trans h2
    omega
  have odd : ∀ g y, g % 2 = 0 → B g y → y % 2 = 1 := by
    intro g y h h'
    obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by
      have : g ≠ 0 := fun h0 => B0 y (h0 ▸ h')
      omega⟩
    obtain ⟨h1, h2⟩ := (Be j y (by omega)).1 h'
    have := (hab j h1.2).1
    have := (hab j h1.2).2.1
    have := h2m.trans h2
    omega
  have per : ∀ g y y', (m : ℤ) ∣ y - y' → B g y → B g y' := by
    have e : ∀ {y y' t : ℤ}, (m : ℤ) ∣ y - y' → (m : ℤ) ∣ y - t → (m : ℤ) ∣ y' - t :=
      fun h h' => by convert Int.dvd_sub h' h using 1; ring
    rintro g y y' h ⟨j, h1, h2⟩
    exact ⟨j, h1, h2.imp (And.imp_right (e h)) (And.imp_right (e h))⟩
  have par : ∀ g y, B g y → (g % 2 = 1 ∧ y % 2 = 0 ∨ g % 2 = 0 ∧ y % 2 = 1) := fun g y h => by
    rcases Nat.mod_two_eq_zero_or_one g with e | e
    exacts [Or.inr ⟨e, odd g y e h⟩, Or.inl ⟨e, even g y e h⟩]
  have S : Exchanges m d B := {
    per := per
    supp := by rintro g y ⟨j, h1, h2 | h2⟩ <;> omega
    up := fun g y h h' => by have := par _ _ h; have := par _ _ h'; omega
    side := fun g y h h' => by have := par _ _ h; have := par _ _ h'; omega
    last := fun y h => odd _ y (by omega) h }
  refine isHamiltonDecomposableInto_of_layout_parallel T T' hd hm h4 hc D hG hg hσ n3 nd hQ Q0 hR
    QR Rd hY Y1 Yd YR q0 q1 q2 qn qY S (fun j h1 h2 => ?_) (fun g h1 h2 => ?_) (fun hk y => ?_)
    (fun g y h => ?_) oddR
  · by_cases h3 : 1 ≤ k → j + 1 ≠ Q
    · have := hab j h3
      exact Or.inr ⟨a j, b j, this.1, this.2.1, fun y => (Bo j y h1).trans (and_iff_right ⟨h2, h3⟩),
        fun y => (Be j y h1).trans (and_iff_right ⟨h2, h3⟩)⟩
    · exact Or.inl fun y => ⟨fun h => h3 ((Bo j y h1).1 h).1.2, fun h => h3 ((Be j y h1).1 h).1.2⟩
  · by_cases h3 : 1 ≤ k ∧ (g + 1 = Q ∨ g = Q)
    · exact Or.inl h3
    rcases Nat.mod_two_eq_zero_or_one g with e | e
    · obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
      exact Or.inr ⟨b j, fun y => (Be j y (by omega)).trans
        (and_iff_right ⟨by omega, fun hk h => h3 ⟨hk, Or.inr h⟩⟩)⟩
    · exact Or.inr ⟨a g, fun y => (Bo g y e).trans
        (and_iff_right ⟨by omega, fun hk h => h3 ⟨hk, Or.inl h⟩⟩)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, Q = j + 1 := ⟨Q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact ⟨fun h => ((Bo j y (by omega)).1 h).1.2 hk rfl,
      fun h => ((Be j y (by omega)).1 h).1.2 hk rfl⟩
  · -- the exchange before an odd column
    have before : ∀ j, j % 2 = 1 → B (j + 1) y → (1 ≤ k → j + 1 ≠ Q) ∧ (m : ℤ) ∣ y - b j :=
      fun j e h => by
        have := (Be j y e).1 h; exact ⟨this.1.2, this.2⟩
    have eq : ∀ {x t : ℤ}, (m : ℤ) ∣ y - x → (m : ℤ) ∣ y - t → (m : ℤ) ∣ x - t := fun h h' => by
      convert Int.dvd_sub h' h using 1; ring
    have eqB : ∀ {x t : ℤ} {τ : ℕ}, (m : ℤ) ∣ y - x → Blk m k τ (y - t) → Blk m k τ (x - t) :=
      fun h => Blk.per (by convert h using 1; ring)
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨B0 y, by omega⟩
    · refine ⟨fun h' => ?_, fun _ => B0 y⟩
      obtain ⟨h1, h2⟩ := (Bo 1 y rfl).1 h'
      exact (hab 1 h1.2).2.2.1 rfl (eqB h2 h)
    · have hk : 1 ≤ k := by rcases h with ⟨j, h, -⟩ | ⟨j, h, -⟩ <;> omega
      obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
      exact ⟨fun h' => (before j (by omega) h').1 hk rfl,
        fun _ h' => ((Bo j y (by omega)).1 h').1.2 hk rfl⟩
    · refine ⟨fun h' => ?_, fun _ h' => ?_⟩
      · have := even _ y hR h'; have := oddR y h; omega
      · obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
        obtain ⟨h1, h2⟩ := before j (by omega) h'
        exact (hab j h1).2.2.2.2.1 rfl (eqB h2 h)
    · refine ⟨fun h' => ?_, fun _ h' => ?_⟩
      · obtain ⟨h1, h2⟩ := (Bo _ y hY).1 h'
        exact (hab _ h1.2).2.2.2.1 rfl (eq h2 h)
      · obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
        obtain ⟨h1, h2⟩ := before j (by omega) h'
        exact (hab j h1).2.2.2.2.2 rfl (eq h2 h)

/-! ### The places -/

/-- **Two bundles with even shifts, every edge of the second between places of different parity.**
No condition is asked of the shifts, nor of the size. -/
theorem isHamiltonDecomposableInto_of_odd_edges [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hd6 : 6 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q))
    (hA : Apart s p q) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {τ η : ℤ → ℤ}
    (hτ : ∀ i, q i = pt s p (τ i) (η i)) (odd : ∀ i, (τ (i + 1) - τ i) % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have h2d : (2 : ℤ) ∣ d := by exact_mod_cast Nat.dvd_of_mod_eq_zero hd
  have d0 : (d : ℤ) ≠ 0 := by omega
  have qp : ∀ i y, pt s q i y = pt s p (τ i) (η i + y) := fun i y => by
    rw [pt, hτ i]; simp only [pt]; module
  -- places of the same class on the first tour are the same on the second
  have inj : ∀ i j, (d : ℤ) ∣ τ i - τ j → (d : ℤ) ∣ i - j := by
    rintro i j ⟨e, he⟩
    refine T'.inj (y := 0) (y' := η i + e * c - η j) ?_
    rw [qp, qp, show τ i = τ j + e * d by linarith, T.pt_shift]
    congr 1; ring
  have no := not_short T T' (by omega) hA hτ
  have o0 := odd 0
  have o1 := odd 1
  rw [zero_add] at o0
  rw [one_add_one_eq_two] at o1
  -- the direction in which the first tour meets `P`, `Q`, `R` in this order
  obtain ⟨ε, hε, Q, R, hQ, Q0, hR, QR, Rd, eQ, eR⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Q R : ℕ,
      Q % 2 = 0 ∧ 0 < Q ∧ R % 2 = 1 ∧ Q < R ∧ R < d ∧ (d : ℤ) ∣ ε * (τ 1 - τ 0) + 1 - Q ∧
        (d : ℤ) ∣ ε * (τ 2 - τ 0) + 1 - R := by
    have a1 := Int.emod_nonneg (τ 1 - τ 0) d0
    have a2 := Int.emod_lt_of_pos (τ 1 - τ 0) (show (0 : ℤ) < d by omega)
    have a3 := Int.dvd_self_sub_emod (x := τ 1 - τ 0) (m := d)
    have b1 := Int.emod_nonneg (τ 2 - τ 0) d0
    have b2 := Int.emod_lt_of_pos (τ 2 - τ 0) (show (0 : ℤ) < d by omega)
    have b3 := Int.dvd_self_sub_emod (x := τ 2 - τ 0) (m := d)
    have b4 : (τ 2 - τ 0) % d ≠ 0 := fun h => by
      have := small (inj 2 0 (Int.dvd_of_emod_eq_zero h)) (by omega) (by omega); omega
    have a5 := h2d.trans a3
    have b5 := h2d.trans b3
    generalize (τ 1 - τ 0) % (d : ℤ) = u at *
    generalize (τ 2 - τ 0) % (d : ℤ) = v at *
    rcases lt_or_ge u v with h | h
    · refine ⟨1, Or.inl rfl, (u + 1).toNat, (v + 1).toNat, by omega, by omega, by omega, by omega,
        by omega, ?_, ?_⟩
      · rw [Int.toNat_of_nonneg (by omega)]; convert a3 using 1; ring
      · rw [Int.toNat_of_nonneg (by omega)]; convert b3 using 1; ring
    · refine ⟨-1, Or.inr rfl, (d - u + 1).toNat, (d - v + 1).toNat, by omega, by omega, by omega,
        by omega, by omega, ?_, ?_⟩
      · rw [Int.toNat_of_nonneg (by omega)]
        convert Int.dvd_neg.2 (Int.dvd_add a3 (dvd_refl (d : ℤ))) using 1; ring
      · rw [Int.toNat_of_nonneg (by omega)]
        convert Int.dvd_neg.2 (Int.dvd_add b3 (dvd_refl (d : ℤ))) using 1; ring
  have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have back : ∀ {x : ℤ}, (d : ℤ) ∣ ε * x → (d : ℤ) ∣ x := fun {x} h => by
    have := Dvd.dvd.mul_left h ε
    rwa [← mul_assoc, ε2, one_mul] at this
  have hne : -ε = 0 ∨ -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have hne' : ε = 0 ∨ ε = 1 ∨ ε = -1 := by tauto
  -- the class `X`, on the second tour
  obtain ⟨n, nd, e, he⟩ : ∃ n : ℕ, n < d ∧ ∃ e : ℤ, τ n = τ 0 - ε + e * d := by
    obtain ⟨i, y, h⟩ := T'.surj (pt s p (τ 0 - ε) 0)
    have hi := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
    rw [T'.pt_mod (by omega), qp] at h
    obtain ⟨e, he⟩ := T.inj h.symm
    exact ⟨(i % d).toNat, by omega, e, by linarith⟩
  have dn : (d : ℤ) ∣ τ n - (τ 0 - ε) := ⟨e, by linarith⟩
  have τd : (d : ℤ) ∣ τ d - τ 0 := by
    have h := T'.pt_shift 1 0 0
    rw [zero_add, one_mul, qp, qp] at h
    exact T.inj h
  have eo : ε % 2 = 1 := by rcases hε with rfl | rfl <;> rfl
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, sub_sub_cancel] at dn
    have := small dn (by omega) (by omega)
    omega
  have n1 : n ≠ 1 := by
    rintro rfl
    refine no 0 (-ε) hne ?_
    rw [zero_add]
    convert dn using 1; push_cast; ring
  have n2 : n ≠ 2 := by
    rintro rfl
    have := h2d.trans dn
    push_cast at this
    omega
  have n3 : n + 1 ≠ d := by
    intro h
    refine no n ε hne' ?_
    rw [show (n : ℤ) + 1 = d by omega]
    convert Int.dvd_sub τd dn using 1; ring
  -- the first tour read from `X`
  obtain ⟨T₁, G₁⟩ := T.read hε (τ 0 - ε) (η n + e * c)
  set p₁ := fun i : ℤ => p (ε * i + (τ 0 - ε)) + (η n + e * c) • s
  have conv : ∀ (i : ℤ) (g : ℕ), (d : ℤ) ∣ ε * (τ i - (τ 0 - ε)) - g →
      ∃ h : ℤ, ∀ y, pt s q i y = pt s p₁ g (h + y) := by
    rintro i g ⟨w, hw⟩
    refine ⟨η i + ε * w * c - (η n + e * c), fun y => ?_⟩
    have h1 : τ i = ε * g + (τ 0 - ε) + (ε * w) * d := by
      linear_combination ε * hw - (τ i - (τ 0 - ε)) * ε2
    rw [qp, h1, T.pt_shift]
    simp only [pt, p₁]; module
  obtain ⟨h₀, q0⟩ := conv 0 1 (by
    rw [show ε * (τ 0 - (τ 0 - ε)) - (1 : ℕ) = 0 by push_cast; linear_combination ε2]
    exact dvd_zero _)
  obtain ⟨h₁, q1⟩ := conv 1 Q (by convert eQ using 1; linear_combination ε2)
  obtain ⟨h₂, q2⟩ := conv 2 R (by convert eR using 1; linear_combination ε2)
  -- the class `Y`
  have y1 := Int.emod_nonneg (ε * (τ (n + 1) - (τ 0 - ε))) d0
  have y2 := Int.emod_lt_of_pos (ε * (τ (n + 1) - (τ 0 - ε))) (show (0 : ℤ) < d by omega)
  have y3 := Int.dvd_self_sub_emod (x := ε * (τ (n + 1) - (τ 0 - ε))) (m := d)
  generalize hY : (ε * (τ (n + 1) - (τ 0 - ε))) % (d : ℤ) = Y at *
  have y4 : Y % 2 = 1 := by
    have h1 := h2d.trans y3
    have h2 := h2d.trans dn
    have h3 := odd n
    rcases hε with rfl | rfl <;> omega
  have step : ∀ e' : ℤ, (e' = 1 ∨ e' = -1) → ¬ (d : ℤ) ∣ Y - e' := by
    intro e' he' h
    refine no n (ε * e') (by rcases hε with rfl | rfl <;> rcases he' with rfl | rfl <;> simp) ?_
    have h1 : (d : ℤ) ∣ τ (n + 1) - (τ 0 - ε) - ε * e' := back (by
      convert Int.dvd_add y3 h using 1
      linear_combination (-e') * ε2)
    convert Int.dvd_sub h1 dn using 1; ring
  have y5 : Y ≠ 1 := fun h => step 1 (Or.inl rfl) (by rw [h]; exact dvd_zero _)
  have y6 : Y ≠ d - 1 := fun h => step (-1) (Or.inr rfl) (by rw [h]; ring_nf; exact dvd_refl _)
  have y7 : Y ≠ R := fun h => by
    have h1 : (d : ℤ) ∣ τ (n + 1) - τ 2 := back (by
      rw [h] at y3
      convert Int.dvd_sub y3 eR using 1
      linear_combination (-1 : ℤ) * ε2)
    have := small (inj _ _ h1) (by omega) (by omega)
    omega
  obtain ⟨h₃, qY⟩ := conv (n + 1) Y.toNat (by rwa [Int.toNat_of_nonneg y1])
  refine isHamiltonDecomposableInto_of_places T₁ T' hd hm h4 ?_ hc' (by rw [G₁]; exact D)
    (by rw [G₁]; exact hG) (n := n) (Q := Q) (R := R) (Y := Y.toNat) (h₀ := h₀) (h₁ := h₁)
    (h₂ := h₂) (h₃ := h₃) (by omega) (by omega) hQ Q0 hR QR Rd (by omega) (by omega) (by omega)
    (by omega) q0 q1 q2 (fun y => ?_) (by push_cast; exact qY)
  · rcases hε with rfl | rfl <;> omega
  · rw [qp, he, T.pt_shift]
    simp only [pt, p₁, Nat.cast_zero, mul_zero, zero_add]; module

/-- **A step of even order and even index, the graph of the classes bipartite.** -/
theorem isHamiltonDecomposableInto_of_bipartite [Finite A] {r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h8 : 8 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 0) (φr : φ r = 1) (φt : φ t = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have z0 := zero_mem (AddSubgroup.zmultiples s)
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht
    (fun h => h1 (by rw [h, sub_self]; exact z0)) (fun h => h2 (h ▸ z0))
  have hA := apart_of_steps D hG hr ht h1 h2
  rw [circulantGraph_split]
  rcases Int.emod_two_eq_zero_or_one c with h | h <;>
    rcases Int.emod_two_eq_zero_or_one c' with h' | h'
  · -- each step of a tour changes `φ`
    have flip : ∀ {a b : ZMod 2}, a - b = 1 → b = a + 1 := by decide
    have step : ∀ {x y : A}, (circulantGraph {r, t}).Adj x y → φ y = φ x + 1 := fun h => by
      rw [circulantGraph_adj] at h
      rcases h.2 with (e | e) | (e | e) <;> have e := congrArg φ e <;>
        simp only [map_sub, φr, φt] at e
      exacts [flip e, flip e, by rw [← e]; ring, by rw [← e]; ring]
    have at_pt : ∀ (u : ℤ → A) i y, φ (pt s u i y) = φ (u i) := fun u i y => by
      simp [pt, φs]
    have along : ∀ {u : ℤ → A} {e : ℤ}, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index u e →
        graph s u ≤ circulantGraph {r, t} → ∀ i, φ (u (i + 1)) = φ (u i) + 1 :=
      fun {u e} U hU i => by
        have := step (hU ((graph_adj U (by omega) (i := i) (y := 0)).2 (Or.inl rfl)))
        rwa [at_pt, at_pt] at this
    have place : ∀ i : ℤ, φ (p i) = φ (p 0) + i := fun i => by
      have up := along T (hG ▸ le_sup_left)
      induction i using Int.induction_on with
      | zero => simp
      | succ i h => rw [up, h]; push_cast; ring
      | pred i h =>
        have := up (-i - 1)
        rw [sub_add_cancel, h] at this
        push_cast at this ⊢
        linear_combination -this
    choose τ η hτ using fun i => T.surj (q i)
    refine isHamiltonDecomposableInto_of_odd_edges T T' hd (by omega) hm h4 h h' D hA (by rw [hG])
      hτ fun i => ?_
    have e := along T' (hG ▸ le_sup_right) i
    rw [hτ i, hτ (i + 1), at_pt, at_pt, place, place (τ i)] at e
    have : ((τ (i + 1) - τ i - 1 : ℤ) : ZMod 2) = 0 := by push_cast; linear_combination e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    omega
  · have hG' : graph s q ⊔ graph s p = circulantGraph {r, t} := by rw [sup_comm, hG]
    exact isHamiltonDecomposableInto_of_odd_even' T' T hd (by omega) hm h4 h' h D.symm
      (apart_of_steps D.symm hG' hr ht h1 h2) (by rw [hG'])
  · exact isHamiltonDecomposableInto_of_odd_even' T T' hd (by omega) hm h4 h h' D hA (by rw [hG])
  · exact isHamiltonDecomposableInto_of_two_odd T T' hd h8 (by omega) (gcd_odd (Or.inr h))
      (gcd_odd (Or.inr h')) D hA (by rw [hG])

/-- **A step of even order and even index 8 or more.** For the order 4, the graph of the classes
has to be bipartite. -/
theorem isHamiltonDecomposableInto_of_even_order_index [Finite A] {r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h8 : 8 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (h : 6 ≤ addOrderOf s ∨ ∃ φ : A →+ ZMod 2, φ s = 0 ∧ φ r = 1 ∧ φ t = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  by_cases b : ∃ φ : A →+ ZMod 2, φ s = 0 ∧ φ r = 1 ∧ φ t = 1
  · obtain ⟨φ, φs, φr, φt⟩ := b
    exact isHamiltonDecomposableInto_of_bipartite gen hm h4 hd h8 hr ht h1 h2 φ φs φr φt
  · exact isHamiltonDecomposableInto_of_not_bipartite gen hm (h.resolve_right b) hd h8 hr ht h1 h2
      fun φ φs φr φt => b ⟨φ, φs, φr, φt⟩

end LiftedTours
