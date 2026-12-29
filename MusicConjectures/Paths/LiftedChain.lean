module

public import MusicConjectures.Paths.LiftedOddRing
public import MusicConjectures.Paths.ParallelColumns

/-!
# Two bundles, the second with one exchange at each height, in any gaps

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of even order `m ≥ 4`, an even number `d` of
classes, the shift of the first even. The first tour gives its last gap away whole and makes pairs
of exchanges in others (`pairs_rows`). The second bundle has `G` tours. It makes one exchange at
each height `j < G - 1`, in any gap `gp j`, and no two in a row in the same gap (`chain_rows`).

* `isHamiltonDecomposableInto_of_layout_chain`: with exchanges that share no edge, there are three
  Hamilton cycles as soon as what is left of the step `s` is one tour.
* `Lone.columns`: this holds when the second tour makes one exchange only, from the column 0 to
  a column `Y`, `Y` odd. The exchanges join the columns, the column 0 being also the last one. These
  joints make one cycle, of odd length. The changes of a labelling at the two exchanges of a column
  are opposite, so round an odd cycle each is its own opposite, and is 0.

The exchange of a whole gap is that of J. Liu, J. Combin. Theory Ser. B 88 (2003), quoted by
E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.9 p. 121.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

/-- The edges of the step `s` that the second tour takes, on the grid of the first: the exchange `j`
is between the columns `e₀ j` and `e₁ j`, at the heights `a₀ j` and `a₁ j`. -/
def Ends (m G : ℕ) (e₀ e₁ : ℕ → ℕ) (a₀ a₁ : ℕ → ℤ) (g : ℕ) (y : ℤ) : Prop :=
  ∃ j, j + 1 < G ∧ (g = e₀ j ∧ (m : ℤ) ∣ y - a₀ j ∨ g = e₁ j ∧ (m : ℤ) ∣ y - a₁ j)

section layout

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

theorem heights_of_gaps {G : ℕ} {gp : ℕ → ℕ} (hG : G ≤ m) (gd : ∀ j, j + 1 < G → gp j + 1 < d)
    (ne : ∀ j, j + 2 < G → gp j ≠ gp (j + 1)) :
    Heights m d c' fun g y => ∃ j : ℕ, j + 1 < G ∧ gp j = g ∧ (m : ℤ) ∣ y - j where
  per g y y' h := fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, by convert Int.dvd_sub h3 h using 1; ring⟩
  up g _ y := by
    rintro ⟨j, h1, h2, h3⟩ ⟨j', h1', h2', h3'⟩
    have := small (Int.dvd_sub h3' h3) (by omega) (by omega)
    obtain rfl : j' = j + 1 := by omega
    exact ne j h1' (h2.trans h2'.symm)
  side g _ y := by
    rintro ⟨j, h1, h2, h3⟩ ⟨j', h1', h2', h3'⟩
    have := small (Int.dvd_sub h3' h3) (by omega) (by omega)
    obtain rfl : j = j' := by omega
    omega
  wrap y := by
    rintro ⟨j, h1, h2, h3⟩
    have := gd j h1
    omega

/-- **Two bundles with exchanges that fit**, the second with one at each height. -/
theorem isHamiltonDecomposableInto_of_layout_chain [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hd3 : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {N : ℕ} {gp e₀ e₁ : ℕ → ℕ}
    {a₀ a₁ : ℕ → ℤ} (hg : Int.gcd c' m = N) (gd : ∀ j, j + 1 < N → gp j + 1 < d)
    (ne : ∀ j, j + 2 < N → gp j ≠ gp (j + 1))
    (E₀ : ∀ j, j + 1 < N → e₀ j < d ∧ pt s q (gp j) j = pt s p (e₀ j) (a₀ j))
    (E₁ : ∀ j, j + 1 < N → e₁ j < d ∧ pt s q (gp j + 1 : ℕ) j = pt s p (e₁ j) (a₁ j))
    {B : ℕ → ℤ → Prop} (S : Exchanges m d B)
    (pairs : ∀ j, j % 2 = 1 → j + 2 ≤ d - 1 → Paired m B j)
    (clash : ∀ g < d, ∀ y, takes d B g y → ¬ Ends m N e₀ e₁ a₀ a₁ g y)
    (cols : ∀ {α : Type v} (ρ : ℕ → ℤ → α), (∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y') →
      (∀ g, g + 1 < d → ∀ y, B g y → ρ g y = ρ (g + 1) y ∧ ρ g (y + 1) = ρ (g + 1) (y + 1)) →
      (∀ y, ρ (d - 1) y = ρ 0 (y + c)) →
      (∀ g < d, ∀ y, ¬ takes d B g y → ¬ Ends m N e₀ e₁ a₀ a₁ g y → ρ g y = ρ g (y + 1)) →
      (∀ j, j + 1 < N → ρ (e₀ j) (a₀ j) = ρ (e₁ j) (a₁ j) ∧
        ρ (e₀ j) (a₀ j + 1) = ρ (e₁ j) (a₁ j + 1)) → ∀ g < d, ∀ y, ρ g y = ρ 0 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have hN : N ≤ m := Nat.le_of_dvd (by omega) (by
    rw [← hg]; exact_mod_cast Int.gcd_dvd_right c' (m : ℤ))
  have hm3 : 3 ≤ m := by omega
  have H := heights_of_gaps (c' := c') hN gd ne
  set C : ℕ → ℤ → Prop := fun g y => ∃ j : ℕ, j + 1 < N ∧ gp j = g ∧ (m : ℤ) ∣ y - j
  have B0 : ∀ y, ¬ B 0 y := fun y h => by have := S.supp 0 y h; omega
  set S' := squares d c' C
  set P := along s p (squares d c (takes d B))
  set R₁ := across s p (squares d c (gives d B))
  have lP : P ≤ circulantGraph {s} := along_le T hm3
  have lP' : posts s q S' ≤ circulantGraph {s} := posts_le T' hm3
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- an equation between places holds at every height
  have shift : ∀ {i i' : ℤ} {y y' : ℤ}, pt s q i y = pt s p i' y' → ∀ z,
      pt s q i (y + z) = pt s p i' (y' + z) := fun {i i' y y'} h z => by
    simp only [pt, add_smul, ← add_assoc] at h ⊢; rw [h]
  -- the edges of `s` that each tour takes, seen in the first
  have own : ∀ g < d, ∀ y, P.Adj (pt s p g y) (pt s p g (y + 1)) → takes d B g y := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨g', hg', y', h1, h2⟩ := takes_of_adj T (S.takes_per hm) (by omega) hm3 h
    obtain ⟨rfl, h3⟩ := col hg hg' h1
    exact S.takes_per hm _ _ _ (by rw [← Int.dvd_neg, neg_sub]; exact h3) h2
  have other : ∀ g < d, ∀ y, (posts s q S').Adj (pt s p g y) (pt s p g (y + 1)) →
      Ends m N e₀ e₁ a₀ a₁ g y := by
    intro g hg y h
    obtain ⟨i, z, hz⟩ := T'.surj (pt s p g y)
    rw [T'.pt_mod (by omega) i z] at hz
    have hi : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    generalize (i % d).toNat = i at *
    generalize z + _ = z at *
    rw [← pt_add, hz, pt_add, post_iff T' H (by omega) hm3] at h
    -- the place of the exchange, and the end of it where we are
    obtain ⟨j, h1, h2, h3⟩ : ∃ j : ℕ, j + 1 < N ∧ (gp j = i ∨ gp j + 1 = i) ∧
        (m : ℤ) ∣ z - j := by
      rcases h with h | h
      · obtain ⟨j, h1, h2, h3⟩ := (squares_nat hi z).1 h
        exact ⟨j, h1, Or.inl h2, h3⟩
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · rw [squares_pred (by omega)] at h
        obtain ⟨j, h1, h2, h3⟩ := h
        have := gd j h1; omega
      · rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, squares_nat (by omega)] at h
        obtain ⟨j, h1, h2, h3⟩ := h
        exact ⟨j, h1, Or.inr (by omega), h3⟩
    rcases h2 with rfl | rfl
    · have h5 := shift (E₀ j h1).2 (z - j)
      rw [add_sub_cancel, ← hz] at h5
      obtain ⟨h6, h7⟩ := col hg (E₀ j h1).1 h5
      exact ⟨j, h1, Or.inl ⟨h6, by convert Int.dvd_add h7 h3 using 1; ring⟩⟩
    · have h5 := shift (E₁ j h1).2 (z - j)
      rw [add_sub_cancel, ← hz] at h5
      obtain ⟨h6, h7⟩ := col hg (E₁ j h1).1 h5
      exact ⟨j, h1, Or.inr ⟨h6, by convert Int.dvd_add h7 h3 using 1; ring⟩⟩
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
    (connected_of_labels T' H (by omega) hm3 fun {α} β per wrap straight turn g gd' y => ?_) ?_
  · have key := chain_rows (gp := gp) (by omega) hg per wrap (fun _ _ => Iff.rfl)
      (fun j hj => by have := gd j hj; omega) straight turn
    rw [key g gd', key 1 (by omega)]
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
  have key := cols ρ (fun g y y' h => by simp only [ρ]; rw [T.pt_eq.2 h])
    (fun g h1 y h => ⟨rung g (by omega) y (Or.inr (Or.inl h)),
      rung g (by omega) _ (Or.inr (Or.inr (by rwa [add_sub_cancel_right])))⟩)
    (fun y => by
      rw [rung (d - 1) (by omega) y (Or.inl (by omega)), Nat.sub_add_cancel (by omega)]
      have := T.pt_shift 1 0 y
      rw [zero_add, one_mul, one_mul] at this
      simp only [ρ]; rw [this]; rfl)
    (fun g hg y h1 h2 => by
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, fun h' =>
        h1 (own g hg y h')⟩, fun h' => h2 (other g hg y h')⟩))
      rw [step_adj (T.step_ne hm3), pt_add]
      exact Or.inl rfl)
    (fun j hj => by
      have hy := (squares_nat (c := c') (show gp j < d by have := gd j hj; omega) (j : ℤ)).2
        (show C (gp j) j from ⟨j, hj, rfl, by simp⟩)
      have h1 := (E₀ j hj).2
      have h2 := (E₁ j hj).2
      have h1' := shift h1 1
      have h2' := shift h2 1
      simp only [ρ]
      rw [← h1, ← h2, ← h1', ← h2']
      push_cast
      exact ⟨ConnectedComponent.sound (Adj.reachable (Or.inr
          ((rung_iff T' H (by omega)).2 (Or.inl hy)))),
        ConnectedComponent.sound (Adj.reachable (Or.inr
          ((rung_iff T' H (by omega)).2 (Or.inr (by rwa [add_sub_cancel_right])))))⟩)
  refine (connected_iff _).2 ⟨fun v v' => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj v
  obtain ⟨i', z', rfl⟩ := T.surj v'
  have low : ∀ i : ℤ, (i % d).toNat < d := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((key _ (low i) _).trans (key _ (low i') _).symm)

end layout

/-! ### One exchange of the second tour -/

/-- The columns from `a` to `N`, and the column 0, with one exchange in each gap from `a` on, and
one from the column 0 to the column `Y`. -/
structure Lone {α : Type*} (m a N Y : ℕ) (x h c : ℤ) (B : ℕ → ℤ → Prop) (κ : ℕ → ℤ → α) :
    Prop where
  hm : 0 < m
  m2 : m % 2 = 0
  hN : N % 2 = 1
  hY : Y % 2 = 1
  a1 : 1 ≤ a
  aY : a ≤ Y
  YN : Y < N
  hc : c % 2 = 0
  hx : x % 2 = 0
  per : ∀ g y y', (m : ℤ) ∣ y - y' → κ g y = κ g y'
  one : ∀ g, a ≤ g → g < N → ∃ r, ∀ y, B g y ↔ (m : ℤ) ∣ y - r
  first : ∀ y, ¬ B (a - 1) y
  link : ∀ g, a ≤ g → g < N → ∀ y, B g y → κ g y = κ (g + 1) y ∧ κ g (y + 1) = κ (g + 1) (y + 1)
  side : ∀ g y, B g y → ¬ B (g + 1) y
  last : ∀ y, B (N - 1) y → y % 2 = 1
  free : ∀ y, (m : ℤ) ∣ y - h → ¬ B Y y ∧ ¬ B (Y - 1) y
  vert : ∀ g, a ≤ g → g < N → ∀ y, ¬ B g y → ¬ B (g - 1) y →
    ¬ (g = Y ∧ (m : ℤ) ∣ y - h) → κ g y = κ g (y + 1)
  vertN : ∀ y : ℤ, y % 2 = 1 → ¬ B (N - 1) y → κ N y = κ N (y + 1)
  vert0 : ∀ y : ℤ, y % 2 = 0 → ¬ (m : ℤ) ∣ y - x → κ 0 y = κ 0 (y + 1)
  zig : ∀ y, κ N y = κ 0 (y + c)
  lone : κ 0 x = κ Y h ∧ κ 0 (x + 1) = κ Y (h + 1)

namespace Lone

variable {m a N Y : ℕ} {x h c : ℤ} {B : ℕ → ℤ → Prop}

/-- For labels that are integers. -/
theorem const {κ : ℕ → ℤ → ℤ} (L : Lone m a N Y x h c B κ) :
    (∀ g, a ≤ g → g ≤ N → ∀ y, κ g y = κ 0 0) ∧ ∀ y, κ 0 y = κ 0 0 := by
  have := L.hN; have := L.hY; have := L.a1; have := L.aY; have := L.YN; have := L.hc
  have hx := L.hx
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero L.m2
  let f : ℕ → ℤ → ℤ := fun g y => κ g (y + 1) - κ g y
  have fp : ∀ g y y', (m : ℤ) ∣ y - y' → f g y = f g y' := fun g y y' h => by
    simp only [f]
    rw [L.per g _ _ h, L.per g (y + 1) (y' + 1) (by convert h using 1; ring)]
  have total : ∀ g, ∑ i ∈ Finset.range m, f g i = 0 := fun g =>
    sum_change (per_of_dvd (L.per g)) 1
  have hl : f Y h = f 0 x := by simp only [f]; rw [L.lone.1, L.lone.2]
  set δ := f 0 x with hδ
  let u : ℕ → ℤ := fun g => sumOn m (B g) (f g)
  have u0 : u (a - 1) = 0 := sumOn_none L.first
  have low : ∀ g, a ≤ g → g ≤ N → sumOn m (B (g - 1)) (f g) = u (g - 1) := by
    intro g h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [u0]; exact sumOn_none L.first
    refine sumOn_congr (fun _ => Iff.rfl) fun y hy => ?_
    have := L.link (g - 1) (by omega) (by omega) y hy
    rw [Nat.sub_add_cancel (by omega)] at this
    simp only [f]; rw [this.1, this.2]
  have sd : ∀ g, 1 ≤ g → ∀ y, B g y → ¬ B (g - 1) y := fun g h1 y h h' => by
    have := L.side _ y h'
    rw [Nat.sub_add_cancel h1] at this
    exact this h
  have col : ∀ g, a ≤ g → g < N → u g + u (g - 1) + (if g = Y then δ else 0) = 0 := by
    intro g h1 h2
    have e : sumOn m (fun y => g = Y ∧ (m : ℤ) ∣ y - h) (f g) = if g = Y then δ else 0 := by
      split_ifs with e
      · subst e
        rw [← hl, ← sumOn_dvd L.hm (fp g) h]
        exact sumOn_congr (fun y => by simp) fun _ _ => rfl
      · exact sumOn_none fun y h => e h.1
    rw [← e, ← low g h1 h2.le, ← total g]
    refine (sum_three (sd g (by omega)) (fun y h h' => ?_) (fun y h h' => ?_)
      fun y a1 a2 a3 => sub_eq_zero.2 (L.vert g h1 h2 y a1 a2 a3).symm).symm
    · obtain ⟨rfl, h'⟩ := h'; exact (L.free y h').1 h
    · obtain ⟨rfl, h'⟩ := h'; exact (L.free y h').2 h
  have zg : ∀ y, f N y = f 0 (y + c) := fun y => by
    simp only [f]; rw [L.zig, L.zig, add_right_comm]
  have colN : u (N - 1) + δ = 0 := by
    have e : sumOn m (fun y => (m : ℤ) ∣ y + c - x) (f N) = δ := by
      rw [hδ, ← sumOn_dvd L.hm (fp 0), ← sumOn_shift (fun y y' h h' => by
        convert Int.dvd_sub h' h using 1; ring) (fp 0) c]
      exact sumOn_congr (fun _ => Iff.rfl) fun y _ => zg y
    have t := sum_three (m := m) (f := f N) (P₁ := B (N - 1))
      (P₂ := fun y => (m : ℤ) ∣ y + c - x) (P₃ := fun _ => False) (fun y h h' => by
        have := L.last y h; have := h2m.trans h'; omega) (fun _ _ => id) (fun _ _ => id)
      fun y a1 a2 _ => by
        rcases Int.emod_two_eq_zero_or_one y with h | h
        · rw [zg]; exact sub_eq_zero.2 (L.vert0 _ (by omega) a2).symm
        · exact sub_eq_zero.2 (L.vertN y h a1).symm
    rw [total, e, low N (by omega) le_rfl, sumOn_none fun _ => id] at t
    linarith
  -- round the odd cycle
  have run : ∀ i, a + i < N → u (a + i) =
      if a + i < Y then 0 else if (a + i) % 2 = 1 then -δ else δ := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h1 := col a le_rfl hi
      rw [u0] at h1
      rw [add_zero]
      rcases Nat.eq_or_lt_of_le L.aY with e | e
      · rw [ite_eq_left e] at h1
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; linarith
      · rw [ite_eq_right e.ne] at h1
        rw [ite_eq_left e]; linarith
    | succ i ih =>
      intro hi
      have h1 := col (a + (i + 1)) (by omega) hi
      rw [show a + (i + 1) - 1 = a + i by omega, ih (by omega)] at h1
      split_ifs at h1 ⊢ <;> omega
  have δ0 : δ = 0 := by
    have h1 := run (N - 1 - a) (by omega)
    rw [show a + (N - 1 - a) = N - 1 by omega, ite_eq_right (by omega), ite_eq_right (by omega)]
      at h1
    linarith
  have uz : ∀ g, a ≤ g → g < N → u g = 0 := fun g h1 h2 => by
    have h3 := run (g - a) (by omega)
    rw [show a + (g - a) = g by omega, δ0] at h3
    simpa using h3
  have own : ∀ g, a ≤ g → g < N → ∀ y, B g y → f g y = 0 := by
    intro g h1 h2 y hy
    obtain ⟨r, hr⟩ := L.one g h1 h2
    have h3 : sumOn m (B g) (f g) = 0 := uz g h1 h2
    rw [sumOn_congr hr fun _ _ => rfl, sumOn_dvd L.hm (fp g)] at h3
    rw [fp g y r ((hr y).1 hy), h3]
  have own' : ∀ g, a ≤ g → g ≤ N → ∀ y, B (g - 1) y → f g y = 0 := by
    intro g h1 h2 y hy
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact absurd hy (L.first y)
    have h3 := own (g - 1) (by omega) (by omega) y hy
    have h4 := L.link (g - 1) (by omega) (by omega) y hy
    rw [Nat.sub_add_cancel (by omega)] at h4
    simp only [f] at h3 ⊢
    rwa [h4.1, h4.2] at h3
  have ev0 : ∀ y : ℤ, y % 2 = 0 → f 0 y = 0 := by
    intro y hy
    by_cases h : (m : ℤ) ∣ y - x
    · rw [fp 0 _ _ h, ← hδ, δ0]
    · exact sub_eq_zero.2 (L.vert0 y hy h).symm
  have flat' : ∀ g, a ≤ g → g ≤ N → ∀ y, f g y = 0 := by
    intro g h1 h2 y
    by_cases b2 : B (g - 1) y
    · exact own' g h1 h2 y b2
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · rcases Int.emod_two_eq_zero_or_one y with h | h
      · rw [zg]; exact ev0 _ (by omega)
      · exact sub_eq_zero.2 (L.vertN y h b2).symm
    by_cases b1 : B g y
    · exact own g h1 h2 y b1
    by_cases b3 : g = Y ∧ (m : ℤ) ∣ y - h
    · obtain ⟨rfl, h3⟩ := b3
      rw [fp g _ _ h3, hl, δ0]
    · exact sub_eq_zero.2 (L.vert g h1 h2 y b1 b2 b3).symm
  have flat : ∀ g, a ≤ g → g ≤ N → ∀ y, κ g y = κ g 0 := by
    intro g h1 h2 y
    have h3 : ∀ y, κ g (y + 1) = κ g y := fun y => sub_eq_zero.1 (flat' g h1 h2 y)
    induction y using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [h3, ih]
    | pred i ih => rw [← ih, ← h3, sub_add_cancel]
  have z : ∀ y, κ 0 y = κ N 0 := fun y => by
    have := L.zig (y - c)
    rw [sub_add_cancel] at this
    rw [← this]; exact flat N (by omega) le_rfl _
  have down : ∀ i, a + i ≤ N → κ (N - i) 0 = κ N 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      obtain ⟨r, hr⟩ := L.one (N - (i + 1)) (by omega) (by omega)
      have h1 := (L.link (N - (i + 1)) (by omega) (by omega) r ((hr r).2 (by simp))).1
      rw [show N - (i + 1) + 1 = N - i by omega, flat _ (by omega) (by omega),
        flat (N - i) (by omega) (by omega)] at h1
      rw [h1, ih (by omega)]
  refine ⟨fun g h1 h2 y => ?_, fun y => (z y).trans (z 0).symm⟩
  have := down (N - g) (by omega)
  rw [show N - (N - g) = g by omega] at this
  rw [flat g h1 h2, this, z]

open Classical in
/-- **The columns are one**, for labels of any kind. -/
theorem columns {α : Type*} {ρ : ℕ → ℤ → α} (L : Lone m a N Y x h c B ρ) :
    (∀ g, a ≤ g → g ≤ N → ∀ y, ρ g y = ρ 0 0) ∧ ∀ y, ρ 0 y = ρ 0 0 := by
  have H : Lone m a N Y x h c B (fun g y => if ρ g y = ρ 0 0 then (1 : ℤ) else 0) :=
    { L with
      per := fun g y y' h => by simp only [L.per g y y' h]
      link := fun g h0 hg y h => by
        have := L.link g h0 hg y h; exact ⟨by simp only [this.1], by simp only [this.2]⟩
      vert := fun g h1 h2 y h3 h4 h5 => by simp only [L.vert g h1 h2 y h3 h4 h5]
      vertN := fun y h1 h2 => by simp only [L.vertN y h1 h2]
      vert0 := fun y h1 h2 => by simp only [L.vert0 y h1 h2]
      zig := fun y => by simp only [L.zig y]
      lone := ⟨by simp only [L.lone.1], by simp only [L.lone.2]⟩ }
  constructor
  · intro g h1 h2 y
    by_contra h
    have := H.const.1 g h1 h2 y
    simp only [h, ite_true, ite_false] at this
    omega
  · intro y
    by_contra h
    have := H.const.2 y
    simp only [h, ite_true, ite_false] at this
    omega

end Lone

end LiftedTours
