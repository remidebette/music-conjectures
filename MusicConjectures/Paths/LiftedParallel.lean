module

public import MusicConjectures.Paths.LiftedChain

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
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have hk : 2 * k + 2 ≤ m := Nat.le_of_dvd (by omega) (by
    rw [← hg]; exact_mod_cast Int.gcd_dvd_right c' (m : ℤ))
  have B0 : ∀ y, ¬ B 0 y := fun y h => by have := S.supp 0 y h; omega
  have BN : ∀ y, ¬ B (d - 1) y := fun y h => by have := S.supp _ y h; omega
  -- the ends of the exchange at the height `j`
  let e₀ : ℕ → ℕ := fun j => if j = 2 * k then 0 else if j % 2 = σ then 1 else Q
  let e₁ : ℕ → ℕ := fun j => if j = 2 * k then Y else if j % 2 = σ then Q else R
  let a₀ : ℕ → ℤ := fun j => if j = 2 * k then j else if j % 2 = σ then h₀ + j else h₁ + j
  let a₁ : ℕ → ℤ := fun j => if j = 2 * k then h₃ + j else if j % 2 = σ then h₁ + j else h₂ + j
  have other : ∀ g y, Ends m (2 * k + 2) e₀ e₁ a₀ a₁ g y → Other m k σ Q R Y h₀ h₁ h₂ h₃ g y := by
    rintro g y ⟨j, hj, h⟩
    simp only [e₀, e₁, a₀, a₁] at h
    split_ifs at h with j1 j2
    · subst j1
      push_cast at h
      exact h.imp id fun h => Or.inr (Or.inr (Or.inr h))
    · have bl : ∀ {t : ℤ}, (m : ℤ) ∣ y - (t + j) → Blk m k σ (y - t) := fun h =>
        ⟨j, by omega, j2, by rwa [sub_sub]⟩
      exact h.elim (fun h => Or.inr (Or.inl ⟨h.1, bl h.2⟩))
        fun h => Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl (bl h.2)⟩))
    · have bl : ∀ {t : ℤ}, (m : ℤ) ∣ y - (t + j) → Blk m k (1 - σ) (y - t) := fun h =>
        ⟨j, by omega, by omega, by rwa [sub_sub]⟩
      exact h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨h.1, Or.inr (bl h.2)⟩)))
        fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, bl h.2⟩)))
  refine isHamiltonDecomposableInto_of_layout_chain T T' hd (by omega) hm h4 D hG
    (gp := gapOf k σ n) (e₀ := e₀) (e₁ := e₁) (a₀ := a₀) (a₁ := a₁) hg
    (fun j _ => by unfold gapOf; split_ifs <;> omega)
    (fun j _ => by unfold gapOf; split_ifs <;> omega) (fun j hj => ?_) (fun j hj => ?_) S pairs
    (fun g hg y h h' => ?_) fun {α} ρ per link zig vert ends g hg y => ?_
  · simp only [gapOf, e₀, a₀]
    split_ifs
    exacts [⟨by omega, qn _⟩, ⟨by omega, q0 _⟩, ⟨by omega, q1 _⟩]
  · simp only [gapOf, e₁, a₁]
    split_ifs
    exacts [⟨by omega, qY _⟩, ⟨by omega, q1 _⟩, ⟨Rd, q2 _⟩]
  · have h' := other g y h'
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
  -- the exchange at a height that is `j` modulo `m`
  have at_ : ∀ {j : ℕ} {y : ℤ} {g g' : ℕ} {t t' : ℤ}, (m : ℤ) ∣ y - j →
      ρ g (t + j) = ρ g' (t' + j) ∧ ρ g (t + j + 1) = ρ g' (t' + j + 1) →
        ρ g (t + y) = ρ g' (t' + y) ∧ ρ g (t + y + 1) = ρ g' (t' + y + 1) :=
    fun {j y g g' t t'} h h' => by
      rw [per g (t + y) (t + j) (by convert h using 1; ring),
        per g' (t' + y) (t' + j) (by convert h using 1; ring),
        per g (t + y + 1) (t + j + 1) (by convert h using 1; ring),
        per g' (t' + y + 1) (t' + j + 1) (by convert h using 1; ring)]
      exact h'
  have G₀ : Grid m k σ (d - 1) Q R Y h₀ h₁ h₂ h₃ c B ρ :=
    { hm := by omega, kk := by omega, hσ := hσ, hN := by omega, hQ := hQ, Q0 := Q0, hR := hR,
      QR := QR, RN := by omega, hY := hY, Y1 := Y1, YN := by omega, YR := YR, hc := hc, m2 := hm,
      perB := S.per, B0 := B0, BN := BN, side := S.side, one := one, iso := iso
      free := free, lastR := fun _ => lastR, per := per
      link := fun g h1 y h => link g (by omega) y h
      last := fun y h => S.last y (by rwa [show d - 2 = d - 1 - 1 by omega])
      vert := fun g h1 h2 y b1 b2 b3 => vert g (by omega) y (by
        rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
        exacts [by omega, by omega, b1 h, b2 h]) (mt (other g y) b3)
      vertN := fun y h1 b2 b3 => vert _ (by omega) y (by
        rintro (⟨h, -⟩ | ⟨-, h⟩ | h | ⟨-, h⟩)
        exacts [by omega, by omega, BN y h, b2 h]) (mt (other _ y) b3)
      vert0 := fun y h1 h2 => vert 0 (by omega) y (by
        rintro (⟨-, h⟩ | ⟨h, -⟩ | h | ⟨h, -⟩)
        exacts [by omega, by omega, B0 y h, by omega]) fun h => by
        rcases other 0 y h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        exacts [h2 h, by omega, by omega, by omega, by omega]
      zig := zig
      blk0 := fun y ⟨j, h1, h2, h3⟩ => at_ h3 (by
        have := ends j (by omega)
        simpa only [e₀, e₁, a₀, a₁, ite_eq_right (show ¬ j = 2 * k by omega), ite_eq_left h2]
          using this)
      blk1 := fun y ⟨j, h1, h2, h3⟩ => at_ h3 (by
        have := ends j (by omega)
        simpa only [e₀, e₁, a₀, a₁, ite_eq_right (show ¬ j = 2 * k by omega),
          ite_eq_right (show ¬ j % 2 = σ by omega)] using this)
      lone := by
        have := ends (2 * k) (by omega)
        simp only [e₀, e₁, a₀, a₁, ite_true] at this
        push_cast at this
        exact this }
  exact G₀.const' (by omega) y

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
