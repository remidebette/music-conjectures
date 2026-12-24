module

public import KnownResults.Combinatorics.Graph.RingGrowth

/-!
# Bicirculants: growing a cycle over a grid of components

A step `a` of the first copy and a step `b` of the second copy put cells of a bicirculant (components of its spokes) on
a grid: the cell `(i, j)` is the one of `i • b + j • a`. `SimpleGraph.Grown A F` says that the cells `(i, j)` with
`A i j` have a cycle through them all, with two edges inside each copy, for which the places `F` are free. Only the
places 0 to 3 of each ring are followed.

* `SimpleGraph.Grown.dom`, `SimpleGraph.Grown.corner`: the two growth steps, on the grid.
* `SimpleGraph.Grown.widen`: columns added to the first two rows, one by one.
* `SimpleGraph.Grown.row`, `SimpleGraph.Grown.rows`: rows added below, one by one when their length is even, two by two
  when it is odd.

**Source.** The grids are those of S. Bonvicini, T. Pisanski and A. Žitnik, preprints
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), Lemma 3.2, pp. 9–10, and
[arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Section 4, pp. 8–13; this way to fill them is ours.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

/-- Two edges inside each copy. -/
def IsRich (E : Set (Sym2 (ZMod n ⊕ ZMod n))) : Prop :=
  (∃ x y z t : ZMod n, s(.inl x, .inl y) ∈ E ∧ s(.inl z, .inl t) ∈ E ∧
    (s(.inl x, .inl y) : Sym2 (ZMod n ⊕ ZMod n)) ≠ s(.inl z, .inl t)) ∧
  ∃ x y z t : ZMod n, s(.inr x, .inr y) ∈ E ∧ s(.inr z, .inr t) ∈ E ∧
    (s(.inr x, .inr y) : Sym2 (ZMod n ⊕ ZMod n)) ≠ s(.inr z, .inr t)

theorem IsRich.mono {E E' : Set (Sym2 (ZMod n ⊕ ZMod n))} (h : IsRich E) (hE : ∀ e ∈ E, IsStep e → e ∈ E') :
    IsRich E' := by
  obtain ⟨⟨x, y, z, t, h1, h2, h3⟩, x', y', z', t', h4, h5, h6⟩ := h
  exact ⟨⟨x, y, z, t, hE _ h1 (.inl ⟨_, _, rfl⟩), hE _ h2 (.inl ⟨_, _, rfl⟩), h3⟩,
    x', y', z', t', hE _ h4 (.inr ⟨_, _, rfl⟩), hE _ h5 (.inr ⟨_, _, rfl⟩), h6⟩

/-- A ring, and a step in each copy. -/
structure Grid (R S T : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) (N : ℕ)
    (w : ℕ → ZMod n ⊕ ZMod n) (a b : ZMod n) : Prop where
  ring : SpokeRing S K s N w
  ha : a ∈ R
  ha0 : a ≠ 0
  hb : b ∈ T
  hb0 : b ≠ 0

/-- The cells `(i, j)` with `B i j` are all different. -/
def GridInj (K : AddSubgroup (ZMod n)) (a b : ZMod n) (B : ℕ → ℕ → Prop) : Prop :=
  ∀ i j i' j', B i j → B i' j' → i • b + j • a - (i' • b + j' • a) ∈ K → i = i' ∧ j = j'

/-- The cells in `A` have a rich cycle through them all, for which the places in `F` are free. -/
def Grown (R S T : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) (w : ℕ → ZMod n ⊕ ZMod n) (a b : ZMod n)
    (A : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ E, CycleOn (bicirculant R S T) {v | ∃ i j, A i j ∧ v ∈ bicirculantCell K s (i • b + j • a)} E ∧ IsRich E ∧
    ∀ i j p, F i j p → p < 4 ∧ A i j ∧ RingFree w E (i • b + j • a) p

theorem Grid.right (h : Grid R S T K s N w a b) {p : ℕ} (hp : Even p) (i j : ℕ) :
    (bicirculant R S T).Adj (ringAt w (i • b + j • a) p) (ringAt w (i • b + (j + 1) • a) p) := by
  rw [succ_nsmul, ← add_assoc]
  exact h.ring.adj_left hp h.ha h.ha0 _

theorem Grid.down (h : Grid R S T K s N w a b) {p : ℕ} (hp : Odd p) (i j : ℕ) :
    (bicirculant R S T).Adj (ringAt w (i • b + j • a) p) (ringAt w ((i + 1) • b + j • a) p) := by
  rw [succ_nsmul, add_right_comm]
  exact h.ring.adj_right hp h.hb h.hb0 _

theorem GridInj.disjoint {B : ℕ → ℕ → Prop} (h : GridInj K a b B) {i j i' j' : ℕ} (h1 : B i j) (h2 : B i' j')
    (h3 : ¬ (i = i' ∧ j = j')) :
    Disjoint (bicirculantCell K s (i • b + j • a)) (bicirculantCell K s (i' • b + j' • a)) :=
  disjoint_bicirculantCell fun h4 => h3 (h i j i' j' h1 h2 h4)

/-- Two of the places 0 to 3 are different. -/
theorem SpokeRing.ringAt_ne (h : SpokeRing S K s N w) {c : ZMod n} {p q : ℕ} (hp : p < 4) (hq : q < 4) (hpq : p ≠ q) :
    ringAt w c p ≠ ringAt w c q := fun h1 => by
  have h2 := (h.ringAt_eq_iff).1 h1
  have h4 := h.four_le
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact hpq h2

theorem SpokeRing.ringAt_ne_of_parity (h : SpokeRing S K s N w) {c : ZMod n} {p q : ℕ} (hpq : (p + q) % 2 = 1) :
    ringAt w c p ≠ ringAt w c q := fun h1 => by
  have h2 := h.parity ((h.ringAt_eq_iff).1 h1)
  rw [Nat.even_iff, Nat.even_iff] at h2
  omega

/-- The neighbour of the place `x` on the side of `u₀`, places being read modulo 4. -/
theorem SpokeRing.exists_side (h : SpokeRing S K s N w) {x u₀ : ℕ} (hx : x < 4) (hu : u₀ < 4)
    (hxu : (x + u₀) % 2 = 1) : ∃ u, (u = x + 1 ∨ u = x + N - 1) ∧ (u + u₀) % 2 = 0 ∧
      ∀ c p, p < 4 → p ≠ u₀ → ringAt w c p ≠ ringAt w c u := by
  have h4 := h.four_le
  obtain ⟨k, hk⟩ := h.even
  have key : ∀ c p u, p < 4 → u < N → p ≠ u → ringAt w c p ≠ ringAt w c u := fun c p u hp hu hpu h1 => by
    have h2 := (h.ringAt_eq_iff).1 h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu] at h2
    exact hpu h2
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ringAt_eq_iff).2 (by simp)
  by_cases h1 : u₀ = x + 1
  · exact ⟨x + 1, .inl rfl, by omega, fun c p hp hpu => key c p _ hp (by omega) (by omega)⟩
  by_cases h2 : x = 0
  · subst h2
    exact ⟨0 + N - 1, .inr rfl, by omega, fun c p hp hpu => key c p _ hp (by omega) (by omega)⟩
  by_cases h3 : u₀ = x - 1
  · refine ⟨x + N - 1, .inr rfl, by omega, fun c p hp hpu => ?_⟩
    rw [show x + N - 1 = x - 1 + N by omega, hper]
    exact key c p _ hp (by omega) (by omega)
  · obtain rfl : x = 3 := by omega
    obtain rfl : u₀ = 0 := by omega
    refine ⟨3 + 1, .inl rfl, by omega, fun c p hp hpu => ?_⟩
    rcases Nat.lt_or_ge 4 N with h5 | h5
    · exact key c p _ hp h5 (by omega)
    · obtain rfl : N = 4 := by omega
      rw [show 3 + 1 = 0 + 4 by rfl, hper]
      exact key c p _ hp (by omega) hpu

namespace Grown

variable {A A' B : ℕ → ℕ → Prop} {F F' : ℕ → ℕ → ℕ → Prop}

theorem mono (g : Grown R S T K s w a b A F) (hA : ∀ i j, A i j ↔ A' i j) (hF : ∀ i j p, F' i j p → F i j p) :
    Grown R S T K s w a b A' F' := by
  obtain rfl : A = A' := by funext i j; exact propext (hA i j)
  obtain ⟨E, h1, h2, h3⟩ := g
  exact ⟨E, h1, h2, fun i j p h => h3 i j p (hF i j p h)⟩

theorem mem (g : Grown R S T K s w a b A F) {i j p : ℕ} (h : F i j p) : A i j := by
  obtain ⟨E, -, -, h3⟩ := g
  exact (h3 i j p h).2.1

/-- **Two cells more**, on the grid. The cells `(k₁, l₁)` and `(k₂, l₂)` are beside `(i₁, j₁)` and `(i₂, j₂)`, two
cells next
to each other, free at the place `x`. In the second pair the other place used is `u₀`. -/
theorem dom (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i₁ j₁ i₂ j₂ k₁ l₁ k₂ l₂ x u₀ : ℕ} (hx : x < 4) (hu : u₀ < 4) (hxu : (x + u₀) % 2 = 1)
    (hF₁ : F i₁ j₁ x) (hF₂ : F i₂ j₂ x) (h₁ : B k₁ l₁ ∧ ¬ A k₁ l₁) (h₂ : B k₂ l₂ ∧ ¬ A k₂ l₂)
    (hij : ¬ (i₁ = i₂ ∧ j₁ = j₂)) (hkl : ¬ (k₁ = k₂ ∧ l₁ = l₂))
    (e : (bicirculant R S T).Adj (ringAt w (i₁ • b + j₁ • a) x) (ringAt w (i₂ • b + j₂ • a) x))
    (e' : (bicirculant R S T).Adj (ringAt w (k₁ • b + l₁ • a) x) (ringAt w (k₂ • b + l₂ • a) x))
    (e₁ : ∀ v, (x + v) % 2 = 1 →
      (bicirculant R S T).Adj (ringAt w (i₁ • b + j₁ • a) v) (ringAt w (k₁ • b + l₁ • a) v))
    (e₂ : ∀ v, (x + v) % 2 = 1 →
      (bicirculant R S T).Adj (ringAt w (i₂ • b + j₂ • a) v) (ringAt w (k₂ • b + l₂ • a) v)) :
    Grown R S T K s w a b (fun i j => A i j ∨ (i = k₁ ∧ j = l₁) ∨ (i = k₂ ∧ j = l₂))
      (fun i j p => (F i j p ∧ (i = i₁ ∧ j = j₁ → p = (x + 2) % 4) ∧ (i = i₂ ∧ j = j₂ → p ≠ x ∧ p ≠ u₀)) ∨
        (i = k₁ ∧ j = l₁ ∧ p = (x + 2) % 4) ∨ (i = k₂ ∧ j = l₂ ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) := by
  obtain ⟨E, hE, hrich, hfree⟩ := g
  obtain ⟨-, hA₁, hf₁⟩ := hfree _ _ _ hF₁
  obtain ⟨-, hA₂, hf₂⟩ := hfree _ _ _ hF₂
  obtain ⟨u, hu1, hu2, hu3⟩ := h.ring.exists_side hx hu hxu
  have h4 := h.ring.four_le
  obtain ⟨m, hm⟩ := h.ring.even
  have hdis : ∀ {k l}, B k l ∧ ¬ A k l → Disjoint
      {v | ∃ i j, A i j ∧ v ∈ bicirculantCell K s (i • b + j • a)} (bicirculantCell K s (k • b + l • a)) :=
    fun {k l} hkl => Set.disjoint_left.2 fun v ⟨i, j, hij, hv⟩ hv' =>
      Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij) hkl.1 fun h5 => hkl.2 (h5.1 ▸ h5.2 ▸ hij)) hv hv'
  obtain ⟨E', v, hv, hC, hstep, hold, hnew₁, hnew₂⟩ := h.ring.exists_grow hE
    (fun v hv => ⟨_, _, hA₁, hv⟩) (fun v hv => ⟨_, _, hA₂, hv⟩) (hB.disjoint (hAB _ _ hA₁) (hAB _ _ hA₂) hij)
    (hdis h₁) (hdis h₂) (hB.disjoint h₁.1 h₂.1 hkl) hf₁ hf₂ hu1 e e' (fun v hv => e₁ v (by omega)) (e₂ u (by omega))
  refine ⟨E', ?_, hrich.mono hstep, ?_⟩
  · convert hC using 1
    ext v
    constructor
    · rintro ⟨i, j, h5 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv⟩
      · exact .inl ⟨i, j, h5, hv⟩
      · exact .inr (.inl hv)
      · exact .inr (.inr hv)
    · rintro (⟨i, j, h5, hv⟩ | hv | hv)
      · exact ⟨i, j, .inl h5, hv⟩
      · exact ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), hv⟩
      · exact ⟨_, _, .inr (.inr ⟨rfl, rfl⟩), hv⟩
  · rintro i j p (⟨h5, h6, h7⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h5, h6, h7⟩)
    · obtain ⟨hp, hij', hf⟩ := hfree _ _ _ h5
      have hsep : ∀ {k l q}, A k l → (i = k ∧ j = l → ringAt w (i • b + j • a) p ≠ ringAt w (i • b + j • a) q) →
          ringAt w (i • b + j • a) p ≠ ringAt w (k • b + l • a) q := by
        intro k l q hkl h8
        by_cases h9 : i = k ∧ j = l
        · obtain ⟨rfl, rfl⟩ := h9; exact h8 ⟨rfl, rfl⟩
        · intro h10
          exact Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij') (hAB _ _ hkl) h9) (h.ring.ringAt_mem _ p)
            (h10 ▸ h.ring.ringAt_mem _ q)
      refine ⟨hp, .inl hij', hold _ _ ⟨i, j, hij', h.ring.ringAt_mem _ _⟩ (hsep hA₁ fun h8 => ?_)
        (hsep hA₁ fun h8 => ?_) (hsep hA₂ fun h8 => ?_) (hsep hA₂ fun h8 => ?_) hf⟩
      · have := h6 h8; exact h.ring.ringAt_ne hp hx (by omega)
      · have := h6 h8; exact h.ring.ringAt_ne_of_parity (by omega)
      · exact h.ring.ringAt_ne hp hx (h7 h8).1
      · exact hu3 _ _ hp (h7 h8).2
    · exact ⟨by omega, .inr (.inl ⟨rfl, rfl⟩), hnew₁ _ (h.ring.ringAt_ne (by omega) hx (by omega))
        (h.ring.ringAt_ne_of_parity (by omega))⟩
    · exact ⟨h5, .inr (.inr ⟨rfl, rfl⟩), hnew₂ _ (h.ring.ringAt_ne h5 hx h6) (hu3 _ _ h5 h7)⟩

/-- Two cells more below `(i, j)` and `(i, j + 1)`; the place `u₀` is the one used on the right. -/
theorem below (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 0 ∨ x = 2) (hu : u₀ = 1 ∨ u₀ = 3)
    (hF₁ : F i j x) (hF₂ : F i (j + 1) x) (h₁ : B (i + 1) j ∧ ¬ A (i + 1) j)
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i + 1 ∧ j' = j) ∨ (i' = i + 1 ∧ j' = j + 1))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j → p = (x + 2) % 4) ∧
          (i' = i ∧ j' = j + 1 → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i + 1 ∧ j' = j ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j + 1 ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₁ hF₂ h₁ h₂ (by omega) (by omega)
    (h.right (Nat.even_iff.2 (by omega)) _ _) (h.right (Nat.even_iff.2 (by omega)) _ _)
    (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _) (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _)

/-- Two cells more below `(i, j)` and `(i, j + 1)`; the place `u₀` is the one used on the left. -/
theorem below' (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 0 ∨ x = 2) (hu : u₀ = 1 ∨ u₀ = 3)
    (hF₁ : F i j x) (hF₂ : F i (j + 1) x) (h₁ : B (i + 1) j ∧ ¬ A (i + 1) j)
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i + 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j + 1 → p = (x + 2) % 4) ∧
          (i' = i ∧ j' = j → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i + 1 ∧ j' = j + 1 ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₂ hF₁ h₂ h₁ (by omega) (by omega)
    (h.right (Nat.even_iff.2 (by omega)) _ _).symm (h.right (Nat.even_iff.2 (by omega)) _ _).symm
    (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _) (fun v hv => h.down (Nat.odd_iff.2 (by omega)) _ _)

/-- Two cells more on the right of `(i, j)` and `(i + 1, j)`; the place `u₀` is the one used in the lower row. -/
theorem beside (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 1 ∨ x = 3) (hu : u₀ = 0 ∨ u₀ = 2)
    (hF₁ : F i j x) (hF₂ : F (i + 1) j x) (h₁ : B i (j + 1) ∧ ¬ A i (j + 1))
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j + 1))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j → p = (x + 2) % 4) ∧
          (i' = i + 1 ∧ j' = j → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i ∧ j' = j + 1 ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j + 1 ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₁ hF₂ h₁ h₂ (by omega) (by omega)
    (h.down (Nat.odd_iff.2 (by omega)) _ _) (h.down (Nat.odd_iff.2 (by omega)) _ _)
    (fun v hv => h.right (Nat.even_iff.2 (by omega)) _ _) (fun v hv => h.right (Nat.even_iff.2 (by omega)) _ _)

/-- Two cells more on the left of `(i, j + 1)` and `(i + 1, j + 1)`. -/
theorem beside' (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j x u₀ : ℕ} (hx : x = 1 ∨ x = 3) (hu : u₀ = 0 ∨ u₀ = 2)
    (hF₁ : F i (j + 1) x) (hF₂ : F (i + 1) (j + 1) x) (h₁ : B i j ∧ ¬ A i j)
    (h₂ : B (i + 1) j ∧ ¬ A (i + 1) j) :
    Grown R S T K s w a b (fun i' j' => A i' j' ∨ (i' = i ∧ j' = j) ∨ (i' = i + 1 ∧ j' = j))
      (fun i' j' p => (F i' j' p ∧ (i' = i ∧ j' = j + 1 → p = (x + 2) % 4) ∧
          (i' = i + 1 ∧ j' = j + 1 → p ≠ x ∧ p ≠ u₀)) ∨
        (i' = i ∧ j' = j ∧ p = (x + 2) % 4) ∨ (i' = i + 1 ∧ j' = j ∧ p < 4 ∧ p ≠ x ∧ p ≠ u₀)) :=
  g.dom h hB hAB (by omega) (by omega) (by omega) hF₁ hF₂ h₁ h₂ (by omega) (by omega)
    (h.down (Nat.odd_iff.2 (by omega)) _ _) (h.down (Nat.odd_iff.2 (by omega)) _ _)
    (fun v hv => (h.right (Nat.even_iff.2 (by omega)) _ _).symm)
    (fun v hv => (h.right (Nat.even_iff.2 (by omega)) _ _).symm)

/-- **The first square.** -/
theorem square (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (h₀ : ∀ i j, i < 2 → j < 2 → B i j) :
    Grown R S T K s w a b (fun i j => i < 2 ∧ j < 2) (fun i j p => i < 2 ∧ j < 2 ∧ (p = 2 ∨ p = 3)) := by
  have hd : ∀ {i j i' j'}, i < 2 → j < 2 → i' < 2 → j' < 2 → ¬ (i = i' ∧ j = j') →
      Disjoint (bicirculantCell K s (i • b + j • a)) (bicirculantCell K s (i' • b + j' • a)) :=
    fun h1 h2 h3 h4 h5 => hB.disjoint (h₀ _ _ h1 h2) (h₀ _ _ h3 h4) h5
  obtain ⟨E, hE, -, ⟨l1, l2, l3, l4⟩, hold, hnew⟩ := h.ring.exists_corner (x := 0) (u := 1)
    (d := 0 • b + 0 • a) (d₁ := 0 • b + 1 • a) (d₂ := 1 • b + 1 • a) (d₃ := 1 • b + 0 • a)
    (h.ring.cycleOn_ring R T (0 • b + 0 • a)) subset_rfl
    (hd (by omega) (by omega) (by omega) (by omega) (by omega)) (hd (by omega) (by omega) (by omega) (by omega) (by
      omega))
    (hd (by omega) (by omega) (by omega) (by omega) (by omega)) (hd (by omega) (by omega) (by omega) (by omega) (by
      omega))
    (hd (by omega) (by omega) (by omega) (by omega) (by omega)) (hd (by omega) (by omega) (by omega) (by omega) (by
      omega))
    (.inl rfl) ⟨0, rfl⟩ (h.right Even.zero 0 0) (h.down odd_one 0 1) (h.right Even.zero 1 0).symm (h.down odd_one 0
      0).symm
  refine ⟨E, ?_, ?_, ?_⟩
  · convert hE using 1
    ext v
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, hv⟩
      interval_cases i <;> interval_cases j
      · exact .inl hv
      · exact .inr (.inl (.inl hv))
      · exact .inr (.inr hv)
      · exact .inr (.inl (.inr hv))
    · rintro (hv | (hv | hv) | hv)
      · exact ⟨0, 0, by omega, hv⟩
      · exact ⟨0, 1, by omega, hv⟩
      · exact ⟨1, 1, by omega, hv⟩
      · exact ⟨1, 0, by omega, hv⟩
  · have hsep : ∀ {i j i' j' p q}, i < 2 → j < 2 → i' < 2 → j' < 2 → ¬ (i = i' ∧ j = j') →
        ringAt w (i • b + j • a) p ≠ ringAt w (i' • b + j' • a) q := fun h1 h2 h3 h4 h5 h6 =>
      Set.disjoint_left.1 (hd h1 h2 h3 h4 h5) (h.ring.ringAt_mem _ _) (by rw [h6]; exact h.ring.ringAt_mem _ _)
    have n1 : s(ringAt w (0 • b + 0 • a) 0, ringAt w (0 • b + 1 • a) 0) ≠
        s(ringAt w (1 • b + 1 • a) 0, ringAt w (1 • b + 0 • a) 0) := fun h1 =>
      (Sym2.eq_iff.1 h1).elim (fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1)
        fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1
    have n2 : s(ringAt w (0 • b + 1 • a) 1, ringAt w (1 • b + 1 • a) 1) ≠
        s(ringAt w (0 • b + 0 • a) 1, ringAt w (1 • b + 0 • a) 1) := fun h1 =>
      (Sym2.eq_iff.1 h1).elim (fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1)
        fun h2 => hsep (by omega) (by omega) (by omega) (by omega) (by omega) h2.1
    obtain ⟨x, hx⟩ := h.ring.exists_inl (i := 0) Even.zero
    obtain ⟨y, hy⟩ := h.ring.exists_inr (i := 1) odd_one
    simp only [hx] at l1 l3 n1
    simp only [hy] at l2 l4 n2
    exact ⟨⟨_, _, _, _, l1, l3, n1⟩, _, _, _, _, l2, l4, n2⟩
  · rintro i j p ⟨hi, hj, hp⟩
    have hp0 : ∀ c, ringAt w c p ≠ ringAt w c 0 := fun c => h.ring.ringAt_ne (by omega) (by omega) (by omega)
    have hp1 : ∀ c, ringAt w c p ≠ ringAt w c 1 := fun c => h.ring.ringAt_ne (by omega) (by omega) (by omega)
    refine ⟨by omega, ⟨hi, hj⟩, ?_⟩
    interval_cases i <;> interval_cases j
    · exact hold _ _ (h.ring.ringAt_mem _ _) (hp0 _) (hp1 _) fun _ _ => Iff.rfl
    · exact hnew _ (.inl rfl) _ (hp0 _) (hp1 _)
    · exact hnew _ (.inr (.inr rfl)) _ (hp0 _) (hp1 _)
    · exact hnew _ (.inr (.inl rfl)) _ (hp0 _) (hp1 _)

/-- **Three cells more**, around the lower right corner of `(i, j)`. -/
theorem corner (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {i j : ℕ} (hF : F i j 2) (h₁ : B i (j + 1) ∧ ¬ A i (j + 1))
    (h₂ : B (i + 1) (j + 1) ∧ ¬ A (i + 1) (j + 1)) (h₃ : B (i + 1) j ∧ ¬ A (i + 1) j) :
    Grown R S T K s w a b
      (fun i' j' => A i' j' ∨ (i' = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j))
      (fun i' j' p => (F i' j' p ∧ ¬ (i' = i ∧ j' = j)) ∨
        (((i' = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j)) ∧ (p = 0 ∨ p = 3))) := by
  obtain ⟨E, hE, hrich, hfree⟩ := g
  obtain ⟨-, hA, hf⟩ := hfree _ _ _ hF
  have h4 := h.ring.four_le
  have hdis : ∀ {k l}, B k l ∧ ¬ A k l → Disjoint
      {v | ∃ i j, A i j ∧ v ∈ bicirculantCell K s (i • b + j • a)} (bicirculantCell K s (k • b + l • a)) :=
    fun {k l} hkl => Set.disjoint_left.2 fun v ⟨i, j, hij, hv⟩ hv' =>
      Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij) hkl.1 fun h5 => hkl.2 (h5.1 ▸ h5.2 ▸ hij)) hv hv'
  have hside : ∀ c, ringAt w c (2 + N - 1) = ringAt w c 1 := fun c =>
    (h.ring.ringAt_eq_iff).2 (by rw [show 2 + N - 1 = 1 + N by omega, Nat.add_mod_right])
  have hodd : Odd (2 + N - 1) := by obtain ⟨m, hm⟩ := h.ring.even; exact ⟨m, by omega⟩
  obtain ⟨E', hC, hstep, -, hold, hnew⟩ := h.ring.exists_corner (x := 2) (u := 2 + N - 1)
    (d := i • b + j • a) (d₁ := i • b + (j + 1) • a) (d₂ := (i + 1) • b + (j + 1) • a) (d₃ := (i + 1) • b + j • a)
    hE (fun v hv => ⟨_, _, hA, hv⟩) (hdis h₁) (hdis h₂) (hdis h₃) (hB.disjoint h₁.1 h₂.1 (by omega))
    (hB.disjoint h₁.1 h₃.1 (by omega)) (hB.disjoint h₂.1 h₃.1 (by omega)) (.inr rfl)
    ((hf _ (Sym2.mem_mk_left _ _)).2 ((h.ring.mem_ringEdges_iff _).2 (.inr rfl)))
    (h.right even_two i j) (h.down hodd i (j + 1)) (h.right even_two (i + 1) j).symm (h.down hodd i j).symm
  refine ⟨E', ?_, hrich.mono hstep, ?_⟩
  · convert hC using 1
    ext v
    constructor
    · rintro ⟨i', j', h5 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv⟩
      · exact .inl ⟨_, _, h5, hv⟩
      · exact .inr (.inl (.inl hv))
      · exact .inr (.inl (.inr hv))
      · exact .inr (.inr hv)
    · rintro (⟨i', j', h5, hv⟩ | (hv | hv) | hv)
      · exact ⟨_, _, .inl h5, hv⟩
      · exact ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), hv⟩
      · exact ⟨_, _, .inr (.inr (.inl ⟨rfl, rfl⟩)), hv⟩
      · exact ⟨_, _, .inr (.inr (.inr ⟨rfl, rfl⟩)), hv⟩
  · rintro i' j' p (⟨h5, h6⟩ | ⟨h5, h6⟩)
    · obtain ⟨hp, hij', hf'⟩ := hfree _ _ _ h5
      have hsep : ∀ q, ringAt w (i' • b + j' • a) p ≠ ringAt w (i • b + j • a) q := fun q h7 =>
        Set.disjoint_left.1 (hB.disjoint (hAB _ _ hij') (hAB _ _ hA) h6) (h.ring.ringAt_mem _ p)
          (h7 ▸ h.ring.ringAt_mem _ q)
      exact ⟨hp, .inl hij', hold _ _ ⟨_, _, hij', h.ring.ringAt_mem _ _⟩ (hsep _) (hsep _) hf'⟩
    · have hp2 : ∀ c, ringAt w c p ≠ ringAt w c 2 := fun c => h.ring.ringAt_ne (by omega) (by omega) (by omega)
      have hp1 : ∀ c, ringAt w c p ≠ ringAt w c (2 + N - 1) := fun c => by
        rw [hside]; exact h.ring.ringAt_ne (by omega) (by omega) (by omega)
      refine ⟨by omega, .inr h5, ?_⟩
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnew _ (.inl rfl) _ (hp2 _) (hp1 _)
      · exact hnew _ (.inr (.inl rfl)) _ (hp2 _) (hp1 _)
      · exact hnew _ (.inr (.inr rfl)) _ (hp2 _) (hp1 _)

/-- **Pairs of cells below a row.** Below `2 * m` cells of the row `r`, from the column `t` on, all free at `x`. In
each pair
the cell on the side `ε` (0 for left, 1 for right) keeps its place `4 - u₀`. -/
theorem pairs (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {r t x u₀ ε : ℕ} (hx : x = 0 ∨ x = 2) (hu : u₀ = 1 ∨ u₀ = 3) (hε : ε = 0 ∨ ε = 1)
    (m : ℕ) (hF : ∀ c, t ≤ c → c < t + 2 * m → F r c x ∧ B (r + 1) c ∧ ¬ A (r + 1) c) :
    Grown R S T K s w a b (fun i j => A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * m))
      (fun i j p => (F i j p ∧ (i = r ∧ t ≤ j ∧ j < t + 2 * m →
          p = (x + 2) % 4 ∨ ((j + t) % 2 = ε ∧ p = 4 - u₀))) ∨
        (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * m ∧ (p = (x + 2) % 4 ∨ ((j + t) % 2 = ε ∧ p = 4 - u₀)))) := by
  induction m with
  | zero =>
    exact g.mono (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or, false_iff]; omega)
      fun i j p h1 => h1.elim (fun h2 => h2.1) fun h2 => by omega
  | succ m ih =>
    have g' := ih fun c h1 h2 => hF c h1 (by omega)
    obtain ⟨f1, b1, c1⟩ := hF (t + 2 * m) (by omega) (by omega)
    obtain ⟨f2, b2, c2⟩ := hF (t + 2 * m + 1) (by omega) (by omega)
    have hAB' : ∀ i j, (A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * m)) → B i j := by
      rintro i j (h1 | ⟨rfl, h1, h2⟩)
      · exact hAB _ _ h1
      · exact (hF j h1 (by omega)).2.1
    rcases hε with rfl | rfl
    · refine (g'.below' h hB hAB' hx hu (.inl ⟨f1, by omega⟩) (.inl ⟨f2, by omega⟩) ⟨b1, ?_⟩ ⟨b2, ?_⟩).mono
        (fun i j => ?_) fun i j p h1 => ?_
      · rintro (h1 | h1)
        exacts [c1 h1, by omega]
      · rintro (h1 | h1)
        exacts [c2 h1, by omega]
      · by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
      · by_cases h2 : F i j p <;> simp only [h2, true_and, false_and, false_or] at h1 ⊢ <;> omega
    · refine (g'.below h hB hAB' hx hu (.inl ⟨f1, by omega⟩) (.inl ⟨f2, by omega⟩) ⟨b1, ?_⟩ ⟨b2, ?_⟩).mono
        (fun i j => ?_) fun i j p h1 => ?_
      · rintro (h1 | h1)
        exacts [c1 h1, by omega]
      · rintro (h1 | h1)
        exacts [c2 h1, by omega]
      · by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
      · by_cases h2 : F i j p <;> simp only [h2, true_and, false_and, false_or] at h1 ⊢ <;> omega

/-- **More columns** in the rows 0 and 1, from the column `c + 1` on; the column `c` is free at the inner place `q`. -/
theorem widen (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (g : Grown R S T K s w a b A F)
    (hAB : ∀ i j, A i j → B i j) {c q : ℕ} (hq : q = 1 ∨ q = 3) (hF : ∀ i, i < 2 → F i c q) (m : ℕ)
    (hm : ∀ i j, i < 2 → c < j → j ≤ c + m → B i j ∧ ¬ A i j) :
    ∃ q', (q' = 1 ∨ q' = 3) ∧ (q' + q + 2 * m) % 4 = 2 ∧
      Grown R S T K s w a b (fun i j => A i j ∨ (i < 2 ∧ c < j ∧ j ≤ c + m))
        (fun i j p => (F i j p ∧ (i < 2 ∧ j = c → i = 1 ∧ p = 2)) ∨ (i = 1 ∧ c < j ∧ j ≤ c + m ∧ p = 2) ∨
          (i < 2 ∧ j = c + m ∧ p = q')) := by
  induction m with
  | zero =>
    refine ⟨q, hq, by omega,
      g.mono (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or, false_iff]; omega) ?_⟩
    rintro i j p (h1 | h1 | ⟨h1, h2, h3⟩)
    · exact h1.1
    · omega
    · rw [h2, h3]; exact hF i h1
  | succ m ih =>
    obtain ⟨q', hq', hqm, g'⟩ := ih fun i j h1 h2 h3 => hm i j h1 h2 (by omega)
    have hAB' : ∀ i j, (A i j ∨ (i < 2 ∧ c < j ∧ j ≤ c + m)) → B i j := by
      rintro i j (h1 | ⟨h1, h2, h3⟩)
      · exact hAB _ _ h1
      · exact (hm i j h1 h2 (by omega)).1
    have h0 := hm 0 (c + m + 1) (by omega) (by omega) (by omega)
    have h1 := hm 1 (c + m + 1) (by omega) (by omega) (by omega)
    refine ⟨4 - q', by omega, by omega, (g'.beside h hB hAB' (i := 0) (j := c + m) (u₀ := 0) hq' (.inl rfl)
      (.inr (.inr (by omega))) (.inr (.inr (by omega))) ⟨h0.1, ?_⟩ ⟨h1.1, ?_⟩).mono (fun i j => ?_)
      fun i j p h2 => ?_⟩
    · rintro (h2 | h2)
      exacts [h0.2 h2, by omega]
    · rintro (h2 | h2)
      exacts [h1.2 h2, by omega]
    · by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
    · have h4 : F i j p → ¬ (i < 2 ∧ c < j ∧ j ≤ c + (m + 1)) := fun h3 h4 =>
        (hm i j h4.1 h4.2.1 h4.2.2).2 (g.mem h3)
      by_cases h3 : F i j p <;> simp only [h3, true_and, false_and, false_or, true_implies] at h2 h4 ⊢ <;> omega

/-- **More rows** of `l` cells, from the column `t` on, below the row `r`: any number if `l` is even, an even number
if `l` is
odd. -/
theorem rows (h : Grid R S T K s N w a b) (hB : GridInj K a b B) {t l : ℕ} (hl : 2 ≤ l) (k : ℕ)
    (hk : l % 2 = 0 ∨ k % 2 = 0) : ∀ {A : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop} {x : ℕ} {r : ℕ},
    Grown R S T K s w a b A F → (∀ i j, A i j → B i j) → (x = 0 ∨ x = 2) → (∀ j, t ≤ j → j < t + l → F r j x) →
    (∀ i j, r < i → i ≤ r + k → t ≤ j → j < t + l → B i j ∧ ¬ A i j) →
    ∃ x', (x' = 0 ∨ x' = 2) ∧ Grown R S T K s w a b
      (fun i j => A i j ∨ (r < i ∧ i ≤ r + k ∧ t ≤ j ∧ j < t + l))
      (fun i j p => i = r + k ∧ t ≤ j ∧ j < t + l ∧ p = x') := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A F x r g hAB hx hF hk'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨x, hx,
        g.mono (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or, false_iff]; omega) ?_⟩
      rintro i j p ⟨rfl, h1, h2, rfl⟩
      exact hF j h1 h2
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · have g1 := (g.pairs h hB hAB (r := r) (t := t) hx (.inl rfl) (.inr rfl) m fun c h1 h2 =>
        ⟨hF c h1 h2, hk' _ _ (by omega) (by omega) h1 h2⟩)
      obtain ⟨x', hx', g2⟩ := ih (k - 1) (by omega) (by omega) (x := (x + 2) % 4) (r := r + 1) g1
        (by
          rintro i j (h1 | ⟨rfl, h1, h2⟩)
          · exact hAB _ _ h1
          · exact (hk' _ _ (by omega) (by omega) h1 h2).1)
        (by omega) (fun j h1 h2 => .inr ⟨rfl, h1, h2, .inl rfl⟩)
        (fun i j h1 h2 h3 h4 => by
          have := hk' i j (by omega) (by omega) h3 h4
          refine ⟨this.1, ?_⟩
          rintro (h5 | h5)
          exacts [this.2 h5, by omega])
      refine ⟨x', hx', g2.mono (fun i j => ?_) fun i j p h1 => by omega⟩
      by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have g1 := (g.pairs h hB hAB (r := r) (t := t) hx (.inl rfl) (.inr rfl) (m + 1) fun c h1 h2 =>
        ⟨hF c h1 (by omega), hk' _ _ (by omega) (by omega) h1 (by omega)⟩)
      have hAB1 : ∀ i j, (A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * (m + 1))) → B i j := by
        rintro i j (h1 | ⟨rfl, h1, h2⟩)
        · exact hAB _ _ h1
        · exact (hk' _ _ (by omega) (by omega) h1 (by omega)).1
      have g2 := (g1.pairs h hB hAB1 (r := r + 1) (t := t) (x := (x + 2) % 4) (by omega) (.inl rfl) (.inr rfl) (m + 1)
        fun c h1 h2 => ⟨.inr ⟨rfl, h1, h2, .inl rfl⟩, (hk' _ _ (by omega) (by omega) h1 (by omega)).1, by
          rintro (h5 | h5)
          exacts [(hk' (r + 1 + 1) c (by omega) (by omega) h1 (by omega)).2 h5, by omega]⟩)
      have hAB2 : ∀ i j, ((A i j ∨ (i = r + 1 ∧ t ≤ j ∧ j < t + 2 * (m + 1))) ∨
          (i = r + 1 + 1 ∧ t ≤ j ∧ j < t + 2 * (m + 1))) → B i j := by
        rintro i j (h1 | ⟨rfl, h1, h2⟩)
        · exact hAB1 _ _ h1
        · exact (hk' _ _ (by omega) (by omega) h1 (by omega)).1
      have e1 := hk' (r + 1) (t + 2 * m + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      have e2 := hk' (r + 1 + 1) (t + 2 * m + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      have g3 := g2.beside h hB hAB2 (i := r + 1) (j := t + 2 * m + 1) (x := 3) (u₀ := (x + 2) % 4) (.inr rfl) (by
        omega)
        (.inl ⟨.inr (by omega), by omega⟩) (.inr (by omega))
        ⟨e1.1, by rintro ((h5 | h5) | h5); exacts [e1.2 h5, by omega, by omega]⟩
        ⟨e2.1, by rintro ((h5 | h5) | h5); exacts [e2.2 h5, by omega, by omega]⟩
      have g4 := g3.mono (A' := fun i j => A i j ∨ (r < i ∧ i ≤ r + 2 ∧ t ≤ j ∧ j < t + (2 * (m + 1) + 1)))
        (F' := fun i j p => i = r + 2 ∧ t ≤ j ∧ j < t + (2 * (m + 1) + 1) ∧ p = x)
        (fun i j => by by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega)
        (fun i j p h1 => by
          rcases Nat.lt_or_ge j (t + 2 * (m + 1)) with h2 | h2
          · exact .inl ⟨.inr (by omega), by omega, by omega⟩
          · exact .inr (.inr (by omega)))
      obtain ⟨x', hx', g5⟩ := ih k (by omega) (by omega) (r := r + 2) g4
        (by
          rintro i j (h1 | h1)
          · exact hAB _ _ h1
          · exact (hk' _ _ (by omega) (by omega) h1.2.2.1 h1.2.2.2).1)
        hx (fun j h1 h2 => ⟨rfl, h1, h2, rfl⟩)
        (fun i j h1 h2 h3 h4 => by
          have := hk' i j (by omega) (by omega) h3 h4
          refine ⟨this.1, ?_⟩
          rintro (h5 | h5)
          exacts [this.2 h5, by omega])
      refine ⟨x', hx', g5.mono (fun i j => ?_) fun i j p h1 => by omega⟩
      by_cases h1 : A i j <;> simp only [h1, true_or, false_or]; omega

end Grown

end SimpleGraph
