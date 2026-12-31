module

public import MusicConjectures.Paths.ColumnRooms
public import MusicConjectures.Paths.EvenOrderAnyIndex
public import MusicConjectures.Paths.FewTours
public import MusicConjectures.Paths.NearbyHeights
public import MusicConjectures.Paths.OddOrderStep
public import MusicConjectures.Paths.OrderFourStep
public import MusicConjectures.Paths.OrderSixColumns

/-!
# A step with enough classes for its order

* **`LiftedTours.isHamiltonDecomposableInto_of_enough_classes`**: `s` is an element of a finite
  commutative group, of order `m ≥ 4`, with enough classes modulo its multiples
  (`EnoughClasses`): 54, whatever the order, or 45 if that is 17 more than the order
  (`TwoStacks`), or the smaller numbers of the files on small orders. Six
  elements, with the opposite of each, are in six different classes, none in the class of 0; with
  `s` they generate the group. The graph splits into four Hamilton cycles.

In `OddOrderStep.lean` and `EvenOrderAnyIndex.lean` the number of classes grows with `m`: each tour
of a bundle but one has its own square, between its own two classes. Here two of the bundles have at
most 8 such squares each, whatever `m` is. They are between classes of a set `S` with at most 17
elements, and with squares of the first bundle they make a tree on the classes. The other tours of
each bundle are joined by a stack of squares between three classes only (`TowerSquares.lean`), which
are not in `S`, nor in the stack of another bundle. If there are 17 classes more than the order, the
first bundle has a square in enough columns to need no stack, and 45 classes are enough for the two
other stacks; fewer are enough if the bundles have few tours (`TwoStacks`). In these classes the
squares of the first bundle touch only neighbouring places (`NearbyHeights.lean`), so that the
stacks leave out few tours. The tree makes one tour of `s`, and the stacks keep it.

For `m = 6` no bundle but the first one needs a stack, and the tree is the one of
`OrderSixColumns.lean`.

* `exists_first_bundle`: which bundle comes first, and when one more square is needed.
* `exists_three_apart`: three classes in a row, away from a small set.
* `isHamiltonDecomposableInto_of_bundles_enough`: the theorem for any three bundles, that may join
  the same classes.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

/-- The bundle that comes first, and `e` squares more than in a tree. -/
theorem exists_first_bundle {G : Fin 3 → ℕ} (pos : ∀ r, 0 < G r) (d : ℕ) :
    ∃ (σ : Equiv.Perm (Fin 3)) (e : ℕ), labelsKept (G (σ 2)) ≤ labelsKept (G (σ 1)) ∧
      (e = 0 ∨ e = 1 ∧ Odd d) ∧ ∀ n, n + labelsKept (G (σ 1)) + labelsKept (G (σ 2)) = d + 1 + e →
        2 ≤ G (σ 0) ∧ Odd (n + G (σ 0)) ∨ Odd (G (σ 0)) ∧ Odd n := by
  have par : ∀ g, labelsKept g % 2 = g % 2 := fun g => by unfold labelsKept; omega
  -- which one is the first
  obtain ⟨r, e, he, h⟩ : ∃ (r : Fin 3) (e : ℕ), (e = 0 ∨ e = 1 ∧ Odd d) ∧
      (2 ≤ G r ∧ Odd (d + 1 + e + (G 0 + G 1 + G 2)) ∨
        Odd (G r) ∧ Odd (d + 1 + e + (G 0 + G 1 + G 2 + G r))) := by
    have p0 := pos 0
    have p1 := pos 1
    have p2 := pos 2
    simp only [Nat.odd_iff]
    by_contra hh
    push Not at hh
    have a0 := hh 0 0 (Or.inl rfl)
    have a1 := hh 1 0 (Or.inl rfl)
    have a2 := hh 2 0 (Or.inl rfl)
    by_cases hd : d % 2 = 1
    · have b0 := hh 0 1 (Or.inr ⟨rfl, hd⟩)
      have b1 := hh 1 1 (Or.inr ⟨rfl, hd⟩)
      have b2 := hh 2 1 (Or.inr ⟨rfl, hd⟩)
      clear hh pos par
      omega
    · clear hh pos par
      omega
  have key : ∀ σ : Equiv.Perm (Fin 3), σ 0 = r → ∀ n,
      n + labelsKept (G (σ 1)) + labelsKept (G (σ 2)) = d + 1 + e →
        2 ≤ G (σ 0) ∧ Odd (n + G (σ 0)) ∨ Odd (G (σ 0)) ∧ Odd n := by
    intro σ h0 n hn
    have sum : G (σ 0) + G (σ 1) + G (σ 2) = G 0 + G 1 + G 2 := by
      have := Equiv.sum_comp σ G
      rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
    have h1 := par (G (σ 1))
    have h2 := par (G (σ 2))
    rw [← h0] at h
    simp only [Nat.odd_iff] at h ⊢
    omega
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 r
  have σ0 : σ 0 = r := Equiv.swap_apply_left _ _
  rcases le_total (labelsKept (G (σ 2))) (labelsKept (G (σ 1))) with le | le
  · exact ⟨σ, e, le, he, key σ σ0⟩
  · let τ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans σ
    have t0 : τ 0 = r := by
      rw [← σ0]
      exact congrArg σ (Equiv.swap_apply_of_ne_of_ne (a := 1) (b := 2) (x := 0) (by decide)
        (by decide))
    have t1 : τ 1 = σ 2 := congrArg σ (Equiv.swap_apply_left 1 2)
    have t2 : τ 2 = σ 1 := congrArg σ (Equiv.swap_apply_right 1 2)
    exact ⟨τ, e, by rw [t1, t2]; exact le, he, key τ t0⟩

/-- **The columns of the tree**, from `ColumnRooms.lean` or, for `m = 6`, `OrderSixColumns.lean`. -/
theorem exists_columns_of_many {Q : Type*} [Fintype Q] [DecidableEq Q] {μ : Fin 3 → Equiv.Perm Q}
    (round : ∀ r, Round (μ r)) (move : ∀ r q, μ r q ≠ q) {m g₁ g₂ : ℕ} (hm : m = 6 ∨ 8 ≤ m)
    (p1 : 0 < g₁) (p2 : 0 < g₂) (hn : 30 < Fintype.card Q) (le : g₂ ≤ g₁) (h12 : g₁ ≤ 12)
    (d1 : g₁ < 8 → g₁ = m ∨ 2 * g₁ = m ∨ 3 * g₁ = m ∨ 4 * g₁ ≤ m)
    (d2 : g₂ < 8 → g₂ = m ∨ 2 * g₂ = m ∨ 3 * g₂ = m ∨ 4 * g₂ ≤ m) (h6 : m = 6 → g₁ ≤ 6) :
    ∃ (K : Fin 3 → Finset Q) (q₀ : Q) (S : Finset Q), q₀ ∉ K 0 ∧
      (⨆ r, cols (μ r) (K r)).IsTree ∧ ∑ r, (K r).card + 1 = Fintype.card Q ∧
      (Odd (Fintype.card Q) → ∃ κ : Q → Bool,
        (∀ r, ∀ q ∈ K r, κ q ≠ κ (μ r q)) ∧ κ q₀ = κ (μ 0 q₀)) ∧
      (K 1).card + 1 = g₁ ∧ (K 2).card + 1 = g₂ ∧
      (S.card + 1 = g₁ + g₂ ∧ (∀ q ∈ K 1, q ∈ S ∧ μ 1 q ∈ S) ∧ ∀ q ∈ K 2, q ∈ S ∧ μ 2 q ∈ S) ∧
      (∃ j, 0 < j ∧ (j = 1 ∨ g₁ < 8 ∧ j * g₁ ≤ m) ∧ LabelRoom g₁ (K 1) fun q =>
        (endsAt (μ 0) (insert q₀ (K 0)) q + endsAt (μ 0) (insert q₀ (K 0)) (μ 1 q)) / j) ∧
      ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ m) ∧ LabelRoom g₂ (K 2) fun q =>
        (endsAt (μ 0) (insert q₀ (K 0)) q + endsAt (μ 1) (K 1) q +
          (endsAt (μ 0) (insert q₀ (K 0)) (μ 2 q) + endsAt (μ 1) (K 1) (μ 2 q))) / j := by
  rcases hm with rfl | h8
  · exact exists_columns_six round move (by have := h6 rfl; omega) (by have := h6 rfl; omega) le hn
  · exact exists_columns round move h8 p1 p2 (by omega) (by omega) le (by omega) (by omega)

/-- Three classes in a row, away from a small set `X`. The classes of `X` that the one before does
not hold are in `E`. -/
theorem exists_three_apart {Q : Type*} [Fintype Q] [DecidableEq Q] (μ : Equiv.Perm Q)
    {X E : Finset Q} (enter : ∀ q ∈ X, μ.symm q ∈ X ∨ q ∈ E)
    (h : X.card + 2 * E.card < Fintype.card Q) : ∃ p, p ∉ X ∧ μ p ∉ X ∧ μ (μ p) ∉ X := by
  by_contra hh
  push Not at hh
  have sub : (Finset.univ : Finset Q) ⊆
      X ∪ (E.image μ.symm ∪ E.image fun p => μ.symm (μ.symm p)) := fun p _ => by
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases h1 : p ∈ X
    · exact Or.inl h1
    by_cases h2 : μ p ∈ X
    · exact Or.inr (Or.inl ⟨_, (enter _ h2).resolve_left (by simpa using h1), by simp⟩)
    · exact Or.inr (Or.inr ⟨_, (enter _ (hh p h1 h2)).resolve_left (by simpa using h2), by simp⟩)
  have h0 := Finset.card_le_card sub
  have h1 := Finset.card_union_le X (E.image μ.symm ∪ E.image fun p => μ.symm (μ.symm p))
  have h2 := Finset.card_union_le (E.image μ.symm) (E.image fun p => μ.symm (μ.symm p))
  have h3 := Finset.card_image_le (s := E) (f := μ.symm)
  have h4 := Finset.card_image_le (s := E) (f := fun p => μ.symm (μ.symm p))
  rw [Finset.card_univ] at h0
  omega

/-- The places of `S` that are not the end of a square of `K`. -/
theorem card_enter {Q : Type*} [DecidableEq Q] {μ : Equiv.Perm Q} {S K : Finset Q}
    (h : ∀ q ∈ K, q ∈ S ∧ μ q ∈ S) : (S \ K.image μ).card + K.card = S.card ∧
      ∀ q ∈ S, μ.symm q ∈ S ∨ q ∈ S \ K.image μ := by
  constructor
  · rw [← Finset.card_image_of_injective K μ.injective]
    exact Finset.card_sdiff_add_card_eq_card (Finset.image_subset_iff.2 fun q hq => (h q hq).2)
  · intro q hq
    by_cases k : q ∈ K.image μ
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 k
      exact Or.inl (by simpa using (h p hp).1)
    · exact Or.inr (Finset.mem_sdiff.2 ⟨hq, k⟩)

/-- **Three stacks**, each on three classes in a row, away from `S` and from each other. If the
first one is empty, its classes may be in `S`, and fewer classes are enough. -/
theorem exists_three_stacks {Q : Type*} [Fintype Q] [DecidableEq Q] {μ : Fin 3 → Equiv.Perm Q}
    {S K₁ K₂ : Finset Q} {empty : Prop} (S1 : ∀ q ∈ K₁, q ∈ S ∧ μ 1 q ∈ S)
    (S2 : ∀ q ∈ K₂, q ∈ S ∧ μ 2 q ∈ S)
    (h : 3 * S.card < Fintype.card Q ∧ 3 * S.card + 9 < Fintype.card Q + 2 * K₁.card ∧
        3 * S.card + 18 < Fintype.card Q + 2 * K₂.card ∨
      empty ∧ 18 < Fintype.card Q ∧ 3 * S.card < Fintype.card Q + 2 * K₁.card ∧
        3 * S.card + 9 < Fintype.card Q + 2 * K₂.card) :
    ∃ p0 p1 p2, (empty ∨ p0 ∉ S ∧ μ 0 p0 ∉ S ∧ μ 0 (μ 0 p0) ∉ S) ∧
      (p1 ∉ S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)} ∧ μ 1 p1 ∉ S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)} ∧
        μ 1 (μ 1 p1) ∉ S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)}) ∧
      (p2 ∉ S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)} ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)} ∧
        μ 2 p2 ∉ S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)} ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)} ∧
        μ 2 (μ 2 p2) ∉ S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)} ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)}) := by
  obtain ⟨e1, E1⟩ := card_enter S1
  obtain ⟨e2, E2⟩ := card_enter S2
  rcases h with ⟨h0, h1, h2⟩ | ⟨h, h0, h1, h2⟩
  swap
  · obtain ⟨p1, a1⟩ := exists_three_apart (μ 1) (X := S) (E := S \ K₁.image (μ 1)) E1 (by omega)
    have c1 : ({p1, μ 1 p1, μ 1 (μ 1 p1)} : Finset Q).card ≤ 3 := Finset.card_le_three
    have c2 := Finset.card_union_le S {p1, μ 1 p1, μ 1 (μ 1 p1)}
    have c3 := Finset.card_union_le (S \ K₂.image (μ 2)) {p1, μ 1 p1, μ 1 (μ 1 p1)}
    obtain ⟨p2, a2⟩ := exists_three_apart (μ 2) (X := S ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)})
      (E := S \ K₂.image (μ 2) ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)}) (fun q hq => by
        rcases Finset.mem_union.1 hq with h | h
        · exact (E2 q h).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
        · exact Or.inr (Finset.mem_union_right _ h)) (by omega)
    have c4 : ({p2, μ 2 p2, μ 2 (μ 2 p2)} : Finset Q).card ≤ 3 := Finset.card_le_three
    have c5 := Finset.card_union_le {p1, μ 1 p1, μ 1 (μ 1 p1)} {p2, μ 2 p2, μ 2 (μ 2 p2)}
    obtain ⟨p0, a0⟩ := exists_three_apart (μ 0)
      (X := {p1, μ 1 p1, μ 1 (μ 1 p1)} ∪ {p2, μ 2 p2, μ 2 (μ 2 p2)})
      (E := {p1, μ 1 p1, μ 1 (μ 1 p1)} ∪ {p2, μ 2 p2, μ 2 (μ 2 p2)})
      (fun q hq => Or.inr hq) (by omega)
    refine ⟨p0, p1, p2, Or.inl h, ?_, ?_⟩ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at a0 a1 a2 ⊢
    · obtain ⟨⟨⟨x1, x2, x3⟩, -⟩, ⟨⟨y1, y2, y3⟩, -⟩, ⟨z1, z2, z3⟩, -⟩ := a0
      exact ⟨⟨a1.1, Ne.symm x1, Ne.symm y1, Ne.symm z1⟩,
        ⟨a1.2.1, Ne.symm x2, Ne.symm y2, Ne.symm z2⟩,
        a1.2.2, Ne.symm x3, Ne.symm y3, Ne.symm z3⟩
    · obtain ⟨⟨-, x1, x2, x3⟩, ⟨-, y1, y2, y3⟩, -, z1, z2, z3⟩ := a0
      exact ⟨⟨⟨a2.1.1, Ne.symm x1, Ne.symm y1, Ne.symm z1⟩, a2.1.2⟩,
        ⟨⟨a2.2.1.1, Ne.symm x2, Ne.symm y2, Ne.symm z2⟩, a2.2.1.2⟩,
        ⟨a2.2.2.1, Ne.symm x3, Ne.symm y3, Ne.symm z3⟩, a2.2.2.2⟩
  obtain ⟨p0, a0⟩ := exists_three_apart (μ 0) (X := S) (E := S) (fun q hq => Or.inr hq) (by omega)
  let X₁ := S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)}
  have cX₁ : X₁.card ≤ S.card + 3 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_le_three _)
  have cE₁ := (Finset.card_union_le (S \ K₁.image (μ 1)) {p0, μ 0 p0, μ 0 (μ 0 p0)}).trans
    (Nat.add_le_add_left Finset.card_le_three _)
  obtain ⟨p1, a1⟩ := exists_three_apart (μ 1) (X := X₁)
    (E := S \ K₁.image (μ 1) ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)}) (fun q hq => by
      rcases Finset.mem_union.1 hq with h | h
      · exact (E1 q h).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
      · exact Or.inr (Finset.mem_union_right _ h)) (by omega)
  let X₂ := X₁ ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)}
  have cX₂ : X₂.card ≤ X₁.card + 3 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_le_three _)
  have cE₂ := (Finset.card_union_le (S \ K₂.image (μ 2)) {p0, μ 0 p0, μ 0 (μ 0 p0)}).trans
    (Nat.add_le_add_left Finset.card_le_three _)
  have cE₂' := (Finset.card_union_le (S \ K₂.image (μ 2) ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)})
    {p1, μ 1 p1, μ 1 (μ 1 p1)}).trans (Nat.add_le_add_left Finset.card_le_three _)
  obtain ⟨p2, a2⟩ := exists_three_apart (μ 2) (X := X₂)
    (E := S \ K₂.image (μ 2) ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)} ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)})
    (fun q hq => by
      rcases Finset.mem_union.1 hq with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact (E2 q h).imp
            (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
            (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Or.inr (Finset.mem_union_right _ h)) (by omega)
  exact ⟨p0, p1, p2, Or.inr a0, a1, a2⟩

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ}

/-- **Room for two stacks**: no bundle keeps more than `t` tours apart, there are `4 t + 9` classes
or more, and `2 t - 1` more than the order. Since `t` may be 9 whatever the order, 45 classes are
enough if that is 17 more than the order. -/
def TwoStacks (m d : ℕ) : Prop :=
  ∃ t ≤ 9, (∀ g, g ∣ m → labelsKept g ≤ t) ∧ 4 * t + 9 ≤ d ∧ m + 2 * t ≤ d + 1

theorem labelsKept_le_nine (g : ℕ) : labelsKept g ≤ 9 := by unfold labelsKept; omega

theorem TwoStacks.of_le (h : 45 ≤ d) (h' : m + 17 ≤ d) : TwoStacks m d :=
  ⟨9, le_rfl, fun g _ => labelsKept_le_nine g, by omega, by omega⟩

theorem TwoStacks.le (h : TwoStacks m d) : 4 * min m 8 + 9 ≤ d := by
  obtain ⟨t, -, h, h', -⟩ := h
  have := h m dvd_rfl
  unfold labelsKept at this
  omega

/-- **Three bundles modulo a step of order 6, 8 or more**, with at least 54 classes, or with room
for two stacks. -/
theorem isHamiltonDecomposableInto_of_bundles_many_classes [Finite A] {G : SimpleGraph A}
    (h8 : m = 6 ∨ 8 ≤ m) (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d)
    (hd : 54 ≤ d ∨ TwoStacks m d)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  obtain ⟨B, B9, hB, few, hd⟩ : ∃ B ≤ 9, (∀ g, g ∣ m → labelsKept g ≤ B) ∧
      (∀ x ≤ m, 54 ≤ d ∨ x + 2 * B ≤ d + 1) ∧ 4 * B + 9 ≤ d := by
    rcases hd with h | ⟨B, h1, h2, h3, h4⟩
    · exact ⟨9, le_rfl, fun g _ => labelsKept_le_nine g, fun _ _ => Or.inl h, by omega⟩
    · exact ⟨B, h1, h2, fun x hx => Or.inr (by omega), h3⟩
  have B6 : 6 ≤ B := by
    have := hB m dvd_rfl
    unfold labelsKept at this
    omega
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  have dvd' : ∀ r, Int.gcd (c r) m ∣ m := fun r => by
    exact_mod_cast Int.gcd_dvd_right (c r) (m : ℤ)
  obtain ⟨σ, e, g12, he, par⟩ := exists_first_bundle (G := fun r => Int.gcd (c r) m)
    (fun r => Nat.pos_of_dvd_of_pos (dvd' r) (by omega)) d
  obtain ⟨ν, μ, L, hν, H, hμ, move, round, nz, order⟩ :=
    exists_ways (by omega) (by omega) fun r => T (σ r)
  let g : Fin 3 → ℕ := fun r => Int.gcd (c (σ r)) m
  have dvd : ∀ r, g r ∣ m := fun r => dvd' (σ r)
  have pos : ∀ r, 0 < g r := fun r => Nat.pos_of_dvd_of_pos (dvd r) (by omega)
  have le : ∀ r, g r ≤ m := fun r => Nat.le_of_dvd (by omega) (dvd r)
  have ord : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y := (T 0).order
  have part : ∀ r, g r = m ∨ 2 * g r = m ∨ 3 * g r = m ∨ 4 * g r ≤ m := fun r => by
    obtain ⟨t, ht⟩ := dvd r
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t) with rfl | rfl | rfl | rfl | h
    · omega
    · omega
    · omega
    · omega
    · right; right; right
      calc 4 * g r = g r * 4 := mul_comm _ _
        _ ≤ g r * t := Nat.mul_le_mul_left _ h
        _ = m := ht.symm
  let t : Fin 3 → ℕ := fun r => labelsKept (g r)
  have ht : ∀ r, 0 < t r ∧ t r ≤ g r ∧ t r ≤ 9 ∧ (t r < 8 → t r = g r) := fun r => by
    have := pos r
    simp only [t, labelsKept]; omega
  have cN : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card, hN]
  have t5 : t 1 ≤ B := hB _ (dvd 1)
  have u5 : t 2 ≤ B := hB _ (dvd 2)
  obtain ⟨t1, t2, t3, t4⟩ := ht 1
  obtain ⟨u1, u2, u3, u4⟩ := ht 2
  -- the columns of the tree
  obtain ⟨K, q₀, S, n0, tree, sum, ring, c1, c2, ⟨cS, S1, S2⟩, ⟨j₁, j1, l1, r1⟩, j₂, j2, l2, r2⟩ :=
    exists_columns_of_many (m := m) (g₁ := t 1) (g₂ := t 2) round move h8 t1 u1
      (by omega) g12 (by omega) (fun h => by have := part 1; omega)
      (fun h => by have := part 2; omega)
      (fun h => by have := le 1; omega)
  have l1 : j₁ * g 1 ≤ m := by
    rcases l1 with rfl | ⟨h1, h⟩
    exacts [(one_mul _).trans_le (le 1), by rwa [t4 h1] at h]
  have l2 : j₂ * g 2 ≤ m := by
    rcases l2 with rfl | ⟨h1, h⟩
    exacts [(one_mul _).trans_le (le 2), by rwa [u4 h1] at h]
  rw [Fin.sum_univ_three, cN] at sum
  -- with one more, if it is needed
  let K₀ : Finset (A ⧸ AddSubgroup.zmultiples s) := if e = 0 then K 0 else insert q₀ (K 0)
  have sub0 : K 0 ⊆ K₀ := by
    simp only [K₀]; split_ifs
    exacts [subset_rfl, Finset.subset_insert _ _]
  have sub1 : K₀ ⊆ insert q₀ (K 0) := by
    simp only [K₀]; split_ifs
    exacts [Finset.subset_insert _ _, subset_rfl]
  have cK₀ : K₀.card = (K 0).card + e := by
    rcases he with rfl | ⟨rfl, -⟩
    · simp [K₀]
    · simp [K₀, Finset.card_insert_of_notMem n0]
  have ends : ∀ q, endsAt (μ 0) K₀ q ≤ endsAt (μ 0) (insert q₀ (K 0)) q := fun q => by
    unfold endsAt
    refine add_le_add ?_ ?_ <;> split_ifs with h1 h2 <;> first | omega | exact absurd (sub1 h1) h2
  -- three times three classes, away from the squares
  obtain ⟨p0, p1, p2, a0, a1, a2⟩ := exists_three_stacks (μ := μ) (S := S)
    (empty := g 0 ≤ K₀.card) S1 S2 (by have := few _ (le 0); omega)
  let X₁ := S ∪ {p0, μ 0 p0, μ 0 (μ 0 p0)}
  let X₂ := X₁ ∪ {p1, μ 1 p1, μ 1 (μ 1 p1)}
  have sX : S ⊆ X₂ := Finset.subset_union_left.trans Finset.subset_union_left
  -- the first bundle
  have gm : ∀ r, g r ≤ addOrderOf s := fun r => order ▸ le r
  obtain ⟨x₀, b0, k, hb0, lt0, k0, cl0, new0, near, one0⟩ :=
    exists_first_tower_near (H 0) (by omega)
    (gm 0) (hμ 0) (round 0) (move 0) (K := K₀)
    (R := {p1, μ 1 p1, μ 1 (μ 1 p1)} ∪ {p2, μ 2 p2, μ 2 (μ 2 p2)}) (by
      have h1 := Finset.card_union_le {p1, μ 1 p1, μ 1 (μ 1 p1)} {p2, μ 2 p2, μ 2 (μ 2 p2)}
      have h2 : ({p1, μ 1 p1, μ 1 (μ 1 p1)} : Finset _).card ≤ 3 := Finset.card_le_three
      have h3 : ({p2, μ 2 p2, μ 2 (μ 2 p2)} : Finset _).card ≤ 3 := Finset.card_le_three
      omega) (par _ (by simp only [t, g] at c1 c2 ⊢; omega)) p0
  let W₀ := places (ν 0) K₀ x₀
  have w0 := card_places_le (hμ 0) (K := K₀) fun q _ => cl0 q
  have two : ∀ r, ∀ q ∈ {p1, μ 1 p1, μ 1 (μ 1 p1)} ∪ ({p2, μ 2 p2, μ 2 (μ 2 p2)} : Finset _),
      ∃ l, ∀ a ∈ W₀, cls s a = q → L r a = l ∨ L r a = l + 1 := fun r q hq => by
    obtain ⟨y, hy⟩ := near q hq
    refine ⟨L r y, fun a h1 h2 => (hy a h1 h2).imp (fun e => by rw [e]) fun e => ?_⟩
    rw [e, (H r).add]
  -- the stacks of the two others
  obtain ⟨b1, δ₁, n₁, φ₁, T₁, hb1, lt1, cT1, cI1, d1, I1⟩ :=
    exists_tower_off (H 1) (gm 1) (p := p1) (hμ 1) fun q hq =>
      two 1 q (Finset.mem_union_left _ (by simpa using hq))
  obtain ⟨b2, δ₂, n₂, φ₂, T₂, hb2, lt2, cT2, cI2, d2, I2⟩ :=
    exists_tower_off (H 2) (gm 2) (p := p2) (hμ 2) fun q hq =>
      two 2 q (Finset.mem_union_right _ (by simpa using hq))
  -- their other squares
  have bd : ∀ r {q} (F : Finset A) {j w : ℕ}, 0 < j → j * g r ≤ m → F.card ≤ w →
      (blocked (L r) q F).card ≤ w / j := fun r q F j w j0 hj h =>
    (Nat.le_div_iff_mul_le j0).2 ((card_blocked_mul (H r) ord hj q F).trans h)
  obtain ⟨x₁, cl1, k1, in1⟩ := exists_pick_in (L := L 1) (F := spoiled (ν 1) (μ 1) W₀) (T := T₁)
    (fun q _ => bd 1 _ j1 l1 (card_spoiled_le w0 q)) (by
      rw [cT1]
      exact r1.mono fun q _ => Nat.div_le_div_right (add_le_add (ends _) (ends _)))
  let W₁ := W₀ ∪ places (ν 1) (K 1) x₁
  have w1 : ∀ p, (W₁.filter fun a => cls s a = p).card ≤
      endsAt (μ 0) K₀ p + endsAt (μ 1) (K 1) p := fun p => by
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (w0 p) (card_places_le (hμ 1) (fun q _ => cl1 q) p))
  obtain ⟨x₂, cl2, k2, in2⟩ := exists_pick_in (L := L 2) (F := spoiled (ν 2) (μ 2) W₁) (T := T₂)
    (fun q _ => bd 2 _ j2 l2 (card_spoiled_le w1 q)) (by
      rw [cT2]
      exact r2.mono fun q _ => Nat.div_le_div_right (add_le_add
        (Nat.add_le_add_right (ends _) _) (Nat.add_le_add_right (ends _) _)))
  -- all together
  let K' : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s) := ![K₀, K 1, K 2]
  let x : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A := ![x₀, x₁, x₂]
  let b : Fin 3 → A := ![b0, b1, b2]
  let δ : Fin 3 → ℕ := ![0, δ₁, δ₂]
  let n : Fin 3 → ℕ := ![k, n₁, n₂]
  let φ : Fin 3 → ℕ → Bool := ![fun _ => true, φ₁, φ₂]
  let I : Fin 3 → Finset ℕ := fun r => twoByTwo (δ r) (φ r) (n r)
  have hx : ∀ r q, cls s (x r q) = q := forall_fin_three.2 ⟨cl0, cl1, cl2⟩
  have cb0 : cls s (b 0) = p0 := hb0
  have cb1 : cls s (b 1) = p1 := hb1
  have cb2 : cls s (b 2) = p2 := hb2
  have xi : ∀ r, Function.Injective (x r) := fun r q q' e => by rw [← hx r q, e, hx]
  have s0 : s ≠ 0 := (T 0).step_ne (by omega)
  have far : ∀ r y, ∀ z : ℤ, ν r y ≠ y + z • s := fun r y z e =>
    move r (cls s y) (by rw [← hμ, e, cls_shift])
  let B : Fin 3 → Finset A := fun r => (K' r).image (x r)
  -- the stacks are in other classes
  have out1 : ∀ q ∈ K 1, q ≠ p1 ∧ q ≠ μ 1 p1 := fun q hq =>
    ⟨fun h => a1.1 (Finset.mem_union_left _ (h ▸ (S1 q hq).1)),
      fun h => a1.2.1 (Finset.mem_union_left _ (h ▸ (S1 q hq).1))⟩
  have out2 : ∀ q ∈ K 2, q ≠ p2 ∧ q ≠ μ 2 p2 := fun q hq =>
    ⟨fun h => a2.1 (sX (h ▸ (S2 q hq).1)),
      fun h => a2.2.1 (sX (h ▸ (S2 q hq).1))⟩
  -- one tour of each bundle
  have ones : ∀ r, ∀ h : ℕ → Bool, (∀ i ∈ I r, i + 1 ∈ I r → h i ≠ h (i + 1)) →
      Free s (B r ∪ tower s (b r) (ν r (b r)) (I r) h) ∧
        One (ν r) (sw s (B r ∪ tower s (b r) (ν r (b r)) (I r) h)) := by
    refine forall_fin_three.2 ⟨fun h alt => one0 h fun i hi =>
      alt i (mem_all.2 (Nat.lt_of_succ_lt hi)) (mem_all.2 hi), fun h alt => ?_, fun h alt => ?_⟩
    · exact (H 1).one_of_pick s0 (gm 1) (hμ 1) (move 1) cl1 k1 in1 c1 cT1 cI1 d1
        (fun i hi => ⟨(I1 i hi).1, (I1 i hi).2.1⟩) (by rw [hb1]; exact out1) alt
    · exact (H 2).one_of_pick s0 (gm 2) (hμ 2) (move 2) cl2 k2 in2 c2 cT2 cI2 d2
        (fun i hi => ⟨(I2 i hi).1, (I2 i hi).2.1⟩) (by rw [hb2]; exact out2) alt
  -- the squares in columns
  have ns : NoShared ν B := by
    have touch : ∀ r, ∀ a ∈ B r, ν r a ∉ B r := fun r a ha h => by
      obtain ⟨f, o⟩ := ones r (fun i => decide (Even i)) fun i _ _ => by
        rw [ne_eq, decide_eq_decide, Nat.even_add_one]; exact iff_not_self
      exact o.no_touch (H r).comm f (far r) (Finset.mem_union_left _ ha)
        (Finset.mem_union_left _ h)
    exact noShared_of_places hμ (fun r q _ => hx r q) touch k1.free k2.free
  have y1 : StepOne s ν B := by
    have sub' : ∀ r, K r ⊆ K' r := forall_fin_three.2 ⟨sub0, subset_rfl, subset_rfl⟩
    have base : StepOne s ν fun r => (K r).image (x r) :=
      stepOne_of_tree hμ hx tree (by rw [Fin.sum_univ_three, cN]; exact sum) fun r r' a ha b hb =>
        ns r r' a (Finset.image_subset_image (sub' r) ha) b
          (Finset.image_subset_image (sub' r') hb)
    rcases he with rfl | ⟨rfl, odd⟩
    · have : K' = K := by
        funext r; revert r; exact forall_fin_three.2 ⟨by simp [K', K₀], rfl, rfl⟩
      simp only [B, this]; exact base
    obtain ⟨κ, col, same⟩ := ring (cN ▸ odd)
    have eK : K' 0 = insert q₀ (K 0) := by simp [K', K₀]
    refine base.insert (κ := κ) (r₀ := 0) (a₀ := x 0 q₀)
      (fun r => Finset.image_subset_image (sub' r))
      (forall_fin_three.2 ⟨fun a ha => ?_, fun a ha => Or.inl ha, fun a ha => Or.inl ha⟩)
      (Finset.mem_image_of_mem _ (eK ▸ Finset.mem_insert_self _ _))
      (fun h => n0 ((xi 0).mem_finset_image.1 h)) (fun r a ha => ?_)
      (by rw [hμ, hx]; exact same) ns
    · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
      rw [eK] at h1
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Finset.mem_image_of_mem _ h1)
    · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
      rw [hμ, hx]; exact col r q h1
  -- the stacks are off these squares
  have offB : ∀ y, y ∉ W₀ → cls s y ∉ S → Off ν B y := by
    intro y hy hS r
    have : ∀ r, y ∉ places (ν r) (K' r) (x r) := by
      refine forall_fin_three.2 ⟨hy, fun h => ?_, fun h => ?_⟩ <;>
        rcases Finset.mem_union.1 h with h | h <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      · exact hS (by rw [hx]; exact (S1 q hq).1)
      · exact hS (by rw [hμ, hx]; exact (S1 q hq).2)
      · exact hS (by rw [hx]; exact (S2 q hq).1)
      · exact hS (by rw [hμ, hx]; exact (S2 q hq).2)
    refine ⟨fun h => this r (Finset.mem_union_left _ h), fun h => this r ?_⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, by simp [e]⟩)
  have off0 : ∀ i < 2 * k, ∀ y, L 0 y = L 0 b0 + i → y ∉ W₀ := by
    intro i hi y hy h
    rcases Finset.mem_union.1 h with h | h <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    · exact new0 i hi q hq hy
    · exact new0 i hi q hq (by rw [← (H 0).next]; exact hy)
  have site : ∀ r, Site s ν B r (b r) (ν r (b r)) (ν r (ν r (b r))) (I r) := by
    have three := fun r q => (round r).twice_ne (by omega) q
    have mk : ∀ r, (∀ i ∈ I r, i < addOrderOf s) → (∀ i ∈ I r, Off ν B (b r + i • s) ∧
        Off ν B (ν r (b r) + i • s) ∧ Off ν B (ν r (ν r (b r)) + i • s)) →
        Site s ν B r (b r) (ν r (b r)) (ν r (ν r (b r))) (I r) := fun r h1 h2 =>
      { comm := (H r).comm
        ab := rfl
        bc := rfl
        nab := by rw [hμ]; exact (move r _).symm
        nac := by rw [hμ, hμ]; exact (three r _).symm
        nbc := by rw [hμ r (ν r (b r))]; exact (move r _).symm
        lt := h1
        off := h2 }
    refine forall_fin_three.2 ⟨mk 0 (fun i hi => (mem_all.1 hi).trans lt0) fun i hi => ?_,
      mk 1 (fun i hi => (I1 i hi).1.trans_le (gm 1)) fun i hi => ?_,
      mk 2 (fun i hi => (I2 i hi).1.trans_le (gm 2)) fun i hi => ?_⟩
    · have hi := mem_all.1 hi
      have a0 := a0.resolve_left fun h => by
        have hi : i < 2 * k := hi
        rw [k0 h] at hi; omega
      refine ⟨offB _ (off0 i hi _ (by rw [(H 0).add_nsmul]; rfl)) ?_,
        offB _ (off0 i hi _ (by rw [(H 0).add_nsmul, (H 0).next]; rfl)) ?_,
        offB _ (off0 i hi _ (by rw [(H 0).add_nsmul, (H 0).next, (H 0).next]; rfl)) ?_⟩ <;>
        simp only [cls_height, hμ, b, Matrix.cons_val_zero, hb0]
      exacts [a0.1, a0.2.1, a0.2.2]
    · obtain ⟨-, -, i1, i2, i3⟩ := I1 i hi
      refine ⟨offB _ i1 ?_, offB _ i2 ?_, offB _ i3 ?_⟩ <;> simp only [cls_height, hμ] <;>
        rw [cb1] <;> intro h
      exacts [a1.1 (Finset.mem_union_left _ h), a1.2.1 (Finset.mem_union_left _ h),
        a1.2.2 (Finset.mem_union_left _ h)]
    · obtain ⟨-, -, i1, i2, i3⟩ := I2 i hi
      refine ⟨offB _ i1 ?_, offB _ i2 ?_, offB _ i3 ?_⟩ <;> simp only [cls_height, hμ] <;>
        rw [cb2] <;> intro h
      exacts [a2.1 (sX h), a2.2.1 (sX h), a2.2.2 (sX h)]
  obtain ⟨h, z, ns', alt⟩ := y1.exists_three_towers ns
    (forall_fin_three.2 ⟨lt0, lt1, lt2⟩) site (by
      have in1 : ∀ y, (y = b 0 ∨ y = ν 0 (b 0) ∨ y = ν 0 (ν 0 (b 0))) → cls s y ∈ X₁ := by
        rintro y (h | h | h) <;> refine Finset.mem_union_right _ ?_ <;>
          first | rw [h, hμ, hμ, cb0] | rw [h, hμ, cb0] | rw [h, cb0]
        all_goals simp
      have in2 : ∀ y, (y = b 1 ∨ y = ν 1 (b 1) ∨ y = ν 1 (ν 1 (b 1))) → cls s y ∈ X₂ := by
        rintro y (h | h | h) <;> refine Finset.mem_union_right _ ?_ <;>
          first | rw [h, hμ, hμ, cb1] | rw [h, hμ, cb1] | rw [h, cb1]
        all_goals simp
      have out1 : ∀ y, (y = b 1 ∨ y = ν 1 (b 1) ∨ y = ν 1 (ν 1 (b 1))) → cls s y ∉ X₁ := by
        rintro y (h | h | h) <;>
          first | rw [h, hμ, hμ, cb1] | rw [h, hμ, cb1] | rw [h, cb1]
        exacts [a1.1, a1.2.1, a1.2.2]
      have out2 : ∀ y, (y = b 2 ∨ y = ν 2 (b 2) ∨ y = ν 2 (ν 2 (b 2))) → cls s y ∉ X₂ := by
        rintro y (h | h | h) <;>
          first | rw [h, hμ, hμ, cb2] | rw [h, hμ, cb2] | rw [h, cb2]
        exacts [a2.1, a2.2.1, a2.2.2]
      intro r r' hr y y' hy hy' e
      rcases (by omega : r = 0 ∧ r' = 1 ∨ r = 0 ∧ r' = 2 ∨ r = 1 ∧ r' = 2) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact out1 y' hy' (e ▸ in1 y hy)
      · exact out2 y' hy' (e ▸ Finset.mem_union_left _ (in1 y hy))
      · exact out2 y' hy' (e ▸ in2 y hy))
  refine isHamiltonDecomposableInto_of_squares (p := fun r => p (σ r)) (c := fun r => c (σ r))
    (by omega) (by omega) (fun r => T (σ r)) (fun r r' h => dis _ _ (σ.injective.ne h))
    (fun v w => ?_) hν (fun r => (ones r _ (alt r)).1) ns' (fun r => (ones r _ (alt r)).2) z
  rw [hG, σ.surjective.exists]

/-- **Enough classes for three bundles**: `d` classes modulo a step of order `m`. Three times the
order less 2 is enough, but for the orders 3, 4 and 6; so is room for two stacks (`TwoStacks`); so
are 54 classes, whatever the order. -/
def EnoughClasses (m d : ℕ) : Prop :=
  m = 3 ∧ 7 ≤ d ∨ m = 4 ∧ 24 ≤ d ∨ (m = 5 ∨ m = 7 ∨ 8 ≤ m) ∧ 3 * m ≤ d + 2 ∨
    TwoStacks m d ∧ 5 ≤ m ∨ 54 ≤ d

theorem EnoughClasses.of_le (h : 54 ≤ d) : EnoughClasses m d :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- 45 classes, if there are 17 more than the order. -/
theorem EnoughClasses.of_add (three : 3 ≤ m) (h : 45 ≤ d) (h' : m + 17 ≤ d) :
    EnoughClasses m d := by
  rcases (by omega : m = 3 ∨ m = 4 ∨ 5 ≤ m) with e | e | e
  · exact Or.inl ⟨e, by omega⟩
  · exact Or.inr (Or.inl ⟨e, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨TwoStacks.of_le h h', e⟩)))

theorem EnoughClasses.le (h : EnoughClasses m d) : 7 ≤ d := by
  rcases h with h | h | h | ⟨h, -⟩ | h
  · omega
  · omega
  · omega
  · have := h.le; omega
  · omega

theorem EnoughClasses.thirteen_le (h : EnoughClasses m d) (four : 4 ≤ m) : 13 ≤ d := by
  rcases h with h | h | h | ⟨h, -⟩ | h
  · omega
  · omega
  · omega
  · have := h.le; omega
  · omega

/-- **Three bundles without a common edge**, for a step `s` of order 4 or more with enough classes:
together with `s` they give four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_bundles_enough [Finite A] {G : SimpleGraph A} (four : 4 ≤ m)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : EnoughClasses m d)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  have h13 := hd.thirteen_le four
  have many (h5 : m = 6 ∨ 8 ≤ m) (h : 54 ≤ d ∨ TwoStacks m d) :
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 :=
    isHamiltonDecomposableInto_of_bundles_many_classes h5 hN h T dis hG
  have key : m = 4 ∧ 24 ≤ d ∨ (m = 5 ∨ m = 7 ∨ 8 ≤ m) ∧ 3 * m ≤ d + 2 ∨
      (54 ≤ d ∨ TwoStacks m d) ∧ 5 ≤ m ∧ 4 * min m 8 + 9 ≤ d := by
    rcases hd with h | h | h | ⟨h, h5⟩ | h
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨Or.inr h, h5, h.le⟩)
    · rcases four.eq_or_lt with rfl | h5
      · omega
      · exact Or.inr (Or.inr ⟨Or.inl h, h5, by omega⟩)
  rcases Nat.lt_or_ge (d + 2) (3 * m) with h | h
  · rcases key with k | k | ⟨k, h5, k'⟩
    · omega
    · omega
    · exact many (by omega) k
  rcases (by omega : m = 4 ∨ m = 6 ∨ (m = 5 ∨ m = 7 ∨ 8 ≤ m)) with rfl | rfl | h5
  · exact isHamiltonDecomposableInto_of_four_bundles hN (by omega) T dis (Or.inl (by omega)) hG
  · rcases key with k | k | ⟨k, -⟩
    · omega
    · omega
    · exact many (Or.inl rfl) k
  rcases Nat.even_or_odd m with even | odd
  · have h8 : 8 ≤ m := by obtain ⟨k, hk⟩ := even; omega
    by_cases par : Even d ∨ ∃ r, Odd (Int.gcd (c r) (m : ℤ))
    · exact isHamiltonDecomposableInto_of_even_bundles even h8 hN h T par dis hG
    · rw [not_or, not_exists] at par
      exact isHamiltonDecomposableInto_of_even_tours h8 hN h (Nat.not_even_iff_odd.1 par.1) T
        (fun r => Nat.not_odd_iff_even.1 (par.2 r)) dis hG
  · exact isHamiltonDecomposableInto_of_odd_bundles odd (by omega) hN h T dis hG

/-- **A step of order 4 or more, with enough classes.** The six steps `L` are in six different
classes modulo `s`, none of them the class of 0. With `s` they generate the group. The graph splits
into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_enough_classes [Finite A] {L : Finset A} (six : L.card = 6)
    (neg : ∀ x ∈ L, -x ∈ L) (four : 4 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert s (L : Set A))) 4 := by
  obtain ⟨-, C, p, c, T, apart, hC, hG⟩ := exists_three_bundles six neg
    (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) zero sep gen
  refine isHamiltonDecomposableInto_of_bundles_enough four rfl index T (fun r r' hr => ?_) hG
  rw [disjoint_left]
  exact fun v w a b => apart r r' hr (hC r v w a) (hC r' v w b)

end LiftedTours
