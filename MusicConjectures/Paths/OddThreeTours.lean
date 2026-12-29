module

public import MusicConjectures.Paths.JoinTours
public import MusicConjectures.Paths.FourTours

/-!
# An odd number of layers when the steps up make three tours

As in `ThreeTours.lean`, each layer holds three Hamilton cycles and the steps up make three tours,
one for each class of the multiples of `s`. There the number of layers is even, and one gap is
filled alone. Here it is odd: the first two gaps are filled together, so that one tour is left, and
the others two at a time (`ManyTours.lean`).

* `Three.through_or_crossing`: one of two things happens. Either a cycle goes through the three
  classes in two edges in a row, and these two edges, one in each gap, join the three tours. Or
  each cycle has places where it comes from one class, stays inside a second one for some edges, and
  leaves for the third: it turns there (`Three.exists_turn`). A step that leaves the class gives an
  edge between any two classes, so the cycles do not all turn in the same class.
* `exists_state_of_crossing`: two cycles turn in the classes `x` and `x'`, and `z` is the third. In
  the first gap, take an edge of the second cycle inside `x'` and an edge of the first from `x` to
  `z`; in the second gap, an edge of the first inside `x` and an edge of the second from `x'` to
  `z`. The edges inside change nothing, since they are in two classes, and the two others join the
  three tours.
* The cycles that are left take two edges in a row, away from the six places used
  (`Strands.one_or_one`). This needs 19 places.
* **`isHamiltonDecomposableInto_of_layers_three_tours_odd`**: a step `a` whose multiples have index
  3, and six steps that generate a subgroup of odd index, not the whole group, with 19 elements or
  more. The graph splits into four Hamilton cycles.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

/-! ### Which edges to exchange -/

namespace Three

variable {T : Type u} {D : SimpleGraph T} {κ : T → Fin 3} {C : Fin 3 → SimpleGraph T}

/-- Two edges in a row of one cycle go through the three classes. -/
def Through (κ : T → Fin 3) (C : Fin 3 → SimpleGraph T) : Prop :=
  ∃ r a b c, (C r).Adj a b ∧ (C r).Adj b c ∧ κ a ≠ κ b ∧ κ b ≠ κ c ∧ κ a ≠ κ c

/-- An edge inside the class `x`, then an edge to the class `y`. -/
def Leaves (κ : T → Fin 3) (D : SimpleGraph T) (x y : Fin 3) : Prop :=
  ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ κ a = x ∧ κ b = x ∧ κ c = y

/-- The graph leaves the class `x`, after an edge inside, for each of the two others. -/
def Turns (κ : T → Fin 3) (D : SimpleGraph T) (x : Fin 3) : Prop := ∀ y, y ≠ x → Leaves κ D x y

/-- Two cycles leave two classes for the third one, each after an edge inside. -/
def Crossing (κ : T → Fin 3) (C : Fin 3 → SimpleGraph T) : Prop :=
  ∃ r r' : Fin 3, r ≠ r' ∧ ∃ x x' z, x ≠ x' ∧ z ≠ x ∧ z ≠ x' ∧ Leaves κ (C r) x z ∧
    Leaves κ (C r') x' z

/-- **A turn.** If a connected graph has an edge between two classes, and never goes through three
classes in two edges, then it turns in one of the two: otherwise it would not meet the third. -/
theorem exists_turn (conn : D.Connected) (surj : ∀ i, ∃ t, κ t = i)
    (no : ∀ a b c, D.Adj a b → D.Adj b c → κ a ≠ κ b → κ b ≠ κ c → κ a = κ c) {v w : T}
    (vw : D.Adj v w) (ne : κ v ≠ κ w) : ∃ x, (x = κ v ∨ x = κ w) ∧ Turns κ D x := by
  by_contra out
  push Not at out
  obtain ⟨z, z1, z2⟩ : ∃ i : Fin 3, i ≠ κ v ∧ i ≠ κ w :=
    (by decide : ∀ x y : Fin 3, ∃ i, i ≠ x ∧ i ≠ y) _ _
  have cases : ∀ i, i = κ v ∨ i = κ w ∨ i = z := by omega
  -- leaving a class of the two for the other and for the third is a turn
  have key : ∀ {x y}, x ≠ z → y ≠ z → x ≠ y → Leaves κ D x y → ¬ Leaves κ D x z := by
    intro x y hx hy xy h1 h2
    refine out x (by have := cases x; tauto) fun y' hy' => ?_
    obtain rfl | rfl : y' = y ∨ y' = z := by omega
    exacts [h1, h2]
  let R : T → T → Prop := fun a b => D.Adj a b ∧ κ a = κ b
  have hR : ∀ {a b}, Relation.ReflTransGen R a b → κ a = κ b := fun h => by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans h.2
  -- the places from which one gets, inside the class, to an edge between these two classes
  let P : T → Prop := fun t => ∃ a b, Relation.ReflTransGen R t a ∧ D.Adj a b ∧ κ a ≠ κ b ∧
    κ a ≠ z ∧ κ b ≠ z
  obtain ⟨t, ht⟩ := surj z
  obtain ⟨t, t', a, ⟨p, q, tp, pq, k, kp, kq⟩, h'⟩ := Four.exists_out (P := P)
    (conn.preconnected v t) ⟨v, w, .refl, vw, ne, z1.symm, z2.symm⟩
    (fun ⟨p, _, h, _, _, h1, _⟩ => h1 ((hR h).symm.trans ht))
  have kt := hR tp
  by_cases same : κ t = κ t'
  · exact h' ⟨p, q, .head ⟨a.symm, same.symm⟩ tp, pq, k, kp, kq⟩
  · by_cases hz : κ t' = z
    · rcases tp.cases_head with rfl | ⟨c, tc, -⟩
      · exact kq ((no q t t' pq.symm a k.symm same).trans hz)
      · rcases tp.cases_tail with e | ⟨c', -, c'p⟩
        · subst e
          exact kq ((no q p t' pq.symm a k.symm same).trans hz)
        · exact key kp kq k ⟨c', p, q, c'p.1, pq, c'p.2, rfl, rfl⟩
            ⟨c, t, t', tc.1.symm, a, tc.2.symm.trans kt, kt, hz⟩
    · exact h' ⟨t', t, .refl, a.symm, Ne.symm same, hz, kt ▸ kp⟩

/-- **One of the two is there**, if between any two classes there is an edge. -/
theorem through_or_crossing (conn : ∀ r, (C r).Connected) (surj : ∀ i, ∃ t, κ t = i)
    (outer : ∀ x, ∃ r v w, (C r).Adj v w ∧ κ v ≠ κ w ∧ κ v ≠ x ∧ κ w ≠ x) :
    Through κ C ∨ Crossing κ C := by
  by_contra no
  rw [not_or] at no
  obtain ⟨no, no'⟩ := no
  have turn := fun r {v w} (h : (C r).Adj v w) => exists_turn (conn r) surj
    (fun a b c h1 h2 k k' => by
    by_contra l
    exact no ⟨r, a, b, c, h1, h2, k, k', l⟩) h
  -- two cycles do not turn in different classes
  have same : ∀ {r r' x x'}, r ≠ r' → Turns κ (C r) x → Turns κ (C r') x' → x = x' := by
    intro r r' x x' hr h h'
    by_contra xx
    obtain ⟨z, z1, z2⟩ := (by decide : ∀ x y : Fin 3, ∃ i, i ≠ x ∧ i ≠ y) x x'
    exact no' ⟨r, r', hr, x, x', z, xx, z1, z2, h z z1, h' z z2⟩
  have each : ∀ r, ∃ x, Turns κ (C r) x := fun r => by
    obtain ⟨v, hv⟩ := surj 0
    obtain ⟨w, hw⟩ := surj 1
    obtain ⟨a, b, h, ha, hb⟩ := Four.exists_out (P := fun t => κ t = 0)
      ((conn r).preconnected v w) hv (by simp [hw])
    obtain ⟨x, -, hx⟩ := turn r h (fun k => hb (k ▸ ha))
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := each 0
  obtain ⟨r, v, w, h, k, k1, k2⟩ := outer x
  obtain ⟨y, hy, ty⟩ := turn r h k
  have xy : x ≠ y := by rintro rfl; rcases hy with hy | hy <;> tauto
  by_cases h0 : r = 0
  · subst h0
    obtain ⟨z, hz⟩ := each 1
    exact xy ((same (by decide) hx hz).trans (same (by decide) ty hz).symm)
  · exact xy (same (Ne.symm h0) hx ty)

end Three

/-! ### The first two gaps filled -/

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {C : Fin 3 → SimpleGraph T}

/-- One more cycle is exchanged in the first two gaps, away from the places `F` of the others. -/
theorem State.fill_pair [Fintype T] [DecidableEq T] {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (h1 : One (up m s) σ) (hm : 2 ≤ m) {r : Fin 3} (deg : ∀ v, ((C r).neighborSet v).encard = 2)
    (h0 : ∀ g, e r g = none) {F : Finset T}
    (hF : ∀ r' g p q, e r' g = some (p, q) → p ∈ F ∧ q ∈ F) (size : 3 * F.card < Fintype.card T) :
    ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧ (∀ r', r' ≠ r → e' r' = e r') ∧
      (∀ g, e' r g ≠ none ↔ g < 2) ∧ ∃ F' : Finset T, F'.card ≤ F.card + 3 ∧
        ∀ r' g p q, e' r' g = some (p, q) → p ∈ F' ∧ q ∈ F' := by
  obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc, -, -⟩ := exists_three deg F ∅ (by simpa using size)
  obtain ⟨u, w, huw, σ', S', h1'⟩ := S.pair_at h1 (g := 0) (by omega) (h0 _) (h0 _) hab hbc hac
    (fun x hx g' _ r' _ p q h => by
      have := hF r' g' p q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor <;> rintro rfl <;> rcases hx with rfl | rfl | rfl <;> tauto)
    (fun g' p q _ h => by rw [h0] at h; cases h) (by simp)
  refine ⟨_, σ', S', h1', fun r' k => ?_, fun g => ?_, F ∪ {a, b, c}, ?_, fun r' g p q h => ?_⟩
  · funext g
    simp [LayerStages.put, k]
  · by_cases k : g = 1
    · simp [LayerStages.put, k]
    · by_cases k' : g = 0
      · simp [LayerStages.put, k']
      · simp only [LayerStages.put, true_and, zero_add, k, k', reduceIte, h0]
        simp only [ne_eq, not_true_eq_false, false_iff]
        omega
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_three _)
  · have hu : u ∈ ({a, b, c} : Finset T) ∧ w ∈ ({a, b, c} : Finset T) := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_right _ hu.2⟩
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨Finset.mem_union_right _ hu.1, Finset.mem_union_right _ (by simp)⟩
      · have := hF r' g p q h
        exact ⟨Finset.mem_union_left _ this.1, Finset.mem_union_left _ this.2⟩

section state

variable {κ : T → Fin 3} (cls : ∀ t t', κ t = κ t' ↔ ∃ k : ℕ, t' = t + k • s)
include cls

/-- Three classes joined by two edges are one tour. -/
theorem one_of_join {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {g g' : ℕ}
    (hg : g ≤ m) (hg' : g' ≤ m) {p q p' q' : T} (pq : κ p ≠ κ q) (pq' : κ p' ≠ κ q')
    (z : ∃ z, z ≠ κ p ∧ z ≠ κ q ∧ (z = κ p' ∨ z = κ q'))
    (h : ∀ P, Inv (up m s) σ P → Inv (up m s) (fun a => (a.1, !a.2)) P ∧
      P (pt m g p, false) = P (pt m g q, false) ∧ P (pt m g' p', false) = P (pt m g' q', false)) :
    One (up m s) σ := by
  intro P hP
  obtain ⟨h0, h1, h2⟩ := h P hP
  obtain ⟨low, round⟩ := start_const h0
  rw [low g hg, low g hg] at h1
  rw [low g' hg', low g' hg'] at h2
  have same : ∀ t t', κ t = κ t' → P (pt m 0 t, false) = P (pt m 0 t', false) := fun t t' k => by
    obtain ⟨n, rfl⟩ := (cls _ _).1 k
    exact (round t n).symm
  have all : ∀ t, P (pt m 0 t, false) = P (pt m 0 p, false) := by
    obtain ⟨z, z1, z2, z3⟩ := z
    have three : ∀ i, i = κ p ∨ i = κ q ∨ i = z := by omega
    have hz : ∀ t, κ t = z → P (pt m 0 t, false) = P (pt m 0 p, false) := fun t ht => by
      rcases z3 with k | k
      · rw [same t p' (ht.trans k), h2]
        rcases three (κ q') with l | l | l
        · exact same _ _ l
        · rw [same _ _ l, h1]
        · exact absurd (k.symm.trans l.symm) pq'
      · rw [same t q' (ht.trans k), ← h2]
        rcases three (κ p') with l | l | l
        · exact same _ _ l
        · rw [same _ _ l, h1]
        · exact absurd (l.trans k) pq'
    intro t
    rcases three (κ t) with l | l | l
    · exact same _ _ l
    · rw [same _ _ l, h1]
    · exact hz t l
  have every : ∀ x, P x = P (pt m 0 p, false) := by
    rintro ⟨x, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt x
    rw [low g hg, all]
  exact fun x y => (every x).trans (every y).symm

/-- A class does not change along the steps up. -/
theorem class_const (i : Fin 3) (t : T) : decide (κ (t + s) = i) = decide (κ t = i) := by
  rw [(cls t (t + s)).2 ⟨1, by simp⟩]

/-- The first two gaps filled when one cycle goes through the three classes. -/
theorem exists_state_of_through [Fintype T] [DecidableEq T] (hm : 2 ≤ m)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (size : 19 ≤ Fintype.card T)
    (h : Three.Through κ C) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 2 := by
  obtain ⟨r, a, b, c, ab, bc, k1, k2, k3⟩ := h
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have x₁ : ∀ r', r' ≠ r → ∀ p' q', (none : Option (T × T)) = some (p', q') →
    a ≠ p' ∧ a ≠ q' ∧ b ≠ p' ∧ b ≠ q' := by simp
  have S₁ := S₀.put_of (r := r) (g := 0) rfl x₁ (Nat.zero_le _) ab (by simp) (by simp)
  have y₂ : LayerStages.put (fun _ _ => none) r 0 a b r 1 = none := by simp [LayerStages.put]
  have x₂ : ∀ r', r' ≠ r → ∀ p' q', LayerStages.put (fun _ _ => none) r 0 a b r' 1 =
      some (p', q') → b ≠ p' ∧ b ≠ q' ∧ c ≠ p' ∧ c ≠ q' := by simp [LayerStages.put]
  have S₂ := S₁.put_of (r := r) (g := 1) y₂ x₂ (by omega) bc (by simp) (fun g' p q _ h => by
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · intro h
      rw [Sym2.eq_swap, Sym2.congr_left] at h
      exact k3 (by rw [h])
    · cases h)
  have one := one_of_join cls (m := m) (g := 0) (g' := 1) (σ := _) (by omega) (by omega) k1 k2
    ⟨κ c, k3.symm, k2.symm, Or.inr rfl⟩ fun P hP => by
      obtain ⟨hP, e2⟩ := S₁.merge_edge y₂ x₂ (by omega) (f := fun t => decide (κ t = κ c))
        (class_const cls _) (fun r' g' p q h => by
          rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
          · simp [k2, k3]
          · cases h) (by simp [k2]) hP
      obtain ⟨hP, e1⟩ := S₀.merge_edge (r := r) rfl x₁ (Nat.zero_le _)
        (f := fun t => decide (κ t = κ a)) (class_const cls _) (by simp) (by simp [k1.symm]) hP
      exact ⟨hP, e1, e2⟩
  obtain ⟨r', r'', h1, h2, h3, all⟩ := (by decide : ∀ r : Fin 3, ∃ r' r'' : Fin 3, r' ≠ r ∧
    r'' ≠ r ∧ r'' ≠ r' ∧ ∀ i, i = r ∨ i = r' ∨ i = r'') r
  have card := Finset.card_le_three (a := a) (b := b) (c := c)
  obtain ⟨e₃, σ₃, S₃, o₃, z₃, f₃, F, cF, hF⟩ := S₂.fill_pair one hm (deg r')
    (fun g => by simp [LayerStages.put, h1]) (F := {a, b, c}) (fun i g p q h => by
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · simp
      · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · cases h) (by omega)
  obtain ⟨e₄, σ₄, S₄, o₄, z₄, f₄, -⟩ := S₃.fill_pair o₃ hm (deg r'')
    (fun g => by rw [z₃ _ h3]; simp [LayerStages.put, h2]) hF (by omega)
  refine ⟨e₄, σ₄, S₄, o₄, fun i g => ?_⟩
  rcases all i with rfl | rfl | rfl
  · rw [z₄ _ h2.symm, z₃ _ h1.symm]
    by_cases k : g = 1
    · simp [LayerStages.put, k]
    · by_cases k' : g = 0
      · simp [LayerStages.put, k']
      · simp only [LayerStages.put, true_and, k, k', reduceIte, ne_eq, not_true_eq_false, false_iff]
        omega
  · rw [z₄ _ h3.symm, f₃]
  · exact f₄ g

/-- The first two gaps filled with four edges of two cycles, two inside classes and two between
classes. The third cycle takes a path away from the six places. -/
theorem exists_state_of_crossing [Fintype T] [DecidableEq T] (hm : 2 ≤ m)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (size : 19 ≤ Fintype.card T)
    (h : Three.Crossing κ C) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 2 := by
  obtain ⟨r, r', hr, x, x', z, xx, zx, zx', ⟨u', p, q, uw', pq, h1, h2, h3⟩,
    ⟨u, p', q', uw, pq', h4, h5, h6⟩⟩ := h
  have ne : ∀ {a b}, κ a ≠ κ b → a ≠ b := fun h k => h (k ▸ rfl)
  have k1 : κ u = κ p' := h4.trans h5.symm
  have k1' : κ u' = κ p := h1.trans h2.symm
  have kk : κ u ≠ κ u' := by rw [h4, h1]; exact xx.symm
  have k2 : κ p ≠ κ q := by rw [h2, h3]; exact zx.symm
  have k2' : κ p' ≠ κ q' := by rw [h5, h6]; exact zx'.symm
  have d : p ≠ u ∧ p ≠ p' ∧ q ≠ u ∧ q ≠ p' := by
    refine ⟨ne ?_, ne ?_, ne ?_, ne ?_⟩ <;> simp only [h2, h3, h4, h5] <;> assumption
  have d' : p' ≠ u' ∧ p' ≠ p ∧ q' ≠ u' ∧ q' ≠ p := by
    refine ⟨ne ?_, ne ?_, ne ?_, ne ?_⟩ <;> simp only [h1, h2, h5, h6] <;>
      first | assumption | exact xx.symm
  have z : ∃ z, z ≠ κ p ∧ z ≠ κ q ∧ (z = κ p' ∨ z = κ q') :=
    ⟨κ p', by rw [h5, h2]; exact xx.symm, by rw [h5, h3]; exact zx'.symm, Or.inl rfl⟩
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  -- the edge inside, first gap
  have x₁ : ∀ i, i ≠ r' → ∀ a b, (none : Option (T × T)) = some (a, b) →
    u ≠ a ∧ u ≠ b ∧ p' ≠ a ∧ p' ≠ b := by simp
  have S₁ := S₀.put_of (r := r') (g := 0) rfl x₁ (Nat.zero_le _) uw (by simp) (by simp)
  -- the edge inside, second gap
  have y₂ : LayerStages.put (fun _ _ => none) r' 0 u p' r 1 = none := by simp [LayerStages.put]
  have x₂ : ∀ i, i ≠ r → ∀ a b, LayerStages.put (fun _ _ => none) r' 0 u p' i 1 =
      some (a, b) → u' ≠ a ∧ u' ≠ b ∧ p ≠ a ∧ p ≠ b := by simp [LayerStages.put]
  have S₂ := S₁.put_of (r := r) (g := 1) y₂ x₂ (by omega) uw' (by simp) (fun g' a b _ h => by
    simp [LayerStages.put, hr] at h)
  -- the edge between classes, first gap
  set e₂ := LayerStages.put (LayerStages.put (fun _ _ => none) r' 0 u p') r 1 u' p with he₂
  have y₃ : e₂ r 0 = none := by simp [he₂, LayerStages.put, hr]
  have x₃ : ∀ i, i ≠ r → ∀ a b, e₂ i 0 = some (a, b) →
      p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b := fun i hi a b h => by
    rcases put_eq h with ⟨-, h, -⟩ | ⟨-, h⟩
    · omega
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact d
      · cases h
  have S₃ := S₂.put_of (r := r) (g := 0) y₃ x₃ (Nat.zero_le _) pq (by simp) (fun g' a b _ h => by
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨-, l⟩ | ⟨-, l⟩
      exacts [k2 (by rw [l]), k2 (by rw [l, k1'])]
    · simp [LayerStages.put, hr] at h)
  -- the edge between classes, second gap
  set e₃ := LayerStages.put e₂ r 0 p q with he₃
  have y₄ : e₃ r' 1 = none := by simp [he₃, he₂, LayerStages.put, hr.symm]
  have x₄ : ∀ i, i ≠ r' → ∀ a b, e₃ i 1 = some (a, b) →
      p' ≠ a ∧ p' ≠ b ∧ q' ≠ a ∧ q' ≠ b := fun i hi a b h => by
    rcases put_eq h with ⟨-, h, -⟩ | ⟨-, h⟩
    · omega
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact d'
      · simp [LayerStages.put, hi] at h
  have S₄ := S₃.put_of (r := r') (g := 1) y₄ x₄ (by omega) pq' (by simp) (fun g' a b _ h => by
    rcases put_eq h with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h.symm hr
    · rcases put_eq h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h.symm hr
      · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · intro h
          rcases Sym2.eq_iff.1 h with ⟨-, l⟩ | ⟨-, l⟩
          exacts [k2' (by rw [l]), k2' (by rw [l, k1])]
        · cases h)
  have ends₂ : ∀ i g a b, e₂ i g = some (a, b) → κ a = κ b := fun i g a b h => by
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · exact k1'
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact k1
      · cases h
  have one := one_of_join cls (m := m) (g := 0) (g' := 1) (σ := _) (by omega) (by omega) k2 k2' z
    fun P hP => by
      obtain ⟨z, z1, z2, z3⟩ := z
      obtain ⟨hP, e4⟩ := S₃.merge_edge y₄ x₄ (by omega) (f := fun t => decide (κ t = z))
        (class_const cls _) (fun i g a b h => by
          rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
          · simp [z1.symm, z2.symm]
          · rw [ends₂ i g a b h]) (by
          rcases z3 with rfl | rfl
          · simp [k2'.symm]
          · simp [k2']) hP
      obtain ⟨hP, e3⟩ := S₂.merge_edge y₃ x₃ (by omega) (f := fun t => decide (κ t = κ p))
        (class_const cls _) (fun i g a b h => by rw [ends₂ i g a b h]) (by simp [k2.symm]) hP
      have hP := S₁.inner_edge y₂ x₂ (by omega) uw'.ne ((cls _ _).1 k1') (fun i g a b h k => by
        have hk := (cls u' _).2 ⟨k, rfl⟩
        rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · exact ⟨fun l => kk (l ▸ hk).symm, fun l => kk (k1.trans (l ▸ hk).symm)⟩
        · cases h) hP
      have hP := S₀.inner_edge (r := r') rfl x₁ (by omega) uw.ne ((cls _ _).1 k1) (by simp) hP
      exact ⟨hP, e3, e4⟩
  obtain ⟨r'', h1, h2, all⟩ := (by decide : ∀ r r' : Fin 3, r ≠ r' → ∃ r'' : Fin 3, r'' ≠ r ∧
    r'' ≠ r' ∧ ∀ i, i = r ∨ i = r' ∨ i = r'') r r' hr
  obtain ⟨e₅, σ₅, S₅, o₅, z₅, f₅, -⟩ := S₄.fill_pair one hm (deg r'')
    (fun g => by simp [he₃, he₂, LayerStages.put, h1, h2]) (F := {u, p', q', u', p, q})
    (fun i g a b h => by
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · simp
      · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
          · simp
          · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
            · simp
            · cases h) (by
      have : ({u, p', q', u', p, q} : Finset T).card ≤ 6 := Finset.card_le_six
      omega)
  refine ⟨e₅, σ₅, S₅, o₅, fun i g => ?_⟩
  rcases all i with rfl | rfl | rfl
  · rw [z₅ _ h1.symm]
    by_cases k : g = 1
    · simp [he₃, he₂, LayerStages.put, k, hr]
    · by_cases k' : g = 0
      · simp [he₃, LayerStages.put, k', hr]
      · simp only [he₃, he₂, LayerStages.put, k, k', and_false, reduceIte, ne_eq,
          not_true_eq_false, false_iff]
        omega
  · rw [z₅ _ h2.symm]
    by_cases k : g = 1
    · simp [LayerStages.put, k]
    · by_cases k' : g = 0
      · simp [he₃, he₂, LayerStages.put, k', hr.symm]
      · simp only [he₃, he₂, LayerStages.put, k, k', and_false, reduceIte, ne_eq,
          not_true_eq_false, false_iff]
        omega
  · exact f₅ g

end state

/-- **The first two gaps filled** when the multiples of `s` have index 3 and there are 19 places or
more: `D` is the set of steps. -/
theorem exists_state_of_index_three_odd [Finite T] [DecidableEq T]
    (three : (AddSubgroup.zmultiples s).index = 3) (size : 19 ≤ Nat.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected) {D : Set T}
    (gen : AddSubgroup.closure D = ⊤) (edge : ∀ d ∈ D, ∀ t, ∃ r, (C r).Adj t (t + d))
    (hm : 2 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 2 := by
  classical
  have := Fintype.ofFinite T
  -- one of the steps leaves the multiples of `s`
  obtain ⟨d, dD, hd⟩ : ∃ d ∈ D, d ∉ AddSubgroup.zmultiples s := by
    by_contra no
    push Not at no
    have : AddSubgroup.zmultiples s = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      exact no
    rw [this, AddSubgroup.index_top] at three
    omega
  obtain ⟨h3, -⟩ := classes_of_index_three three hd
  set S := AddSubgroup.zmultiples s with hS
  have h2 : d + d ∉ S := fun h => hd (by simpa using S.sub_mem h3 h)
  -- the three classes
  let num : T ⧸ S ≃ Fin 3 := Finite.equivFinOfCardEq three
  let κ : T → Fin 3 := fun t => num t
  have cls₀ : ∀ t t', κ t = κ t' ↔ t' - t ∈ S := fun t t' => by
    rw [sub_eq_neg_add]
    exact num.injective.eq_iff.trans QuotientAddGroup.eq
  have cls : ∀ t t', κ t = κ t' ↔ ∃ k : ℕ, t' = t + k • s := fun t t' => by
    rw [cls₀, hS, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    exact exists_congr fun k => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have surj : ∀ i, ∃ t, κ t = i := fun i => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (num.symm i)
    exact ⟨t, by simp [κ, ht]⟩
  have key := Three.through_or_crossing (κ := κ) conn surj fun x => by
    obtain ⟨t, rfl⟩ := surj x
    obtain ⟨r, h⟩ := edge d dD (t + d)
    refine ⟨r, t + d, t + d + d, h, ?_, ?_, ?_⟩ <;> rw [ne_eq, cls₀]
    · simpa using hd
    · rw [show t - (t + d) = -d by abel, neg_mem_iff]
      exact hd
    · rw [show t - (t + d + d) = -(d + d) by abel, neg_mem_iff]
      exact h2
  rw [Nat.card_eq_fintype_card] at size
  rcases key with h | h
  · exact exists_state_of_through cls hm deg size h
  · exact exists_state_of_crossing cls hm deg size h

/-- **An odd number of layers with three cycles, and a step that makes three tours**: see the head
of the file. -/
theorem isHamiltonDecomposableInto_of_layers_three_tours_odd {A : Type u} [AddCommGroup A]
    [Finite A] {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (ha : (AddSubgroup.zmultiples a).index = 3) (odd : Odd H.index) (one : H.index ≠ 1)
    (hN : 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  obtain ⟨k, hk⟩ := odd
  refine isHamiltonDecomposableInto_of_layers_tours_gaps (k := 2) h0 hH hg (by omega) (by omega)
    (by omega) ⟨k - 1, by omega⟩ (Or.inr (by omega))
    (fun s _ index C deg conn _ edge m hm => ?_) three
  rw [ha] at index
  exact exists_state_of_index_three_odd index hN deg conn (closure_preimage hH) edge hm

end LayerStages
