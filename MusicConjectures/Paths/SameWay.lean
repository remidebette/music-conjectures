module

public import MusicConjectures.Paths.EdgeColours

/-!
# A trade that keeps a tour whole

Two colours of a finite graph trade the edges of a square (`EdgeColours.lean`). When the two edges
of a colour are on two tours, the trade joins them (`Square.merge`). Here they are on the same tour,
and the tour runs along both in the same way: from `x` to `y` and from `z` to `w`. After the trade
the colour is still one tour. So the trade can be used for the other colour alone.

* **`Square.keep`**: the colour stays one tour. The tour is read by a function `σ`, from each point
  to the next.
* `next`: such a function for the graph `switched a b S` (`ColourSwitch.lean`), when a subgroup `K`
  with two classes holds `a` and not `b`. An edge of step `a` goes forward in `K` and backward in
  the other class.
* **`keep_switched`**: so a trade on two edges of step `a` whose places differ by an element of `K`
  keeps that graph one tour.
-/

@[expose] public section

namespace EdgeColours

open SimpleGraph

variable {V ι : Type*} {G : SimpleGraph V} {κ : Sym2 V → ι} {p q : ι} {x y z w : V}

/-- A function that goes along the edges of a colour and never turns back is injective. -/
theorem injective_of_adj {X : SimpleGraph V} {σ : V → V} (deg : ∀ v, (X.neighborSet v).encard = 2)
    (adj : ∀ v, X.Adj v (σ v)) (two : ∀ v, σ (σ v) ≠ v) : σ.Injective := by
  intro v u h
  by_contra ne
  have e : ({v, u} : Set V) = X.neighborSet (σ v) := by
    refine Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) ?_ ?_
    · rintro t (rfl | rfl)
      · exact (adj _).symm
      · rw [mem_neighborSet, h]; exact (adj _).symm
    · rw [deg, Set.encard_pair ne]
  have m : σ (σ v) ∈ ({v, u} : Set V) := e ▸ adj (σ v)
  rcases m with m | m
  · exact two _ m
  · exact two u (by rw [← h]; exact m)

/-- **A trade along the tour.** The colour `p` is one tour, `σ` goes from each point to the next,
from `x` to `y` and from `z` to `w`. The colour is still one tour after the trade. -/
theorem Square.keep [Finite V] [DecidableEq V] (S : Square G κ p q x y z w) (hpq : p ≠ q)
    (f : Fair G κ) (one : One G κ p) {σ : V → V}
    (adj : ∀ v u, (part G κ p).Adj v u ↔ u = σ v ∨ v = σ u) (two : ∀ v, σ (σ v) ≠ v)
    (hx : σ x = y) (hz : σ z = w) : One G (trade κ p q x y z w) p := by
  intro β hβ
  have inj := injective_of_adj (f p) (fun v => (adj _ _).2 (Or.inl rfl)) two
  have xz : β x = β z := hβ _ _ ((S.part_trade hpq).2 (Or.inr (Or.inl rfl)))
  have step : ∀ v, v ≠ x → v ≠ z → β v = β (σ v) := fun v h1 h2 => by
    refine hβ _ _ ((S.part_trade hpq).2 (Or.inl ⟨(adj _ _).2 (Or.inl rfl), ?_, ?_⟩)) <;>
      rw [Ne, Sym2.eq_iff]
    · rintro (⟨h, -⟩ | ⟨h, h'⟩)
      · exact h1 h
      · exact two x (by rw [hx, ← h, h'])
    · rintro (⟨h, -⟩ | ⟨h, h'⟩)
      · exact h2 h
      · exact two z (by rw [hz, ← h, h'])
  -- the points that do not have the value of `x`
  let N : Set V := {v | β v ≠ β x}
  have maps : σ '' N ⊆ N := by
    rintro _ ⟨v, hv, rfl⟩
    have hv : β v ≠ β x := hv
    show β (σ v) ≠ β x
    rwa [← step v (fun h => hv (by rw [h])) fun h => hv (by rw [h, xz])]
  have same : σ '' N = N := Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) maps
    (by rw [inj.encard_image])
  have mem : ∀ v, v ∈ N ↔ σ v ∈ N := fun v => by
    conv_rhs => rw [← same]
    exact inj.mem_set_image.symm
  classical
  have all : ∀ v, decide (v ∈ N) = decide (x ∈ N) := fun v => by
    refine one (fun v => decide (v ∈ N)) (fun v u h => decide_eq_decide.2 ?_) v x
    rcases (adj _ _).1 h with rfl | rfl
    exacts [mem v, (mem u).symm]
  have key : ∀ v, β v = β x := fun v => by
    have := decide_eq_decide.1 (all v)
    simpa [N] using this
  exact fun v u => (key v).trans (key u).symm

end EdgeColours

namespace ColourSwitch

open SimpleGraph EdgeColours

variable {A : Type*} [AddCommGroup A] {a b x t : A} {S : Set A} {K : AddSubgroup A}

open Classical in
/-- The next point of the graph `switched a b S`: forward along the step `a` in `K`, and backward
in the other class. -/
noncomputable def next (K : AddSubgroup A) (a b : A) (S : Set A) (v : A) : A :=
  if v ∈ K then if v ∈ S then v + b else if v - b ∈ S then v - b else v + a
  else if v - a ∈ S then v + b else if v - a - b ∈ S then v - b else v - a

theorem next_adj (st : Steps a b) (vS : Valid a b S) (hK : K.index = 2) (ha : a ∈ K) (hb : b ∉ K)
    (v u : A) : (switched a b S).Adj v u ↔ u = next K a b S v ∨ v = next K a b S u := by
  have ka : ∀ v, v + a ∈ K ↔ v ∈ K := fun v => K.add_mem_cancel_right ha
  have kb : ∀ v, v + b ∈ K ↔ v ∉ K := fun v => by
    rw [AddSubgroup.add_mem_iff_of_index_two hK]; tauto
  -- each edge, from its end of lower index
  have left : ∀ v, v ∉ S → v - b ∉ S → v + a = next K a b S v ∨ v = next K a b S (v + a) := by
    intro v h1 h2
    by_cases hv : v ∈ K
    · exact Or.inl (by simp [next, hv, h1, h2])
    · exact Or.inr (by simp [next, ka, hv, h1, h2])
  have right : ∀ v, v ∈ S ∨ v - a ∈ S → v + b = next K a b S v ∨ v = next K a b S (v + b) := by
    intro v h
    by_cases hv : v ∈ K <;> rcases h with h | h
    · exact Or.inl (by simp [next, hv, h])
    · refine Or.inr ?_
      have h1 : v + b - a ∉ S := by rw [← sub_add_eq_add_sub]; exact (vS _ h).2
      have h2 : v + b - a - b ∈ S := by rwa [show v + b - a - b = v - a by abel]
      simp [next, kb, hv, h1, h2]
    · refine Or.inr ?_
      simp [next, kb, hv, (vS _ h).2, h]
    · exact Or.inl (by simp [next, hv, h])
  have there : ∀ v, (switched a b S).Adj v (next K a b S v) := by
    intro v
    rw [switched_adj st]
    unfold next
    split_ifs with h1 h2 h3 h4 h5
    · exact Or.inr (Or.inl ⟨rfl, Or.inl h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h3⟩))
    · exact Or.inl ⟨rfl, h2, h3⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr h4⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by rwa [sub_right_comm])⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h4, h5⟩))
  constructor
  · intro h
    rcases (switched_adj st).1 h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
    · exact left v h1 h2
    · exact right v h1
    · simpa using (left _ h1 h2).symm
    · simpa using (right _ h1).symm
  · rintro (rfl | rfl)
    exacts [there v, (there u).symm]

theorem next_next (st : Steps a b) (vS : Valid a b S) (hK : K.index = 2) (ha : a ∈ K) (hb : b ∉ K)
    (v : A) : next K a b S (next K a b S v) ≠ v := by
  have ka : ∀ v, v + a ∈ K ↔ v ∈ K := fun v => K.add_mem_cancel_right ha
  have kb : ∀ v, v + b ∈ K ↔ v ∉ K := fun v => by
    rw [AddSubgroup.add_mem_iff_of_index_two hK]; tauto
  have ka' : ∀ v, v - a ∈ K ↔ v ∈ K := fun v => by rw [← ka, sub_add_cancel]
  have kb' : ∀ v, v - b ∈ K ↔ v ∉ K := fun v => by
    have := kb (v - b); rw [sub_add_cancel] at this; tauto
  have a0 := st.left_ne
  have b0 := st.symm.left_ne
  have n1 : ∀ v : A, v + a + a ≠ v := fun v => by rw [add_assoc]; simpa using st.left
  have n2 : ∀ v : A, v + b + b ≠ v := fun v => by rw [add_assoc]; simpa using st.right
  have n3 : ∀ v : A, v - a - a ≠ v := fun v => by rw [sub_sub]; simpa using st.left
  have n4 : ∀ v : A, v - b - b ≠ v := fun v => by rw [sub_sub]; simpa using st.right
  have n5 : ∀ v : A, v + a + b ≠ v := fun v => by rw [add_assoc]; simpa using st.ne_neg
  have n6 : ∀ v : A, v - a - b ≠ v := fun v => by rw [sub_sub]; simpa using st.ne_neg
  have n7 : ∀ v : A, v + a - b ≠ v := fun v => by
    rw [add_sub_assoc]; simpa [sub_eq_zero] using st.ne
  have n8 : ∀ v : A, v - a + b ≠ v := fun v h => st.ne (by
    have : b - a = 0 := by rw [← sub_eq_zero] at h; rw [← h]; abel
    exact (sub_eq_zero.1 this).symm)
  have e1 : ∀ v : A, v + b - a = v - a + b := fun v => by abel
  have e2 : ∀ v : A, v + b - a - b = v - a := fun v => by abel
  have e3 : ∀ v : A, v - b - a = v - a - b := fun v => by abel
  have e4 : ∀ v : A, v - b + a = v + a - b := fun v => by abel
  have e5 : ∀ v : A, v + b + a = v + a + b := fun v => by abel
  by_cases hv : v ∈ K
  · by_cases h1 : v ∈ S
    · have h2 : v - a ∉ S := fun h => (vS _ h).1 (by simpa using h1)
      have h3 : v + b - a ∉ S ∨ v + b - a ∈ S := (em _).symm
      have : next K a b S v = v + b := by simp [next, hv, h1]
      rw [this]
      rcases h3 with h3 | h3 <;> simp only [next, kb, hv, not_true, ite_false, h3, ite_true, e2, h2]
      · rw [e1]; exact n8 v
      · exact n2 v
    · by_cases h2 : v - b ∈ S
      · have : next K a b S v = v - b := by simp [next, hv, h1, h2]
        have h3 : v - b - a ∉ S := fun h => (vS _ h).1 (by simpa using h2)
        rw [this]
        simp only [next, kb', hv, not_true, ite_false, h3]
        split_ifs
        · exact n4 v
        · rw [e3]; exact n6 v
      · have : next K a b S v = v + a := by simp [next, hv, h1, h2]
        rw [this]
        simp only [next, ka, hv, ite_true]
        split_ifs
        exacts [n5 v, n7 v, n1 v]
  · by_cases h1 : v - a ∈ S
    · have : next K a b S v = v + b := by simp [next, hv, h1]
      have h2 : v ∉ S := by simpa using (vS _ h1).1
      rw [this]
      simp only [next, kb, hv, not_false_eq_true, ite_true, add_sub_cancel_right, h2, ite_false]
      split_ifs
      · exact n2 v
      · rw [e5]; exact n5 v
    · by_cases h2 : v - a - b ∈ S
      · have : next K a b S v = v - b := by simp [next, hv, h1, h2]
        have h3 : v - b ∉ S := by
          have := (vS _ h2).1
          rwa [show v - a - b + a = v - b by abel] at this
        rw [this]
        simp only [next, kb', hv, not_false_eq_true, ite_true, h3, ite_false]
        split_ifs
        · exact n4 v
        · rw [e4]; exact n7 v
      · have : next K a b S v = v - a := by simp [next, hv, h1, h2]
        rw [this]
        simp only [next, ka', hv, ite_false]
        split_ifs
        exacts [n8 v, n6 v, n3 v]

/-- **A trade that keeps the switched graph whole.** The colour `p` is the graph `switched a b S`,
one tour, and `K` has two classes, with `a` in it and not `b`. The trade takes from it the edges of
step `a` at `x` and `x + t`, with `t` in `K`. -/
theorem keep_switched {ι : Type*} [Finite A] [DecidableEq A] {G : SimpleGraph A} {κ : Sym2 A → ι}
    {p q : ι} (hpq : p ≠ q) (f : Fair G κ) (st : Steps a b) (vS : Valid a b S)
    (conn : (switched a b S).Connected) (e : part G κ p = switched a b S) (hK : K.index = 2)
    (ha : a ∈ K) (hb : b ∉ K) (ht : t ∈ K) (h1 : x ∉ S ∧ x - b ∉ S)
    (h2 : x + t ∉ S ∧ x + t - b ∉ S)
    (T : Square G κ p q x (x + a) (x + t) (x + t + a)) :
    One G (trade κ p q x (x + a) (x + t) (x + t + a)) p := by
  have one : One G κ p := by
    intro β hβ v w
    rw [e] at hβ
    obtain ⟨W⟩ := conn.preconnected v w
    induction W with
    | nil => rfl
    | cons h _ ih => exact (hβ _ _ h).trans ih
  have adj : ∀ v u, (part G κ p).Adj v u ↔ u = next K a b S v ∨ v = next K a b S u := fun v u => by
    rw [e]; exact next_adj st vS hK ha hb v u
  have two := next_next st vS hK ha hb
  by_cases hx : x ∈ K
  · have hz : x + t ∈ K := K.add_mem hx ht
    exact T.keep hpq f one adj two (by simp [next, hx, h1]) (by simp [next, hz, h2])
  · have hz : x + t ∉ K := by rwa [K.add_mem_cancel_right ht]
    have hy : x + a ∉ K := by rwa [K.add_mem_cancel_right ha]
    have hw : x + t + a ∉ K := by rwa [K.add_mem_cancel_right ha]
    rw [trade_flip]
    exact T.flip.keep hpq f one adj two (by simp [next, hy, h1]) (by simp [next, hw, h2])

end ColourSwitch
