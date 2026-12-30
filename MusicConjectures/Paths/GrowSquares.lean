module

public import MusicConjectures.Paths.PlaceSquares
public import MusicConjectures.Paths.OrderFourStep

/-!
# Squares added one after the other

A step `s` and three bundles of tours over the classes modulo `s`. Some squares join a set of
classes into one tour of `s`. Around each bundle there is a way out of this set, so a square of any
of the three bundles can join one more class (`Grown.exists_attach`), if there is room for it.

* `RoomFor`: there is room for squares of the bundles of a list, one after the other.
* **`Grown.exists_all`**: then all classes are joined.
* **`Grown.exists_neutral`**: the number of classes is odd. One more square, of any bundle, leaves
  one tour: the squares colour the classes with two colours, and around a bundle two neighbours have
  the same colour.

This is our own.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {g : Fin 3 → ℕ}

/-- Squares `C` that join the classes in `X`, from the classes in `X₀` on. -/
structure Grown (s : A) (ν : Fin 3 → Equiv.Perm A) (L : ∀ r, A → ZMod (g r))
    (U : ∀ r, Finset (ZMod (g r))) (D : Finset A) (X₀ : Finset (A ⧸ AddSubgroup.zmultiples s))
    (C : Fin 3 → Finset A) (X : Finset (A ⧸ AddSubgroup.zmultiples s)) : Prop
    extends Placed s ν L U D C where
  one : OneOn s ν C X
  ends : ∀ r, ∀ a ∈ C r, cls s a ∈ X ∧ cls s (ν r a) ∈ X
  two : ∃ κ : A ⧸ AddSubgroup.zmultiples s → Bool,
    ∀ r, ∀ a ∈ C r, κ (cls s a) ≠ κ (cls s (ν r a))
  sub : X₀ ⊆ X
  nonempty : X.Nonempty

/-- There is room for one more square of the bundle `r`, when the bundle `r'` has `n r'` squares and
`u r'` tours that are kept for others. -/
def Room (g : Fin 3 → ℕ) (k w : ℕ) (u n : Fin 3 → ℕ) (r : Fin 3) : Prop :=
  w + ∑ r' ∈ Finset.univ.erase r, n r' < k / g r * (g r - (n r + u r))

/-- There is room for squares of the bundles in the list, one after the other. -/
def RoomFor (g : Fin 3 → ℕ) (k w : ℕ) (u : Fin 3 → ℕ) : (Fin 3 → ℕ) → List (Fin 3) → Prop
  | _, [] => True
  | n, r :: l => Room g k w u n r ∧ RoomFor g k w u (Function.update n r (n r + 1)) l

instance (g : Fin 3 → ℕ) (k w : ℕ) (u n : Fin 3 → ℕ) (r : Fin 3) : Decidable (Room g k w u n r) :=
  inferInstanceAs (Decidable (_ < _))

instance decidableRoomFor (g : Fin 3 → ℕ) (k w : ℕ) (u : Fin 3 → ℕ) :
    ∀ (l : List (Fin 3)) (n : Fin 3 → ℕ), Decidable (RoomFor g k w u n l)
  | [], _ => isTrue trivial
  | r :: l, n => by
    have := decidableRoomFor g k w u l (Function.update n r (n r + 1))
    exact inferInstanceAs (Decidable (_ ∧ _))

variable [DecidableEq A] {ν : Fin 3 → Equiv.Perm A}
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} [∀ r, NeZero (g r)]
  {L : ∀ r, A → ZMod (g r)} {U : ∀ r, Finset (ZMod (g r))} {D : Finset A} {C : Fin 3 → Finset A}
  {X₀ X : Finset (A ⧸ AddSubgroup.zmultiples s)} {w : ℕ}

omit [AddCommGroup A] in
theorem card_add {r : Fin 3} {x : A} (h : x ∉ C r) :
    (fun r' => (add C r x r').card) = Function.update (fun r' => (C r').card) r
      ((C r).card + 1) := by
  funext r'
  by_cases e : r' = r
  · subst e; simp [add, h]
  · simp [add, e]

omit [DecidableEq A] [∀ r, NeZero (g r)] in
/-- No square, and one class. -/
theorem grown_empty [Finite A] (q : A ⧸ AddSubgroup.zmultiples s) :
    Grown s ν L U D {q} (fun _ => ∅) {q} where
  inj := by simp
  lab := by simp
  ns := fun r r' a ha => by simp at ha
  base := by simp
  off := by simp
  one := by simpa using oneOn_empty (ν := ν) q
  ends := by simp
  two := ⟨fun _ => true, by simp⟩
  sub := subset_rfl
  nonempty := by simp

omit [DecidableEq A] [∀ r, NeZero (g r)] in
/-- Around each bundle there is a way out of the set of classes. -/
theorem Grown.exists_out (G : Grown s ν L U D X₀ C X) (round : ∀ r, Round (μ r))
    (hX : ∃ q, q ∉ X) (r : Fin 3) : ∃ q ∈ X, μ r q ∉ X := by
  obtain ⟨q₁, h1⟩ := hX
  obtain ⟨q₀, h0⟩ := G.nonempty
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := round r q₀ q₁
  have : ∀ i : ℕ, (μ r)^[i] q₀ ∈ X := fun i => by
    induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact h1 (hi ▸ this i)

omit [∀ r, NeZero (g r)] in
/-- **One more class**, from a square out of the set of classes. -/
theorem Grown.attach [Finite A] (G : Grown s ν L U D X₀ C X)
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a)) {r : Fin 3} {x : A} (hq : cls s x ∈ X)
    (hq' : μ r (cls s x) ∉ X) (P : Placed s ν L U D (add C r x)) :
    Grown s ν L U D X₀ (add C r x) (insert (μ r (cls s x)) X) := by
  have one := G.one.attach (B' := add C r x) (r₀ := r) (x := x)
    (fun r' a ha => G.ends r' a ha) (fun r' y hy => mem_add.2 (Or.inl hy))
    (fun r' y hy => mem_add.1 hy) (mem_add.2 (Or.inr ⟨rfl, rfl⟩)) hq
    (by rw [hμ]; exact fun h => hq' (Finset.mem_coe.1 h))
  obtain ⟨κ, two⟩ := G.two
  have old : ∀ {q}, q ∈ X → q ≠ μ r (cls s x) := fun h e => hq' (e ▸ h)
  refine ⟨P, ?_, fun r' y hy => ?_,
    ⟨Function.update κ (μ r (cls s x)) (!κ (cls s x)), fun r' y hy => ?_⟩,
    G.sub.trans (Finset.subset_insert _ _), Finset.insert_nonempty _ _⟩
  · rw [Finset.coe_insert, ← hμ]; exact one
  · rcases mem_add.1 hy with h | ⟨rfl, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (G.ends r' y h).1, Finset.mem_insert_of_mem (G.ends r' y h).2⟩
    · exact ⟨Finset.mem_insert_of_mem hq, by rw [hμ]; exact Finset.mem_insert_self _ _⟩
  · rcases mem_add.1 hy with h | ⟨rfl, rfl⟩
    · rw [Function.update_of_ne (old (G.ends r' y h).1), Function.update_of_ne (old
        (G.ends r' y h).2)]
      exact two r' y h
    · rw [Function.update_of_ne (old hq), hμ, Function.update_self]; simp

/-- **One more class.** -/
theorem Grown.exists_attach [Finite A] (G : Grown s ν L U D X₀ C X)
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (round : ∀ r, Round (μ r))
    (clear : ∀ r q, ¬ (q ∈ X₀ ∧ μ r q ∈ X₀) → ∃ W : Finset A, W.card ≤ w ∧
      ∀ x, cls s x = q → x ∈ D ∨ ν r x ∈ D → x ∈ W) (hX : ∃ q, q ∉ X) {r : Fin 3}
    (room : Room g (addOrderOf s) w (fun r => (U r).card) (fun r => (C r).card) r) :
    ∃ x q, x ∉ C r ∧ q ∉ X ∧ Grown s ν L U D X₀ (add C r x) (insert q X) := by
  obtain ⟨q, hq, hq'⟩ := G.exists_out round hX r
  obtain ⟨W, hW, near⟩ := clear r q fun h => hq' (G.sub h.2)
  obtain ⟨x, hx, hxC, P⟩ := G.toPlaced.exists_insert H hμ nofix r q
    (fun y hy e => hq' (by rw [← e, ← hμ]; exact (G.ends r y hy).2))
    (fun r' b hb => ⟨fun h => hq' (h.2 ▸ (G.ends r' b hb).2),
      fun h => hq' (h.1 ▸ (G.ends r' b hb).1)⟩) hW (fun x hx _ _ => near x hx) room
  subst hx
  exact ⟨x, μ r (cls s x), hxC, hq', G.attach hμ hq hq' P⟩

/-- **All classes are joined**, if there is room for the squares of the list. -/
theorem Grown.exists_all [Fintype (A ⧸ AddSubgroup.zmultiples s)] [Finite A]
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (round : ∀ r, Round (μ r))
    (clear : ∀ r q, ¬ (q ∈ X₀ ∧ μ r q ∈ X₀) → ∃ W : Finset A, W.card ≤ w ∧
      ∀ x, cls s x = q → x ∈ D ∨ ν r x ∈ D → x ∈ W) (l : List (Fin 3)) :
    ∀ {C : Fin 3 → Finset A} {X : Finset (A ⧸ AddSubgroup.zmultiples s)},
      Grown s ν L U D X₀ C X → l.length + X.card = Fintype.card (A ⧸ AddSubgroup.zmultiples s) →
      RoomFor g (addOrderOf s) w (fun r => (U r).card) (fun r => (C r).card) l →
      ∃ C', Grown s ν L U D X₀ C' Finset.univ ∧ (∀ r, C r ⊆ C' r) ∧
        ∀ r, (C' r).card = (C r).card + l.count r := by
  induction l with
  | nil =>
    intro C X G card _
    obtain rfl := (Finset.card_eq_iff_eq_univ X).1 (by simpa using card)
    exact ⟨C, G, fun _ => subset_rfl, by simp⟩
  | cons r l ih =>
    intro C X G card fits
    rw [List.length_cons] at card
    have hX : ∃ q, q ∉ X := by
      by_contra h
      push Not at h
      rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at card
      omega
    obtain ⟨x, q, hx, hq, G'⟩ := G.exists_attach H hμ nofix round clear hX fits.1
    obtain ⟨C', G'', h1, h2⟩ := ih G' (by rw [Finset.card_insert_of_notMem hq]; omega)
      (by rw [card_add hx]; exact fits.2)
    refine ⟨C', G'', fun r' y hy => h1 r' (mem_add.2 (Or.inl hy)), fun r' => ?_⟩
    rw [h2, congrFun (card_add hx) r', List.count_cons]
    by_cases e : r' = r
    · subst e; simp; omega
    · simp [e, Ne.symm e]

/-- **A square that changes nothing**, when the number of classes is odd. -/
theorem Grown.exists_neutral [Fintype (A ⧸ AddSubgroup.zmultiples s)] [Finite A]
    (G : Grown s ν L U D X₀ C Finset.univ)
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (round : ∀ r, Round (μ r))
    (clear : ∀ r q, ¬ (q ∈ X₀ ∧ μ r q ∈ X₀) → ∃ W : Finset A, W.card ≤ w ∧
      ∀ x, cls s x = q → x ∈ D ∨ ν r x ∈ D → x ∈ W)
    (joined : ∀ q ∈ X₀, ∀ q' ∈ X₀, q ≠ q' → ∃ r, ∃ a ∈ C r,
      (cls s a = q ∧ cls s (ν r a) = q') ∨ (cls s a = q' ∧ cls s (ν r a) = q))
    (odd : Odd (Fintype.card (A ⧸ AddSubgroup.zmultiples s))) {r : Fin 3}
    (room : Room g (addOrderOf s) w (fun r => (U r).card) (fun r => (C r).card) r) :
    ∃ x, x ∉ C r ∧ Placed s ν L U D (add C r x) ∧ StepOne s ν (add C r x) := by
  obtain ⟨κ, two⟩ := G.two
  obtain ⟨q, hq⟩ := exists_same (round r) odd κ
  obtain ⟨W, hW, near⟩ := clear r q fun h => by
    obtain ⟨r', a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := joined _ h.1 _ h.2 (nofix r q).symm <;>
      refine two r' a ha ?_ <;> rw [h1, h2, hq]
  obtain ⟨x, hx, hxC, P⟩ := G.toPlaced.exists_insert H hμ nofix r q
    (fun y hy e => two r y hy (by rw [hμ, e, hq]))
    (fun r' b hb => ⟨fun h => two r' b hb (by rw [h.1, h.2, hq]),
      fun h => two r' b hb (by rw [h.1, h.2, hq])⟩) hW (fun x hx _ _ => near x hx) room
  refine ⟨x, hxC, P, StepOne.insert (r₀ := r) (a₀ := x) (κ := κ)
    (fun r' y hy => mem_add.2 (Or.inl hy)) (fun r' y hy => mem_add.1 hy)
    (mem_add.2 (Or.inr ⟨rfl, rfl⟩)) hxC two (by rw [hμ, hx, hq]) P.ns ?_⟩
  exact OneOn.stepOne (by simpa using G.one)

end LiftedTours
