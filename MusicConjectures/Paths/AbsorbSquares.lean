module

public import MusicConjectures.Paths.BundleSquares
public import MusicConjectures.Paths.SquareSwitches

/-!
# Squares that join a new class, and squares that change nothing

The step `s` makes one tour on each class modulo `s`. Squares of three bundles are exchanged with
it, as in `BundleParents.lean`.

* `OneOn X`: after the squares, the places of the classes in `X` are on one tour of `s`.
* **`OneOn.attach`**: a square from a class in `X` to a class that no square meets yet joins this
  class to the tour, at any height.
* **`StepOne.absorb`**: let `e` be a square between two classes. Put a copy of `e` higher up, and
  between the two any square `f` from one of these classes to a third one. If no other square is in
  between, the tours of `s` are as many as before. The strands of the third class go through: up to
  `f`, along the piece between the two copies of `e`, and on from `f`. In the algebra of diagrams
  of H. N. V. Temperley and E. H. Lieb (*Relations between the "percolation" and "colouring"
  problem and other graph-theoretical problems associated with regular planar lattices*, Proc. Roy.
  Soc. London A 322 (1971) 251–280) this is the relation `e f e = e`.

The use of this relation here is our own.
-/

@[expose] public section

namespace LiftedTours

variable {A : Type*} [AddCommGroup A] {s : A} {ν : Fin 3 → Equiv.Perm A} {B B' : Fin 3 → Finset A}

/-- After the squares `B`, the classes in `X` are on one tour of `s`. -/
def OneOn (s : A) (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A)
    (X : Set (A ⧸ AddSubgroup.zmultiples s)) : Prop :=
  ∀ β : A → Bool, (∀ r, ∀ a ∈ B r, β a = β (ν r a) ∧ β (a + s) = β (ν r a + s)) →
    (∀ a, (∀ r, a ∉ B r ∧ (ν r).symm a ∉ B r) → β (a + s) = β a) →
    ∀ a b, cls s a ∈ X → cls s b ∈ X → β a = β b

/-- Without squares, a class is one tour. -/
theorem oneOn_empty [Finite A] (q : A ⧸ AddSubgroup.zmultiples s) :
    OneOn s ν (fun _ => ∅) {q} := by
  intro β _ gap a b ha hb
  refine SquareSwitches.const_of_cut (a := s) (z := a) (fun y _ _ => gap y fun r => by simp) ?_
  rw [Set.mem_singleton_iff] at ha hb
  exact (QuotientAddGroup.eq_iff_sub_mem).1 (ha.trans hb.symm)

theorem OneOn.stepOne (h : OneOn s ν B Set.univ) : StepOne s ν B :=
  fun β sq gap a b => h β sq gap a b trivial trivial

/-- **A square to a new class.** -/
theorem OneOn.attach [Finite A] {X : Set (A ⧸ AddSubgroup.zmultiples s)} (h : OneOn s ν B X)
    (inX : ∀ r, ∀ a ∈ B r, cls s a ∈ X ∧ cls s (ν r a) ∈ X) {r₀ : Fin 3} {x : A}
    (sub : ∀ r, B r ⊆ B' r) (new : ∀ r, ∀ a ∈ B' r, a ∈ B r ∨ r = r₀ ∧ a = x) (hx : x ∈ B' r₀)
    (h1 : cls s x ∈ X) (h2 : cls s (ν r₀ x) ∉ X) :
    OneOn s ν B' (insert (cls s (ν r₀ x)) X) := by
  intro β sq gap
  have gap' : ∀ a, (∀ r, a ∉ B r ∧ (ν r).symm a ∉ B r) → a ≠ x → a ≠ ν r₀ x →
      β (a + s) = β a := fun a h n1 n2 => gap a fun r =>
    ⟨fun h' => (new r a h').elim (h r).1 fun h'' => n1 h''.2,
      fun h' => (new r _ h').elim (h r).2 fun h'' => n2 (by
        obtain ⟨rfl, h''⟩ := h''; rw [← h'', Equiv.apply_symm_apply])⟩
  have cs : ∀ a, cls s (a + s) = cls s a := fun a => by simp
  -- the new class
  have out : ∀ a, cls s a = cls s (ν r₀ x) → ∀ r, a ∉ B r ∧ (ν r).symm a ∉ B r := fun a ha r =>
    ⟨fun h' => h2 (ha ▸ (inX r a h').1), fun h' => h2 (ha ▸ by simpa using (inX r _ h').2)⟩
  have new : ∀ a, cls s a = cls s (ν r₀ x) → β a = β (ν r₀ x) := fun a ha => by
    refine SquareSwitches.const_of_cut (a := s) (z := ν r₀ x) (fun y hy ne => ?_)
      ((QuotientAddGroup.eq_iff_sub_mem).1 ha)
    have hy' : cls s y = cls s (ν r₀ x) := (QuotientAddGroup.eq_iff_sub_mem).2 hy
    exact gap' y (out y hy') (fun e => h2 (by rw [← hy', e]; exact h1)) ne
  have old := h β (fun r a ha => sq r a (sub r ha)) fun a ha => by
    by_cases n2 : cls s a = cls s (ν r₀ x)
    · rw [new a n2, new (a + s) ((cs a).trans n2)]
    · by_cases n1 : a = x
      · subst n1
        rw [(sq r₀ a hx).1, (sq r₀ a hx).2, new _ (cs _)]
      · exact gap' a ha n1 fun e => n2 (by rw [e])
  have all : ∀ a, cls s a ∈ insert (cls s (ν r₀ x)) X → β a = β x := fun a ha => by
    rcases ha with ha | ha
    · rw [new a ha, (sq r₀ x hx).1]
    · exact old a x ha h1
  exact fun a b ha hb => (all a ha).trans (all b hb).symm

/-- **`e f e = e`.** The square `e` joins `a` and `b`; its copy joins `a + 2 s` and `b + 2 s`; the
square `f` joins `b + s` and `c`. No other square starts or ends at one of these places or at
`a + s`. Then the two squares more leave one tour. -/
theorem StepOne.absorb [DecidableEq A] {a b c : A} (h : StepOne s ν B) (ns : NoShared ν B)
    (three : s ≠ 0 ∧ s + s ≠ 0)
    (ab : cls s a ≠ cls s b) (ac : cls s c ≠ cls s a) (bc : cls s c ≠ cls s b)
    -- the squares `e`, `f` and the copy of `e`
    (e : ∃ r, (a ∈ B r ∧ ν r a = b) ∨ (b ∈ B r ∧ ν r b = a))
    (e' : ∃ r, (a + s + s ∈ B' r ∧ ν r (a + s + s) = b + s + s) ∨
      (b + s + s ∈ B' r ∧ ν r (b + s + s) = a + s + s))
    (f : ∃ r, (b + s ∈ B' r ∧ ν r (b + s) = c) ∨ (c ∈ B' r ∧ ν r c = b + s))
    (sub : ∀ r, B r ⊆ B' r)
    (new : ∀ y, (∀ r, y ∉ B r ∧ (ν r).symm y ∉ B r) → y ≠ a + s + s → y ≠ b + s + s →
      y ≠ b + s → y ≠ c → ∀ r, y ∉ B' r ∧ (ν r).symm y ∉ B' r)
    (free : ∀ y, y = a + s ∨ y = a + s + s ∨ y = b + s ∨ y = b + s + s ∨ y = c →
      ∀ r, y ∉ B r ∧ (ν r).symm y ∉ B r) : StepOne s ν B' := by
  intro β sq gap
  have pair : ∀ {u v : A}, (∃ r, (u ∈ B' r ∧ ν r u = v) ∨ (v ∈ B' r ∧ ν r v = u)) →
      β u = β v ∧ β (u + s) = β (v + s) := by
    rintro u v ⟨r, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · exact sq r u h1
    · exact ⟨(sq r v h1).1.symm, (sq r v h1).2.symm⟩
  have cs : ∀ y, cls s (y + s) = cls s y := fun a => by simp
  obtain ⟨e1, e2⟩ := pair (e.imp fun r => Or.imp (And.imp_left (sub r ·)) (And.imp_left (sub r ·)))
  obtain ⟨e3, e4⟩ := pair e'
  obtain ⟨f1, f2⟩ := pair f
  have ne1 : ∀ y : A, y ≠ y + s := fun y h => three.1 (by simpa using h)
  -- the place `a + s` is free
  have as : β (a + s + s) = β (a + s) := gap _ (new _ (free _ (Or.inl rfl)) (ne1 _)
    (fun h => ab (by simpa [cs] using congrArg (cls s) h))
    (fun h => ab (by simpa [cs] using congrArg (cls s) h))
    fun h => ac (by simpa [cs] using (congrArg (cls s) h).symm))
  -- the piece between the copies takes the value at `c`
  let γ : A → Bool := fun y => if y = a + s ∨ y = a + s + s then β (a + s + s + s)
    else if y = b + s ∨ y = b + s + s then β (b + s + s + s) else β y
  have nab : ∀ {y y'}, cls s y = cls s a → cls s y' = cls s b → y ≠ y' := fun h1 h2 h =>
    ab (h1.symm.trans ((congrArg (cls s) h).trans h2))
  have γa : ∀ {y}, y = a + s ∨ y = a + s + s → γ y = β (a + s + s + s) := fun h => by
    simp only [γ, h, ite_true]
  have γb : ∀ {y}, y = b + s ∨ y = b + s + s → γ y = β (b + s + s + s) := fun {y} h => by
    have : ¬ (y = a + s ∨ y = a + s + s) := by
      rintro (h' | h') <;> rcases h with h | h <;>
        exact nab (by simp only [cs, h']) (by simp only [cs, h]) (rfl : y = y)
    simp only [γ, this, h, ite_true, ite_false]
  have γo : ∀ {y}, ¬ (y = a + s ∨ y = a + s + s) → ¬ (y = b + s ∨ y = b + s + s) → γ y = β y :=
    fun h1 h2 => by simp only [γ, h1, h2, ite_false]
  have piece : β (b + s) = β (a + s) ∧ β (b + s + s) = β (a + s) ∧ β c = β (a + s) ∧
      β (c + s) = β (a + s) :=
    ⟨e2.symm, e3.symm.trans as, f1.symm.trans e2.symm, f2.symm.trans (e3.symm.trans as)⟩
  have up : ∀ y : A, y + s + s + s ≠ y + s ∧ y + s + s + s ≠ y + s + s := fun y =>
    ⟨fun h => three.2 (by rwa [add_assoc, add_eq_left] at h), fun h => (ne1 _ h.symm).elim⟩
  have ca : ∀ {y}, y = a + s ∨ y = a + s + s → cls s y = cls s a := by
    rintro y (rfl | rfl) <;> simp only [cs]
  have cb : ∀ {y}, y = b + s ∨ y = b + s + s → cls s y = cls s b := by
    rintro y (rfl | rfl) <;> simp only [cs]
  have γ3 : γ (a + s + s + s) = β (a + s + s + s) ∧ γ (b + s + s + s) = β (b + s + s + s) :=
    ⟨γo (fun h => h.elim (up a).1 (up a).2) fun h => ab ((by simp only [cs] :
        cls s a = cls s (a + s + s + s)).trans (cb h)),
      γo (fun h => ab ((ca h).symm.trans (by simp only [cs]))) fun h => h.elim (up b).1 (up b).2⟩
  have γc : γ c = β c ∧ γ (c + s) = β (c + s) :=
    ⟨γo (fun h => ac (ca h)) fun h => bc (cb h),
      γo (fun h => ac ((cs c).symm.trans (ca h))) fun h => bc ((cs c).symm.trans (cb h))⟩
  -- places that are neither in the piece nor just below it
  have plain : ∀ y, y ≠ a → y ≠ b → y ≠ a + s → y ≠ a + s + s → y ≠ b + s → y ≠ b + s + s →
      γ y = β y ∧ γ (y + s) = β (y + s) := fun y h1 h2 h3 h4 h5 h6 =>
    ⟨γo (fun h => h.elim h3 h4) fun h => h.elim h5 h6,
      γo (fun h => h.elim (fun h => h1 (add_left_injective s h)) fun h =>
        h3 (add_left_injective s h)) fun h => h.elim (fun h => h2 (add_left_injective s h))
        fun h => h5 (add_left_injective s h)⟩
  have low : γ a = β a ∧ γ b = β b :=
    ⟨γo (fun h => h.elim (ne1 a) fun h => three.2 (by simpa [add_assoc] using h))
        fun h => ab (cb h),
      γo (fun h => ab (ca h).symm)
        fun h => h.elim (ne1 b) fun h => three.2 (by simpa [add_assoc] using h)⟩
  have key := h γ (fun r x hx => ?_) fun y hy => ?_
  · -- `β` is `γ` but on the piece
    have βγ : ∀ y, β y = γ c := fun y => by
      by_cases h1 : y = a + s ∨ y = a + s + s
      · rw [γc.1, piece.2.2.1]
        rcases h1 with rfl | rfl
        exacts [rfl, as]
      by_cases h2 : y = b + s ∨ y = b + s + s
      · rw [γc.1, piece.2.2.1]
        rcases h2 with rfl | rfl
        exacts [piece.1, piece.2.1]
      · rw [← γo h1 h2]; exact key _ _
    exact fun y y' => (βγ y).trans (βγ y').symm
  · -- the squares
    have end1 : ∀ y, (y = x ∨ y = ν r x) → y ≠ a + s ∧ y ≠ a + s + s ∧ y ≠ b + s ∧
        y ≠ b + s + s := by
      have no : ∀ y, (y = x ∨ y = ν r x) → ¬ ∀ r, y ∉ B r ∧ (ν r).symm y ∉ B r := by
        rintro y (rfl | rfl) h
        exacts [(h r).1 hx, (h r).2 (by simpa using hx)]
      exact fun y hy => ⟨fun h => no y hy (free y (by tauto)), fun h => no y hy (free y (by tauto)),
        fun h => no y hy (free y (by tauto)), fun h => no y hy (free y (by tauto))⟩
    by_cases hab : (x = a ∧ ν r x = b) ∨ (x = b ∧ ν r x = a)
    · have : γ (a + s) = γ (b + s) := by rw [γa (Or.inl rfl), γb (Or.inl rfl), e4]
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1, low.1, low.2, this, e1]
      all_goals exact ⟨rfl, rfl⟩
    · have ends : (x ≠ a ∧ x ≠ b) ∧ ν r x ≠ a ∧ ν r x ≠ b := by
        obtain ⟨r', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := e
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · rintro rfl
            obtain rfl := (ns _ _ _ hx _ h1).1 rfl
            exact hab (Or.inl ⟨rfl, h2⟩)
          · exact fun h => (ns _ _ _ hx _ h1).2.1 (h.trans h2.symm)
          · exact fun h => (ns _ _ _ h1 _ hx).2.1 h.symm
          · intro h
            obtain rfl := (ns _ _ _ hx _ h1).2.2 (h.trans h2.symm)
            exact hab (Or.inl ⟨(ν r).injective (h.trans h2.symm), h⟩)
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · exact fun h => (ns _ _ _ hx _ h1).2.1 (h.trans h2.symm)
          · rintro rfl
            obtain rfl := (ns _ _ _ hx _ h1).1 rfl
            exact hab (Or.inr ⟨rfl, h2⟩)
          · intro h
            obtain rfl := (ns _ _ _ hx _ h1).2.2 (h.trans h2.symm)
            exact hab (Or.inr ⟨(ν r).injective (h.trans h2.symm), h⟩)
          · exact fun h => (ns _ _ _ h1 _ hx).2.1 h.symm
      obtain ⟨n1, n2, n3, n4⟩ := end1 x (Or.inl rfl)
      obtain ⟨m1, m2, m3, m4⟩ := end1 _ (Or.inr rfl)
      obtain ⟨p1, p2⟩ := plain x ends.1.1 ends.1.2 n1 n2 n3 n4
      obtain ⟨p3, p4⟩ := plain _ ends.2.1 ends.2.2 m1 m2 m3 m4
      rw [p1, p2, p3, p4]
      exact sq r x (sub r hx)
  · -- the edges of `s` that are left
    by_cases h1 : y = a + s
    · subst h1; rw [γa (Or.inr rfl), γa (Or.inl rfl)]
    by_cases h2 : y = a + s + s
    · subst h2; rw [γa (Or.inr rfl), γ3.1]
    by_cases h3 : y = b + s
    · subst h3; rw [γb (Or.inr rfl), γb (Or.inl rfl)]
    by_cases h4 : y = b + s + s
    · subst h4; rw [γb (Or.inr rfl), γ3.2]
    by_cases h5 : y = c
    · subst h5; rw [γc.1, γc.2, piece.2.2.1, piece.2.2.2]
    have na : y ≠ a ∧ y ≠ b := by
      obtain ⟨r', ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ := e
      · exact ⟨fun h => (hy r').1 (h ▸ h6), fun h => (hy r').2 (by rwa [h, ← h7,
          Equiv.symm_apply_apply])⟩
      · exact ⟨fun h => (hy r').2 (by rwa [h, ← h7, Equiv.symm_apply_apply]),
          fun h => (hy r').1 (h ▸ h6)⟩
    obtain ⟨p1, p2⟩ := plain y na.1 na.2 h1 h2 h3 h4
    rw [p1, p2]
    exact gap y (new y hy h2 h4 h3 h5)

end LiftedTours
