module

public import MusicConjectures.Paths.GrowSquares

/-!
# Two squares more than a tree needs

A square of the bundle `r₁` joins the places `a` and `b`. Its copy joins `a + 2 s` and `b + 2 s`,
and a square of the bundle `r₂` goes from `b + s` to a third class. The last two change nothing for
the step `s` (`StepOne.absorb`), but they join tours of their bundles.

* `Pair`: the places `a`, `b`; `Pair.exists`: they exist if there are three classes or more.
* `Pair.grown`: the first square, with the places and the tours of the two others kept free.
* **`Pair.finish`**: the two others are added at the end.

This is our own.
-/

@[expose] public section

namespace LiftedTours

open Strands

/-- Two steps around three classes or more do not lead back. -/
theorem Round.twice_ne {Q : Type*} [Fintype Q] {f : Equiv.Perm Q} (round : Round f)
    (three : 3 ≤ Fintype.card Q) (q : Q) : f (f q) ≠ q := by
  classical
  intro h
  have : ∀ i : ℕ, f^[i] q = q ∨ f^[i] q = f q := fun i => by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e <;> rw [e]
      exacts [Or.inr rfl, Or.inl h]
  have : (Finset.univ : Finset Q) ⊆ {q, f q} := fun q' _ => by
    obtain ⟨i, rfl⟩ := round q q'
    simpa using this i
  have := (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.card_univ] at this
  omega

variable {A : Type*} [AddCommGroup A] {s : A} {g : Fin 3 → ℕ}

/-- The places `a`, `b` of a square of the bundle `r₁`; a square of the bundle `r₂` goes from the
class of `b` to a third class. -/
structure Pair (s : A) (ν : Fin 3 → Equiv.Perm A) (r₁ r₂ : Fin 3) (a b : A) : Prop where
  edge : ν r₁ a = b ∨ ν r₁ b = a
  third : cls s (ν r₂ b) ≠ cls s a
  same : r₂ = r₁ → ν r₁ a = b

theorem Pair.exists [Fintype (A ⧸ AddSubgroup.zmultiples s)] {ν : Fin 3 → Equiv.Perm A}
    {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a)) (round : ∀ r, Round (μ r))
    (three : 3 ≤ Fintype.card (A ⧸ AddSubgroup.zmultiples s)) (r₁ r₂ : Fin 3) :
    ∃ a b, Pair s ν r₁ r₂ a b := by
  have h := Round.twice_ne (round r₁) three
  by_cases e : cls s (ν r₂ (ν r₁ 0)) = cls s 0
  · refine ⟨ν r₁ (ν r₁ 0), ν r₁ 0, Or.inr rfl, fun h' => ?_, fun h' => ?_⟩
    · rw [e, hμ, hμ] at h'; exact h _ h'.symm
    · subst h'; rw [hμ, hμ] at e; exact (h _ e).elim
  · exact ⟨0, ν r₁ 0, Or.inl rfl, e, fun _ => rfl⟩

variable [DecidableEq A] {ν : Fin 3 → Equiv.Perm A}
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} [∀ r, NeZero (g r)]
  {L : ∀ r, A → ZMod (g r)} {U : ∀ r, Finset (ZMod (g r))} {D : Finset A} {C : Fin 3 → Finset A}

/-- The places kept free for the two squares that are added at the end. -/
def keep (s : A) (ν : Fin 3 → Equiv.Perm A) (r₂ : Fin 3) (a b : A) : Finset A :=
  {a + s, a + s + s, b + s, b + s + s, ν r₂ b + s}

/-- The tours kept for the two squares that are added at the end. -/
def keepTours (s : A) (L : ∀ r, A → ZMod (g r)) (r₁ r₂ : Fin 3) (a b : A) (r : Fin 3) :
    Finset (ZMod (g r)) :=
  (if r = r₁ then {L r (a + s + s)} else ∅) ∪ if r = r₂ then {L r (b + s)} else ∅

variable {r₁ r₂ : Fin 3} {a b : A}

section

variable (E : Pair s ν r₁ r₂ a b) (H : ∀ r, Bundle s (ν r) (g r) (L r))
  (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a)) (nofix : ∀ r q, μ r q ≠ q)
include E H

omit [DecidableEq A] [∀ r, NeZero (g r)] in
theorem Pair.label : L r₁ b = L r₁ a := by
  rcases E.edge with h | h <;> rw [← h, (H r₁).next]

omit [DecidableEq A] [∀ r, NeZero (g r)] in
theorem Pair.card_tours (three : 3 ≤ g r₁) (r : Fin 3) : (keepTours s L r₁ r₂ a b r).card =
    (if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0 := by
  unfold keepTours
  by_cases h1 : r = r₁
  · by_cases h2 : r = r₂
    · subst h1 h2
      have ne : L r (a + s + s) ≠ L r (b + s) := fun h => by
        rw [(H r).add, (H r).add, (H r).add, E.label H, add_eq_left] at h
        have := (ZMod.natCast_eq_zero_iff 1 (g r)).1 (by simpa using h)
        have := Nat.le_of_dvd one_pos this
        omega
      simp only [ite_true]
      rw [Finset.card_union_of_disjoint (by simpa using ne)]
      simp
    · subst h1; simp [h2]
  · by_cases h2 : r = r₂
    · subst h2; simp [h1]
    · simp [h1, h2]

include hμ nofix

omit [DecidableEq A] H [∀ r, NeZero (g r)] in
theorem Pair.apart : cls s a ≠ cls s b ∧ cls s (ν r₂ b) ≠ cls s b := by
  refine ⟨fun h => ?_, by rw [hμ]; exact nofix _ _⟩
  rcases E.edge with e | e
  · rw [← e, hμ] at h; exact nofix _ _ h.symm
  · rw [← e, hμ] at h; exact nofix _ _ h

omit H [∀ r, NeZero (g r)] in
/-- Few places of a class are kept free. -/
theorem Pair.clear (r : Fin 3) (q : A ⧸ AddSubgroup.zmultiples s)
    (hq : ¬ (q ∈ ({cls s a, cls s b} : Finset (A ⧸ AddSubgroup.zmultiples s)) ∧
      μ r q ∈ ({cls s a, cls s b} : Finset (A ⧸ AddSubgroup.zmultiples s)))) :
    ∃ W : Finset A, W.card ≤ 3 ∧
      ∀ x, cls s x = q → x ∈ keep s ν r₂ a b ∨ ν r x ∈ keep s ν r₂ a b → x ∈ W := by
  classical
  have cs : ∀ y : A, cls s (y + s) = cls s y := fun y => by simp
  obtain ⟨ab, bc⟩ := E.apart hμ nofix
  have ac := E.third
  have h0 := nofix r q
  simp only [Finset.mem_insert, Finset.mem_singleton, not_and, not_or] at hq
  have card3 : ∀ x y z : A, ({x, y, z} : Finset A).card ≤ 3 := fun x y z => Finset.card_le_three
  have back : ∀ {x y : A}, ν r x = y → x = (ν r).symm y := fun h => by simp [← h]
  -- the class of a place, from its value
  have mem : ∀ {y : A}, y ∈ keep s ν r₂ a b → (cls s y = cls s a ∧ (y = a + s ∨ y = a + s + s)) ∨
      (cls s y = cls s b ∧ (y = b + s ∨ y = b + s + s)) ∨
      (cls s y = cls s (ν r₂ b) ∧ y = ν r₂ b + s) := fun {y} h => by
    simp only [keep, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [cs]
  by_cases h1 : q = cls s a
  · refine ⟨_, card3 (a + s) (a + s + s) ((ν r).symm (ν r₂ b + s)), fun x hx h => ?_⟩
    have n := hq (Or.inl h1)
    rcases h with h | h
    · rcases mem h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rcases h with rfl | rfl <;> simp
      · exact (ab (h1.symm.trans (hx.symm.trans h))).elim
      · exact (ac (h.symm.trans (hx.trans h1))).elim
    · have e := (hμ r x).trans (congrArg (μ r) hx)
      rcases mem h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact (n.1 (e.symm.trans h)).elim
      · exact (n.2 (e.symm.trans h)).elim
      · rw [back h]; simp
  by_cases h2 : q = cls s b
  · refine ⟨_, card3 (b + s) (b + s + s) ((ν r).symm (ν r₂ b + s)), fun x hx h => ?_⟩
    have n := hq (Or.inr h2)
    rcases h with h | h
    · rcases mem h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact (h1 (hx.symm.trans h)).elim
      · rcases h with rfl | rfl <;> simp
      · exact (bc (h.symm.trans (hx.trans h2))).elim
    · have e := (hμ r x).trans (congrArg (μ r) hx)
      rcases mem h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact (n.1 (e.symm.trans h)).elim
      · exact (n.2 (e.symm.trans h)).elim
      · rw [back h]; simp
  -- a class off both: only the third one can be of use
  have low : ∀ {x}, cls s x = q → x ∈ keep s ν r₂ a b → x = ν r₂ b + s := fun hx h => by
    rcases mem h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact (h1 (hx.symm.trans h)).elim
    · exact (h2 (hx.symm.trans h)).elim
    · exact h
  by_cases h3 : μ r q = cls s a
  · refine ⟨_, card3 (ν r₂ b + s) ((ν r).symm (a + s)) ((ν r).symm (a + s + s)),
      fun x hx h => ?_⟩
    rcases h with h | h
    · rw [low hx h]; simp
    · have e := (hμ r x).trans (congrArg (μ r) hx)
      rcases mem h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rcases h with h | h <;> rw [back h] <;> simp
      · exact (ab (h3.symm.trans (e.symm.trans h))).elim
      · exact (ac (h.symm.trans (e.trans h3))).elim
  by_cases h4 : μ r q = cls s b
  · refine ⟨_, card3 (ν r₂ b + s) ((ν r).symm (b + s)) ((ν r).symm (b + s + s)),
      fun x hx h => ?_⟩
    rcases h with h | h
    · rw [low hx h]; simp
    · have e := (hμ r x).trans (congrArg (μ r) hx)
      rcases mem h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact (h3 (e.symm.trans h)).elim
      · rcases h with h | h <;> rw [back h] <;> simp
      · exact (bc (h.symm.trans (e.trans h4))).elim
  · refine ⟨_, card3 (ν r₂ b + s) ((ν r).symm (ν r₂ b + s)) (ν r₂ b + s), fun x hx h => ?_⟩
    rcases h with h | h
    · rw [low hx h]; simp
    · have e := (hμ r x).trans (congrArg (μ r) hx)
      rcases mem h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact (h3 (e.symm.trans h)).elim
      · exact (h4 (e.symm.trans h)).elim
      · rw [back h]; simp

omit [∀ r, NeZero (g r)] in
/-- **The first square**, from `a` to `b` or back. -/
theorem Pair.grown [Finite A] (three : 3 ≤ g r₁) (s2 : s ≠ 0 ∧ s + s ≠ 0) :
    ∃ C : Fin 3 → Finset A, Grown s ν L (keepTours s L r₁ r₂ a b) (keep s ν r₂ a b)
      {cls s a, cls s b} C {cls s a, cls s b} ∧
      ((a ∈ C r₁ ∧ ν r₁ a = b) ∨ (b ∈ C r₁ ∧ ν r₁ b = a)) ∧
      ∀ r, (C r).card = if r = r₁ then 1 else 0 := by
  classical
  obtain ⟨ab, bc⟩ := E.apart hμ nofix
  have ac := E.third
  have la := E.label H
  have cs : ∀ y : A, cls s (y + s) = cls s y := fun y => by simp
  obtain ⟨z, hz⟩ : ∃ z, (z = a ∧ ν r₁ z = b) ∨ (z = b ∧ ν r₁ z = a) := by
    rcases E.edge with h | h
    exacts [⟨a, Or.inl ⟨rfl, h⟩⟩, ⟨b, Or.inr ⟨rfl, h⟩⟩]
  have lz : L r₁ z = L r₁ a := by rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [rfl; exact la]
  have mem : ∀ {r y}, y ∈ add (fun _ => ∅) r₁ z r ↔ r = r₁ ∧ y = z := by simp [mem_add]
  have off : a ∉ keep s ν r₂ a b ∧ b ∉ keep s ν r₂ a b := by
    simp only [keep, Finset.mem_insert, Finset.mem_singleton, not_or, add_assoc]
    refine ⟨⟨?_, ?_, fun h => ab ?_, fun h => ab ?_, fun h => ac ?_⟩,
      fun h => ab ?_, fun h => ab ?_, ?_, ?_, fun h => bc ?_⟩
    · simpa using s2.1
    · simpa using s2.2
    · simpa using congrArg (cls s) h
    · simpa [← add_assoc] using congrArg (cls s) h
    · simpa using (congrArg (cls s) h).symm
    · simpa using (congrArg (cls s) h).symm
    · simpa [← add_assoc] using (congrArg (cls s) h).symm
    · simpa using s2.1
    · simpa using s2.2
    · simpa using (congrArg (cls s) h).symm
  have ne : cls s z ≠ cls s (ν r₁ z) := by
    rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
    exacts [ab, ab.symm]
  have one := (oneOn_empty (ν := ν) (cls s z)).attach (B' := add (fun _ => ∅) r₁ z) (r₀ := r₁)
    (x := z) (by simp) (by simp) (fun r y hy => Or.inr (mem.1 hy)) (mem.2 ⟨rfl, rfl⟩) rfl
    (by simpa using ne.symm)
  have X : ({cls s a, cls s b} : Set (A ⧸ AddSubgroup.zmultiples s)) =
      insert (cls s (ν r₁ z)) {cls s z} := by
    rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
    exact Set.pair_comm _ _
  refine ⟨add (fun _ => ∅) r₁ z, ⟨⟨fun r x hx y hy _ => ?_, fun r x hx => ?_,
    fun r r' x hx y hy => ?_, fun r x hx y hy _ => ?_, fun r x hx => ?_⟩, ?_, fun r x hx => ?_,
    ⟨fun q => decide (q = cls s z), fun r x hx => ?_⟩, subset_rfl, by simp⟩, ?_, fun r => ?_⟩
  · rw [(mem.1 hx).2, (mem.1 hy).2]
  · obtain ⟨rfl, rfl⟩ := mem.1 hx
    have n1 : L r x ≠ L r (a + s + s) := fun h => by
      rw [(H r).add, (H r).add, lz, add_assoc, left_eq_add] at h
      have := (ZMod.natCast_eq_zero_iff 2 (g r)).1 (by push_cast; rw [← h]; ring)
      have := Nat.le_of_dvd two_pos this
      omega
    have n2 : L r x ≠ L r (b + s) := fun h => by
      rw [(H r).add, lz, la, left_eq_add] at h
      have := (ZMod.natCast_eq_zero_iff 1 (g r)).1 (by simpa using h)
      have := Nat.le_of_dvd one_pos this
      omega
    simp only [keepTours, ite_true, Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨n1, ?_⟩
    split_ifs <;> simp [n2]
  · obtain ⟨rfl, rfl⟩ := mem.1 hx
    obtain ⟨rfl, rfl⟩ := mem.1 hy
    exact ⟨fun _ => rfl, fun h => ne (congrArg (cls s) h), fun _ => rfl⟩
  · rw [(mem.1 hx).2, (mem.1 hy).2]
  · obtain ⟨rfl, rfl⟩ := mem.1 hx
    rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
    exacts [off, off.symm]
  · rw [Finset.coe_pair, X]; exact one
  · obtain ⟨rfl, rfl⟩ := mem.1 hx
    rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> simp
  · obtain ⟨rfl, rfl⟩ := mem.1 hx
    simp [ne.symm]
  · rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [Or.inl ⟨mem.2 ⟨rfl, rfl⟩, h⟩, Or.inr ⟨mem.2 ⟨rfl, rfl⟩, h⟩]
  · by_cases h : r = r₁
    · subst h; simp [add]
    · simp [add, h]

end

omit [AddCommGroup A] in
/-- One more square that touches no other one. -/
theorem NoShared.add_square {r : Fin 3} {x : A} (ns : NoShared ν C) (hx : x ≠ ν r x)
    (h : ∀ r', ∀ y ∈ C r', y ≠ x ∧ y ≠ ν r x ∧ ν r' y ≠ x ∧ ν r' y ≠ ν r x) :
    NoShared ν (add C r x) := by
  intro r₁ r₂ y hy z hz
  rcases mem_add.1 hy with h3 | ⟨e, h3⟩ <;> rcases mem_add.1 hz with h4 | ⟨e', h4⟩
  · exact ns _ _ _ h3 _ h4
  · subst e' h4
    have := h _ y h3
    exact ⟨fun h => (this.1 h).elim, this.2.1, fun h => (this.2.2.2 h).elim⟩
  · subst e h3
    have := h _ z h4
    exact ⟨fun h => (this.1 h.symm).elim, this.2.2.1.symm, fun h => (this.2.2.2 h.symm).elim⟩
  · subst e e' h3 h4; exact ⟨fun _ => rfl, hx, fun _ => rfl⟩

omit [AddCommGroup A] in
theorem injOn_add {r : Fin 3} {x : A} {β : Fin 3 → Type*} {f : ∀ r, A → β r}
    (inj : ∀ r, Set.InjOn (f r) (C r)) (h : ∀ y ∈ C r, f r y ≠ f r x) (r' : Fin 3) :
    Set.InjOn (f r') (add C r x r') := by
  intro y hy z hz e
  rcases mem_add.1 hy with h3 | ⟨e3, h3⟩ <;> rcases mem_add.1 hz with h4 | ⟨e4, h4⟩
  · exact inj _ h3 h4 e
  · subst e4 h4; exact (h y h3 e).elim
  · subst e3 h3; exact (h z h4 e.symm).elim
  · rw [h3, h4]

omit [∀ r, NeZero (g r)] in
/-- **The two other squares are added.** -/
theorem Pair.finish (E : Pair s ν r₁ r₂ a b) (H : ∀ r, Bundle s (ν r) (g r) (L r))
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a)) (nofix : ∀ r q, μ r q ≠ q)
    (two : 2 ≤ g r₁) (s3 : s ≠ 0 ∧ s + s ≠ 0 ∧ s + s + s ≠ 0)
    (P : Placed s ν L (keepTours s L r₁ r₂ a b) (keep s ν r₂ a b) C) (one : StepOne s ν C)
    (edge : (a ∈ C r₁ ∧ ν r₁ a = b) ∨ (b ∈ C r₁ ∧ ν r₁ b = a)) :
    ∃ B : Fin 3 → Finset A, NoShared ν B ∧ (∀ r, Free s (B r)) ∧ (∀ r, Set.InjOn (L r) (B r)) ∧
      (∀ r, (B r).card = (C r).card + ((if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0)) ∧
      StepOne s ν B := by
  classical
  obtain ⟨ab, bc⟩ := E.apart hμ nofix
  have ac := E.third
  have la := E.label H
  have cs : ∀ y : A, cls s (y + s) = cls s y := fun y => by simp
  obtain ⟨z, zC, hz⟩ : ∃ z ∈ C r₁, (z = a ∧ ν r₁ z = b) ∨ (z = b ∧ ν r₁ z = a ∧ r₂ ≠ r₁) := by
    rcases edge with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨a, h, Or.inl ⟨rfl, h'⟩⟩
    · exact ⟨b, h, Or.inr ⟨rfl, h', fun e => ac (by rw [e, h'])⟩⟩
  have lz : L r₁ z = L r₁ a := by rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [rfl; exact la]
  -- the kept places
  have k1 : a + s ∈ keep s ν r₂ a b := by simp [keep]
  have k2 : a + s + s ∈ keep s ν r₂ a b := by simp [keep]
  have k3 : b + s ∈ keep s ν r₂ a b := by simp [keep]
  have k4 : b + s + s ∈ keep s ν r₂ a b := by simp [keep]
  have k5 : ν r₂ b + s ∈ keep s ν r₂ a b := by simp [keep]
  have z1 : z + s ∈ keep s ν r₂ a b := by rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have z2 : z + s + s ∈ keep s ν r₂ a b := by rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have nz : ν r₁ (z + s + s) = ν r₁ z + s + s := by rw [(H r₁).comm, (H r₁).comm]
  have nb : ν r₂ (b + s) = ν r₂ b + s := (H r₂).comm b
  have z3 : ν r₁ z + s + s ∈ keep s ν r₂ a b := by
    rcases hz with ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
  have offD : ∀ {r y d}, y ∈ C r → d ∈ keep s ν r₂ a b → y ≠ d ∧ ν r y ≠ d := fun hy hd =>
    ⟨fun h => (P.off _ _ hy).1 (h ▸ hd), fun h => (P.off _ _ hy).2 (h ▸ hd)⟩
  -- the places of the two squares are different
  have d1 : ∀ u, u = a ∨ u = b → u + s + s ≠ b + s ∧ u + s + s ≠ ν r₂ b + s := by
    rintro u (rfl | rfl)
    · exact ⟨fun h => ab (by simpa using congrArg (cls s) h),
        fun h => ac (by simpa using (congrArg (cls s) h).symm)⟩
    · exact ⟨fun h => s3.1 (by simpa using h),
        fun h => bc (by simpa using (congrArg (cls s) h).symm)⟩
  have dz := d1 z (by rcases hz with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
  have dz' := d1 (ν r₁ z) (by rcases hz with ⟨-, h⟩ | ⟨-, h, -⟩ <;> simp [h])
  have lab : ∀ y ∈ C r₁, L r₁ y ≠ L r₁ (z + s + s) := fun y hy h => P.lab r₁ y hy (by
    rw [h, (H r₁).add, (H r₁).add, lz, ← (H r₁).add, ← (H r₁).add]; simp [keepTours])
  have lab' : ∀ y ∈ C r₂, L r₂ y ≠ L r₂ (b + s) := fun y hy h => P.lab r₂ y hy (by
    rw [h]; simp [keepTours])
  have lab2 : r₂ = r₁ → L r₂ (z + s + s) ≠ L r₂ (b + s) := by
    rintro rfl h
    rw [(H r₂).add, (H r₂).add, (H r₂).add, lz, la, add_eq_left] at h
    have := (ZMod.natCast_eq_zero_iff 1 (g r₂)).1 (by simpa using h)
    have := Nat.le_of_dvd one_pos this
    omega
  have mem : ∀ {r y}, y ∈ add (add C r₁ (z + s + s)) r₂ (b + s) r ↔
      (y ∈ C r ∨ r = r₁ ∧ y = z + s + s) ∨ r = r₂ ∧ y = b + s := by simp [mem_add]
  -- the square at `b + s` is not above or below another one
  have bC : b ∉ C r₂ := fun h => by
    rcases hz with ⟨rfl, h'⟩ | ⟨rfl, -, h'⟩
    · exact (P.ns _ _ _ h _ zC).2.1 h'.symm
    · exact h' ((P.ns _ _ _ h _ zC).1 rfl)
  have zb : r₂ = r₁ → cls s z ≠ cls s b := fun e => by
    rcases hz with ⟨rfl, -⟩ | ⟨-, -, h⟩
    exacts [ab, (h e).elim]
  refine ⟨add (add C r₁ (z + s + s)) r₂ (b + s), ?_, fun r y hy hy' => ?_, ?_, fun r => ?_, ?_⟩
  · refine NoShared.add_square (NoShared.add_square P.ns ?_ fun r y hy => ?_) ?_ fun r y hy => ?_
    · rw [nz]; intro h
      have h' : z = ν r₁ z := add_left_injective s (add_left_injective s h)
      exact (P.ns _ _ _ zC _ zC).2.1 h'
    · rw [nz]
      exact ⟨(offD hy z2).1, (offD hy z3).1, (offD hy z2).2, (offD hy z3).2⟩
    · rw [nb]; exact fun h => bc (by rw [add_left_injective s h.symm])
    · rw [nb]
      rcases mem_add.1 hy with h | ⟨e, h⟩
      · exact ⟨(offD h k3).1, (offD h k5).1, (offD h k3).2, (offD h k5).2⟩
      · subst e h; rw [nz]; exact ⟨dz.1, dz.2, dz'.1, dz'.2⟩
  · rcases mem.1 hy with (h | ⟨e, h⟩) | ⟨e, h⟩ <;> rcases mem.1 hy' with (h' | ⟨e', h'⟩) | ⟨e', h'⟩
    · exact P.free s3.1 r y h h'
    · exact (offD h z1).1 (add_left_injective s h')
    · subst e'; exact bC (add_left_injective s h' ▸ h)
    · subst e h
      have := P.base r h' zC (by simp only [cs])
      exact s3.2.2 (by simpa [add_assoc] using this)
    · subst h; exact s3.1 (by simpa using h')
    · subst h; exact zb (e'.symm.trans e) (by simpa using congrArg (cls s) h')
    · subst h; exact (offD h' k4).1 rfl
    · subst h; exact zb (e.symm.trans e') (by simpa using (congrArg (cls s) h').symm)
    · subst h; exact s3.1 (by simpa using h')
  · refine fun r => injOn_add (f := L) (fun r => injOn_add (f := L) P.inj lab r) (fun y hy => ?_) r
    rcases mem_add.1 hy with h | ⟨e, h⟩
    · exact lab' y h
    · subst h; exact lab2 e
  · have n1 : z + s + s ∉ C r₁ := fun h => (offD h z2).1 rfl
    have n2 : b + s ∉ add C r₁ (z + s + s) r₂ := fun h => by
      rcases mem_add.1 h with h | ⟨-, h⟩
      exacts [(offD h k3).1 rfl, dz.1 h.symm]
    rw [congrFun (card_add n2) r]
    by_cases h2 : r = r₂
    · subst h2
      rw [Function.update_self, congrFun (card_add n1) r]
      by_cases h1 : r = r₁
      · subst h1; simp
      · simp [h1]
    · rw [Function.update_of_ne h2, congrFun (card_add n1) r]
      by_cases h1 : r = r₁
      · subst h1; simp [h2]
      · simp [h1, h2]
  · refine one.absorb (a := a) (b := b) (c := ν r₂ b + s) P.ns ⟨s3.1, s3.2.1⟩ ab (by rwa [cs])
      (by rwa [cs]) ⟨r₁, edge⟩ ⟨r₁, ?_⟩ ⟨r₂, Or.inl ⟨mem.2 (Or.inr ⟨rfl, rfl⟩), nb⟩⟩
      (fun r y hy => mem.2 (Or.inl (Or.inl hy))) (fun y h h1 h2 h3 h4 r => ⟨fun h' => ?_,
        fun h' => ?_⟩) fun y hy r => ?_
    · have := mem.2 (Or.inl (Or.inr ⟨rfl, rfl⟩) :
        (z + s + s ∈ C r₁ ∨ r₁ = r₁ ∧ z + s + s = z + s + s) ∨ r₁ = r₂ ∧ z + s + s = b + s)
      rcases hz with ⟨rfl, h⟩ | ⟨rfl, h, -⟩ <;> rw [h] at nz
      exacts [Or.inl ⟨this, nz⟩, Or.inr ⟨this, nz⟩]
    · rcases mem.1 h' with (h5 | ⟨-, h5⟩) | ⟨-, h5⟩
      · exact (h r).1 h5
      · rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [h1 h5, h2 h5]
      · exact h3 h5
    · rcases mem.1 h' with (h' | ⟨e, h'⟩) | ⟨e, h'⟩
      · exact (h r).2 h'
      · rw [Equiv.symm_apply_eq, e, nz] at h'
        rcases hz with ⟨-, e⟩ | ⟨-, e, -⟩ <;> rw [e] at h'
        exacts [h2 h', h1 h']
      · rw [Equiv.symm_apply_eq, e, nb] at h'; exact h4 h'
    · have : y ∈ keep s ν r₂ a b := by
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
      exact ⟨fun h => (offD h this).1 rfl, fun h => (offD h this).2 (by simp)⟩

end LiftedTours
