module

public import Mathlib.GroupTheory.Index
public import KnownResultsPaperLib.Combinatorics.Graph.ColourSwitch

/-!
# Two Hamilton cycles that cross between two classes

`a` and `b` are two steps that generate a commutative group. The two colours of `ColourSwitch.lean`,
`switched a b S` and `switched b a S`, are one cycle each. `I` is a subgroup with two classes. Each
cycle has to go from one class to the other, and there are only two ways to do it.

* `Mixed`: from `I`, some step out of `I` is sometimes an edge of one colour and sometimes an edge
  of the other.
* `Plain`: one colour has all the edges of one step, and the other all those of the other step. Both
  steps leave `I`, and each of them generates the group.
* **`mixed_or_plain`**: one of the two holds.
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {a b : A} {S : Set A} {I : AddSubgroup A}
  {C D : SimpleGraph A}

/-- From `I`, the step `s` out of `I` is an edge of `C` at one point and of `D` at another. -/
def Mixed (I : AddSubgroup A) (C D : SimpleGraph A) : Prop :=
  ∃ s ∉ I, (∃ x ∈ I, C.Adj x (x + s)) ∧ (∃ x ∈ I, D.Adj x (x + s)) ∧
    ∀ x ∈ I, C.Adj x (x + s) ∨ D.Adj x (x + s)

/-- `C` has all the edges of one step and `D` all the edges of another. -/
def Plain (I : AddSubgroup A) (C D : SimpleGraph A) : Prop :=
  ∃ a ∉ I, ∃ b ∉ I, (∀ x, C.Adj x (x + a)) ∧ (∀ x, D.Adj x (x + b)) ∧
    (∀ x, x ∈ AddSubgroup.zmultiples a) ∧ ∀ x, x ∈ AddSubgroup.zmultiples b

theorem Mixed.symm (h : Mixed I C D) : Mixed I D C :=
  let ⟨s, hs, h1, h2, h3⟩ := h; ⟨s, hs, h2, h1, fun x hx => (h3 x hx).symm⟩

theorem Plain.symm (h : Plain I C D) : Plain I D C :=
  let ⟨a, ha, b, hb, h1, h2, h3, h4⟩ := h; ⟨b, hb, a, ha, h2, h1, h4, h3⟩

omit [AddCommGroup A] in
/-- What does not change along the edges of a connected graph holds everywhere. -/
theorem of_connected (h : C.Connected) {Q : A → Prop} (hQ : ∀ x y, C.Adj x y → Q x → Q y) {x : A}
    (hx : Q x) (y : A) : Q y := by
  obtain ⟨w⟩ := h.preconnected x y
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (hQ _ _ h hx)

/-- A step that joins everything generates. -/
theorem mem_zmultiples_of_connected (h : C.Connected) {u : A}
    (hu : ∀ x y, C.Adj x y → y = x + u ∨ y = x - u) (x : A) : x ∈ AddSubgroup.zmultiples u := by
  have hu' := AddSubgroup.mem_zmultiples u
  refine of_connected h (Q := (· ∈ AddSubgroup.zmultiples u)) (fun x y e hx => ?_)
    (zero_mem _) x
  rcases hu _ _ e with rfl | rfl
  exacts [add_mem hx hu', sub_mem hx hu']

/-- The edges of step `a` cannot all have one colour from one class of `I` and all the other colour
from the other class: one colour would fall into tours of four edges. -/
theorem not_alternate (st : Steps a b) (hS : Valid a b S) (hD : (switched b a S).Connected)
    {P : A → Prop} (hP : ∀ x, P (x + a) ↔ ¬ P x)
    (hb : (∀ x, P (x + b) ↔ P x) ∨ ∀ x, P (x + b) ↔ ¬ P x) (h1 : ∀ x, P x → x ∉ S ∧ x - b ∉ S)
    (h2 : ∀ x, ¬ P x → x ∈ S ∨ x - b ∈ S) : False := by
  have b0 := st.symm.left_ne
  obtain ⟨s, hs⟩ : ∃ s, s ∈ S := by
    by_cases h : P 0
    · rcases h2 (0 + a) ((hP 0).not.2 (not_not.2 h)) with h | h <;> exact ⟨_, h⟩
    · rcases h2 0 h with h | h <;> exact ⟨_, h⟩
  have ps : ¬ P s := fun h => (h1 s h).1 hs
  rcases hb with hb | hb
  swap
  · have := (h1 (s + b) ((hb s).2 ps)).2
    rw [add_sub_cancel_right] at this
    exact this hs
  have out : ∀ {x}, P x → x ∉ S := fun h => (h1 _ h).1
  have hP' : ∀ x, P (x - a) ↔ ¬ P x := fun x => by
    have := hP (x - a); rw [sub_add_cancel] at this; tauto
  have p1 : ¬ P (s + b) := (hb s).not.2 ps
  have p2 : ¬ P (s + b + b) := (hb _).not.2 p1
  have s1 : s + b ∉ S := (hS s hs).2
  have s2 : s + b + b ∈ S := (h2 _ p2).resolve_right (by rwa [add_sub_cancel_right])
  -- a tour of four edges
  have key := of_connected hD (Q := fun x => x = s + b ∨ x = s + b + b ∨ x = s + b + a ∨
    x = s + b + b + a) ?_ (x := s + b) (Or.inl rfl) s
  · rcases key with h | h | h | h
    · exact b0 (by simpa using h)
    · exact st.right (by simpa [add_assoc] using h)
    · exact ps (h ▸ (hP _).2 p1)
    · exact ps (h ▸ (hP _).2 p2)
  · intro x y h
    rw [switched_adj st.symm] at h
    rintro (rfl | rfl | rfl | rfl)
    · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, h | h⟩
      · tauto
      · tauto
      · exact absurd hs (by rwa [add_sub_cancel_right] at h)
      · exact absurd h (out ((hP' _).2 p1))
      · rw [show s + b - a - b = s - a by abel] at h
        exact absurd h (out ((hP' _).2 ps))
    · rcases h with ⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h | h⟩
      · exact absurd s2 h
      · tauto
      · simp
      · exact absurd h (out ((hP' _).2 p2))
      · rw [show s + b + b - a - b = s + b - a by abel] at h
        exact absurd h (out ((hP' _).2 p1))
    · rcases h with ⟨rfl, -⟩ | ⟨-, h | h⟩ | ⟨-, -, h⟩ | ⟨rfl, -⟩
      · right; right; right; abel
      · exact absurd h (out ((hP _).2 p1))
      · rw [show s + b + a - b = s + a by abel] at h
        exact absurd h (out ((hP _).2 ps))
      · rw [show s + b + a - b - a = s by abel] at h
        exact absurd hs h
      · simp
    · rcases h with ⟨-, -, h⟩ | ⟨-, h | h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [add_sub_cancel_right] at h
        exact absurd s2 h
      · exact absurd h (out ((hP _).2 p2))
      · rw [show s + b + b + a - b = s + b + a by abel] at h
        exact absurd h (out ((hP _).2 p1))
      · right; right; left; abel
      · simp

/-- The case where the step `a` leaves `I`. -/
theorem mixed_or_plain_of_left (st : Steps a b) (hS : Valid a b S)
    (hC : (switched a b S).Connected) (hD : (switched b a S).Connected) (hI : I.index = 2)
    (ha : a ∉ I) : Mixed I (switched a b S) (switched b a S) ∨
      Plain I (switched a b S) (switched b a S) := by
  have two : ∀ {x y}, x + y ∈ I ↔ (x ∈ I ↔ y ∈ I) := AddSubgroup.add_mem_iff_of_index_two hI
  have ma : ∀ x, x + a ∈ I ↔ x ∉ I := fun x => by rw [two]; tauto
  have out : ∀ {u}, (∀ x, x ∈ AddSubgroup.zmultiples u) → u ∉ I := fun h hu => ha
    ((AddSubgroup.zmultiples_le_of_mem hu) (h a))
  let P : A → Prop := fun x => x ∉ S ∧ x - b ∉ S
  have pC : ∀ {x}, P x → (switched a b S).Adj x (x + a) := fun h => adj_left st h.1 h.2
  have pD : ∀ {x}, ¬ P x → (switched b a S).Adj x (x + a) := fun h => adj_right st.symm (by
    simp only [P] at h; tauto)
  -- the same colour from every point of a class, or both
  have class1 : Mixed I (switched a b S) (switched b a S) ∨ (∀ x ∈ I, P x) ∨ ∀ x ∈ I, ¬ P x := by
    by_contra! ⟨h, ⟨x, hx, h1⟩, y, hy, h2⟩
    exact h ⟨a, ha, ⟨y, hy, pC h2⟩, ⟨x, hx, pD h1⟩, fun z _ => (em (P z)).imp pC pD⟩
  have class2 : Mixed I (switched a b S) (switched b a S) ∨ (∀ x ∉ I, P x) ∨ ∀ x ∉ I, ¬ P x := by
    by_contra! ⟨h, ⟨x, hx, h1⟩, y, hy, h2⟩
    have back : ∀ {E : SimpleGraph A} {z}, E.Adj z (z + a) → E.Adj (z + a) (z + a + -a) :=
      fun h => by rw [add_neg_cancel_right]; exact h.symm
    refine h ⟨-a, by simpa using ha, ⟨y + a, (ma y).2 hy, back (pC h2)⟩,
      ⟨x + a, (ma x).2 hx, back (pD h1)⟩, fun z _ => ?_⟩
    have := (em (P (z + -a))).imp (fun h => (pC h).symm) fun h => (pD h).symm
    rwa [neg_add_cancel_right] at this
  have step : (∀ x, x + b ∈ I ↔ x ∈ I) ∨ ∀ x, x + b ∈ I ↔ x ∉ I := by
    by_cases hb : b ∈ I
    · exact Or.inl fun x => by rw [two]; tauto
    · exact Or.inr fun x => by rw [two]; tauto
  rcases class1 with h | h
  · exact Or.inl h
  rcases class2 with h' | h'
  · exact Or.inl h'
  right
  rcases h with h | h <;> rcases h' with h' | h'
  · -- nothing is switched
    have all : ∀ x, x ∉ S ∧ x - b ∉ S := fun x => by
      by_cases hx : x ∈ I
      exacts [h x hx, h' x hx]
    have g1 := mem_zmultiples_of_connected hC (u := a) fun x y e => by
      rcases (switched_adj st).1 e with ⟨e, -⟩ | ⟨-, e | e⟩ | ⟨e, -⟩ | ⟨-, e | e⟩
      exacts [Or.inl e, absurd e (all _).1, absurd e (all _).1, Or.inr e, absurd e (all _).1,
        absurd e (all _).1]
    have g2 := mem_zmultiples_of_connected hD (u := b) fun x y e => by
      rcases (switched_adj st.symm).1 e with ⟨e, -⟩ | ⟨-, e | e⟩ | ⟨e, -⟩ | ⟨-, e | e⟩
      exacts [Or.inl e, absurd e (all _).1, absurd e (all _).1, Or.inr e, absurd e (all _).1,
        absurd e (all _).1]
    exact ⟨a, ha, b, out g2, fun x => pC (all x),
      fun x => adj_left st.symm (all x).1 (all _).1, g1, g2⟩
  · refine (not_alternate st hS hD (P := (· ∈ I)) ma step (fun x hx => h x hx) fun x hx => ?_).elim
    have := h' x hx
    simp only [P] at this
    tauto
  · refine (not_alternate st hS hD (P := (· ∉ I)) (fun x => by rw [ma])
      (step.imp (fun h x => (h x).not) fun h x => (h x).not)
      (fun x hx => h' x hx) fun x hx => ?_).elim
    have := h x (not_not.1 hx)
    simp only [P] at this
    tauto
  · -- every edge of step `a` is given away
    have all : ∀ x, x ∈ S ∨ x - b ∈ S := fun x => by
      have : ¬ P x := by
        by_cases hx : x ∈ I
        exacts [h x hx, h' x hx]
      simp only [P] at this
      tauto
    have all' : ∀ x, x ∈ S ∨ x - a ∈ S := fun x => by
      by_contra! ⟨h1, h2⟩
      have h3 := (all x).resolve_left h1
      have h4 := (all (x - a)).resolve_left h2
      have := (hS _ h4).1
      rw [show x - a - b + a = x - b by abel] at this
      exact this h3
    have g1 := mem_zmultiples_of_connected hC (u := b) fun x y e => by
      rcases (switched_adj st).1 e with ⟨-, e, e'⟩ | ⟨e, -⟩ | ⟨-, e, e'⟩ | ⟨e, -⟩
      exacts [((all _).elim e e').elim, Or.inl e, ((all _).elim e e').elim, Or.inr e]
    have g2 := mem_zmultiples_of_connected hD (u := a) fun x y e => by
      rcases (switched_adj st.symm).1 e with ⟨-, e, e'⟩ | ⟨e, -⟩ | ⟨-, e, e'⟩ | ⟨e, -⟩
      exacts [((all' _).elim e e').elim, Or.inl e, ((all' _).elim e e').elim, Or.inr e]
    exact ⟨b, out g1, a, ha, fun x => adj_right st (all' x), fun x => adj_right st.symm (all x),
      g1, g2⟩

/-- **Two cycles that cross.** The steps `a` and `b` generate the group, and `I` is a subgroup with
two classes. -/
theorem mixed_or_plain (st : Steps a b) (gen : AddSubgroup.closure {a, b} = ⊤) (hS : Valid a b S)
    (hC : (switched a b S).Connected) (hD : (switched b a S).Connected) (hI : I.index = 2) :
    Mixed I (switched a b S) (switched b a S) ∨ Plain I (switched a b S) (switched b a S) := by
  by_cases ha : a ∈ I
  · have hb : b ∉ I := fun hb => by
      have : AddSubgroup.closure {a, b} ≤ I := by
        rw [AddSubgroup.closure_le]
        rintro x (rfl | rfl)
        exacts [ha, hb]
      rw [gen, top_le_iff] at this
      rw [this, AddSubgroup.index_top] at hI
      omega
    exact (mixed_or_plain_of_left st.symm hS.symm hD hC hI hb).imp Mixed.symm Plain.symm
  · exact mixed_or_plain_of_left st hS hC hD hI ha

end ColourSwitch
