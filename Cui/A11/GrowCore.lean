module

public import Cui.A11.TreeInverse

/-!
# From local legal moves to all through-trees

L r U V permits the rectangle with r digits left. A Move admits every
actual child and designates one of them. Successor moves give a tree
with controlled visits. Predecessor moves graft any specified legal
rectangle into a complete tree for this particular column.
-/

@[expose] public section

namespace A11.Grow
open Finset Tree

variable {X Y 𝕜 : Type*} [Field 𝕜] [Fintype X] [Fintype Y] {K : Matrix X Y 𝕜} {y : Y}
    {L : ℕ → Finset X → Finset Y → Prop} {d r : ℕ} {odd : Prop}
    {U A : Finset X} {V B : Finset Y}

structure Move (K : Matrix X Y 𝕜) (y : Y) (odd : Prop)
    (ok : Finset X → Finset Y → Prop) (U : Finset X) (V : Finset Y)
    (A : Finset X) (B : Finset Y) where
  n : ℕ
  hn : n ≠ 0
  ho : odd → Odd n
  digit : X → Fin n
  mono : V ⊆ B
  phase : Phase K y U V B digit
  all : ∀ i, ok (U.filter fun x ↦ digit x = i) B
  chosen : ∃ i, U.filter (fun x ↦ digit x = i) = A

structure Machine (K : Matrix X Y 𝕜) (y : Y) (odd : Prop) (d : ℕ)
    (L : ℕ → Finset X → Finset Y → Prop) : Prop where
  root : L d univ {y}
  top : ∀ U V, L d U V → U = univ ∧ V = {y}
  bound : ∀ r U V, L r U V → r ≤ d
  leaf : ∀ U V, L 0 U V → ∃ x, U = {x} ∧ V = univ
  advance : ∀ r U V, L (r+1) U V →
    ∃ A B, Nonempty (Move K y odd (L r) U V A B)
  retreat : ∀ r A B, r < d → L r A B →
    ∃ U V, L (r+1) U V ∧ Nonempty (Move K y odd (L r) U V A B)

theorem Machine.progress (g : Machine K y odd d L) : Progress K y L := by
  refine ⟨g.leaf, ?_⟩
  intro r U V h
  obtain ⟨A,B,⟨m⟩⟩ := g.advance r U V h
  exact ⟨m.n,m.digit,B,m.hn,m.mono,m.phase,m.all⟩

/-- Keep all admissibility witnesses, including those on branches not
selected by a prescribed endpoint. -/
theorem Machine.build (g : Machine K y odd d L) (h : L r U V) :
    ∃ t : Node K y U V, (odd → t.oddBranches) ∧
      ∀ A B, t.visits A B → ∃ k, L k A B := by
  induction r generalizing U V with
  | zero =>
    obtain ⟨x,rfl,rfl⟩ := g.leaf U V h
    refine ⟨.leaf x, fun _ ↦ by rw [Node.oddBranches]; trivial, ?_⟩
    intro A B hv
    rw [Node.visits] at hv
    rcases hv with ⟨rfl,rfl⟩
    exact ⟨0,h⟩
  | succ r ih =>
    obtain ⟨A,B,⟨m⟩⟩ := g.advance r U V h
    choose child hc using fun i ↦ ih (m.all i)
    refine ⟨.split U V B m.n m.hn m.digit m.mono m.phase child,?_,?_⟩
    · intro ho
      rw [Node.oddBranches]
      exact ⟨m.ho ho,fun i ↦ (hc i).1 ho⟩
    · intro P Q hv
      rw [Node.visits] at hv
      rcases hv with ⟨rfl,rfl⟩ | ⟨i,hi⟩
      · exact ⟨r+1,h⟩
      · exact (hc i).2 P Q hi

/-- The predecessor induction goes from the nominated rectangle back
to the root. It never asks one tree to contain all rectangles. -/
theorem Machine.through (g : Machine K y odd d L) (h : L r A B) :
    ∃ t : Node K y univ {y}, t.visits A B := by
  suffices ∀ n i U V, d ≤ i+n → L i U V → Route K y L A B i U V →
      ∃ t : Node K y univ {y}, t.visits A B from
    this d r A B (by omega) h (.stop r h)
  intro n
  induction n with
  | zero =>
    intro i U V hn hi path
    have := g.bound i U V hi
    have e : i = d := by omega
    subst i
    obtain ⟨rfl,rfl⟩ := g.top U V hi
    exact path.build g.progress
  | succ n ih =>
    intro i U V hn hi path
    by_cases low : i < d
    · obtain ⟨P,Q,hp,⟨m⟩⟩ := g.retreat i U V low hi
      obtain ⟨j,hj⟩ := m.chosen
      exact ih (i+1) P Q (by omega) hp
        (.step i P Q V m.n m.hn m.digit m.mono m.phase hp m.all j (by rw [hj]; exact path))
    have := g.bound i U V hi
    have e : i = d := by omega
    subst i
    obtain ⟨rfl,rfl⟩ := g.top U V hi
    exact path.build g.progress

end A11.Grow

