module

public import MusicConjectures.Paths.BundleParents

/-!
# Exchanges of squares between any three cycles and a step

`s` is a step in a finite commutative group, `C 0`, `C 1` and `C 2` are three graphs with two
neighbours everywhere, without a common edge. A square has two edges `a`–`ν a` and
`a + s`–`ν a + s` in one of them, and two edges of `s`, at `a` and at `ν a`. It exchanges the first
two for the last two. In `BundleParents.lean` the three graphs are lifted from the classes modulo
`s`; nothing of the kind is asked here.

* `rung`, `post`: the edges that the squares take from `C r`, and those that they give to it.
* **`isHamiltonDecomposableInto`**: if no two squares share an edge, and `s` and each `C r` are in
  one piece after the exchanges, there are four Hamilton cycles. "In one piece" is said with
  functions to `Bool` that do not change along the edges.

Squares that exchange edges with a step are those of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace FreeSquares

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] {s : A}

/-- The edges of the squares on the side of the cycle. -/
def rung (s : A) (ν : A → A) (B : Finset A) : SimpleGraph A :=
  fromRel fun v w => ∃ a ∈ B, v = a ∧ w = ν a ∨ v = a + s ∧ w = ν a + s

/-- The edges of the squares on the side of `s`. -/
def post (s : A) (ν : A → A) (B : Finset A) : SimpleGraph A :=
  fromRel fun v w => w = v + s ∧ ∃ a ∈ B, v = a ∨ v = ν a

/-- `s` has two edges everywhere. -/
theorem encard_step (two : s + s ≠ 0) (v : A) :
    ((circulantGraph {s}).neighborSet v).encard = 2 := by
  have s0 : s ≠ 0 := fun h => two (by rw [h, add_zero])
  rw [show (circulantGraph {s}).neighborSet v = {v + s, v - s} from
    Set.ext fun w => by rw [mem_neighborSet, step_adj s0]; rfl, Set.encard_pair]
  intro h
  refine two ?_
  have : v + s + s = v := by rw [h]; abel
  rw [add_assoc] at this
  simpa using this

section adj

variable {ν : Equiv.Perm A} {B : Finset A}

theorem post_adj (s0 : s ≠ 0) {v w : A} : (post s ν B).Adj v w ↔
    (w = v + s ∧ ∃ a ∈ B, v = a ∨ v = ν a) ∨ (w = v - s ∧ ∃ a ∈ B, v = a + s ∨ v = ν a + s) := by
  rw [post, fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨rfl, a, ha, h⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨by abel, a, ha, by simpa using h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, a, ha, h⟩)
    · exact ⟨by simpa using s0, Or.inl ⟨rfl, h⟩⟩
    · refine ⟨by simpa [sub_eq_add_neg] using s0, Or.inr ⟨by abel, a, ha, ?_⟩⟩
      rcases h with rfl | rfl
      exacts [Or.inl (by abel), Or.inr (by abel)]

theorem rung_adj (ne : ∀ a ∈ B, a ≠ ν a) {v w : A} : (rung s ν B).Adj v w ↔
    (∃ a ∈ B, v = a ∧ w = ν a ∨ v = ν a ∧ w = a) ∨
      ∃ a ∈ B, v = a + s ∧ w = ν a + s ∨ v = ν a + s ∧ w = a + s := by
  rw [rung, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨a, ha, h | h⟩ | ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    exacts [Or.inl ⟨a, ha, Or.inl h⟩, Or.inr ⟨a, ha, Or.inl h⟩, Or.inl ⟨a, ha, Or.inr ⟨h2, h1⟩⟩,
      Or.inr ⟨a, ha, Or.inr ⟨h2, h1⟩⟩]
  · rintro (⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨ne _ ha, Or.inl ⟨_, ha, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨(ne _ ha).symm, Or.inr ⟨_, ha, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simpa using ne _ ha, Or.inl ⟨_, ha, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simpa using (ne _ ha).symm, Or.inr ⟨_, ha, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- At a place, the squares take as many edges as they give. -/
theorem encard_eq (two : s + s ≠ 0) (ne : ∀ a ∈ B, a ≠ ν a)
    (ns : ∀ a ∈ B, ∀ b ∈ B, a ≠ ν b)
    (free : ∀ a ∈ B, ∀ b ∈ B, s(a, ν a) ≠ s(b + s, ν b + s)) (v : A) :
    ((rung s ν B).neighborSet v).encard = ((post s ν B).neighborSet v).encard := by
  have s0 : s ≠ 0 := fun h => two (by rw [h, add_zero])
  -- the partner of a place in the squares that start there
  have low : ∀ x, (∃ a ∈ B, x = a ∨ x = ν a) →
      ∃ p, (∀ w, (∃ a ∈ B, x = a ∧ w = ν a ∨ x = ν a ∧ w = a) ↔ w = p) ∧
        ∃ a ∈ B, s(x, p) = s(a, ν a) := by
    rintro x ⟨a, ha, rfl | rfl⟩
    · refine ⟨ν x, fun w => ⟨?_, fun h => ⟨x, ha, Or.inl ⟨rfl, h⟩⟩⟩, x, ha, rfl⟩
      rintro ⟨b, hb, ⟨rfl, rfl⟩ | ⟨h, rfl⟩⟩
      exacts [rfl, absurd h (ns _ ha _ hb)]
    · refine ⟨a, fun w => ⟨?_, fun h => ⟨a, ha, Or.inr ⟨rfl, h⟩⟩⟩, a, ha, Sym2.eq_swap⟩
      rintro ⟨b, hb, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      exacts [absurd h.symm (ns _ hb _ ha), (ν.injective h).symm]
  have R : (rung s ν B).neighborSet v = {w | (∃ a ∈ B, v = a ∧ w = ν a ∨ v = ν a ∧ w = a) ∨
      ∃ a ∈ B, v - s = a ∧ w - s = ν a ∨ v - s = ν a ∧ w - s = a} := Set.ext fun w => by
    rw [mem_neighborSet, rung_adj ne]
    simp only [sub_eq_iff_eq_add, Set.mem_ofPred_eq]
  have P : (post s ν B).neighborSet v = {w | (w = v + s ∧ ∃ a ∈ B, v = a ∨ v = ν a) ∨
      (w = v - s ∧ ∃ a ∈ B, v - s = a ∨ v - s = ν a)} := Set.ext fun w => by
    rw [mem_neighborSet, post_adj s0]
    simp only [sub_eq_iff_eq_add, Set.mem_ofPred_eq]
  have pm : v + s ≠ v - s := fun h => by
    refine two ?_
    have : v + s + s = v := by rw [h]; abel
    rw [add_assoc] at this
    simpa using this
  have none : ∀ x, (¬ ∃ a ∈ B, x = a ∨ x = ν a) →
      ∀ w, ¬ ∃ a ∈ B, x = a ∧ w = ν a ∨ x = ν a ∧ w = a :=
    fun x h w ⟨a, ha, h'⟩ => h ⟨a, ha, h'.imp And.left And.left⟩
  rw [R, P]
  by_cases h1 : ∃ a ∈ B, v = a ∨ v = ν a <;> by_cases h2 : ∃ a ∈ B, v - s = a ∨ v - s = ν a
  · obtain ⟨p, hp, a, ha, e⟩ := low _ h1
    obtain ⟨q, hq, b, hb, e'⟩ := low _ h2
    simp only [hp, hq, h1, h2, and_true]
    simp only [sub_eq_iff_eq_add]
    rw [show {w | w = p ∨ w = q + s} = {p, q + s} from rfl,
      show {w | w = v + s ∨ w = v - s} = {v + s, v - s} from rfl, Set.encard_pair pm,
      Set.encard_pair]
    rintro rfl
    exact free a ha b hb (e.symm.trans (by simpa using congrArg (Sym2.map (· + s)) e'))
  · obtain ⟨p, hp, -⟩ := low _ h1
    simp only [hp, h1, h2, none _ h2, and_true, and_false, or_false]
    rw [Set.ofPred_eq_eq_singleton, Set.ofPred_eq_eq_singleton, Set.encard_singleton,
      Set.encard_singleton]
  · obtain ⟨p, hp, -⟩ := low _ h2
    simp only [hp, h1, h2, none _ h1, and_true, and_false, false_or]
    simp only [sub_eq_iff_eq_add]
    rw [Set.ofPred_eq_eq_singleton, Set.ofPred_eq_eq_singleton, Set.encard_singleton,
      Set.encard_singleton]
  · simp only [h1, h2, none _ h1, none _ h2, and_false, or_false]

end adj

/-- **Exchanges of squares** between three graphs `C r` and the step `s`. -/
theorem isHamiltonDecomposableInto [Finite A] {G : SimpleGraph A} {C : Fin 3 → SimpleGraph A}
    (two : s + s ≠ 0) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (dis : ∀ r r', r ≠ r' → Disjoint (C r) (C r'))
    (disS : ∀ r, Disjoint (C r) (circulantGraph {s}))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (C r).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {ν : Fin 3 → Equiv.Perm A} {B : Fin 3 → Finset A}
    (on : ∀ r, ∀ a ∈ B r, (C r).Adj a (ν r a) ∧ (C r).Adj (a + s) (ν r a + s))
    (free : ∀ r, ∀ a ∈ B r, ∀ b ∈ B r, s(a, ν r a) ≠ s(b + s, ν r b + s)) (ns : NoShared ν B)
    (one : ∀ r, ∀ β : A → Bool, (∀ a ∈ B r, β a = β (a + s) ∧ β (ν r a) = β (ν r a + s)) →
      (∀ v w, (C r).Adj v w → (∀ a ∈ B r, s(v, w) ≠ s(a, ν r a) ∧ s(v, w) ≠ s(a + s, ν r a + s)) →
        β v = β w) → ∀ v w, β v = β w)
    (all : StepOne s ν B) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  have s0 : s ≠ 0 := fun h => two (by rw [h, add_zero])
  have ne : ∀ r, ∀ a ∈ B r, a ≠ ν r a := fun r a ha => (on r a ha).1.ne
  -- a graph is in one piece when such functions are constant
  have conn : ∀ K : SimpleGraph A, (∀ β : A → Bool, (∀ v w, K.Adj v w → β v = β w) →
      ∀ v w, β v = β w) → K.Connected := fun K h => by
    refine (connected_iff _).2 ⟨fun v w => ?_, ⟨0⟩⟩
    have := h (fun a => decide (K.Reachable v a)) (fun a b hab => decide_eq_decide.2
      ⟨fun h' => h'.trans hab.reachable, fun h' => h'.trans hab.symm.reachable⟩) v w
    exact (decide_eq_decide.1 this).1 (Reachable.refl v)
  have twice : ∀ g : A, g + s + s ≠ g := fun g h => two (by
    rw [add_assoc] at h; simpa using h)
  refine LayerStages.isHamiltonDecomposableInto_of_exchange (S := circulantGraph {s}) (A := C)
    (g := fun r => rung s (ν r) (B r)) (t := fun r => post s (ν r) (B r)) (encard_step two) deg
    dis disS (fun r v w h => ?_) (fun r v w h => ?_) (fun r r' hr => ?_)
    (fun r => encard_eq two (ne r) (fun a ha b hb => (ns r r a ha b hb).2.1) (free r)) hG
    (fun r => conn _ fun β h => one r β (fun a ha => ⟨h _ _ (Or.inr ?_), h _ _ (Or.inr ?_)⟩)
      fun v w hvw no => h _ _ (Or.inl ⟨hvw, fun h' => ?_⟩))
    (conn _ fun β h => all β (fun r a ha => ⟨h _ _ (Or.inr ?_), h _ _ (Or.inr ?_)⟩) fun a no =>
      (h _ _ (Or.inl ⟨(step_adj s0).2 (Or.inl rfl), fun h' => ?_⟩)).symm)
  · rcases (rung_adj (ne r)).1 h with ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [(on r _ ha).1, (on r _ ha).1.symm, (on r _ ha).2, (on r _ ha).2.symm]
  · rw [step_adj s0]
    exact ((post_adj s0).1 h).imp And.left And.left
  · rw [disjoint_left]
    intro v w h1 h2
    rw [post_adj s0] at h1 h2
    have key : ∀ x, (∃ a ∈ B r, x = a ∨ x = ν r a) → ¬ ∃ a ∈ B r', x = a ∨ x = ν r' a := by
      rintro x ⟨a, ha, h⟩ ⟨b, hb, h'⟩
      have n1 := ns r r' a ha b hb
      have n2 := ns r' r b hb a ha
      rcases h with rfl | rfl <;> rcases h' with h' | h'
      exacts [hr (n1.1 h'), n1.2.1 h', n2.2.1 h'.symm, hr (n1.2.2 h')]
    have shift : ∀ r, (∃ a ∈ B r, v = a + s ∨ v = ν r a + s) →
        ∃ a ∈ B r, v - s = a ∨ v - s = ν r a := fun r ⟨a, ha, h⟩ =>
      ⟨a, ha, by simpa only [sub_eq_iff_eq_add] using h⟩
    have pm : v + s ≠ v - s := fun h => twice (v - s) (by rw [sub_add_cancel, h])
    rcases h1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases h2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
    exacts [key _ h1 h2, pm (e1.symm.trans e2), pm (e2.symm.trans e1),
      key _ (shift r h1) (shift r' h2)]
  · exact (post_adj s0).2 (Or.inl ⟨rfl, a, ha, Or.inl rfl⟩)
  · exact (post_adj s0).2 (Or.inl ⟨rfl, a, ha, Or.inr rfl⟩)
  · rcases (rung_adj (ne r)).1 h' with ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [(no _ ha).1 rfl, (no _ ha).1 Sym2.eq_swap, (no _ ha).2 rfl, (no _ ha).2 Sym2.eq_swap]
  · exact iSup_adj.2 ⟨r, (rung_adj (ne r)).2 (Or.inl ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · exact iSup_adj.2 ⟨r, (rung_adj (ne r)).2 (Or.inr ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · obtain ⟨r, h'⟩ := iSup_adj.1 h'
    rcases (post_adj s0).1 h' with ⟨-, b, hb, h1 | h1⟩ | ⟨h1, -⟩
    · exact (no r).1 (h1 ▸ hb)
    · exact (no r).2 (by rw [h1]; simpa using hb)
    · exact twice a (by rw [h1]; abel)

end FreeSquares
