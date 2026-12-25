module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Tactic.Abel

/-!
# Colour switches on the graph of two steps

In a commutative group, join `x` to `x ± a` in one colour and to `x ± b` in another: each colour
is a bundle of cycles. On a square `x, x + a, x + a + b, x + b` the two edges of each colour are
opposite, and exchanging the two colours there keeps two edges of each colour at every vertex.
`switched a b S` is the first colour after such an exchange on the squares whose corner `x` is in
`S`, and `switched b a S` is the second.

* `encard_neighborSet`: when no two switched squares share an edge (`Valid`), every vertex keeps
  exactly two neighbours in each colour.
* `disjoint_switched`, `sup_switched`: the two colours share no edge and together are Mathlib's
  `SimpleGraph.circulantGraph {a, b}` (Mathlib's name; the group need not be cyclic).
* `Good.isHamiltonDecomposableInto`: if both colours are connected, they are a Hamilton
  decomposition in the sense of PaperLib (`PaperLib.SimpleGraph.IsHamiltonDecomposableInto`,
  AI-written and agent-reviewed).
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {a b : A} {S : Set A}

/-- The edges of step `a`, after the colour switch on the squares `x, x + a, x + a + b, x + b`
with `x` in `S`: on such a square the two edges of step `a` are given away and the two edges of
step `b` are taken. The other colour is `switched b a S`. -/
def switched (a b : A) (S : Set A) : SimpleGraph A :=
  fromRel fun x y => (y = x + a ∧ x ∉ S ∧ x - b ∉ S) ∨ (y = x + b ∧ (x ∈ S ∨ x - a ∈ S))

/-- No two switched squares share an edge. -/
def Valid (a b : A) (S : Set A) : Prop := ∀ x ∈ S, x + a ∉ S ∧ x + b ∉ S

/-- The four steps `a`, `-a`, `b`, `-b` are different and none is zero. -/
structure Steps (a b : A) : Prop where
  left : a + a ≠ 0
  right : b + b ≠ 0
  ne : a ≠ b
  ne_neg : a + b ≠ 0

theorem Steps.symm (h : Steps a b) : Steps b a :=
  ⟨h.right, h.left, h.ne.symm, by rw [add_comm]; exact h.ne_neg⟩

theorem Steps.neg (h : Steps a b) : Steps a (-b) :=
  ⟨h.left, fun h' => h.right (by rw [← neg_eq_zero]; simpa [neg_add] using h'),
    fun h' => h.ne_neg (by rw [h']; simp),
    fun h' => h.ne (by rwa [← sub_eq_add_neg, sub_eq_zero] at h')⟩

theorem Steps.left_ne (h : Steps a b) : a ≠ 0 := fun h' => h.left (by simp [h'])

theorem Valid.symm (h : Valid a b S) : Valid b a S := fun x hx => (h x hx).symm

theorem switched_adj (h : Steps a b) {x y : A} : (switched a b S).Adj x y ↔
    (y = x + a ∧ x ∉ S ∧ x - b ∉ S) ∨ (y = x + b ∧ (x ∈ S ∨ x - a ∈ S)) ∨
    (y = x - a ∧ x - a ∉ S ∧ x - a - b ∉ S) ∨ (y = x - b ∧ (x - b ∈ S ∨ x - b - a ∈ S)) := by
  have h1 : (x = y + a) ↔ y = x - a := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  have h2 : (x = y + b) ↔ y = x - b := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  rw [switched, fromRel_adj, h1, h2]
  constructor
  · rintro ⟨-, (h | h) | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
  · have ha := h.left_ne
    have hb := h.symm.left_ne
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨by simpa using ha, Or.inl (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨by simpa using hb, Or.inl (Or.inr ⟨rfl, h⟩)⟩
    · exact ⟨fun h' => ha (sub_eq_self.1 h'.symm), Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨fun h' => hb (sub_eq_self.1 h'.symm), Or.inr (Or.inr ⟨rfl, h⟩)⟩

/-- An edge of step `a` outside the switched squares. -/
theorem adj_left (h : Steps a b) {x : A} (h1 : x ∉ S) (h2 : x - b ∉ S) :
    (switched a b S).Adj x (x + a) := (switched_adj h).2 (Or.inl ⟨rfl, h1, h2⟩)

/-- An edge of step `b` on a switched square. -/
theorem adj_right (h : Steps a b) {x : A} (h1 : x ∈ S ∨ x - a ∈ S) :
    (switched a b S).Adj x (x + b) := (switched_adj h).2 (Or.inr (Or.inl ⟨rfl, h1⟩))

/-- Every vertex keeps exactly two neighbours. -/
theorem encard_neighborSet (h : Steps a b) (hS : Valid a b S) (x : A) :
    ((switched a b S).neighborSet x).encard = 2 := by
  have e1 : x + a ≠ x + b := fun h' => h.ne (by simpa using h')
  have e2 : x + a ≠ x - a := fun h' => h.left (by
    rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h')
  have e3 : x + a ≠ x - b := fun h' => h.ne_neg (by
    rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h')
  have e4 : x + b ≠ x - a := fun h' => h.ne_neg (by
    rw [eq_sub_iff_add_eq, add_assoc, add_comm b] at h'; simpa using h')
  have e5 : x + b ≠ x - b := fun h' => h.right (by
    rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h')
  have e6 : x - a ≠ x - b := fun h' => h.ne (by simpa using h')
  have v1 : x - a ∈ S → x ∉ S := fun h' => by simpa using (hS _ h').1
  have v2 : x - b ∈ S → x ∉ S := fun h' => by simpa using (hS _ h').2
  have v3 : x - a - b ∈ S → x - a ∉ S := fun h' => by simpa using (hS _ h').2
  have v4 : x - a - b ∈ S → x - b ∉ S := fun h' => by
    have := (hS _ h').1; rwa [show x - a - b + a = x - b by abel] at this
  have key : ∀ u v : A, u ≠ v → (∀ y, (switched a b S).Adj x y ↔ y = u ∨ y = v) →
      ((switched a b S).neighborSet x).encard = 2 := fun u v huv hy => by
    rw [show (switched a b S).neighborSet x = {u, v} from Set.ext fun y => hy y,
      Set.encard_pair huv]
  have adj := fun y => switched_adj (S := S) h (x := x) (y := y)
  rw [show x - b - a = x - a - b by abel] at adj
  by_cases p : x ∈ S
  · have q : x - a ∉ S := fun h' => v1 h' p
    have r : x - b ∉ S := fun h' => v2 h' p
    by_cases s : x - a - b ∈ S
    · exact key _ _ e5 fun y => by rw [adj]; simp [p, q, r, s]
    · exact key _ _ e4 fun y => by rw [adj]; simp [p, q, r, s]
  · by_cases s : x - a - b ∈ S
    · have q := v3 s
      have r := v4 s
      exact key _ _ e3 fun y => by rw [adj]; simp [p, q, r, s]
    · by_cases q : x - a ∈ S <;> by_cases r : x - b ∈ S
      · exact key _ _ e5 fun y => by rw [adj]; simp [p, q, r, s]
      · exact key _ _ e1 fun y => by rw [adj]; simp [p, q, r, s]
      · exact key _ _ e6 fun y => by rw [adj]; simp [p, q, r, s]
      · exact key _ _ e2 fun y => by rw [adj]; simp [p, q, r, s]

/-- The two colours share no edge. -/
theorem disjoint_switched (h : Steps a b) : Disjoint (switched a b S) (switched b a S) := by
  rw [disjoint_left]
  intro x y h1 h2
  have e1 : x + a ≠ x + b := fun h' => h.ne (by simpa using h')
  have e2 : x + a ≠ x - a := fun h' => h.left (by
    rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h')
  have e3 : x + a ≠ x - b := fun h' => h.ne_neg (by
    rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h')
  have e4 : x + b ≠ x - a := fun h' => h.ne_neg (by
    rw [eq_sub_iff_add_eq, add_assoc, add_comm b] at h'; simpa using h')
  have e5 : x + b ≠ x - b := fun h' => h.right (by
    rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h')
  have e6 : x - a ≠ x - b := fun h' => h.ne (by simpa using h')
  rw [switched_adj h] at h1
  rw [switched_adj h.symm, show x - b - a = x - a - b by abel] at h2
  rw [show x - b - a = x - a - b by abel] at h1
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    simp only [e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm,
      false_and, or_false, false_or, true_and] at h2 <;> tauto

/-- Together the two colours are the whole graph. -/
theorem sup_switched (h : Steps a b) : switched a b S ⊔ switched b a S = circulantGraph {a, b} := by
  ext x y
  have h1 : (y - x = a) ↔ y = x + a := sub_eq_iff_eq_add'
  have h2 : (y - x = b) ↔ y = x + b := sub_eq_iff_eq_add'
  have h3 : (x - y = a) ↔ y = x - a := by rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
  have h4 : (x - y = b) ↔ y = x - b := by rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
  have ha := h.left_ne
  have hb := h.symm.left_ne
  rw [sup_adj, switched_adj h, switched_adj h.symm, circulantGraph_adj,
    show x - b - a = x - a - b by abel]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2, h3, h4]
  constructor
  · intro h
    refine ⟨?_, by grind⟩
    rintro rfl
    have h5 : x ≠ x - a := fun h' => ha (sub_eq_self.1 h'.symm)
    have h6 : x ≠ x - b := fun h' => hb (sub_eq_self.1 h'.symm)
    simp [ha, hb, h5, h6] at h
  · rintro ⟨-, h⟩
    grind

/-- Some switches turn both colours into one cycle each. -/
def Good (a b : A) : Prop :=
  ∃ S : Set A, Valid a b S ∧ (switched a b S).Connected ∧ (switched b a S).Connected

theorem Good.symm (h : Good a b) : Good b a :=
  let ⟨S, h1, h2, h3⟩ := h; ⟨S, h1.symm, h3, h2⟩

/-- Reading the step `b` backwards moves the corner of each square. -/
theorem Good.of_neg (h : Steps a b) (hg : Good a (-b)) : Good a b := by
  obtain ⟨S, h1, h2, h3⟩ := hg
  have e1 : switched a b {x | x + b ∈ S} = switched a (-b) S := by
    ext x y
    rw [switched_adj h, switched_adj h.neg]
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add, sub_add_cancel, ← sub_eq_add_neg]
    rw [show x - a + b = x + b - a by abel, show x - b - a + b = x - a by abel]
    tauto
  have e2 : switched b a {x | x + b ∈ S} = switched (-b) a S := by
    ext x y
    rw [switched_adj h.symm, switched_adj h.neg.symm]
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add, sub_add_cancel, ← sub_eq_add_neg]
    rw [show x - a + b = x + b - a by abel, show x - b - a + b = x - a by abel]
    tauto
  refine ⟨{x | x + b ∈ S}, fun x hx => ⟨fun hx' => (h1 _ hx).1 ?_, fun hx' => (h1 _ hx').2 ?_⟩,
    e1 ▸ h2, e2 ▸ h3⟩
  · have : x + a + b ∈ S := hx'
    rwa [add_right_comm] at this
  · have : x + b ∈ S := hx
    simpa using this

/-- Two connected colours are a Hamilton decomposition. -/
theorem Good.isHamiltonDecomposableInto [Finite A] (h : Steps a b) (hg : Good a b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b}) 2 := by
  obtain ⟨S, hS, h1, h2⟩ := hg
  have e := sup_switched (S := S) h
  have key : ∀ {H}, H ≤ circulantGraph {a, b} → (∀ x, (H.neighborSet x).encard = 2) →
      H.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) H :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2
    ⟨![switched a b S, switched b a S], PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2
      ⟨?_, ?_, ?_⟩⟩
  · rw [Fin.forall_fin_two]
    exact ⟨key (e ▸ le_sup_left) (encard_neighborSet h hS) h1,
      key (e ▸ le_sup_right) (encard_neighborSet h.symm hS.symm) h2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact disjoint_switched h
      | exact (disjoint_switched h).symm
  · rw [← e]
    ext x y
    simp [iSup_adj, Fin.exists_fin_two]

end ColourSwitch
