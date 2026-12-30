module

public import MusicConjectures.Paths.BundleParents
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

/-!
# Squares along a tree, and one more

`s` is a step in a finite commutative group. Squares go from a class modulo `s` to the next one
along one of three bundles, and each exchanges edges of the bundle and of `s`.

* **`stepOne_of_tree`**: squares along the edges of a tree on the classes make one tour of `s`.
  Count modulo 2 the changes of a function that is constant on the tours, on one side of an edge of
  the tree: only the square of this edge is left.
* **`StepOne.insert`**: the classes have two colours, and the squares go from one to the other. One
  more square, between two classes of the same colour, keeps one tour: all edges of `s` in classes
  of the same colour are passed the same way.

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

/-- The edges from the classes of `K` to the next ones along `h`. -/
def cols {Q : Type*} (h : Equiv.Perm Q) (K : Finset Q) : SimpleGraph Q :=
  SimpleGraph.fromRel fun a b => a ∈ K ∧ b = h a

variable {A : Type*} [AddCommGroup A] {s : A} {ν : Fin 3 → Equiv.Perm A}
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}

theorem cls_add_self (a : A) : cls s (a + s) = cls s a :=
  (cls_eq.2 ⟨1, by rw [one_smul]⟩).symm

/-- On whole classes the changes along `s` add up to 0. -/
theorem sum_changes [Fintype A] (S : Set (A ⧸ AddSubgroup.zmultiples s)) [DecidablePred (· ∈ S)]
    (f : A → ZMod 2) : ∑ a, (if cls s a ∈ S then f a + f (a + s) else 0) = 0 := by
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have h2 : ∑ a, (if cls s a ∈ S then f (a + s) else 0) = ∑ a, if cls s a ∈ S then f a else 0 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun a => by
      rw [Equiv.coe_addRight, cls_add_self]
  have h3 : ∀ a, (if cls s a ∈ S then f a + f (a + s) else 0) =
      (if cls s a ∈ S then f a else 0) + if cls s a ∈ S then f (a + s) else 0 := fun a => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_add_distrib, h2]
  exact two _

/-- A sum over all places is a sum over the squares. -/
theorem sum_places {ι B : Type*} [Fintype B] [DecidableEq B] {I : Finset ι} {X Y : ι → B}
    (hX : Set.InjOn X I) (hY : Set.InjOn Y I) (dis : ∀ i ∈ I, ∀ j ∈ I, X i ≠ Y j)
    {f : B → ZMod 2} (off : ∀ a, a ∉ I.image X → a ∉ I.image Y → f a = 0) :
    ∑ i ∈ I, (f (X i) + f (Y i)) = ∑ a, f a := by
  rw [Finset.sum_add_distrib, ← Finset.sum_image hX, ← Finset.sum_image hY, ← Finset.sum_union]
  · refine Finset.sum_subset (Finset.subset_univ _) fun a _ h => ?_
    rw [Finset.mem_union, not_or] at h
    exact off a h.1 h.2
  · refine Finset.disjoint_left.2 fun a h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
    exact dis i hi j hj h.symm

/-- **Squares along a tree** make one tour of `s`. -/
theorem stepOne_of_tree [Finite A] [DecidableEq A] [Fintype (A ⧸ AddSubgroup.zmultiples s)]
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    {E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    {x : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A} (hx : ∀ r q, cls s (x r q) = q)
    (tree : (⨆ r, cols (μ r) (E r)).IsTree)
    (card : ∑ r, (E r).card + 1 = Fintype.card (A ⧸ AddSubgroup.zmultiples s))
    (ns : NoShared ν fun r => (E r).image (x r)) : StepOne s ν fun r => (E r).image (x r) := by
  classical
  have := Fintype.ofFinite A
  set T := ⨆ r, cols (μ r) (E r) with hT
  intro β sq gap
  let I : Finset (Σ _ : Fin 3, A ⧸ AddSubgroup.zmultiples s) := Finset.univ.sigma E
  let X : (Σ _ : Fin 3, A ⧸ AddSubgroup.zmultiples s) → A := fun i => x i.1 i.2
  let Y : (Σ _ : Fin 3, A ⧸ AddSubgroup.zmultiples s) → A := fun i => ν i.1 (X i)
  let ed : (Σ _ : Fin 3, A ⧸ AddSubgroup.zmultiples s) → Sym2 (A ⧸ AddSubgroup.zmultiples s) :=
    fun i => s(i.2, μ i.1 i.2)
  have mI : ∀ {i}, i ∈ I ↔ i.2 ∈ E i.1 := by simp [I]
  have mB : ∀ {i}, i ∈ I → X i ∈ (E i.1).image (x i.1) := fun h =>
    Finset.mem_image_of_mem _ (mI.1 h)
  have xinj : ∀ i ∈ I, ∀ j ∈ I, X i = X j → i = j := by
    rintro ⟨r, q⟩ hi ⟨r', q'⟩ hj h
    obtain rfl := (ns _ _ _ (mB hi) _ (mB hj)).1 h
    have := congrArg (cls s) h
    simp only [X, hx] at this
    rw [this]
  have yinj : ∀ i ∈ I, ∀ j ∈ I, Y i = Y j → i = j := by
    rintro ⟨r, q⟩ hi ⟨r', q'⟩ hj h
    obtain rfl := (ns _ _ _ (mB hi) _ (mB hj)).2.2 h
    exact xinj _ hi _ hj ((ν r).injective h)
  -- each edge of the tree has one square
  have sub : T.edgeFinset ⊆ I.image ed := by
    intro e he
    induction e with | _ a b
    rw [mem_edgeFinset, mem_edgeSet, hT, iSup_adj] at he
    obtain ⟨r, h⟩ := he
    rw [cols, fromRel_adj] at h
    rcases h.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨r, a⟩, mI.2 h1, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨r, b⟩, mI.2 h1, Sym2.eq_swap⟩
  have cI : I.card = T.edgeFinset.card := by
    have h1 := tree.card_edgeFinset
    rw [← card] at h1
    simp only [I, Finset.card_sigma]
    omega
  have im : I.image ed = T.edgeFinset := (Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_le.trans cI.le)).symm
  have einj : Set.InjOn ed I := Finset.card_image_iff.1 (by rw [im, cI])
  -- the changes along `s`
  let δ : A → ZMod 2 := fun a => (if β a then 1 else 0) + if β (a + s) then 1 else 0
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have off : ∀ a, a ∉ I.image X → a ∉ I.image Y → δ a = 0 := fun a h1 h2 => by
    have := gap a fun r => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [δ, this]; exact two _
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      exact h1 (Finset.mem_image.2 ⟨⟨r, q⟩, mI.2 hq, rfl⟩)
    · obtain ⟨q, hq, h⟩ := Finset.mem_image.1 h
      rw [Equiv.eq_symm_apply] at h
      exact h2 (Finset.mem_image.2 ⟨⟨r, q⟩, mI.2 hq, h⟩)
  have same : ∀ i ∈ I, δ (X i) = δ (Y i) := fun i hi => by
    have := sq i.1 (X i) (mB hi)
    simp only [δ, Y, this.1, this.2]
  -- on any set of classes the changes add up to 0
  have total : ∀ S : Set (A ⧸ AddSubgroup.zmultiples s),
      ∑ i ∈ I, ((if cls s (X i) ∈ S then δ (X i) else 0) +
        if cls s (Y i) ∈ S then δ (Y i) else 0) = 0 := by
    intro S
    refine Eq.trans ?_ (sum_changes S fun a => if β a then 1 else 0)
    exact sum_places (f := fun a => if cls s a ∈ S then δ a else 0) xinj yinj
      (fun i hi j hj => (ns _ _ _ (mB hi) _ (mB hj)).2.1) fun a h1 h2 => by
        rw [off a h1 h2, ite_self]
  have cX : ∀ i, cls s (X i) = i.2 := fun i => hx _ _
  have cY : ∀ i, cls s (Y i) = μ i.1 i.2 := fun i => by simp only [Y, hμ, cX]
  have adj : ∀ i ∈ I, T.Adj i.2 (μ i.1 i.2) := fun i hi => by
    have : ed i ∈ T.edgeFinset := im ▸ Finset.mem_image_of_mem _ hi
    simpa [ed] using this
  -- no change at a square
  have zero : ∀ i ∈ I, δ (X i) = 0 := by
    intro i hi
    have br := (isAcyclic_iff_forall_adj_isBridge.1 tree.isAcyclic (adj i hi))
    rw [isBridge_iff] at br
    set G := T.deleteEdges {s(i.2, μ i.1 i.2)} with hG
    have h := total {q | G.Reachable i.2 q}
    rw [Finset.sum_eq_single_of_mem i hi] at h
    · simpa [cX, cY, br] using h
    · intro j hj ne
      have hj' : G.Adj j.2 (μ j.1 j.2) := by
        rw [hG, deleteEdges_adj]
        exact ⟨adj j hj, fun h' => ne (einj hj hi h')⟩
      have iff : G.Reachable i.2 j.2 ↔ G.Reachable i.2 (μ j.1 j.2) :=
        ⟨fun h => h.trans hj'.reachable, fun h => h.trans hj'.symm.reachable⟩
      simp only [cX, cY, Set.mem_ofPred_eq, iff, ← same j hj]
      split_ifs
      · exact two _
      · simp
  have flat : ∀ a, β (a + s) = β a := by
    intro a
    have : δ a = 0 := by
      by_cases h1 : a ∈ I.image X
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
        exact zero i hi
      by_cases h2 : a ∈ I.image Y
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h2
        rw [← same i hi, zero i hi]
      · exact off a h1 h2
    revert this
    simp only [δ]
    cases β a <;> cases β (a + s) <;> simp
  have upz : ∀ (a : A) (y : ℤ), β (a + y • s) = β a := by
    intro a y
    induction y with
    | zero => simp
    | succ y ih => rw [add_smul, one_smul, ← add_assoc, flat, ih]
    | pred y ih =>
      rw [← flat (a + (-(y : ℤ) - 1) • s), ← ih, sub_smul, one_smul]; congr 1; abel
  have cl : ∀ {a b : A}, cls s a = cls s b → β a = β b := fun h => by
    obtain ⟨y, rfl⟩ := cls_eq.1 h
    rw [upz]
  have walk : ∀ {q q'}, T.Reachable q q' → ∀ a b, cls s a = q → cls s b = q' → β a = β b := by
    rintro q q' ⟨w⟩
    induction w with
    | nil => intro a b h1 h2; exact cl (h1.trans h2.symm)
    | @cons u v _ h _ ih =>
      intro a b h1 h2
      have : s(u, v) ∈ I.image ed := im ▸ (by simpa using h)
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
      have e1 := (sq i.1 (X i) (mB hi)).1
      rcases Sym2.eq_iff.1 e with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [cl (h1.trans (h3.symm.trans (cX i).symm)), e1]
        exact ih _ _ ((cY i).trans h4) h2
      · rw [cl (h1.trans (h4.symm.trans (cY i).symm))]
        exact e1.symm.trans (ih _ _ ((cX i).trans h3) h2)
  exact fun a b => walk (tree.connected.preconnected _ _) a b rfl rfl

/-- **One more square** `a₀`, between two classes of the same colour, when every other square goes
from one colour to the other: one tour of `s` is left. -/
theorem StepOne.insert [Finite A] {B B' : Fin 3 → Finset A} {r₀ : Fin 3} {a₀ : A}
    {κ : A ⧸ AddSubgroup.zmultiples s → Bool} (sub : ∀ r, B r ⊆ B' r)
    (new : ∀ r, ∀ a ∈ B' r, a ∈ B r ∨ r = r₀ ∧ a = a₀) (h0 : a₀ ∈ B' r₀) (h0' : a₀ ∉ B r₀)
    (two : ∀ r, ∀ a ∈ B r, κ (cls s a) ≠ κ (cls s (ν r a)))
    (same : κ (cls s a₀) = κ (cls s (ν r₀ a₀))) (ns : NoShared ν B') (h1 : StepOne s ν B) :
    StepOne s ν B' := by
  classical
  -- the other end of the square at `a`
  let σ : A × Bool → A × Bool := fun e =>
    if h : ∃ r, e.1 ∈ B r then (ν h.choose e.1, e.2)
    else if h : ∃ r, (ν r).symm e.1 ∈ B r then ((ν h.choose).symm e.1, e.2) else (e.1, !e.2)
  have nB : NoShared ν B := fun r r' a ha b hb => ns r r' a (sub r ha) b (sub r' hb)
  have σ1 : ∀ {r a} β, a ∈ B r → σ (a, β) = (ν r a, β) := fun {r a} β ha => by
    have h : ∃ r, a ∈ B r := ⟨r, ha⟩
    simp only [σ, h, dite_true]
    rw [(nB _ _ _ h.choose_spec _ ha).1 rfl]
  have no : ∀ {r a}, a ∈ B r → ¬ ∃ r', ν r a ∈ B r' := fun ha ⟨r', h⟩ => (nB _ _ _ h _ ha).2.1 rfl
  have σ2 : ∀ {r a} β, a ∈ B r → σ (ν r a, β) = (a, β) := fun {r a} β ha => by
    have h : ∃ r', (ν r').symm (ν r a) ∈ B r' := ⟨r, by simpa using ha⟩
    simp only [σ, no ha, h, dite_true, dite_false]
    have := (nB _ _ _ h.choose_spec _ ha).2.2 (by simp)
    rw [this, Equiv.symm_apply_apply]
  have σ3 : ∀ {a} β, (∀ r, a ∉ B r ∧ (ν r).symm a ∉ B r) → σ (a, β) = (a, !β) := fun {a} β h => by
    have n1 : ¬ ∃ r, a ∈ B r := fun ⟨r, h'⟩ => (h r).1 h'
    have n2 : ¬ ∃ r, (ν r).symm a ∈ B r := fun ⟨r, h'⟩ => (h r).2 h'
    simp only [σ, n1, n2, dite_false]
  have cases : ∀ a, (∃ r, a ∈ B r) ∨ (∃ r b, b ∈ B r ∧ a = ν r b) ∨
      ∀ r, a ∉ B r ∧ (ν r).symm a ∉ B r := fun a => by
    by_cases n1 : ∃ r, a ∈ B r
    · exact Or.inl n1
    by_cases n2 : ∃ r, (ν r).symm a ∈ B r
    · obtain ⟨r, h⟩ := n2; exact Or.inr (Or.inl ⟨r, _, h, by simp⟩)
    · exact Or.inr (Or.inr fun r => ⟨fun h => n1 ⟨r, h⟩, fun h => n2 ⟨r, h⟩⟩)
  have ne : ∀ {r a}, a ∈ B r → ν r a ≠ a := fun ha h => (nB _ _ _ ha _ ha).2.1 h.symm
  have hj : Joining σ := by
    constructor <;> rintro ⟨a, β⟩ <;> rcases cases a with ⟨r, h⟩ | ⟨r, b, h, rfl⟩ | h
    · rw [σ1 _ h, σ2 _ h]
    · rw [σ2 _ h, σ1 _ h]
    · rw [σ3 _ h, σ3 _ h, Bool.not_not]
    · rw [σ1 _ h]; exact fun h' => ne h (congrArg Prod.fst h')
    · rw [σ2 _ h]; exact fun h' => ne h (congrArg Prod.fst h').symm
    · rw [σ3 _ h]; simp
  have flip : ∀ {u v β : Bool}, u ≠ v → (v ^^ β) = !(u ^^ β) := by decide
  have hO : Orient (Equiv.addRight s) σ fun e => κ (cls s e.1) ^^ e.2 := by
    constructor
    · have h : ∀ a, cls s (a - s) = cls s a := fun a => by
        rw [← cls_add_self (a - s), sub_add_cancel]
      rintro ⟨a, _ | _⟩
      · simp [tie, ← sub_eq_add_neg, h]
      · simp only [tie, reduceIte, Equiv.coe_addRight, cls_add_self]; simp
    · rintro ⟨a, β⟩
      rcases cases a with ⟨r, h⟩ | ⟨r, b, h, rfl⟩ | h
      · rw [σ1 _ h]
        have := two r a h
        exact flip this
      · rw [σ2 _ h]
        have := two r b h
        exact flip this.symm
      · rw [σ3 _ h]; simp
  have one : One (Equiv.addRight s) σ := by
    intro P hP
    have t : ∀ a, P (a, true) = P (a + s, false) := fun a => (hP.1 (a, true)).symm
    have := h1 (fun a => P (a, false)) (fun r a ha => ⟨?_, ?_⟩) fun a ha => ?_
    · have low : ∀ e, ∃ a, P e = P (a, false) := by
        rintro ⟨a, _ | _⟩
        exacts [⟨a, rfl⟩, ⟨_, t a⟩]
      intro e e'
      obtain ⟨a, ha⟩ := low e
      obtain ⟨b, hb⟩ := low e'
      rw [ha, hb]
      exact this a b
    · have := hP.2 (a, false)
      rw [σ1 _ ha] at this; exact this.symm
    · have := hP.2 (a, true)
      rw [σ1 _ ha, t, t] at this; exact this.symm
    · have := hP.2 (a, false)
      rw [σ3 _ ha] at this; rw [← t]; exact this
  -- the new square touches no other one
  have off : ∀ {b}, b = a₀ ∨ b = ν r₀ a₀ → ∀ r, b ∉ B r ∧ (ν r).symm b ∉ B r := by
    rintro b (rfl | rfl) r
    · refine ⟨fun h => ?_, fun h => (ns _ _ _ h0 _ (sub r h)).2.1 (by simp)⟩
      obtain rfl := (ns _ _ _ h0 _ (sub r h)).1 rfl
      exact h0' h
    · refine ⟨fun h => (ns _ _ _ (sub r h) _ h0).2.1 rfl, fun h => ?_⟩
      obtain rfl := (ns _ _ _ h0 _ (sub r h)).2.2 (by simp)
      exact h0' (by simpa using h)
  have w1 : Whole σ a₀ := fun β => σ3 β (off (Or.inl rfl))
  have w2 : Whole σ (ν r₀ a₀) := fun β => σ3 β (off (Or.inr rfl))
  intro β sq gap
  let P : A × Bool → Bool := fun e => β (if e.2 then e.1 + s else e.1)
  have hP : Inv (Equiv.addRight s) (exch σ a₀ (ν r₀ a₀)) P := by
    constructor
    · rintro ⟨a, _ | _⟩ <;> simp [tie, P]
    · rintro ⟨a, b⟩
      have h2 := sq r₀ a₀ h0
      by_cases e1 : a = a₀
      · subst e1
        rw [exch_left]
        cases b
        exacts [h2.1.symm, h2.2.symm]
      by_cases e2 : a = ν r₀ a₀
      · subst e2
        rw [exch_right (fun h => e1 h.symm)]
        cases b
        exacts [h2.1, h2.2]
      rw [exch_of_ne e1 e2]
      rcases cases a with ⟨r, h⟩ | ⟨r, c, h, rfl⟩ | h
      · rw [σ1 _ h]
        have h2 := sq r a (sub r h)
        cases b
        exacts [h2.1.symm, h2.2.symm]
      · rw [σ2 _ h]
        have h2 := sq r c (sub r h)
        cases b
        exacts [h2.1, h2.2]
      · rw [σ3 _ h]
        have h2 := gap a fun r => ⟨fun h' => ?_, fun h' => ?_⟩
        · cases b
          exacts [h2, h2.symm]
        · rcases new r a h' with h3 | ⟨-, h3⟩
          exacts [(h r).1 h3, e1 h3]
        · rcases new r _ h' with h3 | ⟨rfl, h3⟩
          exacts [(h r).2 h3, e2 (by rw [← h3]; simp)]
  have := one P (hP.of_same hj hO w1 w2 (ns _ _ _ h0 _ h0).2.1 (by simp [same]))
  exact fun a b => this (a, false) (b, false)

end LiftedTours
