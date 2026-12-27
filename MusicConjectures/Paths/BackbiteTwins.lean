module

public import MusicConjectures.Paths.BackbiteOre
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Backbites and twins

Two vertices are *twins* when they are joined and have the same other neighbours
(`SimpleGraph.IsTrueTwin` in PaperLib, `Combinatorics/StructuralDecomposition/Twin.lean`, AI-written
and agent-reviewed).

**On a graph with the crossing property, twins can be merged**
(`CrossingProperty.backbiteLinked_of_twins`): if backbites link all Hamiltonian paths of the graph
without one of the two, they link all those of the graph. Indeed any path closes into a cycle, two
backbites then bring the twins side by side (`linked_gather`), and there they act as one
vertex; they change places since the two paths differ by two steps.

**So one small pattern settles graphs of any size.** `G` is a *blow-up* of `H` (`IsBlowUp`) when
each vertex of `H` is replaced by a group of twins. A Hamiltonian path of `G` spells a word in the
vertices of `H`, and has a crossing as soon as the word has one (`WordCrosses`). Repeating a letter
changes nothing (`wordCrosses_of_steps`), so when the vertices kept single separate the others only
finitely many words are left, which the kernel goes through (`wordCrosses_of_check`).

* `backbiteLinked_ringThree`: three vertices joined to each other, and three beads, groups of
  vertices of any sizes, each joined to its own two of the three.
* `backbiteLinked_ringFour`: the same with four and four, in a ring.

These are among the *full* graphs of `BackbiteOre` (`CrossingFull`), the only ones that matter for
the question whether the crossing property is enough; the note
`notes/problems/arxiv-2610.05068.md` has the rings of any number of beads, by hand.

The crossing property does not pass to the graph without a twin, nor back, so the theorem on twins
does not by itself reduce the question to graphs without twins. The proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Two twins -/

/-- Two twins side by side change places. -/
theorem CrossingProperty.linked_swap (hG : CrossingProperty G) {v w : V} (h : G.IsTrueTwin v w)
    {X Y : List V} (hl : IsHamPath G (X ++ v :: w :: Y)) :
    IsHamPath G (X ++ w :: v :: Y) ∧ Linked G (X ++ v :: w :: Y) (X ++ w :: v :: Y) := by
  have hp : X ++ w :: v :: Y ~ X ++ v :: w :: Y := (Perm.swap v w Y).append_left X
  have hnd := nodup_append.mp hl.1
  have hvY : v ∉ Y := fun h' => (nodup_cons.mp hnd.2.1).1 (mem_cons_of_mem _ h')
  have hwY : w ∉ Y := (nodup_cons.mp (nodup_cons.mp hnd.2.1).2).1
  have hvX : v ∉ X := fun h' => hnd.2.2 v h' v (by simp) rfl
  have hwX : w ∉ X := fun h' => hnd.2.2 w h' w (by simp) rfl
  have hc := isChain_append.mp hl.2.2
  have hc2 := isChain_cons_cons.mp hc.2.1
  have hc3 := isChain_cons.mp hc2.2
  have hm : IsHamPath G (X ++ w :: v :: Y) := by
    refine ⟨hp.nodup_iff.mpr hl.1, fun x => hp.mem_iff.mpr (hl.2.1 x), isChain_append.mpr
      ⟨hc.1, isChain_cons_cons.mpr ⟨h.1.symm, isChain_cons.mpr ⟨fun y hy => ?_, hc3.2⟩⟩, ?_⟩⟩
    · have hyY := mem_of_head? hy
      exact (h.2 y (by rintro rfl; exact hvY hyY) (by rintro rfl; exact hwY hyY)).mpr
        (hc3.1 y hy)
    · intro x hx y hy
      obtain rfl : w = y := by simpa using hy
      have hxX := mem_of_getLast? hx
      exact ((h.2 x (by rintro rfl; exact hvX hxX) (by rintro rfl; exact hwX hxX)).mp
        (hc.2.2 x hx v (by simp)).symm).symm
  refine ⟨hm, hG.linked_of_joints_steps_le_five hl hm ?_⟩
  have e : X ++ v :: w :: Y = X ++ ([v, w] ++ Y) := by simp
  have h1 := (joints_append_bounds (D := steps (X ++ w :: v :: Y)) X ([v, w] ++ Y)).2
  have h2 := (joints_append_bounds (D := steps (X ++ w :: v :: Y)) [v, w] Y).2
  have h3 : joints (steps (X ++ w :: v :: Y)) [v, w] = 0 := by
    rw [← joints_reverse]
    exact joints_steps_of_infix hm.1 ⟨X, Y, by simp⟩
  rw [joints_steps_of_infix (T := X) hm.1 (prefix_append X _).isInfix] at h1
  rw [h3, joints_steps_of_infix (T := Y) hm.1 ⟨X ++ [w, v], [], by simp⟩] at h2
  rw [e]
  omega

/-- **Two twins come side by side**, first on a closed path that starts at `w`: two backbites. -/
theorem linked_gather {v w : V} (h : G.IsTrueTwin v w) {Z M : List V}
    (hl : IsHamPath G (w :: Z ++ v :: M)) :
    Linked G (w :: Z ++ v :: M) (Z ++ v :: w :: M) ∨ M = [] := by
  rcases M with _ | ⟨a, M⟩
  · exact Or.inr rfl
  left
  have hnd := hl.1
  have hva : G.Adj v a := by
    have := (isChain_append.mp hl.2.2).2.1
    exact (isChain_cons_cons.mp this).1
  have hav : a ≠ v := hva.ne'
  have haw : a ≠ w := by
    rintro rfl
    simp at hnd
  have hwa : G.Adj w a := (h.2 a hav haw).mp hva
  have h1 := linked_front (G := G) (U := w :: Z ++ [v]) (W := a :: M) (u := w) (w := a) (by simp)
    rfl hwa
  have h2 := linked_front (G := G) (U := v :: Z.reverse) (W := w :: a :: M) (u := v) (w := w)
    rfl rfl h.1
  simp only [reverse_append, reverse_cons, reverse_nil, nil_append, append_assoc, cons_append,
    reverse_reverse] at h1 h2 ⊢
  exact h1.trans h2

/-- **Two twins come side by side**, on any graph with the crossing property. -/
theorem CrossingProperty.exists_side (hG : CrossingProperty G) {v w : V} (h : G.IsTrueTwin v w)
    {l : List V} (hl : IsHamPath G l) :
    ∃ X Y, IsHamPath G (X ++ v :: w :: Y) ∧ Linked G l (X ++ v :: w :: Y) := by
  suffices key : ∃ X Y, Linked G l (X ++ v :: w :: Y) ∨ Linked G l (X ++ w :: v :: Y) by
    obtain ⟨X, Y, h1 | h1⟩ := key
    · exact ⟨X, Y, h1.isHamPath hl, h1⟩
    · have := hG.linked_swap h.symm (h1.isHamPath hl)
      exact ⟨X, Y, this.1, h1.trans this.2⟩
  obtain ⟨A, B, rfl, hAB⟩ := (hG l hl).exists_cut
  obtain ⟨h1, p, q, hp, hq, hpq⟩ := hAB.linked
  have hL := h1.isHamPath hl
  generalize A.reverse ++ B = L at *
  -- turn the closed path until it starts at `w`
  obtain ⟨U, T, rfl⟩ := append_of_mem (hL.2.1 w)
  have h2 := linked_rot hL hp hq hpq
  have hL2 := h2.isHamPath hL
  have hv : v ∈ T ++ U := by
    have := hL2.2.1 v
    simp only [cons_append, mem_cons] at this
    exact this.resolve_left h.1.ne
  obtain ⟨Z, M, e⟩ := append_of_mem hv
  rw [cons_append, e] at h2 hL2
  rcases linked_gather h hL2 with h3 | rfl
  · exact ⟨Z, M, Or.inl (h1.trans (h2.trans h3))⟩
  · -- `v` is the last vertex: turn once more
    have h4 := linked_rot (U := [w]) (W := Z ++ [v]) (x := w) (y := v) (by simpa using hL2) rfl
      (by rw [← append_assoc]; exact getLast?_concat) h.1.symm
    refine ⟨Z, [], Or.inl (h1.trans (h2.trans ?_))⟩
    simpa using h4

open Classical in
/-- Put `w` next to `v`. -/
noncomputable def double (v w : V) (l : List V) : List V :=
  l.flatMap fun x => if x = v then [v, w] else [x]

theorem double_append (v w : V) (l m : List V) :
    double v w (l ++ m) = double v w l ++ double v w m := by simp [double]

theorem double_of_notMem {v w : V} {l : List V} (h : v ∉ l) : double v w l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mem_cons, not_or] at h
    rw [show a :: l = [a] ++ l from rfl, double_append, ih h.2]
    simp [double, Ne.symm h.1]

theorem double_split {v w : V} {X Y : List V} (hX : v ∉ X) (hY : v ∉ Y) :
    double v w (X ++ v :: Y) = X ++ v :: w :: Y := by
  rw [show X ++ v :: Y = X ++ ([v] ++ Y) from rfl, double_append, double_append,
    double_of_notMem hX, double_of_notMem hY]
  simp [double]

/-- **Twins can be merged.** Let `G` have the crossing property and `v`, `w` be twins. If backbites
link all Hamiltonian paths of `G` without `w`, they link all those of `G`. -/
theorem CrossingProperty.backbiteLinked_of_twins (hG : CrossingProperty G) {v w : V}
    (h : G.IsTrueTwin v w) (hG' : BackbiteLinked (G.induce {x | x ≠ w})) : BackbiteLinked G := by
  -- a path of the smaller graph, with `w` put next to `v`
  have hvw : v ≠ w := h.1.ne
  let ι : {x | x ≠ w} → V := Subtype.val
  let v' : {x | x ≠ w} := ⟨v, hvw⟩
  have hsplit : ∀ q, IsHamPath (G.induce {x | x ≠ w}) q → ∃ X Y : List V,
      q.map ι = X ++ v :: Y ∧ v ∉ X ∧ v ∉ Y ∧ IsHamPath G (X ++ v :: w :: Y) := by
    intro q hq
    have hmem : v ∈ q.map ι := mem_map.mpr ⟨v', hq.2.1 v', rfl⟩
    have hnd : (q.map ι).Nodup := hq.1.map Subtype.val_injective
    have hc : (q.map ι).IsChain G.Adj := isChain_map_of_isChain ι (fun _ _ h => h) hq.2.2
    have hw : w ∉ q.map ι := by
      intro h'
      obtain ⟨x, -, hx⟩ := mem_map.mp h'
      exact x.2 hx
    have hall : ∀ x, x ≠ w → x ∈ q.map ι := fun x hx =>
      mem_map.mpr ⟨⟨x, hx⟩, hq.2.1 _, rfl⟩
    obtain ⟨X, Y, e⟩ := append_of_mem hmem
    rw [e] at hnd hc hw hall
    have hn := nodup_append.mp hnd
    have hvX : v ∉ X := fun h' => hn.2.2 v h' v (by simp) rfl
    have hvY : v ∉ Y := (nodup_cons.mp hn.2.1).1
    simp only [mem_append, mem_cons, not_or] at hw
    refine ⟨X, Y, e, hvX, hvY, ?_, fun x => ?_, ?_⟩
    · have hp : X ++ v :: w :: Y ~ w :: (X ++ v :: Y) := by
        have := (Perm.swap w v Y).append_left X
        exact this.trans perm_middle
      rw [hp.nodup_iff, nodup_cons]
      exact ⟨by simp only [mem_append, mem_cons, not_or]; exact hw, hnd⟩
    · rcases eq_or_ne x w with rfl | hx
      · simp
      · have := hall x hx
        simp only [mem_append, mem_cons] at this ⊢
        tauto
    · have hc1 := isChain_append.mp hc
      have hc2 := isChain_cons.mp hc1.2.1
      refine isChain_append.mpr ⟨hc1.1, isChain_cons_cons.mpr ⟨h.1, isChain_cons.mpr
        ⟨fun y hy => ?_, hc2.2⟩⟩, fun x hx y hy => hc1.2.2 x hx y (by simpa using hy)⟩
      have hyY := mem_of_head? hy
      exact (h.2 y (by rintro rfl; exact hvY hyY) (by rintro rfl; exact hw.2.2 hyY)).mp
        (hc2.1 y hy)
  let E : List {x | x ≠ w} → List V := fun q => double v w (q.map ι)
  have hE : ∀ q, IsHamPath (G.induce {x | x ≠ w}) q → IsHamPath G (E q) := by
    intro q hq
    obtain ⟨X, Y, e, hX, hY, h1⟩ := hsplit q hq
    change IsHamPath G (double v w (q.map ι))
    rwa [e, double_split hX hY]
  -- turning a block round, with `w` still after `v`
  have hrev : ∀ (A B : List V), A.Nodup → IsHamPath G ((double v w A).reverse ++ B) →
      Linked G ((double v w A).reverse ++ B) (double v w A.reverse ++ B) := by
    intro A B hA hAB
    by_cases hv : v ∈ A
    · obtain ⟨X, Y, rfl⟩ := append_of_mem hv
      have hn := nodup_append.mp hA
      have hvX : v ∉ X := fun h' => hn.2.2 v h' v (by simp) rfl
      have hvY : v ∉ Y := (nodup_cons.mp hn.2.1).1
      have e1 : (double v w (X ++ v :: Y)).reverse ++ B
          = Y.reverse ++ w :: v :: (X.reverse ++ B) := by
        rw [double_split hvX hvY]; simp
      have e2 : double v w (X ++ v :: Y).reverse ++ B
          = Y.reverse ++ v :: w :: (X.reverse ++ B) := by
        rw [show (X ++ v :: Y).reverse = Y.reverse ++ v :: X.reverse by simp,
          double_split (by simpa using hvY) (by simpa using hvX)]
        simp
      rw [e1] at hAB ⊢
      rw [e2]
      exact (hG.linked_swap h.symm hAB).2
    · rw [double_of_notMem hv, double_of_notMem (by simpa using hv)]
      exact .refl
  have hhead : ∀ (A : List V), (double v w A).head? = A.head? := by
    rintro (_ | ⟨a, A⟩)
    · rfl
    · by_cases ha : a = v <;> simp [double, ha]
  have hmove : ∀ q q', IsHamPath (G.induce {x | x ≠ w}) q → Move (G.induce {x | x ≠ w}) q q' →
      Linked G (E q) (E q') := by
    intro q q' hq hm
    have hEq := hE q hq
    have hnd : (q.map ι).Nodup := hq.1.map Subtype.val_injective
    rcases hm with ⟨j, hj2, hj, hadj, rfl⟩ | rfl
    · have e0 : q.map ι = (q.take j).map ι ++ (q.drop j).map ι := by
        rw [← map_append, take_append_drop]
      have hA : ((q.take j).map ι).head? = some (ι (q[0]'(by omega))) := by
        rw [head?_map, head?_take, ite_eq_right (by omega), head?_eq_getElem?,
          getElem?_eq_getElem (by omega)]
        rfl
      have hB : ((q.drop j).map ι).head? = some (ι q[j]) := by
        rw [head?_map, head?_drop, getElem?_eq_getElem hj]
        rfl
      have e1 : E q = double v w ((q.take j).map ι) ++ double v w ((q.drop j).map ι) := by
        change double v w (q.map ι) = _
        rw [e0, double_append]
      have e2 : E ((q.take j).reverse ++ q.drop j)
          = double v w ((q.take j).map ι).reverse ++ double v w ((q.drop j).map ι) := by
        change double v w (((q.take j).reverse ++ q.drop j).map ι) = _
        rw [map_append, double_append, map_reverse]
      have h1 := linked_front (G := G) ((hhead _).trans hA) ((hhead _).trans hB) hadj
      rw [e2, e1]
      rw [e1] at hEq
      rw [e0] at hnd
      exact h1.trans (hrev _ _ (nodup_append.mp hnd).1 (h1.isHamPath hEq))
    · have h1 := Linked.reverse (G := G) (E q)
      have h2 := hrev (q.map ι) [] hnd (by simpa using h1.isHamPath hEq)
      change Linked G (E q) (double v w (q.reverse.map ι))
      rw [map_reverse]
      simpa using h1.trans (by simpa using h2)
  have hlift : ∀ q q', IsHamPath (G.induce {x | x ≠ w}) q →
      Linked (G.induce {x | x ≠ w}) q q' → Linked G (E q) (E q') := by
    intro q q' hq hqq
    induction hqq with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.trans (hmove _ _ (Linked.isHamPath h1 hq) h2)
  -- every path comes from one of the smaller graph
  have hdown : ∀ l, IsHamPath G l → ∃ q, IsHamPath (G.induce {x | x ≠ w}) q ∧ Linked G l (E q) := by
    intro l hl
    obtain ⟨X, Y, h1, h2⟩ := hG.exists_side h hl
    have hn := nodup_append.mp h1.1
    have hn2 := nodup_cons.mp hn.2.1
    have hn3 := nodup_cons.mp hn2.2
    have hvX : v ∉ X := fun h' => hn.2.2 v h' v (by simp) rfl
    have hwX : w ∉ X := fun h' => hn.2.2 w h' w (by simp) rfl
    have hvY : v ∉ Y := fun h' => hn2.1 (mem_cons_of_mem _ h')
    have hne : ∀ x ∈ X ++ v :: Y, x ≠ w := by
      rintro x hx rfl
      simp only [mem_append, mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hwX hx
      · exact hvw rfl
      · exact hn3.1 hx
    obtain ⟨q, hq⟩ : ∃ q : List {x | x ≠ w}, q.map ι = X ++ v :: Y :=
      ⟨(X ++ v :: Y).attachWith _ hne, attachWith_map_subtype_val hne⟩
    refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
    · refine Nodup.of_map ι ?_
      rw [hq]
      exact h1.1.sublist (((sublist_cons_self w Y).cons_cons v).append_left X)
    · intro x
      have : ι x ∈ X ++ v :: w :: Y := h1.2.1 _
      have hx : ι x ∈ q.map ι := by
        rw [hq]
        simp only [mem_append, mem_cons] at this ⊢
        rcases this with h' | h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact absurd h' x.2
        · exact Or.inr (Or.inr h')
      obtain ⟨y, hy, e⟩ := mem_map.mp hx
      rwa [← Subtype.val_injective e]
    · have hc := isChain_append.mp h1.2.2
      have hc2 := isChain_cons_cons.mp hc.2.1
      have hc3 := isChain_cons.mp hc2.2
      have : (q.map ι).IsChain G.Adj := by
        rw [hq]
        refine isChain_append.mpr ⟨hc.1, isChain_cons.mpr ⟨fun y hy => ?_, hc3.2⟩,
          fun x hx y hy => hc.2.2 x hx y (by simpa using hy)⟩
        have hyY := mem_of_head? hy
        exact (h.2 y (by rintro rfl; exact hvY hyY) (by rintro rfl; exact hn3.1 hyY)).mpr
          (hc3.1 y hy)
      exact (isChain_map ι).mp this
    · change Linked G l (double v w (q.map ι))
      rwa [hq, double_split hvX hvY]
  intro l m hl hm
  obtain ⟨q, hq, h1⟩ := hdown l hl
  obtain ⟨r, hr, h2⟩ := hdown m hm
  exact (h1.trans (hlift q r hq (hG' q r hq hr))).trans (h2.symm hm)

/-! ### Words -/

/-- Equal or joined. -/
def Near (H : SimpleGraph W) (a b : W) : Prop := a = b ∨ H.Adj a b

theorem Near.symm {a b : W} (h : Near H a b) : Near H b a := h.imp Eq.symm fun h => h.symm

/-- The word `w` has a crossing, read with `Near`: two consecutive letters `p q`, with the first
letter of `w` near `q` and the last near `p`. -/
def WordCrosses (H : SimpleGraph W) (w : List W) : Prop :=
  ∃ s t p q, w.head? = some s ∧ w.getLast? = some t ∧ [p, q] <:+: w ∧ Near H s q ∧ Near H t p

/-- A **tour word** for `H` and `S`: consecutive letters are equal or joined, every letter is there,
and those of `S` only once. -/
structure IsTourWord (H : SimpleGraph W) (S : W → Prop) (w : List W) : Prop where
  chain : w.IsChain (Near H)
  mem : ∀ a, a ∈ w
  once : ∀ X Y Z a, S a → w ≠ X ++ a :: Y ++ a :: Z

/-- **Repeated letters do not matter**: if the tour words without two equal letters in a row have a
crossing, all tour words of two letters or more have one. -/
theorem wordCrosses_of_steps {S : W → Prop}
    (h : ∀ w, IsTourWord H S w → w.IsChain H.Adj → 2 ≤ w.length → WordCrosses H w) {w : List W}
    (hw : IsTourWord H S w) (h2 : 2 ≤ w.length) : WordCrosses H w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with | _ n ih => ?_
  by_cases hc : w.IsChain H.Adj
  · exact h w hw hc h2
  -- two equal letters in a row
  obtain ⟨X, a, b, Y, rfl, hab⟩ : ∃ X a b Y, w = X ++ a :: b :: Y ∧ ¬H.Adj a b := by
    by_contra hcon
    push Not at hcon
    exact hc (isChain_iff_forall_rel_of_append_cons_cons.mpr fun a b X Y e => hcon X a b Y e)
  have hnear : Near H a b := isChain_iff_forall_rel_of_append_cons_cons.mp hw.chain rfl
  obtain rfl : a = b := hnear.resolve_right hab
  rcases Nat.lt_or_ge (X ++ a :: Y).length 2 with h1 | h1
  · -- the word is `a a`
    simp only [length_append, length_cons] at h1
    have hX : X = [] := eq_nil_of_length_eq_zero (by omega)
    have hY : Y = [] := eq_nil_of_length_eq_zero (by omega)
    subst hX hY
    exact ⟨a, a, a, a, rfl, rfl, infix_refl _, Or.inl rfl, Or.inl rfl⟩
  have hc' := isChain_append.mp hw.chain
  have hc2 := isChain_cons_cons.mp hc'.2.1
  have hw' : IsTourWord H S (X ++ a :: Y) := by
    refine ⟨isChain_append.mpr ⟨hc'.1, hc2.2, fun x hx y hy => hc'.2.2 x hx y (by simpa using hy)⟩,
      fun c => by simpa using hw.mem c, fun X' Y' Z' c hSc e => ?_⟩
    have hca : c ≠ a := by
      rintro rfl
      exact hw.once X [] Y c hSc (by simp)
    -- put the letter back
    have key : ∀ {L : List W} {P Q : List W}, L ++ a :: Y = P ++ c :: Q →
        (∃ P₂, P = L ++ a :: P₂ ∧ Y = P₂ ++ c :: Q) ∨
          ∃ Q₁, L = P ++ c :: Q₁ ∧ Q = Q₁ ++ a :: Y := by
      intro L P Q e
      rcases append_eq_append_iff.mp e with ⟨C, rfl, h'⟩ | ⟨C, rfl, h'⟩
      · rcases C with _ | ⟨d, C⟩
        · simp only [nil_append, cons.injEq] at h'
          exact absurd h'.1.symm hca
        · simp only [cons_append, cons.injEq] at h'
          exact Or.inl ⟨C, by rw [h'.1], h'.2⟩
      · rcases C with _ | ⟨d, C⟩
        · simp only [nil_append, cons.injEq] at h'
          exact absurd h'.1 hca
        · simp only [cons_append, cons.injEq] at h'
          exact Or.inr ⟨C, by rw [h'.1], h'.2⟩
    rcases key (P := X') (Q := Y' ++ c :: Z') (by simpa using e) with
      ⟨P₂, rfl, rfl⟩ | ⟨Q₁, rfl, e'⟩
    · exact hw.once (X ++ a :: a :: P₂) Y' Z' c hSc (by simp)
    · rcases key (P := Y') (Q := Z') e'.symm with ⟨P₂, rfl, rfl⟩ | ⟨Q₂, rfl, rfl⟩
      · exact hw.once X' (Q₁ ++ a :: a :: P₂) Z' c hSc (by simp)
      · exact hw.once X' Y' (Q₂ ++ a :: a :: Y) c hSc (by simp)
  obtain ⟨s, t, p, q, hs, ht, hpq, h3, h4⟩ :=
    ih (X ++ a :: Y).length (by rw [← hn]; simp) hw' h1 rfl
  refine ⟨s, t, p, q, ?_, ?_, ?_, h3, h4⟩
  · rcases X with _ | ⟨x, X⟩ <;> simpa using hs
  · simpa [getLast?_append, getLast?_cons_cons] using ht
  · rw [show X ++ a :: Y = (X ++ [a]) ++ Y by simp] at hpq
    rcases pair_infix_append hpq with h' | h' | ⟨h', h''⟩
    · exact h'.trans ⟨[], a :: Y, by simp⟩
    · exact h'.trans ⟨X ++ [a, a], [], by simp⟩
    · obtain rfl : a = p := by simpa using h'
      obtain ⟨Y, rfl⟩ : ∃ Y', Y = q :: Y' := by cases Y <;> simp_all
      exact ⟨X ++ [a], Y, by simp⟩

/-- Two letters paired by `w.zip w.tail` are consecutive in `w`. -/
theorem infix_of_mem_zip_tail {p q : W} : ∀ {w : List W}, (p, q) ∈ w.zip w.tail → [p, q] <:+: w
  | [], h => by simp at h
  | [_], h => by simp at h
  | a :: b :: w, h => by
    simp only [tail_cons, zip_cons_cons, mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨[], w, rfl⟩
    · exact (infix_of_mem_zip_tail h).trans (suffix_cons a _).isInfix

section Search

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {S : W → Prop} [DecidablePred S]

instance : DecidableRel (Near H) := fun a b => inferInstanceAs (Decidable (a = b ∨ H.Adj a b))

/-- The words of `n` letters whose consecutive letters are joined, with those of `S` at most once;
`L` lists the letters. -/
def stepWords (H : SimpleGraph W) [DecidableRel H.Adj] (S : W → Prop) [DecidablePred S]
    (L : List W) : ℕ → List (List W)
  | 0 => [[]]
  | n + 1 => (stepWords H S L n).flatMap fun w =>
      (L.filter fun a => (∀ b ∈ w.head?, H.Adj a b) ∧ (S a → a ∉ w)).map (· :: w)

theorem mem_stepWords {L : List W} (hL : ∀ a, a ∈ L) : ∀ {w : List W}, w.IsChain H.Adj →
    (∀ X Y Z a, S a → w ≠ X ++ a :: Y ++ a :: Z) → w ∈ stepWords H S L w.length
  | [], _, _ => by simp [stepWords]
  | a :: w, hc, ho => by
    have hc' := isChain_cons.mp hc
    refine mem_flatMap.mpr ⟨w, mem_stepWords hL hc'.2 fun X Y Z b hb e =>
      ho (a :: X) Y Z b hb (by simp [e]), mem_map.mpr ⟨a, mem_filter.mpr ⟨hL a, ?_⟩, rfl⟩⟩
    refine decide_eq_true ⟨hc'.1, fun hS ha => ?_⟩
    obtain ⟨Y, Z, rfl⟩ := append_of_mem ha
    exact ho [] Y Z a hS (by simp)

/-- `WordCrosses`, by a search along the word. -/
def crossesB (H : SimpleGraph W) [DecidableRel H.Adj] (w : List W) : Bool :=
  match w.head?, w.getLast? with
  | some s, some t => (w.zip w.tail).any fun p => decide (Near H s p.2 ∧ Near H t p.1)
  | _, _ => false

omit [Fintype W] in
theorem wordCrosses_of_crossesB {w : List W} (h : crossesB H w = true) : WordCrosses H w := by
  unfold crossesB at h
  split at h
  · next s t hs ht =>
    obtain ⟨⟨p, q⟩, hpq, h1⟩ := any_eq_true.mp h
    have h2 := of_decide_eq_true h1
    exact ⟨s, t, p, q, hs, ht, infix_of_mem_zip_tail hpq, h2⟩
  · simp at h

/-- **A finite check for all tour words**: no word of `N + 1` letters is left, and the shorter ones
that have every letter have a crossing. -/
theorem wordCrosses_of_check {L : List W} (hL : ∀ a, a ∈ L) (N : ℕ)
    (h0 : stepWords H S L (N + 1) = [])
    (h1 : ∀ n ≤ N, ∀ w ∈ stepWords H S L n, 2 ≤ n → (∀ a ∈ L, a ∈ w) → crossesB H w = true)
    {w : List W} (hw : IsTourWord H S w) (h2 : 2 ≤ w.length) : WordCrosses H w := by
  refine wordCrosses_of_steps (fun w hw hc h2 => ?_) hw h2
  have hN : w.length ≤ N := by
    by_contra hlt
    -- the end of the word, of `N + 1` letters
    have hs := mem_stepWords (S := S) hL (hc.drop (w.length - (N + 1))) fun X Y Z a ha e =>
      hw.once (w.take (w.length - (N + 1)) ++ X) Y Z a ha
        ((take_append_drop (w.length - (N + 1)) w).symm.trans (by rw [e]; simp))
    rw [length_drop, show w.length - (w.length - (N + 1)) = N + 1 by omega, h0] at hs
    simp at hs
  exact wordCrosses_of_crossesB
    (h1 _ hN w (mem_stepWords hL hc hw.once) h2 fun a _ => hw.mem a)

end Search

/-! ### Blow-ups -/

/-- `G` is a **blow-up** of `H` by `φ`: each vertex `a` of `H` is replaced by some vertices, those
that `φ` sends to `a`, all joined to each other, and joined to those of the neighbours of `a`. The
vertices in `S` are kept as they are. -/
structure IsBlowUp (G : SimpleGraph V) (H : SimpleGraph W) (S : W → Prop) (φ : V → W) : Prop where
  surj : Function.Surjective φ
  adj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ Near H (φ a) (φ b)
  single : ∀ a b, S (φ a) → φ a = φ b → a = b

/-- **A blow-up has the crossing property** when the tour words have crossings. -/
theorem IsBlowUp.crossingProperty {S : W → Prop} {φ : V → W} (h : IsBlowUp G H S φ)
    (h2 : ∃ a b : V, a ≠ b) (hH : ∀ w, IsTourWord H S w → 2 ≤ w.length → WordCrosses H w) :
    CrossingProperty G := by
  intro l hl
  have hlen : 2 ≤ l.length := by
    obtain ⟨a, b, hab⟩ := h2
    by_contra hlt
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem (hl.2.1 a)
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (hl.2.1 b)
    exact hab (by congr 1; omega)
  have hw : IsTourWord H S (l.map φ) := by
    refine ⟨isChain_map_of_isChain φ (fun a b hab => ((h.adj a b).mp hab).2) hl.2.2, fun a => ?_,
      fun X Y Z a hSa e => ?_⟩
    · obtain ⟨b, rfl⟩ := h.surj a
      exact mem_map_of_mem (hl.2.1 b)
    · obtain ⟨l₁, l₂, rfl, e1, e2⟩ := map_eq_append_iff.mp e
      obtain ⟨l₃, l₄, rfl, -, e3⟩ := map_eq_append_iff.mp e1
      obtain ⟨b, l₅, rfl, rfl, -⟩ := map_eq_cons_iff.mp e2
      obtain ⟨c, l₆, rfl, e4, -⟩ := map_eq_cons_iff.mp e3
      obtain rfl := h.single b c hSa e4.symm
      exact (nodup_append.mp hl.1).2.2 b (by simp) b (by simp) rfl
  obtain ⟨s, t, p, q, hs, ht, ⟨A, B, e⟩, h3, h4⟩ := hH _ hw (by simpa using hlen)
  obtain ⟨l₁, l₂, rfl, e1, -⟩ := map_eq_append_iff.mp e.symm
  obtain ⟨l₃, l₄, rfl, -, e3⟩ := map_eq_append_iff.mp e1
  obtain ⟨p, l₅, rfl, rfl, e4⟩ := map_eq_cons_iff.mp e3
  obtain ⟨q, l₆, rfl, rfl, e5⟩ := map_eq_cons_iff.mp e4
  obtain rfl : l₆ = [] := by simpa using e5
  have e6 : l₃ ++ [p, q] ++ l₂ = l₃ ++ p :: q :: l₂ := by simp
  rw [e6] at hl hs ht ⊢
  have h0 : 0 < (l₃ ++ p :: q :: l₂).length := by simp
  have hnd := hl.1
  refine ⟨l₃.length, by simp, (h.adj _ _).mpr ⟨fun he => ?_, ?_⟩,
    (h.adj _ _).mpr ⟨fun he => ?_, ?_⟩⟩
  · have := (hnd.getElem_inj_iff).mp he
    omega
  · rw [head?_map, head?_eq_getElem?, getElem?_eq_getElem h0] at hs
    obtain rfl := Option.some.inj hs
    simpa [getElem_append_right] using h3
  · have := (hnd.getElem_inj_iff).mp he
    simp at this
  · rw [getLast?_map, getLast?_eq_getElem?, getElem?_eq_getElem (by omega)] at ht
    obtain rfl := Option.some.inj ht
    simpa [getElem_append_right] using h4

/-- **Backbites link all Hamiltonian paths of every blow-up of `H`**, of any size, when they link
those of `H` and every tour word has a crossing. -/
theorem IsBlowUp.backbiteLinked {W : Type*} {H : SimpleGraph W} {S : W → Prop}
    (hH : ∀ w, IsTourWord H S w → 2 ≤ w.length → WordCrosses H w) (hlin : BackbiteLinked H) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} {φ : V → W}, Fintype.card V = n →
      IsBlowUp G H S φ → BackbiteLinked G := by
  intro n
  induction n with
  | zero =>
    intro V _ G φ hn h l m hl hm
    have := Fintype.card_eq_zero_iff.mp hn
    obtain rfl : l = [] := eq_nil_iff_forall_not_mem.mpr fun a => this.elim a
    obtain rfl : m = [] := eq_nil_iff_forall_not_mem.mpr fun a => this.elim a
    exact .refl
  | succ n ih =>
    intro V _ G φ hn h
    classical
    by_cases hinj : Function.Injective φ
    · let e : V ≃ W := Equiv.ofBijective φ ⟨hinj, h.surj⟩
      have iso : H ≃g G := (RelIso.symm ⟨e, by
        intro a b
        change H.Adj (φ a) (φ b) ↔ G.Adj a b
        rw [h.adj]
        exact ⟨fun h' => ⟨fun e => h'.ne (congrArg φ e), Or.inr h'⟩,
          fun h' => h'.2.resolve_left fun e => h'.1 (hinj e)⟩⟩)
      exact hlin.iso iso
    · obtain ⟨v, w, hvw, hne⟩ : ∃ v w, φ v = φ w ∧ v ≠ w := by
        simpa [Function.Injective] using hinj
      have htw : G.IsTrueTwin v w := ⟨(h.adj v w).mpr ⟨hne, Or.inl hvw⟩, fun x hxv hxw => by
        rw [h.adj, h.adj, hvw]
        simp [hxv.symm, hxw.symm]⟩
      refine (h.crossingProperty ⟨v, w, hne⟩ hH).backbiteLinked_of_twins htw ?_
      refine ih (φ := fun x => φ x.1) ?_ ⟨fun a => ?_, fun a b => ?_, fun a b hS hab => ?_⟩
      · rw [Set.card_ne_eq, hn]
        rfl
      · obtain ⟨x, rfl⟩ := h.surj a
        by_cases hx : x = w
        · exact ⟨⟨v, hne⟩, by rw [hx]; exact hvw⟩
        · exact ⟨⟨x, hx⟩, rfl⟩
      · change G.Adj a.1 b.1 ↔ _
        rw [h.adj, Ne, Ne, Subtype.ext_iff]
      · exact Subtype.ext (h.single a.1 b.1 hS hab)

/-- **A finite check for graphs of any size.** Let `H` have at most eight vertices, and let every
tour word have a crossing. Then backbites link all Hamiltonian paths of every blow-up of `H`. -/
theorem IsBlowUp.backbiteLinked_of_card_le_eight [Fintype V] [Fintype W] {S : W → Prop} {φ : V → W}
    (h : IsBlowUp G H S φ) (h8 : Fintype.card W ≤ 8) (h2 : ∃ a b : W, a ≠ b)
    (hH : ∀ w, IsTourWord H S w → 2 ≤ w.length → WordCrosses H w) : BackbiteLinked G := by
  have hid : IsBlowUp H H S id :=
    ⟨Function.surjective_id, fun a b => ⟨fun h => ⟨h.ne, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩,
      fun _ _ _ h => h⟩
  exact IsBlowUp.backbiteLinked hH
    ((hid.crossingProperty h2 hH).backbiteLinked_of_card_le_eight h8) _ rfl h

/-! ### Rings of three and of four beads -/

/-- The triangle with three beads: `3`, `4`, `5` are joined to each other, and `0`, `1`, `2` are
each joined to their own two of them. -/
def ringThree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈
    [(3, 4), (4, 5), (5, 3), (0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3)]

instance : DecidableRel ringThree.Adj := fun a b => by
  unfold ringThree; rw [SimpleGraph.fromRel_adj]; infer_instance

/-- **The triangle with three beads.** Take three vertices joined to each other, and three groups of
vertices of any sizes, each with all its vertices joined to each other and to its own two of the
three. Backbites link all Hamiltonian paths. -/
theorem backbiteLinked_ringThree [Fintype V] {φ : V → Fin 6}
    (h : IsBlowUp G ringThree (fun a => 3 ≤ a.val) φ) : BackbiteLinked G :=
  h.backbiteLinked_of_card_le_eight (by simp) ⟨0, 1, by decide⟩ fun _ hw h2 =>
    wordCrosses_of_check (L := finRange 6) mem_finRange 7 (by decide +kernel) (by decide +kernel)
      hw h2

/-- Four beads in a ring: `4`, `5`, `6`, `7` are joined to each other, and `0`, `1`, `2`, `3` are
each joined to two that follow each other in the ring `4 5 6 7`. -/
def ringFour : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈
    [(4, 5), (5, 6), (6, 7), (7, 4), (4, 6), (5, 7),
      (0, 4), (0, 5), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (3, 4)]

instance : DecidableRel ringFour.Adj := fun a b => by
  unfold ringFour; rw [SimpleGraph.fromRel_adj]; infer_instance

/-- **The ring of four beads**, groups of vertices of any sizes: backbites link all Hamiltonian
paths. -/
theorem backbiteLinked_ringFour [Fintype V] {φ : V → Fin 8}
    (h : IsBlowUp G ringFour (fun a => 4 ≤ a.val) φ) : BackbiteLinked G :=
  h.backbiteLinked_of_card_le_eight (by simp) ⟨0, 1, by decide⟩ fun _ hw h2 =>
    wordCrosses_of_check (L := finRange 8) mem_finRange 9 (by decide +kernel) (by decide +kernel)
      hw h2

end Backbite
