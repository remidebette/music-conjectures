module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import MusicConjectures.Paths.ThreeTours

/-!
# An even number of layers when the steps up make four tours

As in `ThreeTours.lean`, each layer holds three Hamilton cycles, and the first gap is filled with
one edge of each. Here the multiples of `s` have index 4, and the three edges have to join their
four classes: they must form a tree on the classes, and share no place. Then one tour is left
(`round_of_tree`).

Two steps `d`, `e`, equal or not, lead round the four classes: `d`, `e`, `d`, `e`
(`exists_steps_of_index_four`). So there is a circle of four classes, and from each class to the
next one edge for each place, no two with a common place. Say that these edges make four *passages*.

* `Four.tree_of_two`: two passages, two edges of one colour (cycle) in the first, three of another
  colour in the second. The third cycle has an edge that completes the tree, and it touches at most
  one edge in each of the two passages.
* `Four.exists_rich`: if there is no tree, one colour has three edges or more in every passage, when
  the classes have five places or more.
* `Four.exists_pair`: the two other cycles have edges without a common place that join two different
  pairs of classes. If not, one of the cycles would pass three times between two places and the
  rest. Then an edge of the first colour completes the tree.
* **`isHamiltonDecomposableInto_of_layers_four_tours`**: a step `a` whose multiples have index 4,
  and six steps that generate a subgroup of even index. The graph splits into four Hamilton cycles
  if the index is 2 and the subgroup has 17 elements or more, or if it has 19 or more.

The same plan is in a preprint that is not refereed, and of which we know no confirmation: Q. Peng
and P. Wu, *Hamilton decompositions of eight-regular abelian Cayley graphs* (zenodo.25152780), Lemma
10.2 pp. 26–27, by hand for classes of 13 places or more and by computer below, with a tree on the
classes and one cycle that is rich everywhere. The proof here does not rest on it: it takes classes
of 5 places or more, without a list of cases beyond the four classes themselves.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {C : Fin 3 → SimpleGraph T}

/-! ### A tree on four classes leaves one tour -/

/-- One end of the edge `a b` is in none of the classes of `L`, nor in the class of the other. -/
def Leaf (a b : Fin 4) (L : List (Fin 4)) : Prop := a ≠ b ∧ (a ∉ L ∨ b ∉ L)

instance (a b : Fin 4) (L : List (Fin 4)) : Decidable (Leaf a b L) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Three edges that form a tree on four classes: they can be taken off one after the other, each
with an end that no edge left over has in its class, and they join all classes. -/
def Tree (a b a' b' a'' b'' : Fin 4) : Prop :=
  (Leaf a b [a', b', a'', b''] ∧ Leaf a' b' [a'', b''] ∨
    Leaf a' b' [a, b, a'', b''] ∧ Leaf a b [a'', b'']) ∧ a'' ≠ b'' ∧
  ∀ g₀ g₁ g₂ g₃ : Bool, ![g₀, g₁, g₂, g₃] a = ![g₀, g₁, g₂, g₃] b →
    ![g₀, g₁, g₂, g₃] a' = ![g₀, g₁, g₂, g₃] b' → ![g₀, g₁, g₂, g₃] a'' = ![g₀, g₁, g₂, g₃] b'' →
      ∀ x, ![g₀, g₁, g₂, g₃] x = g₀

instance (a b a' b' a'' b'' : Fin 4) : Decidable (Tree a b a' b' a'' b'') :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

section tree

variable {κ : T → Fin 4} (cls : ∀ t t', κ t = κ t' ↔ ∃ k : ℕ, t' = t + k • s) {f : T → Bool}
include cls

/-- An edge with a leaf is taken off. -/
theorem peel {a b : T} {L : List T} (leaf : Leaf (κ a) (κ b) (L.map κ))
    (h : ∀ t, t ∉ a :: b :: L → f (t + s) = f t) (e : f a = f b) (e' : f (a + s) = f (b + s)) :
    ∀ t, t ∉ L → f (t + s) = f t := by
  have both : f (a + s) = f a ∧ f (b + s) = f b := by
    rcases leaf.2 with l | l
    · have := one_end cls h (a := a) (by simp) fun t ht k => by
        rcases List.mem_cons.1 ht with rfl | ht
        · rfl
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd k.symm leaf.1
        · exact absurd (k ▸ List.mem_map_of_mem ht) l
      exact ⟨this, by rw [← e', this, e]⟩
    · have := one_end cls h (a := b) (by simp) fun t ht k => by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd k leaf.1
        rcases List.mem_cons.1 ht with rfl | ht
        · rfl
        · exact absurd (k ▸ List.mem_map_of_mem ht) l
      exact ⟨by rw [e', this, e], this⟩
  intro t ht
  by_cases k : t = a
  · rw [k, both.1]
  · by_cases k' : t = b
    · rw [k', both.2]
    · exact h t (by simp [k, k', ht])

/-- **One tour is left**, for three edges that form a tree. -/
theorem round_of_tree {a b a' b' a'' b'' : T}
    (tree : Tree (κ a) (κ b) (κ a') (κ b') (κ a'') (κ b''))
    (h : ∀ t, t ∉ [a, b, a', b', a'', b''] → f (t + s) = f t)
    (e1 : f a = f b) (e1' : f (a + s) = f (b + s)) (e2 : f a' = f b')
    (e2' : f (a' + s) = f (b' + s)) (e3 : f a'' = f b'') (e3' : f (a'' + s) = f (b'' + s))
    (t t' : T) : f t = f t' := by
  obtain ⟨l, l3, all⟩ := tree
  have free : ∀ t, f (t + s) = f t := by
    have last := fun h' => peel cls (a := a'') (b := b'') (L := []) ⟨l3, by simp⟩ h' e3 e3'
    rcases l with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · have h2 := peel cls (a := a') (b := b') (L := [a'', b'']) l2
        (peel cls (L := [a', b', a'', b'']) l1 h e1 e1') e2 e2'
      exact fun t => last h2 t (by simp)
    · have h2 := peel cls (a := a) (b := b) (L := [a'', b'']) l2
        (peel cls (L := [a, b, a'', b'']) l1
          (fun t ht => h t (by simp only [List.mem_cons, not_or] at ht ⊢; tauto)) e2 e2') e1 e1'
      exact fun t => last h2 t (by simp)
  have same : ∀ {t t'}, κ t = κ t' → f t = f t' := fun {t t'} k => by
    obtain ⟨n, rfl⟩ := (cls _ _).1 k
    exact (walk_eq (E := fun _ => False) (fun t _ => free t) t n fun _ _ => id).symm
  classical
  let g : Fin 4 → Bool := fun x => decide (∃ t, κ t = x ∧ f t = true)
  have hg : ∀ t, g (κ t) = f t := fun t => by
    by_cases k : f t = true
    · rw [k]; exact decide_eq_true ⟨t, rfl, k⟩
    · rw [Bool.not_eq_true] at k
      rw [k]
      exact decide_eq_false fun ⟨t', k', k''⟩ => by simp [same k', k] at k''
  have vec : ![g 0, g 1, g 2, g 3] = g := by funext x; fin_cases x <;> rfl
  have c := all (g 0) (g 1) (g 2) (g 3)
  rw [vec, hg, hg, hg, hg, hg, hg] at c
  rw [← hg t, ← hg t', c e1 e2 e3 (κ t), c e1 e2 e3 (κ t')]

end tree

/-! ### The three edges exist -/

namespace Four

/-- Four classes in a circle, with an edge from each place to the next class, and no two of these
edges with a common place on the same side. -/
structure Ring (κ : T → Fin 4) (up : T → T) (C : Fin 3 → SimpleGraph T) : Prop where
  next : ∀ t, κ (up t) = κ t + 1
  inj : ∀ t t', up t = up t' → t = t'
  surj : ∀ x, ∃ t, κ t = x
  deg : ∀ r v, ((C r).neighborSet v).encard = 2
  conn : ∀ r, (C r).Connected

/-- Three edges, one of each cycle, that share no place and form a tree on the classes. -/
def Good (κ : T → Fin 4) (C : Fin 3 → SimpleGraph T) : Prop :=
  ∃ r r' r'' : Fin 3, r ≠ r' ∧ r ≠ r'' ∧ r' ≠ r'' ∧ ∃ a b a' b' a'' b'' : T, (C r).Adj a b ∧
    (C r').Adj a' b' ∧ (C r'').Adj a'' b'' ∧ [a, b, a', b', a'', b''].Nodup ∧
      Tree (κ a) (κ b) (κ a') (κ b') (κ a'') (κ b'')

variable {κ : T → Fin 4} {up : T → T}

omit [AddCommGroup T]

/-- Places touch few of the edges from the class `i` to the next: only those in one of the two
classes count. -/
theorem Ring.pick (R : Ring κ up C) {i : Fin 4} {N : Finset T} (hN : ∀ t ∈ N, κ t = i) (E : List T)
    (few : E.countP (fun z => κ z = i ∨ κ z = i + 1) < N.card) :
    ∃ t ∈ N, t ∉ E ∧ up t ∉ E := by
  classical
  by_contra no
  push Not at no
  let F := (E.filter fun z => κ z = i ∨ κ z = i + 1).toFinset
  have ne : ∀ i : Fin 4, i ≠ i + 1 := by decide
  have := Finset.card_le_card_of_injOn (s := N) (t := F) (fun t => if t ∈ E then t else up t)
    (fun t ht => by
      have k := hN t ht
      simp only [F, List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, decide_eq_true_eq]
      split_ifs with h
      · exact ⟨h, Or.inl k⟩
      · exact ⟨no t ht h, Or.inr (by rw [R.next, k])⟩)
    (fun t ht t' ht' h => by
      have k := hN t ht
      have k' := hN t' ht'
      have h := h
      dsimp only at h
      split_ifs at h with h1 h2 h2
      · exact h
      · exact absurd (by rw [← R.next, ← h, k, k']) (ne (κ t'))
      · exact absurd (by rw [← R.next, h, k, k']) (ne (κ t))
      · exact R.inj _ _ h)
  have : F.card ≤ _ := List.toFinset_card_le _
  rw [← List.countP_eq_length_filter] at this
  omega

/-- A connected graph has an edge out of a set that is not empty and not everything. -/
theorem exists_out {D : SimpleGraph T} {P : T → Prop} {v w : T} (h : D.Reachable v w) (hv : P v)
    (hw : ¬ P w) : ∃ a b, D.Adj a b ∧ P a ∧ ¬ P b := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {t | P t} hv hw
  exact ⟨d.fst, d.snd, d.adj, h1, h2⟩

/-- A class that the passages from `i` and from `j` do not join to the class `i`. -/
def Apart (i j x : Fin 4) : Prop :=
  x ≠ i ∧ x ≠ i + 1 ∧ ((j = i + 1 ∨ j + 1 = i) → x ≠ j ∧ x ≠ j + 1)

instance (i j x : Fin 4) : Decidable (Apart i j x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem apart_tree : ∀ i j x y : Fin 4, i ≠ j → ¬ Apart i j x → Apart i j y →
    Tree i (i + 1) j (j + 1) x y := by decide +kernel

theorem apart_count : ∀ i j x y : Fin 4, i ≠ j → ¬ Apart i j x → Apart i j y →
    ¬ ((x = i ∨ x = i + 1) ∧ (y = i ∨ y = i + 1)) ∧
    ¬ ((x = j ∨ x = j + 1) ∧ (y = j ∨ y = j + 1)) ∧
    ¬ ((i = j ∨ i = j + 1) ∧ (i + 1 = j ∨ i + 1 = j + 1)) := by decide +kernel

theorem exists_apart : ∀ i j : Fin 4, i ≠ j → ∃ y, Apart i j y := by decide

/-- **Two edges in one passage and three in another**, of two cycles (two are enough if the
passages are opposite). -/
theorem Ring.tree_of_two (R : Ring κ up C) {a b : Fin 3} (ab : a ≠ b) {i j : Fin 4} (ij : i ≠ j)
    {N N' : Finset T} (hN : ∀ t ∈ N, κ t = i ∧ (C a).Adj t (up t))
    (hN' : ∀ t ∈ N', κ t = j ∧ (C b).Adj t (up t)) (two : 2 ≤ N.card)
    (more : 3 ≤ N'.card ∨ j = i + 2 ∧ 2 ≤ N'.card) : Good κ C := by
  obtain ⟨c, ac, bc⟩ := (by decide : ∀ r r' : Fin 3, ∃ r'', r ≠ r'' ∧ r' ≠ r'') a b
  obtain ⟨y, hy⟩ := exists_apart i j ij
  obtain ⟨v₀, hv₀⟩ := R.surj i
  obtain ⟨w₀, hw₀⟩ := R.surj y
  obtain ⟨v, w, e, hv, hw⟩ := exists_out (P := fun t => ¬ Apart i j (κ t))
    ((R.conn c).preconnected v₀ w₀) (by rw [hv₀]; exact fun h => h.1 rfl) (by rwa [hw₀, not_not])
  rw [not_not] at hw
  obtain ⟨c1, c2, c3⟩ := apart_count i j _ _ ij hv hw
  obtain ⟨t, ht, t1, t2⟩ := R.pick (i := i) (fun t ht => (hN t ht).1) [v, w] (by
    refine lt_of_lt_of_le ?_ two
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> omega)
  obtain ⟨kt, at'⟩ := hN t ht
  have ku := R.next t
  rw [kt] at ku
  obtain ⟨u, hu, u1, u2⟩ := R.pick (i := j) (fun t ht => (hN' t ht).1) [v, w, t, up t] (by
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, kt, ku]
    rcases more with more | ⟨rfl, more⟩
    · split_ifs <;> omega
    · have : ∀ i : Fin 4, ¬ (i = i + 2 ∨ i = i + 2 + 1) ∧
          ¬ (i + 1 = i + 2 ∨ i + 1 = i + 2 + 1) := by decide
      rw [ite_eq_right (this i).1, ite_eq_right (this i).2]
      split_ifs <;> omega)
  obtain ⟨kt', au⟩ := hN' u hu
  have ku' := R.next u
  rw [kt'] at ku'
  refine ⟨a, b, c, ab, ac, bc, t, up t, u, up u, v, w, at', au, e, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true] at t1 t2 u1 u2 ⊢
    exact ⟨⟨at'.ne, Ne.symm u1.2.2.1, Ne.symm u2.2.2.1, t1⟩,
      ⟨Ne.symm u1.2.2.2, Ne.symm u2.2.2.2, t2⟩, ⟨au.ne, u1.1, u1.2.1⟩, ⟨u2.1, u2.2.1⟩, e.ne⟩
  · rw [kt, ku, kt', ku']
    exact apart_tree i j _ _ ij hv hw

/-- **One cycle has three edges or more in every passage**, or there is a tree. -/
theorem Ring.exists_rich [Fintype T] (R : Ring κ up C) (edge : ∀ t, ∃ r, (C r).Adj t (up t))
    (size : ∀ i, 5 ≤ (Finset.univ.filter fun t => κ t = i).card) (no : ¬ Good κ C) :
    ∃ a, ∀ i, ∃ N : Finset T, (∀ t ∈ N, κ t = i ∧ (C a).Adj t (up t)) ∧ 3 ≤ N.card := by
  classical
  choose g hg using edge
  let N : Fin 3 → Fin 4 → Finset T := fun a i => Finset.univ.filter fun t => κ t = i ∧ g t = a
  have hN : ∀ a i, ∀ t ∈ N a i, κ t = i ∧ (C a).Adj t (up t) := fun a i t ht => by
    obtain ⟨-, k, k'⟩ := Finset.mem_filter.1 ht
    exact ⟨k, k' ▸ hg t⟩
  have sum : ∀ i, 5 ≤ (N 0 i).card + (N 1 i).card + (N 2 i).card := fun i => by
    refine (size i).trans (le_of_eq ?_)
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (by simp), Fin.sum_univ_three]
    simp only [N, Finset.filter_filter]
  have near : ∀ {a b i j}, a ≠ b → i ≠ j → 2 ≤ (N a i).card → (N b j).card ≤ 2 :=
    fun {a b i j} ab ij h => by
      by_contra k
      exact no (R.tree_of_two ab ij (hN a i) (hN b j) h (Or.inl (by omega)))
  have far : ∀ {a b}, a ≠ b → 2 ≤ (N a 0).card → (N b 2).card ≤ 1 := fun {a b} ab h => by
    by_contra k
    exact no (R.tree_of_two ab (by decide) (hN a 0) (hN b 2) h (Or.inr ⟨rfl, by omega⟩))
  have low : ∀ {a b i j}, a ≠ b → i ≠ j → 3 ≤ (N a i).card → (N b j).card ≤ 1 :=
    fun {a b i j} ab ij h => by
      by_contra k
      have := near ab.symm ij.symm (i := j) (j := i) (by omega)
      omega
  have spread : ∀ {a i j}, i ≠ j → 3 ≤ (N a i).card → 3 ≤ (N a j).card := fun {a i j} ij h => by
    have := sum j
    have l := fun b (ab : a ≠ b) => low ab ij h
    fin_cases a
    · have := l 1 (by decide); have := l 2 (by decide); dsimp at *; omega
    · have := l 0 (by decide); have := l 2 (by decide); dsimp at *; omega
    · have := l 0 (by decide); have := l 1 (by decide); dsimp at *; omega
  obtain ⟨a, i, h⟩ : ∃ a i, 3 ≤ (N a i).card := by
    by_contra k
    push Not at k
    have := sum 0
    have := sum 2
    have := k 0 0
    have := k 1 0
    have := k 2 0
    have := k 0 2
    have := k 1 2
    have := k 2 2
    have := far (a := 0) (b := 1) (by decide)
    have := far (a := 0) (b := 2) (by decide)
    have := far (a := 1) (b := 0) (by decide)
    have := far (a := 1) (b := 2) (by decide)
    have := far (a := 2) (b := 0) (by decide)
    have := far (a := 2) (b := 1) (by decide)
    omega
  exact ⟨a, fun j => ⟨N a j, hN a j, by
    by_cases ij : i = j
    · exact ij ▸ h
    · exact spread ij h⟩⟩

theorem exists_others : ∀ x y : Fin 4, x ≠ y → ∃ z w, z ≠ w ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧
    ∀ k, k = x ∨ k = y ∨ k = z ∨ k = w := by decide +kernel

/-- **An edge of a cycle that joins two classes** other than the two of `x` and `y`, and touches
neither `x` nor `y`. -/
theorem Ring.exists_pair [Finite T] (R : Ring κ up C) (c : Fin 3) {x y : T} (xy : κ x ≠ κ y)
    (two : ∃ t, κ t = κ x ∧ t ≠ x) :
    ∃ v w, (C c).Adj v w ∧ κ v ≠ κ w ∧ ¬ (κ v = κ x ∧ κ w = κ y) ∧ ¬ (κ v = κ y ∧ κ w = κ x) ∧
      v ≠ x ∧ v ≠ y ∧ w ≠ x ∧ w ≠ y := by
  classical
  have := Fintype.ofFinite T
  by_contra no
  push Not at no
  obtain ⟨z, w, zw, zx, zy, wx, wy, all⟩ := exists_others _ _ xy
  set D := C c with hD
  have fin : ∀ v, (D.neighborSet v).ncard = 2 := fun v => by
    rw [Set.ncard_def, R.deg c v]; rfl
  have cyc : D.IsCycles := fun v _ => fin v
  -- the edges at `x` and at `y`
  let S : Finset (T × T) := Finset.univ.filter fun e => D.Adj e.2 e.1 ∧ (e.2 = x ∨ e.2 = y)
  have cardS : S.card ≤ 4 := by
    have sub : S ⊆ (D.neighborSet x).toFinset ×ˢ {x} ∪ (D.neighborSet y).toFinset ×ˢ {y} := by
      rintro ⟨e, p⟩ h
      obtain ⟨-, h, rfl | rfl⟩ := Finset.mem_filter.1 h <;> simp_all
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product, ← Set.ncard_eq_toFinset_card',
      ← Set.ncard_eq_toFinset_card', fin, fin]
    simp
  -- a set that only they leave uses two of them
  have two_le : ∀ (P : T → Prop) [DecidablePred P], (∃ t, P t) → ¬ P x →
      (∀ a b, D.Adj a b → P a → ¬ P b → b = x ∨ b = y) →
      2 ≤ (S.filter fun e => P e.1).card := by
    intro P _ ⟨t, ht⟩ hx out
    obtain ⟨a, b, ab, ha, hb⟩ := exists_out ((R.conn c).preconnected t x) ht hx
    obtain ⟨a', b', ab', ha', hb'⟩ := exists_out (cyc.reachable_deleteEdges ab) ha hb
    rw [deleteEdges_adj] at ab'
    refine Finset.one_lt_card.2 ⟨(a, b), ?_, (a', b'), ?_, fun k => ab'.2 ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨ab.symm, out a b ab ha hb⟩, ha⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨ab'.1.symm, out a' b' ab'.1 ha' hb'⟩, ha'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      rfl
  have single : ∀ k, k ≠ κ x → k ≠ κ y → 2 ≤ (S.filter fun e => κ e.1 = k).card := fun k kx ky =>
    two_le (fun t => κ t = k) (R.surj k) (Ne.symm kx) fun a b ab ha hb => by
      by_contra h
      rw [not_or] at h
      exact h.2 (no a b ab (fun h => hb (h ▸ ha)) (fun h => absurd (ha.symm.trans h) kx)
        (fun h => absurd (ha.symm.trans h) ky) (by rintro rfl; exact kx ha.symm)
        (by rintro rfl; exact ky ha.symm) h.1)
  have h1 := single z zx zy
  have h2 := single w wx wy
  have h3 := two_le (fun t => (κ t = κ x ∨ κ t = κ y) ∧ t ≠ x ∧ t ≠ y)
    (by
      obtain ⟨t, k, tx⟩ := two
      exact ⟨t, Or.inl k, tx, by rintro rfl; exact xy k.symm⟩)
    (fun h => h.2.1 rfl) fun a b ab ha hb => by
      by_contra h
      rw [not_or] at h
      have kb : κ b ≠ κ x ∧ κ b ≠ κ y := by
        constructor <;> intro k <;> exact hb ⟨by tauto, h⟩
      exact h.2 (no a b ab (fun k => by rcases ha.1 with l | l <;> rw [k] at l <;> tauto)
        (fun _ => kb.2) (fun _ => kb.1) ha.2.1 ha.2.2 h.1)
  have d1 : Disjoint (S.filter fun e => κ e.1 = z) (S.filter fun e => κ e.1 = w) :=
    Finset.disjoint_filter.2 fun e _ h h' => zw (h.symm.trans h')
  have d2 : Disjoint ((S.filter fun e => κ e.1 = z) ∪ (S.filter fun e => κ e.1 = w))
      (S.filter fun e => (κ e.1 = κ x ∨ κ e.1 = κ y) ∧ e.1 ≠ x ∧ e.1 ≠ y) := by
    rw [Finset.disjoint_union_left]
    constructor <;> refine Finset.disjoint_filter.2 fun e _ h h' => ?_ <;>
      rcases h'.1 with k | k <;> rw [h] at k <;> tauto
  have := Finset.card_le_card (Finset.union_subset (Finset.union_subset
    (Finset.filter_subset (fun e : T × T => κ e.1 = z) S) (Finset.filter_subset (κ ·.1 = w) S))
    (Finset.filter_subset (fun e : T × T => (κ e.1 = κ x ∨ κ e.1 = κ y) ∧ e.1 ≠ x ∧ e.1 ≠ y) S))
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at this
  omega

theorem exists_last : ∀ x y v w : Fin 4, x ≠ y → v ≠ w → ¬ (v = x ∧ w = y) → ¬ (v = y ∧ w = x) →
    ∃ i, Tree x y v w i (i + 1) ∧ [x, y, v, w].countP (fun z => z = i ∨ z = i + 1) ≤ 2 := by
  decide +kernel

/-- **The three edges**, for classes of five places or more. -/
theorem Ring.good [Fintype T] (R : Ring κ up C) (edge : ∀ t, ∃ r, (C r).Adj t (up t))
    (size : ∀ i, 5 ≤ (Finset.univ.filter fun t => κ t = i).card) : Good κ C := by
  classical
  by_contra no
  obtain ⟨a, rich⟩ := R.exists_rich edge size no
  obtain ⟨b, c, ab, ac, bc⟩ :=
    (by decide : ∀ r : Fin 3, ∃ r' r'', r ≠ r' ∧ r ≠ r'' ∧ r' ≠ r'') a
  obtain ⟨v₀, hv₀⟩ := R.surj 0
  obtain ⟨w₀, hw₀⟩ := R.surj 1
  obtain ⟨x, y, xy, hx, hy⟩ := exists_out (P := fun t => κ t = 0)
    ((R.conn b).preconnected v₀ w₀) hv₀ (by rw [hw₀]; decide)
  have kxy : κ x ≠ κ y := fun k => hy (k ▸ hx)
  obtain ⟨t, ht, tx⟩ := Finset.exists_mem_ne (s := Finset.univ.filter fun t => κ t = κ x)
    (by have := size (κ x); omega) x
  obtain ⟨v, w, vw, kvw, n1, n2, vx, vy, wx, wy⟩ :=
    R.exists_pair c kxy ⟨t, (Finset.mem_filter.1 ht).2, tx⟩
  obtain ⟨i, tree, few⟩ := exists_last _ _ _ _ kxy kvw n1 n2
  obtain ⟨N, hN, three⟩ := rich i
  obtain ⟨u, hu, u1, u2⟩ := R.pick (fun t ht => (hN t ht).1) [x, y, v, w] (by
    refine lt_of_le_of_lt ?_ (show 2 < N.card by omega)
    simpa [List.countP_cons] using few)
  obtain ⟨ku, au⟩ := hN u hu
  refine no ⟨b, c, a, bc, ab.symm, ac.symm, x, y, v, w, u, up u, xy, vw, au, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true] at u1 u2 ⊢
    exact ⟨⟨xy.ne, vx.symm, wx.symm, Ne.symm u1.1, Ne.symm u2.1⟩,
      ⟨vy.symm, wy.symm, Ne.symm u1.2.1, Ne.symm u2.2.1⟩,
      ⟨vw.ne, Ne.symm u1.2.2.1, Ne.symm u2.2.2.1⟩, ⟨Ne.symm u1.2.2.2, Ne.symm u2.2.2.2⟩, au.ne⟩
  · rw [R.next, ku]
    exact tree

end Four

/-! ### Groups -/

section four

variable {S : AddSubgroup T} (four : S.index = 4)
include four

/-- **Two steps that lead round the four classes**, `d`, `e`, `d`, `e`, among steps that
generate. -/
theorem exists_steps_of_index_four {D : Set T} (gen : AddSubgroup.closure D = ⊤) :
    ∃ d ∈ D, ∃ e ∈ D, d ∉ S ∧ e ∉ S ∧ d + e ∉ S ∧ d + e + e ∉ S ∧ d + e + d + e ∈ S := by
  have mul : ∀ d : T, d + d + d + d ∈ S := fun d => by
    have := S.nsmul_index_mem d
    rwa [four, show 4 • d = d + d + d + d by abel] at this
  have out : ∀ K : AddSubgroup T, K ≠ ⊤ → ∃ d ∈ D, d ∉ K := fun K hK => by
    by_contra no
    push Not at no
    exact hK (by rw [eq_top_iff, ← gen, AddSubgroup.closure_le]; exact no)
  by_cases h : ∃ d ∈ D, d + d ∉ S
  · obtain ⟨d, hd, h⟩ := h
    have h1 : d ∉ S := fun k => h (S.add_mem k k)
    exact ⟨d, hd, d, hd, h1, h1, h, fun k => h1 (by simpa using S.sub_mem (mul d) k), mul d⟩
  · push Not at h
    obtain ⟨d, hd, d1⟩ := out S (by rintro rfl; simp at four)
    have d2 := h d hd
    let K : AddSubgroup T :=
      { carrier := {t | t ∈ S ∨ t - d ∈ S}
        zero_mem' := Or.inl S.zero_mem
        add_mem' := by
          rintro a b (ha | ha) (hb | hb)
          · exact Or.inl (S.add_mem ha hb)
          · exact Or.inr (by simpa [add_sub_assoc] using S.add_mem ha hb)
          · exact Or.inr (by simpa [add_sub_right_comm] using S.add_mem ha hb)
          · refine Or.inl ?_
            have := S.add_mem (S.add_mem ha hb) d2
            rwa [show a - d + (b - d) + (d + d) = a + b by abel] at this
        neg_mem' := by
          rintro a (ha | ha)
          · exact Or.inl (S.neg_mem ha)
          · refine Or.inr ?_
            have := S.neg_mem (S.add_mem ha d2)
            rwa [show -(a - d + (d + d)) = -a - d by abel] at this }
    obtain ⟨e, he, e1⟩ := out K fun hK => by
      -- the quotient would have two elements
      have card : Nat.card (T ⧸ S) = 4 := four
      have sur : Function.Surjective (![0, (d : T ⧸ S)] : Fin 2 → T ⧸ S) := fun x => by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        rcases (hK ▸ AddSubgroup.mem_top t : t ∈ K) with ht | ht
        · exact ⟨0, ((QuotientAddGroup.eq_zero_iff t).2 ht).symm⟩
        · refine ⟨1, ?_⟩
          rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero] at ht
          exact ht.symm
      have := Nat.card_le_card_of_surjective _ sur
      rw [card, Nat.card_fin] at this
      omega
    have e2 := h e he
    have e3 : e ∉ S ∧ e - d ∉ S := not_or.1 e1
    refine ⟨d, hd, e, he, d1, e3.1, fun k => e3.2 ?_, fun k => d1 ?_, ?_⟩
    · have := S.sub_mem k d2
      rwa [show d + e - (d + d) = e - d by abel] at this
    · rw [add_assoc] at k
      exact (S.add_mem_cancel_right e2).1 k
    · rw [show d + e + d + e = d + d + (e + e) by abel]
      exact S.add_mem d2 e2

/-- Every element is in one of the four classes. -/
theorem cover_of_index_four {d e : T} (h1 : d ∉ S) (h2 : e ∉ S) (h3 : d + e ∉ S)
    (h4 : d + e + e ∉ S) (t : T) : t ∈ S ∨ t - d ∈ S ∨ t - (d + e) ∈ S ∨ t + e ∈ S := by
  have card : Nat.card (T ⧸ S) = 4 := four
  have := Nat.finite_of_card_ne_zero (α := T ⧸ S) (by omega)
  let v : Fin 4 → T := ![0, d, d + e, -e]
  have inj : Function.Injective fun i => (v i : T ⧸ S) := by
    have key : ∀ i j, i < j → ¬ -v i + v j ∈ S := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [v]
      · exact h1
      · exact h3
      · exact h2
      · exact h2
      · rwa [show -d + -e = -(d + e) by abel, neg_mem_iff]
      · rwa [show -e + -d + -e = -(d + e + e) by abel, neg_mem_iff]
    intro i j hij
    have hij := QuotientAddGroup.eq.1 hij
    rcases lt_trichotomy i j with k | k | k
    · exact absurd hij (key i j k)
    · exact k
    · refine absurd ?_ (key j i k)
      rw [← neg_mem_iff]
      rwa [show -(-v j + v i) = -v i + v j by abel]
  obtain ⟨i, hi⟩ := ((Nat.bijective_iff_injective_and_card _).2
    ⟨inj, by rw [Nat.card_fin, card]⟩).2 (t : T ⧸ S)
  have hi := QuotientAddGroup.eq.1 hi
  fin_cases i <;> simp [v] at hi
  · exact Or.inl hi
  · exact Or.inr (Or.inl (by rwa [sub_eq_neg_add]))
  · exact Or.inr (Or.inr (Or.inl (by rwa [show t - (d + e) = -e + -d + t by abel])))
  · exact Or.inr (Or.inr (Or.inr (by rwa [add_comm])))

end four

/-- **The first gap filled** when the multiples of `s` have index 4. -/
theorem exists_state_of_index_four [Finite T] [DecidableEq T]
    (four : (AddSubgroup.zmultiples s).index = 4)
    (size : 5 ≤ Nat.card (AddSubgroup.zmultiples s)) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (conn : ∀ r, (C r).Connected) {D : Set T} (gen : AddSubgroup.closure D = ⊤)
    (edge : ∀ d ∈ D, ∀ t, ∃ r, (C r).Adj t (t + d)) (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨d, hd, e, he, h1, h2, h3, h4, h5⟩ := exists_steps_of_index_four four gen
  have cover := cover_of_index_four four h1 h2 h3 h4
  set S := AddSubgroup.zmultiples s with hS
  -- the four classes, and the step from each to the next
  let v : Fin 4 → T := ![0, d, d + e, d + e + d]
  let w : Fin 4 → T := ![d, e, d, e]
  have h6 : d + e + d ∉ S := fun k => h2 (by simpa using S.sub_mem h5 k)
  have apart : ∀ i j, v i - v j ∈ S → i = j := by
    have key : ∀ i j, i < j → v j - v i ∉ S := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [v]
      · exact h1
      · exact h3
      · exact h6
      · exact h2
      · exact h3
      · exact h1
    intro i j k
    rcases lt_trichotomy i j with l | l | l
    · exact absurd (by rw [← neg_mem_iff, neg_sub]; exact k) (key i j l)
    · exact l
    · exact absurd k (key j i l)
  have ex : ∀ t, ∃ i, t - v i ∈ S := fun t => by
    rcases cover t with k | k | k | k
    · exact ⟨0, by simpa [v] using k⟩
    · exact ⟨1, by simpa [v] using k⟩
    · exact ⟨2, by simpa [v] using k⟩
    · refine ⟨3, ?_⟩
      have := S.sub_mem k h5
      rwa [show t + e - (d + e + d + e) = t - (d + e + d) by abel] at this
  choose κ hκ using ex
  have eq : ∀ {t i}, t - v i ∈ S → κ t = i := fun {t i} k => apart _ _ (by
    have := S.sub_mem k (hκ t)
    rwa [show t - v i - (t - v (κ t)) = v (κ t) - v i by abel] at this)
  have cls₀ : ∀ t t', κ t = κ t' ↔ t' - t ∈ S := fun t t' => by
    constructor
    · intro k
      have := S.sub_mem (hκ t') (k ▸ hκ t)
      rwa [show t' - v (κ t') - (t - v (κ t')) = t' - t by abel] at this
    · intro k
      refine (eq ?_).symm
      have := S.add_mem k (hκ t)
      rwa [show t' - t + (t - v (κ t)) = t' - v (κ t) by abel] at this
  have cls : ∀ t t', κ t = κ t' ↔ ∃ k : ℕ, t' = t + k • s := fun t t' => by
    rw [cls₀, hS, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    exact exists_congr fun k => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have vw : ∀ i, v i + w i - v (i + 1) ∈ S := by
    intro i
    fin_cases i <;> simp [v, w]
    exact h5
  have next : ∀ t, κ (t + w (κ t)) = κ t + 1 := fun t => eq (by
    have := S.add_mem (hκ t) (vw (κ t))
    rwa [show t - v (κ t) + (v (κ t) + w (κ t) - v (κ t + 1)) = t + w (κ t) - v (κ t + 1) by
      abel] at this)
  have ring : Four.Ring κ (fun t => t + w (κ t)) C :=
    { next := next
      inj := fun t t' k => by
        have l : κ t + 1 = κ t' + 1 := by rw [← next, ← next]; exact congrArg κ k
        have l := add_right_cancel l
        rw [l] at k
        exact add_right_cancel k
      surj := fun i => ⟨v i, eq (by simp)⟩
      deg := deg
      conn := conn }
  have wD : ∀ i, w i ∈ D := by
    intro i
    fin_cases i
    exacts [hd, he, hd, he]
  have cardS : ∀ i, 5 ≤ (Finset.univ.filter fun t => κ t = i).card := fun i => by
    refine size.trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (fun x : S => (x : T) + v i)
      (fun x _ => by simpa using eq (t := x + v i) (by simp))
      fun x _ y _ k => Subtype.ext (add_right_cancel k)
  obtain ⟨r, r', r'', r1, r2, r3, a, b, a', b', a'', b'', e1, e2, e3, nodup, tree⟩ :=
    ring.good (fun t => edge _ (wD _) t) cardS
  exact exists_state_of_three r1 r2 r3 e1 e2 e3 nodup
    (fun f f0 e1 e1' e2 e2' e3 e3' => round_of_tree cls tree f0 e1 e1' e2 e2' e3 e3') hm

/-- **Layers with three cycles, and a step that makes four tours**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_four_tours {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (ha : (AddSubgroup.zmultiples a).index = 4)
    (even : Even H.index) (hN : 17 ≤ Nat.card H) (hN' : H.index = 2 ∨ 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  refine isHamiltonDecomposableInto_of_layers_tours h0 hH hg (by omega) even hN'
    (fun s index C deg conn _ edge m hm => ?_) three
  rw [ha] at index
  have size := (AddSubgroup.zmultiples s).index_mul_card
  rw [index] at size
  exact exists_state_of_index_four index (by omega) deg conn (closure_preimage hH) edge hm

end LayerStages
