module

public import MusicConjectures.Paths.ZigzagTours

/-!
# Three layers and an even number of tours

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. In
`ZigzagTours.lean` one cycle joins the tours in the two first gaps between layers. If `n` is even,
its joins are an odd number, and that file uses two more gaps for this, so that `M` has to be 5 or
more. Here `M` may be 3, and the layers have `n²` elements or more.

* If one of the three cycles has, for each colouring of the tours with two colours, an edge with
  both ends in one colour, it makes one exchange more at such an edge. If not, the edges of the
  first cycle all lead from one colour to the other, for some colouring `κ`.
* A second cycle has an edge `p q` with both ends in one colour, since the three have no common
  colouring. The edges that join the tours along the run of the first cycle make a tree. Some leaf
  of this tree is neither the tour of `p` nor that of `q` (`exists_leaf`): if not, each tour of the
  other colour would have two of the `n - 1` joins or more, so exactly two, but `n - 1` is odd.
* The first cycle makes all these joins but the one of the leaf. The second cycle joins the leaf in
  one gap, and makes an exchange at `p q` in the other. That one leaves the tours as they are,
  because `p` and `q` are passed in the same direction.
* These two edges have to be apart from the joins of the first cycle in the same gap, fewer than
  `n / 2`. Such a join has one end only of the colour of `p` and `q`, so it rules out two
  translates of `p q` at most. None of these joins has an end in the leaf, so an edge from the leaf
  is ruled out by its other end only.

* **`isHamiltonDecomposableInto_of_leaf_group`**: a step `a` with `n ≥ 4` tours, `n` even, and six
  steps, none of them a multiple of `a`, that generate a subgroup of `n²` elements or more, and of
  `6 n + 17` or more, with `M ≥ 3` classes, `M` odd, and split it into three Hamilton cycles. If
  one of the six is twice an element, the graph of all eight splits into four Hamilton cycles.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {m : ℕ}

section leaf

variable [Fintype T] [DecidableEq T]

/-- **A leaf away from two places.** The steps `J` of a run make a tree on an even number of tours,
and each of them leads from one colour to the other. Then some tour has one of them at most, and it
is not the tour of `p` nor that of `q`, if these have the same colour. -/
theorem exists_leaf {l : T → T} {κ : T → Bool} {J : Finset ℕ} {f : ℕ → T}
    (same : ∀ a b, l a = l b → κ a = κ b) (flip : ∀ i ∈ J, κ (f i) ≠ κ (f (i + 1)))
    (card : J.card + 1 = count l) (even : Even (count l))
    (touch : ∀ t, ∃ i ∈ J, l (f i) = l t ∨ l (f (i + 1)) = l t) {p q : T} (pq : κ p = κ q) :
    ∃ b, l b ≠ l p ∧ l b ≠ l q ∧
      (J.filter fun i => l (f i) = l b ∨ l (f (i + 1)) = l b).card ≤ 1 := by
  by_contra no
  push Not at no
  let P : Bool → Finset T := fun x => (Finset.univ.filter fun t => κ t = x).image l
  have mem : ∀ {x y}, y ∈ P x → ∃ t, κ t = x ∧ l t = y := fun h => by
    obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
    exact ⟨t, (Finset.mem_filter.1 ht).2, h⟩
  have all : (P true).card + (P false).card = count l := by
    rw [count, ← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨t, -, h⟩ | ⟨t, -, h⟩) <;> exact ⟨t, h⟩
      · rintro ⟨t, h⟩
        cases k : κ t
        exacts [Or.inr ⟨t, k, h⟩, Or.inl ⟨t, k, h⟩]
    · rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨t, h3, h4⟩ := mem h1
      obtain ⟨t', h5, h6⟩ := mem h2
      have := same t t' (h4.trans h6.symm)
      rw [h3, h5] at this
      cases this
  let D : T → Finset ℕ := fun y => J.filter fun i => l (f i) = y ∨ l (f (i + 1)) = y
  have sum : ∀ x, ∑ y ∈ P x, (D y).card ≤ J.card := fun x => by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun y _ => Finset.filter_subset _ _)
    · intro y hy y' hy' ne
      change Disjoint (D y) (D y')
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨iJ, h1⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 h2
      obtain ⟨t, h3, h4⟩ := mem hy
      obtain ⟨t', h5, h6⟩ := mem hy'
      have F := flip i iJ
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ne (h1.symm.trans h2)
      · exact F ((same _ t (h1.trans h4.symm)).trans
          (h3.trans (h5.symm.trans (same _ t' (h2.trans h6.symm)).symm)))
      · exact F ((same _ t' (h2.trans h6.symm)).trans
          (h5.trans (h3.symm.trans (same _ t (h1.trans h4.symm)).symm)))
      · exact ne (h1.symm.trans h2)
  have one : ∀ {x y}, y ∈ P x → 1 ≤ (D y).card := fun h => by
    obtain ⟨t, -, rfl⟩ := mem h
    obtain ⟨i, hi, h⟩ := touch t
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩
  have two : ∀ {x y}, y ∈ P x → y ≠ l p → y ≠ l q → 2 ≤ (D y).card := fun h h1 h2 => by
    obtain ⟨t, -, rfl⟩ := mem h
    exact no t h1 h2
  have h1 : 2 * (P (κ p)).card ≤ J.card + 2 := by
    have a1 : ∑ y ∈ P (κ p), 2 ≤
        ∑ y ∈ P (κ p), ((D y).card + if y = l p ∨ y = l q then 1 else 0) := by
      refine Finset.sum_le_sum fun y hy => ?_
      split_ifs with h
      · have := one hy; omega
      · push Not at h
        have := two hy h.1 h.2
        omega
    have a2 : ∑ y ∈ P (κ p), (if y = l p ∨ y = l q then 1 else 0) ≤ 2 := by
      rw [← Finset.card_filter]
      refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_le_two (a := l p) (b := l q))
      simpa using (Finset.mem_filter.1 hy).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at a1
    have := sum (κ p)
    omega
  have h2 : 2 * (P (!κ p)).card ≤ J.card := by
    have a1 : ∑ y ∈ P (!κ p), 2 ≤ ∑ y ∈ P (!κ p), (D y).card := by
      refine Finset.sum_le_sum fun y hy => two hy ?_ ?_ <;> rintro rfl <;>
        obtain ⟨t, h3, h4⟩ := mem hy <;> rw [same _ _ h4] at h3
      · simp at h3
      · rw [pq] at h3; simp at h3
    rw [Finset.sum_const, smul_eq_mul] at a1
    have := sum (!κ p)
    omega
  obtain ⟨j, hj⟩ := even
  cases h : κ p <;> rw [h] at h1 h2 <;> simp only [Bool.not_false, Bool.not_true] at h2 <;> omega

end leaf

section all

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- **An even number of tours, few layers**: `n` tours, `m + 1` layers of `n²` elements or more,
`n` and `m` even. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_leaf {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (even : Even n) (n4 : 4 ≤ n) (evenm : Even m)
    (m2 : 2 ≤ m) (size : n * n ≤ Fintype.card T)
    (size' : 6 * n + 17 ≤ Fintype.card T)
    (far : ∀ r v w, (C r).Adj v w → w - v ∉ AddSubgroup.zmultiples s)
    (shift : ∀ r v w, (C r).Adj v w → ∃ r', (C r').Adj (v + s) (w + s))
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  classical
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have lab : ∀ {v w}, w - v ∉ AddSubgroup.zmultiples s → l v ≠ l w := fun {v w} h e => by
    obtain ⟨k, rfl⟩ := (cls _ _).1 e
    rw [add_sub_cancel_left] at h
    exact h (nsmul_mem (AddSubgroup.mem_zmultiples s) k)
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := m) hs fun t t' => (cls t t').1
  obtain ⟨j, hj⟩ := even
  by_cases h : ∃ r, ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ a b, (C r).Adj a b ∧ ε a = ε b
  · obtain ⟨r, hr⟩ := h
    exact isHamiltonDecomposableInto_of_zigzag hC hd S₀ L₀ (hi := fun _ => m) (fun _ => evenm)
      (fun _ => m2) (fun _ => le_rfl) (fun _ g => by simp) (k := j) (by omega) (by omega)
      (by omega) (r := r) (Or.inr ⟨by omega, fun ε h1 _ => hr ε h1⟩)
  push Not at h
  obtain ⟨κ, hκ, k0⟩ := h 0
  have sameκ : ∀ a b, l a = l b → κ a = κ b := fun a b => eq_of_label cls hκ
  obtain ⟨r₁, p, q, pq, eq⟩ := free κ hκ
  -- the tree along the first cycle, and a leaf
  obtain ⟨f, N, R⟩ := exists_isRun (hC 0)
  have adj : ∀ i < N, (C 0).Adj (f i) (f (i + 1)) := fun i hi => R.adj.2 ⟨i, hi, rfl⟩
  let D := (tree (fun _ => true) l (fun _ => false) f N).1
  have oneD : ∀ t t', D t = D t' := fun t t' => by
    obtain ⟨i, -, hi, rfl⟩ := R.surj t
    obtain ⟨j, -, hj, rfl⟩ := R.surj t'
    exact (tree_start hi fun _ _ => rfl).trans (tree_start hj fun _ _ => rfl).symm
  let J := (Finset.range N).filter (Joins (fun _ => true) l (fun _ => false) f)
  have memJ : ∀ {i}, i ∈ J ↔ i < N ∧ Joins (fun _ => true) l (fun _ => false) f i := by
    simp [J]
  have cJ : count D + J.card = count l := count_tree N
  have cD : count D = 1 := le_antisymm (count_le_one.2 oneD) one_le_count
  have many : ∀ b, ∃ t, l t ≠ l b := fun b => by
    by_contra no
    push Not at no
    have := count_le_one.2 fun t t' => (no t).trans (no t').symm
    omega
  obtain ⟨b, bp, bq, leaf⟩ := exists_leaf (J := J) (f := f) (l := l) sameκ
    (fun i hi => k0 _ _ (adj i (memJ.1 hi).1)) (by omega) (card ▸ ⟨j, hj⟩) (fun t => by
      by_contra no
      push Not at no
      obtain ⟨t', ht'⟩ := many t
      exact ht' (tree_apart (fun i hi k => ⟨((no i (memJ.2 ⟨hi, k⟩)).1).symm,
        ((no i (memJ.2 ⟨hi, k⟩)).2).symm⟩) t' (oneD t t')).symm) eq
  -- all the joins but that of the leaf
  let ok : ℕ → Bool := fun i => decide (i ∈ J ∧ l (f i) ≠ l b ∧ l (f (i + 1)) ≠ l b)
  have hok : ∀ i, ok i = true ↔ i ∈ J ∧ l (f i) ≠ l b ∧ l (f (i + 1)) ≠ l b := fun i => by
    simp [ok]
  let D₁ := (tree ok l (fun _ => false) f N).1
  have labD : ∀ {a a'}, l a = l a' → D₁ a = D₁ a' := fun h => tree_label h
  have alone : ∀ x, D₁ b = D₁ x → l b = l x := tree_apart fun i _ k =>
    ⟨((hok i).1 k.1).2.1.symm, ((hok i).1 k.1).2.2.symm⟩
  have rest : ∀ x y, l x ≠ l b → l y ≠ l b → D₁ x = D₁ y := by
    intro x y hx hy
    have hx' : D₁ x ≠ D₁ b := fun h => hx (alone x h.symm).symm
    have hy' : D₁ y ≠ D₁ b := fun h => hy (alone y h.symm).symm
    have key : ∀ E : T → T, (∀ a a', D₁ a = D₁ a' → E a = E a') →
        (∀ i ∈ J, l (f i) = l b ∨ l (f (i + 1)) = l b → E (f i) = E (f (i + 1))) →
          E x = E y := fun E h1 h2 => by
      refine tree_univ (D := E) (fun a a' h => h1 _ _ (labD h)) (fun i hi k => ?_) (oneD x y)
      by_cases h : l (f i) = l b ∨ l (f (i + 1)) = l b
      · exact h2 i (memJ.2 ⟨hi, k⟩) h
      · push Not at h
        exact h1 _ _ (tree_ok hi ((hok i).2 ⟨memJ.2 ⟨hi, k⟩, h⟩))
    by_cases none : ∃ i ∈ J, l (f i) = l b ∨ l (f (i + 1)) = l b
    · obtain ⟨i₀, hi₀, h₀⟩ := none
      have K := key (glue D₁ (f i₀) (f (i₀ + 1))) (fun a a' h => by simp only [glue, h])
        fun i hi h => by
          obtain rfl := Finset.card_le_one.1 leaf i (Finset.mem_filter.2 ⟨hi, h⟩) i₀
            (Finset.mem_filter.2 ⟨hi₀, h₀⟩)
          simp [glue]
      rcases h₀ with h₀ | h₀
      · have h₀ := labD h₀
        simp only [glue, h₀] at K
        split_ifs at K with h1 h2 h2
        · exact h1.trans h2.symm
        · exact absurd K.symm hy'
        · exact absurd K hx'
        · exact K
      · have h₀ := labD h₀
        simpa only [glue, h₀, hx', hy', ite_false] using K
    · push Not at none
      exact key D₁ (fun _ _ h => h) fun i hi h => absurd h (by
        have := none i hi
        tauto)
  have two : count D₁ = 2 := by
    refine le_antisymm ((Finset.card_le_card fun y hy => ?_).trans
      (Finset.card_le_two (a := D₁ b) (b := D₁ p))) ?_
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : l t = l b
      exacts [Or.inl (labD h), Or.inr (rest _ _ h bp.symm)]
    · by_contra h
      exact bp (alone p (count_le_one.1 (by omega) b p))
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨e₁, σ₁, x, mono, lt, S₁, L₁, u₁, Z⟩ := exists_level_of_zigzag (r := 0) (ok := ok) (k := k)
    S₀.main L₀.main m2 (fun _ _ _ _ _ _ _ _ h => by simp [LayerStages.main] at h)
    (fun _ _ _ _ => by simp [LayerStages.main])
    (fun _ _ _ _ _ _ _ _ h => by simp [LayerStages.main] at h) R
    (by change count l = 2 * k + count D₁; omega)
  -- the places of the joins in each of the two gaps
  let W : ℕ → Finset T := fun g =>
    (Finset.range k).biUnion fun i => {f (x (2 * i + g)), f (x (2 * i + g) + 1)}
  have cW : ∀ g, (W g).card ≤ 2 * k := fun g => by
    have h := Finset.card_biUnion_le_card_mul (Finset.range k)
      (fun i => ({f (x (2 * i + g)), f (x (2 * i + g) + 1)} : Finset T)) 2
      fun _ _ => Finset.card_le_two
    rwa [Finset.card_range, mul_comm] at h
  have inW : ∀ i g p q, g < 2 → e₁ i g = some (p, q) → i.1 = 0 ∧ p ∈ W g ∧ q ∈ W g := by
    intro i g p q hg h
    rcases (Z.low _ _ _ _ hg).1 h with ⟨j, hj, rfl, rfl, rfl, rfl⟩ | h
    · have hj := Finset.mem_range.1 hj
      have e : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
      refine ⟨rfl, Finset.mem_biUnion.2 ⟨j / 2, Finset.mem_range.2 (by omega), ?_⟩,
        Finset.mem_biUnion.2 ⟨j / 2, Finset.mem_range.2 (by omega), ?_⟩⟩ <;> simp [e]
    · simp [LayerStages.main] at h
  have none₁ : ∀ i g, i.1 ≠ 0 ∨ 2 ≤ g → e₁ i g = none := fun i g h => by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · by_contra k
      obtain ⟨⟨p, q⟩, k⟩ := Option.ne_none_iff_exists'.1 k
      have := (inW _ _ _ _ hg k).1
      omega
    · rw [Z.high i g hg]
      simp [LayerStages.main]
  -- the translates
  have T0 : addOrderOf s * n = Fintype.card T := by
    rw [← index, ← Nat.card_zmultiples, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  have long : n ≤ addOrderOf s :=
    Nat.le_of_mul_le_mul_right (size.trans_eq T0.symm) (by omega)
  have inj : ∀ v : T, Set.InjOn (fun j : ℕ => v + j • s) (Finset.range (addOrderOf s)) :=
    fun v i hi j hj h => nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj)
      (add_left_cancel h)
  have labs : ∀ v (j : ℕ), l (v + j • s) = l v := fun v j => ((cls v _).2 ⟨j, rfl⟩).symm
  -- an edge of one colour, away from the joins of the first gap
  obtain ⟨j₀, hp, hq⟩ : ∃ j₀ : ℕ, p + j₀ • s ∉ W 0 ∧ q + j₀ • s ∉ W 0 := by
    by_contra no
    push Not at no
    -- each join has one end only of this colour
    have half : ((W 0).filter fun t => κ t = κ p).card ≤ k := by
      refine (Finset.card_le_card (t := (Finset.range k).image fun i =>
        if κ (f (x (2 * i + 0))) = κ p then f (x (2 * i + 0)) else f (x (2 * i + 0) + 1))
          fun t ht => ?_).trans (Finset.card_image_le.trans_eq (Finset.card_range k))
      obtain ⟨ht, e⟩ := Finset.mem_filter.1 ht
      obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.1 ht
      have hi' := Finset.mem_range.1 hi
      have ne := k0 _ _ (adj _ (lt (2 * i + 0) (by omega)).1)
      refine Finset.mem_image.2 ⟨i, hi, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rw [ite_eq_left e]
      · rw [ite_eq_right fun h => ne (h.trans e.symm)]
    have few : ∀ v : T, κ v = κ p →
        ((Finset.range (addOrderOf s)).filter fun j => v + j • s ∈ W 0).card ≤ k := fun v hv =>
      (Finset.card_le_card_of_injOn (fun j => v + j • s) (fun j hj => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hj).2, (sameκ _ _ (labs v j)).trans hv⟩)
        fun i hi j hj h => inj v (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 h).trans half
    have sub : Finset.range (addOrderOf s) ⊆
        ((Finset.range (addOrderOf s)).filter fun j => p + j • s ∈ W 0) ∪
          (Finset.range (addOrderOf s)).filter fun j => q + j • s ∈ W 0 := fun j hj => by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : p + j • s ∈ W 0
      exacts [Or.inl ⟨hj, h⟩, Or.inr ⟨hj, no j h⟩]
    have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 := few p rfl
    have h3 := few q eq.symm
    omega
  obtain ⟨r', pq'⟩ : ∃ r', (C r').Adj (p + j₀ • s) (q + j₀ • s) := by
    clear hp hq
    induction j₀ with
    | zero => exact ⟨r₁, by simpa using pq⟩
    | succ j ih =>
      obtain ⟨r', h⟩ := ih
      obtain ⟨r'', h⟩ := shift _ _ _ h
      exact ⟨r'', by simpa only [succ_nsmul, add_assoc] using h⟩
  have lp := labs p j₀
  have lq := labs q j₀
  generalize p + j₀ • s = p' at *
  generalize q + j₀ • s = q' at *
  have eq' : κ p' = κ q' := (sameκ _ _ lp).trans (eq.trans (sameκ _ _ lq).symm)
  have r0 : r' ≠ 0 := by rintro rfl; exact k0 _ _ pq' eq'
  -- an edge to the leaf, away from the joins of the second gap
  obtain ⟨a, b', ab, aW, bW, lb⟩ : ∃ a b', (C r').Adj a b' ∧ a ∉ W 1 ∧ b' ∉ W 1 ∧ l b' = l b := by
    -- no join has an end in the leaf
    have clear : ∀ t, l t = l b → t ∉ W 1 := fun t ht h => by
      obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 h
      have hi := Finset.mem_range.1 hi
      have o := (hok _).1 (lt (2 * i + 1) (by omega)).2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      exacts [o.2.1 ht, o.2.2 ht]
    by_contra no
    obtain ⟨f', N', R'⟩ := exists_isRun (hC r')
    choose idx i1 iN hidx using R'.surj
    -- the place after each place of the leaf
    have next : ∀ t, ∃ a, (C r').Adj a t ∧ f' (idx t - 1) = a := fun t => by
      refine ⟨_, R'.adj.2 ⟨idx t - 1, by have := i1 t; have := iN t; omega, ?_⟩, rfl⟩
      rw [Nat.sub_add_cancel (i1 t), hidx]
    choose nx hnx enx using next
    have nxi : Function.Injective nx := fun t t' h => by
      rw [← enx, ← enx] at h
      have a1 := i1 t
      have a2 := iN t
      have a3 := i1 t'
      have a4 := iN t'
      have key : idx t = idx t' := by
        have wrap : ∀ {y}, idx y = 1 → f' (idx y - 1) = f' N' := fun e => by
          rw [e, R'.closed]
        by_cases e : idx t = 1 <;> by_cases e' : idx t' = 1
        · omega
        · rw [wrap e] at h
          have := R'.inj (by omega) le_rfl (by omega) (by omega) h
          omega
        · rw [wrap e'] at h
          have := R'.inj (by omega) (by omega) (by omega) le_rfl h
          omega
        · have := R'.inj (by omega) (by omega) (by omega) (by omega) h
          omega
      rw [← hidx t, key, hidx]
    have h1 : (Finset.range (addOrderOf s)).card ≤ (W 1).card :=
      Finset.card_le_card_of_injOn (fun j => nx (b + j • s)) (fun j _ => by
        by_contra h
        exact no ⟨_, _, hnx (b + j • s), h, clear _ (labs b j), labs b j⟩)
        fun i hi j hj h => inj b hi hj (nxi h)
    rw [Finset.card_range] at h1
    have := cW 1
    omega
  have la : l a ≠ l b := lb ▸ lab (far _ _ _ ab)
  have ne : D₁ a ≠ D₁ b' := fun h => la (alone a ((labD lb).symm.trans h.symm)).symm
  have other : ∀ {i g u v P Q}, (C r').Adj u v → e₁ i g = some (P, Q) → s(u, v) ≠ s(P, Q) := by
    intro i g u v P Q h h' k
    have hi : i.1 = 0 := by
      by_contra hi
      rw [none₁ i g (Or.inl hi)] at h'
      cases h'
    have h1 : (C 0).Adj P Q := hi ▸ S₁.adj h'
    have h2 : (C r').Adj P Q := by
      rwa [← mem_edgeSet, k, mem_edgeSet] at h
    exact (disjoint_left.1 (hd r' 0 r0)) _ _ h2 h1
  -- the join of the leaf
  have f₁ : e₁ (r', 0) 1 = none := none₁ _ _ (Or.inl r0)
  have h₁ : ∀ i : Fin 3 × ℕ, i ≠ (r', 0) → ∀ P Q, e₁ i 1 = some (P, Q) →
      a ≠ P ∧ a ≠ Q ∧ b' ≠ P ∧ b' ≠ Q := fun i _ P Q h => by
    obtain ⟨-, h1, h2⟩ := inW _ _ _ _ one_lt_two h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  obtain ⟨w1, w2⟩ := S₁.whole_pair_of f₁ h₁ (by omega)
  have S₂ := S₁.put_of f₁ h₁ (by omega) ab (by simp) fun g' P Q _ h => other ab h
  have L₂ := L₁.merge S₁ (r := (r', 0)) (g := 1) (by omega) w1 w2 ne
  have u₂ : Turns (LayerStages.put e₁ (r', 0) 1 a b') := u₁.put fun i g P Q h => other ab h
  -- the exchange that leaves the tours as they are
  have f₂ : LayerStages.put e₁ (r', 0) 1 a b' (r', 0) 0 = none := by
    simp [LayerStages.put, none₁ (r', 0) 0 (Or.inl r0)]
  have h₂ : ∀ i : Fin 3 × ℕ, i ≠ (r', 0) → ∀ P Q,
      LayerStages.put e₁ (r', 0) 1 a b' i 0 = some (P, Q) →
        p' ≠ P ∧ p' ≠ Q ∧ q' ≠ P ∧ q' ≠ Q := fun i hi P Q h => by
    simp only [LayerStages.put, hi, false_and, ite_false] at h
    obtain ⟨-, h1, h2⟩ := inW _ _ _ _ two_pos h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  have new : ∀ i g P Q, LayerStages.put e₁ (r', 0) 1 a b' i g = some (P, Q) →
      s(p', q') ≠ s(P, Q) := fun i g P Q h => by
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · intro k
      rcases Sym2.eq_iff.1 k with ⟨-, rfl⟩ | ⟨rfl, -⟩
      exacts [bq (lb.symm.trans lq), bp (lb.symm.trans lp)]
    · exact other pq' h
  obtain ⟨w3, w4⟩ := S₂.whole_pair_of f₂ h₂ (by omega)
  have S₃ := S₂.put_of f₂ h₂ (by omega) pq' (by simp) fun g' P Q _ h => new _ _ _ _ h
  have together : D₁ p' = D₁ q' := rest _ _ (lp ▸ bp.symm) (lq ▸ bq.symm)
  have dir : (tree ok l (fun _ => false) f N).2 p' = (tree ok l (fun _ => false) f N).2 q' :=
    (tree_colour (κ := κ) (fun a a' h => by simp [sameκ a a' h])
      (fun i hi _ => k0 _ _ (adj i hi)) p' q' together).2 eq'
  have cg : count (glue D₁ a b') ≤ 1 := by have := count_glue ne; omega
  have all := count_le_one.1 cg
  have o₃ := L₂.neutral S₂ (by omega) w3 w4 pq'.ne (by
    change turned D₁ _ a b' p' = turned D₁ _ a b' q'
    simp only [turned, together, dir]) all
  have Z' := (Z.put_other (i₀ := (r', 0)) r0 (g₀ := 1) (p₀ := a) (q₀ := b')).put_other
    (i₀ := (r', 0)) r0 (g₀ := 0) (p₀ := p') (q₀ := q')
  rw [← main_put, ← main_put] at Z'
  refine isHamiltonDecomposableInto_of_zig hC hd (r := 0)
    (lo := fun ρ => if ρ = 0 ∨ ρ = r' then 2 else 0) (hi := fun _ => m) (fun ρ => ?_)
    (fun _ => evenm) (fun ρ => ?_) (by simp) (fun _ => le_rfl) (fun ρ g => ?_) (k := k) (by omega)
    (Or.inl ⟨by omega, by omega⟩) R mono (fun j hj => (lt j hj).1) S₃ o₃ (u₂.put new) Z'
  · split_ifs <;> decide
  · split_ifs <;> omega
  · rw [put_ne_none, put_ne_none]
    by_cases h0 : ρ = 0
    · subst h0
      simp only [r0.symm, false_and, ne_eq, not_true_eq_false, or_false, ite_true,
        true_implies, false_iff]
      omega
    · by_cases h1 : ρ = r'
      · simp only [h1, r0, true_and, ne_eq, not_true_eq_false, or_false, or_true, ite_true,
          false_implies, and_true]
        omega
      · simp only [h0, h1, false_and, ne_eq, not_true_eq_false, or_false, ite_false,
          false_implies, and_true, false_iff]
        omega

end all

/-- **Three layers and an even number of tours**, for a step `a` with `n` tours and six steps `L`
that generate a subgroup and split it into three Hamilton cycles. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_leaf_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (even : Even (AddSubgroup.zmultiples a).index) (n4 : 4 ≤ (AddSubgroup.zmultiples a).index)
    (odd : Odd H.index) (m3 : 3 ≤ H.index) (half : ∃ x, x + x ∈ L)
    (size : (AddSubgroup.zmultiples a).index * (AddSubgroup.zmultiples a).index ≤ Nat.card H)
    (size' : 6 * (AddSubgroup.zmultiples a).index + 17 ≤ Nat.card H)
    (out : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples a)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  have one : Nat.card H ≠ 1 := by omega
  refine isHamiltonDecomposableInto_of_layers_group h0 hH hg (by omega) three
    fun m s C hm hs index h1 h2 h3 => ?_
  have adj : ∀ t t', (∃ r, (C r).Adj t t') ↔ (t : A) - t' ∈ L ∨ (t' : A) - t ∈ L := fun t t' => by
    rw [← iSup_adj, h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
    simp
  refine isHamiltonDecomposableInto_of_leaf h1 h2 index even n4
    (by rwa [hm, odd_even_succ.1] at odd) (by omega) (by rwa [← Nat.card_eq_fintype_card])
    (by rwa [← Nat.card_eq_fintype_card])
    (fun r v w h => ?_) (fun r v w h => ?_)
    (exists_adj_same h0 hH one h3 (Or.inr ⟨odd, half⟩))
  · rintro ⟨k, k'⟩
    have low : (w : A) - v ∈ AddSubgroup.zmultiples a := by
      have := congrArg (Subtype.val : H → A) k'
      simp only [AddSubgroup.coe_zsmul, AddSubgroup.coe_sub] at this
      exact this ▸ zsmul_mem hs k
    rcases (adj v w).1 ⟨r, h⟩ with h | h
    · exact out _ (by simpa using neg _ h) low
    · exact out _ h low
  · refine (adj _ _).2 ?_
    simpa using (adj v w).1 ⟨r, h⟩

end LayerStages
