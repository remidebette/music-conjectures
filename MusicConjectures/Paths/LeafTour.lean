module

public import MusicConjectures.Paths.ZigzagTours

/-!
# Three layers and an even number of tours

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. In
`ZigzagTours.lean` one cycle joins the tours in the two first gaps between layers. If `n` is even,
its joins are an odd number, and that file uses two more gaps for this, so that `M` has to be 5 or
more. Here `M` may be 3, and the layers have `11 n` elements or more.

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
* These two edges have to be apart from the joins of the first cycle in the same gap. The joins make
  a tree, so two joins at one tour lead to two different tours, by two of the six steps: at most six
  joins have an end in a given tour (`card_touch_le`). At the tours of `p` and `q` there are at most
  five, since no join leads from the one to the other. So they rule out 10 translates of `p q` at
  most, and a tour has 11 places or more.
* None of these joins has an end in the leaf, so an edge from the leaf is ruled out by its other end
  only. That one is in one of six tours, with 36 ends of joins at most in the two gaps, so 18 at
  most in one of them. The second cycle has two edges at each place of the leaf, so 22 or more
  (`exists_adj_off`). The leaf is joined in that gap, and the exchange at `p q` is in the other.
* If `n` is 10 or less, `n` places in a tour are enough: a gap has fewer than `n / 2` joins.

* **`isHamiltonDecomposableInto_of_leaf_group`**: a step `a` with `n ≥ 4` tours, `n` even, and six
  steps, none of them a multiple of `a`, that generate a subgroup of `11 n` elements or more, with
  `M ≥ 3` classes, `M` odd, and split it into three Hamilton cycles. If one of the six is twice an
  element, the graph of all eight splits into four Hamilton cycles. For `n ≤ 10` it is enough that
  the subgroup has `n²` elements and `6 n + 17`.

`EvenToursThreeLayers.lean` has a stronger theorem: `6 n + 17` elements are enough for each `n`,
and the six steps may be multiples of `a`.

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

section few

variable [AddCommGroup T] [DecidableEq T] {l : T → T} {L : Finset T}

/-- **Few joins at a tour.** The steps `K` of a run join tours, by steps of `L`, and each leads from
one colour to the other. Then at most `L.card` of them have an end in the tour of `t`, and a step
`x` with `t` and `t + x` of one colour does not count. -/
theorem card_touch_le {ok : ℕ → Bool} {δ κ : T → Bool} {f : ℕ → T}
    (same : ∀ a b, l a = l b → κ a = κ b) (add : ∀ a b x, l a = l b → l (a + x) = l (b + x))
    {K : Finset ℕ} (joins : ∀ i ∈ K, Joins ok l δ f i)
    (step : ∀ i ∈ K, f (i + 1) - f i ∈ L ∧ f i - f (i + 1) ∈ L)
    (flip : ∀ i ∈ K, κ (f i) ≠ κ (f (i + 1))) (t : T) :
    (K.filter fun i => l (f i) = l t ∨ l (f (i + 1)) = l t).card ≤
      (L.filter fun x => κ (t + x) ≠ κ t).card := by
  have key : ∀ i ∈ K.filter fun i => l (f i) = l t ∨ l (f (i + 1)) = l t,
      ∃ x ∈ L.filter fun x => κ (t + x) ≠ κ t,
        l (f i) = l t ∧ l (f (i + 1)) = l (t + x) ∨ l (f (i + 1)) = l t ∧ l (f i) = l (t + x) := by
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.1 hi
    have ne := flip i hi
    rcases h with h | h
    · have e := add _ _ (f (i + 1) - f i) h
      rw [add_sub_cancel] at e
      exact ⟨_, Finset.mem_filter.2 ⟨(step i hi).1, by
        rw [← same _ _ e, ← same _ _ h]; exact ne.symm⟩, Or.inl ⟨h, e⟩⟩
    · have e := add _ _ (f i - f (i + 1)) h
      rw [add_sub_cancel] at e
      exact ⟨_, Finset.mem_filter.2 ⟨(step i hi).2, by
        rw [← same _ _ e, ← same _ _ h]; exact ne⟩, Or.inr ⟨h, e⟩⟩
  choose! g hg hx using key
  -- a second join by the same step would find the two tours joined
  have late : ∀ i ∈ K.filter fun i => l (f i) = l t ∨ l (f (i + 1)) = l t,
      ∀ j ∈ K.filter fun i => l (f i) = l t ∨ l (f (i + 1)) = l t, i < j → g i ≠ g j := by
    intro i hi j hj lt e
    have h1 := hx i hi
    have h2 := hx j hj
    rw [← e] at h2
    have J := joins j (Finset.mem_filter.1 hj).1
    have G := tree_ok (c := l) (δ := δ) (f := f) lt (joins i (Finset.mem_filter.1 hi).1).1
    refine J.2 ?_
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact (tree_label (b1.trans a1.symm)).trans (G.trans (tree_label (a2.trans b2.symm)))
    · exact (tree_label (b2.trans a2.symm)).trans (G.symm.trans (tree_label (a1.trans b1.symm)))
    · exact (tree_label (b1.trans a1.symm)).trans (G.symm.trans (tree_label (a2.trans b2.symm)))
    · exact (tree_label (b2.trans a2.symm)).trans (G.trans (tree_label (a1.trans b1.symm)))
  refine Finset.card_le_card_of_injOn g hg fun i hi j hj e => ?_
  rcases lt_trichotomy i j with h | h | h
  exacts [absurd e (late i hi j hj h), h, absurd e.symm (late j hj i hi h)]

open Finset in
/-- **An edge to a tour, away from some places.** `D` has two edges at each place, with steps of
`L`. If its edges from the places `B` of the tour of `b` all went to places of `W`, these would be
`2 B.card`, and at most two at each place of `W`, and at most one for each step `x` of `L` and each
place of `W` in the tour of `b + x`. -/
theorem exists_adj_off {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2)
    (add : ∀ a b x, l a = l b → l (a + x) = l (b + x)) (step : ∀ v w, D.Adj v w → w - v ∈ L)
    {B W : Finset T} {b : T} (hB : ∀ t ∈ B, l t = l b)
    (few : 2 * W.card < 2 * B.card ∨
      ∑ x ∈ L, (W.filter fun a => l a = l (b + x)).card < 2 * B.card) :
    ∃ a, ∃ b' ∈ B, D.Adj a b' ∧ a ∉ W := by
  classical
  by_contra no
  push Not at no
  have le : ∀ (s : Finset T) v, (s.filter fun w => D.Adj v w).card ≤ 2 := fun s v => by
    have h : ((s.filter fun w => D.Adj v w : Finset T) : Set T).encard ≤ 2 :=
      (Set.encard_le_encard fun w hw => (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2).trans_eq
        (deg v)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have ge : ∀ v ∈ B, 2 ≤ (W.filter fun a => D.Adj a v).card := fun v hv => by
    have h : 2 ≤ ((W.filter fun a => D.Adj a v : Finset T) : Set T).encard :=
      (deg v).symm.trans_le (Set.encard_le_encard fun w hw =>
        Finset.mem_coe.2 (Finset.mem_filter.2 ⟨no w v hv (adj_symm D hw), adj_symm D hw⟩))
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have all : 2 * B.card ≤ ∑ a ∈ W, (B.filter fun v => D.Adj a v).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := B) D.Adj
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum ge
  rcases few with few | few
  · have := all.trans (Finset.sum_le_sum fun a _ => le B a)
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  · refine absurd (all.trans ?_) (not_le.2 few)
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L) (t := W)
      fun x a => l a = l (b + x)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h]
    refine Finset.sum_le_sum fun a _ => Finset.card_le_card_of_injOn (fun v => a - v)
      (fun v hv => ?_) fun v _ w _ h => sub_right_injective h
    obtain ⟨hv, h⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨step _ _ h.symm, ?_⟩)
    rw [← add _ _ _ (hB v hv), add_sub_cancel]

end few

section all

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- **An even number of tours, few layers**: `n` tours, `m + 1` layers of `11 n` elements or more,
or of `n²` or more, `n` and `m` even, with six steps `L` in the layer. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_leaf {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (even : Even n) (n4 : 4 ≤ n) (evenm : Even m)
    (m2 : 2 ≤ m) (size : min n 11 * n ≤ Fintype.card T)
    (size' : 6 * n + 17 ≤ Fintype.card T) {L : Finset T} (six : L.card ≤ 6)
    (steps : ∀ r v w, (C r).Adj v w → w - v ∈ L)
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
  have long : min n 11 ≤ addOrderOf s :=
    Nat.le_of_mul_le_mul_right (size.trans_eq T0.symm) (by omega)
  have inj : ∀ v : T, Set.InjOn (fun j : ℕ => v + j • s) (Finset.range (addOrderOf s)) :=
    fun v i hi j hj h => nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj)
      (add_left_cancel h)
  have labs : ∀ v (j : ℕ), l (v + j • s) = l v := fun v j => ((cls v _).2 ⟨j, rfl⟩).symm
  have add : ∀ a b x, l a = l b → l (a + x) = l (b + x) := fun a b x h => by
    obtain ⟨i, rfl⟩ := (cls a b).1 h
    exact (cls _ _).2 ⟨i, add_right_comm _ _ _⟩
  -- the joins that have an end in the tour of `t`, by gap
  let A : ℕ → T → Finset ℕ := fun g t => (Finset.range k).filter fun i =>
    l (f (x (2 * i + g))) = l t ∨ l (f (x (2 * i + g) + 1)) = l t
  let E : ℕ → T → ℕ := fun g t => ((W g).filter fun a => l a = l t).card
  have EA : ∀ g < 2, ∀ t, E g t ≤ (A g t).card := fun g hg t => by
    refine (Finset.card_le_card (t := (A g t).image fun i =>
      if l (f (x (2 * i + g))) = l t then f (x (2 * i + g)) else f (x (2 * i + g) + 1))
        fun a ha => ?_).trans Finset.card_image_le
    obtain ⟨ha, e⟩ := Finset.mem_filter.1 ha
    obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.1 ha
    have hi' := Finset.mem_range.1 hi
    have ne := k0 _ _ (adj _ (lt (2 * i + g) (by omega)).1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, Or.inl e⟩, ite_eq_left e⟩
    · exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, Or.inr e⟩,
        ite_eq_right fun h => ne (sameκ _ _ (h.trans e.symm))⟩
  have Ek : ∀ g < 2, ∀ t, E g t ≤ k := fun g hg t =>
    (EA g hg t).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range k))
  have xi : ∀ i j, i < 2 * k → j < 2 * k → x i = x j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · have := mono i j h' hj; omega
    · exact h'
    · have := mono j i h' hi; omega
  have E2 : ∀ t, E 0 t + E 1 t ≤ (L.filter fun x => κ (t + x) ≠ κ t).card := fun t => by
    have K := card_touch_le (ok := ok) (δ := fun _ => false) (f := f) (L := L) sameκ add
      (K := (Finset.range (2 * k)).image x)
      (fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
        exact (lt j (Finset.mem_range.1 hj)).2)
      (fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
        have h := adj _ (lt j (Finset.mem_range.1 hj)).1
        exact ⟨steps _ _ _ h, steps _ _ _ h.symm⟩)
      (fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
        exact k0 _ _ (adj _ (lt j (Finset.mem_range.1 hj)).1)) t
    refine le_trans ?_ K
    have im : ∀ g < 2, (A g t).card = ((A g t).image fun i => x (2 * i + g)).card := fun g hg =>
      (Finset.card_image_of_injOn fun i hi j hj h => by
        have hi := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        have hj := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        have := xi _ _ (by omega) (by omega) h
        omega).symm
    refine (add_le_add (EA 0 two_pos t) (EA 1 one_lt_two t)).trans ?_
    rw [im 0 two_pos, im 1 one_lt_two, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_) <;> intro i hi <;>
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi <;>
        obtain ⟨hj, h⟩ := Finset.mem_filter.1 hj <;> have hj := Finset.mem_range.1 hj <;>
        exact Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)), h⟩
    · rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j', hj', h⟩ := Finset.mem_image.1 h2
      have hj := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj').1
      have := xi _ _ (by omega) (by omega) h
      omega
  have five : ∀ {p q}, (C r₁).Adj p q → κ p = κ q → E 0 p + E 1 p ≤ 5 := fun {p q} h e => by
    have := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨q - p, steps _ _ _ h, by
      rw [add_sub_cancel]; exact not_not.2 e.symm⟩ : (L.filter fun x => κ (p + x) ≠ κ p) ⊂ L)
    have := E2 p
    omega
  -- the gap `y` for the join of the leaf, the gap `z` for the other exchange
  obtain ⟨y, z, hy, hz, yz, few, few'⟩ : ∃ y z, y < 2 ∧ z < 2 ∧ y ≠ z ∧
      (2 * (W y).card < 2 * addOrderOf s ∨ ∑ x ∈ L, E y (b + x) < 2 * addOrderOf s) ∧
        E z p + E z q < addOrderOf s := by
    rcases Nat.lt_or_ge (addOrderOf s) 11 with o | o
    · have := cW 1
      have := Ek 0 two_pos p
      have := Ek 0 two_pos q
      exact ⟨1, 0, one_lt_two, two_pos, one_ne_zero, Or.inl (by omega), by omega⟩
    · have h1 := five pq eq
      have h2 := five pq.symm eq.symm
      have h3 : ∑ x ∈ L, (E 0 (b + x) + E 1 (b + x)) ≤ 6 * 6 :=
        (Finset.sum_le_card_nsmul _ _ 6 fun x _ =>
          (E2 _).trans ((Finset.card_filter_le _ _).trans six)).trans
          (Nat.mul_le_mul_right 6 six)
      rw [Finset.sum_add_distrib] at h3
      rcases Nat.lt_or_ge (∑ x ∈ L, E 1 (b + x)) (2 * addOrderOf s) with h | h
      · exact ⟨1, 0, one_lt_two, two_pos, one_ne_zero, Or.inr h, by omega⟩
      · exact ⟨0, 1, two_pos, one_lt_two, zero_ne_one, Or.inr (by omega), by omega⟩
  -- an edge of one colour, away from the joins of the gap `z`
  obtain ⟨j₀, hp, hq⟩ : ∃ j₀ : ℕ, p + j₀ • s ∉ W z ∧ q + j₀ • s ∉ W z := by
    by_contra no
    push Not at no
    have le : ∀ v : T,
        ((Finset.range (addOrderOf s)).filter fun j => v + j • s ∈ W z).card ≤ E z v := fun v =>
      Finset.card_le_card_of_injOn (fun j => v + j • s) (fun j hj => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hj).2, labs v j⟩)
        fun i hi j hj h => inj v (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 h
    have sub : Finset.range (addOrderOf s) ⊆
        ((Finset.range (addOrderOf s)).filter fun j => p + j • s ∈ W z) ∪
          (Finset.range (addOrderOf s)).filter fun j => q + j • s ∈ W z := fun j hj => by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : p + j • s ∈ W z
      exacts [Or.inl ⟨hj, h⟩, Or.inr ⟨hj, no j h⟩]
    have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 := le p
    have h3 := le q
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
  -- an edge to the leaf, away from the joins of the gap `y`
  obtain ⟨a, b', ab, aW, bW, lb⟩ : ∃ a b', (C r').Adj a b' ∧ a ∉ W y ∧ b' ∉ W y ∧ l b' = l b := by
    -- no join has an end in the leaf
    have clear : ∀ t, l t = l b → t ∉ W y := fun t ht h => by
      obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 h
      have hi := Finset.mem_range.1 hi
      have o := (hok _).1 (lt (2 * i + y) (by omega)).2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      exacts [o.2.1 ht, o.2.2 ht]
    let B := (Finset.range (addOrderOf s)).image fun j => b + j • s
    have cB : B.card = addOrderOf s :=
      (Finset.card_image_of_injOn (inj b)).trans (Finset.card_range _)
    have hB : ∀ t ∈ B, l t = l b := fun t ht => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact labs b j
    obtain ⟨a, b', hb, h, ha⟩ := exists_adj_off (deg r') add (steps r') hB (W := W y)
      (by rwa [cB])
    exact ⟨a, b', h, ha, clear _ (hB _ hb), hB _ hb⟩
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
  have f₁ : e₁ (r', 0) y = none := none₁ _ _ (Or.inl r0)
  have h₁ : ∀ i : Fin 3 × ℕ, i ≠ (r', 0) → ∀ P Q, e₁ i y = some (P, Q) →
      a ≠ P ∧ a ≠ Q ∧ b' ≠ P ∧ b' ≠ Q := fun i _ P Q h => by
    obtain ⟨-, h1, h2⟩ := inW _ _ _ _ hy h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  obtain ⟨w1, w2⟩ := S₁.whole_pair_of f₁ h₁ (by omega)
  have S₂ := S₁.put_of f₁ h₁ (by omega) ab (by simp) fun g' P Q _ h => other ab h
  have L₂ := L₁.merge S₁ (r := (r', 0)) (g := y) (by omega) w1 w2 ne
  have u₂ : Turns (LayerStages.put e₁ (r', 0) y a b') := u₁.put fun i g P Q h => other ab h
  -- the exchange that leaves the tours as they are
  have f₂ : LayerStages.put e₁ (r', 0) y a b' (r', 0) z = none := by
    simp [LayerStages.put, yz.symm, none₁ (r', 0) z (Or.inl r0)]
  have h₂ : ∀ i : Fin 3 × ℕ, i ≠ (r', 0) → ∀ P Q,
      LayerStages.put e₁ (r', 0) y a b' i z = some (P, Q) →
        p' ≠ P ∧ p' ≠ Q ∧ q' ≠ P ∧ q' ≠ Q := fun i hi P Q h => by
    simp only [LayerStages.put, hi, false_and, ite_false] at h
    obtain ⟨-, h1, h2⟩ := inW _ _ _ _ hz h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  have new : ∀ i g P Q, LayerStages.put e₁ (r', 0) y a b' i g = some (P, Q) →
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
  have Z' := (Z.put_other (i₀ := (r', 0)) r0 (g₀ := y) (p₀ := a) (q₀ := b')).put_other
    (i₀ := (r', 0)) r0 (g₀ := z) (p₀ := p') (q₀ := q')
  rw [← main_put, ← main_put] at Z'
  refine isHamiltonDecomposableInto_of_zig hC hd (r := 0)
    (lo := fun ρ => if ρ = 0 ∨ ρ = r' then 2 else 0) (hi := fun _ => m) (fun ρ => ?_)
    (fun _ => evenm) (fun ρ => ?_) (by simp) (fun _ => le_rfl) (fun ρ g _ => ?_)
    (Or.inl fun i => ?_) (k := k) (by omega) (Or.inl ⟨by omega, by omega⟩) R mono
    (fun j hj => (lt j hj).1) S₃ o₃ (u₂.put new) Z'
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
  · by_contra h
    rw [← ne_eq, put_ne_none, put_ne_none] at h
    simp only [ne_eq, not_true_eq_false, or_false] at h
    omega

end all

/-- **Three layers and an even number of tours**, for a step `a` with `n` tours and six steps `L`
that generate a subgroup and split it into three Hamilton cycles. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_leaf_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (even : Even (AddSubgroup.zmultiples a).index) (n4 : 4 ≤ (AddSubgroup.zmultiples a).index)
    (odd : Odd H.index) (m3 : 3 ≤ H.index) (half : ∃ x, x + x ∈ L)
    (six : L.ncard ≤ 6)
    (size : min (AddSubgroup.zmultiples a).index 11 * (AddSubgroup.zmultiples a).index ≤
      Nat.card H)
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
    (by rwa [← Nat.card_eq_fintype_card]) (L := Finset.univ.filter fun t : H => (t : A) ∈ L) ?_
    (fun r v w h => ?_) (fun r v w h => ?_) (fun r v w h => ?_)
    (exists_adj_same h0 hH one h3 (Or.inr ⟨odd, half⟩))
  · rw [← Set.ncard_coe_finset]
    refine le_trans ?_ six
    refine Set.ncard_le_ncard_of_injOn (Subtype.val : H → A) (fun t ht => ?_)
      Subtype.val_injective.injOn (Set.toFinite L)
    simpa using ht
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases (adj v w).1 ⟨r, h⟩ with h | h
    exacts [by simpa using neg _ h, h]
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
