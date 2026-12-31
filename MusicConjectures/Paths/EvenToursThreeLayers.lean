module

public import MusicConjectures.Paths.FewToursEvenLayers

/-!
# An even number of tours over three layers or more

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. In
`ZigzagTours.lean` one cycle joins the tours in the two first gaps between layers. If `n` is even,
its joins are an odd number, and that file uses two more gaps for this, so that `M` has to be 5 or
more. Here `M` may be 3, and nothing is asked of the multiples of `a`.

* If one of the three cycles has, for each colouring of the tours with two colours, an edge with
  both ends in one colour, it makes one exchange more at such an edge. This is
  `isHamiltonDecomposableInto_of_zigzag`.
* If not, there are three colourings of the tours, one for each cycle, whose edges all lead from
  one colour to the other. No edge has both its ends in one tour. Let `κ` be the colouring of the
  first cycle. The three have no common colouring, so a second cycle has an edge `p q` with both
  ends in one colour of `κ`. It makes its exchange there: that joins two tours.
* Without the places `p` and `q`, the first cycle falls into two paths. One edge more, at `p`, is
  enough to join all tours: `p` and `p + a` are on one tour, `p + a` is on one of the paths, and
  this edge goes from `p` to the other (`exists_joining_steps`). So there are `n - 1` joins of the
  first cycle, and only one of them touches the edge `p q`.
* The second cycle makes one more join, at an edge away from these `n - 1`, between two tours that
  `p q` has not joined. It is found by counting edges (`exists_edge_of_count`).
* Now `n - 2` tours are left. The first cycle joins them by `n - 3` of its `n - 1` steps, and makes
  one exchange more at a step whose ends are then passed in the same direction. There is one: if
  not, the directions would be the colouring `κ`, and `p` and `q` would be passed in the same
  direction, but an exchange was made there.
* These `n - 2` steps go in turn to the two gaps. One of them at most touches `p q`, which takes
  the other gap.

* **`isHamiltonDecomposableInto_of_even_group`**: a step `a` with `n ≥ 4` tours, `n` even, and six
  steps that generate a subgroup of `6 n + 17` elements or more, with `M ≥ 3` classes, `M` odd,
  and split it into three Hamilton cycles. If one of the six is twice an element, the graph of all
  eight splits into four Hamilton cycles.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace TourDirection

variable {T : Type*} {D' : SimpleGraph T} {f : ℕ → T} {N : ℕ}

theorem IsRun.pos (R : IsRun D' f N) : 0 < N := by
  obtain ⟨i, h1, h2, -⟩ := R.surj (f 0)
  omega

/-- The same run, begun `j` places later. -/
theorem IsRun.rotate (R : IsRun D' f N) (j : ℕ) : IsRun D' (fun i => f ((i + j) % N)) N := by
  have N0 := R.pos
  have next : ∀ i, f ((i + 1 + j) % N) = f ((i + j) % N + 1) := fun i => by
    have h1 := Nat.mod_lt (i + j) N0
    rw [show i + 1 + j = i + j + 1 by omega, Nat.add_mod_eq_ite]
    rcases Nat.lt_or_ge 1 N with h | h
    · rw [Nat.mod_eq_of_lt h]
      split_ifs with h2
      · rw [show (i + j) % N + 1 = N by omega, R.closed, Nat.sub_self]
      · rfl
    · obtain rfl : N = 1 := by omega
      simp [Nat.mod_one, R.closed]
  have back : ∀ {i i'}, i < N → i' < N → (i + j) % N = (i' + j) % N → i = i' := fun h h' e => by
    have := Nat.ModEq.add_right_cancel' j (show _ ≡ _ [MOD N] from e)
    exact Nat.ModEq.eq_of_lt_of_lt this h h'
  have inj0 : ∀ {a b}, a < N → b < N → f a = f b → a = b := fun {a b} ha hb h => by
    have go : ∀ a < N, ∃ a', 1 ≤ a' ∧ a' ≤ N ∧ f a' = f a ∧ a' % N = a := fun a ha => by
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · exact ⟨N, N0, le_rfl, R.closed, Nat.mod_self N⟩
      · exact ⟨a, h0, ha.le, rfl, Nat.mod_eq_of_lt ha⟩
    obtain ⟨a', h1, h2, h3, h4⟩ := go a ha
    obtain ⟨b', k1, k2, k3, k4⟩ := go b hb
    rw [← h4, ← k4, R.inj h1 h2 k1 k2 (h3.trans (h.trans k3.symm))]
  have onto : ∀ a < N, ∃ i < N, (i + j) % N = a := fun a ha => by
    refine ⟨(a + (N - j % N)) % N, Nat.mod_lt _ N0, ?_⟩
    have := Nat.mod_lt j N0
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, show a + (N - j % N) + j % N = a + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have low : ∀ t, ∃ a < N, f a = t := fun t => by
    obtain ⟨i, h1, h2, h3⟩ := R.surj t
    rcases h2.lt_or_eq with h | rfl
    exacts [⟨i, h, h3⟩, ⟨0, N0, R.closed.symm.trans h3⟩]
  have wrap : ∀ i, (i + j) % N = (i % N + j) % N := fun i => by rw [Nat.mod_add_mod]
  constructor
  · simp
  · intro a b a1 aN b1 bN h
    have h := inj0 (Nat.mod_lt _ N0) (Nat.mod_lt _ N0) h
    rw [wrap a, wrap b] at h
    have h := back (Nat.mod_lt _ N0) (Nat.mod_lt _ N0) h
    rcases aN.lt_or_eq with h1 | rfl <;> rcases bN.lt_or_eq with h2 | h2
    · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    · subst h2; rw [Nat.mod_eq_of_lt h1, Nat.mod_self] at h; omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · exact h2.symm
  · intro t
    obtain ⟨a, ha, rfl⟩ := low t
    obtain ⟨i, hi, e⟩ := onto a ha
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨N, N0, le_rfl, by rw [wrap N, Nat.mod_self, e]⟩
    · exact ⟨i, h0, hi.le, by rw [e]⟩
  · intro a b ha hb h
    rw [next, next] at h
    exact back ha hb (R.edge (Nat.mod_lt _ N0) (Nat.mod_lt _ N0) h)
  · intro t t'
    rw [R.adj]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨i, hi, rfl⟩ := onto a ha
      exact ⟨i, hi, by rw [next]; exact h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨_, Nat.mod_lt _ N0, by rw [← next]; exact h⟩

/-- A run that begins at a given place. -/
theorem IsRun.exists_start (R : IsRun D' f N) (p : T) : ∃ f', IsRun D' f' N ∧ f' 0 = p := by
  obtain ⟨i, -, hi, rfl⟩ := R.surj p
  refine ⟨_, R.rotate i, ?_⟩
  rcases hi.lt_or_eq with h | rfl
  · simp [Nat.mod_eq_of_lt h]
  · simp [R.closed]

end TourDirection

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {m : ℕ}

section steps

variable [DecidableEq T] {l : T → T} {δ : T → Bool} {f : ℕ → T} {N : ℕ}

/-- The steps from `i` to `j` are `ok`: these places are on one tour at the end. -/
theorem tree_along {ok : ℕ → Bool} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (all : ∀ t, i ≤ t → t < j → ok t = true) :
    (tree ok l δ f N).1 (f i) = (tree ok l δ f N).1 (f j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    exact (ih (by omega) fun t h1 h2 => all t h1 (by omega)).trans
      (tree_ok (by omega) (all j hij (by omega)))

/-- **All tours joined without two places, but for one edge.** The run begins at `p`, and `q` is
not next to it. Each of the two has another place on its tour. Then the steps that do not touch `p`
nor `q`, with one more at `p`, join all tours. -/
theorem exists_joining_steps {D : SimpleGraph T} (R : IsRun D f N) {q p' q' : T}
    (pq : l (f 0) ≠ l q) (no : ¬ D.Adj (f 0) q) (hp : l p' = l (f 0)) (hp' : p' ≠ f 0)
    (hq : l q' = l q) (hq' : q' ≠ q) : ∃ (ok : ℕ → Bool) (t₀ : ℕ),
      (∀ t < N, ok t = true → t ≠ t₀ →
        f t ≠ f 0 ∧ f t ≠ q ∧ f (t + 1) ≠ f 0 ∧ f (t + 1) ≠ q) ∧
        ∀ δ t t', (tree ok l δ f N).1 t = (tree ok l δ f N).1 t' := by
  have N0 := R.pos
  have place : ∀ t, t ≠ f 0 → ∃ i, 1 ≤ i ∧ i < N ∧ f i = t := fun t ht => by
    obtain ⟨i, h1, h2, rfl⟩ := R.surj t
    exact ⟨i, h1, h2.lt_of_ne (by rintro rfl; exact ht R.closed), rfl⟩
  have inj : ∀ {i j}, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → i ≠ j → f i ≠ f j :=
    fun h1 h2 h3 h4 ne h => ne (R.inj h1 h2 h3 h4 h)
  obtain ⟨c, c1, cN, rfl⟩ := place q fun h => pq (by rw [h])
  obtain ⟨a, a1, aN, rfl⟩ := place p' hp'
  obtain ⟨b, b1, bN, rfl⟩ := place q' fun h => pq (by rw [← h, hq])
  have ac : a ≠ c := by rintro rfl; exact pq hp.symm
  have bc : b ≠ c := by rintro rfl; exact hq' rfl
  have c2 : c ≠ 1 := by
    rintro rfl
    exact no (R.adj.2 ⟨0, N0, rfl⟩)
  have c3 : c + 1 ≠ N := fun h =>
    no (R.adj.2 ⟨c, cN, by rw [h, R.closed, Sym2.eq_swap]⟩)
  let t₀ := if a < c then N - 1 else 0
  let ok : ℕ → Bool := fun t => decide (t = t₀ ∨ 1 ≤ t ∧ t + 1 ≠ c ∧ t ≠ c ∧ t + 1 < N)
  have hok : ∀ t, ok t = true ↔ t = t₀ ∨ 1 ≤ t ∧ t + 1 ≠ c ∧ t ≠ c ∧ t + 1 < N := fun t => by
    simp [ok]
  refine ⟨ok, t₀, fun t ht h ne => ?_, fun δ => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ((hok t).1 h).resolve_left ne
    rw [← R.closed]
    exact ⟨inj h1 (by omega) (by omega) le_rfl (by omega), inj h1 (by omega) c1 (by omega) h3,
      inj (by omega) (by omega) (by omega) le_rfl (by omega),
      inj (by omega) (by omega) c1 (by omega) h2⟩
  let E := (tree ok l δ f N).1
  have low : ∀ i, 1 ≤ i → i < c → E (f 1) = E (f i) := fun i h1 h2 =>
    tree_along h1 (by omega) fun t h3 h4 => (hok t).2 (Or.inr (by omega))
  have high : ∀ i, c < i → i < N → E (f i) = E (f (N - 1)) := fun i h1 h2 =>
    tree_along (by omega) (by omega) fun t h3 h4 => (hok t).2 (Or.inr (by omega))
  have lab : ∀ {x y}, l x = l y → E x = E y := fun h => tree_label h
  have both : E (f 1) = E (f (N - 1)) ∧ E (f 0) = E (f 1) := by
    have start := lab hp
    by_cases h : a < c
    · have e : E (f (N - 1)) = E (f N) := tree_along (by omega) le_rfl fun t h3 h4 =>
        (hok t).2 (Or.inl (by simp only [t₀, h, ite_true]; omega))
      rw [R.closed] at e
      have := low a a1 h
      exact ⟨this.trans (start.trans e.symm), (this.trans start).symm⟩
    · have e : E (f 0) = E (f 1) := tree_along (by omega) (by omega) fun t h3 h4 =>
        (hok t).2 (Or.inl (by simp only [t₀, h, ite_false]; omega))
      have := high a (by omega) aN
      exact ⟨e.symm.trans (start.symm.trans this), e⟩
  have mid : ∀ i, 1 ≤ i → i < N → i ≠ c → E (f i) = E (f 1) := fun i h1 h2 h3 => by
    rcases Nat.lt_or_gt_of_ne h3 with h | h
    exacts [(low i h1 h).symm, (high i h h2).trans both.1.symm]
  have all : ∀ t, E t = E (f 1) := fun t => by
    by_cases h : t = f 0
    · rw [h, both.2]
    obtain ⟨i, h1, h2, rfl⟩ := place t h
    by_cases h3 : i = c
    · rw [h3, ← mid b b1 bN bc]
      exact lab hq.symm
    · exact mid i h1 h2 h3
  exact fun t t' => (all t).trans (all t').symm

end steps

theorem glue_keep {l : T → T} [DecidableEq T] {p q a b : T} (h : l a = l b) :
    glue l p q a = glue l p q b := by simp only [glue, h]

theorem turned_ne {l : T → T} {δ : T → Bool} [DecidableEq T] {p q : T} (h : l p ≠ l q) :
    turned l δ p q p ≠ turned l δ p q q := by
  simp only [turned, h, ite_true, ite_false]
  cases δ p <;> cases δ q <;> simp

theorem turned_keep {l : T → T} {δ : T → Bool} [DecidableEq T] {p q a b : T} (h : l a = l b)
    (h' : δ a ≠ δ b) : turned l δ p q a ≠ turned l δ p q b := by
  simp only [turned, h]
  split_ifs
  · simpa using h'
  · exact h'

section all

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- **An even number of tours, few layers**: `n` tours and `m + 1` layers of `6 n + 17` elements or
more, `n` and `m` even. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_even {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (even : Even n) (n4 : 4 ≤ n) (evenm : Even m)
    (m2 : 2 ≤ m) (size : 6 * n + 17 ≤ Fintype.card T)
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
  have const : ∀ {ε : T → Bool}, (∀ t, ε (t + s) = ε t) → ∀ a b, l a = l b → ε a = ε b :=
    fun h a b => eq_of_label cls h
  obtain ⟨r₁, p, q, pq, eq⟩ := free κ hκ
  have r0 : r₁ ≠ 0 := by rintro rfl; exact k0 _ _ pq eq
  -- no edge has its ends in one tour
  obtain ⟨κ₁, hκ₁, k1⟩ := h r₁
  have two : ∀ {v w}, (C r₁).Adj v w → l v ≠ l w := fun h e => k1 _ _ h (const hκ₁ _ _ e)
  have lpq := two pq
  -- the steps of the first cycle
  have T0 : addOrderOf s * n = Fintype.card T := by
    rw [← index, ← Nat.card_zmultiples, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  have s0 : s ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at T0
    omega
  obtain ⟨f, N, R, rfl⟩ : ∃ f N, IsRun (C 0) f N ∧ f 0 = p := by
    obtain ⟨f, N, R⟩ := exists_isRun (hC 0)
    obtain ⟨f', h⟩ := R.exists_start p
    exact ⟨f', N, h⟩
  obtain ⟨ok₀, t₀, off, one₀⟩ := exists_joining_steps R (l := l) (p' := f 0 + s) (q' := q + s) lpq
    (fun h => k0 _ _ h eq) (hs _) (by simpa using s0) (hs _) (by simpa using s0)
  have one₀ := one₀ fun _ => false
  let J := (Finset.range N).filter (Joins ok₀ l (fun _ => false) f)
  have memJ : ∀ {i}, i ∈ J ↔ i < N ∧ Joins ok₀ l (fun _ => false) f i := by simp [J]
  have cJ : J.card + 1 = n := by
    have h1 : count (tree ok₀ l (fun _ => false) f N).1 + J.card = count l := count_tree N
    have h2 := count_le_one.2 one₀
    have h3 := one_le_count (c := (tree ok₀ l (fun _ => false) f N).1)
    omega
  -- another join of the second cycle
  let F : Finset T := J.biUnion fun i => {f i, f (i + 1)}
  have cF : F.card ≤ J.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ 2 fun _ _ => Finset.card_le_two
  have inF : ∀ i ∈ J, f i ∈ F ∧ f (i + 1) ∈ F := fun i hi =>
    ⟨Finset.mem_biUnion.2 ⟨i, hi, by simp⟩, Finset.mem_biUnion.2 ⟨i, hi, by simp⟩⟩
  obtain ⟨a, b, ab, ne, aF, bF⟩ := exists_edge_of_count (deg r₁) (c := glue l (f 0) q) (l := l) F
    (tourOf l (f 0) ∪ tourOf l q) (fun t t' h => by
      rw [Finset.mem_union, mem_tourOf, mem_tourOf]
      by_cases h1 : l t = l q
      · exact Or.inr (Or.inr h1)
      by_cases h2 : l t' = l q
      · simp only [glue, h1, h2, ite_true, ite_false] at h
        exact Or.inr (Or.inl h)
      · simp only [glue, h1, h2, ite_false] at h
        exact Or.inl h) (by
      have h1 : (inside (C r₁) l).card = 0 := Finset.card_eq_zero.2
        (Finset.eq_empty_of_forall_notMem fun z hz => two (mem_inside.1 hz).1 (mem_inside.1 hz).2)
      have h2 := (Finset.card_union_le (tourOf l (f 0)) (tourOf l q)).trans
        (add_le_add (card_tourOf cls _) (card_tourOf cls _))
      rcases Nat.lt_or_ge n 6 with h3 | h3
      · have := Nat.mul_le_mul_left (addOrderOf s) n4
        omega
      · have := Nat.mul_le_mul_left (addOrderOf s) h3
        omega)
  -- the tours that are left, and the steps that join them
  let c₂ := glue (glue l (f 0) q) a b
  let δ₂ := turned (glue l (f 0) q) (turned l (fun _ => false) (f 0) q) a b
  let ok : ℕ → Bool := fun i => decide (i ∈ J)
  have hok : ∀ {i}, ok i = true ↔ i ∈ J := by simp [ok]
  have c2 : count c₂ + 2 = n := by
    have h1 := count_glue lpq
    have h2 := count_glue ne
    change count (glue _ a b) + 2 = n
    omega
  have lc : ∀ {x y}, l x = l y → c₂ x = c₂ y := fun h => glue_keep (glue_keep h)
  have one : count (tree ok c₂ δ₂ f N).1 ≤ 1 := count_le_one.2 fun t t' =>
    tree_univ (f := f) (D := (tree ok c₂ δ₂ f N).1) (fun x y h => tree_label (lc h))
      (fun i hi h => tree_ok hi (hok.2 (memJ.2 ⟨hi, h⟩))) (one₀ t t')
  obtain ⟨y, hy, oky, eqy⟩ : ∃ y < N, ok y = true ∧
      (tree ok c₂ δ₂ f N).2 (f y) = (tree ok c₂ δ₂ f N).2 (f (y + 1)) := by
    by_contra no
    push Not at no
    have h1 : ∀ t, (tree ok c₂ δ₂ f N).2 (t + s) = (tree ok c₂ δ₂ f N).2 t :=
      tree_dir (fun t => lc (hs t)) fun t => by simp only [δ₂, turned, glue, hs]
    have key : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
        (∀ i < N, i ∈ J → ε (f i) ≠ ε (f (i + 1))) →
          ((tree ok₀ l (fun _ => false) f N).2 (f 0) = (tree ok₀ l (fun _ => false) f N).2 q ↔
            ε (f 0) = ε q) := fun ε h2 h3 =>
      tree_colour (κ := ε) (fun x y h => by simp [const h2 x y h])
        (fun i hi h => h3 i hi (memJ.2 ⟨hi, h⟩)) _ _ (one₀ _ _)
    have h2 := (key _ h1 fun i hi h => no i hi (hok.2 h)).1
      ((key κ hκ fun i hi _ => k0 _ _ (R.adj.2 ⟨i, hi, rfl⟩)).2 eq)
    have h3 : glue l (f 0) q (f 0) = glue l (f 0) q q := by simp [glue]
    exact (tree_keep (ok := ok) (c := c₂) (δ := δ₂) (f := f) (Nat.zero_le N)
      ⟨glue_keep h3, turned_keep h3 (turned_ne lpq)⟩).2 h2
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨x, mono, lt, all, i₀, hi₀, rfl, mem⟩ := exists_order_of_last (k := k) (by omega) one hy
    fun h => tree_joined hy h eqy
  -- the gap `g` for the edge `p q`, and the other gap `z`
  obtain ⟨g, z, hg, hz, gz, apart⟩ : ∃ g z, g < 2 ∧ z < 2 ∧ z ≠ g ∧
      ∀ i < 2 * k, i % 2 = g → x i ≠ t₀ := by
    by_cases h : ∃ i < 2 * k, x i = t₀
    · obtain ⟨i, hi, rfl⟩ := h
      refine ⟨1 - i % 2, i % 2, by omega, by omega, by omega, fun i' hi' h1 h2 => ?_⟩
      rcases Nat.lt_trichotomy i i' with h | rfl | h
      · have := mono _ _ h hi'; omega
      · omega
      · have := mono _ _ h hi; omega
    · push Not at h
      exact ⟨0, 1, two_pos, one_lt_two, one_ne_zero, fun i hi _ => h i hi⟩
  -- the two exchanges of the second cycle
  have none₀ : ∀ i : Fin 3, i ≠ r₁ → ∀ P Q, (none : Option (T × T)) = some (P, Q) →
      f 0 ≠ P ∧ f 0 ≠ Q ∧ q ≠ P ∧ q ≠ Q := fun _ _ _ _ h => by cases h
  obtain ⟨w1, w2⟩ := S₀.whole_pair_of (r := r₁) (g := g) rfl none₀ (by omega)
  have S₁ := S₀.put_of (r := r₁) (g := g) rfl none₀ (by omega) pq (by simp)
    fun _ _ _ _ h => by cases h
  have L₁ := L₀.merge S₀ (r := r₁) (g := g) (by omega) w1 w2 lpq
  have f₁ : LayerStages.put (fun _ _ => none) r₁ g (f 0) q r₁ z = none := by
    simp [LayerStages.put, gz]
  have none₁ : ∀ i : Fin 3, i ≠ r₁ → ∀ P Q,
      LayerStages.put (fun _ _ => none) r₁ g (f 0) q i z = some (P, Q) →
        a ≠ P ∧ a ≠ Q ∧ b ≠ P ∧ b ≠ Q := fun i hi P Q h => by simp [LayerStages.put, hi] at h
  have new : ∀ i g' P Q, LayerStages.put (fun _ _ => none) r₁ g (f 0) q i g' = some (P, Q) →
      s(a, b) ≠ s(P, Q) := fun i g' P Q h k => by
    have := (L₁.entry h).1
    rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ne this, ne this.symm]
  obtain ⟨w3, w4⟩ := S₁.whole_pair_of f₁ none₁ (by omega)
  have S₂ := S₁.put_of f₁ none₁ (by omega) ab (by simp) fun _ _ _ _ h => new _ _ _ _ h
  have L₂ := L₁.merge S₁ (r := r₁) (g := z) (by omega) w3 w4 ne
  have u₂ : Turns (LayerStages.main (LayerStages.put (LayerStages.put (fun _ _ => none) r₁ g
      (f 0) q) r₁ z a b)) := by
    rw [main_put]
    refine Turns.put (fun i i' g' p₁ q₁ p₂ q₂ hi h h' => ?_) fun i g' P Q h =>
      new _ _ _ _ (main_eq h).2
    have h1 := put_eq (main_eq h).2
    have h2 := put_eq (main_eq h').2
    simp only [reduceCtorEq, and_false, or_false] at h1 h2
    omega
  -- the first cycle joins all
  obtain ⟨e', σ', S', o', u', Z⟩ := exists_state_of_last (b := 0) (r := 0) S₂.main L₂.main m2 u₂
    (fun i g' hi _ => by
      have : i.1 ≠ r₁ := fun h => r0 (h.symm.trans hi)
      simp [LayerStages.main, LayerStages.put, this])
    (fun i hi oki i' P Q h => by
      have hJ := hok.1 oki
      have := inF _ hJ
      rcases put_eq (main_eq h).2 with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at this <;> tauto
      · rcases put_eq h with ⟨-, h, rfl, rfl⟩ | ⟨-, h⟩
        · exact off _ (lt i hi) (memJ.1 hJ).2.1 (apart i hi (by omega))
        · cases h) R one mono lt all hi₀ mem oky eqy
  refine isHamiltonDecomposableInto_of_zig hC hd (r := 0)
    (lo := fun ρ => if ρ = 0 ∨ ρ = r₁ then 2 else 0) (hi := fun _ => m) (fun ρ => ?_)
    (fun _ => evenm) (fun ρ => ?_) (by simp) (fun _ => le_rfl) (fun ρ g' _ => ?_)
    (Or.inl fun i => ?_) (k := k) (by omega) (Or.inl ⟨by omega, by omega⟩) R mono lt S' o' u' Z
  · split_ifs <;> decide
  · split_ifs <;> omega
  · rw [put_ne_none, put_ne_none]
    by_cases h0 : ρ = 0
    · subst h0
      simp only [r0.symm, false_and, ne_eq, not_true_eq_false, or_false, ite_true,
        true_implies, false_iff]
      omega
    · by_cases h1 : ρ = r₁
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

/-- **Three layers or more, an odd number, and an even number of tours**, for a step `a` with `n`
tours and steps `L` that generate a subgroup and split it into three Hamilton cycles. See the head
of the file. -/
theorem isHamiltonDecomposableInto_of_even_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (even : Even (AddSubgroup.zmultiples a).index) (n4 : 4 ≤ (AddSubgroup.zmultiples a).index)
    (odd : Odd H.index) (m3 : 3 ≤ H.index) (half : ∃ x, x + x ∈ L)
    (size : 6 * (AddSubgroup.zmultiples a).index + 17 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  have one : Nat.card H ≠ 1 := by omega
  refine isHamiltonDecomposableInto_of_layers_group h0 hH hg (by omega) three
    fun m s C hm hs index h1 h2 h3 => ?_
  exact isHamiltonDecomposableInto_of_even h1 h2 index even n4
    (by rwa [hm, odd_even_succ.1] at odd) (by omega) (by rwa [← Nat.card_eq_fintype_card])
    (exists_adj_same h0 hH one h3 (Or.inr ⟨odd, half⟩))

end LayerStages
