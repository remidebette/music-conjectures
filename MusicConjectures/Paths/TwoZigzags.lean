module

public import MusicConjectures.Paths.ShortLayers

/-!
# Five layers or more, however short

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. In
`ShortLayers.lean` the two first gaps between layers are for most joins, and eight more gaps for the
few that cannot be made there, one join in each. So it needs 11 layers. Here these few go in the two
gaps that follow, by a second zigzag, and 5 layers are enough.

* Two cycles make their exchanges of the gaps 0 and 1 first, each at a path of its own, as in
  `ShortLayers.lean`. The third cycle cannot use the edges at these six places there.
* Along its run it joins the tours in the gaps 0 and 1, at its other edges, until 9 of them are
  left, or 8. That is possible, because these edges would leave 8 at most.
* It joins the last ones in the gaps 2 and 3, along the same run. If they are 8, it makes 7 joins
  and one exchange more, at an edge whose two ends are passed in the same direction.
* So it has at most 8 edges in the gaps 2 and 3, and the two other cycles find a place there if the
  layers have 65 elements or more. The gaps after these are filled as before.
* A zigzag in the gaps 0 and 1 leaves the cycle whole on the layer 2: the two ends of each of its
  cuts there are joined through the layers 0 and 1. So a second zigzag can start from this layer.

* `zigzag_over`, `connected_two_zigzags`: a cycle with two zigzags is in one piece.
* `isHamiltonDecomposableInto_of_two_zigzags`, `isHamiltonDecomposableInto_of_five_layers`: the
  statements on the layers.
* **`isHamiltonDecomposableInto_of_short_layers_group`**: a step `a` with `n` tours, and six steps
  that generate a subgroup of `h` elements with `M` classes, and split it into three Hamilton
  cycles. None of the six is a multiple of `a`. The graph of all
  eight splits into four Hamilton cycles if `h ≥ 65` and: `n` and `M` are odd, `n ≥ 15` and
  `M ≥ 5`; or only `M` is even, `n ≥ 17` and `M ≥ 6`; or only `n` is even, `n ≥ 14`, `M ≥ 5` and one
  of the six is twice an element. If `h` is only 29 or more, `M` has to be 11, 12 or 13 at least in
  the three cases, and `n` at least 16 in the last one. The six may be in six different classes
  modulo `a`; or in `d` classes (`FewClasses`), if `n` is at least `3 d`, and at least `5 d` when
  `M` is even, or when `n` is even and `h` less than 65.

Examples: the steps 31, 11, 22 and 33 on 341 notes, where the multiples of 31 have 31 classes and
the three others generate the 31 multiples of 11, with 11 classes; and the steps 33, 5, 10 and 15 on
495 notes, with 33 classes, and 5 for the 99 multiples of 5.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {m : ℕ}

section run

/-- **Over a zigzag.** A closed run `f` on three layers, cut and joined as in `zigzag_run`. Whatever
is cut besides on the layer 2, the two ends of each cut between the layers 1 and 2 are joined to
each other through the layers 0 and 1, and all of these two layers is joined to the layer 2. -/
theorem zigzag_over {D : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun D f N) {k : ℕ}
    (k0 : 0 < k) {x : ℕ → ℕ} (mono : ∀ i j, i < j → j < 2 * k → x i < x j)
    (lt : ∀ j < 2 * k, x j < N) {α : Type*} {F : ℕ → T → α}
    (h0 : ∀ i < N, (∀ j < 2 * k, j % 2 = 0 → i ≠ x j) → F 0 (f i) = F 0 (f (i + 1)))
    (h1 : ∀ i < N, (∀ j < 2 * k, i ≠ x j) → F 1 (f i) = F 1 (f (i + 1)))
    (v : ∀ j < 2 * k, F (j % 2) (f (x j)) = F (j % 2 + 1) (f (x j)) ∧
      F (j % 2) (f (x j + 1)) = F (j % 2 + 1) (f (x j + 1))) :
    (∀ j < 2 * k, j % 2 = 1 → F 2 (f (x j)) = F 2 (f (x j + 1))) ∧
      ∀ M, (∀ t, F 2 t = M) → ∀ g ≤ 1, ∀ t, F g t = M := by
  have inc : ∀ {i j}, i < 2 * k → j < 2 * k → x i < x j → i < j := fun {i j} hi hj h => by
    rcases Nat.lt_trichotomy i j with h' | rfl | h'
    · exact h'
    · omega
    · have := mono j i h' hi; omega
  have v0 : ∀ j < 2 * k, j % 2 = 0 → F 0 (f (x j)) = F 1 (f (x j)) ∧
      F 0 (f (x j + 1)) = F 1 (f (x j + 1)) := fun j hj e => by simpa [e] using v j hj
  have v1 : ∀ j < 2 * k, j % 2 = 1 → F 1 (f (x j)) = F 2 (f (x j)) ∧
      F 1 (f (x j + 1)) = F 2 (f (x j + 1)) := fun j hj e => by simpa [e] using v j hj
  -- without a cut between two places
  have b0 : ∀ {a b}, a ≤ b → b ≤ N → (∀ j < 2 * k, j % 2 = 0 → x j < a ∨ b ≤ x j) →
      F 0 (f a) = F 0 (f b) := fun {a b} ab bN h =>
    const_between (G := fun i => F 0 (f i)) ab fun i i1 i2 => h0 i (by omega) fun j hj e k => by
      have := h j hj e; omega
  have b1 : ∀ {a b}, a ≤ b → b ≤ N → (∀ j < 2 * k, x j < a ∨ b ≤ x j) →
      F 1 (f a) = F 1 (f b) := fun {a b} ab bN h =>
    const_between (G := fun i => F 1 (f i)) ab fun i i1 i2 => h1 i (by omega) fun j hj k => by
      have := h j hj; omega
  -- from one cut to the next on the layer 1
  have mid : ∀ j, j + 1 < 2 * k → F 1 (f (x j + 1)) = F 1 (f (x (j + 1))) := fun j hj => by
    have h := mono j (j + 1) (by omega) hj
    refine b1 h (lt _ hj).le fun i hi => ?_
    by_contra k
    have a1 := inc hi hj (by omega)
    have a2 : x i ≤ x j := by
      rcases Nat.lt_or_ge i j with h' | h'
      · exact (mono i j h' (by omega)).le
      · obtain rfl : i = j := by omega
        exact le_rfl
    omega
  have round1 : F 1 (f (x (2 * k - 1) + 1)) = F 1 (f (x 0)) := by
    have top : ∀ i < 2 * k, x i ≤ x (2 * k - 1) := fun i hi => by
      rcases Nat.lt_or_ge i (2 * k - 1) with h | h
      · exact (mono i _ h (by omega)).le
      · obtain rfl : i = 2 * k - 1 := by omega
        exact le_rfl
    have bot : ∀ i < 2 * k, x 0 ≤ x i := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact le_rfl
      · exact (mono 0 i h hi).le
    rw [b1 (lt _ (by omega)) le_rfl fun i hi => Or.inl (by have := top i hi; omega), R.closed]
    exact b1 (Nat.zero_le _) (lt _ (by omega)).le fun i hi => Or.inr (bot i hi)
  have round0 : F 0 (f (x (2 * k - 2) + 1)) = F 0 (f (x 0)) := by
    have top : ∀ i < 2 * k, i % 2 = 0 → x i ≤ x (2 * k - 2) := fun i hi e => by
      rcases Nat.lt_or_ge i (2 * k - 2) with h | h
      · exact (mono i _ h (by omega)).le
      · obtain rfl : i = 2 * k - 2 := by omega
        exact le_rfl
    have bot : ∀ i < 2 * k, x 0 ≤ x i := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact le_rfl
      · exact (mono 0 i h hi).le
    rw [b0 (lt _ (by omega)) le_rfl fun i hi e => Or.inl (by have := top i hi e; omega), R.closed]
    exact b0 (Nat.zero_le _) (lt _ (by omega)).le fun i hi _ => Or.inr (bot i hi)
  have odd : ∀ j < 2 * k, j % 2 = 1 → F 1 (f (x j)) = F 1 (f (x j + 1)) := fun j hj e => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← mid i hj, ← (v0 i (by omega) (by omega)).2]
    rcases Nat.lt_or_ge (i + 2) (2 * k) with h | h
    · rw [mid (i + 1) h, ← (v0 (i + 2) h (by omega)).1]
      have h' := mono i (i + 2) (by omega) h
      refine b0 h' (lt _ h).le fun l hl e => ?_
      by_contra k
      have a1 := inc hl h (by omega)
      have a2 : x l ≤ x i := by
        rcases Nat.lt_or_ge l i with h' | h'
        · exact (mono l i h' (by omega)).le
        · obtain rfl : l = i := by omega
          exact le_rfl
      omega
    · obtain rfl : i = 2 * k - 2 := by omega
      rw [round0, (v0 0 (by omega) rfl).1, ← round1, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  refine ⟨fun j hj e => by rw [← (v1 j hj e).1, ← (v1 j hj e).2, odd j hj e], fun M hM => ?_⟩
  -- both sides of each cut
  have cut1 : ∀ j < 2 * k, F 1 (f (x j)) = M ∧ F 1 (f (x j + 1)) = M := fun j hj => by
    have odd' : ∀ j < 2 * k, j % 2 = 1 → F 1 (f (x j)) = M ∧ F 1 (f (x j + 1)) = M :=
      fun j hj e => ⟨(v1 j hj e).1.trans (hM _), (v1 j hj e).2.trans (hM _)⟩
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    swap
    · exact odd' j hj e
    refine ⟨?_, (mid j (by omega)).trans (odd' (j + 1) (by omega) (by omega)).1⟩
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [← round1]
      exact (odd' _ (by omega) (by omega)).2
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [← mid i hj]
      exact (odd' i (by omega) (by omega)).2
  -- from each place to the next cut, or back to the last one
  intro g hg t
  obtain ⟨i, -, hi, rfl⟩ := R.surj t
  have key : ∀ (P : ℕ → Prop), (∃ j < 2 * k, P j) → (∃ j < 2 * k, P j ∧ i ≤ x j ∧
      ∀ l < 2 * k, P l → x l < i ∨ x j ≤ x l) ∨
        ∃ j < 2 * k, P j ∧ x j + 1 ≤ i ∧ ∀ l < 2 * k, P l → x l < x j + 1 := by
    classical
    rintro P ⟨j₀, h1, h2⟩
    by_cases ex : ∃ j, j < 2 * k ∧ P j ∧ i ≤ x j
    · obtain ⟨a1, a2, a3⟩ := Nat.find_spec ex
      refine Or.inl ⟨Nat.find ex, a1, a2, a3, fun l hl hP => ?_⟩
      rcases Nat.lt_trichotomy l (Nat.find ex) with h | h | h
      · have := Nat.find_min ex h
        exact Or.inl (by by_contra k; exact this ⟨hl, hP, by omega⟩)
      · exact Or.inr (by rw [h])
      · exact Or.inr (mono _ l h hl).le
    · push Not at ex
      obtain ⟨j, hj, top⟩ := Finset.exists_max_image ((Finset.range (2 * k)).filter P) x
        ⟨j₀, by simp [h1, h2]⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj top
      exact Or.inr ⟨j, hj.1, hj.2, ex j hj.1 hj.2, fun l hl hP => by
        have := top l ⟨hl, hP⟩; omega⟩
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  · rcases key (fun j => j % 2 = 0) ⟨0, by omega, rfl⟩ with ⟨j, hj, e, h2, h3⟩ | ⟨j, hj, e, h2, h3⟩
    · rw [b0 h2 (lt j hj).le h3, (v0 j hj e).1]
      exact (cut1 j hj).1
    · rw [← b0 h2 hi fun l hl e => Or.inl (h3 l hl e), (v0 j hj e).2]
      exact (cut1 j hj).2
  · rcases key (fun _ => True) ⟨0, by omega, trivial⟩ with ⟨j, hj, -, h2, h3⟩ | ⟨j, hj, -, h2, h3⟩
    · rw [b1 h2 (lt j hj).le fun l hl => h3 l hl trivial]
      exact (cut1 j hj).1
    · rw [← b1 h2 hi fun l hl => Or.inl (h3 l hl trivial)]
      exact (cut1 j hj).2

end run

/-- **Two zigzags**, in the gaps 0 and 1 and in the gaps 2 and 3, and one edge in each other gap:
the cycle stays in one piece. -/
theorem connected_two_zigzags [AddCommGroup T] {ι : Type*} {κ : ℕ} {π : ι → Fin κ}
    {e : ι → ℕ → Option (T × T)} {r : Fin κ} {G D : SimpleGraph T}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G D) (hm : 4 ≤ m) {f : ℕ → T} {N : ℕ}
    (R : IsRun D f N) {k l : ℕ} (k0 : 0 < k) (l0 : 0 < l) {x y : ℕ → ℕ}
    (mono : ∀ i j, i < j → j < 2 * k → x i < x j) (lt : ∀ j < 2 * k, x j < N)
    (mono' : ∀ i j, i < j → j < 2 * l → y i < y j) (lt' : ∀ j < 2 * l, y j < N)
    (zig : ∀ j < 2 * k, ∃ i, π i = r ∧ e i (j % 2) = some (f (x j), f (x j + 1)))
    (zig' : ∀ j < 2 * l, ∃ i, π i = r ∧ e i (2 + j % 2) = some (f (y j), f (y j + 1)))
    (only : ∀ i, ∀ g < 2, ∀ p q, π i = r → e i g = some (p, q) →
      ∃ j < 2 * k, g = j % 2 ∧ p = f (x j) ∧ q = f (x j + 1))
    (only' : ∀ i g, 2 ≤ g → g < 4 → ∀ p q, π i = r → e i g = some (p, q) →
      ∃ j < 2 * l, g = 2 + j % 2 ∧ p = f (y j) ∧ q = f (y j + 1))
    (one : ∀ g, 4 ≤ g → g < m → ∃ p q, D.Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q) :
    (flat D (m + 1) \ gave m π e r ⊔ took m π e r).Connected := by
  have ex : ∀ g, ∃ p q, 4 ≤ g → g < m → D.Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q := fun g => by
    by_cases h : 4 ≤ g ∧ g < m
    · obtain ⟨p, q, h'⟩ := one g h.1 h.2
      exact ⟨p, q, fun _ _ => h'⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p q h using ex
  have N0 : 0 < N := (Nat.zero_le _).trans_lt (lt 0 (by omega))
  -- the place of the edge exchanged in the fifth gap, if there is one
  obtain ⟨w, hw, hw'⟩ : ∃ w < N, 4 < m → s(f w, f (w + 1)) = s(p 4, q 4) := by
    by_cases h' : 4 < m
    · obtain ⟨w, hw, e⟩ := R.adj.1 (h 4 le_rfl h').1
      exact ⟨w, hw, fun _ => e.symm⟩
    · exact ⟨0, N0, fun k => absurd k h'⟩
  have cut : ∀ {i j}, i < N → j < N → i ≠ j → s(f i, f (i + 1)) ≠ s(f j, f (j + 1)) :=
    fun hi hj ne e => ne (R.edge hi hj e)
  set K := flat D (m + 1) \ gave m π e r ⊔ took m π e r with hK
  let F : ℕ → T → K.ConnectedComponent := fun g t => K.connectedComponentMk (pt m g t)
  -- a step that is not cut on the layer `g`
  have step : ∀ {g i}, g ≤ 4 → i < N → (∀ j < 2 * k, (g = j % 2 ∨ g = j % 2 + 1) → i ≠ x j) →
      (∀ j < 2 * l, (g = 2 + j % 2 ∨ g = 2 + j % 2 + 1) → i ≠ y j) → (g = 4 → i ≠ w) →
      F g (f i) = F g (f (i + 1)) := fun {g i} hg hi off off' ne =>
    ConnectedComponent.sound (flat_adj (by omega) (R.adj.2 ⟨i, hi, rfl⟩)
      fun j g' p' q' h1 h2 h3 h4 => by
        rcases Nat.lt_or_ge g' 2 with g2 | g2
        · obtain ⟨j, hj, rfl, rfl, rfl⟩ := only j g' g2 p' q' h1 h4
          exact cut hi (lt j hj) (off j hj h3)
        rcases Nat.lt_or_ge g' 4 with g4 | g4
        · obtain ⟨j, hj, rfl, rfl, rfl⟩ := only' j g' g2 g4 p' q' h1 h4
          exact cut hi (lt' j hj) (off' j hj h3)
        · obtain rfl : g' = 4 := by omega
          obtain ⟨rfl, rfl⟩ := (h 4 le_rfl h2).2.2 j p' q' h1 h4
          rw [← hw' h2]
          exact cut hi hw (ne (by omega))).reachable
  obtain ⟨over, all⟩ := zigzag_over R k0 mono lt (F := F)
    (fun i hi off => step (by omega) hi (fun j hj h => off j hj (by omega))
      (fun j _ h => by omega) (by omega))
    (fun i hi off => step (by omega) hi (fun j hj _ => off j hj) (fun j _ h => by omega)
      (by omega))
    fun j hj => by
      obtain ⟨i, h1, h2⟩ := zig j hj
      have := Nat.mod_lt j two_pos
      exact ⟨ConnectedComponent.sound (took_adj h1 (by omega) h2 (Or.inl rfl)).reachable,
        ConnectedComponent.sound (took_adj h1 (by omega) h2 (Or.inr rfl)).reachable⟩
  have base := zigzag_run R l0 mono' lt' (F := fun g => F (2 + g)) hw
    (fun i hi off => by
      by_cases c : ∃ j < 2 * k, j % 2 = 1 ∧ i = x j
      · obtain ⟨j, hj, e, rfl⟩ := c
        exact over j hj e
      · push Not at c
        exact step (by omega) hi (fun j hj h => c j hj (by omega))
          (fun j hj h => off j hj (by omega)) (by omega))
    (fun i hi off => step (by omega) hi (fun j _ h => by omega) (fun j hj _ => off j hj)
      (by omega))
    (fun i hi off ne => step (by omega) hi (fun j _ h => by omega)
      (fun j hj h => off j hj (by omega)) fun _ => ne)
    fun j hj => by
      obtain ⟨i, h1, h2⟩ := zig' j hj
      have := Nat.mod_lt j two_pos
      exact ⟨ConnectedComponent.sound (took_adj h1 (by omega) h2 (Or.inl rfl)).reachable,
        ConnectedComponent.sound (took_adj h1 (by omega) h2 (Or.inr rfl)).reachable⟩
  refine connected_climb hC (a := 4) (M := F 3 (f 0)) (fun g hg t => ?_)
    (fun g h1 h2 => (h g h1 h2).1) (fun i i2 hi t t' ht h1 h2 => flat_adj hi ht ?_)
    (fun g g2 hg t ht => ?_)
  · rcases Nat.lt_or_ge g 2 with g2 | g2
    · exact all _ (fun t => base 0 (by omega) t) g (by omega) t
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le g2
      exact base g (by omega) t
  · rintro j g p' q' h3 h4 (h5 | h5) h6
    · obtain rfl : i + 1 = g := h5
      obtain ⟨rfl, rfl⟩ := (h _ (by omega) h4).2.2 j p' q' h3 h6
      exact h2 h4
    · obtain rfl : i = g := by omega
      obtain ⟨rfl, rfl⟩ := (h _ i2 h4).2.2 j p' q' h3 h6
      exact h1
  · obtain ⟨j, h1, h2⟩ := (h g g2 hg).2.1
    exact took_adj h1 hg h2 ht

section made

variable [DecidableEq T] {ok : ℕ → Bool} {c : T → T} {δ : T → Bool} {f : ℕ → T}

/-- The joins of the first `n` steps only. -/
theorem tree_first (n N : ℕ) :
    tree (fun t => ok t && decide (t < n)) c δ f N = tree ok c δ f (min N n) := by
  induction N with
  | zero => simp [tree]
  | succ N ih =>
    rcases Nat.lt_or_ge N n with h | h
    · rw [min_eq_left (by omega : N ≤ n)] at ih
      rw [min_eq_left (by omega : N + 1 ≤ n), tree, tree, ih]
      simp [h]
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : n ≤ N + 1), tree, ih]
      simp [Nat.not_lt.2 h]

/-- The number of tours goes down by one at a time along a run. -/
theorem exists_count_tree [Fintype T] {N b : ℕ} (h0 : b ≤ count c)
    (h1 : count (tree ok c δ f N).1 ≤ b) : ∃ n ≤ N, count (tree ok c δ f n).1 = b := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm h1 h0⟩
  | succ N ih =>
    by_cases h : count (tree ok c δ f N).1 ≤ b
    · obtain ⟨n, hn, e⟩ := ih h
      exact ⟨n, by omega, e⟩
    · refine ⟨N + 1, le_rfl, le_antisymm h1 ?_⟩
      by_cases J : Joins ok c δ f N
      · have := count_glue J.2
        rw [tree_of J]
        dsimp only
        omega
      · rw [tree_of_not J]
        omega

/-- **Two zigzags.** Each of the two cycles that are not `r` has made an exchange in the gaps 0 and
1, with their ends in `W`, on two tours. Each cycle `i` has made one in the gaps from `hi i` on. The
cycle `r` joins the other tours: all but 9 or 8 in the gaps 0 and 1, away from `W`, and the last
ones in the gaps 2 and 3. If they are an even number, it makes one more exchange, at an edge whose
two ends are passed in the same direction. -/
theorem isHamiltonDecomposableInto_of_two_zigzags [AddCommGroup T] [Fintype T]
    {C : Fin 3 → SimpleGraph T} {s : T} {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (size : 65 ≤ Fintype.card T)
    {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}
    (S : State C m ∅ e σ) (L : Level m ∅ s e σ c δ) {r : Fin 3} {hi : Fin 3 → ℕ}
    (even : ∀ i, Even (hi i)) (h4 : ∀ i, 4 ≤ hi i) (le : ∀ i, hi i ≤ m)
    (he : ∀ i g, g ≠ m → (e i g ≠ none ↔ i ≠ r ∧ g < 2 ∨ hi i ≤ g ∧ g < m))
    (hl : LastGap C m s r e) {W : Finset T}
    (neW : W.Nonempty) (cW : W.card ≤ 6)
    (inW : ∀ i g p q, g < 2 → e i g = some (p, q) → p ∈ W ∧ q ∈ W) {u u' : T}
    (two : ∀ t ∈ W, c t = c u ∨ c t = c u') {k : ℕ} (k1 : 1 ≤ k)
    (card : count c = 2 * k + 9 ∨ count c = 2 * k + 8 ∧ ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) → ∃ a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have hm : 4 ≤ m := (h4 r).trans (le r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have none₀ : ∀ i g, g < 4 → ¬ (i ≠ r ∧ g < 2 ∨ hi i ≤ g ∧ g < m) → e i g = none :=
    fun i g h4 h => by
      by_contra h'
      exact h ((he i g (by omega)).1 h')
  obtain ⟨f, N, R⟩ := exists_isRun (hC r)
  let ok : ℕ → Bool := fun t => decide (f t ∉ W ∧ f (t + 1) ∉ W)
  have hok : ∀ t, ok t = true ↔ f t ∉ W ∧ f (t + 1) ∉ W := fun t => by simp [ok]
  have groups : count (tree ok c δ f N).1 ≤ 8 := by
    have h1 := count_groups (c := c) (δ := δ) R (W := W) neW hok
    have h2 : W.image (tree ok c δ f N).1 ⊆ {(tree ok c δ f N).1 u, (tree ok c δ f N).1 u'} :=
      fun y hy => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (two t ht).imp tree_label tree_label
    have h3 := (Finset.card_le_card h2).trans Finset.card_le_two
    omega
  -- the joins in the gaps 0 and 1
  obtain ⟨b, hb, cb, last⟩ : ∃ b, 8 ≤ b ∧ count c = 2 * k + b ∧ (b = 2 * 4 + 1 ∨ b = 2 * 4 ∧
      ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
        (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) → ∃ a b, (C r).Adj a b ∧ ε a = ε b) := by
    rcases card with h | ⟨h, h'⟩
    exacts [⟨9, by omega, h, Or.inl rfl⟩, ⟨8, le_rfl, h, Or.inr ⟨rfl, h'⟩⟩]
  obtain ⟨n, hn, cn⟩ := exists_count_tree (b := b) (by omega) (groups.trans hb)
  let ok₀ : ℕ → Bool := fun t => ok t && decide (t < n)
  have t₀ : tree ok₀ c δ f N = tree ok c δ f n := by
    rw [tree_first, min_eq_right hn]
  obtain ⟨e₁, σ₁, x, mono, lt, S₁, L₁, u₁, Z₁⟩ := exists_level_of_zigzag (b := 0) (r := r)
    (ok := ok₀) (k := k) S.main L.main (by omega)
    (fun i i' g p q p' q' h h1 h2 => by
      refine S.turn (main_eq h1).2 ?_
      rw [h]
      exact (main_eq h2).2)
    (fun i g hi' hg => by
      obtain ⟨i, j⟩ := i
      obtain rfl : i = r := hi'
      have := h4 i
      simp only [main, none₀ i g (by omega) (by
        simp only [ne_eq, not_true_eq_false, false_and, false_or]
        omega), ite_self])
    (fun t _ ht i g p q hg h' => by
      obtain ⟨h1, h2⟩ := inW _ _ _ _ (by omega) (main_eq h').2
      obtain ⟨h3, h4⟩ := (hok t).1 (Bool.and_eq_true_iff.1 ht).1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction) R (by rw [t₀, cn, cb])
  rw [t₀] at L₁
  have high₁ : ∀ i g, 2 ≤ g → e₁ i g = main e i g := Z₁.high
  have main₀ : ∀ i g, 2 ≤ g → g < 4 → main e i g = none := fun i g h1 h2 => by
    have := h4 i.1
    simp only [main, none₀ i.1 g h2 (by omega), ite_self]
  have keep : ∀ i g p q, e i g = some (p, q) → e₁ (i, 0) g = some (p, q) := fun i g p q h => by
    have h : main e (i, 0) g = some (p, q) := by simpa [main] using h
    rcases Nat.lt_or_ge g 2 with hg | hg
    · exact (Z₁.low _ _ _ _ hg).2 (Or.inr h)
    · rw [high₁ _ _ hg, h]
  -- the last ones in the gaps 2 and 3
  obtain ⟨e₂, σ₂, y, mono', lt', S₂, o₂, u₂, Z₂⟩ := exists_state_of_zigzag (b := 2) (r := r)
    (ok := fun _ => true) (k := 4) S₁ L₁ (by omega) u₁
    (fun i g _ hg => by rw [high₁ i g hg.1, main₀ i g hg.1 (by omega)])
    (fun t _ _ i g p q hg h => by
      rw [high₁ i g hg.1, main₀ i g hg.1 (by omega)] at h
      cases h) R
    (count_le_one.2 fun t t' => by
      obtain ⟨i, -, hi, rfl⟩ := R.surj t
      obtain ⟨j, -, hj, rfl⟩ := R.surj t'
      rw [tree_start hi fun _ _ => rfl, tree_start hj fun _ _ => rfl])
    (by
      rw [cn]
      refine last.imp_right fun h => ⟨h.1, fun ε h1 h2 => ?_⟩
      obtain ⟨a, b, ab, eq⟩ := h.2 ε h1 fun i g p q h => h2 _ g p q (keep i g p q h)
      obtain ⟨y, hy, hy'⟩ := R.adj.1 ab
      refine ⟨y, hy, rfl, ?_⟩
      rcases Sym2.eq_iff.1 hy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [eq, eq.symm])
  -- where the edges are
  let W₂ := (Finset.range (2 * 4)).biUnion fun j => {f (y j), f (y j + 1)}
  have cW₂ : W₂.card ≤ 2 * 4 * 2 := by
    have h := Finset.card_biUnion_le_card_mul (Finset.range (2 * 4))
      (fun j => ({f (y j), f (y j + 1)} : Finset T)) 2 fun _ _ => Finset.card_le_two
    rwa [Finset.card_range] at h
  have at₀ : ∀ i g p q, g < 2 → e₂ i g = some (p, q) → (∃ j < 2 * k, i = (r, j / 2) ∧
      g = j % 2 ∧ p = f (x j) ∧ q = f (x j + 1)) ∨ i.2 = 0 ∧ e i.1 g = some (p, q) :=
    fun i g p q hg h => by
      rw [Z₂.other i g (Or.inl hg)] at h
      exact ((Z₁.low _ _ _ _ hg).1 h).imp (fun ⟨j, hj, h⟩ => ⟨j, Finset.mem_range.1 hj, h⟩) main_eq
  have at₂ : ∀ i g p q, 2 ≤ g → g < 4 → e₂ i g = some (p, q) → ∃ j < 2 * 4, i = (r, j / 2) ∧
      g = 2 + j % 2 ∧ p = f (y j) ∧ q = f (y j + 1) := fun i g p q h1 h2 h => by
    rcases (Z₂.here _ _ _ _ ⟨h1, h2⟩).1 h with ⟨j, hj, h⟩ | h
    · exact ⟨j, Finset.mem_range.1 hj, h⟩
    · rw [high₁ i g h1, main₀ i g h1 h2] at h
      cases h
  have at₄ : ∀ i g, 4 ≤ g → e₂ i g = main e i g := fun i g hg => by
    rw [Z₂.other i g (Or.inr hg), high₁ i g (by omega)]
  have H₂ : Held C m s r 4 W₂ e₂ σ₂ := by
    refine ⟨S₂, o₂, u₂, fun i g h h' => ?_, fun i g h hg => ?_⟩
    · refine h.elim (fun h => ?_) id
      obtain ⟨⟨p, q⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
      rcases Nat.lt_or_ge g 2 with g2 | g2
      · obtain ⟨j, -, rfl, -⟩ := (at₀ i g p q g2 h').resolve_right fun k => h k.1
        exact ⟨rfl, by omega⟩
      rcases Nat.lt_or_ge g 4 with g4 | g4
      · obtain ⟨j, -, rfl, -⟩ := at₂ i g p q g2 g4 h'
        exact ⟨rfl, g4⟩
      · rw [at₄ i g g4] at h'
        exact absurd (main_eq h').1 h
    · by_cases h' : e₂ i g = none
      · simp [h', ends]
      obtain ⟨⟨p, q⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
      rcases Nat.lt_or_ge g 4 with g4 | g4
      · obtain ⟨j, hj, -, -, rfl, rfl⟩ := at₂ i g p q (by omega) g4 h'
        rw [h']
        exact fun z hz => Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hz⟩
      · rw [at₄ i g g4] at h'
        exact absurd (main_eq h').1 (h.resolve_right (by omega))
  -- the gaps that are left
  obtain ⟨e₃, σ₃, H₃, z₃, y₃, one⟩ := H₂.fill_all deg (lo := fun ρ => if ρ = r then 4 else 2)
    (hi := hi) (fun ρ => by split_ifs <;> decide) even
    (fun ρ => by have := h4 ρ; split_ifs <;> omega) (by simp) le
    (fun {ρ g e σ} H ev hl => by
      refine H.exists_away (by omega) (by omega) ?_
      by_cases h : ρ = r
      · simp only [h, ite_true] at hl
        exact Or.inr hl
      · simp only [h, ite_false] at hl
        obtain ⟨j, hj⟩ := ev
        rcases Nat.lt_or_ge g 4 with h' | h'
        exacts [Or.inl ⟨h, by omega⟩, Or.inr h']) fun ρ g h1 h2 => by
      have old : e₂ (ρ, 0) g ≠ none ↔ e ρ g ≠ none := by
        rcases Nat.lt_or_ge g 2 with g2 | g2
        · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
            obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
          · rcases at₀ _ _ _ _ g2 h with ⟨j, -, h, -⟩ | h
            · have := h1 (congrArg Prod.fst h)
              omega
            · rw [h.2]; simp
          · rw [Z₂.other _ g (Or.inl g2), keep _ _ _ _ h]; simp
        · rcases Nat.lt_or_ge g 4 with g4 | g4
          · have := h4 ρ
            have h : e₂ (ρ, 0) g = none := by
              by_contra h
              obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
              obtain ⟨j, -, h, -⟩ := at₂ _ _ _ _ g2 g4 h
              have := h1 (congrArg Prod.fst h)
              omega
            rw [none₀ ρ g g4 (by omega), h]
          · rw [at₄ _ g g4]
            simp [main]
      have := h4 ρ
      rw [old, he _ _ h2.ne]
      by_cases h : ρ = r
      · have := h1 h
        simp only [h, ne_eq, not_true_eq_false, false_and, false_or, ite_true]
        subst h
        omega
      · simp only [h, ne_eq, not_false_eq_true, true_and, ite_false]
        omega
  refine H₃.state.isHamiltonDecomposableInto_last hC hd (by omega) H₃.turns H₃.one hl
    (fun i g h => ?_) ?_ fun ρ h g hg => one ρ g (fun k => absurd k h) hg
  · rcases Nat.lt_or_ge g 4 with g4 | g4
    · have h := h.resolve_right (by omega)
      have g2 : g < 2 := by
        by_contra g2
        exact h (main₀ i g (by omega) g4)
      obtain ⟨⟨p, q⟩, k⟩ := Option.ne_none_iff_exists'.1 h
      have k' : e₂ i g = some (p, q) := by
        rw [Z₂.other i g (Or.inl g2)]
        exact (Z₁.low _ _ _ _ g2).2 (Or.inr k)
      rw [y₃ i g (Or.inl (by rw [k']; simp)), k', k]
    · rw [y₃ i g (h.imp_left fun h => by rwa [at₄ i g g4]), at₄ i g g4]
  · refine connected_two_zigzags (hC r) hm R k1 (l := 4) (by omega) mono (fun j hj => (lt j hj).1)
      mono' lt' (fun j hj => ⟨(r, j / 2), rfl, ?_⟩) (fun j hj => ⟨(r, j / 2), rfl, ?_⟩)
      (fun i g hg p q h h' => ?_) (fun i g h1 h2 p q h h' => ?_)
      fun g h1 h2 => one r g (fun _ => h1) h2
    · have hj' := Nat.mod_lt j two_pos
      rw [z₃ _ _ rfl (by omega), Z₂.other _ _ (Or.inl hj')]
      exact (Z₁.low _ _ _ _ hj').2 (Or.inl ⟨j, Finset.mem_range.2 hj, rfl, rfl, rfl, rfl⟩)
    · have hj' := slot 2 j
      rw [z₃ _ _ rfl (by omega)]
      exact (Z₂.here _ _ _ _ hj').2 (Or.inl ⟨j, Finset.mem_range.2 hj, rfl, rfl, rfl, rfl⟩)
    · rw [z₃ _ _ h (by omega)] at h'
      obtain ⟨j, hj, -, h1⟩ := (at₀ _ _ _ _ hg h').resolve_right fun h1 => by
        have := h4 r
        rw [h, none₀ r g (by omega) (by
          simp only [ne_eq, not_true_eq_false, false_and, false_or]
          omega)] at h1
        cases h1.2
      exact ⟨j, hj, h1⟩
    · rw [z₃ _ _ h h2] at h'
      obtain ⟨j, hj, -, h3⟩ := at₂ _ _ _ _ h1 h2 h'
      exact ⟨j, hj, h3⟩

end made

section short

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- **Five layers or more**: `n` tours and `m + 1` layers of 65 places or more. Either `n` is odd
and 15 or more, and `m` is even and 4 or more; or both are even, `n ≥ 14`; or both are odd,
`n ≥ 17` and `m ≥ 5`. In the two last cases the three cycles have no common colouring of the tours
with two colours. The cycles have the paths that the first joins need (`PathsFrom`, and
`PathsBeside` if `m` is odd). -/
theorem isHamiltonDecomposableInto_of_five_layers {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 65 ≤ Fintype.card T)
    (gaps : Odd n ∧ Even m ∧ 15 ≤ n ∧ 4 ≤ m ∨ Even n ∧ Even m ∧ 14 ≤ n ∧ 4 ≤ m ∨
      Odd n ∧ Odd m ∧ 17 ≤ n ∧ 5 ≤ m)
    (paths : PathsFrom C s) (near : Odd m → PathsBeside C s)
    (free : Odd n ∧ Even m ∨
      ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r => (ham r).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r => (ham r).2.2.2
  rcases gaps with ⟨⟨k, hk⟩, even, n15, m4⟩ | gaps
  · obtain ⟨l, -, hl⟩ := exists_labels s
    obtain ⟨x, y, -, hxy⟩ := Set.encard_eq_two.1 (deg 1 0)
    obtain ⟨_, _, _, _, _, _, F, -⟩ := paths l hl 1 2 0 x (by decide)
      (by rw [← mem_neighborSet, hxy]; simp)
    obtain ⟨e, σ, δ, W, S, L, k₄, e', inW, neW, cW, on, -⟩ :=
      exists_state_of_paths (m := m) (by decide) (by omega) hl F
    refine isHamiltonDecomposableInto_of_two_zigzags hC hd size S L (r := 0) (hi := fun _ => m)
      (fun _ => even) (fun _ => m4) (fun _ => le_rfl) (fun i g _ => ?_)
      (Or.inl fun i => ?_) neW cW (fun i g p q _ => inW i g p q) on (k := k - 6) (by omega)
      (Or.inl (by omega))
    · rw [e']
      omega
    · by_contra h
      have := ((e' i m).1 h).2
      omega
  have free := free.resolve_left fun h => by
    rcases gaps with ⟨h', -⟩ | ⟨-, h', -⟩
    exacts [Nat.not_even_iff_odd.2 h.1 h', Nat.not_even_iff_odd.2 h' h.2]
  -- the first edge
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' :=
    fun ε h t t' => eq_of_label cls h
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  obtain ⟨r₂, h1, h2, all⟩ : ∃ r₂ : Fin 3, r₂ ≠ r ∧ r₂ ≠ r' ∧ ∀ i, i ≠ r ↔ i = r' ∨ i = r₂ := by
    revert rr'
    clear pq last
    revert r r'
    decide
  rcases gaps with ⟨⟨k, hk⟩, even, n14, m4⟩ | ⟨⟨k, hk⟩, ⟨j, hj⟩, n17, m5⟩
  · -- it is the first exchange of its cycle
    obtain ⟨u, v, _, _, _, _, F, ends⟩ := paths l cls r' r₂ p q h2.symm pq
    obtain ⟨e, σ, δ, W, S, L, k₄, e', inW, neW, cW, on, first⟩ :=
      exists_state_of_paths (m := m) h2.symm (by omega) cls F
    refine isHamiltonDecomposableInto_of_two_zigzags hC hd size S L (r := r) (hi := fun _ => m)
      (fun _ => even) (fun _ => m4) (fun _ => le_rfl) (fun i g _ => ?_)
      (Or.inl fun i => ?_) neW cW (fun i g p q _ => inW i g p q) on (k := k - 6) (by omega)
      (Or.inr ⟨by omega, fun ε h3 h4 => last ε h3 ?_⟩)
    · rw [e', ← all]
      omega
    · by_contra h
      have := ((e' i m).1 h).2
      omega
    · -- the first edge of the path joins the same two tours
      have k := h4 r' 0 u v first
      rcases ends with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [same ε h3 _ _ a, same ε h3 _ _ b] at k
      exacts [k, k.symm]
  · -- the three cycles join in the last gap
    obtain ⟨u, v, w, u', v', w', F, ne₄⟩ := near ⟨j, hj⟩ l cls r' r₂ r' p q h2.symm pq
    obtain ⟨e₄, σ₄, δ₄, W, S₄, L₄, k₄, e₄', inW, neW, cW, on, -⟩ :=
      exists_state_of_paths (m := m) h2.symm (by omega) cls F
    obtain ⟨e, σ, c, δ, S, L, k₇, e', inW', mono, pq'⟩ := L₄.last_gap S₄ (conn) (deg) rr' h1 h2
      all (g := m - 1) (by omega) (by omega) e₄' pq ne₄ (by omega)
    refine isHamiltonDecomposableInto_of_two_zigzags hC hd size S L (r := r)
      (hi := fun _ => m - 1) (fun _ => ⟨j, by omega⟩) (fun _ => by omega) (fun _ => by omega)
      (fun i g _ => ?_) (Or.inl fun i => ?_) neW cW
      (fun i g p q hg h => inW i g p q (inW' i g p q (by omega) h))
      (u := u) (u' := u') (fun t ht => (on t ht).imp (mono _ _) (mono _ _)) (k := k - 7)
      (by omega) (Or.inr ⟨by omega, fun ε h3 h4 => last ε h3 (h4 r' (m - 1) p q pq')⟩)
    · rw [e', e₄', ← all]
      omega
    · by_contra h
      rcases (e' i m).1 h with h | h
      · have := ((e₄' i m).1 h).2
        omega
      · omega

end short

/-- **Short layers**, for a step `a` with `n` tours and six steps `L` that generate a subgroup and
split it into three Hamilton cycles: 11 layers or more of 29 elements or more, or 5 layers or more
of 65 elements or more. The steps `L` are in different classes modulo `a`, or in few. See the head
of the file. -/
theorem isHamiltonDecomposableInto_of_short_layers_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    (hH : AddSubgroup.closure L = H) (hg : AddSubgroup.closure (insert a L) = ⊤)
    (size : 29 ≤ Nat.card H)
    (gaps : Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index ∧
        15 ≤ (AddSubgroup.zmultiples a).index ∧ 5 ≤ H.index ∧ (11 ≤ H.index ∨ 65 ≤ Nat.card H) ∨
      Odd (AddSubgroup.zmultiples a).index ∧ Even H.index ∧
        17 ≤ (AddSubgroup.zmultiples a).index ∧ 6 ≤ H.index ∧ (12 ≤ H.index ∨ 65 ≤ Nat.card H) ∨
      Even (AddSubgroup.zmultiples a).index ∧ Odd H.index ∧
        14 ≤ (AddSubgroup.zmultiples a).index ∧ 5 ≤ H.index ∧
          (16 ≤ (AddSubgroup.zmultiples a).index ∧ 13 ≤ H.index ∨ 65 ≤ Nat.card H) ∧
            ∃ x, x + x ∈ L)
    (out : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples a)
    (kind : (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x - y ∉ AddSubgroup.zmultiples a) ∨
      ∃ D, FewClasses a H L D ∧ 3 * D.card ≤ (AddSubgroup.zmultiples a).index ∧
        (Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index ∨
          Even (AddSubgroup.zmultiples a).index ∧ 65 ≤ Nat.card H ∨
            5 * D.card ≤ (AddSubgroup.zmultiples a).index))
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  refine isHamiltonDecomposableInto_of_layers_group h0 hH hg (by omega) three
    fun m s C hm hs index h1 h2 h3 => ?_
  have adj : ∀ {r t t'}, (C r).Adj t t' → ((t' - t : H) : A) ∈ L := fun {r t t'} h => by
    have : (⨆ r, C r).Adj t t' := iSup_adj.2 ⟨r, h⟩
    rw [h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)] at this
    rcases this with h | h
    · simpa using neg _ h
    · exact h
  have low : ∀ {x : H}, x ∈ AddSubgroup.zmultiples s → (x : A) ∈ AddSubgroup.zmultiples a := by
    rintro _ ⟨k, rfl⟩
    exact zsmul_mem hs k
  -- two paths, and two beside an edge
  obtain ⟨paths, near⟩ : PathsFrom C s ∧
      ((Even (AddSubgroup.zmultiples a).index → Fintype.card H < 65) →
        ¬ (Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index) →
          16 ≤ (AddSubgroup.zmultiples a).index → PathsBeside C s) := by
    have n14 : 14 ≤ (AddSubgroup.zmultiples a).index := by omega
    rcases kind with apart | ⟨D, F, d3, d5⟩
    · have far : Spread C s := fun r v x y hx hy ne => by
        refine ⟨fun h => out _ (neg _ (adj hx)) ?_, fun h => out _ (neg _ (adj hy)) ?_, fun h =>
          apart _ (adj hx) _ (adj hy) (fun k => ne ?_) ?_⟩
        · simpa using low h
        · simpa using low h
        · simpa using k
        · simpa using low h
      have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
        (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
          (h1 r)).2.2.1.2
      exact ⟨far.pathsFrom deg (by omega), fun _ _ n16 => far.pathsBeside deg (by omega)⟩
    · have top : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
        rw [← hH, AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union,
          Set.singleton_union, hg]
      obtain ⟨D', le, F'⟩ := F.few hs (fun x => mem_zmultiples_of_index top hs index)
        fun r t t' => adj (r := r)
      refine ⟨F'.pathsFrom h1 (by omega) (by omega), fun h k _ =>
        F'.pathsBeside h1 ?_ (by omega)⟩
      rcases d5 with d5 | ⟨even, d5⟩ | d5
      · exact absurd d5 k
      · have := h even
        rw [Nat.card_eq_fintype_card] at d5
        omega
      · omega
  have size' : 29 ≤ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
  have free := exists_adj_same (s := s) h0 hH (by omega) h3
  rw [index, hm, odd_even_succ.1] at free
  rw [hm, odd_even_succ.1] at near
  rw [hm, odd_even_succ.1, odd_even_succ.2] at gaps
  rw [Nat.card_eq_fintype_card] at gaps
  by_cases long : 65 ≤ Fintype.card H
  · refine isHamiltonDecomposableInto_of_five_layers h1 h2 index long ?_ paths (fun oddm => ?_) ?_
    · rcases gaps with ⟨a1, a2, a3, a4, -⟩ | ⟨a1, a2, a3, a4, -⟩ | ⟨a1, a2, a3, a4, -⟩
      · exact Or.inl ⟨a1, a2, a3, by omega⟩
      · exact Or.inr (Or.inr ⟨a1, a2, a3, by omega⟩)
      · exact Or.inr (Or.inl ⟨a1, a2, a3, by omega⟩)
    · rcases gaps with ⟨-, a2, -⟩ | ⟨a1, -, a3, -⟩ | ⟨-, a2, -⟩
      · exact absurd oddm (Nat.not_odd_iff_even.2 a2)
      · exact near (fun h => absurd a1 (Nat.not_odd_iff_even.2 h))
          (fun h => Nat.not_odd_iff_even.2 h.2 oddm) (by omega)
      · exact absurd oddm (Nat.not_odd_iff_even.2 a2)
    · rcases gaps with ⟨a1, a2, -⟩ | ⟨a1, -⟩ | ⟨-, a2, -, -, -, a5⟩
      exacts [Or.inl ⟨a1, a2⟩, Or.inr (free (Or.inl a1)), Or.inr (free (Or.inr ⟨a2, a5⟩))]
  rcases gaps with ⟨a1, a2, a3, a4, a6⟩ | ⟨a1, a2, a3, a4, a6⟩ | ⟨a1, a2, a3, a4, a6, a5⟩
  · exact isHamiltonDecomposableInto_of_short_layers h1 h2 index a1 a3 a2 (by omega) size' paths
  · exact isHamiltonDecomposableInto_of_short_layers_even h1 h2 index size'
      (Or.inl ⟨a1, a2, a3, by omega⟩) (near (fun _ => by omega)
        (fun h => Nat.not_odd_iff_even.2 h.2 a2) (by omega)) (free (Or.inl a1))
  · exact isHamiltonDecomposableInto_of_short_layers_even h1 h2 index size'
      (Or.inr ⟨a1, a2, by omega, by omega⟩) (near (fun _ => by omega)
        (fun h => Nat.not_odd_iff_even.2 a1 h.1) (by omega)) (free (Or.inr ⟨a2, a5⟩))

end LayerStages
