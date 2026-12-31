module

public import MusicConjectures.Paths.FewerTours

/-!
# Several cycles join tours in the same gap

A step `s` makes `n` tours, and the layers have two or three Hamilton cycles. An edge of a layer
between two tours, exchanged in a gap with the two steps up at its ends, makes one tour of them
(`Level.join`). In `FewerTours.lean` one cycle makes nearly all the joins, one in each gap, so that
there must be more gaps than tours. Here all the cycles make a join in the same gap.

The edges of two cycles in one gap must have no end in common. If a cycle has no edge between two
tours away from a set `F` of places, then the tour changes along the cycle only next to a place of
`F` (`count_le_of_run`). The places of `F` cut the cycle into at most `|F|` pieces, each in one
tour, and they are themselves in at most `|F|` tours. So there is such an edge as long as there are
more than `2 |F|` tours (`exists_edge_away`). The last tours, 13 or fewer, are joined by one cycle,
one in each gap.

* `Level.fill_gap`, `Level.rounds`: all the cycles join in one gap, and in `G` gaps in a row.
* **`exists_state_of_rounds`**: with `κ` cycles, `n` tours become one in `G + R` gaps, where
  `κ G + R` is `n - 1`, or `n` with an exchange that changes nothing. `R` is 12 at most.
* `State.fill_ends`: the gaps that are left are filled two at a time.
* **`isHamiltonDecomposableInto_of_shared_gaps`**: a step with `n` tours, 14 or more, and six steps
  that generate a subgroup with `M` classes. If `n + 27 ≤ 3 M`, the graph splits into four Hamilton
  cycles, under a condition of parity.

Example: the steps 23, 21, 42 and 63 on 966 notes. The multiples of 23 have 23 classes, and the
three other steps generate the multiples of 21, with 21 classes.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {ι : Type*} {C : ι → SimpleGraph T}

theorem _root_.TourDirection.IsRun.inj_lt {T : Type*} {D : SimpleGraph T} {f : ℕ → T} {N : ℕ}
    (R : IsRun D f N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : f i = f j) : i = j := by
  rcases Nat.eq_zero_or_pos i with rfl | h1 <;> rcases Nat.eq_zero_or_pos j with rfl | h2
  · rfl
  · have := R.inj (by omega) le_rfl h2 hj.le (R.closed.trans h)
    omega
  · have := R.inj h1 hi.le (by omega) le_rfl (h.trans R.closed.symm)
    omega
  · exact R.inj h1 hi.le h2 hj.le h

section away

variable [Fintype T] [DecidableEq T]

omit [AddCommGroup T] in
/-- **The labels on a cycle, when they change only next to some places `F`**: one for each place of
`F` at most, and those of the places of `F`. -/
theorem count_le_of_run {D : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun D f N) {c : T → T}
    {F : Finset T} (ne : F.Nonempty)
    (same : ∀ i < N, f i ∉ F → f (i + 1) ∉ F → c (f i) = c (f (i + 1))) :
    count c ≤ F.card + (F.image c).card := by
  classical
  let P := (((Finset.range N).filter fun i => f i ∈ F).image fun i => c (f (i + 1))) ∪ F.image c
  have cP : P.card ≤ F.card + (F.image c).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) _)
    refine Finset.card_le_card_of_injOn f (fun i hi => (Finset.mem_filter.1 hi).2) ?_
    intro i hi j hj h
    exact R.inj_lt (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) h
  have inF : ∀ {t}, t ∈ F → c t ∈ P := fun h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have next : ∀ {i}, i < N → c (f i) ∈ P → c (f (i + 1)) ∈ P := fun {i} hi h => by
    by_cases h1 : f i ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_image.2
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h1⟩, rfl⟩)
    by_cases h2 : f (i + 1) ∈ F
    · exact inF h2
    rwa [← same i hi h1 h2]
  have from' : ∀ {i j}, i ≤ j → j ≤ N → c (f i) ∈ P → c (f j) ∈ P := fun {i j} hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun hj h => next (by omega) (ih (by omega) h)
  obtain ⟨w, hw⟩ := ne
  obtain ⟨i, -, hi, rfl⟩ := R.surj w
  have zero : c (f 0) ∈ P := R.closed ▸ from' hi le_rfl (inF hw)
  refine (Finset.card_le_card fun y hy => ?_).trans cP
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, -, hj, rfl⟩ := R.surj t
  exact from' (Nat.zero_le _) hj zero

omit [AddCommGroup T] in
/-- **An edge between two tours, away from some places**, if there are more than twice as many tours
as these places: without them, the cycle is in one piece for each place at most. -/
theorem exists_edge_away {D : SimpleGraph T} (conn : D.Connected)
    (deg : ∀ v, (D.neighborSet v).encard = 2) {c : T → T} (F : Finset T)
    (h : 2 * F.card < count c) (one : 1 < count c) :
    ∃ p q, D.Adj p q ∧ c p ≠ c q ∧ p ∉ F ∧ q ∉ F := by
  by_contra no
  push Not at no
  rcases F.eq_empty_or_nonempty with rfl | ne
  · have key : ∀ {u w} (_ : D.Walk u w), c u = c w := by
      intro u w W
      induction W with
      | nil => rfl
      | @cons u v w h _ ih =>
        by_contra k
        exact absurd (no u v h (fun e => k (e.trans ih)) (Finset.notMem_empty _))
          (Finset.notMem_empty _)
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 one
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨W⟩ := conn.preconnected u w
    exact xy (key W)
  · have : Nonempty T := conn.nonempty
    obtain ⟨f, N, R⟩ := exists_isRun (G := D)
      (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨inferInstance, inferInstance, ⟨le_rfl, deg⟩, conn⟩)
    have := count_le_of_run R (c := c) ne fun i hi h1 h2 => by
      by_contra k
      exact h2 (no _ _ (R.adj.2 ⟨i, hi, rfl⟩) k h1)
    have := Finset.card_image_le (s := F) (f := c)
    omega

end away

section rounds

variable [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
  (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected)

include deg conn in
/-- **Several cycles join in one gap**: those of `R`, which have not used it. -/
theorem Level.fill_gap {g : ℕ} {e : ι → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool}
    (S : State C m ∅ e σ) (L : Level m ∅ s e σ c δ) (hg : g ≤ m)
    (R : Finset ι) (many : 4 * Fintype.card ι + R.card ≤ count c + 4) (two : R.card < count c)
    (h0 : ∀ i ∈ R, e i g = none) :
    ∃ e' σ' c' δ', State C m ∅ e' σ' ∧ Level m ∅ s e' σ' c' δ' ∧ count c' + R.card = count c ∧
      (∀ i j, e' i j ≠ none ↔ e i j ≠ none ∨ i ∈ R ∧ j = g) ∧
      ∀ i j, e i j ≠ none → e' i j = e i j := by
  induction R using Finset.induction_on with
  | empty => exact ⟨e, σ, c, δ, S, L, by simp, by simp, fun _ _ _ => rfl⟩
  | insert r R hr ih =>
    obtain ⟨e₁, σ₁, c₁, δ₁, S₁, L₁, k₁, f₁, z₁⟩ :=
      ih (by rw [Finset.card_insert_of_notMem hr] at many; omega)
        (by rw [Finset.card_insert_of_notMem hr] at two; omega)
        fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    rw [Finset.card_insert_of_notMem hr] at many two
    have card : R.card + 1 ≤ Fintype.card ι := by
      rw [← Finset.card_insert_of_notMem hr]
      exact Finset.card_le_univ _
    let F := (Finset.univ.erase r).biUnion fun i => ends (e₁ i g)
    have cF : F.card ≤ (Fintype.card ι - 1) * 2 := by
      have h := Finset.card_biUnion_le_card_mul (Finset.univ.erase r) (fun i => ends (e₁ i g)) 2
        fun i _ => card_ends _
      rwa [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h
    obtain ⟨p, q, pq, ne, hp, hq⟩ := exists_edge_away (conn r) (deg r) (c := c₁) F (by omega)
      (by omega)
    have none₁ : e₁ r g = none := by
      by_contra h
      rcases (f₁ r g).1 h with h | h
      exacts [h (h0 r (Finset.mem_insert_self _ _)), hr h.1]
    obtain ⟨σ₂, δ₂, S₂, L₂⟩ := L₁.join_of S₁ hg none₁ (fun i hi p' q' h => by
      have sub : ends (e₁ i g) ⊆ F := Finset.subset_biUnion_of_mem (fun i => ends (e₁ i g))
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      have hp' : p ∉ ends (e₁ i g) := fun k => hp (sub k)
      have hq' : q ∉ ends (e₁ i g) := fun k => hq (sub k)
      simp only [ends, h, Finset.mem_insert, Finset.mem_singleton, not_or] at hp' hq'
      exact ⟨hp'.1, hp'.2, hq'.1, hq'.2⟩) pq ne
    refine ⟨_, σ₂, _, δ₂, S₂, L₂, ?_, fun i j => ?_, fun i j h => ?_⟩
    · have := count_glue ne
      rw [Finset.card_insert_of_notMem hr]
      omega
    · by_cases k : i = r ∧ j = g
      · simp [LayerStages.put, k]
      · simp only [LayerStages.put, k, ite_false, f₁, Finset.mem_insert, or_and_right, false_or]
    · have : ¬ (i = r ∧ j = g) := by
        rintro ⟨rfl, rfl⟩
        exact h (h0 i (Finset.mem_insert_self _ _))
      simp only [LayerStages.put, this, ite_false]
      exact z₁ i j h

include deg conn in
/-- **All the cycles join in each of `G` gaps**, from the gap `g` on. -/
theorem Level.rounds [Nontrivial ι] (G : ℕ) : ∀ {g : ℕ} {e : ι → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool},
    State C m ∅ e σ → Level m ∅ s e σ c δ → g + G ≤ m → (∀ i j, g ≤ j → e i j = none) →
    Fintype.card ι * G + 4 * Fintype.card ι ≤ count c + 4 →
    ∃ e' σ' c' δ', State C m ∅ e' σ' ∧ Level m ∅ s e' σ' c' δ' ∧
      count c' + Fintype.card ι * G = count c ∧
      (∀ i j, e' i j ≠ none ↔ e i j ≠ none ∨ g ≤ j ∧ j < g + G) ∧
      ∀ i j, e i j ≠ none → e' i j = e i j := by
  induction G with
  | zero =>
    exact fun {g e σ c δ} S L _ _ _ => ⟨e, σ, c, δ, S, L, by simp,
      fun i j => ⟨Or.inl, fun h => h.resolve_right (by omega)⟩, fun _ _ _ => rfl⟩
  | succ G ih =>
    intro g e σ c δ S L hg h0 many
    rw [mul_add, mul_one] at many
    have κ2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
    obtain ⟨e₁, σ₁, c₁, δ₁, S₁, L₁, k₁, f₁, z₁⟩ := L.fill_gap deg conn S (g := g) (by omega)
      Finset.univ (by rw [Finset.card_univ]; omega) (by rw [Finset.card_univ]; omega)
      fun i _ => h0 i g le_rfl
    rw [Finset.card_univ] at k₁
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := ih (g := g + 1) S₁ L₁ (by omega)
      (fun i j hj => by
        by_contra h
        rcases (f₁ i j).1 h with h | ⟨-, h⟩
        exacts [h (h0 i j (by omega)), by omega]) (by omega)
    refine ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, by rw [mul_add, mul_one]; omega, fun i j => ?_,
      fun i j h => ?_⟩
    · rw [f₂, f₁, or_assoc]
      refine or_congr_right ?_
      simp only [Finset.mem_univ, true_and]
      omega
    · have h' := z₁ i j h
      rw [z₂ i j (h' ▸ h), h']

include deg conn in
/-- **All the tours joined**, with `κ` cycles: all of them join in the `G` gaps from `g` on, then
the cycle `r` alone in the next `R` gaps. If `still` is 1, the last exchange changes nothing. -/
theorem exists_state_of_rounds [Nontrivial ι] {n g G R still : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n)
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b)
    (hs : still ≤ 1) (G1 : 1 ≤ G) (total : n + still = Fintype.card ι * G + R + 1)
    (many : Fintype.card ι * G + 4 * Fintype.card ι ≤ n + 4) (room : g + G + R ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧
      ∃ r, ∀ i j, e i j ≠ none ↔ g ≤ j ∧ j < g + G ∨ i = r ∧ g ≤ j ∧ j < g + G + R := by
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hl : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := ι) (m := m) hl fun t t' => (cls t t').1
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' := by
    intro ε h t t' e
    obtain ⟨j, rfl⟩ := (cls _ _).1 e
    clear e
    induction j with
    | zero => simp
    | succ j ih => rw [ih, succ_nsmul, ← add_assoc, h]
  have κ2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  rw [mul_add, mul_one] at total many
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  -- the first gap: the cycle `r'`, then the others
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := g) (by omega) (fun _ => rfl) pq ne
  have c₁ := count_glue ne
  have f₁ : ∀ i j, LayerStages.put (fun _ _ => none) r' g p q i j ≠ none ↔ i = r' ∧ j = g :=
    fun i j => by simp [LayerStages.put]
  obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.fill_gap deg conn S₁ (g := g) (by omega)
    (Finset.univ.erase r')
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ]; omega)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ]; omega) fun i hi => by
      by_contra h
      exact Finset.ne_of_mem_erase hi ((f₁ _ _).1 h).1
  rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ] at k₂
  have g₂ : ∀ i j, e₂ i j ≠ none ↔ j = g := fun i j => by
    rw [f₂, f₁]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ← or_and_right, em, true_and]
  obtain ⟨e₃, σ₃, c₃, δ₃, S₃, L₃, k₃, f₃, z₃⟩ := L₂.rounds deg conn G (g := g + 1) S₂ (by omega)
    (fun i j hj => by
      by_contra h
      have := (g₂ i j).1 h
      omega) (by omega)
  have g₃ : ∀ i j, e₃ i j ≠ none ↔ g ≤ j ∧ j < g + (G + 1) := fun i j => by
    rw [f₃, g₂]
    omega
  -- the others by one cycle
  obtain ⟨e₄, σ₄, c₄, δ₄, S₄, L₄, k₄, f₄, z₄⟩ := L₃.joins (conn r) (R - still) (g := g + (G + 1))
    S₃ (by omega) (fun i j hj => by
      by_contra h
      have := (g₃ i j).1 h
      omega) (by omega)
  have old : e₄ r' g = some (p, q) := by
    have h1 : LayerStages.put (fun _ _ => none) r' g p q r' g = some (p, q) := by
      simp [LayerStages.put]
    have h2 := z₂ r' g (by rw [h1]; simp)
    have h3 := z₃ r' g (by rw [h2, h1]; simp)
    rw [z₄ _ _ (by omega), h3, h2, h1]
  have one : count c₄ ≤ 1 := by omega
  obtain rfl | rfl : still = 0 ∨ still = 1 := by omega
  · refine ⟨e₄, σ₄, S₄, L₄.one one, r, fun i j => ?_⟩
    rw [f₄, g₃]
    refine or_congr_right' fun h => and_congr_right fun _ => ?_
    omega
  · obtain ⟨a, b, ab, hab⟩ := last δ₄ L₄.dir (L₄.entry old).2
    obtain ⟨σ₅, S₅, o₅⟩ := L₄.still (r := r) (g := g + (G + 1) + (R - 1)) S₄ (by omega)
      (fun i => by
        by_contra h
        rcases (f₄ _ _).1 h with h | h
        · have := (g₃ _ _).1 h
          omega
        · omega) one ab hab
    refine ⟨_, σ₅, S₅, o₅, r, fun i j => ?_⟩
    by_cases k : i = r ∧ j = g + (G + 1) + (R - 1)
    · simp only [LayerStages.put, k, and_self, ite_true]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff, true_and]
      omega
    · simp only [LayerStages.put, k, ite_false, f₄, g₃]
      refine or_congr_right' fun h => and_congr_right fun h' => ?_
      have : j ≠ g + (G + 1) + (R - 1) := fun h'' => k ⟨h', h''⟩
      omega

include deg in
/-- **The gaps that are left**, before and after those that each cycle has used, are filled two at a
time. -/
theorem State.fill_ends (size : 29 ≤ Fintype.card T) (three : Fintype.card ι ≤ 3) {k : ℕ}
    (hk : k ≤ m) {e : ι → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (h1 : One (up m s) σ) {hi : ι → ℕ} (le : ∀ i, hi i ≤ k) (even : ∀ i, Even (k - hi i))
    (he : ∀ i j, e i j ≠ none ↔ j < hi i) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ i j, e i j ≠ none ↔ j < k := by
  suffices key : ∀ R : Finset ι, ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧
      ∀ i j, e i j ≠ none ↔ if i ∈ R then j < k else j < hi i by
    obtain ⟨e, σ, S, o, f⟩ := key Finset.univ
    exact ⟨e, σ, S, o, fun i j => by simpa using f i j⟩
  intro R
  induction R using Finset.induction_on with
  | empty => exact ⟨e, σ, S, h1, by simpa using he⟩
  | insert r R hr ih =>
    obtain ⟨e₁, σ₁, S₁, o₁, f₁⟩ := ih
    obtain ⟨n, hn⟩ := even r
    have := le r
    have fr : ∀ j, e₁ r j ≠ none ↔ j < hi r := fun j => by rw [f₁, ite_eq_right hr]
    obtain ⟨e₂, σ₂, S₂, o₂, z₂, f₂, -⟩ := S₁.fill_run size three (deg r) n (g := hi r) o₁ (by omega)
      fun j h _ => by
        by_contra k
        have := (fr j).1 k
        omega
    refine ⟨e₂, σ₂, S₂, o₂, fun i j => ?_⟩
    by_cases k : i = r
    · subst k
      rw [f₂, fr, ite_eq_left (Finset.mem_insert_self _ _)]
      omega
    · rw [z₂ i k, f₁]
      simp only [Finset.mem_insert, k, false_or]

end rounds

/-- `n` tours, `k` gaps and three cycles: how many gaps have three joins, and how many have one. -/
theorem exists_rounds {n k : ℕ} (n14 : 14 ≤ n) (room : n + 24 ≤ 3 * k) :
    ∃ G R still, still ≤ 1 ∧ 1 ≤ G ∧ n + still = 3 * G + R + 1 ∧ 3 * G + 4 * 3 ≤ n + 4 ∧
      G + R ≤ k ∧ Even (k - G) ∧ Even (k - (G + R)) := by
  have even : ∀ {a}, a % 2 = 0 → Even a := fun h => Nat.even_iff.2 h
  obtain ⟨still, h1, h2⟩ : ∃ still, still ≤ 1 ∧ (n + still + k) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (n + k) with h | h
    exacts [⟨1, le_rfl, by omega⟩, ⟨0, by omega, by omega⟩]
  obtain h | h | h : (n + still) % 3 = 0 ∨ (n + still) % 3 = 2 ∨ (n + still) % 3 = 1 := by omega
  · exact ⟨(n + still - 9) / 3, 8, still, h1, by omega, by omega, by omega, by omega,
      even (by omega), even (by omega)⟩
  · exact ⟨(n + still - 11) / 3, 10, still, h1, by omega, by omega, by omega, by omega,
      even (by omega), even (by omega)⟩
  · exact ⟨(n + still - 13) / 3, 12, still, h1, by omega, by omega, by omega, by omega,
      even (by omega), even (by omega)⟩

/-- **Three joins in a gap**: a step `a` with `n` tours, 14 or more, and six steps `L` that generate
a subgroup with `M` classes, where `n + 27 ≤ 3 M`. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_shared_gaps {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (size : 29 ≤ Nat.card H)
    (n14 : 14 ≤ (AddSubgroup.zmultiples a).index)
    (room : (AddSubgroup.zmultiples a).index + 27 ≤ 3 * H.index)
    (par : Odd (AddSubgroup.zmultiples a).index ∨ Odd H.index ∧ ∃ x, x + x ∈ L)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  have size' := size
  rw [Nat.card_eq_fintype_card] at size'
  obtain ⟨k, hk⟩ : ∃ k, H.index = k + 1 := ⟨H.index - 1, by omega⟩
  obtain ⟨G, R, still, h1, h2, h3, h4, h5, h6, h7⟩ := exists_rounds (k := k) n14 (by omega)
  refine isHamiltonDecomposableInto_of_layers_tours_gaps h0 hH hg (k := k) (Or.inr (by omega))
    (by omega) hk.ge (by simp [hk]) (Or.inl hk) (fun s hs index C deg conn _ edge m hm => ?_) three
  have free : ∀ ε : H → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b := by
    intro ε hε
    by_contra no
    push Not at no
    refine not_forall_flip hH (fun h => ?_) (par.imp_left fun h => index ▸ h) hε fun d hd t => ?_
    · rw [h, AddSubgroup.card_bot] at size
      omega
    · obtain ⟨r, h⟩ := edge d hd t
      exact Bool.eq_not.2 (no r _ _ h).symm
  obtain ⟨e, σ, S, o, r, f⟩ := exists_state_of_rounds deg conn (m := m) (g := 0) (G := G) (R := R)
    index free h1 h2 (by simpa using h3) (by simpa using h4) (by omega)
  refine S.fill_ends deg size' (by simp) hm o (hi := fun i => if i = r then G + R else G)
    (fun i => ?_) (fun i => ?_) fun i j => ?_
  · split_ifs <;> omega
  · split_ifs
    exacts [h7, h6]
  · rw [f]
    split_ifs with h
    · simp only [h, true_and]
      omega
    · simp only [h, false_and, or_false]
      omega

end LayerStages
