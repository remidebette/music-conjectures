module

public import MusicConjectures.Paths.ZigzagTours

/-!
# Five, seven or nine tours, an even number of layers

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. If `n` is odd
and `M` even, each cycle has an odd number of gaps between layers, and one exchange of each cycle is
made first, all three in the last gap (`ZigzagTours.lean`). They need places that do not touch.
There, these are found by counting the tours, which takes 11 of them. Here the edges are counted.

Two places on one tour differ by a multiple of `a`. If at most one step `x` and its opposite are
among these multiples, most edges of a cycle join two tours. The three exchanges take six places,
in at most six tours, and an edge away from the first four places is left as soon as the layers have
more than 40 elements (`exists_edge_of_count`).

* If no step is a multiple of `a`, the three exchanges are joins. The zigzag makes the others, and
  an exchange that changes nothing.
* If `x` is one, the cycle with the most edges `x` makes the zigzag. The two others join in the last
  gap. Once there is one tour, the first cycle makes an exchange there too, at an edge `x` away from
  these: it changes nothing, since both ends are on the same tour at the start.

* **`isHamiltonDecomposableInto_of_fewToursEvenLayers_group`**: a step `a` with `n` tours, `n` odd,
  5 or more; six steps that generate a subgroup of `h` elements with `M` classes, `M` even, 4 or
  more, and split it into three Hamilton cycles. At most one of the six and its opposite are
  multiples of `a`. If `h > 40` and `h ≥ 6 n - 1`, the graph of all eight splits into four
  Hamilton cycles.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {m : ℕ}

/-! ### Edges by counting -/

section counting

variable [Fintype T] [DecidableEq T]

open Classical in
/-- The edges of `D` whose ends have the same label, each counted in its two directions. -/
noncomputable def inside (D : SimpleGraph T) (l : T → T) : Finset (T × T) :=
  Finset.univ.filter fun z => D.Adj z.1 z.2 ∧ l z.1 = l z.2

theorem mem_inside {D : SimpleGraph T} {l : T → T} {z : T × T} :
    z ∈ inside D l ↔ D.Adj z.1 z.2 ∧ l z.1 = l z.2 := by simp [inside]

open Classical in
/-- The edges from the places of `P`: two for each. -/
theorem card_from {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2) (P : Finset T) :
    (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ P).card = 2 * P.card := by
  have : (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ P) =
      (P.sigma fun v => Finset.univ.filter fun w => D.Adj v w).map
        ⟨fun z => (z.1, z.2), fun z z' h => by
          obtain ⟨a, b⟩ := z
          obtain ⟨a', b'⟩ := z'
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Sigma.exists]
    constructor
    · exact fun h => ⟨a, b, ⟨h.2, h.1⟩, rfl⟩
    · rintro ⟨_, _, h, e⟩
      cases e
      exact ⟨h.2, h.1⟩
  rw [this, Finset.card_map, Finset.card_sigma, Finset.sum_const_nat (m := 2), mul_comm]
  intro v _
  have h := deg v
  rw [show D.neighborSet v = ((Finset.univ.filter fun w => D.Adj v w : Finset T) : Set T) by
    ext w; simp, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- The edges to the places of `P`: two for each. -/
theorem card_to {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2) (P : Finset T) :
    letI := Classical.decRel D.Adj
    (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.2 ∈ P).card = 2 * P.card := by
  classical
  rw [← card_from deg P]
  refine Finset.card_bij (fun z _ => (z.2, z.1)) (fun z hz => ?_) (fun z _ z' _ h => ?_)
    fun z hz => ⟨(z.2, z.1), ?_, rfl⟩
  · simpa [D.adj_comm] using hz
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · simpa [D.adj_comm] using hz

/-- **An edge between two labels `c`, away from the places `F`.** Two places with the same label `c`
have the same label `l`, or the first is in `N`. -/
theorem exists_edge_of_count {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2)
    {c l : T → T} (F N : Finset T) (same : ∀ t t', c t = c t' → l t = l t' ∨ t ∈ N)
    (size : 2 * N.card + 4 * F.card + (inside D l).card < 2 * Fintype.card T) :
    ∃ p q, D.Adj p q ∧ c p ≠ c q ∧ p ∉ F ∧ q ∉ F := by
  classical
  by_contra no
  push Not at no
  have h1 := card_from deg Finset.univ
  have h2 := card_from deg N
  have h3 := card_from deg F
  have h4 := card_to deg F
  have sub : (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ Finset.univ) ⊆
      (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ N) ∪
        ((Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ F) ∪
          ((Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.2 ∈ F) ∪ inside D l)) := by
    rintro ⟨p, q⟩ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union,
      mem_inside] at hz ⊢
    by_cases hp : p ∈ F
    · tauto
    by_cases hq : q ∈ F
    · tauto
    by_cases k : c p = c q
    · have := same _ _ k
      tauto
    · exact absurd (no p q hz k hp) hq
  have := Finset.card_le_card sub
  have u1 := Finset.card_union_le (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ N)
    ((Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ F) ∪
      ((Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.2 ∈ F) ∪ inside D l))
  have u2 := Finset.card_union_le (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ F)
    ((Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.2 ∈ F) ∪ inside D l)
  have u3 := Finset.card_union_le (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.2 ∈ F)
    (inside D l)
  rw [Finset.card_univ] at h1
  omega

/-- **An edge inside a label, away from the places `F`.** -/
theorem exists_inside_of_count {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2)
    {l : T → T} (F : Finset T) (size : 4 * F.card < (inside D l).card) :
    ∃ p q, D.Adj p q ∧ l p = l q ∧ p ∉ F ∧ q ∉ F := by
  classical
  by_contra no
  push Not at no
  have h3 := card_from deg F
  have h4 := card_to deg F
  have sub : inside D l ⊆ (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.1 ∈ F) ∪
      (Finset.univ.filter fun z : T × T => D.Adj z.1 z.2 ∧ z.2 ∈ F) := by
    rintro ⟨p, q⟩ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_inside] at hz ⊢
    by_cases hp : p ∈ F
    · tauto
    · exact Or.inr ⟨hz.1, no p q hz.1 hz.2 hp⟩
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

omit [Fintype T] in
/-- Glued labels: two places with the same label had the same one before, or the first has one of
the two that are glued. -/
theorem glue_eq {c : T → T} {p q t t' : T} (h : glue c p q t = glue c p q t') :
    c t = c t' ∨ c t = c p ∨ c t = c q := by
  unfold glue at h
  split_ifs at h with h1 h2 h2
  all_goals tauto

end counting

/-! ### Two joins in the last gap -/

section layers

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- The edges of the step `x`, shared out among three cycles that hold all of them, are twice as
many as the places, when each is counted in its two directions. -/
theorem sum_inside {l : T → T} (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {x : T}
    (hx : x + x ≠ 0) (lx : ∀ v, l v = l (v + x)) (all : ∀ v, ∃ r, (C r).Adj v (v + x))
    (only : ∀ r u v, (C r).Adj u v → l u = l v → v = u + x ∨ v = u - x) :
    ∑ r, (inside (C r) l).card = 2 * Fintype.card T := by
  classical
  rw [← Finset.card_biUnion fun r _ r' _ ne => Finset.disjoint_left.2 fun z h h' =>
    (hd r r' ne).le_bot (⟨(mem_inside.1 h).1, (mem_inside.1 h').1⟩ :
      (C r ⊓ C r').Adj z.1 z.2)]
  have e : (Finset.univ.biUnion fun r => inside (C r) l) =
      (Finset.univ.image fun v => (v, v + x)) ∪ Finset.univ.image fun v => (v, v - x) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_inside, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq, exists_eq_left]
    constructor
    · rintro ⟨r, h1, h2⟩
      exact (only r u v h1 h2).imp Eq.symm Eq.symm
    · rintro (rfl | rfl)
      · obtain ⟨r, h⟩ := all u
        exact ⟨r, h, lx u⟩
      · obtain ⟨r, h⟩ := all (u - x)
        have h2 := lx (u - x)
        rw [sub_add_cancel] at h h2
        exact ⟨r, h.symm, h2.symm⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fun _ _ h =>
    (Prod.mk.inj h).1, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1,
    Finset.card_univ, two_mul]
  refine Finset.disjoint_left.2 fun z h h' => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨v, -, h'⟩ := Finset.mem_image.1 h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  rw [sub_eq_add_neg] at h'
  exact hx (by rw [← neg_eq_iff_add_eq_zero]; exact add_left_cancel h')

/-- The places with the label of `t`. -/
def tourOf (l : T → T) (t : T) : Finset T := Finset.univ.filter fun t' => l t' = l t

omit [AddCommGroup T] in
theorem mem_tourOf {l : T → T} {t t' : T} : t' ∈ tourOf l t ↔ l t' = l t := by simp [tourOf]

theorem card_tourOf {l : T → T} (cls : ∀ t t', l t = l t' ↔ ∃ k : ℕ, t' = t + k • s) (t : T) :
    (tourOf l t).card ≤ addOrderOf s := by
  refine (Finset.card_le_card (t := (Finset.range (addOrderOf s)).image fun k => t + k • s)
    fun t' h => ?_).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  obtain ⟨k, rfl⟩ := (cls t t').1 (mem_tourOf.1 h).symm
  exact Finset.mem_image.2 ⟨k % addOrderOf s, Finset.mem_range.2
    (Nat.mod_lt _ (addOrderOf_pos s)), by rw [mod_addOrderOf_nsmul]⟩

variable {l : T → T}

omit [AddCommGroup T] in
/-- Places with the same label after two joins. -/
theorem glue_twice {p q a b t t' : T}
    (h : glue (glue l p q) a b t = glue (glue l p q) a b t') :
    l t = l t' ∨ t ∈ (tourOf l p ∪ tourOf l q) ∪ (tourOf l a ∪ tourOf l b) := by
  simp only [Finset.mem_union, mem_tourOf]
  rcases glue_eq h with h | h | h <;> rcases glue_eq h with h | h | h <;> tauto

/-- **Two joins in the gap `g`**: one at the edge `p q` of the cycle `r'`, one of the cycle `r₂` at
another place. -/
theorem Level.two_joins {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {δ : T → Bool}
    (S : State C m ∅ e σ) (L : Level m ∅ s e σ l δ) {g : ℕ} (hg : g ≤ m)
    (h0 : ∀ i, e i g = none) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (cls : ∀ t t', l t = l t' ↔ ∃ k : ℕ, t' = t + k • s) {r' r₂ : Fin 3} (ne : r₂ ≠ r') {p q : T}
    (pq : (C r').Adj p q) (npq : l p ≠ l q)
    (size : 4 * addOrderOf s + 8 + (inside (C r₂) l).card < 2 * Fintype.card T) :
    ∃ a b σ₂ δ₂, (C r₂).Adj a b ∧
      State C m ∅ (LayerStages.put (LayerStages.put e r' g p q) r₂ g a b) σ₂ ∧
      Level m ∅ s (LayerStages.put (LayerStages.put e r' g p q) r₂ g a b) σ₂
        (glue (glue l p q) a b) δ₂ ∧ count (glue (glue l p q) a b) + 2 = count l := by
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L.join S hg h0 pq npq
  have cN : (tourOf l p ∪ tourOf l q).card ≤ 2 * addOrderOf s :=
    (Finset.card_union_le _ _).trans (by
      have := card_tourOf cls p
      have := card_tourOf cls q
      omega)
  have cF := Finset.card_le_two (a := p) (b := q)
  obtain ⟨a, b, ab, nab, ha, hb⟩ := exists_edge_of_count (deg r₂) (c := glue l p q) (l := l) {p, q}
    (tourOf l p ∪ tourOf l q) (fun t t' h => by
      simp only [Finset.mem_union, mem_tourOf]
      exact glue_eq h) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  obtain ⟨σ₂, δ₂, S₂, L₂⟩ := L₁.join_of S₁ hg (r := r₂) (by simp [LayerStages.put, ne, h0])
    (fun i _ p' q' h => by
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨ha.1, ha.2, hb.1, hb.2⟩
      · rw [h0] at h; cases h) ab nab
  have := count_glue npq
  have := count_glue nab
  exact ⟨a, b, σ₂, δ₂, ab, S₂, L₂, by omega⟩

/-! ### All together -/

/-- **Five tours or more, an odd number, and an even number of layers.** See the head of the
file. -/
theorem isHamiltonDecomposableInto_of_fewToursEvenLayers {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (oddn : Odd n) (n5 : 5 ≤ n) (oddm : Odd m)
    (m3 : 3 ≤ m) (size : 6 * n ≤ Fintype.card T + 1) (size' : 40 < Fintype.card T)
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b)
    (near : (∀ r u v, (C r).Adj u v → v - u ∉ AddSubgroup.zmultiples s) ∨
      ∃ x ∈ AddSubgroup.zmultiples s, x + x ≠ 0 ∧ (∀ v, ∃ r, (C r).Adj v (v + x)) ∧
        ∀ r u v, (C r).Adj u v → v - u ∈ AddSubgroup.zmultiples s → v = u + x ∨ v = u - x) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  classical
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r => (ham r).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r => (ham r).2.2.2
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have mem : ∀ {u v}, l u = l v ↔ v - u ∈ AddSubgroup.zmultiples s := fun {u v} => by
    rw [cls, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    exact exists_congr fun k => by rw [eq_sub_iff_add_eq, eq_comm, add_comm]
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := m) hs fun t t' => (cls t t').1
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' :=
    fun ε h t t' => eq_of_label cls h
  have order : 5 * addOrderOf s ≤ Fintype.card T := by
    have h := (AddSubgroup.zmultiples s).index_mul_card
    rw [index, Nat.card_zmultiples, Nat.card_eq_fintype_card] at h
    rw [← h]
    exact Nat.mul_le_mul_right _ n5
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  have third : ∀ r r' : Fin 3, r' ≠ r → ∃ r₂, r₂ ≠ r ∧ r₂ ≠ r' ∧ ∀ i, i = r ∨ i = r' ∨ i = r₂ := by
    decide
  obtain ⟨k, hk⟩ := oddn
  obtain ⟨j, hj⟩ := oddm
  rcases near with apart | ⟨x, xs, x2, all, only⟩
  · -- three joins in the last gap
    have none₀ : ∀ r, (inside (C r) l).card = 0 := fun r => Finset.card_eq_zero.2
      (Finset.eq_empty_of_forall_notMem fun z h =>
        apart r _ _ (mem_inside.1 h).1 (mem.1 (mem_inside.1 h).2))
    obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
    obtain ⟨r₂, h2, h2', cover⟩ := third r r' rr'
    obtain ⟨a, b, σ₂, δ₂, ab, S₂, L₂, c₂⟩ := L₀.two_joins S₀ (g := m - 1) (by omega)
      (fun _ => rfl) deg cls h2' pq ne (by rw [none₀]; omega)
    have e₂ : ∀ i p' q', LayerStages.put (LayerStages.put (fun _ _ => none) r' (m - 1) p q) r₂
        (m - 1) a b i (m - 1) = some (p', q') → p' ∈ ({p, q, a, b} : Finset T) ∧
          q' ∈ ({p, q, a, b} : Finset T) := fun i p' q' h => by
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · simp
      · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · cases h
    obtain ⟨u, w, uw, nuw, hu, hw⟩ := exists_edge_of_count (deg r)
      (c := glue (glue l p q) a b) (l := l) {p, q, a, b}
      ((tourOf l p ∪ tourOf l q) ∪ (tourOf l a ∪ tourOf l b)) (fun t t' => glue_twice) (by
        have h1 := card_tourOf cls p
        have h2 := card_tourOf cls q
        have h3 := card_tourOf cls a
        have h4 := card_tourOf cls b
        have h5 := Finset.card_union_le (tourOf l p ∪ tourOf l q) (tourOf l a ∪ tourOf l b)
        have h6 := Finset.card_union_le (tourOf l p) (tourOf l q)
        have h7 := Finset.card_union_le (tourOf l a) (tourOf l b)
        have h8 := Finset.card_le_four (a := p) (b := q) (c := a) (d := b)
        rw [none₀]
        omega)
    obtain ⟨σ₃, δ₃, S₃, L₃⟩ := L₂.join_of S₂ (g := m - 1) (by omega) (r := r)
      (by simp [LayerStages.put, rr'.symm, h2.symm]) (fun i _ p' q' h => by
        obtain ⟨h1, h2⟩ := e₂ i p' q' h
        exact ⟨fun h => hu (h ▸ h1), fun h => hu (h ▸ h2), fun h => hw (h ▸ h1),
          fun h => hw (h ▸ h2)⟩) uw nuw
    have c₃ := count_glue nuw
    refine isHamiltonDecomposableInto_of_zigzag hC hd S₃ L₃ (hi := fun _ => m - 1)
      (fun _ => ⟨j, by omega⟩) (fun _ => by omega) (fun _ => by omega) (fun i g => ?_)
      (k := k - 1) (by omega) (by omega) (by omega) (r := r)
      (Or.inr ⟨by omega, fun ε h1 h3 => last ε h1 (h3 r' (m - 1) p q ?_)⟩)
    · rw [put_ne_none, put_ne_none, put_ne_none]
      have := cover i
      simp only [ne_eq, not_true_eq_false, or_false, ← or_and_right]
      rw [and_iff_right (by tauto)]
      omega
    · simp [LayerStages.put, rr', h2'.symm]
  · -- two joins in the last gap, and an edge `x` of the third cycle at the end
    have sum := sum_inside (l := l) hd x2 (fun v => mem.2 (by rwa [add_sub_cancel_left])) all
      fun r u v h1 h2 => only r u v h1 (mem.1 h2)
    rw [Fin.sum_univ_three] at sum
    obtain ⟨r, r', rr', r₂, h2, h2', cover, most, half⟩ : ∃ r r' : Fin 3, r' ≠ r ∧ ∃ r₂, r₂ ≠ r ∧
        r₂ ≠ r' ∧ (∀ i, i = r ∨ i = r' ∨ i = r₂) ∧
          2 * Fintype.card T ≤ 3 * (inside (C r) l).card ∧
          (inside (C r₂) l).card ≤ Fintype.card T := by
      rcases (by omega : 2 * Fintype.card T ≤ 3 * (inside (C 0) l).card ∨
        2 * Fintype.card T ≤ 3 * (inside (C 1) l).card ∨
        2 * Fintype.card T ≤ 3 * (inside (C 2) l).card) with h | h | h
      · rcases Nat.le_total (inside (C 1) l).card (inside (C 2) l).card with h' | h'
        · exact ⟨0, 2, by decide, 1, by decide, by decide, by decide, h, by omega⟩
        · exact ⟨0, 1, by decide, 2, by decide, by decide, by decide, h, by omega⟩
      · rcases Nat.le_total (inside (C 0) l).card (inside (C 2) l).card with h' | h'
        · exact ⟨1, 2, by decide, 0, by decide, by decide, by decide, h, by omega⟩
        · exact ⟨1, 0, by decide, 2, by decide, by decide, by decide, h, by omega⟩
      · rcases Nat.le_total (inside (C 0) l).card (inside (C 1) l).card with h' | h'
        · exact ⟨2, 1, by decide, 0, by decide, by decide, by decide, h, by omega⟩
        · exact ⟨2, 0, by decide, 1, by decide, by decide, by decide, h, by omega⟩
    obtain ⟨p, q, pq, hp, hq⟩ := Four.exists_out (P := fun t => l t = l v)
      ((conn r').preconnected v w) rfl two.symm
    have ne : l p ≠ l q := fun k => hq (k.symm.trans hp)
    obtain ⟨a, b, σ₂, δ₂, ab, S₂, L₂, c₂⟩ := L₀.two_joins S₀ (g := m - 1) (by omega)
      (fun _ => rfl) deg cls h2' pq ne (by omega)
    obtain ⟨y, z, yz, eq, hy, hz⟩ := exists_inside_of_count (deg r) (l := l) {p, q, a, b} (by
      have h8 := Finset.card_le_four (a := p) (b := q) (c := a) (d := b)
      omega)
    obtain ⟨f, N, R⟩ := exists_isRun (hC r)
    have none₂ : ∀ i g, LayerStages.put (LayerStages.put (fun _ _ => none) r' (m - 1) p q) r₂
        (m - 1) a b i g ≠ none ↔ (i = r₂ ∨ i = r') ∧ g = m - 1 := fun i g => by
      rw [put_ne_none, put_ne_none]
      simp only [ne_eq, not_true_eq_false, or_false, ← or_and_right]
    refine isHamiltonDecomposableInto_of_zigzag_late hC hd S₂ L₂ (r := r)
      (lo := fun i => if i = r then 2 else 0) (hi := fun _ => m - 1) (fun i => ?_)
      (fun _ => ⟨j, by omega⟩) (fun i => ?_) (by simp) (fun _ => by omega) (g₀ := m - 1)
      (by omega) (by omega) ?_ (fun i g => ?_) (k := k - 1) (by omega)
      (Or.inl ⟨by omega, by omega⟩) R (ok := fun _ => true) (fun t _ _ i g p' q' hg h => ?_)
      (count_le_one.2 fun t t' => ?_) (by omega) fun ε h1 h3 => ⟨y, z, yz, same ε h1 _ _ eq, ?_⟩
    · split_ifs <;> decide
    · split_ifs <;> omega
    · by_contra h
      rcases ((none₂ _ _).1 h).1 with h | h
      exacts [h2 h.symm, rr' h.symm]
    · rw [none₂]
      have := cover i
      by_cases h : i = r
      · subst h
        simp only [ite_true, true_implies, true_and, h2.symm, rr'.symm, or_self, false_and,
          false_or]
        omega
      · rw [and_iff_right (by tauto)]
        simp only [h, false_and, or_false, ite_false, false_implies, and_true, Nat.not_lt_zero,
          false_or]
        omega
    · have := ((none₂ i g).1 (by rw [h]; simp)).2
      omega
    · obtain ⟨i, -, hi, rfl⟩ := R.surj t
      obtain ⟨j, -, hj, rfl⟩ := R.surj t'
      rw [tree_start hi fun _ _ => rfl, tree_start hj fun _ _ => rfl]
    · intro i p' q' h
      obtain ⟨h1, h2⟩ : p' ∈ ({p, q, a, b} : Finset T) ∧ q' ∈ ({p, q, a, b} : Finset T) := by
        rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
          · simp
          · cases h
      exact ⟨fun h => hy (h ▸ h1), fun h => hy (h ▸ h2), fun h => hz (h ▸ h1),
        fun h => hz (h ▸ h2)⟩

end layers

/-- **From the layers to the group**: a step `a` with `n` tours, and six steps `L` that generate a
subgroup of `h` elements with `M` classes, and split it into three Hamilton cycles. See the head of
the file. -/
theorem isHamiltonDecomposableInto_of_fewToursEvenLayers_group {A : Type u} [AddCommGroup A]
    [Finite A] {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤)
    (oddn : Odd (AddSubgroup.zmultiples a).index) (n5 : 5 ≤ (AddSubgroup.zmultiples a).index)
    (evenM : Even H.index) (M4 : 4 ≤ H.index)
    (size : 6 * (AddSubgroup.zmultiples a).index ≤ Nat.card H + 1) (size' : 40 < Nat.card H)
    (own : ∀ x ∈ L, x + x ≠ 0)
    (one : ∀ x ∈ L, ∀ y ∈ L, x ∈ AddSubgroup.zmultiples a → y ∈ AddSubgroup.zmultiples a →
      y = x ∨ y = -x)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  refine isHamiltonDecomposableInto_of_layers_group h0 hH hg (by omega) three
    fun m s C hm sa index h1 h2 h3 => ?_
  rw [Nat.card_eq_fintype_card] at size size'
  rw [hm] at evenM M4
  have zero : (0 : H) ∉ {t : H | (t : A) ∈ L} := by simpa using h0
  have up : ∀ {t : H}, t ∈ AddSubgroup.zmultiples s → (t : A) ∈ AddSubgroup.zmultiples a :=
    fun {t} h => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      exact zsmul_mem sa k
  have adj : ∀ {r u v}, (C r).Adj u v → ((u - v : H) : A) ∈ L ∨ ((v - u : H) : A) ∈ L :=
    fun {r u v} h => by
      have h : (⨆ r, C r).Adj u v := iSup_adj.2 ⟨r, h⟩
      rw [h3, ColourSwitch.circulantGraph_adj' zero] at h
      exact h
  refine isHamiltonDecomposableInto_of_fewToursEvenLayers h1 h2 index oddn n5
    (odd_even_succ.2.1 evenM) (by omega) size size'
    (exists_adj_same h0 hH (by rw [Nat.card_eq_fintype_card]; omega) h3
      (Or.inl (index ▸ oddn))) ?_
  by_cases h : ∃ x : H, (x : A) ∈ L ∧ x ∈ AddSubgroup.zmultiples s
  · obtain ⟨x, xL, xs⟩ := h
    refine Or.inr ⟨x, xs, fun h => own x xL (by exact_mod_cast congrArg Subtype.val h),
      fun v => ?_, fun r u v h hs => ?_⟩
    · have : (⨆ r, C r).Adj v (v + x) := by
        rw [h3, ColourSwitch.circulantGraph_adj' zero]
        exact Or.inr (by simpa using xL)
      exact iSup_adj.1 this
    · rcases adj h with h | h
      · rcases one x xL _ h (up xs) (up (by rw [← neg_sub]; exact neg_mem hs)) with e | e
        · right
          have e : u - v = x := Subtype.ext e
          rw [← e]; abel
        · left
          have e : u - v = -x := Subtype.ext e
          rw [← neg_eq_iff_eq_neg] at e
          rw [← e]; abel
      · rcases one x xL _ h (up xs) (up hs) with e | e
        · left
          have e : v - u = x := Subtype.ext e
          rw [← e]; abel
        · right
          have e : v - u = -x := Subtype.ext e
          rw [sub_eq_add_neg, ← e]; abel
  · refine Or.inl fun r u v hu hs => h ?_
    rcases adj hu with h | h
    · exact ⟨u - v, h, by rw [← neg_sub]; exact neg_mem hs⟩
    · exact ⟨v - u, h, hs⟩

end LayerStages
