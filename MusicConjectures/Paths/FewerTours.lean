module

public import MusicConjectures.Paths.OneJoins

/-!
# Fewer tours than layers

A step `a`, and six steps that generate a subgroup `H`. The classes of `H` are `M` layers with three
Hamilton cycles each; the steps `a` go up and make `n` *tours* through all the layers. Exchanges of
an edge of a layer with two steps up make one tour of them. Each of the three cycles must take part
in each of the `M - 1` gaps between layers.

* A cycle fills two gaps in a row whatever the tours are, once there is one tour
  (`Strands.one_or_one`). So what counts is the parity of the number of gaps used before.
* To join `n` tours takes `n - 1` exchanges. Any cycle can do any of them, being connected.
* An exchange at an edge whose two ends are passed *in the same direction* changes nothing
  (`Strands.Inv.of_same`). It corrects the parity.

A tour that is joined to another is turned round. So the directions at the end colour the places
with two colours, and the colour depends on the class of the place modulo the tours only. A cycle
has no edge passed twice in the same direction only if this is a proper colouring of it. If the
three cycles have no common colouring of this kind, the first exchange can be chosen so that one
cycle has such an edge at the end, whatever the other exchanges are (`exists_first_edge`).

* **`isHamiltonDecomposableInto_of_fewer_tours`**: the graph splits into four Hamilton cycles in
  two cases, if `H` has 29 elements or more. `n ≥ 3` is odd, `M` is even and `n + 3 ≤ M`. Or `n ≥ 4`
  is even, `M` is odd, `n < M`, and one of the six steps is twice an element of the group.

`OneJoins.lean` has the case where both are odd. The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T}

section cycles

variable {ι : Type*} {C : ι → SimpleGraph T}

/-! ### Filling two gaps at a time -/

/-- **Two gaps in a row filled**, for one of at most three cycles. The other cycles may be anywhere.
The place between the two edges is not in `E`, which holds the ends of the edges of the same cycle
in the gaps next to the two. -/
theorem State.fill_next [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (size : 29 ≤ Fintype.card T) (three : Fintype.card ι ≤ 3) {r : ι}
    (deg : ∀ v, ((C r).neighborSet v).encard = 2) {g : ℕ} {e : ι → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (h1 : One (up m s) σ) (hg : g + 1 < m) (h0 : e r g = none) (h0' : e r (g + 1) = none)
    {E : Finset T} (cE : E.card ≤ 4)
    (hE : ∀ j, j = g + 2 ∨ g = j + 1 → ends (e r j) ⊆ E) :
    ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧ (∀ i, i ≠ r → e' i = e i) ∧
      (∀ j, e' r j ≠ none ↔ e r j ≠ none ∨ j = g ∨ j = g + 1) ∧
      (∀ p q, e' r g = some (p, q) → q ∉ E) ∧ ∀ i j, e i j ≠ none → e' i j = e i j := by
  -- the edges of the other cycles in the two gaps
  let F := (Finset.univ.erase r).biUnion fun i => ends (e i g) ∪ ends (e i (g + 1))
  have cF : F.card ≤ 8 := by
    have h := Finset.card_biUnion_le_card_mul (Finset.univ.erase r)
      (fun i => ends (e i g) ∪ ends (e i (g + 1))) 4 fun i _ =>
        (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h
    exact h.trans (by omega)
  obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc, bE, -⟩ := exists_three deg F E (by omega)
  have mem : ∀ {i j p q}, i ≠ r → j = g ∨ j = g + 1 → e i j = some (p, q) → p ∈ F ∧ q ∈ F := by
    intro i j p q hi hj h
    constructor <;> refine Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩, ?_⟩
    all_goals rcases hj with rfl | rfl <;> simp [ends, h]
  obtain ⟨u, w, huw, σ', S', h1'⟩ := S.pair_at h1 hg h0 h0' hab hbc hac
    (fun x hx j hj i hi p q h => by
      have := mem hi hj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor <;> rintro rfl <;> rcases hx with rfl | rfl | rfl <;> tauto)
    (fun j p q hj h => by
      have hb : b ≠ p ∧ b ≠ q := by
        have : b ∉ ends (e r j) := fun k => bE (hE j hj k)
        simpa [ends, h] using this
      constructor <;> intro k <;> rcases Sym2.eq_iff.1 k with ⟨k, k'⟩ | ⟨k, k'⟩ <;> tauto)
    (by simp)
  refine ⟨_, σ', S', h1', fun i hi => ?_, fun j => ?_, fun p q h => ?_, fun i j h => ?_⟩
  · funext j
    simp [LayerStages.put, hi]
  · by_cases k : j = g + 1
    · simp [LayerStages.put, k]
    · by_cases k' : j = g
      · simp [LayerStages.put, k']
      · simp [LayerStages.put, k, k']
  · have h : u = p ∧ b = q := by simpa [LayerStages.put] using h
    exact h.2 ▸ bE
  · have k : ¬ (i = r ∧ j = g + 1) := by rintro ⟨rfl, rfl⟩; exact h h0'
    have k' : ¬ (i = r ∧ j = g) := by rintro ⟨rfl, rfl⟩; exact h h0
    simp only [LayerStages.put, k, k', ite_false]

/-- **Gaps filled two at a time**: the cycle `r` is free in the `2 * n` gaps from `g` on. The other
cycles may be anywhere. -/
theorem State.fill_run [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (size : 29 ≤ Fintype.card T) (three : Fintype.card ι ≤ 3) {r : ι}
    (deg : ∀ v, ((C r).neighborSet v).encard = 2) (n : ℕ) :
    ∀ {g : ℕ} {e : ι → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}, State C m ∅ e σ →
      One (up m s) σ → g + 2 * n ≤ m → (∀ j, g ≤ j → j < g + 2 * n → e r j = none) →
      ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧ (∀ i, i ≠ r → e' i = e i) ∧
        (∀ j, e' r j ≠ none ↔ e r j ≠ none ∨ g ≤ j ∧ j < g + 2 * n) ∧
          ∀ i j, e i j ≠ none → e' i j = e i j := by
  induction n with
  | zero => exact fun {g e σ} S h1 _ _ => ⟨e, σ, S, h1, fun _ _ => rfl,
      fun j => ⟨Or.inl, fun h => h.resolve_right (by omega)⟩, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro g e σ S h1 hg h0
    let E := (if g = 0 then ∅ else ends (e r (g - 1))) ∪ ends (e r (g + 2))
    obtain ⟨e₁, σ₁, S₁, o₁, z₁, f₁, -, y₁⟩ := S.fill_next size three deg h1 (g := g) (by omega)
      (h0 _ le_rfl (by omega)) (h0 _ (by omega) (by omega)) (E := E)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (by
        by_cases k : g = 0
        · simp [k]
        · simpa [k] using card_ends _) (card_ends _))) (by
        rintro j (rfl | rfl)
        · exact Finset.subset_union_right
        · exact fun x hx => Finset.mem_union_left _ (by simpa using hx))
    obtain ⟨e₂, σ₂, S₂, o₂, z₂, f₂, y₂⟩ := ih (g := g + 2) S₁ o₁ (by omega) (fun j j1 j2 => by
      by_contra k
      rcases (f₁ j).1 k with k | k | k
      · exact k (h0 j (by omega) (by omega))
      all_goals omega)
    refine ⟨e₂, σ₂, S₂, o₂, fun i hi => by rw [z₂ i hi, z₁ i hi], fun j => ?_,
      fun i j h => by rw [y₂ i j (by rwa [y₁ i j h]), y₁ i j h]⟩
    rw [f₂, f₁]
    constructor
    · rintro ((k | k | k) | k)
      · exact Or.inl k
      all_goals exact Or.inr (by omega)
    · rintro (k | k)
      · exact Or.inl (Or.inl k)
      · by_cases j = g ∨ j = g + 1
        · tauto
        · exact Or.inr (by omega)

/-! ### Joins, with the directions of the tours -/

section joins

variable [DecidableEq ι] [Fintype T] [DecidableEq T] {r : ι} {g : ℕ} {e : ι → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool}

/-- **One join**, at an edge between two tours, in a gap that this cycle has not used. The edges of
the other cycles in the gap are elsewhere. -/
theorem Level.join_of (S : State C m ∅ e σ) (L : Level m ∅ s e σ c δ) (hg : g ≤ m)
    (h0 : e r g = none) {p q : T} (ha : ∀ i, i ≠ r → ∀ p' q', e i g = some (p', q') →
      p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q') (hpq : (C r).Adj p q) (ne : c p ≠ c q) :
    ∃ σ' δ', State C m ∅ (LayerStages.put e r g p q) σ' ∧
      Level m ∅ s (LayerStages.put e r g p q) σ' (glue c p q) δ' := by
  obtain ⟨w1, w2⟩ := S.whole_pair_of h0 ha hg
  exact ⟨_, _, S.put_of h0 ha hg hpq (by simp) (fun g' p' q' _ h k => by
    have := (L.entry h).1
    rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ne this, ne this.symm]), L.merge S hg w1 w2 ne⟩

/-- **One join**, at an edge between two tours, in a gap that is empty. -/
theorem Level.join (S : State C m ∅ e σ) (L : Level m ∅ s e σ c δ) (hg : g ≤ m)
    (h0 : ∀ i, e i g = none) {p q : T} (hpq : (C r).Adj p q) (ne : c p ≠ c q) :
    ∃ σ' δ', State C m ∅ (LayerStages.put e r g p q) σ' ∧
      Level m ∅ s (LayerStages.put e r g p q) σ' (glue c p q) δ' :=
  L.join_of S hg (h0 r) (fun i _ p' q' h => by rw [h0] at h; cases h) hpq ne

/-- **One cycle joins `n` times**, in the gaps from `g` on, which are empty. What was exchanged
before stays. -/
theorem Level.joins (conn : (C r).Connected) (n : ℕ) :
    ∀ {g : ℕ} {e : ι → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {c : T → T} {δ : T → Bool},
      State C m ∅ e σ → Level m ∅ s e σ c δ → g + n ≤ m → (∀ i j, g ≤ j → e i j = none) →
      n < count c →
      ∃ e' σ' c' δ', State C m ∅ e' σ' ∧ Level m ∅ s e' σ' c' δ' ∧
        count c' + n = count c ∧
        (∀ i j, e' i j ≠ none ↔ e i j ≠ none ∨ i = r ∧ g ≤ j ∧ j < g + n) ∧
        ∀ i j, j < g → e' i j = e i j := by
  induction n with
  | zero =>
    exact fun {g e σ c δ} S L _ _ _ =>
      ⟨e, σ, c, δ, S, L, rfl, fun i j => ⟨Or.inl, fun h => h.resolve_right (by omega)⟩,
        fun _ _ _ => rfl⟩
  | succ n ih =>
    intro g e σ c δ S L hg h0 card
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image c).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨p, q, pq, hp, hq⟩ := Four.exists_out (P := fun t => c t = c v)
      (conn.preconnected v w) rfl (Ne.symm xy)
    have ne : c p ≠ c q := fun k => hq (k.symm.trans hp)
    obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L.join S (g := g) (by omega) (fun i => h0 i g le_rfl) pq ne
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := ih (g := g + 1) S₁ L₁ (by omega)
      (fun i j hj => by
        simp only [LayerStages.put, show j ≠ g by omega, and_false, ite_false]
        exact h0 i j (by omega)) (by have := count_glue ne; omega)
    refine ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, by have := count_glue ne; omega, fun i j => ?_,
      fun i j hj => ?_⟩
    · rw [f₂]
      by_cases k : i = r ∧ j = g
      · simp [LayerStages.put, k]
      · simp only [LayerStages.put, k, ite_false]
        refine or_congr_right (and_congr_right fun h => ?_)
        have : j ≠ g := fun h' => k ⟨h, h'⟩
        omega
    · rw [z₂ i j (by omega)]
      simp [LayerStages.put, hj.ne]

/-- **An exchange that changes nothing**, once there is one tour: at an edge passed twice in the
same direction, in an empty gap. -/
theorem Level.still (S : State C m ∅ e σ) (L : Level m ∅ s e σ c δ) (hg : g ≤ m)
    (h0 : ∀ i, e i g = none) (one : count c ≤ 1) {p q : T}
    (hpq : (C r).Adj p q) (hd : δ p = δ q) :
    ∃ σ', State C m ∅ (LayerStages.put e r g p q) σ' ∧ One (up m s) σ' := by
  have ha : ∀ i, i ≠ r → ∀ p' q', e i g = some (p', q') →
      p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' := fun i _ p' q' h => by rw [h0] at h; cases h
  obtain ⟨w1, w2⟩ := S.whole_pair_of (h0 r) ha hg
  exact ⟨_, S.put_of (h0 r) ha hg hpq (by simp) (fun g' p' q' _ h k => by
    have := (L.entry h).2
    rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this hd, this hd.symm]), L.neutral S hg w1 w2 hpq.ne hd (count_le_one.1 one)⟩

omit [DecidableEq ι] in
/-- With one label there is one tour. -/
theorem Level.one (L : Level m ∅ s e σ c δ) (one : count c ≤ 1) : One (up m s) σ := by
  rintro P hP ⟨a, β⟩ ⟨a', β'⟩
  obtain ⟨g₁, h1, t, rfl⟩ := exists_pt a
  obtain ⟨g₂, h2, t', rfl⟩ := exists_pt a'
  exact L.same hP _ _ h1 h2 (count_le_one.1 one _ _)

end joins

/-! ### The first edge -/

/-- **The first edge.** Two connected graphs or more have no common proper colouring with two
colours that depends on the class only. Then there are two of them, and an edge between two classes
in the first: if a colouring of the classes tells the ends of this edge apart, it does not tell
those of some edge of the second apart. -/
theorem exists_first_edge [Nontrivial ι] {l : T → T} (conn : ∀ r, (C r).Connected) {v w : T}
    (two : l v ≠ l w)
    (cls : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t')
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b) :
    ∃ r r', r' ≠ r ∧ ∃ p q, (C r').Adj p q ∧ l p ≠ l q ∧ ∀ ε : T → Bool,
      (∀ t, ε (t + s) = ε t) → ε p ≠ ε q → ∃ a b, (C r).Adj a b ∧ ε a = ε b := by
  by_cases h : ∃ r, ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ a b, (C r).Adj a b ∧ ε a = ε b
  · obtain ⟨r, hr⟩ := h
    obtain ⟨r', h'⟩ := exists_ne r
    obtain ⟨p, q, pq, hp, hq⟩ := Four.exists_out (P := fun t => l t = l v)
      ((conn r').preconnected v w) rfl two.symm
    exact ⟨r, r', h', p, q, pq, fun k => hq (k.symm.trans hp), fun ε h _ => hr ε h⟩
  · push Not at h
    obtain ⟨r₀, -⟩ := exists_pair_ne ι
    obtain ⟨κ, hκ, k0⟩ := h r₀
    obtain ⟨r', p, q, pq, k⟩ := free κ hκ
    obtain ⟨κ', hκ', k'⟩ := h r'
    refine ⟨r₀, r', ?_, p, q, pq, fun e => k' p q pq (cls κ' hκ' _ _ e), fun ε hε ne => ?_⟩
    · rintro rfl
      exact k0 p q pq k
    · by_contra no
      push Not at no
      have key : ∀ {x y}, (C r₀).Reachable x y → (ε x ^^ κ x) = (ε y ^^ κ y) := by
        rintro x y ⟨W⟩
        induction W with
        | nil => rfl
        | cons h _ ih =>
          rw [← ih]
          have h1 := no _ _ h
          have h2 := k0 _ _ h
          revert h1 h2
          generalize ε _ = x₁, κ _ = x₂, ε _ = x₃, κ _ = x₄
          revert x₁ x₂ x₃ x₄
          decide
      have := key ((conn r₀).preconnected p q)
      rw [k] at this
      revert this ne
      generalize ε p = x, ε q = y, κ q = z
      revert x y z
      decide

end cycles

/-! ### The first gaps -/

section three

variable {C : Fin 3 → SimpleGraph T}

/-- **The first gaps filled when there are fewer tours than layers**: `n` tours and `k` gaps. See
the head of the file. -/
theorem exists_state_of_fewer_tours [Finite T] [DecidableEq T] {n k : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 29 ≤ Nat.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected)
    (free : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b)
    (gaps : Odd n ∧ 3 ≤ n ∧ k = n + 2 ∨ Even n ∧ 4 ≤ n ∧ k = n) (hm : k ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < k := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨h, gaps⟩ : ∃ h, n = 2 * h + 1 ∧ 1 ≤ h ∧ k = 2 * h + 3 ∨
      n = 2 * h ∧ 2 ≤ h ∧ k = 2 * h := by
    rcases gaps with ⟨⟨h, h1⟩, h2, h3⟩ | ⟨⟨h, h1⟩, h2, h3⟩
    exacts [⟨h, by omega⟩, ⟨h, by omega⟩]
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := m) hs fun t t' => (cls t t').1
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' := by
    intro ε h t t' e
    obtain ⟨j, rfl⟩ := (cls _ _).1 e
    clear e
    induction j with
    | zero => simp
    | succ j ih => rw [ih, succ_nsmul, ← add_assoc, h]
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  obtain ⟨r'', r1, r2, all⟩ : ∃ r'', r'' ≠ r ∧ r'' ≠ r' ∧ ∀ i, i = r ∨ i = r' ∨ i = r'' :=
    (by decide : ∀ r r' : Fin 3, r' ≠ r → ∃ r'', r'' ≠ r ∧ r'' ≠ r' ∧
      ∀ i, i = r ∨ i = r' ∨ i = r'') r r' rr'
  -- the first join
  obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := 0) (by omega) (fun _ => rfl) pq ne
  have c₁ := count_glue ne
  have e₁ : ∀ i j, 0 < j → LayerStages.put (fun _ _ => none) r' 0 p q i j = none := fun i j hj => by
    simp [LayerStages.put, hj.ne']
  have f₁ : ∀ i j, LayerStages.put (fun _ _ => none) r' 0 p q i j ≠ none ↔ i = r' ∧ j = 0 :=
    fun i j => by simp [LayerStages.put]
  have f₁' : ∀ i j, (if i = r' ∧ j = 0 then some (p, q) else none) ≠ none ↔ i = r' ∧ j = 0 := f₁
  -- the second one, by the same cycle or by the third
  obtain ⟨x, g, hx⟩ : ∃ x g, n = 2 * h + 1 ∧ x = r'' ∧ g = 2 ∨
      n = 2 * h ∧ x = r' ∧ g = 1 := by
    rcases gaps with h | h
    exacts [⟨r'', 2, Or.inl ⟨h.1, rfl, rfl⟩⟩, ⟨r', 1, Or.inr ⟨h.1, rfl, rfl⟩⟩]
  obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.joins (conn x) 1 (g := g) S₁ (by omega)
    (fun i j hj => e₁ i j (by omega)) (by omega)
  have free₂ : ∀ i j, 2 * g ≤ j → e₂ i j = none := fun i j hj => by
    by_contra h
    rcases (f₂ i j).1 h with h | h
    · have := ((f₁ i j).1 h).2; omega
    · omega
  -- the others, by one cycle
  obtain ⟨e₃, σ₃, c₃, δ₃, S₃, L₃, k₃, f₃, z₃⟩ := L₂.joins (conn r) (n - 3) (g := 2 * g) S₂
    (by omega) free₂ (by omega)
  -- and the exchange that changes nothing
  have old : e₃ r' 0 = some (p, q) := by
    rw [z₃ _ _ (by omega), z₂ _ _ (by omega)]
    simp [LayerStages.put]
  obtain ⟨a, b, ab, hab⟩ := last δ₃ L₃.dir (L₃.entry old).2
  have free₃ : ∀ i j, 2 * g + (n - 3) ≤ j → e₃ i j = none := fun i j hj => by
    by_contra h
    rcases (f₃ i j).1 h with h | h
    · exact h (free₂ i j (by omega))
    · omega
  obtain ⟨σ₄, S₄, o₄⟩ := L₃.still (r := r) (g := 2 * g + (n - 3)) S₃ (by omega)
    (fun i => free₃ i _ le_rfl) (by omega) ab hab
  -- which gaps are filled so far
  have f₄ : ∀ i j, LayerStages.put e₃ r (2 * g + (n - 3)) a b i j ≠ none ↔
      (i = r' ∧ j = 0) ∨ (i = x ∧ j = g) ∨ (i = r ∧ 2 * g ≤ j ∧ j < 2 * g + (n - 2)) := by
    intro i j
    by_cases h : i = r ∧ j = 2 * g + (n - 3)
    · simp only [LayerStages.put, h, and_self, ite_true]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff, true_and]
      omega
    · simp only [LayerStages.put, h, ite_false, f₃, f₂, LayerStages.put, f₁']
      constructor
      · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
        exacts [Or.inl h, Or.inr (Or.inl ⟨h, by omega⟩), Or.inr (Or.inr ⟨h, by omega⟩)]
      · rintro (h | ⟨h, h'⟩ | ⟨rfl, h'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨h, by omega⟩)
        · refine Or.inr ⟨rfl, h'.1, ?_⟩
          have : j ≠ 2 * g + (n - 3) := fun k => h ⟨rfl, k⟩
          omega
  generalize LayerStages.put e₃ r (2 * g + (n - 3)) a b = e₄ at S₄ f₄
  have none₄ : ∀ i j, ¬ ((i = r' ∧ j = 0) ∨ (i = x ∧ j = g) ∨
      (i = r ∧ 2 * g ≤ j ∧ j < 2 * g + (n - 2))) → e₄ i j = none := fun i j h => by
    by_contra h'
    exact h ((f₄ i j).1 h')
  -- the gaps that are left, two at a time
  obtain ⟨e₅, σ₅, S₅, o₅, z₅, f₅, -⟩ := S₄.fill_run size (by simp) (deg r) g (g := 0) o₄ (by omega)
    (fun j _ hj => none₄ _ _ (by
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
      · exact rr' h.symm
      · rcases hx with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
        exacts [r1 h.symm, rr' h.symm]
      · omega))
  rcases hx with ⟨odd, rfl, rfl⟩ | ⟨even, rfl, rfl⟩
  · obtain ⟨e₆, σ₆, S₆, o₆, z₆, f₆, -⟩ := S₅.fill_run size (by simp) (deg r') (h + 1) (g := 1) o₅
      (by omega)
      (fun j j1 j2 => by
        rw [z₅ _ rr']
        refine none₄ _ _ ?_
        rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        exacts [by omega, r2 h.symm, rr' h])
    obtain ⟨e₇, σ₇, S₇, o₇, z₇, f₇, -⟩ := S₆.fill_run size (by simp) (deg x) 1 (g := 0) o₆
      (by omega) (fun j j1 j2 => by
        rw [z₆ _ r2, z₅ _ r1]
        refine none₄ _ _ ?_
        rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
        exacts [r2 h, by omega, r1 h])
    obtain ⟨e₈, σ₈, S₈, o₈, z₈, f₈, -⟩ := S₇.fill_run size (by simp) (deg x) h (g := 3) o₇
      (by omega) (fun j j1 j2 => by
        by_contra k
        rcases (f₇ j).1 k with k | k
        · rw [z₆ _ r2, z₅ _ r1] at k
          rcases (f₄ _ _).1 k with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
          exacts [r2 h, by omega, r1 h]
        · omega)
    refine ⟨e₈, σ₈, S₈, o₈, fun i j => ?_⟩
    rcases all i with rfl | rfl | rfl
    · rw [z₈ _ r1.symm, z₇ _ r1.symm, z₆ _ rr'.symm, f₅, f₄]
      simp only [rr'.symm, r1.symm, false_and, true_and, false_or]
      omega
    · rw [z₈ _ r2.symm, z₇ _ r2.symm, f₆, z₅ _ rr', f₄]
      simp only [rr', r2.symm, false_and, true_and, or_false]
      omega
    · rw [f₈, f₇, z₆ _ r2, z₅ _ r1, f₄]
      simp only [r1, r2, false_and, true_and, false_or, or_false]
      omega
  · obtain ⟨e₆, σ₆, S₆, o₆, z₆, f₆, -⟩ := S₅.fill_run size (by simp) (deg x) (h - 1) (g := 2) o₅
      (by omega)
      (fun j j1 j2 => by
        rw [z₅ _ rr']
        refine none₄ _ _ ?_
        rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
        exacts [by omega, by omega, rr' h])
    obtain ⟨e₇, σ₇, S₇, o₇, z₇, f₇, -⟩ := S₆.fill_run size (by simp) (deg r'') h (g := 0) o₆
      (by omega) (fun j j1 j2 => by
        rw [z₆ _ r2, z₅ _ r1]
        refine none₄ _ _ ?_
        rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        exacts [r2 h, r2 h, r1 h])
    refine ⟨e₇, σ₇, S₇, o₇, fun i j => ?_⟩
    rcases all i with rfl | rfl | rfl
    · rw [z₇ _ r1.symm, z₆ _ rr'.symm, f₅, f₄]
      simp only [rr'.symm, false_and, true_and, false_or]
      omega
    · rw [z₇ _ r2.symm, f₆, z₅ _ rr', f₄]
      simp only [rr', false_and, true_and, or_false]
      omega
    · rw [f₇, z₆ _ r2, z₅ _ r1, f₄]
      simp only [r1, r2, false_and, or_false, false_or]
      omega

end three

/-! ### Groups -/

/-- **No common colouring**: if each step of `L` leads from one colour to the other, then the steps
`s` do not all keep the colours. Here `s` is the first multiple of `a` in the subgroup `H`; and
`a` has an odd number of classes, or `H` has and some step of `L` is twice an element. -/
theorem not_forall_flip {A : Type u} [AddCommGroup A] [Finite A] {L : Set A} {H : AddSubgroup A}
    (hH : AddSubgroup.closure L = H) (ne : H ≠ ⊥) {s : H}
    (odd : Odd (AddSubgroup.zmultiples s).index ∨ Odd H.index ∧ ∃ x, x + x ∈ L) {ε : H → Bool}
    (hε : ∀ t, ε (t + s) = ε t) (flip : ∀ d : H, (d : A) ∈ L → ∀ t, ε (t + d) = !ε t) : False := by
  have odds : ∀ d : H, (d : A) ∈ L → ∀ j t, ε (t + (2 * j + 1) • d) = !ε t := fun d hd j => by
    induction j with
    | zero => simpa using flip d hd
    | succ j ih =>
      intro t
      rw [show (2 * (j + 1) + 1) • d = (2 * j + 1) • d + d + d by
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, succ_nsmul, succ_nsmul],
        ← add_assoc, ← add_assoc, flip d hd, flip d hd, ih, Bool.not_not]
  rcases odd with ⟨j, hj⟩ | ⟨⟨j, hj⟩, x, hx⟩
  · -- an odd number of steps of one kind lead back to the class
    obtain ⟨d, hd⟩ : ∃ d, d ∈ L := by
      by_contra e
      push Not at e
      rw [Set.eq_empty_of_forall_notMem e, AddSubgroup.closure_empty] at hH
      exact ne hH.symm
    have hdH : d ∈ H := hH ▸ AddSubgroup.subset_closure hd
    have back := (AddSubgroup.zmultiples s).nsmul_index_mem ⟨d, hdH⟩
    rw [hj, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at back
    obtain ⟨i, hi⟩ := back
    have const : ∀ i : ℕ, ε (0 + i • s) = ε 0 := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [succ_nsmul, ← add_assoc, hε, ih]
    have h1 := odds ⟨d, hdH⟩ hd j 0
    rw [← hi, const] at h1
    simp at h1
  · -- an odd multiple of the step `x + x` is twice an element of the subgroup
    subst hH
    have sum : ∀ h : AddSubgroup.closure L, (∀ t, ε (t + h) = ε t) ∨ ∀ t, ε (t + h) = !ε t := by
      intro h
      have top : h ∈ AddSubgroup.closure (((↑) : AddSubgroup.closure L → A) ⁻¹' L) := by
        rw [AddSubgroup.closure_closure_coe_preimage]
        exact AddSubgroup.mem_top h
      induction top using AddSubgroup.closure_induction with
      | mem d hd => exact Or.inr (flip d hd)
      | zero => exact Or.inl fun t => by rw [add_zero]
      | add u v _ _ hu hv =>
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact Or.inl fun t => by rw [← add_assoc, hv, hu]
        · exact Or.inr fun t => by rw [← add_assoc, hv, hu]
        · exact Or.inr fun t => by rw [← add_assoc, hv, hu]
        · exact Or.inl fun t => by rw [← add_assoc, hv, hu, Bool.not_not]
      | neg u _ hu =>
        rcases hu with hu | hu
        · exact Or.inl fun t => by rw [← hu (t + -u), neg_add_cancel_right]
        · exact Or.inr fun t => by rw [← Bool.not_not (ε (t + -u)), ← hu, neg_add_cancel_right]
    have h1 := odds ⟨x + x, AddSubgroup.subset_closure hx⟩ hx j 0
    let y : AddSubgroup.closure L :=
      ⟨(AddSubgroup.closure L).index • x, (AddSubgroup.closure L).nsmul_index_mem x⟩
    have h2 : (2 * j + 1) • (⟨x + x, AddSubgroup.subset_closure hx⟩ : AddSubgroup.closure L) =
        y + y := by
      refine Subtype.ext ?_
      change (2 * j + 1) • (x + x) = (AddSubgroup.closure L).index • x + _ • x
      rw [hj, nsmul_add]
    rw [h2, ← add_assoc] at h1
    rcases sum y with h | h <;> rw [h, h] at h1 <;> cases ε 0 <;> simp at h1

/-- **Fewer tours than layers**: a step `a` with `n` tours, and six steps `L` that generate a
subgroup with `M` classes; `n` and `M` have different parities. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_fewer_tours {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (size : 29 ≤ Nat.card H)
    (gaps : Odd (AddSubgroup.zmultiples a).index ∧ 3 ≤ (AddSubgroup.zmultiples a).index ∧
        Even H.index ∧ (AddSubgroup.zmultiples a).index + 3 ≤ H.index ∨
      Even (AddSubgroup.zmultiples a).index ∧ 4 ≤ (AddSubgroup.zmultiples a).index ∧
        Odd H.index ∧ (AddSubgroup.zmultiples a).index < H.index ∧ ∃ x, x + x ∈ L)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  obtain ⟨k, k2, hk, even, gaps'⟩ : ∃ k, 2 ≤ k ∧ k + 1 ≤ H.index ∧ Even (H.index - (k + 1)) ∧
      (Odd (AddSubgroup.zmultiples a).index ∧ 3 ≤ (AddSubgroup.zmultiples a).index ∧
        k = (AddSubgroup.zmultiples a).index + 2 ∨
      Even (AddSubgroup.zmultiples a).index ∧ 4 ≤ (AddSubgroup.zmultiples a).index ∧
        k = (AddSubgroup.zmultiples a).index) := by
    rcases gaps with ⟨odd, n3, ⟨x, hx⟩, le⟩ | ⟨even, n4, ⟨x, hx⟩, lt, -⟩
    · obtain ⟨y, hy⟩ := id odd
      exact ⟨_, by omega, by omega, ⟨x - y - 2, by omega⟩, Or.inl ⟨odd, n3, rfl⟩⟩
    · obtain ⟨y, hy⟩ := id even
      exact ⟨_, by omega, by omega, ⟨x - y, by omega⟩, Or.inr ⟨even, n4, rfl⟩⟩
  refine isHamiltonDecomposableInto_of_layers_tours_gaps h0 hH hg (Or.inr k2) (by omega) hk even
    (Or.inr (by omega)) (fun s hs index C deg conn _ edge m hm =>
      exists_state_of_fewer_tours index size deg conn (fun ε hε => ?_) gaps' hm) three
  -- a colouring that is proper for all three cycles: each step of `L` changes the colour
  by_contra no
  push Not at no
  refine not_forall_flip hH (fun h => ?_) (gaps.imp (fun h => index ▸ h.1) fun h =>
    ⟨h.2.2.1, h.2.2.2.2⟩) hε fun d hd t => ?_
  · rw [h, AddSubgroup.card_bot] at size
    omega
  · obtain ⟨r, h⟩ := edge d hd t
    exact Bool.eq_not.2 (no r _ _ h).symm

end LayerStages
