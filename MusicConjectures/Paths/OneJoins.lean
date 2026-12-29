module

public import MusicConjectures.Paths.OddThreeTours

/-!
# One cycle joins all the tours

Three Hamilton cycles in each layer, an odd number `m` of layers, and steps up that make `n` tours,
one for each class of the multiples of `s`. A cycle meets every class. So one cycle alone can join
the tours, with one edge in each gap: an edge between two tours always makes one of them
(`JoinTours.lean`). This takes `n - 1` gaps. The two other cycles take two gaps at a time
(`Strands.one_or_one`), so the number of gaps used must be even. If `n` is odd it is. If `n` is
even, the cycle first takes an edge inside a class, which changes nothing: this needs a step that
is a multiple of `s`.

* `exists_joined`: the first cycle joins the tours, whatever their number.
* `State.fill_others`: the two other cycles fill the same gaps, with 24 places or more.
* `exists_state_of_path`: two tours, with an edge inside a class and an edge between the classes
  that share a place; 19 places are then enough.
* **`isHamiltonDecomposableInto_of_layers_one_joins`**: a step `a`, and six steps that generate a
  subgroup of odd index. If the index of the multiples of `a` is not larger, and is odd or one of
  the six steps is a multiple of `a`, the graph splits into four Hamilton cycles, if the subgroup
  has 24 elements or more, or 19 or more when there are two tours.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {C : Fin 3 → SimpleGraph T}

/-- The tours are the values of `l`, a function of the place that is the same at both ends of each
edge exchanged. -/
structure Labels (l : T → T) (s : T) (e : Fin 3 → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) : Prop where
  up : ∀ t, l (t + s) = l t
  edge : ∀ r g p q, e r g = some (p, q) → l p = l q
  fine : ∀ P, Inv (LayerStages.up m s) σ P →
    (∀ g ≤ m, ∀ t β, P (pt m g t, β) = P (pt m 0 t, false)) ∧
      ∀ t t', l t = l t' → P (pt m 0 t, false) = P (pt m 0 t', false)

/-- With one label there is one tour. -/
theorem Labels.one {l : T → T} {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (L : Labels l s e σ)
    (h : ∀ t t', l t = l t') : One (LayerStages.up m s) σ := by
  intro P hP
  obtain ⟨low, same⟩ := L.fine P hP
  have every : ∀ x, P x = P (pt m 0 0, false) := by
    rintro ⟨x, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt x
    rw [low g hg, same t 0 (h _ _)]
  exact fun x y => (every x).trans (every y).symm

/-- **One cycle joins all the tours**: it has filled `g` gaps, `n + 1` tours are left, and it fills
`n` more. -/
theorem exists_joined [Fintype T] [DecidableEq T] {r : Fin 3} (conn : (C r).Connected) (n : ℕ) :
    ∀ (g : ℕ) (l : T → T) (e : Fin 3 → ℕ → Option (T × T))
      (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool), State C m ∅ e σ →
      Labels l s e σ → (Finset.univ.image l).card = n + 1 → g + n ≤ m →
      (∀ i j, e i j ≠ none ↔ i = r ∧ j < g) →
      ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ i j, e i j ≠ none ↔ i = r ∧ j < g + n := by
  induction n with
  | zero =>
    intro g l e σ S L card _ he
    refine ⟨e, σ, S, L.one fun t t' => ?_, by simpa using he⟩
    exact Finset.card_le_one.1 card.le _ (Finset.mem_image_of_mem l (Finset.mem_univ t)) _
      (Finset.mem_image_of_mem l (Finset.mem_univ t'))
  | succ n ih =>
    intro g l e σ S L card hg he
    -- an edge between two tours
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨p, q, pq, hp, hq⟩ := Four.exists_out (P := fun t => l t = l v)
      (conn.preconnected v w) rfl (Ne.symm xy)
    have ne : l p ≠ l q := fun k => hq (k.symm.trans hp)
    have none : ∀ i j, ¬ (i = r ∧ j < g) → e i j = none := fun i j h => by
      by_contra k
      exact h ((he i j).1 k)
    have h0 : e r g = Option.none := none _ _ (by omega)
    have ha : ∀ i, i ≠ r → ∀ p' q', e i g = some (p', q') →
        p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' := fun i _ p' q' h => by
      rw [none i g (by omega)] at h; cases h
    have S' := S.put_of h0 ha (by omega) pq (by simp) (fun g' p' q' _ h => by
      intro k
      have := L.edge _ _ _ _ h
      rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ne this, ne this.symm])
    let l' : T → T := fun t => if l t = l q then l p else l t
    have hl' : ∀ {t t'}, l t = l t' → l' t = l' t' := fun {t t'} h => by simp [l', h]
    refine (ih (g + 1) l' _ _ S' ⟨fun t => hl' (L.up t), fun i j a b h => ?_, fun P hP => ?_⟩ ?_
      (by omega) fun i j => ?_).imp fun e' => Exists.imp fun σ' h =>
        ⟨h.1, h.2.1, fun i j => (h.2.2 i j).trans (by omega)⟩
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · simp [l']
      · exact hl' (L.edge _ _ _ _ h)
    · obtain ⟨hP, k⟩ := S.merge_edge h0 ha (by omega) (f := fun t => decide (l t = l p))
        (fun t => by rw [L.up]) (fun i j a b h => by rw [L.edge _ _ _ _ h]) (by simp [ne.symm]) hP
      obtain ⟨low, same⟩ := L.fine P hP
      rw [low g (by omega), low g (by omega)] at k
      refine ⟨low, fun t t' h => ?_⟩
      have red : ∀ t, ∃ u, P (pt m 0 t, false) = P (pt m 0 u, false) ∧ l u = l' t := fun t => by
        by_cases h : l t = l q
        · exact ⟨p, (same _ _ h).trans k.symm, by simp [l', h]⟩
        · exact ⟨t, rfl, by simp [l', h]⟩
      obtain ⟨u, h1, h2⟩ := red t
      obtain ⟨u', h1', h2'⟩ := red t'
      rw [h1, h1', same u u' (by rw [h2, h2', h])]
    · -- one label less
      have : Finset.univ.image l' = (Finset.univ.image l).erase (l q) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨t, rfl⟩
          by_cases h : l t = l q
          · simp only [l', h, reduceIte]
            exact ⟨ne, p, rfl⟩
          · simp only [l', h, reduceIte]
            exact ⟨h, t, rfl⟩
        · rintro ⟨h, t, rfl⟩
          exact ⟨t, by simp [l', h]⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ q)), card]
      omega
    · by_cases k : i = r ∧ j = g
      · simp [LayerStages.put, k]
      · simp only [LayerStages.put, k, reduceIte, he]
        omega

/-- **Two gaps in a row filled** for the cycle `r`, away from the places `F` of the others there. -/
theorem State.fill_two [Fintype T] [DecidableEq T] {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (h1 : One (up m s) σ) {r : Fin 3} (deg : ∀ v, ((C r).neighborSet v).encard = 2) {g : ℕ}
    (hg : g + 1 < m) (h0 : ∀ j, g ≤ j → e r j = none) {F : Finset T}
    (hF : ∀ i j p q, (j = g ∨ j = g + 1) → e i j = some (p, q) → p ∈ F ∧ q ∈ F)
    (size : 3 * F.card + 2 < Fintype.card T) :
    ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧ (∀ i, i ≠ r → e' i = e i) ∧
      (∀ j, e' r j ≠ none ↔ e r j ≠ none ∨ j = g ∨ j = g + 1) ∧ ∃ F' : Finset T,
        F'.card ≤ F.card + 3 ∧
          ∀ i j p q, (j = g ∨ j = g + 1) → e' i j = some (p, q) → p ∈ F' ∧ q ∈ F' := by
  -- the edge of the same cycle one gap lower
  let E : Finset T := if g = 0 then ∅ else ends (e r (g - 1))
  have hE : E.card ≤ 2 := by
    by_cases k : g = 0
    · simp [E, k]
    · simpa [E, k] using card_ends _
  obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc, bE, -⟩ := exists_three deg F E (by omega)
  obtain ⟨u, w, huw, σ', S', h1'⟩ := S.pair_at h1 hg (h0 _ le_rfl) (h0 _ (by omega)) hab hbc hac
    (fun x hx j hj i _ p q h => by
      have := hF i j p q hj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor <;> rintro rfl <;> rcases hx with rfl | rfl | rfl <;> tauto)
    (fun j p q hj h => by
      rcases hj with rfl | rfl
      · rw [h0 _ (by omega)] at h; cases h
      · have hb : b ≠ p ∧ b ≠ q := by simpa [E, ends, h] using bE
        constructor <;> intro k <;> rcases Sym2.eq_iff.1 k with ⟨k, k'⟩ | ⟨k, k'⟩ <;> tauto)
    (by simp)
  refine ⟨_, σ', S', h1', fun i k => ?_, fun j => ?_, F ∪ {a, b, c}, ?_, fun i j p q hj h => ?_⟩
  · funext j
    simp [LayerStages.put, k]
  · by_cases k : j = g + 1
    · simp [LayerStages.put, k]
    · by_cases k' : j = g
      · simp [LayerStages.put, k']
      · simp [LayerStages.put, k, k']
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_three _)
  · have hu : u ∈ ({a, b, c} : Finset T) ∧ w ∈ ({a, b, c} : Finset T) := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_right _ hu.2⟩
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨Finset.mem_union_right _ hu.1, Finset.mem_union_right _ (by simp)⟩
      · have := hF i j p q hj h
        exact ⟨Finset.mem_union_left _ this.1, Finset.mem_union_left _ this.2⟩

/-- **The two other cycles fill the same gaps**, two at a time. -/
theorem State.fill_others [Fintype T] [DecidableEq T] {e : Fin 3 → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (h1 : One (up m s) σ) (deg : ∀ r v, ((C r).neighborSet v).encard = 2) {r : Fin 3} {n : ℕ}
    (hn : 2 * n ≤ m) (he : ∀ i j, e i j ≠ none ↔ i = r ∧ j < 2 * n)
    (size : 24 ≤ Fintype.card T) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ i j, e i j ≠ none ↔ j < 2 * n := by
  obtain ⟨r', r'', r1, r2, r3, all⟩ := (by decide : ∀ r : Fin 3, ∃ r' r'' : Fin 3, r' ≠ r ∧
    r'' ≠ r ∧ r'' ≠ r' ∧ ∀ i, i = r ∨ i = r' ∨ i = r'') r
  suffices key : ∀ k ≤ n, ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧ e' r = e r ∧
      ∀ i, i ≠ r → ∀ j, e' i j ≠ none ↔ j < 2 * k by
    obtain ⟨e', σ', S', o', k1, k2⟩ := key n le_rfl
    refine ⟨e', σ', S', o', fun i j => ?_⟩
    by_cases h : i = r
    · rw [h, k1, he]
      simp
    · exact k2 i h j
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨e, σ, S, h1, rfl, fun i hi j => ?_⟩
    rw [he]
    simp [hi]
  | succ k ih =>
    intro hk
    obtain ⟨e₁, σ₁, S₁, o₁, k1, k2⟩ := ih (by omega)
    have free : ∀ i, i ≠ r → ∀ j, 2 * k ≤ j → e₁ i j = none := fun i hi j hj => by
      by_contra h
      have := (k2 i hi j).1 h
      omega
    let F := ends (e₁ r (2 * k)) ∪ ends (e₁ r (2 * k + 1))
    have cF : F.card ≤ 4 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_ends _) (card_ends _))
    obtain ⟨e₂, σ₂, S₂, o₂, z₂, f₂, F', cF', hF'⟩ := S₁.fill_two o₁ (deg r') (g := 2 * k)
      (by omega) (free r' r1) (F := F) (fun i j p q hj h => by
        have hi : i = r := by
          by_contra hi
          rw [free i hi j (by omega)] at h
          cases h
        subst hi
        rcases hj with rfl | rfl
        · exact ⟨Finset.mem_union_left _ (by simp [ends, h]),
            Finset.mem_union_left _ (by simp [ends, h])⟩
        · exact ⟨Finset.mem_union_right _ (by simp [ends, h]),
            Finset.mem_union_right _ (by simp [ends, h])⟩) (by omega)
    obtain ⟨e₃, σ₃, S₃, o₃, z₃, f₃, -⟩ := S₂.fill_two o₂ (deg r'') (g := 2 * k)
      (by omega) (fun j hj => by rw [z₂ _ r3]; exact free r'' r2 j hj) hF' (by omega)
    refine ⟨e₃, σ₃, S₃, o₃, by rw [z₃ _ r2.symm, z₂ _ r1.symm, k1], fun i hi j => ?_⟩
    rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · rw [z₃ _ r3.symm, f₂, k2 _ hi]
      omega
    · rw [f₃, z₂ _ r3, k2 _ hi]
      omega

/-! ### The tours of the steps up -/

/-- Before any exchange, the tours are the classes: `l` takes one value on each. -/
theorem labels_start {l : T → T} (cls : ∀ t t', l t = l t' ↔ ∃ k : ℕ, t' = t + k • s) :
    Labels (m := m) l s (fun _ _ => none) fun a => (a.1, !a.2) where
  up t := ((cls t _).2 ⟨1, by simp⟩).symm
  edge := by simp
  fine P hP := by
    obtain ⟨low, round⟩ := start_const hP
    refine ⟨low, fun t t' h => ?_⟩
    obtain ⟨k, rfl⟩ := (cls _ _).1 h
    exact (round t k).symm

/-- **The first gaps filled when one cycle joins all the tours.** The multiples of `s` have index
`n`, and `2 * h` gaps are used: `n - 1` if `n` is odd; `n` if it is even, and then some step is a
multiple of `s`. -/
theorem exists_state_of_one_joins [Finite T] [DecidableEq T] {n h : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 24 ≤ Nat.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected)
    (gaps : n = 2 * h + 1 ∨ n = 2 * h ∧
      ∃ d, d ≠ 0 ∧ d ∈ AddSubgroup.zmultiples s ∧ ∃ r, (C r).Adj 0 (0 + d)) (hm : 2 * h ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 2 * h := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at size
  set Z := AddSubgroup.zmultiples s with hZ
  -- one place in each class
  let l : T → T := fun t => Quotient.out (t : T ⧸ Z)
  have cls₀ : ∀ t t', l t = l t' ↔ t' - t ∈ Z := fun t t' => by
    rw [sub_eq_neg_add, ← QuotientAddGroup.eq]
    exact Quotient.out_injective.eq_iff
  have cls : ∀ t t', l t = l t' ↔ ∃ k : ℕ, t' = t + k • s := fun t t' => by
    rw [cls₀, hZ, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    exact exists_congr fun k => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have card : (Finset.univ.image l).card = n := by
    have : Finset.univ.image l = (Finset.univ : Finset (T ⧸ Z)).image Quotient.out := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
        exact ⟨t, rfl⟩
    rw [this, Finset.card_image_of_injective _ Quotient.out_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← index]
    rfl
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := labels_start (m := m) cls
  suffices key : ∃ r e σ, State C m ∅ e σ ∧ One (up m s) σ ∧
      ∀ i j, e i j ≠ none ↔ i = r ∧ j < 2 * h by
    obtain ⟨r, e, σ, S, o, he⟩ := key
    exact S.fill_others o deg hm he size
  rcases gaps with k | ⟨k, d, d0, hd, r, a⟩
  · obtain ⟨e, σ, S, o, he⟩ := exists_joined (conn 0) (2 * h) 0 l _ _ S₀ L₀ (by omega) (by omega)
      (by simp)
    exact ⟨0, e, σ, S, o, by simpa using he⟩
  · have h0 : n ≠ 0 := by rw [← index]; exact AddSubgroup.index_ne_zero_of_finite
    -- the edge inside a class first
    have hl : l 0 = l (0 + d) := (cls₀ _ _).2 (by simpa using hd)
    have x₁ : ∀ i, i ≠ r → ∀ p q, (none : Option (T × T)) = some (p, q) →
      (0 : T) ≠ p ∧ (0 : T) ≠ q ∧ 0 + d ≠ p ∧ 0 + d ≠ q := by simp
    have S₁ := S₀.put_of (r := r) (g := 0) rfl x₁ (Nat.zero_le _) a (by simp) (by simp)
    have L₁ : Labels l s (LayerStages.put (fun _ _ => none) r 0 0 (0 + d)) _ :=
      { up := L₀.up
        edge := fun i j p q k => by
          rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
          · exact hl
          · cases k
        fine := fun P hP => L₀.fine P
          (S₀.inner_edge (r := r) rfl x₁ (Nat.zero_le _) a.ne ((cls _ _).1 hl) (by simp) hP) }
    obtain ⟨e, σ, S, o, he⟩ := exists_joined (conn r) (n - 1) 1 l _ _ S₁ L₁ (by omega) (by omega)
      (fun i j => by simp [LayerStages.put])
    exact ⟨r, e, σ, S, o, fun i j => (he i j).trans (by omega)⟩

/-- **Two tours**: a cycle has an edge inside a class next to an edge between the two. The first two
gaps are filled, with 19 places or more. -/
theorem exists_state_of_path [Finite T] [DecidableEq T] (hm : 2 ≤ m)
    (two : (AddSubgroup.zmultiples s).index = 2) (size : 19 ≤ Nat.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected) {d : T}
    (hd : d ∈ AddSubgroup.zmultiples s) {r : Fin 3} (inner : (C r).Adj 0 (0 + d)) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 2 := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at size
  set Z := AddSubgroup.zmultiples s with hZ
  have cls : ∀ t t', t' - t ∈ Z ↔ ∃ k : ℕ, t' = t + k • s := fun t t' => by
    rw [hZ, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    exact exists_congr fun k => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∉ Z := by
    by_contra no
    push Not at no
    rw [(AddSubgroup.eq_top_iff' Z).2 no, AddSubgroup.index_top] at two
    omega
  -- the places from which one gets inside the class to an edge inside it
  obtain ⟨b, c, bc, ⟨hb, a, ab, ha⟩, hc⟩ := Four.exists_out
    (P := fun t => t ∈ Z ∧ ∃ a, (C r).Adj t a ∧ a ∈ Z) ((conn r).preconnected 0 z)
    ⟨Z.zero_mem, 0 + d, inner, by simpa using hd⟩ fun k => hz k.1
  have hc : c ∉ Z := fun k => hc ⟨k, b, bc.symm, hb⟩
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have x₁ : ∀ i, i ≠ r → ∀ p q, (none : Option (T × T)) = some (p, q) →
    a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q := by simp
  have S₁ := S₀.put_of (r := r) (g := 0) rfl x₁ (Nat.zero_le _) ab.symm (by simp) (by simp)
  have y₂ : LayerStages.put (fun _ _ => none) r 0 a b r 1 = none := by simp [LayerStages.put]
  have x₂ : ∀ i, i ≠ r → ∀ p q, LayerStages.put (fun _ _ => none) r 0 a b i 1 =
      some (p, q) → b ≠ p ∧ b ≠ q ∧ c ≠ p ∧ c ≠ q := by simp [LayerStages.put]
  have S₂ := S₁.put_of (r := r) (g := 1) y₂ x₂ (by omega) bc (by simp) (fun g' p q _ h => by
    rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
    · intro h
      rw [Sym2.eq_swap, Sym2.congr_left] at h
      exact hc (h ▸ ha)
    · cases h)
  have one : One (up m s) (exch (exch (fun a => (a.1, !a.2)) (pt m 0 a) (pt m 0 b)) (pt m 1 b)
      (pt m 1 c)) := by
    intro P hP
    obtain ⟨hP, e2⟩ := S₁.merge_edge y₂ x₂ (by omega) (f := fun t => decide (t ∈ Z))
      (fun t => decide_eq_decide.2 (Z.add_mem_cancel_right (AddSubgroup.mem_zmultiples s)))
      (fun i j p q h => by
        rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp [ha, hb]
        · cases h) (by simp [hb, hc]) hP
    have hP := S₀.inner_edge (r := r) rfl x₁ (Nat.zero_le _) ab.ne.symm
      ((cls _ _).1 (Z.sub_mem hb ha)) (by simp) hP
    obtain ⟨low, round⟩ := start_const hP
    rw [low 1 (by omega), low 1 (by omega)] at e2
    have same : ∀ t t', t' - t ∈ Z → P (pt m 0 t, false) = P (pt m 0 t', false) := by
      intro t t' h
      obtain ⟨k, rfl⟩ := (cls _ _).1 h
      exact (round t k).symm
    have every : ∀ x, P x = P (pt m 0 b, false) := by
      rintro ⟨x, β⟩
      obtain ⟨g, hg, t, rfl⟩ := exists_pt x
      rw [low g hg]
      by_cases k : t ∈ Z
      · exact same _ _ (Z.sub_mem hb k)
      · rw [e2]
        refine same _ _ ?_
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
        tauto
    exact fun x y => (every x).trans (every y).symm
  obtain ⟨r', r'', h1, h2, h3, all⟩ := (by decide : ∀ r : Fin 3, ∃ r' r'' : Fin 3, r' ≠ r ∧
    r'' ≠ r ∧ r'' ≠ r' ∧ ∀ i, i = r ∨ i = r' ∨ i = r'') r
  have card := Finset.card_le_three (a := a) (b := b) (c := c)
  obtain ⟨e₃, σ₃, S₃, o₃, z₃, f₃, F, cF, hF⟩ := S₂.fill_pair one hm (deg r')
    (fun g => by simp [LayerStages.put, h1]) (F := {a, b, c}) (fun i g p q h => by
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · simp
      · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
        · simp
        · cases h) (by omega)
  obtain ⟨e₄, σ₄, S₄, o₄, z₄, f₄, -⟩ := S₃.fill_pair o₃ hm (deg r'')
    (fun g => by rw [z₃ _ h3]; simp [LayerStages.put, h2]) hF (by omega)
  refine ⟨e₄, σ₄, S₄, o₄, fun i g => ?_⟩
  rcases all i with rfl | rfl | rfl
  · rw [z₄ _ h2.symm, z₃ _ h1.symm]
    by_cases k : g = 1
    · simp [LayerStages.put, k]
    · by_cases k' : g = 0
      · simp [LayerStages.put, k']
      · simp only [LayerStages.put, true_and, k, k', reduceIte, ne_eq, not_true_eq_false, false_iff]
        omega
  · rw [z₄ _ h3.symm, f₃]
  · exact f₄ g

/-! ### Groups -/

/-- A multiple of `a` in `H` is a multiple of the first one. -/
theorem mem_zmultiples_index_nsmul {A : Type u} [AddCommGroup A] {a : A} {H : AddSubgroup A}
    (gen : AddSubgroup.zmultiples a ⊔ H = ⊤) (s : H) (hs : (s : A) = H.index • a) {d : H}
    (hd : (d : A) ∈ AddSubgroup.zmultiples a) : d ∈ AddSubgroup.zmultiples s := by
  have top := zmultiples_mk_eq_top gen
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hd
  have h1 : (addOrderOf (a : A ⧸ H) : ℤ) ∣ k := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul, hk,
      QuotientAddGroup.eq_zero_iff]
    exact d.2
  rw [addOrderOf_eq_card_of_zmultiples_eq_top top] at h1
  obtain ⟨j, hj⟩ := h1
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨j, Subtype.ext ?_⟩
  rw [AddSubgroup.coe_zsmul, hs, ← hk, hj, mul_comm, mul_zsmul, natCast_zsmul]
  rfl

/-- **An odd number of layers with three cycles, and one of them joins all the tours** of the step
`a`: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_one_joins {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (one : (AddSubgroup.zmultiples a).index ≠ 1)
    (odd : Odd H.index) (le : (AddSubgroup.zmultiples a).index ≤ H.index)
    (inner : Odd (AddSubgroup.zmultiples a).index ∨ ∃ d ∈ L, d ∈ AddSubgroup.zmultiples a)
    (hN : 24 ≤ Nat.card H ∨ (AddSubgroup.zmultiples a).index = 2 ∧ 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have n0 : (AddSubgroup.zmultiples a).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have gen : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  obtain ⟨j, hj⟩ := odd
  obtain ⟨h, gaps⟩ : ∃ h, (AddSubgroup.zmultiples a).index = 2 * h + 1 ∨
      (AddSubgroup.zmultiples a).index = 2 * h ∧ ∃ d ∈ L, d ∈ AddSubgroup.zmultiples a := by
    rcases Nat.even_or_odd' (AddSubgroup.zmultiples a).index with ⟨h, k | k⟩
    · exact ⟨h, Or.inr ⟨k, inner.resolve_left (by rw [Nat.not_odd_iff_even]; exact ⟨h, by omega⟩)⟩⟩
    · exact ⟨h, Or.inl k⟩
  -- the step inside a class
  have inside : ∀ s : H, (s : A) = H.index • a → ∀ C : Fin 3 → SimpleGraph H,
      (∀ d ∈ {t : H | (t : A) ∈ L}, ∀ t, ∃ r, (C r).Adj t (t + d)) →
      (∃ d ∈ L, d ∈ AddSubgroup.zmultiples a) →
      ∃ d, d ≠ 0 ∧ d ∈ AddSubgroup.zmultiples s ∧ ∃ r, (C r).Adj 0 (0 + d) := by
    rintro s hs C edge ⟨d, dL, da⟩
    have dH : d ∈ H := hH ▸ AddSubgroup.subset_closure dL
    refine ⟨⟨d, dH⟩, fun k => h0 ?_, mem_zmultiples_index_nsmul gen s hs da, edge ⟨d, dH⟩ dL 0⟩
    rwa [← show d = 0 from congrArg Subtype.val k]
  refine isHamiltonDecomposableInto_of_layers_tours_gaps (k := 2 * h) h0 hH hg (by omega) (by omega)
    (by omega) ⟨j - h, by omega⟩ (Or.inr (by omega))
    (fun s hs index C deg conn _ edge m hm => ?_) three
  rcases hN with size | ⟨two, size⟩
  · exact exists_state_of_one_joins index size deg conn
      (gaps.imp_right fun k => ⟨k.1, inside s hs C edge k.2⟩) hm
  · obtain ⟨d, -, hd, r, k⟩ := inside s hs C edge (gaps.resolve_left (by omega)).2
    obtain rfl : h = 1 := by omega
    exact exists_state_of_path hm (index.trans two) size deg conn hd k

end LayerStages
