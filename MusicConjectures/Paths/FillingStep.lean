module

public import MusicConjectures.Paths.AroundLayers
public import MusicConjectures.Paths.ZigzagTours

/-!
# One step fills alone the layers of another one

A step `a` makes `n` tours, over `M` layers. If another step `b` goes alone through a whole layer,
its tour is one of the three Hamilton cycles of the layer. This cycle follows `b` all the way, so it
meets the tours in a regular order, and `a` takes any part of it to another part of the same cycle.

This cycle joins nearly all the tours, with a zigzag of `n - 2` edges: the first in the gap before
the last layer, the second in the gap from the last layer to the first, and so on
(`AroundLayers.lean`). Two gaps are enough, so two layers are enough. In `ZigzagTours.lean` the
zigzag is between three layers, which takes `M ≥ 3` for any cycle, or more if `n` or `M` is even.
One tour is left out of the zigzag. If `M` is odd, the same cycle joins it, in the first gap. If `M`
is even, the two other cycles use the first gap: one joins the last tour, the other makes an
exchange that changes no tour. The gaps that are left are filled two at a time, without any effect
on the tours.

* `isHamiltonDecomposableInto_of_path`: the same for any cycle that has a path through all tours
  but one, and the image of this path by the step.
* `isHamiltonDecomposableInto_of_filled`: the layers.
* **`isHamiltonDecomposableInto_of_filled_layers_group`**: in any finite commutative group, a step
  `a` with `n ≥ 3` tours, a step `b` that generates alone a subgroup `H` with `M ≥ 2` classes, and
  steps that split `H` into two Hamilton cycles. The graph of all of them splits into four if `n` or
  `M` is odd, and `H` has `5 n` elements or more, and `3 n + 26` or more if `M` is not 2.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {k : ℕ} [AddCommGroup T]

/-! ### The zigzag -/

section window

variable [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T} {l f : ℕ → T} {z : ℕ}

omit [AddCommGroup T] in
/-- The edges of the zigzag alone: the step `j` of the path `f` is in the gap `k + j % 2`. -/
def Only (k : ℕ) (f : ℕ → T) (z : ℕ) (e : Fin 3 × ℕ → ℕ → Option (T × T)) : Prop :=
  ∀ i g p q, e i g = some (p, q) ↔
    ∃ j < z, i = (0, j + 1) ∧ g = k + j % 2 ∧ p = f j ∧ q = f (j + 1)

/-- **The zigzag joins the tours of its places**, and no others. -/
theorem exists_level_of_path [Fintype T] {l : T → T} (hl : ∀ t, l (t + s) = l t)
    (cls : ∀ t t', l t = l t' → ∃ j : ℕ, t' = t + j • s)
    (path : ∀ i < z, (C 0).Adj (f i) (f (i + 1)))
    (inj : ∀ i j, i ≤ z → j ≤ z → l (f i) = l (f j) → i = j) :
    ∀ y ≤ z, ∃ e σ c δ, State (fun i : Fin 3 × ℕ => C i.1) (k + 1) ∅ e σ ∧
      Level (k + 1) ∅ s e σ c δ ∧ Only k f y e ∧ (∀ t t', l t = l t' → c t = c t') ∧
        (∀ i ≤ y, c (f i) = c (f 0)) ∧
          ∀ t, (∀ i ≤ y, l t ≠ l (f i)) → ∀ t', c t = c t' → l t = l t' := by
  intro y
  induction y with
  | zero =>
    exact fun _ => ⟨_, _, l, _, State.start, Level.start hl cls, fun i g p q => by simp,
      fun _ _ h => h, fun i hi => by rw [Nat.le_zero.1 hi], fun _ _ _ h => h⟩
  | succ y ih =>
    intro hy
    obtain ⟨e, σ, c, δ, S, L, O, c1, c2, c3⟩ := ih (by omega)
    have g2 := Nat.mod_lt y two_pos
    have h0 : e ((0 : Fin 3), y + 1) (k + y % 2) = none := by
      by_contra h
      obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨j, hj, h1, -⟩ := (O _ _ _ _).1 h
      have : y + 1 = j + 1 := congrArg Prod.snd h1
      omega
    have new : ∀ i ≤ y, l (f (y + 1)) ≠ l (f i) := fun i hi h => by
      have := inj _ _ (by omega) (by omega) h
      omega
    have ne : c (f y) ≠ c (f (y + 1)) := fun h => new y le_rfl (c3 _ new _ h.symm)
    have fne : ∀ {i j}, i ≤ z → j ≤ z → i ≠ j → f i ≠ f j := fun hi hj h h' =>
      h (inj _ _ hi hj (by rw [h']))
    obtain ⟨σ', δ', S', L'⟩ := L.join_of S (r := ((0 : Fin 3), y + 1)) (g := k + y % 2) (by omega)
      h0 (p := f y) (q := f (y + 1)) (fun i _ p' q' h => by
        obtain ⟨j, hj, -, h2, rfl, rfl⟩ := (O _ _ _ _).1 h
        refine ⟨fne ?_ ?_ ?_, fne ?_ ?_ ?_, fne ?_ ?_ ?_, fne ?_ ?_ ?_⟩ <;> omega)
      (path y (by omega)) ne
    refine ⟨_, σ', _, δ', S', L', fun i g p q => ?_, fun t t' h => ?_, fun i hi => ?_,
      fun t ht t' h => ?_⟩
    · constructor
      · intro h
        rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩
        · exact ⟨y, by omega, rfl, rfl, rfl, rfl⟩
        · obtain ⟨j, hj, h⟩ := (O _ _ _ _).1 h
          exact ⟨j, by omega, h⟩
      · rintro ⟨j, hj, rfl, rfl, rfl, rfl⟩
        by_cases h : j = y
        · subst h; simp [LayerStages.put]
        · rw [LayerStages.put, ite_eq_right (by simp [h])]
          exact (O _ _ _ _).2 ⟨j, by omega, rfl, rfl, rfl, rfl⟩
    · simp only [glue, c1 t t' h]
    · have h1 := c2 y le_rfl
      simp only [glue]
      rcases Nat.lt_or_ge i (y + 1) with h | h
      · rw [c2 i (by omega), c2 0 (Nat.zero_le _)]
      · obtain rfl : i = y + 1 := by omega
        rw [ite_eq_left rfl, h1]
        split_ifs <;> rfl
    · exact glue_apart (l := l) (c := c) (c3 t fun i hi => ht i (by omega)) (ht y (by omega))
        (ht (y + 1) le_rfl) t' h

end window

/-! ### The other gaps -/

section rest

variable [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T} {f : ℕ → T} {z : ℕ}
  {W : Finset T} {e : Fin 3 × ℕ → ℕ → Option (T × T)}
  {σ : (Fin (k + 1 + 1) × T) × Bool → (Fin (k + 1 + 1) × T) × Bool}

/-- One tour is left. The cycle 0 has the zigzag along `f` in the two last gaps, with its places in
`W`. Its other edges are not next to those of the zigzag. -/
structure Rest (C : Fin 3 → SimpleGraph T) (k : ℕ) (s : T) (f : ℕ → T) (z : ℕ) (W : Finset T)
    (e : Fin 3 × ℕ → ℕ → Option (T × T))
    (σ : (Fin (k + 1 + 1) × T) × Bool → (Fin (k + 1 + 1) × T) × Bool) : Prop where
  state : State (fun i : Fin 3 × ℕ => C i.1) (k + 1) ∅ e σ
  one : One (up (k + 1) s) σ
  turns : Turns e
  only : ∀ i g p q, i.2 ≠ 0 → (e i g = some (p, q) ↔
    ∃ j < z, i = (0, j + 1) ∧ g = k + j % 2 ∧ p = f j ∧ q = f (j + 1))
  top : ∀ ρ, e (ρ, 0) (k + 1) = none
  zero : e (0, 0) k = none
  off : ∀ g p q, e (0, 0) g = some (p, q) →
    ∃ b, (b = p ∨ b = q) ∧ b ∉ W ∧ b ∉ W.image (· + s)

/-- **Two gaps filled**, by the cycle `ρ`. -/
theorem Rest.fill_two (H : Rest C k s f z W e σ) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (hW : ∀ j ≤ z, f j ∈ W) (size : 3 * W.card + 28 < Fintype.card T) {ρ : Fin 3} {g : ℕ}
    (hg : g + 1 < k + 1) (hρ : ρ = 0 → g + 1 < k)
    (h0 : e (ρ, 0) g = none) (h0' : e (ρ, 0) (g + 1) = none) :
    ∃ e' σ', Rest C k s f z W e' σ' ∧
      (∀ i j, i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 → e' i j = e i j) ∧
        e' (ρ, 0) g ≠ none ∧ e' (ρ, 0) (g + 1) ≠ none := by
  let P := (Finset.univ.erase ρ).biUnion fun ρ' => ends (e (ρ', 0) g) ∪ ends (e (ρ', 0) (g + 1))
  have cP : P.card ≤ 2 * 4 := by
    have h : P.card ≤ (Finset.univ.erase ρ).card * 4 := Finset.card_biUnion_le_card_mul _ _ _
      fun i _ => (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
    rwa [Finset.card_erase_of_mem (Finset.mem_univ ρ), Finset.card_univ, Fintype.card_fin] at h
  have inP : ∀ {ρ' j}, ρ' ≠ ρ → j = g ∨ j = g + 1 → ends (e (ρ', 0) j) ⊆ P := by
    rintro ρ' j h (rfl | rfl) y hy <;>
      refine Finset.mem_biUnion.2 ⟨ρ', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, ?_⟩
    exacts [Finset.mem_union_left _ hy, Finset.mem_union_right _ hy]
  let E₀ := ends (e (ρ, 0) (g + 2)) ∪ ends (e (ρ, 0) (g - 1))
  have cE : E₀.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
  have inE : ∀ {j}, j = g + 2 ∨ g = j + 1 → ends (e (ρ, 0) j) ⊆ E₀ := by
    rintro j (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right]
  -- an edge of the zigzag
  have win : ∀ {i j}, i.2 ≠ 0 → e i j ≠ none → i.1 = 0 ∧ k ≤ j ∧ ends (e i j) ⊆ W := by
    intro i j hi h
    obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨a, ha, h1, h2, rfl, rfl⟩ := (H.only _ _ _ _ hi).1 h
    refine ⟨by rw [h1], by omega, ?_⟩
    rw [h]
    intro y hy
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [hW _ ha.le, hW _ ha]
  obtain ⟨F, E, card, hF, hE, hEW⟩ : ∃ F E : Finset T, 3 * F.card + E.card < Fintype.card T ∧
      (∀ i j, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → ends (e i j) ⊆ F) ∧
      (∀ i j, i.1 = ρ → j = g + 2 ∨ g = j + 1 → ends (e i j) ⊆ E) ∧
        (ρ = 0 → W ⊆ E ∧ W.image (· + s) ⊆ E) := by
    by_cases h : ρ = 0
    · have cI : (W.image (· + s)).card ≤ W.card := Finset.card_image_le
      have c1 := Finset.card_union_le E₀ (W ∪ W.image (· + s))
      have c2 := Finset.card_union_le W (W.image (· + s))
      refine ⟨P, E₀ ∪ (W ∪ W.image (· + s)), by omega, fun i j hi hj => ?_, fun i j hi hj => ?_,
        fun _ => ⟨Finset.subset_union_left.trans Finset.subset_union_right,
          Finset.subset_union_right.trans Finset.subset_union_right⟩⟩
      · obtain ⟨ρ', a⟩ := i
        by_cases ha : a = 0
        · subst ha
          exact inP (fun h => hi (by rw [h])) hj
        · by_cases h' : e (ρ', a) j = none
          · simp [h', ends]
          · have := (win (i := (ρ', a)) ha h').2.1
            have := hρ h
            omega
      · obtain ⟨ρ', a⟩ := i
        obtain rfl : ρ' = ρ := hi
        by_cases ha : a = 0
        · subst ha
          exact (inE hj).trans Finset.subset_union_left
        · by_cases h' : e (ρ', a) j = none
          · simp [h', ends]
          · exact (win (i := (ρ', a)) ha h').2.2.trans
              (Finset.subset_union_left.trans Finset.subset_union_right)
    · have c1 := Finset.card_union_le W P
      refine ⟨W ∪ P, E₀, by omega, fun i j hi hj => ?_, fun i j hi hj => ?_,
        fun h' => absurd h' h⟩
      · obtain ⟨ρ', a⟩ := i
        by_cases ha : a = 0
        · subst ha
          exact (inP (fun h => hi (by rw [h])) hj).trans Finset.subset_union_right
        · by_cases h' : e (ρ', a) j = none
          · simp [h', ends]
          · exact (win (i := (ρ', a)) ha h').2.2.trans Finset.subset_union_left
      · obtain ⟨ρ', a⟩ := i
        obtain rfl : ρ' = ρ := hi
        by_cases ha : a = 0
        · subst ha
          exact inE hj
        · by_cases h' : e (ρ', a) j = none
          · simp [h', ends]
          · exact absurd (win (i := (ρ', a)) ha h').1 h
  obtain ⟨e', σ', S', h1', u', old, u, b, w, -, bE, n1, n2⟩ :=
    H.state.fill_middle H.one H.turns (deg ρ) hg card hF hE h0 h0'
  refine ⟨e', σ', ⟨S', h1', u', fun i j p q hi => ?_, fun ρ' => ?_, ?_, fun j p q h => ?_⟩, old,
    by simp [n1], by simp [n2]⟩
  · rw [old i j (Or.inl (by rintro rfl; exact hi rfl))]
    exact H.only i j p q hi
  · rw [old _ _ (Or.inr ⟨by omega, by omega⟩)]
    exact H.top ρ'
  · rw [old _ _ ?_]
    · exact H.zero
    · by_cases h : ρ = 0
      · have := hρ h
        exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl fun h' => h (congrArg Prod.fst h').symm
  · by_cases h' : ((0 : Fin 3), 0) ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1
    · rw [old _ _ h'] at h
      exact H.off j p q h
    · push Not at h'
      obtain ⟨h1, h2⟩ := h'
      obtain rfl : 0 = ρ := congrArg Prod.fst h1
      obtain ⟨e1, e2⟩ := hEW rfl
      refine ⟨b, ?_, fun h => bE (e1 h), fun h => bE (e2 h)⟩
      by_cases h3 : j = g
      · rw [h3, n1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr h.2
      · rw [h2 h3, n2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl h.1

/-- **Gaps filled two at a time**, by the cycle `ρ`, from the gap `g` on. -/
theorem Rest.fill_run (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (hW : ∀ j ≤ z, f j ∈ W) (size : 3 * W.card + 28 < Fintype.card T) {ρ : Fin 3} (n : ℕ) :
    ∀ {g : ℕ} {e : Fin 3 × ℕ → ℕ → Option (T × T)}
      {σ : (Fin (k + 1 + 1) × T) × Bool → (Fin (k + 1 + 1) × T) × Bool}, Rest C k s f z W e σ →
      g + 2 * n ≤ k + 1 → (ρ = 0 → g + 2 * n ≤ k) →
      (∀ j, g ≤ j → j < g + 2 * n → e (ρ, 0) j = none) →
      ∃ e' σ', Rest C k s f z W e' σ' ∧
        (∀ i j, i ≠ (ρ, 0) ∨ j < g ∨ g + 2 * n ≤ j → e' i j = e i j) ∧
          ∀ j, g ≤ j → j < g + 2 * n → e' (ρ, 0) j ≠ none := by
  induction n with
  | zero => exact fun {g e σ} H _ _ _ => ⟨e, σ, H, fun _ _ _ => rfl, fun j _ _ => by omega⟩
  | succ n ih =>
    intro g e σ H hg hρ h0
    obtain ⟨e₁, σ₁, H₁, z₁, a₁, b₁⟩ := H.fill_two deg hW size (ρ := ρ) (g := g) (by omega)
      (fun h => by have := hρ h; omega) (h0 _ le_rfl (by omega)) (h0 _ (by omega) (by omega))
    obtain ⟨e₂, σ₂, H₂, z₂, a₂⟩ := ih (g := g + 2) H₁ (by omega)
      (fun h => by have := hρ h; omega) fun j h1 h2 => by
        rw [z₁ _ _ (Or.inr (by omega)), h0 _ (by omega) (by omega)]
    refine ⟨e₂, σ₂, H₂, fun i j h => ?_, fun j h1 h2 => ?_⟩
    · rw [z₂ i j (h.imp_right (by omega)), z₁ i j (h.imp_right (by omega))]
    · rcases Nat.lt_or_ge j (g + 2) with h | h
      · rw [z₂ _ _ (Or.inr (Or.inl h))]
        obtain rfl | rfl : j = g ∨ j = g + 1 := by omega
        exacts [a₁, b₁]
      · exact a₂ j h (by omega)

/-- **All the other gaps.** The cycle `ρ` has an edge in the gaps before `lo ρ`, and none from there
on but for the zigzag. The number of gaps left is even for each cycle. -/
theorem Rest.fill_all (H : Rest C k s f z W e σ) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (hW : ∀ j ≤ z, f j ∈ W) (size : k = 0 ∨ 3 * W.card + 28 < Fintype.card T)
    {lo : Fin 3 → ℕ} (h0 : lo 0 ≤ k ∧ Even (k - lo 0))
    (h1 : ∀ ρ, ρ ≠ 0 → lo ρ ≤ k + 1 ∧ Even (k + 1 - lo ρ))
    (he : ∀ ρ g, e (ρ, 0) g ≠ none ↔ g < lo ρ) :
    ∃ e₂ σ₂, Rest C k s f z W e₂ σ₂ ∧ (∀ g < k, e₂ (0, 0) g ≠ none) ∧
      ∀ ρ, ρ ≠ 0 → ∀ g < k + 1, e₂ (ρ, 0) g ≠ none := by
  rcases size with rfl | size
  · refine ⟨e, σ, H, fun g hg => by omega, fun ρ hρ g hg => (he ρ g).2 ?_⟩
    obtain ⟨h2, j, hj⟩ := h1 ρ hρ
    omega
  obtain ⟨a, ha⟩ := h0.2
  obtain ⟨b, hb⟩ := (h1 1 (by decide)).2
  obtain ⟨c, hc⟩ := (h1 2 (by decide)).2
  have b1 := (h1 1 (by decide)).1
  have c1 := (h1 2 (by decide)).1
  have no : ∀ ρ g, lo ρ ≤ g → e (ρ, 0) g = none := fun ρ g h => by
    by_contra h'
    have := (he ρ g).1 h'
    omega
  obtain ⟨e₁, σ₁, H₁, z₁, f₁⟩ := Rest.fill_run deg hW size (ρ := 0) a H (g := lo 0) (by omega)
    (by omega) fun j hj _ => no 0 j hj
  obtain ⟨e₂, σ₂, H₂, z₂, f₂⟩ := Rest.fill_run deg hW size (ρ := 1) b H₁ (g := lo 1) (by omega)
    (fun h => absurd h (by decide)) fun j hj _ => by
      rw [z₁ _ _ (Or.inl (by simp))]; exact no 1 j hj
  obtain ⟨e₃, σ₃, H₃, z₃, f₃⟩ := Rest.fill_run deg hW size (ρ := 2) c H₂ (g := lo 2) (by omega)
    (fun h => absurd h (by decide)) fun j hj _ => by
      rw [z₂ _ _ (Or.inl (by simp)), z₁ _ _ (Or.inl (by simp))]; exact no 2 j hj
  refine ⟨e₃, σ₃, H₃, fun g hg => ?_, fun ρ hρ g hg => ?_⟩
  · rw [z₃ _ _ (Or.inl (by simp)), z₂ _ _ (Or.inl (by simp))]
    rcases Nat.lt_or_ge g (lo 0) with h | h
    · rw [z₁ _ _ (Or.inr (Or.inl h))]; exact (he 0 g).2 h
    · exact f₁ g h (by omega)
  · obtain rfl | rfl : ρ = 1 ∨ ρ = 2 := by omega
    · rw [z₃ _ _ (Or.inl (by simp))]
      rcases Nat.lt_or_ge g (lo 1) with h | h
      · rw [z₂ _ _ (Or.inr (Or.inl h)), z₁ _ _ (Or.inl (by simp))]; exact (he 1 g).2 h
      · exact f₂ g h (by omega)
    · rcases Nat.lt_or_ge g (lo 2) with h | h
      · rw [z₃ _ _ (Or.inr (Or.inl h)), z₂ _ _ (Or.inl (by simp)), z₁ _ _ (Or.inl (by simp))]
        exact (he 2 g).2 h
      · exact f₃ g h (by omega)

/-- **All gaps filled**: four Hamilton cycles. -/
theorem Rest.isHamiltonDecomposableInto (H : Rest C k s f z W e σ) {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hs : s ≠ 0) (hW : ∀ j ≤ z, f j ∈ W)
    (z1 : 1 ≤ z) (path : ∀ i < z, (C 0).Adj (f i) (f (i + 1)))
    (shift : ∀ i < z, (C 0).Adj (f i + s) (f (i + 1) + s))
    (inj : ∀ i j, i ≤ z → j ≤ z → f i = f j → i = j)
    (apart : ∀ i j, i ≤ z → j ≤ z → f i ≠ f j + s)
    (par : z % 2 = 1 ∨ ∃ φ N, IsRun (C 0) φ N ∧ Dir φ N (f 1) (f 2) ∧
      ((k + 1) % 2 = 0 ∧ Dir φ N (f 1 + s) (f 2 + s) ∨
        (k + 1) % 2 = 1 ∧ Dir φ N (f 2 + s) (f 1 + s)))
    (full₀ : ∀ g < k, e (0, 0) g ≠ none)
    (full : ∀ ρ, ρ ≠ 0 → ∀ g < k + 1, e (ρ, 0) g ≠ none) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have win : ∀ {i g p q}, i.2 ≠ 0 → e i g = some (p, q) →
      ∃ j < z, i = (0, j + 1) ∧ g = k + j % 2 ∧ p = f j ∧ q = f (j + 1) :=
    fun hi h => (H.only _ _ _ _ hi).1 h
  have last : ∀ {i p q}, e i (k + 1) = some (p, q) →
      ∃ j < z, i = (0, j + 1) ∧ p = f j ∧ q = f (j + 1) := by
    rintro ⟨ρ, a⟩ p q h
    by_cases ha : a = 0
    · subst ha; rw [H.top] at h; cases h
    · obtain ⟨j, hj, h1, -, h2, h3⟩ := win ha h
      exact ⟨j, hj, h1, h2, h3⟩
  refine H.state.isHamiltonDecomposableInto_around (π := Prod.fst) hC hd (by omega)
    (Or.inl hs) H.turns (fun i p q h => ?_) (fun i i' p q p' q' hi h h' => ?_) H.one fun ρ => ?_
  · obtain ⟨j, hj, rfl, rfl, rfl⟩ := last h
    exact shift j hj
  · obtain ⟨j, hj, rfl, rfl, rfl⟩ := last h
    obtain ⟨ρ', a⟩ := i'
    obtain rfl : 0 = ρ' := hi
    by_cases ha : a = 0
    · subst ha
      obtain ⟨b, hb, -, bW⟩ := H.off _ _ _ h'
      intro eq
      have h1 : f j + s ∈ W.image (· + s) := Finset.mem_image_of_mem _ (hW j hj.le)
      have h2 : f (j + 1) + s ∈ W.image (· + s) := Finset.mem_image_of_mem _ (hW _ hj)
      rcases Sym2.eq_iff.1 eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with rfl | rfl <;>
        exact bW (by assumption)
    · obtain ⟨j', hj', -, -, rfl, rfl⟩ := win ha h'
      intro eq
      rcases Sym2.eq_iff.1 eq with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [apart _ _ (by omega) (by omega) h1.symm, apart _ _ (by omega) (by omega) h1.symm]
  · by_cases hρ : ρ = 0
    · subst hρ
      have ex : ∀ g, ∃ p q, g < k → e (0, 0) g = some (p, q) := fun g => by
        by_cases h : g < k
        · obtain ⟨⟨p, q⟩, h'⟩ := Option.ne_none_iff_exists'.1 (full₀ g h)
          exact ⟨p, q, fun _ => h'⟩
        · exact ⟨0, 0, fun h' => absurd h' h⟩
      choose p q hpq using ex
      have adj : ∀ g < k, (C 0).Adj (p g) (q g) := fun g hg => H.state.adj (hpq g hg)
      -- an edge next to an inner place of a path in `W'` is on the path
      have key : ∀ {W' : Finset T} {h : ℕ → T}, (∀ j ≤ z, h j ∈ W') →
          (∀ i < z, (C 0).Adj (h i) (h (i + 1))) → (∀ i j, i ≤ z → j ≤ z → h i = h j → i = j) →
          ∀ g < k, (∃ b, (b = p g ∨ b = q g) ∧ b ∉ W') → ∀ t, t = p g ∨ t = q g →
            ∀ i, 0 < i → i < z → t ≠ h i := by
        rintro W' h hW' path' inj' g hg ⟨b, hb, bW⟩ t ht i i0 hi rfl
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hb' : b ≠ h (i + 1) := fun h' => bW (h' ▸ hW' _ hi.le)
        have ab : (C 0).Adj (h (i + 1)) b := by
          rcases hb with rfl | rfl <;> rcases ht with ht | ht
          · exact absurd ht.symm hb'
          · rw [ht]; exact (adj g hg).symm
          · rw [ht]; exact adj g hg
          · exact absurd ht.symm hb'
        rcases eq_or_of_two (deg 0) (path' i (by omega)).symm (path' (i + 1) hi) (fun h' => by
          have := inj' _ _ (by omega) (by omega) h'
          omega) ab with h' | h'
        exacts [bW (h' ▸ hW' _ (by omega)), bW (h' ▸ hW' _ (by omega))]
      have B : Beside (C 0) k s p q f z := by
        refine ⟨deg 0, path, shift, inj, apart, fun g hg t ht i j i0 hi => ?_⟩
        obtain ⟨b, hb, b1, b2⟩ := H.off _ _ _ (hpq g hg)
        have k1 := key hW path inj g hg ⟨b, hb, b1⟩ t ht i i0 hi
        have k2 := key (h := fun j => f j + s) (fun j hj => Finset.mem_image_of_mem _ (hW j hj))
          shift (fun i j hi hj h => inj i j hi hj (add_right_cancel h)) g hg ⟨b, hb, b2⟩ t ht i i0
          hi
        unfold rail
        split_ifs
        · exact ⟨fun h => by have := ((pt_inj (by omega) (by omega)).1 h).1; omega,
            fun h => k1 ((pt_inj (by omega) (by omega)).1 h).2⟩
        · exact ⟨fun h => k2 ((pt_inj (by omega) (by omega)).1 h).2,
            fun h => by have := ((pt_inj (by omega) (by omega)).1 h).1; omega⟩
      refine (B.connected (hC 0) adj z1 le_rfl par).mono (ladder_le (fun g hg => ⟨⟨_, rfl,
        hpq g hg⟩, ?_⟩) (fun j hj => ⟨(0, j + 1), rfl, (H.only _ _ _ _ (by simp)).2
          ⟨j, hj, rfl, rfl, rfl, rfl⟩⟩) ?_ fun i g p' q' h => (H.state.adj h).ne)
      · rintro ⟨ρ, a⟩ p' q' hi h
        obtain rfl : ρ = 0 := hi
        by_cases ha : a = 0
        · subst ha
          rw [hpq g hg] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
        · obtain ⟨j, -, -, h1, -⟩ := win ha h
          omega
      · rintro ⟨ρ, a⟩ g p' q' hi hg h
        obtain rfl : ρ = 0 := hi
        by_cases ha : a = 0
        · subst ha
          have : g ≤ k + 1 := H.state.small h
          obtain rfl | rfl : g = k ∨ g = k + 1 := by omega
          · rw [H.zero] at h; cases h
          · rw [H.top] at h; cases h
        · obtain ⟨j, hj, -, h1, h2, h3⟩ := win ha h
          exact ⟨j, hj, h1, h2, h3⟩
    · refine connected_around_of (fun i hi => ?_) (fun i g p q _ h => (H.state.adj h).ne)
        (connected_single (hC ρ) (by omega) fun g hg => ?_)
      · by_contra h
        obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
        obtain ⟨j, -, rfl, -⟩ := last h
        exact hρ hi.symm
      · obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (full ρ hρ g hg)
        refine ⟨p, q, H.state.adj h, ⟨_, rfl, h⟩, ?_⟩
        rintro ⟨ρ', a⟩ p' q' rfl h'
        by_cases ha : a = 0
        · subst ha
          rw [h] at h'
          simp only [Option.some.injEq, Prod.mk.injEq] at h'
          exact ⟨h'.1.symm, h'.2.symm⟩
        · obtain ⟨j, -, h1, -⟩ := win ha h'
          exact absurd (congrArg Prod.fst h1) hρ

/-- **The zigzag, and one or two exchanges in the first gap, leave one tour.** The path `f` meets
all tours but that of `p`. If the layers are an odd number, the cycle 0 joins this tour. If it is
even, the cycle 1 does, and the cycle 2 makes an exchange at an edge `u w` whose two ends are passed
in the same direction: they have the same colour `κ`, where each join is between two colours. -/
theorem exists_rest {l : T → T} (cls : ∀ t t', l t = l t' ↔ ∃ j : ℕ, t' = t + j • s)
    (path : ∀ i < z, (C 0).Adj (f i) (f (i + 1)))
    (inj : ∀ i j, i ≤ z → j ≤ z → l (f i) = l (f j) → i = j) {p q : T}
    (hp : ∀ i ≤ z, l p ≠ l (f i)) (cover : ∀ t, l t = l p ∨ ∃ i ≤ z, l t = l (f i))
    (pq : l p ≠ l q)
    (start : Odd k ∧ (C 0).Adj p q ∨ Even k ∧ (C 1).Adj p q ∧ (∀ i ≤ z, q ≠ f i) ∧
      ∃ κ : T → Bool, (∀ t, κ (t + s) = κ t) ∧ (∀ i < z, κ (f i) ≠ κ (f (i + 1))) ∧ κ p ≠ κ q ∧
        ∃ u w, (C 2).Adj u w ∧ κ u = κ w ∧ (∀ i ≤ z, u ≠ f i ∧ w ≠ f i) ∧
          u ≠ p ∧ u ≠ q ∧ w ≠ p ∧ w ≠ q) :
    ∃ e σ, Rest C k s f z ((Finset.range (z + 1)).image f) e σ ∧
      ∀ ρ g, e (ρ, 0) g ≠ none ↔ g = 0 ∧ (ρ = 0 ↔ Odd k) ∧ (ρ ≠ 0 → Even k) := by
  have hl : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  obtain ⟨e, σ, c, δ, S, L, O, c1, c2, c3⟩ := exists_level_of_path (C := C) (k := k) hl
    (fun t t' => (cls t t').1) path inj z le_rfl
  have cpq : c p ≠ c q := fun h => pq (c3 p hp q h)
  have cq : c q = c (f 0) := by
    rcases cover q with h | ⟨i, hi, h⟩
    exacts [absurd h.symm pq, (c1 _ _ h).trans (c2 i hi)]
  have glued : ∀ t t', glue c p q t = glue c p q t' := by
    have h : ∀ t, glue c p q t = c p := fun t => by
      simp only [glue]
      rcases cover t with h | ⟨i, hi, h⟩
      · rw [c1 _ _ h]; split_ifs <;> rfl
      · rw [ite_eq_left ((c1 _ _ h).trans ((c2 i hi).trans cq.symm))]
    exact fun t t' => (h t).trans (h t').symm
  have none₀ : ∀ ρ g, e (ρ, 0) g = none := fun ρ g => by
    by_contra h
    obtain ⟨⟨a, b⟩, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨j, -, h, -⟩ := (O _ _ _ _).1 h
    simp at h
  have pf : ∀ i ≤ z, p ≠ f i := fun i hi h => hp i hi (by rw [h])
  have inW : ∀ {t}, t ∈ (Finset.range (z + 1)).image f → ∃ i ≤ z, t = f i := fun h => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i, by have := Finset.mem_range.1 hi; omega, rfl⟩
  have fne : ∀ {i j}, i ≤ z → j ≤ z → i ≠ j → f i ≠ f j := fun hi hj h h' =>
    h (inj _ _ hi hj (by rw [h']))
  -- two edges of the zigzag, one after the other
  have turn₀ : ∀ i i' g a b a' b', e i g = some (a, b) → e i' (g + 1) = some (a', b') →
      s(a, b) ≠ s(a', b') := by
    intro i i' g a b a' b' h h' eq
    obtain ⟨j, hj, -, h1, rfl, rfl⟩ := (O _ _ _ _).1 h
    obtain ⟨j', hj', -, h1', rfl, rfl⟩ := (O _ _ _ _).1 h'
    rcases Sym2.eq_iff.1 eq with ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact fne (by omega) (by omega) (by omega) h2
    · by_cases h4 : j = j' + 1
      · exact fne (by omega) (by omega) (by omega) h3
      · exact fne (by omega) (by omega) h4 h2
  rcases start with ⟨hk, adj⟩ | ⟨hk, adj, qf, κ, κs, κf, κpq, u, w, uw, κuw, uwf, up, uq, wp, wq⟩
  · have k1 : 1 ≤ k := hk.pos
    have empty : ∀ i, e i 0 = none := fun i => by
      by_contra h
      obtain ⟨⟨a, b⟩, h⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨j, -, -, h, -⟩ := (O _ _ _ _).1 h
      omega
    obtain ⟨σ', δ', S', L'⟩ := L.join_of S (r := ((0 : Fin 3), 0)) (g := 0) (by omega) (empty _)
      (p := p) (q := q) (fun i _ p' q' h => by rw [empty] at h; cases h) adj cpq
    refine ⟨_, σ', ⟨S', L'.one (count_le_one.2 glued), fun i i' g a b a' b' hi h h' => ?_,
      fun i g a b hi => ?_, fun ρ => ?_, ?_, fun g a b h => ?_⟩, fun ρ g => ?_⟩
    · rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩ <;>
        rcases put_eq h' with ⟨-, h2, -⟩ | ⟨-, h'⟩
      · omega
      · obtain ⟨j, hj, -, -, rfl, rfl⟩ := (O _ _ _ _).1 h'
        intro eq
        rcases Sym2.eq_iff.1 eq with ⟨h1, -⟩ | ⟨h1, -⟩
        exacts [pf _ (by omega) h1, pf _ (by omega) h1]
      · omega
      · exact turn₀ _ _ _ _ _ _ _ h h'
    · rw [LayerStages.put, ite_eq_right (by rintro ⟨rfl, -⟩; exact hi rfl)]
      exact O i g a b
    · rw [LayerStages.put, ite_eq_right (by omega), none₀]
    · rw [LayerStages.put, ite_eq_right (by omega), none₀]
    · rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · refine ⟨a, Or.inl rfl, fun h => ?_, fun h => ?_⟩
        · obtain ⟨i, hi, h⟩ := inW h
          exact pf i hi h
        · obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
          obtain ⟨i, hi, rfl⟩ := inW ht
          exact hp i hi (by rw [← h, hl])
      · rw [none₀] at h; cases h
    · rw [put_ne_none, none₀]
      have := Nat.not_even_iff_odd.2 hk
      simp only [Prod.mk.injEq, and_true, ne_eq, not_true_eq_false, or_false, hk, iff_true, this,
        imp_false, not_not]
      tauto
  · obtain ⟨σ', δ', S', L'⟩ := L.join_of S (r := ((1 : Fin 3), 0)) (g := 0) (by omega) (none₀ _ _)
      (p := p) (q := q) (fun i _ p' q' h => by
        obtain ⟨j, hj, -, -, rfl, rfl⟩ := (O _ _ _ _).1 h
        exact ⟨pf _ hj.le, pf _ hj, qf _ hj.le, qf _ hj⟩) adj cpq
    set e' := LayerStages.put e ((1 : Fin 3), 0) 0 p q with he'
    have old : ∀ {i g a b}, e i g = some (a, b) → e' i g = some (a, b) := fun {i g a b} h => by
      rw [he', LayerStages.put, ite_eq_right ?_, h]
      rintro ⟨rfl, -⟩
      rw [none₀] at h; cases h
    -- the directions follow the colours
    let ε : T → Bool := fun t => δ' t ^^ κ t
    have εs : ∀ t, ε (t + s) = ε t := fun t => by simp only [ε, L'.dir, κs]
    have εc : ∀ {t t'}, l t = l t' → ε t = ε t' := eq_of_label cls εs
    have step : ∀ {i g a b}, e' i g = some (a, b) → κ a ≠ κ b → ε a = ε b := fun h h' => by
      have := (L'.entry h).2
      revert this h'
      simp only [ε]
      generalize δ' _ = x, δ' _ = y, κ _ = x', κ _ = y'
      revert x y x' y'
      decide
    have εf : ∀ i ≤ z, ε (f i) = ε (f 0) := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        rw [← ih (by omega)]
        exact (step (old ((O (0, i + 1) (k + i % 2) _ _).2 ⟨i, hi, rfl, rfl, rfl, rfl⟩))
          (κf i hi)).symm
    have εq : ε q = ε (f 0) := by
      rcases cover q with h | ⟨i, hi, h⟩
      exacts [absurd h.symm pq, (εc h).trans (εf i hi)]
    have εp : ε p = ε (f 0) :=
      (step (i := (1, 0)) (g := 0) (by simp [he', LayerStages.put]) κpq).trans εq
    have εa : ∀ t, ε t = ε (f 0) := fun t => by
      rcases cover t with h | ⟨i, hi, h⟩
      exacts [(εc h).trans εp, (εc h).trans (εf i hi)]
    have eq : δ' u = δ' w := by
      have := (εa u).trans (εa w).symm
      simpa only [ε, κuw, Bool.xor_left_inj] using this
    have n2 : ∀ g, e' (2, 0) g = none := fun g => by
      rw [he', LayerStages.put, ite_eq_right (by simp), none₀]
    have away : ∀ i, i ≠ ((2 : Fin 3), 0) → ∀ p' q', e' i 0 = some (p', q') →
        u ≠ p' ∧ u ≠ q' ∧ w ≠ p' ∧ w ≠ q' := fun i _ p' q' h => by
      rcases put_eq h with ⟨-, -, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨up, uq, wp, wq⟩
      · obtain ⟨j, hj, -, -, rfl, rfl⟩ := (O _ _ _ _).1 h
        exact ⟨(uwf _ hj.le).1, (uwf _ hj).1, (uwf _ hj.le).2, (uwf _ hj).2⟩
    obtain ⟨w1, w2⟩ := S'.whole_pair_of (n2 0) away (by omega)
    have get : ∀ {i g a b}, LayerStages.put e' ((2 : Fin 3), 0) 0 u w i g = some (a, b) →
        i.2 = 0 ∧ i.1 ≠ 0 ∧ g = 0 ∨ e i g = some (a, b) := fun h => by
      rcases put_eq h with ⟨rfl, rfl, -⟩ | ⟨-, h⟩
      · exact Or.inl ⟨rfl, by simp, rfl⟩
      · rcases put_eq h with ⟨rfl, rfl, -⟩ | ⟨-, h⟩
        exacts [Or.inl ⟨rfl, by simp, rfl⟩, Or.inr h]
    refine ⟨_, _, ⟨S'.put_of (n2 0) away (by omega) uw (by simp) fun g' p' q' _ h => (by
      rw [n2] at h; cases h), L'.neutral S' (by omega) w1 w2 uw.ne eq glued,
      fun i i' g a b a' b' hi h h' => ?_, fun i g a b hi => ⟨fun h => ?_, fun h => ?_⟩,
      fun ρ => ?_, ?_, fun g a b h => ?_⟩, fun ρ g => ?_⟩
    · rcases get h with ⟨-, h1, -⟩ | h <;> rcases get h' with ⟨-, h2, h3⟩ | h'
      · omega
      · obtain ⟨j, -, h3, -⟩ := (O _ _ _ _).1 h'
        exact absurd (hi.trans (congrArg Prod.fst h3)) h1
      · omega
      · exact turn₀ _ _ _ _ _ _ _ h h'
    · rcases get h with ⟨h1, -⟩ | h
      exacts [absurd h1 hi, (O _ _ _ _).1 h]
    · have ne : ∀ ρ : Fin 3, i ≠ (ρ, 0) := fun ρ h => hi (by rw [h])
      rw [LayerStages.put, ite_eq_right (fun h => ne 2 h.1)]
      exact old ((O _ _ _ _).2 h)
    · rw [LayerStages.put, ite_eq_right (by omega), he', LayerStages.put,
        ite_eq_right (by omega), none₀]
    · rw [LayerStages.put, ite_eq_right (by simp), he', LayerStages.put,
        ite_eq_right (by simp), none₀]
    · rcases get h with ⟨-, h1, -⟩ | h
      · exact absurd rfl h1
      · rw [none₀] at h; cases h
    · have := Nat.not_odd_iff_even.2 hk
      rw [put_ne_none, he', put_ne_none, none₀]
      simp only [Prod.mk.injEq, and_true, ne_eq, not_true_eq_false, or_false, this, iff_false, hk,
        implies_true]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro ⟨rfl, h⟩
        have : ρ = 1 ∨ ρ = 2 := by omega
        tauto

/-- **One cycle joins the tours next to the last layer.** The path `f` of `z` steps on the cycle 0
meets all tours but that of `p`, and the step `s` takes it to another path of this cycle. See
`exists_rest` for the edges `p q` and `u w`. -/
theorem isHamiltonDecomposableInto_of_path {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hs : s ≠ 0) {l : T → T}
    (cls : ∀ t t', l t = l t' ↔ ∃ j : ℕ, t' = t + j • s) (z1 : 1 ≤ z)
    (size : k = 0 ∨ 3 * z + 31 < Fintype.card T)
    (path : ∀ i < z, (C 0).Adj (f i) (f (i + 1)))
    (shift : ∀ i < z, (C 0).Adj (f i + s) (f (i + 1) + s))
    (inj : ∀ i j, i ≤ z → j ≤ z → l (f i) = l (f j) → i = j) {p q : T}
    (hp : ∀ i ≤ z, l p ≠ l (f i)) (cover : ∀ t, l t = l p ∨ ∃ i ≤ z, l t = l (f i))
    (pq : l p ≠ l q)
    (par : z % 2 = 1 ∨ ∃ φ N, IsRun (C 0) φ N ∧ Dir φ N (f 1) (f 2) ∧
      ((k + 1) % 2 = 0 ∧ Dir φ N (f 1 + s) (f 2 + s) ∨
        (k + 1) % 2 = 1 ∧ Dir φ N (f 2 + s) (f 1 + s)))
    (start : Odd k ∧ (C 0).Adj p q ∨ Even k ∧ (C 1).Adj p q ∧ (∀ i ≤ z, q ≠ f i) ∧
      ∃ κ : T → Bool, (∀ t, κ (t + s) = κ t) ∧ (∀ i < z, κ (f i) ≠ κ (f (i + 1))) ∧ κ p ≠ κ q ∧
        ∃ u w, (C 2).Adj u w ∧ κ u = κ w ∧ (∀ i ≤ z, u ≠ f i ∧ w ≠ f i) ∧
          u ≠ p ∧ u ≠ q ∧ w ≠ p ∧ w ≠ q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  obtain ⟨e, σ, H, he⟩ := exists_rest cls path inj hp cover pq start
  have hW : ∀ j ≤ z, f j ∈ (Finset.range (z + 1)).image f := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
  have cW : ((Finset.range (z + 1)).image f).card ≤ z + 1 :=
    Finset.card_image_le.trans (by simp)
  have parity : Odd k ∨ Even k := (Nat.even_or_odd k).symm
  obtain ⟨e₂, σ₂, H₂, f₀, f₁⟩ := H.fill_all deg hW (size.imp_right fun h => by omega)
    (lo := fun ρ => if (ρ = 0 ↔ Odd k) then 1 else 0) (by
      rcases parity with h | h
      · obtain ⟨a, rfl⟩ := h
        simp
      · simpa [Nat.not_odd_iff_even.2 h] using h) (fun ρ hρ => by
      rcases parity with h | h
      · simp [h, hρ, h.add_one]
      · simpa [Nat.not_odd_iff_even.2 h, hρ] using h) fun ρ g => by
      rw [he]
      rcases parity with h | h
      · have := Nat.not_even_iff_odd.2 h
        simp only [h, iff_true, this, imp_false, not_not]
        split_ifs with h1 <;> simp [h1]
      · have := Nat.not_odd_iff_even.2 h
        simp only [h, this, iff_false, implies_true, and_true]
        split_ifs with h1 <;> simp [h1]
  have hl : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  refine H₂.isHamiltonDecomposableInto hC hd hs hW z1 path shift
    (fun i j hi hj h => inj i j hi hj (by rw [h])) (fun i j hi hj h => ?_) par f₀ f₁
  obtain rfl := inj i j hi hj (by rw [h, hl])
  exact hs (by simpa using h)

end rest

/-! ### A step that generates the layer -/

section filled

variable {s b : T}

/-- The multiples of a step `b` that generates the group, modulo those of `s`. -/
theorem nsmul_sub_mem_iff [Finite T] (top : AddSubgroup.zmultiples b = ⊤) (i j : ℕ) :
    j • b - i • b ∈ AddSubgroup.zmultiples s ↔ i ≡ j [MOD (AddSubgroup.zmultiples s).index] := by
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples s)
  have ord : addOrderOf (π b) = (AddSubgroup.zmultiples s).index := by
    have h : AddSubgroup.zmultiples (π b) = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (top ▸ AddSubgroup.mem_top t)
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨j, (map_zsmul π j b).symm⟩
    rw [← Nat.card_zmultiples, h, AddSubgroup.card_top]
    rfl
  rw [← ord, ← nsmul_eq_nsmul_iff_modEq, ← map_nsmul, ← map_nsmul]
  change _ ↔ (QuotientAddGroup.mk (i • b) : T ⧸ AddSubgroup.zmultiples s) =
    QuotientAddGroup.mk (j • b)
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

omit [AddCommGroup T] in
/-- A sum over all places, along a run. -/
theorem sum_run [Fintype T] {D : SimpleGraph T} {g : ℕ → T} {N : ℕ} (R : IsRun D g N)
    (F : T → ℤ) : ∑ i ∈ Finset.range N, F (g i) = ∑ t, F t ∧
      ∑ i ∈ Finset.range N, F (g (i + 1)) = ∑ t, F t := by
  have h : ∑ i ∈ Finset.range N, F (g (i + 1)) = ∑ t, F t := by
    refine Finset.sum_nbij (fun i => g (i + 1)) (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj h => ?_) (fun t _ => ?_) fun _ _ => rfl
    · have hi := Finset.mem_range.1 hi
      have hj := Finset.mem_range.1 hj
      have := R.inj (by omega) (by omega) (by omega) (by omega) h
      omega
    · obtain ⟨i, h1, h2, rfl⟩ := R.surj t
      exact ⟨i - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by
        simp only; rw [Nat.sub_add_cancel h1]⟩
  refine ⟨?_, h⟩
  have h1 := Finset.sum_range_succ (fun i => F (g i)) N
  have h2 := Finset.sum_range_succ' (fun i => F (g i)) N
  rw [R.closed] at h1
  linarith

/-- **An edge with one colour**, away from two places: if the tours are an odd number `n`, with two
colours, and the layer has `5 n` places or more. The two colours have at least 5 places of
difference, and each place taken away spares two edges of the cycle. -/
theorem exists_adj_same_away [Fintype T] (top : AddSubgroup.zmultiples b = ⊤)
    (odd : Odd (AddSubgroup.zmultiples s).index)
    (size : 5 * (AddSubgroup.zmultiples s).index ≤ Fintype.card T) (h3 : 3 ≤ Fintype.card T)
    {D : SimpleGraph T} {g : ℕ → T} {N : ℕ} (R : IsRun D g N) {κ : T → Bool}
    (κs : ∀ t t', t' - t ∈ AddSubgroup.zmultiples s → κ t = κ t') (p q : T) :
    ∃ u w, D.Adj u w ∧ κ u = κ w ∧ u ≠ p ∧ u ≠ q ∧ w ≠ p ∧ w ≠ q := by
  classical
  by_contra no
  set n := (AddSubgroup.zmultiples s).index
  let F : T → ℤ := fun t => if κ t then 1 else -1
  have F1 : ∀ t, F t = 1 ∨ F t = -1 := fun t => by simp only [F]; split_ifs <;> simp
  -- along the run of `b`, the sum is an odd number, repeated
  obtain ⟨o, ho⟩ : n ∣ Fintype.card T := by
    rw [← Nat.card_eq_fintype_card]; exact AddSubgroup.index_dvd_card _
  have o5 : 5 ≤ o := by
    rw [ho, Nat.mul_comm] at size
    exact Nat.le_of_mul_le_mul_left size odd.pos
  have per : ∀ i, F ((n + i) • b) = F (i • b) := fun i => by
    simp only [F]
    rw [κs (i • b) ((n + i) • b) ((nsmul_sub_mem_iff top _ _).2 (by simp [Nat.ModEq, n]))]
  have rep : ∀ o, ∑ i ∈ Finset.range (n * o), F (i • b) =
      o * ∑ i ∈ Finset.range n, F (i • b) := by
    intro o
    induction o with
    | zero => simp
    | succ o ih =>
      have per' : ∀ i, F ((n * o + i) • b) = F (i • b) := fun i => by
        clear ih
        induction o with
        | zero => simp
        | succ o ih => rw [Nat.mul_succ, Nat.add_comm (n * o), Nat.add_assoc, per, ih]
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [per']
      push_cast
      ring
  have par : ∀ n : ℕ, (∑ i ∈ Finset.range n, F (i • b) + n) % 2 = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      rcases F1 (n • b) with h | h <;> rw [h] <;> omega
  have total : ∑ t, F t = o * ∑ i ∈ Finset.range n, F (i • b) := by
    rw [← (sum_run (isRun_nsmul top (by rwa [Nat.card_eq_fintype_card])) F).1,
      Nat.card_eq_fintype_card, ho, rep]
  have big : 5 ≤ |∑ t, F t| := by
    rw [total, abs_mul]
    have h1 : 1 ≤ |∑ i ∈ Finset.range n, F (i • b)| := by
      refine Int.one_le_abs fun h => ?_
      have := par n
      rw [h] at this
      obtain ⟨j, hj⟩ := odd
      omega
    have h2 : (5 : ℤ) ≤ |(o : ℤ)| := by rw [Nat.abs_cast]; exact_mod_cast o5
    nlinarith
  -- along the cycle, the two ends of an edge cancel, but near the two places
  let B := (Finset.range N).filter fun i => κ (g i) = κ (g (i + 1))
  have cB : B.card ≤ 4 := by
    have one : ∀ (x : ℕ → T) t, (∀ i j, i < N → j < N → x i = x j → i = j) →
        ((Finset.range N).filter fun i => x i = t).card ≤ 1 := fun x t hx =>
      Finset.card_le_one.2 fun i hi j hj => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact hx i j hi.1 hj.1 (hi.2.trans hj.2.symm)
    have i1 : ∀ i j, i < N → j < N → g i = g j → i = j := fun i j hi hj h => R.inj_lt hi hj h
    have i2 : ∀ i j, i < N → j < N → g (i + 1) = g (j + 1) → i = j := fun i j hi hj h => by
      have := R.inj (by omega) (by omega) (by omega) (by omega) h
      omega
    have sub : B ⊆ ((Finset.range N).filter (fun i => g i = p) ∪
        (Finset.range N).filter (fun i => g i = q)) ∪
        ((Finset.range N).filter (fun i => g (i + 1) = p) ∪
          (Finset.range N).filter (fun i => g (i + 1) = q)) := fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      by_contra h
      simp only [Finset.mem_union, Finset.mem_filter, h1, true_and, not_or] at h
      exact no ⟨g i, g (i + 1), R.adj.2 ⟨i, Finset.mem_range.1 h1, rfl⟩, h2, h.1.1, h.1.2, h.2.1,
        h.2.2⟩
    have h1 := one g p i1
    have h2 := one g q i1
    have h3 := one (fun i => g (i + 1)) p i2
    have h4 := one (fun i => g (i + 1)) q i2
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    have h5 := Finset.card_union_le ((Finset.range N).filter fun i => g i = p)
      ((Finset.range N).filter fun i => g i = q)
    have h6 := Finset.card_union_le ((Finset.range N).filter fun i => g (i + 1) = p)
      ((Finset.range N).filter fun i => g (i + 1) = q)
    omega
  have small : |2 * ∑ t, F t| ≤ 2 * B.card := by
    have h1 : 2 * ∑ t, F t = ∑ i ∈ Finset.range N, (F (g i) + F (g (i + 1))) := by
      rw [Finset.sum_add_distrib, (sum_run R F).1, (sum_run R F).2, two_mul]
    have h2 : ∑ i ∈ B, (F (g i) + F (g (i + 1))) =
        ∑ i ∈ Finset.range N, (F (g i) + F (g (i + 1))) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi h => ?_
      have : κ (g i) ≠ κ (g (i + 1)) := fun h' => h (Finset.mem_filter.2 ⟨hi, h'⟩)
      revert this
      simp only [F]
      cases κ (g i) <;> cases κ (g (i + 1)) <;> simp
    rw [h1, ← h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm]))
    rcases F1 (g i) with h | h <;> rcases F1 (g (i + 1)) with h' | h' <;> rw [h, h'] <;> simp
  rw [abs_mul, abs_two] at small
  have : (B.card : ℤ) ≤ 4 := by exact_mod_cast cB
  linarith

/-- **Layers that one step fills alone**: `k + 2` layers, on which the cycle 0 is the tour of `b`,
and `n` tours, 3 or more. If the layers are an even number, `n` is odd. The layers have `5 n` places
or more, and `3 n + 26` if they are 3 or more. -/
theorem isHamiltonDecomposableInto_of_filled [Fintype T] [DecidableEq T]
    {C : Fin 3 → SimpleGraph T} {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (top : AddSubgroup.zmultiples b = ⊤)
    (C0 : C 0 = circulantGraph {b}) {n : ℕ} (index : (AddSubgroup.zmultiples s).index = n)
    (n3 : 3 ≤ n) (par : Even k → Odd n) (size : 5 * n ≤ Fintype.card T)
    (size' : k = 0 ∨ 3 * n + 26 ≤ Fintype.card T) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
  have h3 : 3 ≤ Nat.card T := by rw [Nat.card_eq_fintype_card]; omega
  have R := isRun_nsmul top h3
  have dir := dir_nsmul top h3
  rw [← C0] at R
  have adj : ∀ t, (C 0).Adj t (t + b) := fun t => R.adj_of_dir (dir t)
  have hs : s ≠ 0 := by
    rintro rfl
    rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.index_bot,
      Nat.card_eq_fintype_card] at index
    omega
  obtain ⟨l, -, cls⟩ := exists_labels s
  -- two places are on one tour if they differ by a multiple of `s`
  have mem : ∀ {t t'}, l t = l t' ↔ t' - t ∈ AddSubgroup.zmultiples s := fun {t t'} => by
    rw [cls, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    refine exists_congr fun j => ?_
    rw [eq_sub_iff_add_eq', eq_comm]
  have num : ∀ {x x' : T} {i j : ℕ}, x ∈ AddSubgroup.zmultiples s → x' ∈ AddSubgroup.zmultiples s →
      (l (x + i • b) = l (x' + j • b) ↔ i ≡ j [MOD n]) := fun {x x' i j} hx hx' => by
    rw [mem, ← index, ← nsmul_sub_mem_iff top, show x' + j • b - (x + i • b) =
      (x' - x) + (j • b - i • b) by abel]
    exact AddSubgroup.add_mem_cancel_left _ (sub_mem hx' hx)
  have small : ∀ {i j : ℕ}, i < n → j < n → i ≡ j [MOD n] → i = j := fun hi hj h =>
    Nat.ModEq.eq_of_lt_of_lt h hi hj
  have ex : ∀ t, ∃ r < n, t - r • b ∈ AddSubgroup.zmultiples s := fun t => by
    obtain ⟨j, -, -, rfl⟩ := R.surj t
    refine ⟨j % n, Nat.mod_lt _ (by omega), ?_⟩
    rw [nsmul_sub_mem_iff top, index]
    exact Nat.mod_modEq _ _
  choose r rn hr using ex
  have lr : ∀ {x : T} (t) {i : ℕ}, x ∈ AddSubgroup.zmultiples s → i < n →
      (l t = l (x + i • b) ↔ r t = i) := fun {x} t {i} hx hi => by
    have h : t = (t - r t • b) + r t • b := by abel
    constructor
    · intro h'
      rw [h, num (hr t) hx] at h'
      exact small (rn t) hi h'
    · rintro rfl
      conv_lhs => rw [h]
      exact (num (hr t) hx).2 rfl
  obtain ⟨z, rfl⟩ : ∃ z, n = z + 2 := ⟨n - 2, by omega⟩
  -- the path from a place `x` of the tour of 0
  have main : ∀ {x p q : T}, x ∈ AddSubgroup.zmultiples s → r p = z + 1 → r q ≠ z + 1 →
      (Odd k ∧ (C 0).Adj p q ∨ Even k ∧ (C 1).Adj p q ∧ (∀ i ≤ z, q ≠ x + i • b) ∧
        ∃ κ : T → Bool, (∀ t, κ (t + s) = κ t) ∧
          (∀ i < z, κ (x + i • b) ≠ κ (x + (i + 1) • b)) ∧ κ p ≠ κ q ∧
            ∃ u w, (C 2).Adj u w ∧ κ u = κ w ∧ (∀ i ≤ z, u ≠ x + i • b ∧ w ≠ x + i • b) ∧
              u ≠ p ∧ u ≠ q ∧ w ≠ p ∧ w ≠ q) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
    intro x p q hx hp hq start
    have hp' : l p = l (x + (z + 1) • b) := (lr p hx (by omega)).2 hp
    have next : ∀ i, x + (i + 1) • b = x + i • b + b := fun i => by rw [succ_nsmul, add_assoc]
    refine isHamiltonDecomposableInto_of_path hC hd hs cls (f := fun i => x + i • b) (z := z)
      (by omega) (size'.imp_right fun h => by omega) (fun i _ => ?_) (fun i _ => ?_)
      (fun i j hi hj h => small (by omega) (by omega) ((num hx hx).1 h)) (p := p) (q := q)
      (fun i hi h => ?_) (fun t => ?_) (fun h => ?_) ?_ start
    · simp only [next]; exact adj _
    · simp only [next, add_right_comm _ b s]; exact adj _
    · rw [hp', num hx hx] at h
      have := small (by omega) (by omega) h
      omega
    · by_cases h : r t = z + 1
      · exact Or.inl (((lr t hx (by omega)).2 h).trans hp'.symm)
      · exact Or.inr ⟨r t, by have := rn t; omega, (lr t hx (rn t)).2 rfl⟩
    · exact hq ((lr q hx (by omega)).1 (h.symm.trans hp'))
    · rcases Nat.even_or_odd k with h | h
      · exact Or.inl (by obtain ⟨j, hj⟩ := par h; omega)
      · refine Or.inr ⟨_, _, R, ?_, Or.inl ⟨by obtain ⟨j, hj⟩ := h; omega, ?_⟩⟩
        · simp only [next 1]; exact dir _
        · simp only [next 1, add_right_comm _ b s]; exact dir _
  have rb : ∀ {i}, i < z + 2 → r (i • b) = i := fun {i} hi => by
    refine (lr (i • b) (zero_mem _) hi).1 (by rw [zero_add])
  rcases Nat.even_or_odd k with hk | hk
  swap
  · refine main (zero_mem _) (p := (z + 1) • b) (q := z • b) (rb (by omega))
      (by rw [rb (by omega)]; omega) (Or.inl ⟨hk, ?_⟩)
    rw [succ_nsmul]
    exact (adj _).symm
  -- the edge that joins the last tour
  have conn : (C 1).Connected :=
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC 1)).2.2.2
  obtain ⟨p, q, pq, hp, hq⟩ : ∃ p q, (C 1).Adj p q ∧ r p = z + 1 ∧ r q ≠ z + 1 := by
    by_contra no
    push Not at no
    have : ∀ v w, r v = z + 1 → r w = z + 1 := fun v w h => by
      obtain ⟨W⟩ := conn.preconnected v w
      induction W with
      | nil => exact h
      | cons h' _ ih => exact ih (no _ _ h' h)
    have := this ((z + 1) • b) (0 • b) (rb (by omega))
    rw [rb (by omega)] at this
    omega
  -- the two colours
  let κ : T → Bool := fun t => if r t = z + 1 then !decide (r q % 2 = 0) else decide (r t % 2 = 0)
  have rs : ∀ {t t'}, t' - t ∈ AddSubgroup.zmultiples s → r t = r t' := fun {t t'} h => by
    have h1 := (lr t' (zero_mem _) (rn t')).2 rfl
    exact (lr t (zero_mem _) (rn t')).1 ((mem.2 h).trans h1)
  have κs : ∀ t t', t' - t ∈ AddSubgroup.zmultiples s → κ t = κ t' := fun t t' h => by
    simp only [κ, rs h]
  obtain ⟨g, N, R'⟩ := exists_isRun (hC 2)
  obtain ⟨u, w, uw, κuw, up, uq, wp, wq⟩ := exists_adj_same_away top (by rw [index]; exact par hk)
    (by rw [index]; exact size) (by omega) R' κs p q
  -- the path keeps away from `q`, `u` and `w`
  have cardS : 5 ≤ Nat.card (AddSubgroup.zmultiples s) := by
    have h := (AddSubgroup.zmultiples s).card_mul_index
    rw [index, Nat.card_eq_fintype_card (α := T)] at h
    rw [← h] at size
    exact Nat.le_of_mul_le_mul_right size (by omega)
  obtain ⟨x, hx, off⟩ : ∃ x ∈ AddSubgroup.zmultiples s, ∀ t ∈ ({q, u, w} : Finset T),
      x ≠ t - r t • b := by
    by_contra no
    push Not at no
    have sub : (AddSubgroup.zmultiples s : Set T) ⊆
        (({q, u, w} : Finset T).image fun t => t - r t • b : Finset T) := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := no x hx
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht)
    have h := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h
    have h' : Nat.card (AddSubgroup.zmultiples s) = (AddSubgroup.zmultiples s : Set T).ncard :=
      rfl
    have := Finset.card_image_le (s := ({q, u, w} : Finset T)) (f := fun t => t - r t • b)
    have := Finset.card_le_three (a := q) (b := u) (c := w)
    omega
  have away : ∀ t ∈ ({q, u, w} : Finset T), ∀ i ≤ z, t ≠ x + i • b := fun t ht i hi h => by
    have h1 : r t = i := (lr t hx (by omega)).1 (by rw [h])
    refine off t ht ?_
    rw [h1, h, add_sub_cancel_right]
  have κx : ∀ i ≤ z, κ (x + i • b) = decide (i % 2 = 0) := fun i hi => by
    have h1 : r (x + i • b) = i := (lr _ hx (by omega)).1 rfl
    simp only [κ, h1, show i ≠ z + 1 by omega, ite_false]
  refine main hx hp hq (Or.inr ⟨hk, pq, away q (by simp), κ, fun t => ?_, fun i hi => ?_, ?_, u, w,
    uw, κuw, fun i hi => ⟨away u (by simp) i hi, away w (by simp) i hi⟩, up, uq, wp, wq⟩)
  · exact (κs t (t + s) (by simp)).symm
  · rw [κx i hi.le, κx (i + 1) hi]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Nat.add_mod, h]
  · simp only [κ, hp, hq, ite_true, ite_false]
    cases decide (r q % 2 = 0) <;> simp

end filled

/-- **A step that fills the layers alone**: a step `a` with `n` tours, 3 or more; a step `b` that
generates a subgroup `H` alone, of index `M`, 2 or more; and steps `L` that split `H` into two
Hamilton cycles. The graph of all of them splits into four if `n` or `M` is odd, and `H` has `5 n`
elements or more, and `3 n + 26` or more if `M` is not 2. -/
theorem isHamiltonDecomposableInto_of_filled_layers_group {A : Type u} [AddCommGroup A] [Finite A]
    {a b : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hb : AddSubgroup.zmultiples b = H) (hbL : b ∉ L ∧ -b ∉ L)
    (hg : AddSubgroup.closure (insert a (insert b L)) = ⊤) (two' : 2 ≤ H.index)
    (n3 : 3 ≤ (AddSubgroup.zmultiples a).index)
    (par : Odd (AddSubgroup.zmultiples a).index ∨ Odd H.index)
    (size : 5 * (AddSubgroup.zmultiples a).index ≤ Nat.card H)
    (size' : H.index = 2 ∨ 3 * (AddSubgroup.zmultiples a).index + 26 ≤ Nat.card H)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (insert b L))) 4 := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 two
  refine isHamiltonDecomposableInto_of_filled_group h0 hH hb hbL hg (by omega) two' hC
    fun m s b' D hm index _ _ top D0 _ hD hd => ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.card_eq_fintype_card] at size size'
  refine isHamiltonDecomposableInto_of_filled hD hd top D0 index n3 (fun hk => ?_) size
    (size'.imp_left fun h => by omega)
  refine par.resolve_right fun h => ?_
  rw [hm] at h
  obtain ⟨i, hi⟩ := hk
  obtain ⟨j, hj⟩ := h
  omega

end LayerStages
