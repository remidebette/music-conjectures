module

public import MusicConjectures.Paths.AroundLayers

/-!
# Many tours, few layers: one cycle joins the tours in two gaps

A step `a` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. The files before
this one join the tours with at most three exchanges in each gap between layers, so that `M` has to
be about `n / 3` at least. Here `M` may be 3, 4 or 5, if the layers are long: about `6 n` elements.

One cycle is followed all along. Each time it enters a tour that is not joined yet to those met
before, this edge joins it: `n - 1` edges in all. Taken in the order of the run, they go in the
first gap and in the second one in turn (`Zigzag.lean`). Edges in the same gap have no common
end, since there is always another one between them. Their number has to be even. If it is not, two
things can help: some joins are made in the last gaps first, and one exchange more is made at an
edge that is passed twice in the same direction, which leaves the tours as they are.

* `tree`, `Joins`: the edges that join, along the run. `exists_state_of_zigzag`: the exchanges.
* `LastGap`: what is asked of the last gap, from the last layer back to the first: no exchange is
  made there, or one that leaves its cycle in one piece.
* `Held.fill_run`: the other gaps are filled two at a time, for one cycle after the other.
* `isHamiltonDecomposableInto_of_zigzag_tours`: the three cases, by the parity of `n` and `M`.
* **`isHamiltonDecomposableInto_of_zigzag_group`**: a step `a` with `n` tours; six steps that
  generate a subgroup of `h` elements with `M` classes and split it into three Hamilton cycles. The
  graph of all eight splits into four if `n` and `M` are odd, 3 or more, and `h ≥ 6 n + 11` and
  `h ≥ 2 n + 27`; or if `n` is odd, 11 or more, `M` is even, 4 or more, and `h ≥ 6 n - 1`; or if `n`
  is even, 4 or more, `M` is odd, 5 or more, one of the six is twice an element, and `h ≥ 6 n + 5`
  and `h ≥ 2 n + 25`.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} {m : ℕ}

/-! ### Which edges join two tours -/

section tree

variable [DecidableEq T]

/-- Going along the run `f`, each edge that leads to another tour joins the two, but for the steps
that are not `ok`. The labels and the directions after `t` steps. -/
def tree (ok : ℕ → Bool) (c : T → T) (δ : T → Bool) (f : ℕ → T) : ℕ → (T → T) × (T → Bool)
  | 0 => (c, δ)
  | t + 1 =>
    let o := tree ok c δ f t
    if ok t = false ∨ o.1 (f t) = o.1 (f (t + 1)) then o
    else (glue o.1 (f t) (f (t + 1)), turned o.1 o.2 (f t) (f (t + 1)))

variable {ok : ℕ → Bool} {c : T → T} {δ : T → Bool} {f : ℕ → T}

/-- The step `t` of the run is `ok` and leads to another tour. -/
def Joins (ok : ℕ → Bool) (c : T → T) (δ : T → Bool) (f : ℕ → T) (t : ℕ) : Prop :=
  ok t = true ∧ (tree ok c δ f t).1 (f t) ≠ (tree ok c δ f t).1 (f (t + 1))

theorem tree_of_not {t : ℕ} (h : ¬ Joins ok c δ f t) : tree ok c δ f (t + 1) = tree ok c δ f t := by
  have : ok t = false ∨ (tree ok c δ f t).1 (f t) = (tree ok c δ f t).1 (f (t + 1)) := by
    by_contra k
    push Not at k
    exact h ⟨by simpa using k.1, k.2⟩
  simp [tree, this]

theorem tree_of {t : ℕ} (h : Joins ok c δ f t) : tree ok c δ f (t + 1) =
    (glue (tree ok c δ f t).1 (f t) (f (t + 1)),
      turned (tree ok c δ f t).1 (tree ok c δ f t).2 (f t) (f (t + 1))) := by
  simp [tree, h.1, h.2]

theorem tree_later {i t : ℕ} (hi : i ≤ t) {a b : T}
    (h : (tree ok c δ f i).1 a = (tree ok c δ f i).1 b) :
    (tree ok c δ f t).1 a = (tree ok c δ f t).1 b := by
  induction t, hi using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    by_cases k : Joins ok c δ f t
    · rw [tree_of k]; simp only [glue, ih]
    · rwa [tree_of_not k]

theorem tree_label {t : ℕ} {a b : T} (h : c a = c b) :
    (tree ok c δ f t).1 a = (tree ok c δ f t).1 b := tree_later (Nat.zero_le t) h

/-- After an `ok` step its two ends are on one tour. -/
theorem tree_ok {i t : ℕ} (hi : i < t) (h : ok i = true) :
    (tree ok c δ f t).1 (f i) = (tree ok c δ f t).1 (f (i + 1)) := by
  refine tree_later (Nat.succ_le_of_lt hi) ?_
  by_cases k : Joins ok c δ f i
  · rw [Nat.succ_eq_add_one, tree_of k]; simp [glue]
  · rw [Nat.succ_eq_add_one, tree_of_not k]
    by_contra k'
    exact k ⟨h, k'⟩

theorem tree_dir [AddCommGroup T] {s : T} (h1 : ∀ t, c (t + s) = c t) (h2 : ∀ t, δ (t + s) = δ t)
    {i : ℕ} (t : T) : (tree ok c δ f i).2 (t + s) = (tree ok c δ f i).2 t := by
  induction i with
  | zero => exact h2 t
  | succ i ih =>
    by_cases k : Joins ok c δ f i
    · rw [tree_of k]; simp only [turned, ih, tree_label (h1 t)]
    · rwa [tree_of_not k]

/-- Two places on one tour, passed in opposite directions, stay so. -/
theorem tree_keep {a b : T} {i j : ℕ} (hij : i ≤ j)
    (h : (tree ok c δ f i).1 a = (tree ok c δ f i).1 b ∧
      (tree ok c δ f i).2 a ≠ (tree ok c δ f i).2 b) :
    (tree ok c δ f j).1 a = (tree ok c δ f j).1 b ∧
      (tree ok c δ f j).2 a ≠ (tree ok c δ f j).2 b := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases k : Joins ok c δ f j
    · rw [tree_of k]
      refine ⟨by simp only [glue, ih.1], ?_⟩
      simp only [turned, ih.1]
      split_ifs
      · simpa using ih.2
      · exact ih.2
    · rwa [tree_of_not k]

/-- The ends of an edge that joined are passed in opposite directions. -/
theorem tree_joined {i j : ℕ} (hij : i < j) (h : Joins ok c δ f i) :
    (tree ok c δ f j).2 (f i) ≠ (tree ok c δ f j).2 (f (i + 1)) := by
  refine (tree_keep (Nat.succ_le_of_lt hij) ?_).2
  have h' := h.2
  rw [Nat.succ_eq_add_one, tree_of h]
  refine ⟨by simp [glue], ?_⟩
  simp only [turned, ite_true, h', ite_false]
  cases (tree ok c δ f i).2 (f i) <;> cases (tree ok c δ f i).2 (f (i + 1)) <;> simp

theorem tree_start {i j : ℕ} (hij : i ≤ j) (all : ∀ l < j, ok l = true) :
    (tree ok c δ f j).1 (f i) = (tree ok c δ f j).1 (f 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← ih (by omega), tree_ok (by omega) (all i (by omega))]

open Classical in
theorem count_tree [Fintype T] (i : ℕ) : count (tree ok c δ f i).1 +
    ((Finset.range i).filter (Joins ok c δ f)).card = count c := by
  induction i with
  | zero => simp [tree]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases k : Joins ok c δ f i
    · rw [ite_eq_left k, Finset.card_insert_of_notMem (by simp), tree_of k]
      have := count_glue k.2
      dsimp only
      omega
    · rwa [ite_eq_right k, tree_of_not k]

/-- If `D` does not see the labels `c` apart, nor `p` and `q`, it does not see the glued ones. -/
theorem glue_univ {c D : T → T} (h : ∀ a b, c a = c b → D a = D b) {p q : T} (pq : D p = D q)
    {a b : T} (e : glue c p q a = glue c p q b) : D a = D b := by
  unfold glue at e
  split_ifs at e with h1 h2 h2
  · exact h _ _ (h1.trans h2.symm)
  · exact (h _ _ h1).trans (pq.symm.trans (h _ _ e))
  · exact (h _ _ e).trans (pq.trans (h _ _ h2).symm)
  · exact h _ _ e

/-- The same for the labels after some steps of a run. -/
theorem tree_univ {D : T → T} (h : ∀ a b, c a = c b → D a = D b) {j : ℕ}
    (step : ∀ t < j, Joins ok c δ f t → D (f t) = D (f (t + 1))) {a b : T}
    (e : (tree ok c δ f j).1 a = (tree ok c δ f j).1 b) : D a = D b := by
  induction j generalizing a b with
  | zero => exact h _ _ e
  | succ j ih =>
    have ih := fun a b => ih (fun t ht => step t (by omega)) (a := a) (b := b)
    by_cases k : Joins ok c δ f j
    · rw [tree_of k] at e
      exact glue_univ ih (step j (by omega) k) e
    · rw [tree_of_not k] at e
      exact ih _ _ e

/-- A tour without a join stays alone. -/
theorem glue_apart {l c : T → T} {p a b : T} (h : ∀ x, c p = c x → l p = l x) (ha : l p ≠ l a)
    (hb : l p ≠ l b) : ∀ x, glue c a b p = glue c a b x → l p = l x := fun x k => by
  have h1 : c p ≠ c a := fun k => ha (h _ k)
  have h2 : c p ≠ c b := fun k => hb (h _ k)
  simp only [glue, h2, ite_false] at k
  split_ifs at k
  · exact absurd k h1
  · exact h _ k

/-- The same after some steps of a run. -/
theorem tree_apart {p : T} {j : ℕ}
    (h : ∀ t < j, Joins ok c δ f t → c p ≠ c (f t) ∧ c p ≠ c (f (t + 1))) :
    ∀ x, (tree ok c δ f j).1 p = (tree ok c δ f j).1 x → c p = c x := by
  induction j with
  | zero => exact fun _ h => h
  | succ j ih =>
    have ih := ih fun t ht => h t (by omega)
    by_cases k : Joins ok c δ f j
    · obtain ⟨h1, h2⟩ := h j (by omega) k
      rw [tree_of k]
      exact glue_apart ih h1 h2
    · rwa [tree_of_not k]

/-- **The directions are a colouring.** If the ends of each join have different colours `κ`, then
two places on one tour have the same direction when they have the same colour. -/
theorem tree_colour {κ : T → Bool} (h0 : ∀ a b, c a = c b → (δ a = δ b ↔ κ a = κ b)) {j : ℕ}
    (h : ∀ t < j, Joins ok c δ f t → κ (f t) ≠ κ (f (t + 1))) :
    ∀ a b, (tree ok c δ f j).1 a = (tree ok c δ f j).1 b →
      ((tree ok c δ f j).2 a = (tree ok c δ f j).2 b ↔ κ a = κ b) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have ih := ih fun t ht => h t (by omega)
    by_cases k : Joins ok c δ f j
    · have flip := h j (by omega) k
      have ne := k.2
      rw [tree_of k]
      intro a b
      have ap := ih a (f j)
      have aq := ih a (f (j + 1))
      have bp := ih b (f j)
      have bq := ih b (f (j + 1))
      have ab := ih a b
      simp only [glue, turned]
      generalize (tree ok c δ f j).1 = c' at *
      generalize (tree ok c δ f j).2 = δ' at *
      by_cases h1 : c' a = c' (f (j + 1)) <;> by_cases h2 : c' b = c' (f (j + 1)) <;>
        simp only [h1, h2, ite_true, ite_false]
      · intro _
        have ab := ab (h1.trans h2.symm)
        rw [← ab]
        cases δ' a <;> cases δ' b <;> cases δ' (f j) <;> cases δ' (f (j + 1)) <;> simp
      · intro e
        have aq := aq h1
        have bp := bp e.symm
        revert aq bp flip
        generalize δ' a = x₁, δ' b = x₂, δ' (f j) = x₃, δ' (f (j + 1)) = x₄, κ a = y₁, κ b = y₂,
          κ (f j) = y₃, κ (f (j + 1)) = y₄
        revert x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
        decide
      · intro e
        have bq := bq h2
        have ap := ap e
        revert bq ap flip
        generalize δ' a = x₁, δ' b = x₂, δ' (f j) = x₃, δ' (f (j + 1)) = x₄, κ a = y₁, κ b = y₂,
          κ (f j) = y₃, κ (f (j + 1)) = y₄
        revert x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄
        decide
      · exact ab
    · rwa [tree_of_not k]

end tree

/-! ### Where the edges go -/

section zig

variable {f : ℕ → T} {N : ℕ} {D : SimpleGraph T}

/-- Two edges of a run with an edge between them on each side have no common end. -/
theorem _root_.TourDirection.IsRun.apart (R : IsRun D f N) {a b : ℕ} (h : a + 1 < b) (hb : b < N)
    (h' : b + 1 = N → 0 < a) :
    f a ≠ f b ∧ f a ≠ f (b + 1) ∧ f (a + 1) ≠ f b ∧ f (a + 1) ≠ f (b + 1) := by
  have key : ∀ i ≤ a + 1, a ≤ i → f i ≠ f b ∧ f i ≠ f (b + 1) := fun i hi hi' => by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := R.inj_lt (by omega) hb k
      omega
    · rcases Nat.lt_or_ge (b + 1) N with h1 | h1
      · have := R.inj_lt (by omega) h1 k
        omega
      · have h2 : b + 1 = N := by omega
        rw [h2, R.closed] at k
        have := R.inj_lt (by omega) (by omega) k
        have := h' h2
        omega
  exact ⟨(key a (by omega) le_rfl).1, (key a (by omega) le_rfl).2, (key _ le_rfl (by omega)).1,
    (key _ le_rfl (by omega)).2⟩

variable {κ : ℕ} (b : ℕ) (r : Fin κ) (f) (x : ℕ → ℕ) (A : Finset ℕ)
  (e e' : Fin κ × ℕ → ℕ → Option (T × T))

/-- `e'` is `e` with more edges of the cycle `r` in the gaps `b` and `b + 1`: for `j` in `A`, the
step `x j` of the run `f` is in the gap `b + j % 2`, with the index `(r, j / 2)`. -/
structure Zig : Prop where
  other : ∀ i g, g < b ∨ b + 2 ≤ g → e' i g = e i g
  here : ∀ i g p q, b ≤ g ∧ g < b + 2 → (e' i g = some (p, q) ↔
    (∃ j ∈ A, i = (r, j / 2) ∧ g = b + j % 2 ∧ p = f (x j) ∧ q = f (x j + 1)) ∨
      e i g = some (p, q))
  before : ∀ i g, i.1 = r → b ≤ g ∧ g < b + 2 → e i g = none

variable {f b r x A e e'}

theorem slot (b j : ℕ) : b ≤ b + j % 2 ∧ b + j % 2 < b + 2 := by
  have := Nat.mod_lt j two_pos
  omega

theorem Zig.empty (h : ∀ i g, i.1 = r → b ≤ g ∧ g < b + 2 → e i g = none) : Zig f b r x ∅ e e :=
  ⟨fun _ _ _ => rfl, fun i g p q hg => by simp, h⟩

theorem Zig.high (Z : Zig f 0 r x A e e') (i : Fin κ × ℕ) (g : ℕ) (hg : 2 ≤ g) :
    e' i g = e i g := Z.other i g (Or.inr (by omega))

theorem Zig.low (Z : Zig f 0 r x A e e') (i : Fin κ × ℕ) (g : ℕ) (p q : T) (hg : g < 2) :
    e' i g = some (p, q) ↔ (∃ j ∈ A, i = (r, j / 2) ∧ g = j % 2 ∧ p = f (x j) ∧
      q = f (x j + 1)) ∨ e i g = some (p, q) := by
  simpa only [Nat.zero_add] using Z.here i g p q (by omega)

variable (R : IsRun D f N) {k : ℕ} (mono : ∀ i j, i < j → j < 2 * k → x i < x j)
  (lt : ∀ j < 2 * k, x j < N) (sub : ∀ j ∈ A, j < 2 * k) (Z : Zig f b r x A e e')

include R mono lt in
theorem slots_apart {i j : ℕ} (hi : i < 2 * k) (hj : j < 2 * k) (ne : i ≠ j) (h : i % 2 = j % 2) :
    f (x i) ≠ f (x j) ∧ f (x i) ≠ f (x j + 1) ∧ f (x i + 1) ≠ f (x j) ∧
      f (x i + 1) ≠ f (x j + 1) := by
  have key : ∀ {i j}, i < j → j < 2 * k → i % 2 = j % 2 →
      f (x i) ≠ f (x j) ∧ f (x i) ≠ f (x j + 1) ∧ f (x i + 1) ≠ f (x j) ∧
        f (x i + 1) ≠ f (x j + 1) := fun {i j} h1 h2 h3 => by
    have a1 := mono i (i + 1) (by omega) (by omega)
    have a2 := mono (i + 1) j (by omega) h2
    refine R.apart (by omega) (lt j h2) fun h4 => ?_
    rcases Nat.eq_zero_or_pos i with rfl | h5
    · have a3 := mono j (j + 1) (by omega) (by omega)
      have := lt (j + 1) (by omega)
      omega
    · have := mono 0 i h5 (by omega)
      omega
  rcases Nat.lt_or_gt_of_ne ne with h1 | h1
  · exact key h1 hj h
  · have := key h1 hi h.symm
    exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩

include Z in
/-- The place for one more edge is free. -/
theorem Zig.free {j : ℕ} (hj : j ∉ A) : e' (r, j / 2) (b + j % 2) = none := by
  by_contra h
  obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨l, hl, h1, h2, -⟩ := ((Z.here _ _ _ _ (slot b j)).1 h).resolve_right (by
    rw [Z.before _ _ rfl (slot b j)]; simp)
  have : j / 2 = l / 2 := congrArg Prod.snd h1
  obtain rfl : j = l := by omega
  exact hj hl

include R mono lt sub Z in
/-- The edges already there are elsewhere. -/
theorem Zig.off {j : ℕ} (h : j < 2 * k) (hj : j ∉ A)
    (away : ∀ i p q, e i (b + j % 2) = some (p, q) →
      f (x j) ≠ p ∧ f (x j) ≠ q ∧ f (x j + 1) ≠ p ∧ f (x j + 1) ≠ q)
    (i : Fin κ × ℕ) (p q : T)
    (h' : e' i (b + j % 2) = some (p, q)) : f (x j) ≠ p ∧ f (x j) ≠ q ∧ f (x j + 1) ≠ p ∧
      f (x j + 1) ≠ q := by
  rcases (Z.here _ _ _ _ (slot b j)).1 h' with ⟨l, hl, -, h2, rfl, rfl⟩ | h'
  swap
  · exact away _ _ _ h'
  exact slots_apart R mono lt h (sub l hl) (by rintro rfl; exact hj hl) (by omega)

include Z in
theorem Zig.put (j : ℕ) : Zig f b r x (insert j A) e
    (LayerStages.put e' (r, j / 2) (b + j % 2) (f (x j)) (f (x j + 1))) := by
  have hj := Nat.mod_lt j two_pos
  refine ⟨fun i g hg => ?_, fun i g p q hg => ?_, Z.before⟩
  · simp only [LayerStages.put, show g ≠ b + j % 2 by omega, and_false, ite_false]
    exact Z.other i g hg
  · by_cases h : i = (r, j / 2) ∧ g = b + j % 2
    · obtain ⟨rfl, rfl⟩ := h
      simp only [LayerStages.put, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inl ⟨j, Finset.mem_insert_self _ _, by simp⟩
      · rintro (⟨l, -, h1, h2, rfl, rfl⟩ | h')
        swap
        · rw [Z.before _ _ rfl hg] at h'; cases h'
        have : j / 2 = l / 2 := h1.2
        obtain rfl : j = l := by omega
        exact ⟨rfl, rfl⟩
    · simp only [LayerStages.put, h, ite_false, Z.here i g p q hg, Finset.mem_insert,
        exists_eq_or_imp]
      constructor
      · exact Or.imp_left Or.inr
      · rintro ((⟨h1, h2, -⟩ | h') | h')
        exacts [absurd ⟨h1, h2⟩ h, Or.inl h', Or.inr h']

include Z in
/-- An edge more of another cycle, before and after. -/
theorem Zig.put_other {i₀ : Fin κ × ℕ} (h : i₀.1 ≠ r) {g₀ : ℕ} {p₀ q₀ : T} :
    Zig f b r x A (LayerStages.put e i₀ g₀ p₀ q₀) (LayerStages.put e' i₀ g₀ p₀ q₀) := by
  refine ⟨fun i g hg => ?_, fun i g p q hg => ?_, fun i g hi hg => ?_⟩
  · rw [LayerStages.put, LayerStages.put, Z.other i g hg]
  · by_cases k : i = i₀ ∧ g = g₀
    · obtain ⟨rfl, rfl⟩ := k
      simp only [LayerStages.put, and_self, ite_true]
      refine ⟨Or.inr, fun k => k.resolve_left ?_⟩
      rintro ⟨j, -, rfl, -⟩
      exact h rfl
    · simp only [LayerStages.put, k, ite_false]
      exact Z.here i g p q hg
  · rw [LayerStages.put, ite_eq_right (by rintro ⟨rfl, -⟩; exact h hi)]
    exact Z.before i g hi hg

end zig

theorem put_ne_none {ι : Type*} [DecidableEq ι] {e : ι → ℕ → Option (T × T)} {r i : ι} {g j : ℕ}
    {p q : T} : put e r g p q i j ≠ none ↔ i = r ∧ j = g ∨ e i j ≠ none := by
  unfold put
  split_ifs with h <;> simp [h]

/-- An edge of a cycle is not exchanged in two gaps in a row, also under two indices. -/
def Turns {κ : ℕ} (e : Fin κ × ℕ → ℕ → Option (T × T)) : Prop :=
  ∀ i i' g p q p' q', i.1 = i'.1 → e i g = some (p, q) → e i' (g + 1) = some (p', q') →
    s(p, q) ≠ s(p', q')

theorem Turns.put {κ : ℕ} {e : Fin κ × ℕ → ℕ → Option (T × T)} (h : Turns e) {i : Fin κ × ℕ}
    {g : ℕ} {p q : T} (new : ∀ i' g' p' q', e i' g' = some (p', q') → s(p, q) ≠ s(p', q')) :
    Turns (LayerStages.put e i g p q) := by
  intro i₁ i₂ g' p₁ q₁ p₂ q₂ h1 h2 h3
  rcases put_eq h2 with ⟨-, a, rfl, rfl⟩ | ⟨-, k⟩ <;>
    rcases put_eq h3 with ⟨-, b, rfl, rfl⟩ | ⟨-, k'⟩
  · omega
  · exact new _ _ _ _ k'
  · exact (new _ _ _ _ k).symm
  · exact h _ _ _ _ _ _ _ h1 k k'

/-- Two edges with the place `b` in common, in two gaps in a row, where no edge around has the end
`b`. -/
theorem Turns.put_two {κ : ℕ} {e : Fin κ × ℕ → ℕ → Option (T × T)} (H : Turns e)
    {ρ : Fin κ} {g : ℕ} {u b w : T} (uw : u ≠ w)
    (mem : ∀ i j p q, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → e i j = some (p, q) → b ≠ p ∧ b ≠ q)
    (next : ∀ i j p q, i.1 = ρ → j = g + 2 ∨ g = j + 1 → e i j = some (p, q) → b ≠ p ∧ b ≠ q) :
    Turns (LayerStages.put (LayerStages.put e (ρ, 0) g u b) (ρ, 0) (g + 1) b w) := by
  have new : ∀ {i j p q},
      LayerStages.put (LayerStages.put e (ρ, 0) g u b) (ρ, 0) (g + 1) b w i j = some (p, q) →
      (i = (ρ, 0) ∧ j = g ∧ p = u ∧ q = b) ∨ (i = (ρ, 0) ∧ j = g + 1 ∧ p = b ∧ q = w) ∨
        ((i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1) ∧ e i j = some (p, q)) := by
    intro i j p q h
    rcases put_eq h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
    · rcases put_eq h with ⟨h1, h2, h3, h4⟩ | ⟨h2, h⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr (Or.inr ⟨by tauto, h⟩)
  intro i i' j p q p' q' hi h h'
  -- the middle place is not at an end of the edges next to the new ones
  have away : ∀ {i j p q}, i.1 = ρ → i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 → e i j = some (p, q) →
      j = g ∨ j = g + 1 ∨ j = g + 2 ∨ g = j + 1 → b ≠ p ∧ b ≠ q := by
    intro i j p q h1 h2 h3 h4
    by_cases k : j = g ∨ j = g + 1
    · refine mem i j p q (h2.resolve_right fun h => ?_) k h3
      omega
    · exact next i j p q h1 (by omega) h3
  intro eq
  rcases new h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h2, h3⟩ <;>
    rcases new h' with ⟨rfl, k1, rfl, rfl⟩ | ⟨rfl, k1, rfl, rfl⟩ | ⟨k2, k3⟩
  · omega
  · rw [Sym2.eq_swap] at eq
    exact uw (Sym2.congr_right.1 eq)
  · have := away hi.symm k2 k3 (by omega)
    rcases Sym2.eq_iff.1 eq with ⟨-, k⟩ | ⟨-, k⟩ <;> tauto
  · omega
  · omega
  · have := away hi.symm k2 k3 (by omega)
    rcases Sym2.eq_iff.1 eq with ⟨k, -⟩ | ⟨k, -⟩ <;> tauto
  · have := away hi h2 h3 (by omega)
    rcases Sym2.eq_iff.1 eq with ⟨-, k⟩ | ⟨k, -⟩
    exacts [this.2 k.symm, this.1 k.symm]
  · have := away hi h2 h3 (by omega)
    rcases Sym2.eq_iff.1 eq with ⟨k, -⟩ | ⟨-, k⟩
    exacts [this.1 k.symm, this.2 k.symm]
  · exact H _ _ _ _ _ _ _ hi h3 k3 eq

/-! ### The joins made -/

section block

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {κ : ℕ} {C : Fin κ → SimpleGraph T}
  {e : Fin κ × ℕ → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T} {c : T → T} {δ : T → Bool}
  {r : Fin κ} {f : ℕ → T} {N k b : ℕ} {x : ℕ → ℕ} {ok : ℕ → Bool}

/-- **The joins along the run**: the edges that lead to another tour are among the steps `x j`. The
edges that are there already are away from the steps for the same gap. -/
theorem exists_state_of_tree (S : State (fun i : Fin κ × ℕ => C i.1) m ∅ e σ)
    (L : Level m ∅ s e σ c δ) (hm : b + 2 ≤ m) (turns : Turns e)
    (h0 : ∀ i g, i.1 = r → b ≤ g ∧ g < b + 2 → e i g = none)
    (away : ∀ j < 2 * k, ok (x j) = true → ∀ i p q, e i (b + j % 2) = some (p, q) →
      f (x j) ≠ p ∧ f (x j) ≠ q ∧ f (x j + 1) ≠ p ∧ f (x j + 1) ≠ q)
    (R : IsRun (C r) f N) (mono : ∀ i j, i < j → j < 2 * k → x i < x j)
    (lt : ∀ j < 2 * k, x j < N) (all : ∀ t < N, Joins ok c δ f t → ∃ j < 2 * k, x j = t) :
    ∀ t ≤ N, ∃ e' σ' A, State (fun i : Fin κ × ℕ => C i.1) m ∅ e' σ' ∧
      Level m ∅ s e' σ' (tree ok c δ f t).1 (tree ok c δ f t).2 ∧ Turns e' ∧ Zig f b r x A e e' ∧
        ∀ j, j ∈ A ↔ j < 2 * k ∧ x j < t ∧ Joins ok c δ f (x j) := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨e, σ, ∅, S, L, turns, Zig.empty h0, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨e', σ', A, S', L', u', Z, hA⟩ := ih (by omega)
    have inj : ∀ {i j}, i < 2 * k → j < 2 * k → x i = x j → i = j := fun {i j} hi hj h => by
      rcases Nat.lt_trichotomy i j with h' | h' | h'
      · have := mono i j h' hj; omega
      · exact h'
      · have := mono j i h' hi; omega
    by_cases J : Joins ok c δ f t
    · obtain ⟨j, hj, rfl⟩ := all t (by omega) J
      have out : j ∉ A := fun h => by have := (hA j).1 h; omega
      have g1 := slot b j
      have adj : (C r).Adj (f (x j)) (f (x j + 1)) := R.adj.2 ⟨x j, by omega, rfl⟩
      have h1 := Z.free out
      have h2 := fun (i : Fin κ × ℕ) (_ : i ≠ (r, j / 2)) =>
        Z.off R mono lt (fun j hj => ((hA j).1 hj).1) hj out (away j hj J.1) i
      have new : ∀ i' g' p' q', e' i' g' = some (p', q') →
          s(f (x j), f (x j + 1)) ≠ s(p', q') := fun i' g' p' q' h k => by
        have := (L'.entry h).1
        rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [J.2 this, J.2 this.symm]
      obtain ⟨w1, w2⟩ := S'.whole_pair_of h1 h2 (by omega)
      refine ⟨_, _, insert j A, S'.put_of h1 h2 (by omega) adj (by simp)
        fun g' p' q' _ h => new _ _ _ _ h, ?_, u'.put new, Z.put j, fun i => ?_⟩
      · rw [tree_of J]
        exact L'.merge S' (by omega) w1 w2 J.2
      · rw [Finset.mem_insert, hA]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          exacts [⟨hj, by omega, J⟩, ⟨h1, by omega, h3⟩]
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.lt_or_ge (x i) (x j) with h | h
          exacts [Or.inr ⟨h1, h, h3⟩, Or.inl (inj h1 hj (by omega))]
    · refine ⟨e', σ', A, S', by rwa [tree_of_not J], u', Z, fun i => ?_⟩
      rw [hA]
      refine and_congr_right fun h1 => ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      have : x i ≠ t := fun h' => J (h' ▸ h.2)
      omega

omit [AddCommGroup T] in
theorem one_le_count [Nonempty T] : 1 ≤ count c :=
  Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Classical.arbitrary T))⟩

/-- A set of `n` steps in order. -/
theorem exists_order {X : Finset ℕ} {n : ℕ} (hX : X.card = n) : ∃ x : ℕ → ℕ,
    (∀ i j, i < j → j < n → x i < x j) ∧ (∀ j < n, x j ∈ X) ∧ ∀ t ∈ X, ∃ j < n, x j = t := by
  refine ⟨fun j => if h : j < n then X.orderEmbOfFin hX ⟨j, h⟩ else 0, fun i j h1 h2 => ?_,
    fun j h => ?_, fun t ht => ?_⟩
  · simp only [h2, h1.trans h2, dite_true]
    exact (X.orderEmbOfFin hX).strictMono h1
  · simp only [h, dite_true]
    exact X.orderEmbOfFin_mem hX _
  · have : t ∈ Set.range (X.orderEmbOfFin hX) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨⟨j, hj⟩, rfl⟩ := this
    exact ⟨j, hj, by simp [hj]⟩

/-- **Tours joined by one cycle in two gaps**, at steps that are `ok`, with the directions of the
tours at the end. The joins are an even number. -/
theorem exists_level_of_zigzag (S : State (fun i : Fin κ × ℕ => C i.1) m ∅ e σ)
    (L : Level m ∅ s e σ c δ) (hm : b + 2 ≤ m) (turns : Turns e)
    (h0 : ∀ i g, i.1 = r → b ≤ g ∧ g < b + 2 → e i g = none)
    (away : ∀ t < N, ok t = true → ∀ i g p q, b ≤ g ∧ g < b + 2 → e i g = some (p, q) →
      f t ≠ p ∧ f t ≠ q ∧ f (t + 1) ≠ p ∧ f (t + 1) ≠ q)
    (R : IsRun (C r) f N) (card : count c = 2 * k + count (tree ok c δ f N).1) :
    ∃ e' σ', ∃ x : ℕ → ℕ, (∀ i j, i < j → j < 2 * k → x i < x j) ∧
      (∀ j < 2 * k, x j < N ∧ Joins ok c δ f (x j)) ∧
      State (fun i : Fin κ × ℕ => C i.1) m ∅ e' σ' ∧
        Level m ∅ s e' σ' (tree ok c δ f N).1 (tree ok c δ f N).2 ∧ Turns e' ∧
          Zig f b r x (Finset.range (2 * k)) e e' := by
  classical
  let J := (Finset.range N).filter (Joins ok c δ f)
  have cJ : count (tree ok c δ f N).1 + J.card = count c := count_tree N
  obtain ⟨x, mono, mem, all⟩ := exists_order (X := J) (n := 2 * k) (by omega)
  have lt : ∀ j < 2 * k, x j < N := fun j hj =>
    Finset.mem_range.1 (Finset.mem_filter.1 (mem j hj)).1
  obtain ⟨e', σ', A, S', L', u', Z, hA⟩ := exists_state_of_tree S L hm turns h0
    (fun j hj o i p q h => away _ (lt j hj) o i _ p q (slot b j) h) R mono lt
    (fun t ht h => all t (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, h⟩)) N le_rfl
  obtain rfl : A = Finset.range (2 * k) := by
    ext j
    rw [hA, Finset.mem_range]
    exact ⟨fun h => h.1, fun h => ⟨h, lt j h, (Finset.mem_filter.1 (mem j h)).2⟩⟩
  exact ⟨e', σ', x, mono, fun j hj => ⟨lt j hj, (Finset.mem_filter.1 (mem j hj)).2⟩, S', L', u', Z⟩

/-- The steps that join, and one more, `y`, in order. -/
theorem exists_order_of_last (card : count c = 2 * k) (one : count (tree ok c δ f N).1 ≤ 1)
    {y : ℕ} (hy : y < N) (no : ¬ Joins ok c δ f y) : ∃ x : ℕ → ℕ,
    (∀ i j, i < j → j < 2 * k → x i < x j) ∧ (∀ j < 2 * k, x j < N) ∧
      (∀ t < N, Joins ok c δ f t → ∃ j < 2 * k, x j = t) ∧
        ∃ j < 2 * k, x j = y ∧ ∀ i < 2 * k, i = j ∨ Joins ok c δ f (x i) := by
  classical
  let J := (Finset.range N).filter (Joins ok c δ f)
  have cJ : count (tree ok c δ f N).1 + J.card = count c := count_tree N
  have pos : 1 ≤ count (tree ok c δ f N).1 :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : T))⟩
  have yJ : y ∉ J := fun h => no (Finset.mem_filter.1 h).2
  obtain ⟨x, mono, mem, all⟩ := exists_order (X := insert y J) (n := 2 * k) (by
    rw [Finset.card_insert_of_notMem yJ]; omega)
  obtain ⟨j, hj, rfl⟩ := all y (Finset.mem_insert_self _ _)
  refine ⟨x, mono, fun i hi => ?_, fun t ht h => all t (Finset.mem_insert_of_mem
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, h⟩)), j, hj, rfl, fun i hi => ?_⟩
  · rcases Finset.mem_insert.1 (mem i hi) with h | h
    · omega
    · exact Finset.mem_range.1 (Finset.mem_filter.1 h).1
  · rcases Finset.mem_insert.1 (mem i hi) with h | h
    · refine Or.inl ?_
      rcases Nat.lt_trichotomy i j with h3 | h3 | h3
      · have := mono i j h3 hj; omega
      · exact h3
      · have := mono j i h3 hi; omega
    · exact Or.inr (Finset.mem_filter.1 h).2

/-- **All the tours joined by one cycle in two gaps**, at steps `x i`, with one of them, `x j`,
that joins nothing: its ends are passed in the same direction once all the others are made. An edge
that is there already is away from the steps for its gap; it may touch one for the other gap. -/
theorem exists_state_of_last (S : State (fun i : Fin κ × ℕ => C i.1) m ∅ e σ)
    (L : Level m ∅ s e σ c δ) (hm : b + 2 ≤ m) (turns : Turns e)
    (h0 : ∀ i g, i.1 = r → b ≤ g ∧ g < b + 2 → e i g = none)
    (away : ∀ j < 2 * k, ok (x j) = true → ∀ i p q, e i (b + j % 2) = some (p, q) →
      f (x j) ≠ p ∧ f (x j) ≠ q ∧ f (x j + 1) ≠ p ∧ f (x j + 1) ≠ q)
    (R : IsRun (C r) f N) (one : count (tree ok c δ f N).1 ≤ 1)
    (mono : ∀ i j, i < j → j < 2 * k → x i < x j) (lt : ∀ j < 2 * k, x j < N)
    (all : ∀ t < N, Joins ok c δ f t → ∃ j < 2 * k, x j = t) {j : ℕ} (hj : j < 2 * k)
    (mem : ∀ i < 2 * k, i = j ∨ Joins ok c δ f (x i)) (okj : ok (x j) = true)
    (eq : (tree ok c δ f N).2 (f (x j)) = (tree ok c δ f N).2 (f (x j + 1))) :
    ∃ e' σ', State (fun i : Fin κ × ℕ => C i.1) m ∅ e' σ' ∧ One (up m s) σ' ∧ Turns e' ∧
      Zig f b r x (Finset.range (2 * k)) e e' := by
  classical
  have no : ¬ Joins ok c δ f (x j) := fun h => tree_joined (lt j hj) h eq
  obtain ⟨e', σ', A, S', L', u', Z, hA⟩ := exists_state_of_tree S L hm turns h0 away R mono lt all
    N le_rfl
  have out : j ∉ A := fun h => no ((hA j).1 h).2.2
  have g1 := slot b j
  have adj : (C r).Adj (f (x j)) (f (x j + 1)) := R.adj.2 ⟨x j, lt j hj, rfl⟩
  have h1 := Z.free out
  have h2 := fun (i : Fin κ × ℕ) (_ : i ≠ (r, j / 2)) =>
    Z.off R mono lt (fun j hj => ((hA j).1 hj).1) hj out (away j hj okj) i
  have new : ∀ i' g' p' q', e' i' g' = some (p', q') →
      s(f (x j), f (x j + 1)) ≠ s(p', q') := fun i' g' p' q' h k => by
    have := (L'.entry h).2
    rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this eq, this eq.symm]
  obtain ⟨w1, w2⟩ := S'.whole_pair_of h1 h2 (by omega)
  have Z' := Z.put j
  obtain e₁ : insert j A = Finset.range (2 * k) := by
    ext i
    rw [Finset.mem_insert, hA, Finset.mem_range]
    constructor
    · rintro (rfl | h)
      exacts [hj, h.1]
    · exact fun h => (mem i h).imp_right fun h' => ⟨h, lt i h, h'⟩
  rw [e₁] at Z'
  exact ⟨_, _, S'.put_of h1 h2 (by omega) adj (by simp) fun g' p' q' _ h => new _ _ _ _ h,
    L'.neutral S' (by omega) w1 w2 adj.ne eq (count_le_one.1 one), u'.put new, Z'⟩

/-- **All the tours joined by one cycle in two gaps**, at steps that are `ok`, if these steps can do
it. Either the tours are `2 k + 1`; or they are `2 k`, and there is always an `ok` step between two
places passed in the same direction. -/
theorem exists_state_of_zigzag (S : State (fun i : Fin κ × ℕ => C i.1) m ∅ e σ)
    (L : Level m ∅ s e σ c δ) (hm : b + 2 ≤ m) (turns : Turns e)
    (h0 : ∀ i g, i.1 = r → b ≤ g ∧ g < b + 2 → e i g = none)
    (away : ∀ t < N, ok t = true → ∀ i g p q, b ≤ g ∧ g < b + 2 → e i g = some (p, q) →
      f t ≠ p ∧ f t ≠ q ∧ f (t + 1) ≠ p ∧ f (t + 1) ≠ q)
    (R : IsRun (C r) f N)
    (one : count (tree ok c δ f N).1 ≤ 1)
    (card : count c = 2 * k + 1 ∨ count c = 2 * k ∧ ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) →
        ∃ y < N, ok y = true ∧ ε (f y) = ε (f (y + 1))) :
    ∃ e' σ', ∃ x : ℕ → ℕ, (∀ i j, i < j → j < 2 * k → x i < x j) ∧ (∀ j < 2 * k, x j < N) ∧
      State (fun i : Fin κ × ℕ => C i.1) m ∅ e' σ' ∧ One (up m s) σ' ∧ Turns e' ∧
        Zig f b r x (Finset.range (2 * k)) e e' := by
  classical
  rcases card with card | ⟨card, last⟩
  · obtain ⟨e', σ', x, mono, lt, S', L', u', Z⟩ := exists_level_of_zigzag (k := k) S L hm turns h0
      away R (by have := one_le_count (c := (tree ok c δ f N).1); omega)
    exact ⟨e', σ', x, mono, fun j hj => (lt j hj).1, S', L'.one one, u', Z⟩
  obtain ⟨y, hy, oky, eq⟩ := last (tree ok c δ f N).2 (tree_dir L.label L.dir) fun i g p q h =>
    (tree_keep (i := 0) (Nat.zero_le _) (L.entry h)).2
  obtain ⟨x, mono, lt, all, j, hj, rfl, mem⟩ := exists_order_of_last card one hy
    fun h => tree_joined hy h eq
  obtain ⟨e', σ', h⟩ := exists_state_of_last S L hm turns h0
    (fun j hj o i p q h => away _ (lt j hj) o i _ p q (slot b j) h) R one mono lt all hj mem oky eq
  exact ⟨e', σ', x, mono, lt, h⟩

end block

/-! ### The other gaps -/

section fill

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T}
  {e : Fin 3 × ℕ → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T} {r : Fin 3} {l : ℕ}
  {W : Finset T}

/-- One tour is left. The cycle `r` may have many edges in the gaps before `l`, and in the two last
of these gaps their ends are in `W`; elsewhere there is at most one edge of each cycle in each
gap. -/
structure Held (C : Fin 3 → SimpleGraph T) (m : ℕ) (s : T) (r : Fin 3) (l : ℕ) (W : Finset T)
    (e : Fin 3 × ℕ → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) : Prop where
  state : State (fun i : Fin 3 × ℕ => C i.1) m ∅ e σ
  one : One (up m s) σ
  turns : Turns e
  extra : ∀ i g, i.2 ≠ 0 ∨ i.1 = r ∧ g < l → e i g ≠ none → i.1 = r ∧ g < l
  inW : ∀ i g, i.2 ≠ 0 ∨ i.1 = r ∧ g < l → l ≤ g + 2 → ends (e i g) ⊆ W

/-- Few places to avoid when the cycle `ρ` is exchanged in the gaps `g` and `g + 1`: `F` holds the
ends of the other edges in the two gaps, `E` those of the same cycle in the gaps next to them. -/
def Away (e : Fin 3 × ℕ → ℕ → Option (T × T)) (ρ : Fin 3) (g : ℕ) : Prop :=
  ∃ F E : Finset T, 3 * F.card + E.card < Fintype.card T ∧
    (∀ i j, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → ends (e i j) ⊆ F) ∧
      ∀ i j, i.1 = ρ → j = g + 2 ∨ g = j + 1 → ends (e i j) ⊆ E

/-- There are few places to avoid if the layers are long for the number of places in `W`. -/
theorem Held.exists_away (H : Held C m s r l W e σ)
    (size : 3 * W.card + 16 < Fintype.card T) (size' : W.card + 28 < Fintype.card T) {ρ : Fin 3}
    {g : ℕ} (hρ : ρ ≠ r ∧ l = g + 2 ∨ l ≤ g) : Away e ρ g := by
  let P (R : Finset (Fin 3)) := R.biUnion fun ρ' => ends (e (ρ', 0) g) ∪ ends (e (ρ', 0) (g + 1))
  have cP : ∀ R, (P R).card ≤ R.card * 4 := fun R =>
    Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
      (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
  have inP : ∀ {R ρ' j}, ρ' ∈ R → j = g ∨ j = g + 1 → ends (e (ρ', 0) j) ⊆ P R := by
    rintro R ρ' j h (rfl | rfl) y hy <;> refine Finset.mem_biUnion.2 ⟨ρ', h, ?_⟩
    exacts [Finset.mem_union_left _ hy, Finset.mem_union_right _ hy]
  let E₀ := ends (e (ρ, 0) (g + 2)) ∪ ends (e (ρ, 0) (g - 1))
  have cE : E₀.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
  have inE : ∀ {j}, j = g + 2 ∨ g = j + 1 → ends (e (ρ, 0) j) ⊆ E₀ := by
    rintro j (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right]
  rcases hρ with ⟨ne, rfl⟩ | g2
  · have no : ∀ ρ' a j, a ≠ 0 → ρ' ≠ r → e (ρ', a) j = none := fun ρ' a j ha h => by
      by_contra k
      exact h (H.extra (ρ', a) j (Or.inl ha) k).1
    refine ⟨W ∪ P ((Finset.univ.erase ρ).erase r), E₀, ?_, fun i j hi hj => ?_,
      fun i j hi hj => ?_⟩
    · have h1 := Finset.card_union_le W (P ((Finset.univ.erase ρ).erase r))
      have h2 := cP ((Finset.univ.erase ρ).erase r)
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ r⟩),
        Finset.card_erase_of_mem (Finset.mem_univ ρ), Finset.card_univ, Fintype.card_fin] at h2
      omega
    · obtain ⟨ρ', a⟩ := i
      by_cases h : a ≠ 0 ∨ ρ' = r
      · exact (H.inW _ j (h.imp_right fun h => ⟨h, by omega⟩) (by omega)).trans
          Finset.subset_union_left
      · push Not at h
        obtain ⟨rfl, h⟩ := h
        refine (inP (Finset.mem_erase.2 ⟨h, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩) hj).trans
          Finset.subset_union_right
        rintro rfl
        exact hi rfl
    · obtain ⟨ρ', a⟩ := i
      obtain rfl : ρ' = ρ := hi
      by_cases h : a = 0
      · subst h; exact inE hj
      · simp [no ρ' a j h ne, ends]
  · refine ⟨P (Finset.univ.erase ρ), W ∪ E₀, ?_, fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · have h1 := Finset.card_union_le W E₀
      have h2 := cP (Finset.univ.erase ρ)
      rw [Finset.card_erase_of_mem (Finset.mem_univ ρ), Finset.card_univ,
        Fintype.card_fin] at h2
      omega
    · obtain ⟨ρ', a⟩ := i
      by_cases h : a = 0
      · subst h
        refine inP (Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩) hj
        rintro rfl
        exact hi rfl
      · have : e (ρ', a) j = none := by
          by_contra k
          have := (H.extra (ρ', a) j (Or.inl h) k).2
          omega
        simp [this, ends]
    · obtain ⟨ρ', a⟩ := i
      obtain rfl : ρ' = ρ := hi
      by_cases h : a = 0
      · subst h; exact (inE hj).trans Finset.subset_union_right
      · exact (H.inW (ρ', a) j (Or.inl h) (by omega)).trans Finset.subset_union_left

/-- There are few places to avoid from the gap `l` on. -/
theorem Held.exists_away_later (H : Held C m s r l W e σ) (size : 29 ≤ Fintype.card T) {ρ : Fin 3}
    {g : ℕ} (hg : l ≤ g) (hρ : ρ ≠ r ∨ l < g) : Away e ρ g := by
  let P := (Finset.univ.erase ρ).biUnion fun ρ' => ends (e (ρ', 0) g) ∪ ends (e (ρ', 0) (g + 1))
  have cP : P.card ≤ 2 * 4 := by
    have h : P.card ≤ (Finset.univ.erase ρ).card * 4 := Finset.card_biUnion_le_card_mul _ _ _
      fun i _ => (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
    rwa [Finset.card_erase_of_mem (Finset.mem_univ ρ), Finset.card_univ, Fintype.card_fin] at h
  let E₀ := ends (e (ρ, 0) (g + 2)) ∪ ends (e (ρ, 0) (g - 1))
  have cE : E₀.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) (card_ends _))
  have no : ∀ ρ' a j, a ≠ 0 → ρ' ≠ r ∨ l ≤ j → e (ρ', a) j = none := fun ρ' a j ha h => by
    by_contra k
    have := H.extra (ρ', a) j (Or.inl ha) k
    rcases h with h | h
    · exact h this.1
    · omega
  refine ⟨P, E₀, by omega, fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · obtain ⟨ρ', a⟩ := i
    by_cases h : a = 0
    · subst h
      refine fun y hy => Finset.mem_biUnion.2 ⟨ρ', Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · rintro rfl
        exact hi rfl
      · rcases hj with rfl | rfl
        exacts [Finset.mem_union_left _ hy, Finset.mem_union_right _ hy]
    · simp [no ρ' a j h (Or.inr (by omega)), ends]
  · obtain ⟨ρ', a⟩ := i
    obtain rfl : ρ' = ρ := hi
    by_cases h : a = 0
    · subst h
      rcases hj with rfl | rfl
      exacts [Finset.subset_union_left, Finset.subset_union_right]
    · simp [no ρ' a j h (hρ.imp_right (by omega)), ends]

/-- **Two gaps filled**, by the cycle `ρ`, once one tour is left: `F` holds the ends of the other
edges in the two gaps, and `E` those of the same cycle in the gaps next to them. The place `b`
between the two new edges is away from both. -/
theorem State.fill_middle (S : State (fun i : Fin 3 × ℕ => C i.1) m ∅ e σ) (h1 : One (up m s) σ)
    (turns : Turns e) {ρ : Fin 3} (deg : ∀ v, ((C ρ).neighborSet v).encard = 2) {g : ℕ}
    (hg : g + 1 < m) {F E : Finset T} (card : 3 * F.card + E.card < Fintype.card T)
    (hF : ∀ i j, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → ends (e i j) ⊆ F)
    (hE : ∀ i j, i.1 = ρ → j = g + 2 ∨ g = j + 1 → ends (e i j) ⊆ E)
    (h0 : e (ρ, 0) g = none) (h0' : e (ρ, 0) (g + 1) = none) :
    ∃ e' σ', State (fun i : Fin 3 × ℕ => C i.1) m ∅ e' σ' ∧ One (up m s) σ' ∧ Turns e' ∧
      (∀ i j, i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 → e' i j = e i j) ∧
        ∃ u b w, b ∉ F ∧ b ∉ E ∧ e' (ρ, 0) g = some (u, b) ∧ e' (ρ, 0) (g + 1) = some (b, w) := by
  obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc, bE, -⟩ := exists_three deg F E card
  have mem : ∀ {i j p q}, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → e i j = some (p, q) →
      p ∈ F ∧ q ∈ F := by
    intro i j p q hi hj h
    constructor <;> refine hF i j hi hj ?_ <;> simp [ends, h]
  have next : ∀ {i j p q}, i.1 = ρ → j = g + 2 ∨ g = j + 1 → e i j = some (p, q) →
      b ≠ p ∧ b ≠ q := by
    intro i j p q hi hj h
    have : b ∉ ends (e i j) := fun k => bE (hE i j hi hj k)
    simpa [ends, h] using this
  obtain ⟨u, w, huw, σ', S', h1'⟩ := S.pair_at h1 hg h0 h0' hab hbc hac
    (fun x hx j hj i hi p q h => by
      have := mem hi hj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor <;> rintro rfl <;> rcases hx with rfl | rfl | rfl <;> tauto)
    (fun j p q hj h => by
      have hb := next rfl hj h
      constructor <;> intro k <;> rcases Sym2.eq_iff.1 k with ⟨k, k'⟩ | ⟨k, k'⟩ <;> tauto)
    (by simp)
  have uw : u ≠ w := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac; exact hac.symm]
  refine ⟨_, σ', S', h1', turns.put_two uw (fun i j p q h1 h2 h3 => ?_) fun i j p q => next,
    fun i j h => ?_, u, b, w, hb, bE, ?_, ?_⟩
  · have := mem h1 h2 h3
    exact ⟨fun k => hb (k ▸ this.1), fun k => hb (k ▸ this.2)⟩
  · have k : ¬ (i = (ρ, 0) ∧ j = g + 1) := by tauto
    have k' : ¬ (i = (ρ, 0) ∧ j = g) := by tauto
    simp only [LayerStages.put, k, k', ite_false]
  · simp [LayerStages.put]
  · simp [LayerStages.put]

/-- **Two gaps filled**, by the cycle `ρ`. -/
theorem Held.fill_two (H : Held C m s r l W e σ) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    {ρ : Fin 3} {g : ℕ} (hg : g + 1 < m) (away : Away e ρ g) (hρ : ρ ≠ r ∨ l ≤ g)
    (h0 : e (ρ, 0) g = none) (h0' : e (ρ, 0) (g + 1) = none) :
    ∃ e' σ', Held C m s r l W e' σ' ∧
      (∀ i j, i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 → e' i j = e i j) ∧
        e' (ρ, 0) g ≠ none ∧ e' (ρ, 0) (g + 1) ≠ none := by
  obtain ⟨F, E, card, hF, hE⟩ := away
  obtain ⟨e', σ', S', h1', u', old, u, b, w, -, -, n1, n2⟩ :=
    H.state.fill_middle H.one H.turns (deg ρ) hg card hF hE h0 h0'
  have same : ∀ {i : Fin 3 × ℕ} {j}, i.2 ≠ 0 ∨ i.1 = r ∧ j < l → i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 :=
    fun {i j} h => by
      by_contra k
      push Not at k
      obtain ⟨rfl, k⟩ := k
      rcases h with h | ⟨h, h'⟩
      · exact h rfl
      · rcases hρ with h1 | h1
        · exact h1 h
        · have := k (by omega)
          omega
  refine ⟨e', σ', ⟨S', h1', u', fun i j h => ?_, fun i j h => ?_⟩, old, ?_, ?_⟩
  · rw [old i j (same h)]
    exact H.extra i j h
  · rw [old i j (same h)]
    exact H.inW i j h
  · simp [n1]
  · simp [n2]

/-- **Gaps filled two at a time**, by the cycle `ρ`, from the gap `g` on. -/
theorem Held.fill_run (deg : ∀ r v, ((C r).neighborSet v).encard = 2) {ρ : Fin 3} {l' : ℕ}
    (away : ∀ {g e σ}, Held C m s r l W e σ → Even g → l' ≤ g → Away e ρ g) (n : ℕ) :
    ∀ {g : ℕ} {e : Fin 3 × ℕ → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}, Held C m s r l W e σ →
      g + 2 * n ≤ m → Even g → l' ≤ g → ρ ≠ r ∨ l ≤ g →
      (∀ j, g ≤ j → j < g + 2 * n → e (ρ, 0) j = none) →
      ∃ e' σ', Held C m s r l W e' σ' ∧
        (∀ i j, i ≠ (ρ, 0) ∨ j < g ∨ g + 2 * n ≤ j → e' i j = e i j) ∧
          ∀ j, g ≤ j → j < g + 2 * n → e' (ρ, 0) j ≠ none := by
  induction n with
  | zero => exact fun {g e σ} H _ _ _ _ _ => ⟨e, σ, H, fun _ _ _ => rfl, fun j _ _ => by omega⟩
  | succ n ih =>
    intro g e σ H hg ev hl hρ h0
    obtain ⟨e₁, σ₁, H₁, z₁, a₁, b₁⟩ := H.fill_two deg (ρ := ρ) (g := g) (by omega)
      (away H ev hl) hρ (h0 _ le_rfl (by omega)) (h0 _ (by omega) (by omega))
    obtain ⟨e₂, σ₂, H₂, z₂, a₂⟩ := ih (g := g + 2) H₁ (by omega) (ev.add even_two)
      (by omega) (hρ.imp_right (by omega)) fun j h1 h2 => by
        rw [z₁ _ _ (Or.inr (by omega)), h0 _ (by omega) (by omega)]
    refine ⟨e₂, σ₂, H₂, fun i j h => ?_, fun j h1 h2 => ?_⟩
    · rw [z₂ i j (h.imp_right (by omega)), z₁ i j (h.imp_right (by omega))]
    · rcases Nat.lt_or_ge j (g + 2) with h | h
      · rw [z₂ _ _ (Or.inr (Or.inl h))]
        obtain rfl | rfl : j = g ∨ j = g + 1 := by omega
        exacts [a₁, b₁]
      · exact a₂ j h (by omega)

/-- **All the other gaps.** The cycle `ρ` has an edge in each gap, from the gap `l` on for `r`, but
for those from `lo ρ` to `hi ρ`. These are filled two at a time. -/
theorem Held.fill_all (H : Held C m s r l W e σ) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    {lo hi : Fin 3 → ℕ} (evenlo : ∀ ρ, Even (lo ρ)) (even : ∀ ρ, Even (hi ρ))
    (lohi : ∀ ρ, lo ρ ≤ hi ρ) (two : l ≤ lo r) (le : ∀ ρ, hi ρ ≤ m)
    (away : ∀ {ρ g e σ}, Held C m s r l W e σ → Even g → lo ρ ≤ g → Away e ρ g)
    (he : ∀ ρ g, (ρ = r → l ≤ g) → g < m → (e (ρ, 0) g ≠ none ↔ g < lo ρ ∨ hi ρ ≤ g)) :
    ∃ e₂ σ₂, Held C m s r l W e₂ σ₂ ∧ (∀ i g, i.1 = r → g < l → e₂ i g = e i g) ∧
      (∀ i g, e i g ≠ none ∨ m ≤ g → e₂ i g = e i g) ∧
        ∀ ρ g, (ρ = r → l ≤ g) → g < m → ∃ p q, (C ρ).Adj p q ∧
        (∃ j : Fin 3 × ℕ, j.1 = ρ ∧ e₂ j g = some (p, q)) ∧
          ∀ (j : Fin 3 × ℕ) p' q', j.1 = ρ → e₂ j g = some (p', q') → p' = p ∧ q' = q := by
  obtain ⟨e₂, σ₂, H₂, z₂, y₂, f₂⟩ : ∃ e₂ σ₂, Held C m s r l W e₂ σ₂ ∧
      (∀ i g, i.1 = r → g < l → e₂ i g = e i g) ∧
        (∀ i g, e i g ≠ none ∨ m ≤ g → e₂ i g = e i g) ∧
          ∀ ρ g, (ρ = r → l ≤ g) → g < m → e₂ (ρ, 0) g ≠ none := by
    suffices key : ∀ R : Finset (Fin 3), ∃ e₂ σ₂, Held C m s r l W e₂ σ₂ ∧
        (∀ i g, i.1 = r → g < l → e₂ i g = e i g) ∧
          (∀ i g, e i g ≠ none ∨ m ≤ g → e₂ i g = e i g) ∧
            ∀ ρ g, (ρ = r → l ≤ g) → g < m → (e₂ (ρ, 0) g ≠ none ↔
            ρ ∈ R ∨ g < lo ρ ∨ hi ρ ≤ g) by
      obtain ⟨e₂, σ₂, H₂, z₂, y₂, f₂⟩ := key Finset.univ
      exact ⟨e₂, σ₂, H₂, z₂, y₂, fun ρ g h1 h2 => (f₂ ρ g h1 h2).2 (Or.inl (Finset.mem_univ _))⟩
    intro R
    induction R using Finset.induction_on with
    | empty => exact ⟨e, σ, H, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun ρ g h1 h2 => by simp [he ρ g h1 h2]⟩
    | insert ρ R hρ ih =>
      obtain ⟨e₂, σ₂, H₂, z₂, y₂, f₂⟩ := ih
      obtain ⟨n, hn⟩ : ∃ n, lo ρ + 2 * n = hi ρ := by
        obtain ⟨a, ha⟩ := evenlo ρ
        obtain ⟨b, hb⟩ := even ρ
        have := lohi ρ
        exact ⟨b - a, by omega⟩
      have low : ρ ≠ r ∨ l ≤ lo ρ := by
        by_cases h : ρ = r
        exacts [Or.inr (h ▸ two), Or.inl h]
      have := le ρ
      obtain ⟨e₃, σ₃, H₃, z₃, f₃⟩ := Held.fill_run (l' := lo ρ) deg away n H₂
        (by omega) (evenlo ρ) le_rfl low fun j j1 j2 => by
          by_contra h
          rcases (f₂ ρ j (fun h => by subst h; omega) (by omega)).1 h with h | h
          exacts [hρ h, by omega]
      refine ⟨e₃, σ₃, H₃, fun i g k1 k2 => ?_, fun i g k => ?_, fun ρ' g k1 k2 => ?_⟩
      · rw [z₃ i g, z₂ i g k1 k2]
        by_cases h : i = (ρ, 0)
        · subst h
          exact Or.inr (Or.inl (by have := low.resolve_left (not_not.2 k1); omega))
        · exact Or.inl h
      · rw [z₃ i g, y₂ i g k]
        by_cases h : i = (ρ, 0)
        · subst h
          refine Or.inr ?_
          rcases Nat.lt_or_ge g m with h1 | h1
          · by_cases h2 : ρ = r → l ≤ g
            · have := (he ρ g h2 h1).1 (k.resolve_right (by omega))
              omega
            · push Not at h2
              have := low.resolve_left (not_not.2 h2.1)
              omega
          · omega
        · exact Or.inl h
      · by_cases h : ρ' = ρ
        · subst h
          simp only [Finset.mem_insert_self, true_or, iff_true]
          by_cases h5 : lo ρ' ≤ g ∧ g < hi ρ'
          · exact f₃ g h5.1 (by omega)
          · rw [z₃ _ _ (Or.inr (by omega))]
            exact (f₂ ρ' g k1 k2).2 (Or.inr (by omega))
        · rw [z₃ _ _ (Or.inl (by simp [h])), f₂ ρ' g k1 k2, Finset.mem_insert]
          simp [h]
  refine ⟨e₂, σ₂, H₂, z₂, y₂, fun ρ g h1 h2 => ?_⟩
  obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (f₂ ρ g h1 h2)
  refine ⟨p, q, H₂.state.adj h, ⟨_, rfl, h⟩, ?_⟩
  rintro ⟨ρ', a⟩ p' q' rfl h'
  have : a = 0 := by
    by_contra k
    obtain ⟨k1, k2⟩ := H₂.extra (ρ', a) g (Or.inl k) (by rw [h']; simp)
    have := h1 k1
    omega
  subst this
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1.symm, h'.2.symm⟩

end fill

/-! ### All together -/

section all

variable [AddCommGroup T] {C : Fin 3 → SimpleGraph T} {e : Fin 3 → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T} {c : T → T} {δ : T → Bool}

/-- The same exchanges, each with the index 0 of its cycle. -/
def main (e : Fin 3 → ℕ → Option (T × T)) (i : Fin 3 × ℕ) (g : ℕ) : Option (T × T) :=
  if i.2 = 0 then e i.1 g else none

omit [AddCommGroup T] in
theorem main_eq {i : Fin 3 × ℕ} {g : ℕ} {p q : T} (h : main e i g = some (p, q)) :
    i.2 = 0 ∧ e i.1 g = some (p, q) := by
  unfold main at h
  split_ifs at h with k
  exact ⟨k, h⟩

omit [AddCommGroup T] in
theorem main_put {ρ : Fin 3} {g : ℕ} {p q : T} :
    main (LayerStages.put e ρ g p q) = LayerStages.put (main e) (ρ, 0) g p q := by
  funext ⟨i, j⟩ g'
  by_cases h : j = 0 <;> by_cases h' : i = ρ ∧ g' = g <;> simp [main, LayerStages.put, h, h']

omit [AddCommGroup T] in
theorem State.main (S : State C m ∅ e σ) :
    State (fun i : Fin 3 × ℕ => C i.1) m ∅ (LayerStages.main e) σ where
  joining := S.joining
  small h := S.small (main_eq h).2
  done h := S.done (main_eq h).2
  whole hg h := S.whole hg fun r p q k => h (r, 0) p q (by simpa [LayerStages.main] using k)
  adj h := S.adj (main_eq h).2
  apart {i i'} _ _ _ _ _ ne h h' := by
    refine S.apart (fun k => ne ?_) (main_eq h).2 (main_eq h').2
    exact Prod.ext k ((main_eq h).1.trans (main_eq h').1.symm)
  turn h h' := S.turn (main_eq h).2 (main_eq h').2
  first h := S.first (main_eq h).2

theorem Level.main (L : Level m ∅ s e σ c δ) : Level m ∅ s (LayerStages.main e) σ c δ where
  label := L.label
  dir := L.dir
  entry h := L.entry (main_eq h).2
  same := L.same
  base := L.base

/-- **The last gap**, from the last layer back to the first. Either no cycle makes an exchange
there, or the layers are an odd number and one does, at an edge `u v`: a cycle other than `r`, which
passes this edge and its image by `s` in the same direction, and has not used the image in the first
gap. -/
def LastGap (C : Fin 3 → SimpleGraph T) (m : ℕ) (s : T) (r : Fin 3)
    (e : Fin 3 → ℕ → Option (T × T)) : Prop :=
  (∀ i, e i m = none) ∨ m % 2 = 0 ∧ ∃ r₀ u v, r₀ ≠ r ∧ e r₀ m = some (u, v) ∧
    (∀ i, i ≠ r₀ → e i m = none) ∧
      (∃ f N, IsRun (C r₀) f N ∧ Dir f N u v ∧ Dir f N (u + s) (v + s)) ∧
        ∃ p q, e r₀ 0 = some (p, q) ∧ s(u + s, v + s) ≠ s(p, q)

theorem LastGap.congr {r : Fin 3} {e' : Fin 3 → ℕ → Option (T × T)} (h : LastGap C m s r e)
    (h0 : ∀ i, e' i 0 = e i 0) (hm : ∀ i, e' i m = e i m) : LastGap C m s r e' := by
  simpa only [LastGap, h0, hm] using h

/-- **All exchanges made, with one in the last gap or none.** The cycle `r` stays in one piece, and
each of the others has one edge in each gap. -/
theorem State.isHamiltonDecomposableInto_last [Finite T] {G : SimpleGraph T} {r : Fin 3}
    {e₂ : Fin 3 × ℕ → ℕ → Option (T × T)}
    (S : State (fun i : Fin 3 × ℕ => C i.1) m ∅ e₂ σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 2 ≤ m) (turns : Turns e₂)
    (h1 : One (up m s) σ) (hl : LastGap C m s r e)
    (keep : ∀ i g, LayerStages.main e i g ≠ none ∨ m ≤ g → e₂ i g = LayerStages.main e i g)
    (zig : (flat (C r) (m + 1) \ gave m Prod.fst e₂ r ⊔ took m Prod.fst e₂ r).Connected)
    (one : ∀ ρ, ρ ≠ r → ∀ g < m, ∃ p q, (C ρ).Adj p q ∧
      (∃ j : Fin 3 × ℕ, j.1 = ρ ∧ e₂ j g = some (p, q)) ∧
        ∀ (j : Fin 3 × ℕ) p' q', j.1 = ρ → e₂ j g = some (p', q') → p' = p ∧ q' = q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have conn : ∀ ρ, (flat (C ρ) (m + 1) \ gave m Prod.fst e₂ ρ ⊔
      took m Prod.fst e₂ ρ).Connected := fun ρ => by
    by_cases h : ρ = r
    · exact h ▸ zig
    · exact connected_single (hC ρ) (by omega) (one ρ h)
  rcases hl with hl | ⟨even, r₀, u, v, rr, w1, w2, ⟨f, N, R, d1, d2⟩, p, q, e0, ne⟩
  · refine S.isHamiltonDecomposableInto_several (π := Prod.fst) hC hd hm (fun i => ?_) turns h1 conn
    rw [keep i m (Or.inr le_rfl)]
    simp only [LayerStages.main, hl, ite_self]
  have top : ∀ i p' q', e₂ i m = some (p', q') → i.1 = r₀ ∧ p' = u ∧ q' = v := fun i p' q' h => by
    rw [keep i m (Or.inr le_rfl)] at h
    have h := (main_eq h).2
    by_cases k : i.1 = r₀
    · rw [k, w1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨k, h.1.symm, h.2.symm⟩
    · rw [w2 _ k] at h
      cases h
  have old : ∀ {g x}, e r₀ g = some x → e₂ (r₀, 0) g = some x := fun {g x} h => by
    have h' : LayerStages.main e (r₀, 0) g = some x := by simpa [LayerStages.main] using h
    rw [keep _ _ (Or.inl (by rw [h']; simp)), h']
  refine S.isHamiltonDecomposableInto_around (π := Prod.fst) hC hd (by omega) (Or.inr hm) turns
    (fun i p' q' h => ?_) (fun i i' a b a' b' hi h h' => ?_) h1 fun ρ => ?_
  · obtain ⟨h2, rfl, rfl⟩ := top _ _ _ h
    exact h2 ▸ R.adj_of_dir d2
  · obtain ⟨h2, rfl, rfl⟩ := top _ _ _ h
    obtain ⟨x, y, -, -, uni⟩ := one r₀ rr 0 (by omega)
    obtain ⟨rfl, rfl⟩ := uni _ _ _ (hi.symm.trans h2) h'
    obtain ⟨rfl, rfl⟩ := uni _ _ _ rfl (old e0)
    exact ne
  · by_cases h : ρ = r₀
    · subst h
      exact connected_around_wrap (π := Prod.fst) R (by omega) even (one ρ rr) ⟨_, rfl, old w1⟩
        (fun j p' q' _ k => (top _ _ _ k).2) d1 d2
    · exact connected_around_of (π := Prod.fst) (fun i hi => by
        by_contra k
        obtain ⟨⟨p', q'⟩, k⟩ := Option.ne_none_iff_exists'.1 k
        exact h (hi.symm.trans (top _ _ _ k).1)) (fun i g p' q' _ k => (S.adj k).ne) (conn ρ)

/-- **The last gaps**, once one tour is left. The cycle `r` has its `2 k` edges in the two first
gaps. The cycle `ρ` has an edge in the other gaps, but for those from `lo ρ` to `hi ρ`: these are
filled two at a time. -/
theorem isHamiltonDecomposableInto_of_zig [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {r : Fin 3} {lo hi : Fin 3 → ℕ}
    (evenlo : ∀ ρ, Even (lo ρ)) (even : ∀ ρ, Even (hi ρ)) (lohi : ∀ ρ, lo ρ ≤ hi ρ)
    (two : 2 ≤ lo r) (le : ∀ ρ, hi ρ ≤ m)
    (he : ∀ ρ g, g ≠ m → (e ρ g ≠ none ↔ (g < lo ρ ∨ hi ρ ≤ g) ∧ g < m ∧ (ρ = r → 2 ≤ g)))
    (hl : LastGap C m s r e)
    {k : ℕ} (k1 : 1 ≤ k)
    (size : 12 * k + 16 < Fintype.card T ∧ 4 * k + 28 < Fintype.card T ∨
      29 ≤ Fintype.card T ∧ 4 ≤ lo r ∧ ∀ ρ, 2 ≤ lo ρ)
    {f : ℕ → T} {N : ℕ} (R : IsRun (C r) f N) {e₁ : Fin 3 × ℕ → ℕ → Option (T × T)}
    {σ₁ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {x : ℕ → ℕ}
    (mono : ∀ i j, i < j → j < 2 * k → x i < x j) (lt : ∀ j < 2 * k, x j < N)
    (S₁ : State (fun i : Fin 3 × ℕ => C i.1) m ∅ e₁ σ₁) (o₁ : One (up m s) σ₁) (u₁ : Turns e₁)
    (Z : Zig f 0 r x (Finset.range (2 * k)) (LayerStages.main e) e₁) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have hm : 2 ≤ m := two.trans ((lohi r).trans (le r))
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have none₀ : ∀ ρ g, g < 2 → ¬ ((g < lo ρ ∨ hi ρ ≤ g) ∧ g < m ∧ (ρ = r → 2 ≤ g)) →
      e ρ g = none := fun ρ g h2 h => by
    by_contra h'
    exact h ((he ρ g (by omega)).1 h')
  let W := (Finset.range (2 * k)).biUnion fun j => {f (x j), f (x j + 1)}
  have cW : W.card ≤ 2 * k * 2 := by
    have h := Finset.card_biUnion_le_card_mul (Finset.range (2 * k))
      (fun j => ({f (x j), f (x j + 1)} : Finset T)) 2 fun _ _ => Finset.card_le_two
    rwa [Finset.card_range] at h
  have H₁ : Held C m s r 2 W e₁ σ₁ := by
    have key : ∀ i g, i.2 ≠ 0 ∨ i.1 = r ∧ g < 2 → e₁ i g ≠ none →
        ends (e₁ i g) ⊆ W ∧ i.1 = r ∧ g < 2 := fun i g h h' => by
      rcases Nat.lt_or_ge g 2 with hg | hg
      · obtain ⟨⟨p, q⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
        rcases (Z.low _ _ _ _ hg).1 h' with ⟨j, hj, rfl, -, rfl, rfl⟩ | h1
        swap
        · obtain ⟨h1, h2⟩ := main_eq h1
          rcases h with h | h
          · exact absurd h1 h
          · rw [none₀ i.1 g hg fun h3 => by have := h3.2.2 h.1; omega] at h2; cases h2
        refine ⟨?_, rfl, hg⟩
        rw [h']
        exact fun y hy => Finset.mem_biUnion.2 ⟨j, hj, hy⟩
      · refine absurd ?_ h'
        rw [Z.high i g hg]
        simp [main, h.resolve_right (by omega)]
    refine ⟨S₁, o₁, u₁, fun i g h h' => (key i g h h').2, fun i g h _ => ?_⟩
    by_cases h' : e₁ i g = none
    · simp [h', ends]
    · exact (key i g h h').1
  -- the gaps that are left
  obtain ⟨e₂, σ₂, H₂, z₂, y₂, one⟩ := H₁.fill_all deg evenlo even lohi two le
    (fun {ρ g e σ} H ev hl => by
      have low : ρ = r → 2 ≤ lo ρ := by rintro rfl; exact two
      have g1 : g ≠ 1 := by rintro rfl; simp at ev
      rcases size with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · refine H.exists_away (by omega) (by omega) ?_
        by_cases h : ρ = r
        · exact Or.inr ((low h).trans hl)
        · rcases Nat.lt_or_ge g 2 with h' | h'
          exacts [Or.inl ⟨h, by omega⟩, Or.inr h']
      · refine H.exists_away_later h1 ((h3 ρ).trans hl) ?_
        by_cases h : ρ = r
        · subst h; exact Or.inr (by omega)
        · exact Or.inl h) fun ρ g h1 h2 => by
      have old : e₁ (ρ, 0) g ≠ none ↔ e ρ g ≠ none := by
        rcases Nat.lt_or_ge g 2 with hg | hg
        · have key : ∀ p q, e₁ (ρ, 0) g = some (p, q) ↔ e ρ g = some (p, q) := fun p q => by
            rw [Z.low _ _ _ _ hg]
            refine ⟨fun h => ?_, fun h => Or.inr (by simpa [main] using h)⟩
            rcases h with ⟨j, -, h4, -⟩ | h
            · have := h1 (congrArg Prod.fst h4)
              omega
            · exact (main_eq h).2
          simp only [Option.ne_none_iff_exists', Prod.exists, key]
        · rw [Z.high _ g hg]
          simp [main]
      rw [old, he _ _ h2.ne]
      exact ⟨fun h => h.1, fun h => ⟨h, h2, h1⟩⟩
  refine H₂.state.isHamiltonDecomposableInto_last hC hd hm H₂.turns H₂.one hl (fun i g h => ?_)
    ?_ fun ρ h g hg => one ρ g (fun k => absurd k h) hg
  · rcases Nat.lt_or_ge g 2 with hg | hg
    · have h := h.resolve_right (by omega)
      obtain ⟨⟨p, q⟩, k⟩ := Option.ne_none_iff_exists'.1 h
      have k' := (Z.low _ _ _ _ hg).2 (Or.inr k)
      rw [y₂ i g (Or.inl (by rw [k']; simp)), k', k]
    · rw [y₂ i g (h.imp_left fun h => by rwa [Z.high i g hg]), Z.high i g hg]
  · refine connected_zigzag (hC r) hm R k1 mono lt (fun j hj => ?_) (fun i g hg p q h h' => ?_)
      fun g h1 h2 => one r g (fun _ => h1) h2
    · have hj' := Nat.mod_lt j two_pos
      refine ⟨(r, j / 2), rfl, ?_⟩
      rw [z₂ _ _ rfl hj']
      exact (Z.low _ _ _ _ hj').2 (Or.inl ⟨j, Finset.mem_range.2 hj, rfl, rfl, rfl, rfl⟩)
    · rw [z₂ _ _ h hg] at h'
      obtain ⟨j, hj, -, h1, h2, h3⟩ := ((Z.low _ _ _ _ hg).1 h').resolve_right fun h1 => by
        have h2 := (main_eq h1).2
        rw [none₀ i.1 g hg fun h3 => by have := h3.2.2 h; omega] at h2
        cases h2
      exact ⟨j, Finset.mem_range.1 hj, h1.symm, h2, h3⟩

/-- **One cycle joins the tours in the two first gaps**, at steps of its run that are `ok`. Some
exchanges are made before that. The cycle `ρ` has made them in all gaps but those from `lo ρ` to
`hi ρ`, and the cycle `r` has made none in the two first gaps. Those that the others have made there
are away from the `ok` steps. -/
theorem isHamiltonDecomposableInto_of_zigzag_off [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (S : State C m ∅ e σ)
    (L : Level m ∅ s e σ c δ) {r : Fin 3} {lo hi : Fin 3 → ℕ} (evenlo : ∀ ρ, Even (lo ρ))
    (even : ∀ ρ, Even (hi ρ)) (lohi : ∀ ρ, lo ρ ≤ hi ρ) (two : 2 ≤ lo r) (le : ∀ ρ, hi ρ ≤ m)
    (he : ∀ ρ g, g ≠ m → (e ρ g ≠ none ↔ (g < lo ρ ∨ hi ρ ≤ g) ∧ g < m ∧ (ρ = r → 2 ≤ g)))
    (hl : LastGap C m s r e)
    {k : ℕ} (k1 : 1 ≤ k)
    (size : 12 * k + 16 < Fintype.card T ∧ 4 * k + 28 < Fintype.card T ∨
      29 ≤ Fintype.card T ∧ 4 ≤ lo r ∧ ∀ ρ, 2 ≤ lo ρ)
    {f : ℕ → T} {N : ℕ} (R : IsRun (C r) f N) {ok : ℕ → Bool}
    (away : ∀ t < N, ok t = true → ∀ ρ g p q, g < 2 → e ρ g = some (p, q) →
      f t ≠ p ∧ f t ≠ q ∧ f (t + 1) ≠ p ∧ f (t + 1) ≠ q)
    (one : count (tree ok c δ f N).1 ≤ 1)
    (card : count c = 2 * k + 1 ∨ count c = 2 * k ∧ ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) →
        ∃ y < N, ok y = true ∧ ε (f y) = ε (f (y + 1))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have hm : 2 ≤ m := two.trans ((lohi r).trans (le r))
  have none₀ : ∀ ρ g, g < 2 → ¬ ((g < lo ρ ∨ hi ρ ≤ g) ∧ g < m ∧ (ρ = r → 2 ≤ g)) →
      e ρ g = none := fun ρ g h2 h => by
    by_contra h'
    exact h ((he ρ g (by omega)).1 h')
  obtain ⟨e₁, σ₁, x, mono, lt, S₁, o₁, u₁, Z⟩ := exists_state_of_zigzag S.main L.main hm
    (fun i i' g p q p' q' h h1 h2 => by
      refine S.turn (main_eq h1).2 ?_
      rw [h]
      exact (main_eq h2).2)
    (fun i g hi hg => by
      simp only [main, none₀ i.1 g (by omega) (fun h => by have := h.2.2 hi; omega), ite_self])
    (fun t ht h i g p q hg h' => away t ht h i.1 g p q (by omega) (main_eq h').2) R (k := k) one
    (card.imp_right fun h => ⟨h.1, fun ε h1 h2 => h.2 ε h1 fun i g p q h3 =>
      h2 (i, 0) g p q (by simpa [main] using h3)⟩)
  exact isHamiltonDecomposableInto_of_zig hC hd evenlo even lohi two le he hl k1 size R mono lt
    S₁ o₁ u₁ Z

/-- **The same with one exchange more at the end.** The tours are an odd number, and the cycle `r`
makes an exchange in the gap `g₀` at an edge whose ends are then passed in the same direction. The
others may have made theirs in that gap, elsewhere. -/
theorem isHamiltonDecomposableInto_of_zigzag_late [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (S : State C m ∅ e σ)
    (L : Level m ∅ s e σ c δ) {r : Fin 3} {lo hi : Fin 3 → ℕ} (evenlo : ∀ ρ, Even (lo ρ))
    (even : ∀ ρ, Even (hi ρ)) (lohi : ∀ ρ, lo ρ ≤ hi ρ) (two : 2 ≤ lo r) (le : ∀ ρ, hi ρ ≤ m)
    {g₀ : ℕ} (hg₀ : 2 ≤ g₀) (gm : g₀ < m) (h₀ : e r g₀ = none)
    (he : ∀ ρ g, e ρ g ≠ none ∨ ρ = r ∧ g = g₀ ↔
      (g < lo ρ ∨ hi ρ ≤ g) ∧ g < m ∧ (ρ = r → 2 ≤ g))
    {k : ℕ} (k1 : 1 ≤ k)
    (size : 12 * k + 16 < Fintype.card T ∧ 4 * k + 28 < Fintype.card T ∨
      29 ≤ Fintype.card T ∧ 4 ≤ lo r ∧ ∀ ρ, 2 ≤ lo ρ)
    {f : ℕ → T} {N : ℕ} (R : IsRun (C r) f N) {ok : ℕ → Bool}
    (away : ∀ t < N, ok t = true → ∀ ρ g p q, g < 2 → e ρ g = some (p, q) →
      f t ≠ p ∧ f t ≠ q ∧ f (t + 1) ≠ p ∧ f (t + 1) ≠ q)
    (one : count (tree ok c δ f N).1 ≤ 1) (card : count c = 2 * k + 1)
    (last : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) → ∃ a b, (C r).Adj a b ∧ ε a = ε b ∧
        ∀ i p q, e i g₀ = some (p, q) → a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have none₀ : ∀ g, g < 2 → e r g = none := fun g h => by
    by_contra h'
    have := ((he r g).1 (Or.inl h')).2.2 rfl
    omega
  obtain ⟨e₁, σ₁, x, mono, lt, S₁, L₁, u₁, Z⟩ := exists_level_of_zigzag S.main L.main
    (two.trans ((lohi r).trans (le r)))
    (fun i i' g p q p' q' h h1 h2 => by
      refine S.turn (main_eq h1).2 ?_
      rw [h]
      exact (main_eq h2).2)
    (fun i g hi hg => by
      obtain ⟨i, j⟩ := i
      obtain rfl : i = r := hi
      simp only [main, none₀ g (by omega : g < 2), ite_self])
    (fun t ht h i g p q hg h' => away t ht h i.1 g p q (by omega) (main_eq h').2) R (k := k)
    (by have := one_le_count (c := (tree ok c δ f N).1); omega)
  obtain ⟨a, b, ab, eq, far⟩ := last (tree ok c δ f N).2 (tree_dir L.label L.dir) fun i g p q h =>
    (tree_keep (i := 0) (Nat.zero_le _) (L.entry h)).2
  have empty : e₁ (r, 0) g₀ = none := by
    rw [Z.high _ g₀ hg₀]
    simp only [main, h₀, ite_self]
  have new : ∀ i' g' p' q', e₁ i' g' = some (p', q') → s(a, b) ≠ s(p', q') :=
    fun i' g' p' q' h k => by
      have := (L₁.entry h).2
      rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this eq, this eq.symm]
  have h2 : ∀ i : Fin 3 × ℕ, i ≠ (r, 0) → ∀ p' q', e₁ i g₀ = some (p', q') →
      a ≠ p' ∧ a ≠ q' ∧ b ≠ p' ∧ b ≠ q' := fun i _ p' q' h => by
    rw [Z.high _ g₀ hg₀] at h
    exact far _ _ _ (main_eq h).2
  obtain ⟨w1, w2⟩ := S₁.whole_pair_of empty h2 gm.le
  refine isHamiltonDecomposableInto_of_zig (e := LayerStages.put e r g₀ a b) hC hd evenlo even lohi
    two le (fun ρ g _ => ?_) (Or.inl fun i => ?_) k1 size R mono (fun j hj => (lt j hj).1)
    (S₁.put_of empty h2 gm.le ab (by simp) fun g' p' q' _ h => new _ _ _ _ h)
    (L₁.neutral S₁ gm.le w1 w2 ab.ne eq (count_le_one.1 one)) (u₁.put new)
    ⟨fun i g hg => ?_, fun i g p q hg => ?_, fun i g hi hg => ?_⟩
  · rw [← he, LayerStages.put]
    split_ifs with h
    · simp [h]
    · simp [h]
  · by_contra h
    rw [← ne_eq, put_ne_none] at h
    have := ((he i m).1 (h.elim (fun h => by omega) Or.inl)).2.1
    omega
  · rw [main_put, LayerStages.put, LayerStages.put, Z.high i g (by omega)]
  · rw [main_put, LayerStages.put, LayerStages.put]
    simp only [show g ≠ g₀ by omega, and_false, ite_false]
    exact Z.here i g p q hg
  · rw [main_put, LayerStages.put]
    simp only [show g ≠ g₀ by omega, and_false, ite_false]
    exact Z.before i g hi hg

/-- **One cycle joins the tours in the two first gaps.** Before that, some exchanges are made in the
last gaps: the cycle `ρ` in those from `hi ρ` on. -/
theorem isHamiltonDecomposableInto_of_zigzag [Fintype T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (S : State C m ∅ e σ)
    (L : Level m ∅ s e σ c δ) {hi : Fin 3 → ℕ} (even : ∀ ρ, Even (hi ρ)) (two : ∀ ρ, 2 ≤ hi ρ)
    (le : ∀ ρ, hi ρ ≤ m) (he : ∀ ρ g, e ρ g ≠ none ↔ hi ρ ≤ g ∧ g < m) {k : ℕ} (k1 : 1 ≤ k)
    (size : 12 * k + 16 < Fintype.card T) (size' : 4 * k + 28 < Fintype.card T) {r : Fin 3}
    (card : count c = 2 * k + 1 ∨ count c = 2 * k ∧ ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) → ∃ a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  obtain ⟨f, N, R⟩ := exists_isRun (hC r)
  have none₀ : ∀ ρ g, g < 2 → e ρ g = none := fun ρ g h => by
    by_contra h'
    have := ((he ρ g).1 h').1
    have := two ρ
    omega
  refine isHamiltonDecomposableInto_of_zigzag_off hC hd S L (r := r)
    (lo := fun ρ => if ρ = r then 2 else 0) (hi := hi) (fun ρ => ?_) even (fun ρ => ?_)
    (by simp) le (fun ρ g _ => ?_) (Or.inl fun i => ?_) k1 (Or.inl ⟨size, size'⟩) R
    (ok := fun _ => true) (fun t _ _ ρ g p q hg h => by rw [none₀ ρ g hg] at h; cases h)
    (count_le_one.2 fun t t' => ?_) (card.imp_right fun h => ⟨h.1, fun ε h1 h2 => ?_⟩)
  · split_ifs <;> decide
  · have := two ρ
    split_ifs <;> omega
  · rw [he]
    have := two ρ
    split_ifs with h
    · rw [show (ρ = r → 2 ≤ g) ↔ 2 ≤ g from ⟨fun k => k h, fun k _ => k⟩]
      omega
    · simp only [h, false_implies, and_true, Nat.not_lt_zero, false_or]
  · by_contra h
    exact absurd ((he i m).1 h).2 (lt_irrefl m)
  · obtain ⟨i, -, hi, rfl⟩ := R.surj t
    obtain ⟨j, -, hj, rfl⟩ := R.surj t'
    rw [tree_start hi fun _ _ => rfl, tree_start hj fun _ _ => rfl]
  · obtain ⟨a, b, ab, hab⟩ := h.2 ε h1 h2
    obtain ⟨y, hy, hy'⟩ := R.adj.1 ab
    refine ⟨y, hy, rfl, ?_⟩
    rcases Sym2.eq_iff.1 hy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]

end all

/-! ### The exchanges before the zigzag -/

section start

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

omit [Fintype T] [DecidableEq T] in
/-- A colouring that the step `s` keeps is a colouring of the tours. -/
theorem eq_of_label {l : T → T} (cls : ∀ t t', l t = l t' ↔ ∃ k : ℕ, t' = t + k • s)
    {ε : T → Bool} (h : ∀ t, ε (t + s) = ε t) {t t' : T} (e : l t = l t') : ε t = ε t' := by
  obtain ⟨j, rfl⟩ := (cls _ _).1 e
  clear e
  induction j with
  | zero => simp
  | succ j ih => rw [ih, succ_nsmul, ← add_assoc, h]

/-- **The tours joined by a zigzag**, for `n` tours and `m + 1` layers of `h` elements. If `n` is
odd and `m` even, the zigzag makes all `n - 1` joins. If both are odd, the three cycles join in the
last gap first. If both are even, one cycle joins in each of the two last gaps first. -/
theorem isHamiltonDecomposableInto_of_zigzag_tours {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n)
    (gaps : Odd n ∧ Even m ∧ 2 ≤ m ∧ 3 ≤ n ∧ 6 * n + 11 ≤ Fintype.card T ∧
        2 * n + 27 ≤ Fintype.card T ∨
      Odd n ∧ Odd m ∧ 3 ≤ m ∧ 11 ≤ n ∧ 6 * n ≤ Fintype.card T + 1 ∨
      Even n ∧ Even m ∧ 4 ≤ m ∧ 4 ≤ n ∧ 6 * n + 5 ≤ Fintype.card T ∧
        2 * n + 25 ≤ Fintype.card T)
    (free : Odd n ∧ Even m ∨
      ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∃ r a b, (C r).Adj a b ∧ ε a = ε b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r => (ham r).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r => (ham r).2.2.2
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C m ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := m) hs fun t t' => (cls t t').1
  rcases gaps with ⟨⟨k, hk⟩, even, m2, n3, h1, h2⟩ | gaps
  · exact isHamiltonDecomposableInto_of_zigzag hC hd S₀ L₀ (hi := fun _ => m) (fun _ => even)
      (fun _ => m2) (fun _ => le_rfl) (fun _ g => by simp) (k := k) (by omega) (by omega)
      (by omega) (r := 0) (Or.inl (by omega))
  have free := free.resolve_left fun h => by
    rcases gaps with ⟨-, h', -⟩ | ⟨h', -⟩
    exacts [Nat.not_even_iff_odd.2 h' h.2, Nat.not_even_iff_odd.2 h.1 h']
  have same : ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) → ∀ t t', l t = l t' → ε t = ε t' :=
    fun ε h t t' => eq_of_label cls h
  obtain ⟨v, w, two⟩ : ∃ v w, l v ≠ l w := by
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1
      (by rw [← count]; omega : 1 < (Finset.univ.image l).card)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨v, w, xy⟩
  obtain ⟨r, r', rr', p, q, pq, ne, last⟩ := exists_first_edge conn two same free
  have c₁ := count_glue ne
  have f₁ : ∀ g i j, LayerStages.put (fun _ _ => none) r' g p q i j ≠ none ↔ i = r' ∧ j = g :=
    fun g i j => by simp [LayerStages.put]
  have p₁ : ∀ g, LayerStages.put (fun _ _ => none) r' g p q r' g = some (p, q) := fun g => by
    simp [LayerStages.put]
  rcases gaps with ⟨⟨k, hk⟩, ⟨j, hj⟩, m3, n11, h1⟩ | ⟨⟨k, hk⟩, ⟨j, hj⟩, m4, n4, h1, h2⟩
  · obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := m - 1) (by omega) (fun _ => rfl) pq ne
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.fill_gap deg conn S₁ (g := m - 1) (by omega)
      (Finset.univ.erase r')
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, Fintype.card_fin]
          omega)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, Fintype.card_fin]
          omega) fun i hi => by
        by_contra h
        exact Finset.ne_of_mem_erase hi ((f₁ _ _ _).1 h).1
    rw [Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, Fintype.card_fin] at k₂
    refine isHamiltonDecomposableInto_of_zigzag hC hd S₂ L₂ (hi := fun _ => m - 1)
      (fun _ => ⟨j, by omega⟩) (fun _ => by omega) (fun _ => by omega) (fun i g => ?_)
      (k := k - 1) (by omega) (by omega) (by omega) (r := r)
      (Or.inr ⟨by omega, fun ε h1 h2 => last ε h1 (h2 r' (m - 1) p q ?_)⟩)
    · rw [f₂, f₁]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ← or_and_right, em, true_and]
      omega
    · rw [z₂ _ _ (by rw [p₁]; simp), p₁]
  · obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := m - 2) (by omega) (fun _ => rfl) pq ne
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.joins (conn r') 1 (g := m - 1) S₁ (by omega)
      (fun i j hj => by
        by_contra h
        have := ((f₁ _ _ _).1 h).2
        omega) (by omega)
    refine isHamiltonDecomposableInto_of_zigzag hC hd S₂ L₂
      (hi := fun i => if i = r' then m - 2 else m) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i g => ?_) (k := k - 1) (by omega) (by omega) (by omega) (r := r)
      (Or.inr ⟨by omega, fun ε h1 h2 => last ε h1 (h2 r' (m - 2) p q ?_)⟩)
    · split_ifs
      exacts [⟨j - 1, by omega⟩, ⟨j, hj⟩]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [f₂, f₁]
      split_ifs with h
      · simp only [h, true_and]
        omega
      · simp only [h, false_and, or_false, false_iff]
        omega
    · rw [z₂ _ _ (by omega), p₁]

end start

/-- Cycles that split the graph of the steps `L` have no common colouring of the tours with two
colours, each edge between two colours: if the tours are an odd number, or the layers are and a step
of `L` is twice an element. -/
theorem exists_adj_same {A : Type u} [AddCommGroup A] [Finite A] {L : Set A} {H : AddSubgroup A}
    (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H) (ne : Nat.card H ≠ 1) {C : Fin 3 → SimpleGraph H}
    (h3 : ⨆ r, C r = circulantGraph {t : H | (t : A) ∈ L}) {s : H}
    (odd : Odd (AddSubgroup.zmultiples s).index ∨ Odd H.index ∧ ∃ x, x + x ∈ L) (ε : H → Bool)
    (hε : ∀ t, ε (t + s) = ε t) : ∃ r a b, (C r).Adj a b ∧ ε a = ε b := by
  by_contra no
  push Not at no
  refine not_forall_flip hH (fun h => ne (by rw [h, AddSubgroup.card_bot])) odd hε fun d hd t => ?_
  have : (⨆ r, C r).Adj t (t + d) := by
    rw [h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
    exact Or.inr (by simpa using hd)
  obtain ⟨r, h⟩ := iSup_adj.1 this
  exact Bool.eq_not.2 (no r _ _ h).symm

/-- **From the layers to the group**: a step `a`, and steps `L` that generate a subgroup `H` and
split it into three Hamilton cycles. The layers are the classes of `H`, and `s` is the first
multiple of `a` in `H`. -/
theorem isHamiltonDecomposableInto_of_layers_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (index : 2 ≤ H.index)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3)
    (key : ∀ (m : ℕ) (s : H) (C : Fin 3 → SimpleGraph H), H.index = m + 1 →
      (s : A) ∈ AddSubgroup.zmultiples a →
      (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index →
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
        (circulantGraph {t : H | (t : A) ∈ L}) (C r)) →
      (∀ r r', r ≠ r' → Disjoint (C r) (C r')) →
      ⨆ r, C r = circulantGraph {t : H | (t : A) ∈ L} →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index' : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s rfl
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have := key m s C hm (nsmul_mem (AddSubgroup.mem_zmultiples a) _) index' h1
    (fun r r' h => h2 h) h3
  rwa [h3, ← hm] at this

theorem odd_even_succ {j : ℕ} : (Odd (j + 1) ↔ Even j) ∧ (Even (j + 1) ↔ Odd j) := by
  rw [Nat.odd_add_one, Nat.even_add_one, Nat.not_odd_iff_even, Nat.not_even_iff_odd]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Few layers, and a zigzag**: a step `a` with `n` tours, and six steps `L` that generate a
subgroup of `h` elements with `M` classes, and split it into three Hamilton cycles. See the head of
the file. -/
theorem isHamiltonDecomposableInto_of_zigzag_group {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤)
    (gaps : Odd (AddSubgroup.zmultiples a).index ∧ Odd H.index ∧ 3 ≤ H.index ∧
        3 ≤ (AddSubgroup.zmultiples a).index ∧
        6 * (AddSubgroup.zmultiples a).index + 11 ≤ Nat.card H ∧
        2 * (AddSubgroup.zmultiples a).index + 27 ≤ Nat.card H ∨
      Odd (AddSubgroup.zmultiples a).index ∧ Even H.index ∧ 4 ≤ H.index ∧
        11 ≤ (AddSubgroup.zmultiples a).index ∧
        6 * (AddSubgroup.zmultiples a).index ≤ Nat.card H + 1 ∨
      Even (AddSubgroup.zmultiples a).index ∧ Odd H.index ∧ 5 ≤ H.index ∧
        4 ≤ (AddSubgroup.zmultiples a).index ∧ (∃ x, x + x ∈ L) ∧
        6 * (AddSubgroup.zmultiples a).index + 5 ≤ Nat.card H ∧
        2 * (AddSubgroup.zmultiples a).index + 25 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  have := Fintype.ofFinite H
  refine isHamiltonDecomposableInto_of_layers_group h0 hH hg (by omega) three
    fun m s C hm _ index h1 h2 h3 => ?_
  have par := @odd_even_succ m
  rw [Nat.card_eq_fintype_card, hm, par.1, par.2] at gaps
  refine isHamiltonDecomposableInto_of_zigzag_tours h1 h2 index ?_ ?_
  · rcases gaps with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, -, a5, a6⟩
    · exact Or.inl ⟨a1, a2, by omega, a4, a5, a6⟩
    · exact Or.inr (Or.inl ⟨a1, a2, by omega, a4, a5⟩)
    · exact Or.inr (Or.inr ⟨a1, a2, by omega, a4, a5, a6⟩)
  · refine or_iff_not_imp_left.2 fun no => exists_adj_same h0 hH (by
      rw [Nat.card_eq_fintype_card]; omega) h3 ?_
    rw [index, hm, par.1]
    rcases gaps with a | a | a
    exacts [Or.inl a.1, Or.inl a.1, Or.inr ⟨a.2.1, a.2.2.2.2.1⟩]

end LayerStages
