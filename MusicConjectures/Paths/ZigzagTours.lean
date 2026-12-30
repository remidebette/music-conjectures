module

public import MusicConjectures.Paths.Zigzag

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
* `Held.fill_run`: the other gaps are filled two at a time, for one cycle after the other.
* `isHamiltonDecomposableInto_of_zigzag_tours`: the three cases, by the parity of `n` and `M`.
* **`isHamiltonDecomposableInto_of_zigzag_group`**: a step `a` with `n` tours; six steps that
  generate a subgroup of `h` elements with `M` classes and split it into three Hamilton cycles. The
  graph of all eight splits into four if `n` and `M` are odd, 3 or more, and `h ≥ 6 n + 11` and
  `h ≥ 2 n + 27`; or if `n` is odd, 17 or more, `M` is even, 4 or more, and `h ≥ 6 n - 1`; or if `n`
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

/-- Going along the run `f`, each edge that leads to another tour joins the two. The labels and the
directions after `t` steps. -/
def tree (c : T → T) (δ : T → Bool) (f : ℕ → T) : ℕ → (T → T) × (T → Bool)
  | 0 => (c, δ)
  | t + 1 =>
    let o := tree c δ f t
    if o.1 (f t) = o.1 (f (t + 1)) then o
    else (glue o.1 (f t) (f (t + 1)), turned o.1 o.2 (f t) (f (t + 1)))

variable {c : T → T} {δ : T → Bool} {f : ℕ → T}

/-- The step `t` of the run leads to another tour. -/
def Joins (c : T → T) (δ : T → Bool) (f : ℕ → T) (t : ℕ) : Prop :=
  (tree c δ f t).1 (f t) ≠ (tree c δ f t).1 (f (t + 1))

theorem tree_of_not {t : ℕ} (h : ¬ Joins c δ f t) : tree c δ f (t + 1) = tree c δ f t := by
  simp only [Joins, not_not] at h
  simp [tree, h]

theorem tree_of {t : ℕ} (h : Joins c δ f t) : tree c δ f (t + 1) =
    (glue (tree c δ f t).1 (f t) (f (t + 1)),
      turned (tree c δ f t).1 (tree c δ f t).2 (f t) (f (t + 1))) := by
  simp only [Joins] at h
  simp [tree, h]

theorem tree_label {t : ℕ} {a b : T} (h : c a = c b) :
    (tree c δ f t).1 a = (tree c δ f t).1 b := by
  induction t with
  | zero => exact h
  | succ t ih =>
    by_cases k : Joins c δ f t
    · rw [tree_of k]; simp only [glue, ih]
    · rwa [tree_of_not k]

theorem tree_dir [AddCommGroup T] {s : T} (h1 : ∀ t, c (t + s) = c t) (h2 : ∀ t, δ (t + s) = δ t)
    {i : ℕ} (t : T) : (tree c δ f i).2 (t + s) = (tree c δ f i).2 t := by
  induction i with
  | zero => exact h2 t
  | succ i ih =>
    by_cases k : Joins c δ f i
    · rw [tree_of k]; simp only [turned, ih, tree_label (h1 t)]
    · rwa [tree_of_not k]

/-- Two places on one tour, passed in opposite directions, stay so. -/
theorem tree_keep {a b : T} {i j : ℕ} (hij : i ≤ j)
    (h : (tree c δ f i).1 a = (tree c δ f i).1 b ∧ (tree c δ f i).2 a ≠ (tree c δ f i).2 b) :
    (tree c δ f j).1 a = (tree c δ f j).1 b ∧ (tree c δ f j).2 a ≠ (tree c δ f j).2 b := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases k : Joins c δ f j
    · rw [tree_of k]
      refine ⟨by simp only [glue, ih.1], ?_⟩
      simp only [turned, ih.1]
      split_ifs
      · simpa using ih.2
      · exact ih.2
    · rwa [tree_of_not k]

/-- The ends of an edge that joined are passed in opposite directions. -/
theorem tree_joined {i j : ℕ} (hij : i < j) (h : Joins c δ f i) :
    (tree c δ f j).2 (f i) ≠ (tree c δ f j).2 (f (i + 1)) := by
  refine (tree_keep (Nat.succ_le_of_lt hij) ?_).2
  have h' := h
  simp only [Joins] at h'
  rw [Nat.succ_eq_add_one, tree_of h]
  refine ⟨by simp [glue], ?_⟩
  simp only [turned, ite_true, h', ite_false]
  cases (tree c δ f i).2 (f i) <;> cases (tree c δ f i).2 (f (i + 1)) <;> simp

theorem tree_start {i j : ℕ} (hij : i ≤ j) : (tree c δ f j).1 (f i) = (tree c δ f j).1 (f 0) := by
  induction j generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ j ih =>
    have last : (tree c δ f (j + 1)).1 (f (j + 1)) = (tree c δ f (j + 1)).1 (f j) := by
      by_cases k : Joins c δ f j
      · rw [tree_of k]; simp [glue]
      · rw [tree_of_not k]
        simp only [Joins, not_not] at k
        exact k.symm
    have old : ∀ {i}, i ≤ j → (tree c δ f (j + 1)).1 (f i) = (tree c δ f (j + 1)).1 (f 0) := by
      intro i hi
      by_cases k : Joins c δ f j
      · rw [tree_of k]; simp only [glue, ih hi]
      · rw [tree_of_not k, ih hi]
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact old (by omega)
    · obtain rfl : i = j + 1 := by omega
      rw [last, old le_rfl]

open Classical in
theorem count_tree [Fintype T] (i : ℕ) : count (tree c δ f i).1 +
    ((Finset.range i).filter (Joins c δ f)).card = count c := by
  induction i with
  | zero => simp [tree]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases k : Joins c δ f i
    · rw [ite_eq_left k, Finset.card_insert_of_notMem (by simp), tree_of k]
      have := count_glue k
      dsimp only
      omega
    · rwa [ite_eq_right k, tree_of_not k]

end tree

/-! ### Where the edges go -/

section zig

variable {f : ℕ → T} {N : ℕ} {D : SimpleGraph T}

theorem _root_.TourDirection.IsRun.inj_lt (R : IsRun D f N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : f i = f j) : i = j := by
  rcases Nat.eq_zero_or_pos i with rfl | h1 <;> rcases Nat.eq_zero_or_pos j with rfl | h2
  · rfl
  · have := R.inj (by omega) le_rfl h2 hj.le (R.closed.trans h)
    omega
  · have := R.inj h1 hi.le (by omega) le_rfl (h.trans R.closed.symm)
    omega
  · exact R.inj h1 hi.le h2 hj.le h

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

variable {κ : ℕ} (r : Fin κ) (f) (x : ℕ → ℕ) (A : Finset ℕ)
  (e e' : Fin κ × ℕ → ℕ → Option (T × T))

/-- `e'` is `e` with more edges of the cycle `r` in the gaps 0 and 1: for `j` in `A`, the step
`x j` of the run `f` is in the gap `j % 2`, with the index `(r, j / 2)`. -/
structure Zig : Prop where
  high : ∀ i g, 2 ≤ g → e' i g = e i g
  low : ∀ i g p q, g < 2 → (e' i g = some (p, q) ↔
    ∃ j ∈ A, i = (r, j / 2) ∧ g = j % 2 ∧ p = f (x j) ∧ q = f (x j + 1))

variable {f r x A e e'}

theorem Zig.empty (h : ∀ i g, g < 2 → e i g = none) : Zig f r x ∅ e e :=
  ⟨fun _ _ _ => rfl, fun i g p q hg => by simp [h i g hg]⟩

variable (R : IsRun D f N) {k : ℕ} (mono : ∀ i j, i < j → j < 2 * k → x i < x j)
  (lt : ∀ j < 2 * k, x j < N) (sub : ∀ j ∈ A, j < 2 * k) (Z : Zig f r x A e e')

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
theorem Zig.free {j : ℕ} (hj : j ∉ A) : e' (r, j / 2) (j % 2) = none := by
  by_contra h
  obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨l, hl, h1, h2, -⟩ := (Z.low _ _ _ _ (Nat.mod_lt _ two_pos)).1 h
  have : j / 2 = l / 2 := congrArg Prod.snd h1
  obtain rfl : j = l := by omega
  exact hj hl

include R mono lt sub Z in
/-- The edges already there are elsewhere. -/
theorem Zig.off {j : ℕ} (h : j < 2 * k) (hj : j ∉ A) (i : Fin κ × ℕ) (p q : T)
    (h' : e' i (j % 2) = some (p, q)) : f (x j) ≠ p ∧ f (x j) ≠ q ∧ f (x j + 1) ≠ p ∧
      f (x j + 1) ≠ q := by
  obtain ⟨l, hl, -, h2, rfl, rfl⟩ := (Z.low _ _ _ _ (Nat.mod_lt _ two_pos)).1 h'
  exact slots_apart R mono lt h (sub l hl) (by rintro rfl; exact hj hl) h2

include Z in
theorem Zig.put (j : ℕ) : Zig f r x (insert j A) e
    (LayerStages.put e' (r, j / 2) (j % 2) (f (x j)) (f (x j + 1))) := by
  have hj := Nat.mod_lt j two_pos
  refine ⟨fun i g hg => ?_, fun i g p q hg => ?_⟩
  · simp only [LayerStages.put, show g ≠ j % 2 by omega, and_false, ite_false]
    exact Z.high i g hg
  · by_cases h : i = (r, j / 2) ∧ g = j % 2
    · obtain ⟨rfl, rfl⟩ := h
      simp only [LayerStages.put, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨j, Finset.mem_insert_self _ _, by simp⟩
      · rintro ⟨l, -, h1, h2, rfl, rfl⟩
        have : j / 2 = l / 2 := h1.2
        obtain rfl : j = l := by omega
        exact ⟨rfl, rfl⟩
    · simp only [LayerStages.put, h, ite_false, Z.low i g p q hg, Finset.mem_insert,
        exists_eq_or_imp]
      constructor
      · exact Or.inr
      · rintro (⟨h1, h2, -⟩ | h')
        exacts [absurd ⟨h1, h2⟩ h, h']

end zig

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
  {r : Fin κ} {f : ℕ → T} {N k : ℕ} {x : ℕ → ℕ}

/-- **The joins along the run**: the edges that lead to another tour are among the steps `x j`. -/
theorem exists_state_of_tree (S : State (fun i : Fin κ × ℕ => C i.1) m ∅ e σ)
    (L : Level m ∅ s e σ c δ) (hm : 2 ≤ m) (turns : Turns e) (h0 : ∀ i g, g < 2 → e i g = none)
    (R : IsRun (C r) f N) (mono : ∀ i j, i < j → j < 2 * k → x i < x j)
    (lt : ∀ j < 2 * k, x j < N) (all : ∀ t < N, Joins c δ f t → ∃ j < 2 * k, x j = t) :
    ∀ t ≤ N, ∃ e' σ' A, State (fun i : Fin κ × ℕ => C i.1) m ∅ e' σ' ∧
      Level m ∅ s e' σ' (tree c δ f t).1 (tree c δ f t).2 ∧ Turns e' ∧ Zig f r x A e e' ∧
        ∀ j, j ∈ A ↔ j < 2 * k ∧ x j < t ∧ Joins c δ f (x j) := by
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
    by_cases J : Joins c δ f t
    · obtain ⟨j, hj, rfl⟩ := all t (by omega) J
      have out : j ∉ A := fun h => by have := (hA j).1 h; omega
      have g1 := Nat.mod_lt j two_pos
      have adj : (C r).Adj (f (x j)) (f (x j + 1)) := R.adj.2 ⟨x j, by omega, rfl⟩
      have h1 := Z.free out
      have h2 := fun (i : Fin κ × ℕ) (_ : i ≠ (r, j / 2)) =>
        Z.off R mono lt (fun j hj => ((hA j).1 hj).1) hj out i
      have new : ∀ i' g' p' q', e' i' g' = some (p', q') →
          s(f (x j), f (x j + 1)) ≠ s(p', q') := fun i' g' p' q' h k => by
        have := (L'.entry h).1
        rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [J this, J this.symm]
      obtain ⟨w1, w2⟩ := S'.whole_pair_of h1 h2 (by omega)
      refine ⟨_, _, insert j A, S'.put_of h1 h2 (by omega) adj (by simp)
        fun g' p' q' _ h => new _ _ _ _ h, ?_, u'.put new, Z.put j, fun i => ?_⟩
      · rw [tree_of J]
        exact L'.merge S' (by omega) w1 w2 J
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

/-- **All the tours joined by one cycle in two gaps.** Either the tours are `2 k + 1`; or they are
`2 k`, and there is always an edge of the cycle passed twice in the same direction. -/
theorem exists_state_of_zigzag (S : State (fun i : Fin κ × ℕ => C i.1) m ∅ e σ)
    (L : Level m ∅ s e σ c δ) (hm : 2 ≤ m) (turns : Turns e) (h0 : ∀ i g, g < 2 → e i g = none)
    (R : IsRun (C r) f N)
    (card : count c = 2 * k + 1 ∨ count c = 2 * k ∧ ∀ ε : T → Bool, (∀ t, ε (t + s) = ε t) →
      (∀ i g p q, e i g = some (p, q) → ε p ≠ ε q) → ∃ a b, (C r).Adj a b ∧ ε a = ε b) :
    ∃ e' σ', ∃ x : ℕ → ℕ, (∀ i j, i < j → j < 2 * k → x i < x j) ∧ (∀ j < 2 * k, x j < N) ∧
      State (fun i : Fin κ × ℕ => C i.1) m ∅ e' σ' ∧ One (up m s) σ' ∧ Turns e' ∧
        Zig f r x (Finset.range (2 * k)) e e' := by
  classical
  let J := (Finset.range N).filter (Joins c δ f)
  have cJ : count (tree c δ f N).1 + J.card = count c := count_tree N
  have one : count (tree c δ f N).1 ≤ 1 := count_le_one.2 fun t t' => by
    obtain ⟨i, -, hi, rfl⟩ := R.surj t
    obtain ⟨j, -, hj, rfl⟩ := R.surj t'
    rw [tree_start hi, tree_start hj]
  have pos : 1 ≤ count (tree c δ f N).1 :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : T))⟩
  -- a set of steps in order
  have order : ∀ X : Finset ℕ, X.card = 2 * k → ∃ x : ℕ → ℕ,
      (∀ i j, i < j → j < 2 * k → x i < x j) ∧ (∀ j < 2 * k, x j ∈ X) ∧
        ∀ t ∈ X, ∃ j < 2 * k, x j = t := fun X hX => by
    refine ⟨fun j => if h : j < 2 * k then X.orderEmbOfFin hX ⟨j, h⟩ else 0, fun i j h1 h2 => ?_,
      fun j h => ?_, fun t ht => ?_⟩
    · simp only [h2, h1.trans h2, dite_true]
      exact (X.orderEmbOfFin hX).strictMono h1
    · simp only [h, dite_true]
      exact X.orderEmbOfFin_mem hX _
    · have : t ∈ Set.range (X.orderEmbOfFin hX) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨⟨j, hj⟩, rfl⟩ := this
      exact ⟨j, hj, by simp [hj]⟩
  rcases card with card | ⟨card, last⟩
  · obtain ⟨x, mono, mem, all⟩ := order J (by omega)
    have lt : ∀ j < 2 * k, x j < N := fun j hj =>
      Finset.mem_range.1 (Finset.mem_filter.1 (mem j hj)).1
    obtain ⟨e', σ', A, S', L', u', Z, hA⟩ := exists_state_of_tree S L hm turns h0 R mono lt
      (fun t ht h => all t (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, h⟩)) N le_rfl
    obtain rfl : A = Finset.range (2 * k) := by
      ext j
      rw [hA, Finset.mem_range]
      exact ⟨fun h => h.1, fun h => ⟨h, lt j h, (Finset.mem_filter.1 (mem j h)).2⟩⟩
    exact ⟨e', σ', x, mono, lt, S', L'.one one, u', Z⟩
  · obtain ⟨a, b, ab, hab⟩ := last (tree c δ f N).2 (tree_dir L.label L.dir) fun i g p q h =>
      (tree_keep (i := 0) (Nat.zero_le _) (L.entry h)).2
    obtain ⟨y, hy, hy'⟩ := R.adj.1 ab
    have eq : (tree c δ f N).2 (f y) = (tree c δ f N).2 (f (y + 1)) := by
      rcases Sym2.eq_iff.1 hy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hab, hab.symm]
    have yJ : y ∉ J := fun h => tree_joined hy (Finset.mem_filter.1 h).2 eq
    obtain ⟨x, mono, mem, all⟩ := order (insert y J) (by
      rw [Finset.card_insert_of_notMem yJ]; omega)
    have lt : ∀ j < 2 * k, x j < N := fun j hj => by
      rcases Finset.mem_insert.1 (mem j hj) with h | h
      · omega
      · exact Finset.mem_range.1 (Finset.mem_filter.1 h).1
    obtain ⟨e', σ', A, S', L', u', Z, hA⟩ := exists_state_of_tree S L hm turns h0 R mono lt
      (fun t ht h => all t (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_range.2 ht, h⟩))) N le_rfl
    obtain ⟨j, hj, rfl⟩ := all y (Finset.mem_insert_self _ _)
    have no : ¬ Joins c δ f (x j) := fun h => yJ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hy, h⟩)
    have out : j ∉ A := fun h => no ((hA j).1 h).2.2
    have g1 := Nat.mod_lt j two_pos
    have adj : (C r).Adj (f (x j)) (f (x j + 1)) := R.adj.2 ⟨x j, hy, rfl⟩
    have h1 := Z.free out
    have h2 := fun (i : Fin κ × ℕ) (_ : i ≠ (r, j / 2)) =>
      Z.off R mono lt (fun j hj => ((hA j).1 hj).1) hj out i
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
      · intro h
        rcases Finset.mem_insert.1 (mem i h) with h' | h'
        · refine Or.inl ?_
          rcases Nat.lt_trichotomy i j with h3 | h3 | h3
          · have := mono i j h3 hj; omega
          · exact h3
          · have := mono j i h3 h; omega
        · exact Or.inr ⟨h, lt i h, (Finset.mem_filter.1 h').2⟩
    rw [e₁] at Z'
    exact ⟨_, _, x, mono, lt, S'.put_of h1 h2 (by omega) adj (by simp)
      fun g' p' q' _ h => new _ _ _ _ h,
      L'.neutral S' (by omega) w1 w2 adj.ne eq (count_le_one.1 one), u'.put new, Z'⟩

end block

/-! ### The other gaps -/

section fill

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T}
  {e : Fin 3 × ℕ → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T} {r : Fin 3} {W : Finset T}

/-- One tour is left. The cycle `r` may have many edges in the gaps 0 and 1, with their ends in `W`;
elsewhere there is at most one edge of each cycle in each gap. -/
structure Held (C : Fin 3 → SimpleGraph T) (m : ℕ) (s : T) (r : Fin 3) (W : Finset T)
    (e : Fin 3 × ℕ → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) : Prop where
  state : State (fun i : Fin 3 × ℕ => C i.1) m ∅ e σ
  one : One (up m s) σ
  turns : Turns e
  last : ∀ i, e i m = none
  extra : ∀ i g, i.2 ≠ 0 ∨ i.1 = r ∧ g < 2 → ends (e i g) ⊆ W ∧ (e i g ≠ none → i.1 = r ∧ g < 2)

/-- The places to avoid when the cycle `ρ` is exchanged in the gaps `g` and `g + 1`: `F` holds the
ends of the other edges in the two gaps, `E` those of the same cycle in the gaps next to them. -/
theorem Held.exists_away (H : Held C m s r W e σ)
    (size : 3 * W.card + 16 < Fintype.card T) (size' : W.card + 28 < Fintype.card T) {ρ : Fin 3}
    {g : ℕ} (hg : g + 1 < m) (g1 : g ≠ 1) (hρ : ρ ≠ r ∨ 2 ≤ g) (h0 : e (ρ, 0) g = none) :
    ∃ F E : Finset T, 3 * F.card + E.card < Fintype.card T ∧
      (∀ i j, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → ends (e i j) ⊆ F) ∧
        ∀ i j, i.1 = ρ → j = g + 2 ∨ g = j + 1 → ends (e i j) ⊆ E := by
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
  rcases Nat.lt_or_ge g 2 with g2 | g2
  · obtain rfl : g = 0 := by omega
    have ne : ρ ≠ r := hρ.resolve_right (by omega)
    refine ⟨W ∪ P ((Finset.univ.erase ρ).erase r), E₀, ?_, fun i j hi hj => ?_,
      fun i j hi hj => ?_⟩
    · have h1 := Finset.card_union_le W (P ((Finset.univ.erase ρ).erase r))
      have h2 := cP ((Finset.univ.erase ρ).erase r)
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ r⟩),
        Finset.card_erase_of_mem (Finset.mem_univ ρ), Finset.card_univ, Fintype.card_fin] at h2
      omega
    · obtain ⟨ρ', a⟩ := i
      by_cases h : a ≠ 0 ∨ ρ' = r
      · exact (H.extra _ j (h.imp_right fun h => ⟨h, by omega⟩)).1.trans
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
      · have : e (ρ', a) j = none := by
          by_contra k
          exact ne ((H.extra (ρ', a) j (Or.inl h)).2 k).1
        simp [this, ends]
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
          have := ((H.extra (ρ', a) j (Or.inl h)).2 k).2
          omega
        simp [this, ends]
    · obtain ⟨ρ', a⟩ := i
      obtain rfl : ρ' = ρ := hi
      by_cases h : a = 0
      · subst h; exact (inE hj).trans Finset.subset_union_right
      · exact (H.extra (ρ', a) j (Or.inl h)).1.trans Finset.subset_union_left

/-- **Two gaps filled**, by the cycle `ρ`. -/
theorem Held.fill_two (H : Held C m s r W e σ) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (size : 3 * W.card + 16 < Fintype.card T) (size' : W.card + 28 < Fintype.card T) {ρ : Fin 3}
    {g : ℕ} (hg : g + 1 < m) (g1 : g ≠ 1) (hρ : ρ ≠ r ∨ 2 ≤ g) (h0 : e (ρ, 0) g = none)
    (h0' : e (ρ, 0) (g + 1) = none) :
    ∃ e' σ', Held C m s r W e' σ' ∧
      (∀ i j, i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 → e' i j = e i j) ∧
        e' (ρ, 0) g ≠ none ∧ e' (ρ, 0) (g + 1) ≠ none := by
  obtain ⟨F, E, card, hF, hE⟩ := H.exists_away size size' hg g1 hρ h0
  obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc, bE, -⟩ := exists_three (deg ρ) F E card
  have mem : ∀ {i j p q}, i ≠ (ρ, 0) → j = g ∨ j = g + 1 → e i j = some (p, q) →
      p ∈ F ∧ q ∈ F := by
    intro i j p q hi hj h
    constructor <;> refine hF i j hi hj ?_ <;> simp [ends, h]
  have next : ∀ {i j p q}, i.1 = ρ → j = g + 2 ∨ g = j + 1 → e i j = some (p, q) →
      b ≠ p ∧ b ≠ q := by
    intro i j p q hi hj h
    have : b ∉ ends (e i j) := fun k => bE (hE i j hi hj k)
    simpa [ends, h] using this
  obtain ⟨u, w, huw, σ', S', h1'⟩ := H.state.pair_at H.one hg h0 h0' hab hbc hac
    (fun x hx j hj i hi p q h => by
      have := mem hi hj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor <;> rintro rfl <;> rcases hx with rfl | rfl | rfl <;> tauto)
    (fun j p q hj h => by
      have hb := next rfl hj h
      constructor <;> intro k <;> rcases Sym2.eq_iff.1 k with ⟨k, k'⟩ | ⟨k, k'⟩ <;> tauto)
    (by simp)
  have uw : u ≠ w := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac; exact hac.symm]
  have old : ∀ i j, i ≠ (ρ, 0) ∨ j ≠ g ∧ j ≠ g + 1 →
      LayerStages.put (LayerStages.put e (ρ, 0) g u b) (ρ, 0) (g + 1) b w i j = e i j := by
    intro i j h
    have k : ¬ (i = (ρ, 0) ∧ j = g + 1) := by tauto
    have k' : ¬ (i = (ρ, 0) ∧ j = g) := by tauto
    simp only [LayerStages.put, k, k', ite_false]
  refine ⟨_, σ', ⟨S', h1', fun i i' j p q p' q' hi h h' => ?_, fun i => ?_, fun i j h => ?_⟩, old,
    ?_, ?_⟩
  · refine H.turns.put_two uw (fun i j p q h1 h2 h3 => ?_) (fun i j p q => next) i i' j p q p' q'
      hi h h'
    have := mem h1 h2 h3
    exact ⟨fun k => hb (k ▸ this.1), fun k => hb (k ▸ this.2)⟩
  · rw [old _ _ (Or.inr ⟨by omega, by omega⟩)]
    exact H.last i
  · rw [old]
    · exact H.extra i j h
    · by_contra k
      push Not at k
      obtain ⟨rfl, k⟩ := k
      rcases h with h | ⟨h, h'⟩
      · exact h rfl
      · rcases hρ with h1 | h1
        · exact h1 h
        · have := k (by omega)
          omega
  · simp [LayerStages.put]
  · simp [LayerStages.put]

/-- **Gaps filled two at a time**, by the cycle `ρ`, from the gap `g` on. -/
theorem Held.fill_run (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (size : 3 * W.card + 16 < Fintype.card T) (size' : W.card + 28 < Fintype.card T) {ρ : Fin 3}
    (n : ℕ) : ∀ {g : ℕ} {e : Fin 3 × ℕ → ℕ → Option (T × T)}
      {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}, Held C m s r W e σ →
      g + 2 * n ≤ m → Even g → ρ ≠ r ∨ 2 ≤ g →
      (∀ j, g ≤ j → j < g + 2 * n → e (ρ, 0) j = none) →
      ∃ e' σ', Held C m s r W e' σ' ∧
        (∀ i j, i ≠ (ρ, 0) ∨ j < g ∨ g + 2 * n ≤ j → e' i j = e i j) ∧
          ∀ j, g ≤ j → j < g + 2 * n → e' (ρ, 0) j ≠ none := by
  induction n with
  | zero => exact fun {g e σ} H _ _ _ _ => ⟨e, σ, H, fun _ _ _ => rfl, fun j _ _ => by omega⟩
  | succ n ih =>
    intro g e σ H hg ev hρ h0
    obtain ⟨e₁, σ₁, H₁, z₁, a₁, b₁⟩ := H.fill_two deg size size' (ρ := ρ) (g := g) (by omega)
      (by rintro rfl; simp at ev) hρ (h0 _ le_rfl (by omega)) (h0 _ (by omega) (by omega))
    obtain ⟨e₂, σ₂, H₂, z₂, a₂⟩ := ih (g := g + 2) H₁ (by omega) (ev.add even_two)
      (hρ.imp_right (by omega)) fun j h1 h2 => by
        rw [z₁ _ _ (Or.inr (by omega)), h0 _ (by omega) (by omega)]
    refine ⟨e₂, σ₂, H₂, fun i j h => ?_, fun j h1 h2 => ?_⟩
    · rw [z₂ i j (h.imp_right (by omega)), z₁ i j (h.imp_right (by omega))]
    · rcases Nat.lt_or_ge j (g + 2) with h | h
      · rw [z₂ _ _ (Or.inr (Or.inl h))]
        obtain rfl | rfl : j = g ∨ j = g + 1 := by omega
        exacts [a₁, b₁]
      · exact a₂ j h (by omega)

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
  have hm : 2 ≤ m := (two r).trans (le r)
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have none₀ : ∀ ρ g, ¬ (hi ρ ≤ g ∧ g < m) → e ρ g = none := fun ρ g h => by
    by_contra h'
    exact h ((he ρ g).1 h')
  obtain ⟨f, N, R⟩ := exists_isRun (hC r)
  obtain ⟨e₁, σ₁, x, mono, lt, S₁, o₁, u₁, Z⟩ := exists_state_of_zigzag S.main L.main hm
    (fun i i' g p q p' q' h h1 h2 => by
      refine S.turn (main_eq h1).2 ?_
      rw [h]
      exact (main_eq h2).2)
    (fun i g hg => by
      have := two i.1
      simp only [main, none₀ i.1 g (by omega), ite_self]) R (k := k)
    (card.imp_right fun h => ⟨h.1, fun ε h1 h2 => h.2 ε h1 fun i g p q h3 =>
      h2 (i, 0) g p q (by simpa [main] using h3)⟩)
  let W := (Finset.range (2 * k)).biUnion fun j => {f (x j), f (x j + 1)}
  have cW : W.card ≤ 2 * k * 2 := by
    have h := Finset.card_biUnion_le_card_mul (Finset.range (2 * k))
      (fun j => ({f (x j), f (x j + 1)} : Finset T)) 2 fun _ _ => Finset.card_le_two
    rwa [Finset.card_range] at h
  have H₁ : Held C m s r W e₁ σ₁ := by
    refine ⟨S₁, o₁, u₁, fun i => ?_, fun i g h => ?_⟩
    · rw [Z.high i m hm]
      simp only [main, none₀ i.1 m (by omega), ite_self]
    · rcases Nat.lt_or_ge g 2 with hg | hg
      · by_cases h' : e₁ i g = none
        · simp [h', ends]
        · obtain ⟨⟨p, q⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
          obtain ⟨j, hj, rfl, -, rfl, rfl⟩ := (Z.low _ _ _ _ hg).1 h'
          refine ⟨?_, fun _ => ⟨rfl, hg⟩⟩
          rw [h']
          exact fun y hy => Finset.mem_biUnion.2 ⟨j, hj, hy⟩
      · have : e₁ i g = none := by
          rw [Z.high i g hg]
          simp [main, h.resolve_right (by omega)]
        simp [this, ends]
  -- the gaps that are left
  obtain ⟨e₂, σ₂, H₂, z₂, f₂⟩ : ∃ e₂ σ₂, Held C m s r W e₂ σ₂ ∧
      (∀ i g, i.1 = r → g < 2 → e₂ i g = e₁ i g) ∧
        ∀ ρ g, (ρ = r → 2 ≤ g) → g < m → e₂ (ρ, 0) g ≠ none := by
    suffices key : ∀ R : Finset (Fin 3), ∃ e₂ σ₂, Held C m s r W e₂ σ₂ ∧
        (∀ i g, i.1 = r → g < 2 → e₂ i g = e₁ i g) ∧
          ∀ ρ g, (ρ = r → 2 ≤ g) → g < m → (e₂ (ρ, 0) g ≠ none ↔ ρ ∈ R ∨ hi ρ ≤ g) by
      obtain ⟨e₂, σ₂, H₂, z₂, f₂⟩ := key Finset.univ
      exact ⟨e₂, σ₂, H₂, z₂, fun ρ g h1 h2 => (f₂ ρ g h1 h2).2 (Or.inl (Finset.mem_univ _))⟩
    intro R
    induction R using Finset.induction_on with
    | empty =>
      refine ⟨e₁, σ₁, H₁, fun _ _ _ _ => rfl, fun ρ g h1 h2 => ?_⟩
      rcases Nat.lt_or_ge g 2 with hg | hg
      · have h3 : e₁ (ρ, 0) g = none := by
          by_contra h
          obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 h
          obtain ⟨j, -, h4, -⟩ := (Z.low _ _ _ _ hg).1 h
          have := h1 (congrArg Prod.fst h4)
          omega
        have := two ρ
        simp [h3]
        omega
      · rw [Z.high _ g hg]
        simp only [main, ite_true, he, Finset.notMem_empty, false_or, h2, and_true]
    | insert ρ R hρ ih =>
      obtain ⟨e₂, σ₂, H₂, z₂, f₂⟩ := ih
      obtain ⟨g₀, n, h1, h2, h3, h4⟩ : ∃ g₀ n, g₀ + 2 * n = hi ρ ∧ Even g₀ ∧ (ρ ≠ r ∨ 2 ≤ g₀) ∧
          ∀ g, g₀ ≤ g ↔ (ρ = r → 2 ≤ g) := by
        obtain ⟨n, hn⟩ := even ρ
        have := two ρ
        by_cases h : ρ = r
        · exact ⟨2, n - 1, by omega, even_two, Or.inr le_rfl, fun g => by simp [h]⟩
        · exact ⟨0, n, by omega, Even.zero, Or.inl h, fun g => by simp [h]⟩
      have := le ρ
      obtain ⟨e₃, σ₃, H₃, z₃, f₃⟩ := Held.fill_run deg (by omega) (by omega) (ρ := ρ) n H₂
        (by omega) h2 h3 fun j j1 j2 => by
          by_contra h
          rcases (f₂ ρ j ((h4 j).1 j1) (by omega)).1 h with h | h
          exacts [hρ h, by omega]
      refine ⟨e₃, σ₃, H₃, fun i g k1 k2 => ?_, fun ρ' g k1 k2 => ?_⟩
      · rw [z₃ i g, z₂ i g k1 k2]
        by_cases h : i = (ρ, 0)
        · subst h
          exact Or.inr (Or.inl (by have := h3.resolve_left (not_not.2 k1); omega))
        · exact Or.inl h
      · by_cases h : ρ' = ρ
        · subst h
          simp only [Finset.mem_insert_self, true_or, iff_true]
          rcases Nat.lt_or_ge g (hi ρ') with h5 | h5
          · exact f₃ g ((h4 g).2 k1) (by omega)
          · rw [z₃ _ _ (Or.inr (Or.inr (by omega)))]
            exact (f₂ ρ' g k1 k2).2 (Or.inr h5)
        · rw [z₃ _ _ (Or.inl (by simp [h])), f₂ ρ' g k1 k2, Finset.mem_insert]
          simp [h]
  have one : ∀ ρ g, (ρ = r → 2 ≤ g) → g < m → ∃ p q, (C ρ).Adj p q ∧
      (∃ j : Fin 3 × ℕ, j.1 = ρ ∧ e₂ j g = some (p, q)) ∧
        ∀ (j : Fin 3 × ℕ) p' q', j.1 = ρ → e₂ j g = some (p', q') → p' = p ∧ q' = q := by
    intro ρ g h1 h2
    obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (f₂ ρ g h1 h2)
    refine ⟨p, q, H₂.state.adj h, ⟨_, rfl, h⟩, ?_⟩
    rintro ⟨ρ', a⟩ p' q' rfl h'
    have : a = 0 := by
      by_contra k
      obtain ⟨k1, k2⟩ := (H₂.extra (ρ', a) g (Or.inl k)).2 (by rw [h']; simp)
      have := h1 k1
      omega
    subst this
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    exact ⟨h'.1.symm, h'.2.symm⟩
  refine H₂.state.isHamiltonDecomposableInto_several (π := Prod.fst) hC hd hm H₂.last
    H₂.turns H₂.one fun ρ => ?_
  by_cases h : ρ = r
  · subst h
    refine connected_zigzag (hC ρ) hm R k1 mono lt (fun j hj => ?_) (fun i g hg p q h h' => ?_)
      fun g h1 h2 => one ρ g (fun _ => h1) h2
    · have hj' := Nat.mod_lt j two_pos
      refine ⟨(ρ, j / 2), rfl, ?_⟩
      rw [z₂ _ _ rfl hj']
      exact (Z.low _ _ _ _ hj').2 ⟨j, Finset.mem_range.2 hj, rfl, rfl, rfl, rfl⟩
    · rw [z₂ _ _ h hg] at h'
      obtain ⟨j, hj, -, h1, h2, h3⟩ := (Z.low _ _ _ _ hg).1 h'
      exact ⟨j, Finset.mem_range.1 hj, h1.symm, h2, h3⟩
  · exact connected_single (hC ρ) (by omega) fun g hg => one ρ g (fun k => absurd k h) hg

end all

/-! ### The exchanges before the zigzag -/

section start

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {s : T}

/-- **The tours joined by a zigzag**, for `n` tours and `m + 1` layers of `h` elements. If `n` is
odd and `m` even, the zigzag makes all `n - 1` joins. If both are odd, the three cycles join in the
last gap first. If both are even, one cycle joins in each of the two last gaps first. -/
theorem isHamiltonDecomposableInto_of_zigzag_tours {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n)
    (gaps : Odd n ∧ Even m ∧ 2 ≤ m ∧ 3 ≤ n ∧ 6 * n + 11 ≤ Fintype.card T ∧
        2 * n + 27 ≤ Fintype.card T ∨
      Odd n ∧ Odd m ∧ 3 ≤ m ∧ 17 ≤ n ∧ 6 * n ≤ Fintype.card T + 1 ∨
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
  have c₁ := count_glue ne
  have f₁ : ∀ g i j, LayerStages.put (fun _ _ => none) r' g p q i j ≠ none ↔ i = r' ∧ j = g :=
    fun g i j => by simp [LayerStages.put]
  have p₁ : ∀ g, LayerStages.put (fun _ _ => none) r' g p q r' g = some (p, q) := fun g => by
    simp [LayerStages.put]
  rcases gaps with ⟨⟨k, hk⟩, ⟨j, hj⟩, m3, n17, h1⟩ | ⟨⟨k, hk⟩, ⟨j, hj⟩, m4, n4, h1, h2⟩
  · obtain ⟨σ₁, δ₁, S₁, L₁⟩ := L₀.join S₀ (g := m - 1) (by omega) (fun _ => rfl) pq ne
    obtain ⟨e₂, σ₂, c₂, δ₂, S₂, L₂, k₂, f₂, z₂⟩ := L₁.fill_gap deg conn S₁ (g := m - 1) (by omega)
      (by rw [Fintype.card_fin]; omega) (Finset.univ.erase r') fun i hi => by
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
        17 ≤ (AddSubgroup.zmultiples a).index ∧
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
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s rfl
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have par : ∀ {j}, (Odd (j + 1) ↔ Even j) ∧ (Even (j + 1) ↔ Odd j) := fun {j} => by
    rw [Nat.odd_add_one, Nat.even_add_one, Nat.not_odd_iff_even, Nat.not_even_iff_odd]
    exact ⟨Iff.rfl, Iff.rfl⟩
  rw [Nat.card_eq_fintype_card, hm, par.1, par.2] at gaps
  have key := isHamiltonDecomposableInto_of_zigzag_tours (C := C) (m := m) h1 (fun r r' h => h2 h)
    index ?_ ?_
  · rwa [h3, ← hm] at key
  · rcases gaps with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, -, a5, a6⟩
    · exact Or.inl ⟨a1, a2, by omega, a4, a5, a6⟩
    · exact Or.inr (Or.inl ⟨a1, a2, by omega, a4, a5⟩)
    · exact Or.inr (Or.inr ⟨a1, a2, by omega, a4, a5, a6⟩)
  · refine or_iff_not_imp_left.2 fun no ε hε => ?_
    by_contra no'
    push Not at no'
    refine not_forall_flip hH (fun h => ?_) (s := s) ?_ hε fun d hd t => ?_
    · have : Fintype.card H = 1 := by
        rw [← Nat.card_eq_fintype_card, h, AddSubgroup.card_bot]
      omega
    · rw [index, hm, par.1]
      rcases gaps with a | a | a
      exacts [Or.inl a.1, Or.inl a.1, Or.inr ⟨a.2.1, a.2.2.2.2.1⟩]
    · have : (⨆ r, C r).Adj t (t + d) := by
        rw [h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
        exact Or.inr (by simpa using hd)
      obtain ⟨r, h⟩ := iSup_adj.1 this
      exact Bool.eq_not.2 (no' r _ _ h).symm

end LayerStages
