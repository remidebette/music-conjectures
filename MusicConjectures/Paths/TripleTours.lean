module

public import MusicConjectures.Paths.LiftedOdd
public import MusicConjectures.Paths.ManyTours

/-!
# Exchanges with a step of order 3

`LiftedTours.lean` draws the tours modulo a step `s` as a grid, with one column for each class. Here
`s` has order 3, so that a column has three places. A square of the grid gives two edges of the
tours for two edges of `s`.

* `Tour.connected_of_heights`: a bundle of tours with squares becomes one tour, if two squares that
  come one after the other are at different heights. Below such a square and above the one before,
  two of the three strands are joined; since the pairs are different, all three are.
* `eq_add_of_rank`: the closed tours of `s`, three places each, become one if the squares join the
  classes along a tree. The tree is given by a rank: each class has at most one square on the side
  of lower rank.
* `marks`, `Proper`: squares given by columns and heights in one round.
* **`isHamiltonDecomposableInto_of_marks`**: three bundles with such squares, and `s`: four Hamilton
  cycles.

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61, for one bundle.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

variable {A : Type*} [AddCommGroup A] {s : A} {d : ℕ} {c : ℤ} {p : ℤ → A}

/-! ### When a bundle becomes one cycle -/

/-- **Three strands.** A bundle of tours modulo a step `s` of order 3 gives up edges on the squares
`S`, one height at most in each column, for edges of `s`. Between a column with a square and the
next one, three strands are joined in two pairs, below and above. If the two heights are different,
the three are one path. So one cycle is left. -/
theorem Tour.connected_of_heights (T : Tour s 3 d p c) (hd : 3 ≤ d) {S : ℤ → ℤ → Prop}
    (H : Cut s p S) (one : ∀ i y y', S i y → S i y' → (3 : ℤ) ∣ y - y')
    (next : ∀ i j y z, i < j → S i y → S j z → (∀ l, i < l → l < j → ∀ w, ¬ S l w) →
      ¬ (3 : ℤ) ∣ y - z) (ex : ∃ i y, S i y) :
    (graph s p \ rungs s p S ⊔ posts s p S).Connected := by
  set K := graph s p \ rungs s p S ⊔ posts s p S with hK
  let β : ℤ → ℤ → K.ConnectedComponent := fun i y => K.connectedComponentMk (pt s p i y)
  have per : ∀ {i y y'}, (3 : ℤ) ∣ y - y' → β i y = β i y' := fun {i y y'} h =>
    congrArg K.connectedComponentMk ((T.pt_eq (i := i)).2 (by exact_mod_cast h))
  have go : ∀ {i y}, ¬ S i y → ¬ S i (y - 1) → β i y = β (i + 1) y := by
    intro i y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨(graph_adj T hd).2 (Or.inl rfl), ?_⟩))
    rw [rungs_adj T hd H]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h.elim h1 h2
    · have := T.pt_ne hd (i - 1) y y (k := 2) (by omega) (by omega) (by omega)
      rw [show i - 1 + 2 = i + 1 by ring] at this
      exact this h
  have low : ∀ {i z}, S i z → β i z = β i (z + 1) := fun h =>
    ConnectedComponent.sound (Adj.reachable (Or.inr
      ((posts_adj T le_rfl H).2 (Or.inl ⟨Or.inl h, rfl⟩))))
  have high : ∀ {i z}, S i z → β (i + 1) z = β (i + 1) (z + 1) := fun {i z} h =>
    ConnectedComponent.sound (Adj.reachable (Or.inr
      ((posts_adj T le_rfl H).2 (Or.inl ⟨Or.inr (by rwa [add_sub_cancel_right]), rfl⟩))))
  have over : ∀ {i z}, S i z → β i (z + 2) = β (i + 1) (z + 2) := fun {i z} h =>
    go (fun h' => by have := one _ _ _ h h'; omega) fun h' => by have := one _ _ _ h h'; omega
  obtain ⟨i₀, y₀, h₀⟩ := ex
  obtain ⟨M, hM⟩ : ∃ M, M = β (i₀ + 1) (y₀ + 2) := ⟨_, rfl⟩
  -- what holds after a column with a square
  have inv : ∀ n : ℕ, ∃ j z, j < i₀ + 1 + n ∧ S j z ∧
      (∀ l, j < l → l < i₀ + 1 + n → ∀ w, ¬ S l w) ∧
      β (i₀ + 1 + n) z = β (i₀ + 1 + n) (z + 1) ∧ β (i₀ + 1 + n) (z + 2) = M := by
    intro n
    induction n with
    | zero =>
      refine ⟨i₀, y₀, by simp, h₀, fun l h1 h2 => ?_, ?_, ?_⟩
      · simp only [Nat.cast_zero, add_zero] at h2; omega
      · simpa using high h₀
      · simpa using hM.symm
    | succ n ih =>
      obtain ⟨j, z, h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨i, hi⟩ : ∃ i, i = i₀ + 1 + (n : ℤ) := ⟨_, rfl⟩
      rw [← hi] at h1 h3 h4 h5
      rw [show i₀ + 1 + ((n + 1 : ℕ) : ℤ) = i + 1 by push_cast; rw [hi]; ring]
      by_cases hm : ∃ w, S i w
      · obtain ⟨w, hw⟩ := hm
        have h6 := next _ _ _ _ h1 h2 hw h3
        have h7 := low hw
        have h8 : β i (w + 2) = M := by
          rcases (by omega : (3 : ℤ) ∣ w - (z + 1) ∨ (3 : ℤ) ∣ w - (z + 2)) with h | h
          · rw [per (y' := z) (by omega), h4, ← h5, per (y' := w) (by omega), h7]
            exact per (by omega)
          · rw [per (y' := z + 1) (by omega), ← h4, ← h5, per (y := z + 2) (y' := w) (by omega),
              h7]
            exact per (by omega)
        exact ⟨i, w, by omega, hw, fun l _ _ => by omega, high hw, by rw [← over hw, h8]⟩
      · have hm' : ∀ w, ¬ S i w := fun w h => hm ⟨w, h⟩
        refine ⟨j, z, by omega, h2, fun l h6 h7 => ?_, ?_, ?_⟩
        · rcases eq_or_ne l i with rfl | h8
          exacts [hm', h3 l h6 (by omega)]
        · rw [← go (hm' _) (hm' _), ← go (hm' _) (hm' _), h4]
        · rw [← go (hm' _) (hm' _), h5]
  have mark : ∀ i, i₀ < i → (∃ w, S i w) → ∀ y, β i y = M := by
    rintro i hi ⟨w, hw⟩
    obtain ⟨j, z, h1, h2, h3, h4, h5⟩ := inv (i - (i₀ + 1)).toNat
    rw [show i₀ + 1 + ((i - (i₀ + 1)).toNat : ℤ) = i by omega] at h1 h3 h4 h5
    have h6 := next _ _ _ _ h1 h2 hw h3
    have h7 := low hw
    have a : β i z = M := by
      rcases (by omega : (3 : ℤ) ∣ w - (z + 1) ∨ (3 : ℤ) ∣ w - (z + 2)) with h | h
      · rw [h4, ← h5, per (y' := w) (by omega), h7]; exact per (by omega)
      · rw [← h5, per (y := z + 2) (y' := w) (by omega), h7]; exact per (by omega)
    intro y
    rcases (by omega : (3 : ℤ) ∣ y - z ∨ (3 : ℤ) ∣ y - (z + 1) ∨ (3 : ℤ) ∣ y - (z + 2)) with
      h | h | h
    exacts [(per h).trans a, (per h).trans (h4.symm.trans a), (per h).trans h5]
  have back : ∀ (n : ℕ) (i : ℤ), i₀ < i → (∃ w, S (i + n) w) → ∀ y, β i y = M := by
    intro n
    induction n with
    | zero => intro i hi h; exact mark i hi (by simpa using h)
    | succ n ih =>
      intro i hi h y
      by_cases hm : ∃ w, S i w
      · exact mark i hi hm y
      · rw [go (fun h => hm ⟨_, h⟩) fun h => hm ⟨_, h⟩]
        refine ih (i + 1) (by omega) ?_ y
        rwa [show i + 1 + (n : ℤ) = i + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  have far : ∀ i y, i₀ < i → β i y = M := by
    intro i y hi
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i ≤ i₀ + k * d :=
      ⟨(i - i₀).toNat, by nlinarith [Int.toNat_of_nonneg (show 0 ≤ i - i₀ by omega)]⟩
    refine back (i₀ + k * d - i).toNat i hi ⟨y₀ - k * c, H.sat ?_ h₀⟩ y
    rw [show i + ((i₀ + k * d - i).toNat : ℤ) = i₀ + k * d by omega, T.pt_shift, sub_add_cancel]
  have all : ∀ v, K.connectedComponentMk v = M := by
    intro v
    obtain ⟨i, y, rfl⟩ := T.surj v
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i₀ < i + k * d :=
      ⟨(i₀ - i).toNat + 1, by push_cast; nlinarith [Int.self_le_toNat (i₀ - i)]⟩
    have := far (i + k * d) (y - k * c) hk
    simp only [β] at this
    rwa [T.pt_shift, sub_add_cancel] at this
  exact (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ((all v).trans (all w).symm),
    ⟨p 0⟩⟩

/-! ### When the tours of the step become one cycle -/

/-- **Tours joined along a tree.** The function `β` is constant along the edges that are left. Each
exchange, `E g g'`, is on the edges from `g` and `g'` to the places `s` higher. The classes modulo
`s` have a rank `ρ`; no exchange is between classes of the same rank, and each class has at most one
with a class of lower rank. Then `β` does not change along `s`. -/
theorem eq_add_of_rank {α : Type*} {β : A → α} {E : A → A → Prop} {ρ : A → ℕ} {B m : ℕ}
    (hm : 0 < m) (order : m • s = 0) (symm : ∀ {g g'}, E g g' → E g' g)
    (rung : ∀ {g g'}, E g g' → β g = β g' ∧ β (g + s) = β (g' + s))
    (post : ∀ g, (∀ g', ¬ E g g') → β g = β (g + s)) (rank : ∀ g, ρ (g + s) = ρ g)
    (bound : ∀ g, ρ g ≤ B) (ne : ∀ {g g'}, E g g' → ρ g ≠ ρ g')
    (tree : ∀ {g g' z z'} (k : ℕ), E g g' → E z z' → z = g + k • s → ρ g' < ρ g → ρ z' < ρ z →
      z = g) (g : A) : β g = β (g + s) := by
  have rank' : ∀ g (k : ℕ), ρ (g + k • s) = ρ g := by
    intro g k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, rank, ih]
  -- a second change in the class of a change
  have other : ∀ g, β g ≠ β (g + s) → ∃ k : ℕ, g + k • s ≠ g ∧
      β (g + k • s) ≠ β (g + k • s + s) := by
    intro g h
    by_contra h'
    push Not at h'
    have : ∀ k, k < m → β (g + s) = β (g + (k + 1) • s) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [ih (by omega)]
        by_cases e : g + (k + 1) • s = g
        · exact absurd (by rw [ih (by omega), e]) h.symm
        · rw [h' _ e, add_assoc, ← succ_nsmul]
    have := this (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, order, add_zero] at this
    exact h this.symm
  have has : ∀ g, β g ≠ β (g + s) → ∃ g', E g g' := fun g h => by
    by_contra h'; push Not at h'; exact h (post g h')
  have pass : ∀ {g g'}, E g g' → β g ≠ β (g + s) → β g' ≠ β (g' + s) := fun e h => by
    rwa [← (rung e).1, ← (rung e).2]
  -- away from the root
  have down : ∀ (n : ℕ) g g', B - ρ g ≤ n → E g g' → ρ g < ρ g' → β g = β (g + s) := by
    intro n
    induction n with
    | zero => intro g g' h1 _ h2; have := bound g'; omega
    | succ n ih =>
      intro g g' h1 e h2
      by_contra h
      obtain ⟨k, h3, h4⟩ := other g' (pass e h)
      obtain ⟨z, hz⟩ := has _ h4
      have h5 := rank' g' k
      rcases Nat.lt_or_gt_of_ne (ne hz) with h6 | h6
      · exact h4 (ih _ z (by have := bound g'; omega) hz h6)
      · exact h3 (tree k (symm e) hz rfl h2 h6)
  have up : ∀ (n : ℕ) g, ρ g ≤ n → β g = β (g + s) := by
    intro n
    induction n with
    | zero =>
      intro g h1
      by_contra h
      obtain ⟨g', e⟩ := has g h
      exact h (down _ g g' le_rfl e (by have := ne e; omega))
    | succ n ih =>
      intro g h1
      by_contra h
      obtain ⟨g', e⟩ := has g h
      rcases Nat.lt_or_gt_of_ne (ne e) with h2 | h2
      · exact h (down _ g g' le_rfl e h2)
      · exact pass e h (ih g' (by omega))
  exact up _ g le_rfl

/-! ### Three bundles -/

/-- The squares given by columns `W` between `0` and `d - 1`, with one height `h` in each. -/
def marks (d : ℕ) (c : ℤ) (W : ℤ → Prop) (h : ℤ → ℤ) (i y : ℤ) : Prop :=
  W (i % d) ∧ (3 : ℤ) ∣ y + i / d * c - h (i % d)

/-- Going round, two columns of `W` one after the other have different heights modulo 3. After a
whole round the heights are moved by `c`. -/
structure Proper (c : ℤ) (W : ℤ → Prop) (h : ℤ → ℤ) : Prop where
  ex : ∃ i, W i
  next : ∀ {i j}, W i → W j → i < j → (∀ l, i < l → l < j → ¬ W l) → ¬ (3 : ℤ) ∣ h i - h j
  wrap : ∀ {i j}, W i → W j → (∀ l, W l → i ≤ l ∧ l ≤ j) → ¬ (3 : ℤ) ∣ h j + c - h i

section marks

variable {W : ℤ → Prop} {h : ℤ → ℤ}

theorem Tour.pt_round (T : Tour s 3 d p c) (i k y : ℤ) :
    pt s p (i + k) y = pt s p (i % d + k) (y + i / d * c) := by
  conv_lhs => rw [← Int.emod_add_ediv_mul i d, add_right_comm]
  rw [T.pt_shift]

theorem Tour.pt_round' (T : Tour s 3 d p c) (i y : ℤ) :
    pt s p i y = pt s p (i % d) (y + i / d * c) := by
  simpa using T.pt_round i 0 y

/-- Heights that change from column to column, on the whole line. -/
theorem Proper.line (P : Proper c W h) (hd : 0 < d) (ran : ∀ i, W i → 0 ≤ i ∧ i < d) {i j y z : ℤ}
    (hij : i < j) (h1 : marks d c W h i y) (h2 : marks d c W h j z)
    (h3 : ∀ l, i < l → l < j → ∀ w, ¬ marks d c W h l w) : ¬ (3 : ℤ) ∣ y - z := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have no : ∀ l, i < l → l < j → ¬ W (l % d) := fun l a b w =>
    h3 l a b (h (l % d) - l / d * c) ⟨w, by simp⟩
  have a1 := Int.emod_add_ediv_mul i d
  have a2 := Int.emod_add_ediv_mul j d
  have b1 := ran _ h1.1
  have b2 := ran _ h2.1
  have g1 := h1.2
  have g2 := h2.2
  have no' : ∀ l k : ℤ, W l → i < l + k * d → l + k * d < j → False := fun l k w u v => by
    refine no _ u v ?_
    rwa [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (ran l w).1 (ran l w).2]
  rcases lt_trichotomy (i / d) (j / d) with e | e | e
  · -- the last column and the first one of the next round
    have e1 : j / d = i / d + 1 := by
      by_contra e1
      have : (i / d + 2) * (d : ℤ) ≤ j / d * d := by gcongr; omega
      exact no' (i % d) (i / d + 1) h1.1 (by linarith) (by linarith)
    have e2 : j / d * (d : ℤ) = i / d * d + d := by rw [e1]; ring
    have := P.wrap h2.1 h1.1 fun l hl => by
      have b := ran l hl
      constructor
      · by_contra q
        exact no' l (j / d) hl (by linarith) (by linarith)
      · by_contra q
        exact no' l (i / d) hl (by linarith) (by linarith)
    rw [e1, add_mul, one_mul] at g2
    omega
  · have := P.next h1.1 h2.1 (by rw [e] at a1; linarith) fun l u v hl =>
      no' l (i / d) hl (by linarith) (by rw [e]; linarith)
    rw [e] at g1
    omega
  · have : (j / d + 1) * (d : ℤ) ≤ i / d * d := by gcongr; omega
    linarith

theorem Proper.cut (P : Proper c W h) (T : Tour s 3 d p c) (hd : 3 ≤ d)
    (ran : ∀ i, W i → 0 ≤ i ∧ i < d) : Cut s p (marks d c W h) where
  sat {i y i' y'} e hS := by
    have e1 : i % d = i' % d := (Int.modEq_iff_dvd.2 (T.inj e)).symm
    rw [T.pt_round' i, T.pt_round' i', e1, T.pt_eq] at e
    have := hS.2
    refine ⟨e1 ▸ hS.1, ?_⟩
    rw [← e1]
    push_cast at e
    omega
  up i y h1 h2 := by have := h1.2; have := h2.2; omega
  side i y h1 h2 := P.line (by omega) ran (lt_add_one i) h1 h2
    (fun l _ _ => by omega) (by simp)

end marks

/-- **Three bundles modulo a step of order 3, joined along a tree.** The bundle `r` has squares in
the columns `W r`, at the heights `h r`, or it is one tour already and has none. No edge of `s` is
used by two bundles. The squares join the classes modulo `s` along a tree: there is a rank `ρ` such
that each class has exactly one square on the side of lower rank, except one class, of rank 0. Then
there are four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_marks [Finite A] {G : SimpleGraph A} (hd : 3 ≤ d)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s 3 d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {W : Fin 3 → ℤ → Prop} {h : Fin 3 → ℤ → ℤ} (ran : ∀ r i, W r i → 0 ≤ i ∧ i < d)
    (good : ∀ r, (∀ i, ¬ W r i) ∧ ¬ (3 : ℤ) ∣ c r ∨ Proper (c r) (W r) (h r))
    (apart : ∀ r r' i i', r ≠ r' → W r i → W r' i' → ∀ u u', (u = i ∨ u = i + 1) →
      (u' = i' ∨ u' = i' + 1) → pt s (p r) u (h r i) ≠ pt s (p r') u' (h r' i'))
    {ρ : A → ℕ} (rank : ∀ g, ρ (g + s) = ρ g)
    (ne : ∀ r i, W r i → ρ (p r i) ≠ ρ (p r (i + 1)))
    (tree : ∀ r r' i i', W r i → W r' i' → ∀ u v u' v', (u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i) →
      (u' = i' ∧ v' = i' + 1 ∨ u' = i' + 1 ∧ v' = i') → cls s (p r u) = cls s (p r' u') →
      ρ (p r v) < ρ (p r u) → ρ (p r' v') < ρ (p r' u') → r = r' ∧ i = i')
    (root : ∀ g g', ρ g = 0 → ρ g' = 0 → cls s g = cls s g')
    (lower : ∀ g, ρ g ≠ 0 → ∃ r i, W r i ∧ ∃ u v, (u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i) ∧
      cls s g = cls s (p r u) ∧ ρ (p r v) < ρ (p r u)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  let S : Fin 3 → ℤ → ℤ → Prop := fun r => marks d (c r) (W r) (h r)
  have H : ∀ r, Cut s (p r) (S r) := fun r => by
    rcases good r with g | g
    · exact ⟨fun _ h => absurd h.1 (g.1 _), fun _ _ h => absurd h.1 (g.1 _),
        fun _ _ h => absurd h.1 (g.1 _)⟩
    · exact g.cut (T r) hd (ran r)
  have rankz : ∀ (g : A) (y : ℤ), ρ (g + y • s) = ρ g := by
    intro g y
    induction y with
    | zero => simp
    | succ y ih => rw [add_smul, one_smul, ← add_assoc, rank, ih]
    | pred y ih => rw [← rank, ← ih, sub_smul, one_smul]; congr 1; abel
  -- a square, moved to the first round
  have norm : ∀ {r i y}, S r i y → pt s (p r) i y = pt s (p r) (i % d) (h r (i % d)) ∧
      pt s (p r) (i + 1) y = pt s (p r) (i % d + 1) (h r (i % d)) := fun {r i y} hS => by
    rw [(T r).pt_round' i, (T r).pt_round i 1, (T r).pt_eq, (T r).pt_eq]
    exact ⟨by exact_mod_cast hS.2, by exact_mod_cast hS.2⟩
  have back : ∀ {r i}, W r i → S r i (h r i) := fun {r i} hW => by
    have e : i % d = i := Int.emod_eq_of_lt (ran r i hW).1 (ran r i hW).2
    exact ⟨by rwa [e], by rw [e, Int.ediv_eq_zero_of_lt (ran r i hW).1 (ran r i hW).2]; simp⟩
  let E : A → A → Prop := fun g g' => ∃ r i, W r i ∧ ∃ u v,
    (u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i) ∧ g = pt s (p r) u (h r i) ∧ g' = pt s (p r) v (h r i)
  have E1 : ∀ {r i y}, S r i y → E (pt s (p r) i y) (pt s (p r) (i + 1) y) := fun {r i y} hS =>
    ⟨r, i % d, hS.1, _, _, Or.inl ⟨rfl, rfl⟩, (norm hS).1, (norm hS).2⟩
  have E2 : ∀ {r i y}, S r (i - 1) y → E (pt s (p r) i y) (pt s (p r) (i - 1) y) :=
    fun {r i y} hS => ⟨r, (i - 1) % d, hS.1, _, _, Or.inr ⟨rfl, rfl⟩, by
      rw [← (norm hS).2, sub_add_cancel], (norm hS).1⟩
  -- the edges of `s` that a bundle takes
  have post : ∀ {r v w}, (posts s (p r) (S r)).Adj v w →
      (∃ r' g', r' = r ∧ ∃ i, W r i ∧ ∃ u, (u = i ∨ u = i + 1) ∧ g' = pt s (p r) u (h r i) ∧
        (v = g' ∧ w = g' + s ∨ w = g' ∧ v = g' + s)) := by
    intro r v w hh
    rw [posts, fromRel_adj] at hh
    have one : ∀ {v w}, (∃ i y, (S r i y ∨ S r (i - 1) y) ∧ v = pt s (p r) i y ∧
        w = pt s (p r) i (y + 1)) → ∃ i, W r i ∧ ∃ u, (u = i ∨ u = i + 1) ∧
          v = pt s (p r) u (h r i) ∧ w = pt s (p r) u (h r i) + s := by
      rintro v w ⟨i, y, hS | hS, rfl, rfl⟩
      · exact ⟨i % d, hS.1, _, Or.inl rfl, (norm hS).1, by rw [← pt_add, (norm hS).1]⟩
      · have := (norm hS).2
        rw [sub_add_cancel] at this
        exact ⟨(i - 1) % d, hS.1, _, Or.inr rfl, this, by rw [← pt_add, this]⟩
    rcases hh.2 with hh | hh
    · obtain ⟨i, h1, u, h2, h3, h4⟩ := one hh
      exact ⟨r, _, rfl, i, h1, u, h2, rfl, Or.inl ⟨h3, h4⟩⟩
    · obtain ⟨i, h1, u, h2, h3, h4⟩ := one hh
      exact ⟨r, _, rfl, i, h1, u, h2, rfl, Or.inr ⟨h3, h4⟩⟩
  have twice : ∀ g : A, g + s + s ≠ g := fun g hg => by
    have := ((T 0).order 2).1 (by
      rw [add_assoc] at hg
      rw [two_smul]; simpa using hg)
    omega
  have s0 := (T 0).step_ne le_rfl
  refine LayerStages.isHamiltonDecomposableInto_of_exchange (S := circulantGraph {s})
    (A := fun r => graph s (p r)) (g := fun r => rungs s (p r) (S r))
    (t := fun r => posts s (p r) (S r)) (encard_step (T 0) le_rfl) (fun r => encard_graph (T r) hd)
    dis (fun r => disjoint_step (T r) hd le_rfl) (fun r => rungs_le)
    (fun r => posts_le (T r) le_rfl) (fun r r' hr => ?_)
    (fun r => (H r).encard_eq (T r) hd le_rfl) hG (fun r => ?_) ?_
  · rw [disjoint_left]
    intro v w h1 h2
    obtain ⟨-, g, -, i, hi, u, hu, hg, h3⟩ := post h1
    obtain ⟨-, g', -, i', hi', u', hu', hg', h4⟩ := post h2
    have ab : g ≠ g' := by rw [hg, hg']; exact apart r r' i i' hr hi hi' u u' hu hu'
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ab h5
    · exact twice g' (by rw [← h6, h5])
    · exact twice g' (by rw [← h6, h5])
    · exact ab h5
  · rcases good r with g | g
    · have e1 : rungs s (p r) (S r) = ⊥ := by
        ext v w
        obtain ⟨i, y, rfl⟩ := (T r).surj v
        rw [rungs_adj (T r) hd (H r)]
        simp [S, marks, g.1]
      have e2 : posts s (p r) (S r) = ⊥ := by
        ext v w
        obtain ⟨i, y, rfl⟩ := (T r).surj v
        rw [posts_adj (T r) le_rfl (H r)]
        simp [S, marks, g.1]
      rw [e1, e2, sdiff_bot, sup_bot_eq]
      refine LiftedTours.connected_graph (T r) hd ?_
      have := g.2
      exact ((Nat.prime_three.coprime_iff_not_dvd).2 (by omega)).symm
    · obtain ⟨i, hi⟩ := g.ex
      refine (T r).connected_of_heights hd (H r) (fun i y y' h1 h2 => ?_)
        (fun i j y z hij h1 h2 h3 => g.line (by omega) (ran r) hij h1 h2 h3) ⟨i, _, back hi⟩
      have := h1.2
      have := h2.2
      omega
  · set K := (circulantGraph {s} \ ⨆ r, posts s (p r) (S r)) ⊔ ⨆ r, rungs s (p r) (S r) with hK
    let β : A → K.ConnectedComponent := K.connectedComponentMk
    obtain ⟨B, hB⟩ := (Set.finite_range ρ).bddAbove
    have rho : ∀ {r u y}, ρ (pt s (p r) u y) = ρ (p r u) := fun {r u y} => rankz _ _
    have same : ∀ {r u y}, cls s (pt s (p r) u y) = cls s (p r u) := fun {r u y} =>
      (cls_eq.2 ⟨y, rfl⟩).symm
    have up := eq_add_of_rank (β := β) (E := E) (ρ := ρ) (B := B) (m := 3) (s := s) (by omega)
      (by rw [← natCast_zsmul]; exact ((T 0).order _).2 (dvd_refl _))
      (fun {g g'} ⟨r, i, h1, u, v, h2, h3, h4⟩ => ⟨r, i, h1, v, u, by tauto, h4, h3⟩)
      (fun {g g'} ⟨r, i, h1, u, v, h2, h3, h4⟩ => by
        have a := back h1
        have b1 : (rungs s (p r) (S r)).Adj (pt s (p r) i (h r i)) (pt s (p r) (i + 1) (h r i)) :=
          (rungs_adj (T r) hd (H r)).2 (Or.inl ⟨Or.inl a, rfl⟩)
        have b2 : (rungs s (p r) (S r)).Adj (pt s (p r) i (h r i + 1))
            (pt s (p r) (i + 1) (h r i + 1)) :=
          (rungs_adj (T r) hd (H r)).2 (Or.inl ⟨Or.inr (by simpa using a), rfl⟩)
        have b : ∀ {v w}, (rungs s (p r) (S r)).Adj v w → β v = β w := fun hh =>
          ConnectedComponent.sound (Adj.reachable (Or.inr (iSup_adj.2 ⟨r, hh⟩)))
        subst h3 h4
        rw [pt_add, pt_add]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨b b1, b b2⟩, ⟨(b b1).symm, (b b2).symm⟩])
      (fun g hg => by
        refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨?_, ?_⟩))
        · exact (step_adj s0).2 (Or.inl rfl)
        · rw [iSup_adj]
          rintro ⟨r, hh⟩
          obtain ⟨-, g', -, i, hi, u, hu, hg', h3⟩ := post hh
          rcases h3 with ⟨rfl, -⟩ | ⟨h3, h4⟩
          · rcases hu with hu | hu
            · exact hg _ ⟨r, i, hi, u, i + 1, Or.inl ⟨hu, rfl⟩, hg', rfl⟩
            · exact hg _ ⟨r, i, hi, u, i, Or.inr ⟨hu, rfl⟩, hg', rfl⟩
          · exact twice g (by rw [h3, ← h4]))
      rank (fun g => hB ⟨g, rfl⟩)
      (fun {g g'} ⟨r, i, h1, u, v, h2, h3, h4⟩ => by
        rw [h3, h4, rho, rho]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [ne r _ h1, (ne r _ h1).symm])
      (fun {g g' z z'} k ⟨r, i, h1, u, v, h2, h3, h4⟩ ⟨r', i', h1', u', v', h2', h3',
          h4'⟩ hz l l' => by
        subst h3 h4 h3' h4'
        rw [rho, rho] at l l'
        have q : cls s (p r u) = cls s (p r' u') := by
          rw [← same (y := h r i), ← same (r := r') (y := h r' i'), hz]
          exact cls_eq.2 ⟨k, by simp⟩
        obtain ⟨rfl, rfl⟩ := tree r r' i i' h1 h1' u v u' v' h2 h2' q l l'
        have : u = u' := by
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | rfl | omega
        rw [this])
    have upz : ∀ (g : A) (y : ℤ), β (g + y • s) = β g := by
      intro g y
      induction y with
      | zero => simp
      | succ y ih => rw [add_smul, one_smul, ← add_assoc, ← up, ih]
      | pred y ih =>
        rw [up (g + (-(y : ℤ) - 1) • s), ← ih, sub_smul, one_smul]; congr 1; abel
    have cl : ∀ {g g' : A}, cls s g = cls s g' → β g = β g' := fun hh => by
      obtain ⟨y, rfl⟩ := cls_eq.1 hh
      rw [upz]
    have join : ∀ {r i u v}, W r i → (u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i) →
        β (p r u) = β (p r v) := fun {r i u v} h1 h2 => by
      have b1 : (rungs s (p r) (S r)).Adj (pt s (p r) i (h r i)) (pt s (p r) (i + 1) (h r i)) :=
        (rungs_adj (T r) hd (H r)).2 (Or.inl ⟨Or.inl (back h1), rfl⟩)
      have b : β (pt s (p r) i (h r i)) = β (pt s (p r) (i + 1) (h r i)) :=
        ConnectedComponent.sound (Adj.reachable (Or.inr (iSup_adj.2 ⟨r, b1⟩)))
      simp only [pt, upz] at b
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [b, b.symm]
    have desc : ∀ (n : ℕ) g, ρ g ≤ n → ∃ g₀, ρ g₀ = 0 ∧ β g = β g₀ := by
      intro n
      induction n with
      | zero => exact fun g hg => ⟨g, by omega, rfl⟩
      | succ n ih =>
        intro g hg
        by_cases h0 : ρ g = 0
        · exact ⟨g, h0, rfl⟩
        obtain ⟨r, i, h1, u, v, h2, h3, h4⟩ := lower g h0
        have h5 : ρ (p r u) = ρ g := by
          obtain ⟨y, hy⟩ := cls_eq.1 h3
          rw [hy, rankz]
        obtain ⟨g₀, h6, h7⟩ := ih (p r v) (by omega)
        exact ⟨g₀, h6, (cl h3).trans ((join h1 h2).trans h7)⟩
    refine (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ?_, ⟨0⟩⟩
    obtain ⟨g₀, h1, h2⟩ := desc _ v le_rfl
    obtain ⟨g₁, h3, h4⟩ := desc _ w le_rfl
    exact h2.trans ((cl (root _ _ h1 h3)).trans h4.symm)

end LiftedTours
