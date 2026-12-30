module

public import MusicConjectures.Paths.TripleTours
public import Mathlib.Data.Nat.Count

/-!
# Where the exchanges with a step of order 3 go

Three bundles of tours modulo a step of order 3 (`TripleTours.lean`). The classes are numbered along
the first bundle. A `TriplePlan` says which squares are used: some between neighbours in the first
bundle, and two squares in a row in the second or in the third one, around one class each.

* `exists_proper`: heights along a bundle such that two squares in a row have different ones.
* `TriplePlan.isHamiltonDecomposableInto`: a plan and its heights give four Hamilton cycles.
* `triplePlan_path`, `triplePlan_one`, `triplePlan_two`, `triplePlan_two'`: the four plans. The
  first uses the first bundle only. In the others one or two classes leave its path. Each is joined
  to both its neighbours in another bundle, and one edge of the path is left out for each, so that
  there is no closed tour.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

/-! ### Heights along a bundle -/

/-- Two columns or more have heights that change from one to the next. The heights are 0 and 1 in
turn, except the last one. -/
theorem exists_proper {n : ℕ} (c : ℤ) {W : ℤ → Prop} (ran : ∀ i, W i → 0 ≤ i ∧ i < n)
    {i₀ j₀ : ℤ} (hi : W i₀) (hj : W j₀) (ne : i₀ ≠ j₀) : ∃ h, Proper c W h := by
  classical
  let V : ℕ → Prop := fun k => W k
  have toV : ∀ {i}, W i → V i.toNat ∧ (i.toNat : ℤ) = i ∧ i.toNat < n := fun {i} h => by
    have e : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (ran i h).1
    have := (ran i h).2
    exact ⟨by simpa only [V, e] using h, e, by omega⟩
  let M := Nat.count V n
  have step : ∀ {k}, V k → Nat.count V (k + 1) = Nat.count V k + 1 := fun h => by
    rw [Nat.count_succ, ite_eq_left h]
  have lt : ∀ {k}, V k → k < n → Nat.count V k < M := fun h h' => by
    have := Nat.count_monotone V (show _ + 1 ≤ n from h')
    rw [step h] at this; exact this
  have flat : ∀ (m k : ℕ), (∀ l, k ≤ l → l < k + m → ¬ V l) →
      Nat.count V (k + m) = Nat.count V k := by
    intro m k
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      rw [← add_assoc, Nat.count_succ, ite_eq_right (h _ (by omega) (by omega)), add_zero]
      exact ih fun l h1 h2 => h l h1 (by omega)
  have M2 : 2 ≤ M := by
    have key : ∀ {i j : ℕ}, V i → V j → j < n → i < j → 2 ≤ M := fun h1 h2 h3 h4 => by
      have a := Nat.count_monotone V (show _ + 1 ≤ _ from h4)
      rw [step h1] at a
      have := lt h2 h3
      omega
    obtain ⟨h1, e1, l1⟩ := toV hi
    obtain ⟨h2, e2, l2⟩ := toV hj
    rcases Nat.lt_or_gt_of_ne (show i₀.toNat ≠ j₀.toNat by omega) with h | h
    exacts [key h1 h2 l2 h, key h2 h1 l1 h]
  -- the last height
  obtain ⟨t, t1, t2⟩ : ∃ t : ℤ, ¬ (3 : ℤ) ∣ t - ((M - 2) % 2 : ℕ) ∧ ¬ (3 : ℤ) ∣ t + c := by
    by_cases h0 : (3 : ℤ) ∣ 0 - ((M - 2) % 2 : ℕ) ∨ (3 : ℤ) ∣ 0 + c
    · by_cases h1 : (3 : ℤ) ∣ 1 - ((M - 2) % 2 : ℕ) ∨ (3 : ℤ) ∣ 1 + c
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  refine ⟨fun i => if Nat.count V i.toNat + 1 = M then t else ((Nat.count V i.toNat % 2 : ℕ) : ℤ),
    ⟨_, hi⟩, ?_, ?_⟩
  · intro i j h1 h2 hij h3
    obtain ⟨v1, e1, l1⟩ := toV h1
    obtain ⟨v2, e2, l2⟩ := toV h2
    have a := flat (j.toNat - (i.toNat + 1)) (i.toNat + 1) fun l u v w =>
      h3 l (by omega) (by omega) w
    rw [show i.toNat + 1 + (j.toNat - (i.toNat + 1)) = j.toNat by omega, step v1] at a
    have b := lt v2 l2
    rw [a] at b ⊢
    rw [ite_eq_right (by omega)]
    split_ifs with q
    · rw [show M - 2 = Nat.count V i.toNat by omega] at t1; omega
    · omega
  · intro i j h1 h2 h3
    obtain ⟨v1, e1, l1⟩ := toV h1
    obtain ⟨v2, e2, l2⟩ := toV h2
    have a := flat i.toNat 0 fun l u v w => by have := (h3 l w).1; omega
    have b := flat (n - (j.toNat + 1)) (j.toNat + 1) fun l u v w => by
      have := (h3 l w).2; omega
    rw [zero_add, Nat.count_zero] at a
    rw [show j.toNat + 1 + (n - (j.toNat + 1)) = n by omega, step v2] at b
    rw [a, ite_eq_left b.symm, ite_eq_right (by omega)]
    simpa using t2

/-! ### A tree of classes -/

/-- The classes are numbered `0, …, n - 1` along the first bundle, which has squares between `i` and
`i + 1` for `i` in `W`. If `P` holds, the second bundle has two, from `a` to `x` and to `z`; if `Q`
holds, the third has two, from `b` to `x'` and to `z'`. The ranks `R` show that this is a tree:
`lab` says which square goes to lower rank (the four extra squares are numbered from -1 to -4). -/
structure TriplePlan (n : ℤ) (P Q : Prop) (a x z b x' z' : ℤ) (W : ℤ → Prop) (R : ℤ → ℕ)
    (lab : ℤ → ℤ) : Prop where
  ran : ∀ i, W i → 0 ≤ i ∧ i + 1 < n
  inner : ∀ i, W i → (R (i + 1) < R i ∧ lab i = i) ∨ (R i < R (i + 1) ∧ lab (i + 1) = i)
  ax : P → (R x < R a ∧ lab a = -1) ∨ (R a < R x ∧ lab x = -1)
  az : P → (R z < R a ∧ lab a = -2) ∨ (R a < R z ∧ lab z = -2)
  bx : Q → (R x' < R b ∧ lab b = -3) ∨ (R b < R x' ∧ lab x' = -3)
  bz : Q → (R z' < R b ∧ lab b = -4) ∨ (R b < R z' ∧ lab z' = -4)
  root : ∀ i j, 0 ≤ i → i < n → 0 ≤ j → j < n → R i = 0 → R j = 0 → i = j
  lower : ∀ i, 0 ≤ i → i < n → R i ≠ 0 →
    (W i ∧ R (i + 1) < R i) ∨ (W (i - 1) ∧ R (i - 1) < R i) ∨
    (P ∧ ((i = a ∧ R x < R a) ∨ (i = x ∧ R a < R x) ∨ (i = a ∧ R z < R a) ∨ (i = z ∧ R a < R z))) ∨
    (Q ∧ ((i = b ∧ R x' < R b) ∨ (i = x' ∧ R b < R x') ∨ (i = b ∧ R z' < R b) ∨
      (i = z' ∧ R b < R z')))

section plan

variable {A : Type*} [AddCommGroup A] {s : A} {d : ℕ}

/-- The squares of the first bundle, in the columns `W` at the heights `h`, take the edge of `s`
from `g`. -/
def TakenBy (s : A) (p : ℤ → A) (W : ℤ → Prop) (h : ℤ → ℤ) (g : A) : Prop :=
  ∃ i, W i ∧ (g = pt s p i (h i) ∨ g = pt s p (i + 1) (h i))

/-- **A plan gives four Hamilton cycles.** -/
theorem TriplePlan.isHamiltonDecomposableInto [Finite A] {G : SimpleGraph A} (hd : 3 ≤ d)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s 3 d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {P Q : Prop} {a x z b x' z' : ℤ} {W : ℤ → Prop} {R : ℤ → ℕ} {lab : ℤ → ℤ}
    (plan : TriplePlan d P Q a x z b x' z' W R lab) {h : ℤ → ℤ} (hh : Proper (c 0) W h)
    (hP : P → (3 : ℤ) ∣ c 1 ∧ (∀ i, W i → i ≠ a ∧ i + 1 ≠ a) ∧ (0 ≤ a ∧ a < d) ∧
      (0 ≤ x ∧ x < d) ∧ (0 ≤ z ∧ z < d) ∧ cls s (p 1 0) = cls s (p 0 a) ∧
      cls s (p 1 1) = cls s (p 0 x) ∧ cls s (p 1 (d - 1)) = cls s (p 0 z))
    (hQ : Q → (3 : ℤ) ∣ c 2 ∧ (∀ i, W i → i ≠ b ∧ i + 1 ≠ b) ∧ (0 ≤ b ∧ b < d) ∧
      (0 ≤ x' ∧ x' < d) ∧ (0 ≤ z' ∧ z' < d) ∧ cls s (p 2 0) = cls s (p 0 b) ∧
      cls s (p 2 1) = cls s (p 0 x') ∧ cls s (p 2 (d - 1)) = cls s (p 0 z'))
    (nP : ¬ P → ¬ (3 : ℤ) ∣ c 1) (nQ : ¬ Q → ¬ (3 : ℤ) ∣ c 2)
    (hPQ : P → Q → a ≠ b ∧ a ≠ x' ∧ a ≠ z' ∧ b ≠ x ∧ b ≠ z)
    {k k' l l' : ℤ} (hk : P → ¬ (3 : ℤ) ∣ k - k') (hl : Q → ¬ (3 : ℤ) ∣ l - l')
    (fP : P → ¬ TakenBy s (p 0) W h (pt s (p 1) 1 k) ∧
      ¬ TakenBy s (p 0) W h (pt s (p 1) (d - 1) k'))
    (fQ : Q → ¬ TakenBy s (p 0) W h (pt s (p 2) 1 l) ∧
      ¬ TakenBy s (p 0) W h (pt s (p 2) (d - 1) l'))
    (cross : P → Q → pt s (p 1) 1 k ≠ pt s (p 2) 1 l ∧ pt s (p 1) 1 k ≠ pt s (p 2) (d - 1) l' ∧
      pt s (p 1) (d - 1) k' ≠ pt s (p 2) 1 l ∧ pt s (p 1) (d - 1) k' ≠ pt s (p 2) (d - 1) l') :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast hd
  -- the number of a class
  have ex : ∀ g, ∃ i : ℤ, 0 ≤ i ∧ i < d ∧ cls s g = cls s (p 0 i) := fun g => by
    obtain ⟨i, y, rfl⟩ := (T 0).surj g
    refine ⟨i % d, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
    rw [(T 0).pt_round']
    exact (cls_eq.2 ⟨_, rfl⟩).symm
  choose pos pos0 posd posc using ex
  have uniq : ∀ {g} {i : ℤ}, 0 ≤ i → i < d → cls s g = cls s (p 0 i) → pos g = i :=
      fun {g i} h0 h1 h2 => by
    obtain ⟨y, hy⟩ := cls_eq.1 ((posc g).symm.trans h2)
    obtain ⟨m, hm⟩ := (T 0).inj (i := i) (y := 0) (i' := pos g) (y' := y) (by simp [pt, hy])
    have := pos0 g
    have := posd g
    have : m = 0 := by
      by_contra q
      rcases lt_or_gt_of_ne q with q | q <;> nlinarith
    subst this; omega
  have pos_cls : ∀ {g g'}, cls s g = cls s g' → pos g = pos g' := fun {g g'} e =>
    uniq (i := pos g') (pos0 g') (posd g') (e.trans (posc g'))
  have pos_pt : ∀ {q : ℤ → A} {i y}, pos (pt s q i y) = pos (q i) := fun {q i y} =>
    pos_cls (cls_eq.2 ⟨y, rfl⟩).symm
  have posp : ∀ {i : ℤ}, 0 ≤ i → i < d → pos (p 0 i) = i := fun h0 h1 => uniq h0 h1 rfl
  have round : ∀ r, pos (p r d) = pos (p r 0) := fun r => pos_cls (by
    have := (T r).shift 0
    rw [zero_add] at this
    exact (cls_eq.2 ⟨_, this⟩).symm)
  let V : Fin 3 → ℤ → Prop := ![W, fun i => P ∧ (i = 0 ∨ i = d - 1),
    fun i => Q ∧ (i = 0 ∨ i = d - 1)]
  let H : Fin 3 → ℤ → ℤ := ![h, fun i => if i = 0 then k else k', fun i => if i = 0 then l else l']
  let code : Fin 3 → ℤ → ℤ :=
    ![fun i => i, fun i => if i = 0 then -1 else -2, fun i => if i = 0 then -3 else -4]
  have code_inj : ∀ r r' i i', V r i → V r' i' → code r i = code r' i' → r = r' ∧ i = i' := by
    intro r r' i i' h1 h2 e
    fin_cases r <;> fin_cases r' <;> simp [V, code] at h1 h2 e ⊢ <;>
      first
        | exact e
        | (have := plan.ran _ h1; split_ifs at e <;> omega)
        | (have := plan.ran _ h2; split_ifs at e <;> omega)
        | (split_ifs at e <;> omega)
  -- a square goes to lower rank from one side
  have key : ∀ r i, V r i →
      (R (pos (p r (i + 1))) < R (pos (p r i)) ∧ lab (pos (p r i)) = code r i) ∨
      (R (pos (p r i)) < R (pos (p r (i + 1))) ∧ lab (pos (p r (i + 1))) = code r i) := by
    intro r i hi
    fin_cases r
    · have hi : W i := hi
      have a1 := plan.ran i hi
      change (R (pos (p 0 (i + 1))) < R (pos (p 0 i)) ∧ lab (pos (p 0 i)) = i) ∨
        (R (pos (p 0 i)) < R (pos (p 0 (i + 1))) ∧ lab (pos (p 0 (i + 1))) = i)
      rw [posp (by omega) (by omega), posp (by omega) (by omega)]
      exact plan.inner i hi
    · obtain ⟨hp, hi⟩ : P ∧ (i = 0 ∨ i = d - 1) := hi
      obtain ⟨-, -, ha, hx, hz, e0, e1, e2⟩ := hP hp
      change (R (pos (p 1 (i + 1))) < R (pos (p 1 i)) ∧
        lab (pos (p 1 i)) = if i = 0 then -1 else -2) ∨ (R (pos (p 1 i)) < R (pos (p 1 (i + 1))) ∧
          lab (pos (p 1 (i + 1))) = if i = 0 then -1 else -2)
      rcases hi with rfl | rfl
      · rw [ite_eq_left rfl, zero_add, uniq ha.1 ha.2 e0, uniq hx.1 hx.2 e1]
        exact plan.ax hp
      · rw [ite_eq_right (by omega), sub_add_cancel, round, uniq ha.1 ha.2 e0, uniq hz.1 hz.2 e2]
        exact (plan.az hp).symm
    · obtain ⟨hq, hi⟩ : Q ∧ (i = 0 ∨ i = d - 1) := hi
      obtain ⟨-, -, ha, hx, hz, e0, e1, e2⟩ := hQ hq
      change (R (pos (p 2 (i + 1))) < R (pos (p 2 i)) ∧
        lab (pos (p 2 i)) = if i = 0 then -3 else -4) ∨ (R (pos (p 2 i)) < R (pos (p 2 (i + 1))) ∧
          lab (pos (p 2 (i + 1))) = if i = 0 then -3 else -4)
      rcases hi with rfl | rfl
      · rw [ite_eq_left rfl, zero_add, uniq ha.1 ha.2 e0, uniq hx.1 hx.2 e1]
        exact plan.bx hq
      · rw [ite_eq_right (by omega), sub_add_cancel, round, uniq ha.1 ha.2 e0, uniq hz.1 hz.2 e2]
        exact (plan.bz hq).symm
  -- the edges of `s` taken by a bundle
  let X : Fin 3 → A → Prop := fun r g =>
    ∃ i u, V r i ∧ (u = i ∨ u = i + 1) ∧ g = pt s (p r) u (H r i)
  have X0 : ∀ {g}, X 0 g → TakenBy s (p 0) W h g ∧ ∃ i, W i ∧ (pos g = i ∨ pos g = i + 1) := by
    rintro g ⟨i, u, h1, h2, rfl⟩
    have h1 : W i := h1
    have a1 := plan.ran i h1
    refine ⟨⟨i, h1, h2.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl⟩, i, h1, ?_⟩
    rw [pos_pt, posp (by omega) (by omega)]
    exact h2
  have X1 : ∀ {g}, X 1 g → P ∧ (pos g = a ∨ (g = pt s (p 1) 1 k ∧ pos g = x) ∨
      (g = pt s (p 1) (d - 1) k' ∧ pos g = z)) := by
    rintro g ⟨i, u, ⟨hp, h1⟩, h2, rfl⟩
    obtain ⟨-, -, ha, hx, hz, e0, e1, e2⟩ := hP hp
    refine ⟨hp, ?_⟩
    rw [pos_pt]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl (uniq ha.1 ha.2 e0)
    · exact Or.inr (Or.inl ⟨by simp [H], by rw [zero_add]; exact uniq hx.1 hx.2 e1⟩)
    · refine Or.inr (Or.inr ⟨?_, uniq hz.1 hz.2 e2⟩)
      simp only [H, Matrix.cons_val]
      rw [ite_eq_right (by omega)]
    · exact Or.inl (by rw [sub_add_cancel, round]; exact uniq ha.1 ha.2 e0)
  have X2 : ∀ {g}, X 2 g → Q ∧ (pos g = b ∨ (g = pt s (p 2) 1 l ∧ pos g = x') ∨
      (g = pt s (p 2) (d - 1) l' ∧ pos g = z')) := by
    rintro g ⟨i, u, ⟨hq, h1⟩, h2, rfl⟩
    obtain ⟨-, -, ha, hx, hz, e0, e1, e2⟩ := hQ hq
    refine ⟨hq, ?_⟩
    rw [pos_pt]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl (uniq ha.1 ha.2 e0)
    · exact Or.inr (Or.inl ⟨by simp [H], by rw [zero_add]; exact uniq hx.1 hx.2 e1⟩)
    · refine Or.inr (Or.inr ⟨?_, uniq hz.1 hz.2 e2⟩)
      simp only [H, Matrix.cons_val]
      rw [ite_eq_right (by omega)]
    · exact Or.inl (by rw [sub_add_cancel, round]; exact uniq ha.1 ha.2 e0)
  have x01 : ∀ {g}, X 0 g → X 1 g → False := fun h1 h2 => by
    obtain ⟨u, i, hi, e⟩ := X0 h1
    obtain ⟨hp, e' | e' | e'⟩ := X1 h2
    · have := (hP hp).2.1 i hi; omega
    · exact (fP hp).1 (e'.1 ▸ u)
    · exact (fP hp).2 (e'.1 ▸ u)
  have x02 : ∀ {g}, X 0 g → X 2 g → False := fun h1 h2 => by
    obtain ⟨u, i, hi, e⟩ := X0 h1
    obtain ⟨hq, e' | e' | e'⟩ := X2 h2
    · have := (hQ hq).2.1 i hi; omega
    · exact (fQ hq).1 (e'.1 ▸ u)
    · exact (fQ hq).2 (e'.1 ▸ u)
  have x12 : ∀ {g}, X 1 g → X 2 g → False := fun h1 h2 => by
    obtain ⟨hp, h1⟩ := X1 h1
    obtain ⟨hq, h2⟩ := X2 h2
    have c1 := hPQ hp hq
    obtain ⟨c2, c3, c4, c5⟩ := cross hp hq
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      first
        | omega
        | exact c2 (h1.1.symm.trans h2.1)
        | exact c3 (h1.1.symm.trans h2.1)
        | exact c4 (h1.1.symm.trans h2.1)
        | exact c5 (h1.1.symm.trans h2.1)
  have two : ∀ {c m m' : ℤ} {C : Prop}, C → (3 : ℤ) ∣ c → ¬ (3 : ℤ) ∣ m - m' →
      Proper c (fun i => C ∧ (i = 0 ∨ i = d - 1)) fun i => if i = 0 then m else m' :=
    fun {c m m' C} hC hc hm => by
    refine ⟨⟨0, hC, Or.inl rfl⟩, ?_, ?_⟩
    · rintro i j ⟨-, h1⟩ ⟨-, h2⟩ h3 -
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      exact hm
    · rintro i j ⟨-, h1⟩ ⟨-, h2⟩ h3
      have h4 := h3 0 ⟨hC, Or.inl rfl⟩
      have h5 := h3 (d - 1) ⟨hC, Or.inr rfl⟩
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
  refine isHamiltonDecomposableInto_of_marks hd T dis hG (W := V) (h := H) ?_ ?_ ?_
    (ρ := fun g => R (pos g)) (fun g => ?_) ?_ ?_ ?_ ?_
  · intro r i hi
    fin_cases r
    · have := plan.ran i hi; omega
    · have : i = 0 ∨ i = d - 1 := hi.2
      omega
    · have : i = 0 ∨ i = d - 1 := hi.2
      omega
  · intro r
    fin_cases r
    · exact Or.inr hh
    · by_cases hp : P
      · exact Or.inr (two hp (hP hp).1 (hk hp))
      · exact Or.inl ⟨fun i hi => hp hi.1, nP hp⟩
    · by_cases hq : Q
      · exact Or.inr (two hq (hQ hq).1 (hl hq))
      · exact Or.inl ⟨fun i hi => hq hi.1, nQ hq⟩
  · intro r r' i i' hr h1 h2 u u' h3 h4 e
    have a1 : X r (pt s (p r) u (H r i)) := ⟨i, u, h1, h3, rfl⟩
    have a2 : X r' (pt s (p r) u (H r i)) := ⟨i', u', h2, h4, e⟩
    fin_cases r <;> fin_cases r' <;>
      first
        | exact absurd rfl hr
        | exact x01 a1 a2
        | exact x01 a2 a1
        | exact x02 a1 a2
        | exact x02 a2 a1
        | exact x12 a1 a2
        | exact x12 a2 a1
  · exact congrArg R (pos_cls (cls_eq.2 ⟨-1, by simp⟩))
  · intro r i hi
    have := key r i hi
    omega
  · intro r r' i i' h1 h2 u v u' v' h3 h4 e l1 l2
    refine code_inj r r' i i' h1 h2 ?_
    have k1 := key r i h1
    have k2 := key r' i' h2
    have e := congrArg lab (pos_cls e)
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro g g' h1 h2
    have := plan.root _ _ (pos0 g) (posd g) (pos0 g') (posd g') h1 h2
    rw [posc g, posc g', this]
  · intro g hg
    have go : ∀ r i, V r i → ∀ u v, (u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i) → pos (p r u) = pos g →
        R (pos (p r v)) < R (pos g) → ∃ r i, V r i ∧ ∃ u v,
          (u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i) ∧ cls s g = cls s (p r u) ∧
            R (pos (p r v)) < R (pos (p r u)) :=
      fun r i h1 u v h2 h3 h4 =>
        ⟨r, i, h1, u, v, h2, by rw [posc g, posc (p r u), h3], by rw [h3]; exact h4⟩
    have g0 := pos0 g
    have g1 := posd g
    rcases plan.lower _ g0 g1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp, h1⟩ | ⟨hq, h1⟩
    · have := plan.ran _ h1
      exact go 0 _ h1 _ _ (Or.inl ⟨rfl, rfl⟩) (posp g0 g1)
        (by rwa [posp (by omega) (by omega)])
    · have := plan.ran _ h1
      exact go 0 _ h1 _ _ (Or.inr ⟨rfl, rfl⟩) (by rw [sub_add_cancel]; exact posp g0 g1)
        (by rwa [posp (by omega) (by omega)])
    · obtain ⟨-, -, ha, hx, hz, e0, e1, e2⟩ := hP hp
      have e0 := uniq ha.1 ha.2 e0
      have e1 := uniq hx.1 hx.2 e1
      have e2 := uniq hz.1 hz.2 e2
      have v0 : V 1 0 := ⟨hp, Or.inl rfl⟩
      have v1 : V 1 (d - 1) := ⟨hp, Or.inr rfl⟩
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact go 1 _ v0 0 1 (Or.inl ⟨rfl, rfl⟩) (by rw [e0, h1]) (by rw [e1, h1]; exact h2)
      · exact go 1 _ v0 1 0 (Or.inr ⟨rfl, rfl⟩) (by rw [e1, h1]) (by rw [e0, h1]; exact h2)
      · exact go 1 _ v1 d (d - 1) (Or.inr ⟨by ring, rfl⟩) (by rw [round, e0, h1])
          (by rw [e2, h1]; exact h2)
      · exact go 1 _ v1 (d - 1) d (Or.inl ⟨rfl, by ring⟩) (by rw [e2, h1])
          (by rw [round, e0, h1]; exact h2)
    · obtain ⟨-, -, ha, hx, hz, e0, e1, e2⟩ := hQ hq
      have e0 := uniq ha.1 ha.2 e0
      have e1 := uniq hx.1 hx.2 e1
      have e2 := uniq hz.1 hz.2 e2
      have v0 : V 2 0 := ⟨hq, Or.inl rfl⟩
      have v1 : V 2 (d - 1) := ⟨hq, Or.inr rfl⟩
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact go 2 _ v0 0 1 (Or.inl ⟨rfl, rfl⟩) (by rw [e0, h1]) (by rw [e1, h1]; exact h2)
      · exact go 2 _ v0 1 0 (Or.inr ⟨rfl, rfl⟩) (by rw [e1, h1]) (by rw [e0, h1]; exact h2)
      · exact go 2 _ v1 d (d - 1) (Or.inr ⟨by ring, rfl⟩) (by rw [round, e0, h1])
          (by rw [e2, h1]; exact h2)
      · exact go 2 _ v1 (d - 1) d (Or.inl ⟨rfl, by ring⟩) (by rw [e2, h1])
          (by rw [round, e0, h1]; exact h2)

end plan

/-! ### Four plans -/

section numbers

variable {n a b x z x' z' e : ℤ}

/-- The path of all classes. -/
theorem triplePlan_path : TriplePlan n False False 0 0 0 0 0 0 (fun i => 0 ≤ i ∧ i + 1 < n)
    Int.toNat fun i => i - 1 where
  ran i h := h
  inner i h := by omega
  ax h := h.elim
  az h := h.elim
  bx h := h.elim
  bz h := h.elim
  root i j h1 h2 h3 h4 h5 h6 := by omega
  lower i h1 h2 h3 := by omega

/-- The class 0 is joined by the second bundle to `x` and `z`; the edge from `x` to `x + 1` is left
out. -/
theorem triplePlan_one (hx : 1 ≤ x) (hxz : x < z) (hz : z < n) :
    TriplePlan n True False 0 x z 0 0 0 (fun i => 1 ≤ i ∧ i + 1 < n ∧ i ≠ x)
      (fun i => (if i = 0 then n else if i ≤ x then n + 1 + (x - i) else (i - z).natAbs).toNat)
      fun i => if i = 0 then -2 else if i = x then -1 else if i < z then i else i - 1 where
  ran i h := by omega
  inner i h := by grind
  ax h := by grind
  az h := by grind
  bx h := h.elim
  bz h := h.elim
  root i j h1 h2 h3 h4 h5 h6 := by grind
  lower i h1 h2 h3 := by grind

/-- The classes 0 and 1 are `a` and `b`, in one order or the other. The second bundle joins `a` to
`x` and `z`, the third joins `b` to `x'` and `z'`, where `x < x'`. The edges after `x` and after `e`
are left out: `e` is `x'` or comes just before `z'`. -/
theorem triplePlan_two (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) (hx : 2 ≤ x) (hxz : x < z)
    (hz : z < n) (hxx : x < x') (hxz' : x' < z') (hz' : z' < n) (h1 : x' ≤ e) (h2 : e < z')
    (he : e = x' ∨ e + 1 = z') :
    TriplePlan n True True a x z b x' z' (fun i => 2 ≤ i ∧ i + 1 < n ∧ i ≠ x ∧ i ≠ e)
      (fun i => (if i = b then n else if i = a then 3 * n else if i ≤ x then 3 * n + 1 + (x - i)
        else if i ≤ e then (i - x').natAbs else n + 1 + (i - z').natAbs).toNat)
      fun i => if i = a then -2 else if i = b then -3 else if i = x then -1 else if i < x' then i
        else if i ≤ e then i - 1 else if i = z' then -4 else if i < z' then i else i - 1 where
  ran i h := by omega
  inner i h := by grind
  ax h := by grind
  az h := by grind
  bx h := by grind
  bz h := by grind
  root i j h1 h2 h3 h4 h5 h6 := by grind
  lower i h1 h2 h3 := by
    have : i = a ∨ i = b ∨ (2 ≤ i ∧ i < x) ∨ i = x ∨ (x < i ∧ i < x') ∨ i = x' ∨
      (x' < i ∧ i ≤ e) ∨ (e < i ∧ i < z') ∨ i = z' ∨ z' < i := by omega
    rcases hab with hab | hab <;> rcases this with h | h | h | h | h | h | h | h | h | h <;> grind

/-- The same when `x = x'` and `z < z'`. The edges after `x` and before `z'` are left out. -/
theorem triplePlan_two' (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) (hx : 2 ≤ x) (hxz : x < z)
    (hzz : z < z') (hz' : z' < n) :
    TriplePlan n True True a x z b x z' (fun i => 2 ≤ i ∧ i + 1 < n ∧ i ≠ x ∧ i ≠ z' - 1)
      (fun i => (if i = a then n else if i = b then 3 * n else if i ≤ x then x - i
        else if i < z' then n + 1 + (i - z).natAbs else 3 * n + 1 + (i - z')).toNat)
      fun i => if i = a then -1 else if i = b then -3 else if i ≤ x then i else if i < z then i
        else if i = z then -2 else if i = z' then -4 else i - 1 where
  ran i h := by omega
  inner i h := by grind
  ax h := by grind
  az h := by grind
  bx h := by grind
  bz h := by grind
  root i j h1 h2 h3 h4 h5 h6 := by grind
  lower i h1 h2 h3 := by
    have : i = a ∨ i = b ∨ (2 ≤ i ∧ i < x) ∨ i = x ∨ (x < i ∧ i < z) ∨ i = z ∨
      (z < i ∧ i < z') ∨ i = z' ∨ z' < i := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> grind

end numbers

end LiftedTours
