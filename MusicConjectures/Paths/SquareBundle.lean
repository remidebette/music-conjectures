module

public import MusicConjectures.Paths.TurnCheck

/-!
# A circle of squares and four more edges, in two Hamilton cycles

A *strip* has `n` fibres of four places in a circle. The places of a fibre are the numbers `0`, `1`,
`2`, `3`, with the edges `x — x + 1` along `a` and `x — x + 2` along `b` (`plus`, addition of the
binary digits). Neighbour fibres are joined label by label, and the fibre `n` is the fibre 0 with
the shift `h`. The fibre 0 has no edge along `b` and the fibre `k` none along `a`: in their stead,
four edges join these two fibres, with a shift `g`. So each place has four edges.

**`SquareBundle.exists_good`**: when `k` and `n - k` are 2 or more, and not both 2, the edges of the
strip split into two Hamilton cycles, for all shifts.

The proof starts from strips where both arcs, of `k` and of `n - k` fibres, have 2 to 4 of them. A
gap between two fibres that has both colours can take two more squares: the first one leads the
edges of each colour to other places, the second one leads them back (`Good.grow`). The gap keeps
its colours, so this can go on.

This is Lemma 6, pp. 6-8, of Q. Peng and P. Wu, *Hamilton decompositions of six-regular abelian
Cayley graphs*, a preprint of December 2026 (zenodo.25071137), not refereed, of which we know no
confirmation. The formal proof and the starts (`scripts/alspach_square_bundle.py`) are our own.
"Two Hamilton cycles" is said without paths: each colour has two edges at each place, and a
function that is constant along the edges of a colour is constant.
-/

@[expose] public section

namespace SquareBundle

open TurnBlocks

/-- The colours of the edges of a strip (`true` for red): `m j x` for the edge that arrives at the
place `x` of the fibre `j` from the fibre `j - 1`, `p j x` for the edge along `a` and `q j x` for
the edge along `b`. The edges between the fibres 0 and `k` are `q 0 x` and `p k x`. -/
structure Strip where
  m : ℕ → Fin 4 → Bool
  p : ℕ → Fin 4 → Bool
  q : ℕ → Fin 4 → Bool

/-- Two of the four edges at a place are red. -/
def Two (a b c d : Bool) : Prop := a.toNat + b.toNat + c.toNat + d.toNat = 2

instance (a b c d : Bool) : Decidable (Two a b c d) := by unfold Two; infer_instance

/-- `F` does not change along the edges of colour `c`. -/
structure Keeps (n k : ℕ) (g h : Fin 4) (T : Strip) (c : Bool) (F : ℕ → Fin 4 → Bool) :
    Prop where
  turn : ∀ x, F n x = F 0 (plus h x)
  up : ∀ j < n, ∀ x, T.m (j + 1) x = c → F (j + 1) x = F j x
  left : ∀ j < n, j ≠ k → ∀ x, T.p j x = c → F j (plus 1 x) = F j x
  right : ∀ j < n, j ≠ 0 → ∀ x, T.q j x = c → F j (plus 2 x) = F j x
  chord : ∀ x, T.p k x = c → F k x = F 0 (plus g x)

/-- **The two colours are two Hamilton cycles.** -/
structure Good (n k : ℕ) (g h : Fin 4) (T : Strip) : Prop where
  turn : ∀ x, T.m n x = T.m 0 (plus h x)
  two : ∀ j < n, ∀ x, Two (T.m j x) (T.m (j + 1) x) (T.p j x) (T.q j x)
  left : ∀ j < n, j ≠ k → ∀ x, T.p j (plus 1 x) = T.p j x
  right : ∀ j < n, j ≠ 0 → ∀ x, T.q j (plus 2 x) = T.q j x
  chord : ∀ x, T.p k x = T.q 0 (plus g x)
  one : ∀ c F, Keeps n k g h T c F → ∀ j < n, ∀ x, F j x = F 0 0

/-- The gap after the fibre `t` has both colours. -/
def Mixed (T : Strip) (t : ℕ) : Prop := ∃ x y, T.m (t + 1) x = true ∧ T.m (t + 1) y = false

/-! ### Two more squares in a gap -/

/-- Four labels, or the edges of a square, as the binary digits of a number. -/
def digits (r : ℕ) (x : Fin 4) : Bool := r.testBit x

/-- For each set of red labels that enter a square: the red labels that leave it, its red edges
along `a` and its red edges along `b`. -/
def routes : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (2, 12, 15), (1, 12, 15), (10, 12, 5), (8, 3, 15), (12, 3, 10), (9, 15, 0),
   (11, 12, 0), (4, 3, 15), (6, 15, 0), (12, 3, 5), (7, 12, 0), (10, 3, 5), (14, 3, 0), (13, 3, 0),
   (0, 0, 0)]

/-- The routes through a square that the red labels `r` enter. -/
def route (r : Fin 4 → Bool) : ℕ × ℕ × ℕ :=
  routes.getD ((r 0).toNat + 2 * (r 1).toNat + 4 * (r 2).toNat + 8 * (r 3).toNat) (0, 0, 0)

/-- `u` does not change along the edges of colour `c` of a square. -/
def Flat (p q : Fin 4 → Bool) (c : Bool) (u : Fin 4 → Bool) : Prop :=
  (∀ x, p x = c → u (plus 1 x) = u x) ∧ ∀ x, q x = c → u (plus 2 x) = u x

instance (p q : Fin 4 → Bool) (c : Bool) (u : Fin 4 → Bool) : Decidable (Flat p q c u) := by
  unfold Flat; infer_instance

/-- The routes: two edges of each colour at each place; each label that enters is led to a label of
its colour that leaves, and each place is on such a route. -/
theorem route_table : ∀ r : Fin 4 → Bool, (∃ x y, r x = true ∧ r y = false) →
    (∀ x, digits (route r).2.1 (plus 1 x) = digits (route r).2.1 x ∧
      digits (route r).2.2 (plus 2 x) = digits (route r).2.2 x ∧
      Two (r x) (digits (route r).1 x) (digits (route r).2.1 x) (digits (route r).2.2 x) ∧
      Two (digits (route r).1 x) (r x) (digits (route r).2.1 x) (digits (route r).2.2 x)) ∧
    ∀ c, (∀ x, r x = c → ∃ y, digits (route r).1 y = c ∧
        ∀ u, Flat (digits (route r).2.1) (digits (route r).2.2) c u → u y = u x) ∧
      ∀ z, ∃ x, r x = c ∧
        ∀ u, Flat (digits (route r).2.1) (digits (route r).2.2) c u → u z = u x := by
  decide +kernel

/-- `f`, with `x` and `y` put in after the place `t`. -/
def put {α : Type*} (t : ℕ) (f : ℕ → α) (x y : α) (j : ℕ) : α :=
  if j ≤ t then f j else if j = t + 1 then x else if j = t + 2 then y else f (j - 2)

section put

variable {α : Type*} {t j : ℕ} {f : ℕ → α} {x y : α}

theorem put_low (h : j ≤ t) : put t f x y j = f j := by simp [put, h]

theorem put_one : put t f x y (t + 1) = x := by simp [put]

theorem put_two : put t f x y (t + 2) = y := by simp [put]

theorem put_high (h : t < j) : put t f x y (j + 2) = f j := by
  simp [put, show ¬ j + 2 ≤ t by omega, show ¬ j + 2 = t + 1 by omega, show j ≠ t by omega]

end put

/-- Two more squares in the gap after the fibre `t`. -/
def Strip.grow (T : Strip) (t : ℕ) : Strip where
  m := put t T.m (T.m (t + 1)) (digits (route (T.m (t + 1))).1)
  p := put t T.p (digits (route (T.m (t + 1))).2.1) (digits (route (T.m (t + 1))).2.1)
  q := put t T.q (digits (route (T.m (t + 1))).2.2) (digits (route (T.m (t + 1))).2.2)

/-- Where a fibre goes when two more come after `t`. -/
def push (t j : ℕ) : ℕ := if j ≤ t then j else j + 2

theorem push_low {t j : ℕ} (h : j ≤ t) : push t j = j := by simp [push, h]

theorem push_high {t j : ℕ} (h : t < j) : push t j = j + 2 := by simp [push, h]

theorem put_push {α : Type*} {t : ℕ} {f : ℕ → α} {x y : α} (j : ℕ) :
    put t f x y (push t j) = f j := by
  rcases Nat.lt_or_ge t j with h | h
  · rw [push_high h, put_high h]
  · rw [push_low h, put_low h]

/-- Each fibre of the longer strip is an old one or one of the two new ones. -/
theorem push_cases (t j : ℕ) : j = t + 1 ∨ j = t + 2 ∨ ∃ i, j = push t i := by
  rcases Nat.lt_or_ge t j with h | h
  · by_cases h1 : j = t + 1
    · exact Or.inl h1
    by_cases h2 : j = t + 2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨j - 2, by rw [push_high (by omega)]; omega⟩)
  · exact Or.inr (Or.inr ⟨j, (push_low h).symm⟩)

theorem push_lt {t n j : ℕ} (ht : t < n) : push t j < n + 2 ↔ j < n := by
  unfold push; split_ifs <;> omega

theorem push_inj {t i j : ℕ} : push t i = push t j ↔ i = j := by
  unfold push; split_ifs <;> omega

theorem push_ne {t j : ℕ} : push t j ≠ t + 1 ∧ push t j ≠ t + 2 := by
  unfold push; split_ifs <;> omega

theorem push_zero (t : ℕ) : push t 0 = 0 := push_low (Nat.zero_le _)

variable {n k t : ℕ} {g h : Fin 4} {T : Strip}

/-- **Two more squares**, in a gap with both colours. -/
theorem Good.grow (G : Good n k g h T) (ht : t < n) (mix : Mixed T t) :
    Good (n + 2) (push t k) g h (T.grow t) := by
  obtain ⟨tab, pass⟩ := route_table (T.m (t + 1)) mix
  have mp : ∀ j, (T.grow t).m (push t j) = T.m j := fun j => put_push j
  have pp : ∀ j, (T.grow t).p (push t j) = T.p j := fun j => put_push j
  have qp : ∀ j, (T.grow t).q (push t j) = T.q j := fun j => put_push j
  have m1 : (T.grow t).m (t + 1) = T.m (t + 1) := put_one
  have m2 : (T.grow t).m (t + 2) = digits (route (T.m (t + 1))).1 := put_two
  have m3 : (T.grow t).m (t + 3) = T.m (t + 1) := put_high (Nat.lt_succ_self t)
  have p1 : (T.grow t).p (t + 1) = digits (route (T.m (t + 1))).2.1 := put_one
  have p2 : (T.grow t).p (t + 2) = digits (route (T.m (t + 1))).2.1 := put_two
  have q1 : (T.grow t).q (t + 1) = digits (route (T.m (t + 1))).2.2 := put_one
  have q2 : (T.grow t).q (t + 2) = digits (route (T.m (t + 1))).2.2 := put_two
  have m0 : (T.grow t).m 0 = T.m 0 := by rw [← mp 0, push_zero]
  have q0 : (T.grow t).q 0 = T.q 0 := by rw [← qp 0, push_zero]
  have mn : (T.grow t).m (n + 2) = T.m n := by rw [← mp n, push_high ht]
  -- the edge after an old fibre
  have next : ∀ j, (T.grow t).m (push t j + 1) = T.m (j + 1) := by
    intro j
    rcases lt_trichotomy j t with h1 | rfl | h1
    · rw [push_low h1.le, ← mp (j + 1), push_low h1]
    · rw [push_low le_rfl, m1]
    · rw [push_high h1, ← mp (j + 1), push_high (by omega)]
  constructor
  · intro x
    rw [mn, m0]
    exact G.turn x
  · intro j hj x
    rcases push_cases t j with rfl | rfl | ⟨i, rfl⟩
    · rw [m1, m2, p1, q1]
      exact (tab x).2.2.1
    · rw [m2, m3, p2, q2]
      exact (tab x).2.2.2
    · rw [mp, next, pp, qp]
      exact G.two i ((push_lt ht).1 hj) x
  · intro j hj hk x
    rcases push_cases t j with rfl | rfl | ⟨i, rfl⟩
    · rw [p1]; exact (tab x).1
    · rw [p2]; exact (tab x).1
    · rw [pp]
      exact G.left i ((push_lt ht).1 hj) (fun e => hk (by rw [e])) x
  · intro j hj hk x
    rcases push_cases t j with rfl | rfl | ⟨i, rfl⟩
    · rw [q1]; exact (tab x).2.1
    · rw [q2]; exact (tab x).2.1
    · rw [qp]
      exact G.right i ((push_lt ht).1 hj) (fun e => hk (by rw [e, push_zero])) x
  · intro x
    rw [pp, q0]
    exact G.chord x
  · intro c F K
    obtain ⟨lead, reach⟩ := pass c
    have f1 : Flat (digits (route (T.m (t + 1))).2.1) (digits (route (T.m (t + 1))).2.2) c
        (F (t + 1)) :=
      ⟨fun x hx => K.left _ (by omega) (push_ne.1.symm) x (by rw [p1]; exact hx),
        fun x hx => K.right _ (by omega) (by omega) x (by rw [q1]; exact hx)⟩
    have f2 : Flat (digits (route (T.m (t + 1))).2.1) (digits (route (T.m (t + 1))).2.2) c
        (F (t + 2)) :=
      ⟨fun x hx => K.left _ (by omega) (push_ne.2.symm) x (by rw [p2]; exact hx),
        fun x hx => K.right _ (by omega) (by omega) x (by rw [q2]; exact hx)⟩
    -- the labels that enter
    have e1 : ∀ x, T.m (t + 1) x = c → F (t + 1) x = F t x := fun x hx =>
      K.up t (by omega) x (by rw [m1]; exact hx)
    have e2 : ∀ x, T.m (t + 1) x = c → F (t + 2) x = F t x := fun x hx => by
      obtain ⟨y, hy, hu⟩ := lead x hx
      rw [← hu _ f2, K.up (t + 1) (by omega) y (by rw [m2]; exact hy), hu _ f1, e1 x hx]
    have e3 : ∀ x, T.m (t + 1) x = c → F (t + 3) x = F t x := fun x hx => by
      rw [K.up (t + 2) (by omega) x (by rw [m3]; exact hx), e2 x hx]
    have key := G.one c (fun j => F (push t j)) ⟨fun x => ?_, fun j hj x hx => ?_,
      fun j hj hk x hx => ?_, fun j hj hk x hx => ?_, fun x hx => ?_⟩
    · have old : ∀ j < n, ∀ x, F (push t j) x = F 0 0 := fun j hj x => by
        rw [key j hj x, push_zero]
      have at_ : ∀ x, F t x = F 0 0 := fun x => by rw [← old t ht x, push_low le_rfl]
      intro j hj x
      rcases push_cases t j with rfl | rfl | ⟨i, rfl⟩
      · obtain ⟨y, hy, hu⟩ := reach x
        rw [hu _ f1, e1 y hy, at_]
      · obtain ⟨y, hy, hu⟩ := reach x
        rw [hu _ f2, e2 y hy, at_]
      · exact old i ((push_lt ht).1 hj) x
    · rw [push_high ht, push_zero]
      exact K.turn x
    · rcases lt_trichotomy j t with h1 | rfl | h1
      · rw [push_low h1.le, push_low h1]
        exact K.up j (by omega) x (by rw [← hx, ← mp (j + 1), push_low h1])
      · rw [push_low le_rfl, push_high (Nat.lt_succ_self j)]
        exact e3 x hx
      · rw [push_high h1, push_high (by omega)]
        exact K.up (j + 2) (by omega) x (by rw [← hx, ← mp (j + 1), push_high (by omega)])
    · exact K.left _ ((push_lt ht).2 hj) (fun e => hk (push_inj.1 e)) x (by rw [pp]; exact hx)
    · exact K.right _ ((push_lt ht).2 hj)
        (fun e => hk (push_inj.1 (e.trans (push_zero t).symm))) x (by rw [qp]; exact hx)
    · rw [push_zero]
      exact K.chord x (by rw [pp]; exact hx)

theorem mixed_grow_self (mix : Mixed T t) : Mixed (T.grow t) t := by
  unfold Mixed
  rw [show (T.grow t).m (t + 1) = T.m (t + 1) from put_one]
  exact mix

theorem mixed_grow_low {i : ℕ} (hi : i < t) (mix : Mixed T i) : Mixed (T.grow t) i := by
  unfold Mixed
  rw [show (T.grow t).m (i + 1) = T.m (i + 1) from put_low hi]
  exact mix

theorem mixed_grow_high {i : ℕ} (hi : t < i) (mix : Mixed T i) : Mixed (T.grow t) (i + 2) := by
  unfold Mixed
  rw [show (T.grow t).m (i + 2 + 1) = T.m (i + 1) from put_high (by omega : t < i + 1)]
  exact mix

/-! ### Small strips -/

/-- The strip with the colours given by the binary digits of three numbers. -/
def ofCode (c : ℕ × ℕ × ℕ) : Strip where
  m j x := c.1.testBit (4 * j + x)
  p j x := c.2.1.testBit (4 * j + x)
  q j x := c.2.2.testBit (4 * j + x)

/-- The places next to `(j, x)` along the colour `c`. -/
def nexts (n k : ℕ) (g h : Fin 4) (T : Strip) (c : Bool) (v : ℕ × Fin 4) : List (ℕ × Fin 4) :=
  (if T.m (v.1 + 1) v.2 = c then [if v.1 + 1 = n then (0, plus h v.2) else (v.1 + 1, v.2)]
    else []) ++
  (if T.m v.1 v.2 = c then [if v.1 = 0 then (n - 1, plus h v.2) else (v.1 - 1, v.2)] else []) ++
  (if T.p v.1 v.2 = c then [if v.1 = k then (0, plus g v.2) else (v.1, plus 1 v.2)] else []) ++
  if T.q v.1 v.2 = c then [if v.1 = 0 then (k, plus g v.2) else (v.1, plus 2 v.2)] else []

/-- The places met from `v` along the colour `c`, as the binary digits of a number: go to a place
not yet met, as long as there is one. -/
def tour (n k : ℕ) (g h : Fin 4) (T : Strip) (c : Bool) : ℕ → ℕ × Fin 4 → ℕ → ℕ
  | 0, _, met => met
  | i + 1, v, met =>
    match (nexts n k g h T c v).find? fun w => !met.testBit (4 * w.1 + w.2) with
    | none => met
    | some w => tour n k g h T c i w (met ||| 2 ^ (4 * w.1 + w.2.val))

/-- What the kernel checks on a small strip. -/
def Checked (n k : ℕ) (g h : Fin 4) (T : Strip) : Prop :=
  (∀ x, T.m n x = T.m 0 (plus h x)) ∧
  (∀ j < n, ∀ x, Two (T.m j x) (T.m (j + 1) x) (T.p j x) (T.q j x)) ∧
  (∀ j < n, j ≠ k → ∀ x, T.p j (plus 1 x) = T.p j x) ∧
  (∀ j < n, j ≠ 0 → ∀ x, T.q j (plus 2 x) = T.q j x) ∧
  (∀ x, T.p k x = T.q 0 (plus g x)) ∧
  ∀ c, tour n k g h T c (4 * n) (0, 0) 1 = 2 ^ (4 * n) - 1

instance (n k : ℕ) (g h : Fin 4) (T : Strip) : Decidable (Checked n k g h T) := by
  unfold Checked; infer_instance

theorem plus_plus : ∀ x y, plus x (plus x y) = y := by decide

theorem nexts_eq {c : Bool} {F : ℕ → Fin 4 → Bool} (C : Checked n k g h T)
    (K : Keeps n k g h T c F) (hk : k < n) {v w : ℕ × Fin 4} (hv : v.1 < n)
    (hw : w ∈ nexts n k g h T c v) : w.1 < n ∧ F w.1 w.2 = F v.1 v.2 := by
  obtain ⟨j, x⟩ := v
  change j < n at hv
  simp only [nexts, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw <;> split_ifs at hw with h1 h2 <;>
    simp only [List.mem_singleton, List.not_mem_nil] at hw <;> subst hw
  · subst h2
    exact ⟨by omega, by rw [← K.turn, K.up j hv x h1]⟩
  · exact ⟨by change j + 1 < n; omega, K.up j hv x h1⟩
  · change j = 0 at h2
    subst h2
    refine ⟨by change n - 1 < n; omega, ?_⟩
    have h3 : T.m (n - 1 + 1) (plus h x) = c := by
      rw [show n - 1 + 1 = n by omega, C.1, plus_plus]; exact h1
    have h4 := K.up (n - 1) (by omega) _ h3
    rw [show n - 1 + 1 = n by omega, K.turn, plus_plus] at h4
    exact h4.symm
  · change j ≠ 0 at h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨by change i + 1 - 1 < n; omega, (K.up i (by omega) x h1).symm⟩
  · change j = k at h2
    subst h2
    exact ⟨by change 0 < n; omega, (K.chord x h1).symm⟩
  · exact ⟨hv, K.left j hv h2 x h1⟩
  · change j = 0 at h2
    subst h2
    refine ⟨hk, ?_⟩
    change F k (plus g x) = F 0 x
    rw [K.chord _ (by rw [C.2.2.2.2.1, plus_plus]; exact h1), plus_plus]
  · exact ⟨hv, K.right j hv h2 x h1⟩

theorem tour_eq {c : Bool} {F : ℕ → Fin 4 → Bool} (C : Checked n k g h T)
    (K : Keeps n k g h T c F) (hk : k < n) (i : ℕ) : ∀ (v : ℕ × Fin 4) (met : ℕ), v.1 < n →
    F v.1 v.2 = F 0 0 → (∀ j x, met.testBit (4 * j + (x : Fin 4).val) = true → F j x = F 0 0) →
    ∀ j x, (tour n k g h T c i v met).testBit (4 * j + (x : Fin 4).val) = true → F j x = F 0 0 := by
  induction i with
  | zero => exact fun _ _ _ _ h1 => h1
  | succ i ih =>
    intro v met hv e h1
    rw [tour]
    split
    · exact h1
    · rename_i w hw
      obtain ⟨h2, h3⟩ := nexts_eq C K hk hv (List.mem_of_find?_eq_some hw)
      refine ih w _ h2 (h3.trans e) fun j x h4 => ?_
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h4
      rcases h4 with h4 | h4
      · exact h1 j x h4
      · have := w.2.isLt
        have := x.isLt
        have h5 : w.1 = j := by omega
        have h6 : w.2 = x := Fin.ext (by omega)
        rw [← h5, ← h6, h3, e]

/-- **What the kernel checks is enough.** -/
theorem Checked.good (C : Checked n k g h T) (hk : k < n) : Good n k g h T := by
  refine ⟨C.1, C.2.1, C.2.2.1, C.2.2.2.1, C.2.2.2.2.1, fun c F K j hj x => ?_⟩
  refine tour_eq C K hk (4 * n) (0, 0) 1 (by omega) rfl (fun j x h1 => ?_) j x ?_
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
    have h2 : x = 0 := Fin.ext (by change x.val = 0; omega)
    rw [show j = 0 by omega, h2]
  · rw [C.2.2.2.2.2 c, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega

/-- The starts, for arcs of 2, 3 and 4 fibres and all shifts. -/
def starts : List (List (ℕ × ℕ × ℕ)) := [
  -- arcs 2, 2: no start
  [],
  -- arcs 2, 3
  [(9313336, 198652, 391687), (12647164, 258051, 984400), (850672, 208911, 984400),
   (7875678, 64304, 1004971), (12911132, 261571, 700414), (3953795, 15164, 1026807),
   (2220568, 850383, 984566), (3186988, 851651, 1005053), (3190131, 848396, 1004968),
   (8882052, 987123, 61455), (14765387, 62259, 1026732), (3824380, 847875, 331600),
   (13768109, 1035776, 64247), (11722375, 848691, 327772), (2220328, 789199, 1046005),
   (15215783, 260912, 349533)],
  -- arcs 2, 4
  [(222883309, 3355440, 11489283), (173213125, 16566835, 720810),
   (42408968, 15779647, 6269687), (200100077, 209712, 5287763), (142139768, 15744960, 1003695),
   (12801968, 3197135, 16755204), (5491520, 16516879, 11202811),
   (207247427, 3209020, 11471611), (62956563, 261116, 16733614), (173254581, 16566476, 677122),
   (96485285, 3394572, 11530323), (199969133, 61955, 5574648), (21721569, 16763916, 10488563),
   (243762173, 3208384, 6229762), (171951050, 13384435, 5244165),
   (236095367, 16580592, 1003535)],
  -- arcs 3, 2
  [(5948837, 13068, 1006323), (5955962, 991180, 20641), (16545871, 245552, 251),
   (13254595, 248883, 348172), (10814458, 1027264, 65285), (217328, 839427, 1026812),
   (5292965, 999372, 716883), (4130300, 790275, 64160), (8850680, 1037104, 44807),
   (5504090, 836412, 655523), (2020532, 13059, 985852), (15555127, 208844, 41048),
   (11287050, 240895, 349525), (661424, 1043660, 350727), (8252717, 13299, 655372),
   (12831427, 831, 1045840)],
  -- arcs 3, 3
  [(236411486, 16551683, 696568), (204819836, 16560896, 699051), (16531360, 220175, 15769685),
   (191997245, 13426880, 679854), (131258135, 20684, 11512490), (247334205, 8140, 5634722),
   (94387365, 16760883, 393052), (61645052, 12795648, 5592563), (84696229, 15938355, 11512412),
   (189513975, 992240, 15752968), (217303635, 3973900, 22010), (189627213, 15969523, 655370),
   (187522875, 12591308, 6269444), (205458524, 16536371, 44970),
   (171623258, 13381827, 5595052), (221101595, 1007868, 15729926)],
  -- arcs 3, 4
  [(3308588892, 63745795, 178974890), (4233349695, 54264780, 11203920),
   (344064932, 255843523, 183893853), (3277794595, 264294652, 11144973),
   (1105970596, 251667215, 183851761), (61034736, 214748931, 257272572),
   (3315948707, 51356476, 183544405), (3537825883, 15929596, 251662242),
   (1547041845, 66888700, 168427530), (3537155870, 251919552, 16384175),
   (348000980, 267431155, 168124170), (4030026591, 265071808, 16427690),
   (206800816, 54325196, 262819847), (3476704044, 63746243, 352093),
   (3558104999, 67088384, 178956893), (1559479242, 54305011, 167796485)],
  -- arcs 4, 2
  [(212807852, 3525875, 5246805), (243946413, 3669184, 5573207),
   (187315518, 13487296, 5593773), (68649682, 16580355, 11142652),
   (188794315, 16462640, 1047207), (257414335, 525056, 11184884),
   (87700901, 13421811, 10836492), (202059123, 3460876, 16732328),
   (187446779, 12712960, 6228644), (87839690, 12925955, 11184885),
   (252410863, 16043008, 983121), (55917660, 13287475, 11186090),
   (205274972, 16120835, 655530), (226122446, 528179, 10874961),
   (126048973, 16043827, 1024082), (32013176, 15928515, 389132)],
  -- arcs 4, 3
  [(2277285976, 264388607, 349602), (2266944180, 264257487, 11468880),
   (4111227599, 15937584, 179285843), (3308600563, 63754032, 178954252),
   (264364352, 3608575, 252375211), (3899963277, 66653187, 84603126),
   (3777095803, 265028352, 16774652), (3392952915, 63254780, 89829130),
   (1514020485, 13111103, 257290322), (3783137165, 264834051, 10550006),
   (394484276, 218022092, 168144731), (2750958565, 214056707, 84275288),
   (95179760, 267599043, 168143372), (3738310622, 53529603, 1047200),
   (1397997733, 214696956, 178978643), (1352862298, 268226556, 173405443)],
  -- arcs 4, 4
  [(49145397547, 3438673868, 178916085), (56513805406, 268111664, 4110479531),
   (12125491400, 264716083, 4031818487), (33086683070, 3237285056, 262819845),
   (51023907419, 268292080, 1353381134), (1597904048, 4039642895, 2852518644),
   (46222152218, 818613452, 1609957367), (20180115154, 4228116540, 100314883),
   (63664723614, 1070465008, 5242887), (24958290762, 855965455, 2690621681),
   (15630825516, 3435446527, 1431637841), (5052382264, 3473785084, 4042960647),
   (36387782008, 254853135, 4032801440), (46270774437, 856474428, 1520435283),
   (21687319237, 4080389171, 2941605210), (33264469790, 3222015948, 89190563)]]

/-- The start for arcs of `i + 2` and `j + 2` fibres and the shifts `g`, `h`. -/
def start (i j : Fin 3) (g h : Fin 4) : Strip :=
  ofCode ((starts.getD (3 * i + j) []).getD (4 * g + h) (0, 0, 0))

/-- An arc of 3 fibres or more has a gap with both colours. -/
def Open (n k : ℕ) (T : Strip) : Prop :=
  (3 ≤ k → ∃ t < k, Mixed T t) ∧ (3 ≤ n - k → ∃ t < n, k ≤ t ∧ Mixed T t)

instance (T : Strip) (t : ℕ) : Decidable (Mixed T t) := by unfold Mixed; infer_instance

instance (n k : ℕ) (T : Strip) : Decidable (Open n k T) := by unfold Open; infer_instance

theorem starts_good : ∀ (i j : Fin 3) (g h : Fin 4), ¬ (i = 0 ∧ j = 0) →
    Checked (i.val + 2 + (j.val + 2)) (i + 2) g h (start i j g h) ∧
      Open (i.val + 2 + (j.val + 2)) (i + 2) (start i j g h) := by
  decide +kernel

/-! ### All strips -/

theorem exists_open (g h : Fin 4) (s : ℕ) : ∀ k l, k + l = s → 2 ≤ k → 2 ≤ l → 5 ≤ k + l →
    ∃ T, Good (k + l) k g h T ∧ Open (k + l) k T := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro k l hs hk hl h5
    by_cases hl' : 5 ≤ l
    · obtain ⟨l, rfl⟩ : ∃ i, l = i + 2 := ⟨l - 2, by omega⟩
      obtain ⟨T, G, o1, o2⟩ := ih (k + l) (by omega) k l rfl hk (by omega) (by omega)
      obtain ⟨t, ht, hkt, mix⟩ := o2 (by omega)
      have G' := G.grow ht mix
      rw [push_low hkt] at G'
      refine ⟨_, G', fun h3 => ?_, fun _ => ⟨t, by omega, hkt, mixed_grow_self mix⟩⟩
      obtain ⟨t', ht', mix'⟩ := o1 h3
      exact ⟨t', ht', mixed_grow_low (by omega) mix'⟩
    by_cases hk' : 5 ≤ k
    · obtain ⟨k, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      obtain ⟨T, G, o1, o2⟩ := ih (k + l) (by omega) k l rfl (by omega) hl (by omega)
      obtain ⟨t, ht, mix⟩ := o1 (by omega)
      have G' := G.grow (by omega) mix
      rw [push_high ht] at G'
      rw [show k + 2 + l = k + l + 2 by omega]
      refine ⟨_, G', fun _ => ⟨t, by omega, mixed_grow_self mix⟩, fun h3 => ?_⟩
      obtain ⟨t', ht', h6, mix'⟩ := o2 (by omega)
      exact ⟨t' + 2, by omega, by omega, mixed_grow_high (by omega) mix'⟩
    · have := starts_good ⟨k - 2, by omega⟩ ⟨l - 2, by omega⟩ g h (by
        simp only [Fin.ext_iff, Fin.val_zero]; omega)
      simp only [show k - 2 + 2 = k by omega, show l - 2 + 2 = l by omega] at this
      exact ⟨_, this.1.good (by omega), this.2⟩

/-- **The edges of a strip split into two Hamilton cycles**, for arcs of `k` and `n - k` fibres, 2
or more and not both 2, and all shifts. -/
theorem exists_good (g h : Fin 4) (hk : 2 ≤ k) (hn : k + 2 ≤ n) (h5 : 5 ≤ n) :
    ∃ T, Good n k g h T := by
  obtain ⟨T, G, -⟩ := exists_open g h n k (n - k) (by omega) hk (by omega) (by omega)
  rw [show k + (n - k) = n by omega] at G
  exact ⟨T, G⟩

end SquareBundle
